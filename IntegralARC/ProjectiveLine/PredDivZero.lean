/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccH
public import IntegralARC.Kernel.TwistColOps

/-! # Predecessor division primitives and point `0` nullhomotopies (Prop. 3.9, Steps 1–2)

Over `vAlg R := p1LocV R true` (the 12-test Drinfeld localization `𝒱` with pin `η : 5 ⟶ 4`,
`d η = g - t`), this module sets up:
1. Fast `p1V` / `VSpec` / Leibniz helpers and generic column and row contracting homotopies
   (`drinCol_contract`, `drinRow_contract`) for all 12 Drinfeld tests `p1TestsV R true`.
2. Explicit invertibility of `t` and `g` (`tInv`, `tHomL`, `tHomR`, `gHomL`, `gHomR`).
3. Reusable Kronecker restriction and division structures (`PNullAt`, `QNullAt`, `PQNullAt`)
   together with cancellation/factoring lemmas across `mkCone3` tests (`P0Zero`, `P1Inf`, `VZero`)
   and `mkFork3` tests (`Q1Zero`, `Q0Inf`).
4. Explicit path-algebra restriction identities at `0` (`qpZero`, `rel7Zero`, `rel2Zero`,
   `rel4Zero`) and the proof of `exists_predZeroData`, giving the five Step-2 nullhomotopies
   at `0` (`p₁|_0`, `q₀|_0`, `u|_0`, `N|_0`, `V|_0`).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

/-! ## Section 1: Localized algebra `vAlg`, embedding `p1V`, and `VSpec` -/

section VSetup

variable (R : Type) [CommRing R]

/-- The localized DG algebra `𝒱 = p1LocV R true` (with pin `η`). -/
abbrev vAlg : DifferentialGradedAlgebra.{0, 0} R := p1LocV R true

/-- The canonical algebra map `pathAlgebra R (P1V true) → (vAlg R).A`. -/
abbrev p1V (x : pathAlgebra R (P1V true)) : (vAlg R).A :=
  (p1LocVHom R true).toAlgebraHom x

/-- Vertex idempotent `e_v` inside `vAlg R`. -/
abbrev eV (v : Fin 8) : (vAlg R).A := p1V R (eP1 (withPin := true) R v)

/-- A `VSpec R j i d x` witness certifies `e_j * x = x`, `x * e_i = x`, and `x ∈ (vAlg R).grading d`. -/
structure VSpec (j i : Fin 8) (d : ℤ) (x : (vAlg R).A) : Prop where
  left : eV R j * x = x
  right : x * eV R i = x
  mem : x ∈ (vAlg R).grading d

lemma p1V_zero : p1V R 0 = 0 := (p1LocVHom R true).toAlgebraHom.map_zero
lemma p1V_add (x y : pathAlgebra R (P1V true)) : p1V R (x + y) = p1V R x + p1V R y :=
  (p1LocVHom R true).toAlgebraHom.map_add x y
lemma p1V_sub (x y : pathAlgebra R (P1V true)) : p1V R (x - y) = p1V R x - p1V R y :=
  (p1LocVHom R true).toAlgebraHom.map_sub x y
lemma p1V_neg (x : pathAlgebra R (P1V true)) : p1V R (-x) = -p1V R x :=
  (p1LocVHom R true).toAlgebraHom.map_neg x
lemma p1V_mul (x y : pathAlgebra R (P1V true)) : p1V R (x * y) = p1V R x * p1V R y :=
  (p1LocVHom R true).toAlgebraHom.map_mul x y
lemma p1V_zsmul (z : ℤ) (x : pathAlgebra R (P1V true)) : p1V R (z • x) = z • p1V R x :=
  map_zsmul (p1LocVHom R true).toAlgebraHom z x
lemma p1V_d (x : pathAlgebra R (P1V true)) : (vAlg R).d (p1V R x) = p1V R (dP1 R x) :=
  ((p1LocVHom R true).map_d x).symm
lemma p1V_mem {d : ℤ} {x : pathAlgebra R (P1V true)}
    (hx : x ∈ gradeBy R (p1DiagDeg (withPin := true)) d) : p1V R x ∈ (vAlg R).grading d :=
  (p1LocVHom R true).map_grading d x hx

lemma eV_idem (v : Fin 8) : eV R v * eV R v = eV R v := by
  rw [eV, ← p1V_mul, eP1_idem]

lemma eV_mem (v : Fin 8) : eV R v ∈ (vAlg R).grading 0 :=
  p1V_mem R (eP1_mem R v)

lemma eV_d (v : Fin 8) : (vAlg R).d (eV R v) = 0 := by
  rw [eV, p1V_d, eP1_d, p1V_zero]

lemma eV_spec (v : Fin 8) : VSpec R v v 0 (eV R v) :=
  ⟨eV_idem R v, eV_idem R v, eV_mem R v⟩

lemma vd_zero : (vAlg R).d 0 = 0 := (vAlg R).d.map_zero
lemma vd_add (x y : (vAlg R).A) : (vAlg R).d (x + y) = (vAlg R).d x + (vAlg R).d y :=
  (vAlg R).d.map_add x y
lemma vd_sub (x y : (vAlg R).A) : (vAlg R).d (x - y) = (vAlg R).d x - (vAlg R).d y :=
  (vAlg R).d.map_sub x y
lemma vd_neg (x : (vAlg R).A) : (vAlg R).d (-x) = -(vAlg R).d x :=
  (vAlg R).d.map_neg x
lemma vd_zsmul (z : ℤ) (x : (vAlg R).A) : (vAlg R).d (z • x) = z • (vAlg R).d x :=
  map_zsmul (vAlg R).d z x
lemma vd_sum {α : Type*} (s : Finset α) (f : α → (vAlg R).A) :
    (vAlg R).d (∑ a ∈ s, f a) = ∑ a ∈ s, (vAlg R).d (f a) :=
  map_sum (vAlg R).d f s
lemma vd_d (x : (vAlg R).A) : (vAlg R).d ((vAlg R).d x) = 0 :=
  LinearMap.congr_fun (vAlg R).d_comp_d x

lemma vd_mul {m : ℤ} {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading m) (y : (vAlg R).A) :
    (vAlg R).d (x * y) = (vAlg R).d x * y + (m.negOnePow : ℤ) • (x * (vAlg R).d y) :=
  DGA.leibniz_left (vAlg R) hx y

lemma vd_mul0 {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading 0) (y : (vAlg R).A) :
    (vAlg R).d (x * y) = (vAlg R).d x * y + x * (vAlg R).d y := by
  rw [vd_mul R hx, Int.negOnePow_zero, Units.val_one, one_zsmul]

lemma vd_mul0_cl {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading 0) (hdx : (vAlg R).d x = 0)
    (y : (vAlg R).A) : (vAlg R).d (x * y) = x * (vAlg R).d y := by
  rw [vd_mul0 R hx, hdx, zero_mul, zero_add]

lemma vd_mul_m1 {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading (-1)) (y : (vAlg R).A) :
    (vAlg R).d (x * y) = (vAlg R).d x * y - x * (vAlg R).d y := by
  rw [vd_mul R hx, show ((-1 : ℤ).negOnePow : ℤ) = -1 by decide, neg_one_zsmul, ← sub_eq_add_neg]

lemma vd_mul_p1 {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading 1) (y : (vAlg R).A) :
    (vAlg R).d (x * y) = (vAlg R).d x * y - x * (vAlg R).d y := by
  rw [vd_mul R hx, show ((1 : ℤ).negOnePow : ℤ) = -1 by decide, neg_one_zsmul, ← sub_eq_add_neg]

lemma vd_mul_m2 {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading (-2)) (y : (vAlg R).A) :
    (vAlg R).d (x * y) = (vAlg R).d x * y + x * (vAlg R).d y := by
  rw [vd_mul R hx, show ((-2 : ℤ).negOnePow : ℤ) = 1 by decide, one_zsmul]

lemma vd_mul_rcl {m : ℤ} {x y : (vAlg R).A} (hx : x ∈ (vAlg R).grading m)
    (hdy : (vAlg R).d y = 0) : (vAlg R).d (x * y) = (vAlg R).d x * y := by
  rw [vd_mul R hx, hdy, mul_zero, smul_zero, add_zero]

lemma vd_mul_cl {x y : (vAlg R).A} (hx : x ∈ (vAlg R).grading 0) (hdx : (vAlg R).d x = 0)
    (hdy : (vAlg R).d y = 0) : (vAlg R).d (x * y) = 0 := by
  rw [vd_mul0_cl R hx hdx, hdy, mul_zero]

namespace VSpec

variable {R : Type} [CommRing R]

lemma zero {j i : Fin 8} {d : ℤ} : VSpec R j i d 0 :=
  ⟨mul_zero _, zero_mul _, Submodule.zero_mem _⟩

lemma add {j i : Fin 8} {d : ℤ} {x y : (vAlg R).A}
    (hx : VSpec R j i d x) (hy : VSpec R j i d y) : VSpec R j i d (x + y) :=
  ⟨by rw [mul_add, hx.left, hy.left], by rw [add_mul, hx.right, hy.right],
   Submodule.add_mem _ hx.mem hy.mem⟩

lemma sub {j i : Fin 8} {d : ℤ} {x y : (vAlg R).A}
    (hx : VSpec R j i d x) (hy : VSpec R j i d y) : VSpec R j i d (x - y) :=
  ⟨by rw [mul_sub, hx.left, hy.left], by rw [sub_mul, hx.right, hy.right],
   Submodule.sub_mem _ hx.mem hy.mem⟩

lemma neg {j i : Fin 8} {d : ℤ} {x : (vAlg R).A}
    (hx : VSpec R j i d x) : VSpec R j i d (-x) :=
  ⟨by rw [mul_neg, hx.left], by rw [neg_mul, hx.right], Submodule.neg_mem _ hx.mem⟩

lemma zsmul {j i : Fin 8} {d : ℤ} {x : (vAlg R).A} (z : ℤ)
    (hx : VSpec R j i d x) : VSpec R j i d (z • x) :=
  ⟨by rw [mul_smul_comm, hx.left], by rw [smul_mul_assoc, hx.right], zsmul_mem hx.mem z⟩

lemma mul {j k i : Fin 8} {d₁ d₂ : ℤ} {x y : (vAlg R).A}
    (hx : VSpec R j k d₁ x) (hy : VSpec R k i d₂ y) : VSpec R j i (d₁ + d₂) (x * y) :=
  ⟨by rw [← mul_assoc, hx.left], by rw [mul_assoc, hy.right],
   SetLike.mul_mem_graded hx.mem hy.mem⟩

lemma cast_deg {j i : Fin 8} {d₁ d₂ : ℤ} {x : (vAlg R).A} (h : d₁ = d₂)
    (hx : VSpec R j i d₁ x) : VSpec R j i d₂ x := h ▸ hx

lemma d {j i : Fin 8} {d : ℤ} {x : (vAlg R).A} (hx : VSpec R j i d x) :
    VSpec R j i (d + 1) ((vAlg R).d x) :=
  ⟨by have := vd_mul0_cl R (eV_mem R j) (eV_d R j) x; rw [hx.left] at this; exact this.symm,
   by have := vd_mul_rcl R hx.mem (eV_d R i); rw [hx.right] at this; exact this.symm,
   (vAlg R).d_mem d x hx.mem⟩

lemma ofHS {j i : P1V true} {d : ℤ} {x : pathAlgebra R (P1V true)}
    (hx : HasSpec (withPin := true) R j i d x) : VSpec R j.toFin i.toFin d (p1V R x) :=
  ⟨by rw [eV, ← p1V_mul]; exact congrArg (p1V R) hx.left,
   by rw [eV, ← p1V_mul]; exact congrArg (p1V R) hx.right,
   p1V_mem R hx.deg⟩

lemma ofC0 {j i : P1V true} {x : pathAlgebra R (P1V true)}
    (hx : Closed0 (withPin := true) R j i x) : VSpec R j.toFin i.toFin 0 (p1V R x) :=
  ofHS hx.spec

end VSpec

/-- Every `p1TestsV R true k` becomes acyclic over `vAlg R`. -/
theorem p1TestV_acyclic (k : Fin 10 ⊕ Fin 2) :
    TwistCol.IsAcyclic (TwistCol.push (p1LocVHom R true)
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver true) (p1QD R true)
        (p1TestsV R true k))) :=
  @TwistCol.isAcyclic_of_drinTest R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)
    (p1TestsV R true) k

/-- Bundled closed degree-0 element in `vAlg R`. -/
structure VClosed0 (j i : Fin 8) (x : (vAlg R).A) : Prop where
  spec : VSpec R j i 0 x
  closed : (vAlg R).d x = 0

lemma VClosed0.ofC0 {R : Type} [CommRing R] {j i : P1V true} {x : pathAlgebra R (P1V true)}
    (hx : Closed0 (withPin := true) R j i x) : VClosed0 R j.toFin i.toFin (p1V R x) :=
  ⟨VSpec.ofC0 hx, by rw [p1V_d, hx.closed, p1V_zero]⟩

lemma VClosed0.mul {R : Type} [CommRing R] {j k i : Fin 8} {x y : (vAlg R).A}
    (hx : VClosed0 R j k x) (hy : VClosed0 R k i y) : VClosed0 R j i (x * y) :=
  ⟨hx.spec.mul hy.spec, vd_mul_cl R hx.spec.mem hx.closed hy.closed⟩

lemma VClosed0.add {R : Type} [CommRing R] {j i : Fin 8} {x y : (vAlg R).A}
    (hx : VClosed0 R j i x) (hy : VClosed0 R j i y) : VClosed0 R j i (x + y) :=
  ⟨hx.spec.add hy.spec, by rw [vd_add, hx.closed, hy.closed, add_zero]⟩

lemma VClosed0.sub {R : Type} [CommRing R] {j i : Fin 8} {x y : (vAlg R).A}
    (hx : VClosed0 R j i x) (hy : VClosed0 R j i y) : VClosed0 R j i (x - y) :=
  ⟨hx.spec.sub hy.spec, by rw [vd_sub, hx.closed, hy.closed, sub_zero]⟩

lemma VClosed0.neg {R : Type} [CommRing R] {j i : Fin 8} {x : (vAlg R).A}
    (hx : VClosed0 R j i x) : VClosed0 R j i (-x) :=
  ⟨hx.spec.neg, by rw [vd_neg, hx.closed, neg_zero]⟩

lemma c0_iota01 {withPin : Bool} : Closed0 (withPin := withPin) R 0 2 (aiota01 R) :=
  Closed0.ofLabel R .iota01 rfl rfl rfl

end VSetup

/-! ## Section 2: Generic Drinfeld column and row contracting homotopies -/

section DrinContract

private lemma negOnePow_sq_int (m : ℤ) : (m.negOnePow : ℤ) * (m.negOnePow : ℤ) = 1 :=
  dSign_sq m

private lemma negOnePow_zsmul_zsmul {M : Type*} [AddCommGroup M] (m : ℤ) (x : M) :
    (m.negOnePow : ℤ) • ((m.negOnePow : ℤ) • x) = x := by
  rw [smul_smul, dSign_sq, one_zsmul]

/-- Generic column contraction for a `DrinfeldTest` inside `drinAlg P`. -/
theorem drinCol_contract_gen {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {D : QuiverDGData R (n := n)} {κ : Type} (P : κ → DrinfeldTest D) (k : κ)
    {r : Fin n} {q : ℤ} {x : Fin (P k).size → (@drinAlg R _ n Q D κ P).A}
    (hxL : ∀ b, (@drinHom R _ n Q D κ P).toAlgebraHom (vertexIdempotent R ((P k).v b)) * x b = x b)
    (hxR : ∀ b, x b * (@drinHom R _ n Q D κ P).toAlgebraHom (vertexIdempotent R r) = x b)
    (hxM : ∀ b, x b ∈ (@drinAlg R _ n Q D κ P).grading (q - (P k).deg b))
    (hdx : ∀ b, ∑ c, (@drinDelta R _ n Q D κ P k b c) * x c +
      (((P k).deg b).negOnePow : ℤ) • (@drinAlg R _ n Q D κ P).d (x b) = 0) :
    ∃ y : Fin (P k).size → (@drinAlg R _ n Q D κ P).A,
      (∀ a, (@drinHom R _ n Q D κ P).toAlgebraHom (vertexIdempotent R ((P k).v a)) * y a = y a) ∧
      (∀ a, y a * (@drinHom R _ n Q D κ P).toAlgebraHom (vertexIdempotent R r) = y a) ∧
      (∀ a, y a ∈ (@drinAlg R _ n Q D κ P).grading (q - 1 - (P k).deg a)) ∧
      (∀ a, ∑ c, (@drinDelta R _ n Q D κ P k a c) * y c +
        (((P k).deg a).negOnePow : ℤ) • (@drinAlg R _ n Q D κ P).d (y a) = x a) := by
  let A := @drinAlg R _ n Q D κ P
  let T := TwistCol.push (@drinHom R _ n Q D κ P) (P k).toTwistCol
  let xm : (TwistCol.module T).M := (⟨x, fun b ↦ hxL b⟩ : TwistCol.sub T)
  have hxm : xm ∈ (TwistCol.module T).grading ((q - 1) + 1) := fun b ↦ by
    have hd : (q - 1) + 1 - T.deg b = q - (P k).deg b := by
      change (q - 1) + 1 - (P k).deg b = q - (P k).deg b; ring
    exact hd ▸ hxM b
  have hdxm : (TwistCol.module T).d xm = 0 := TwistCol.ent_ext T (funext fun b ↦ by
    rw [TwistCol.ent_d]; exact hdx b)
  obtain ⟨ym, hym, hdym, hymR⟩ := TwistCol.exists_d_eq_right
    (@TwistCol.isAcyclic_of_drinTest R _ n Q D κ P k)
    ((@drinHom R _ n Q D κ P).map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D.degree r))
    (by rw [← map_mul, vertexIdempotent_mul_self])
    (by rw [← (@drinHom R _ n Q D κ P).map_d]; change (@drinInclAlg R _ n Q D κ P)
          (liftDerivation R D.degree D.boundary (vertexIdempotent R r)) = 0
        rw [liftDerivation_vertexIdempotent, map_zero])
    hxm hdxm hxR
  exact ⟨fun a ↦ TwistCol.ent T ym a, fun a ↦ TwistCol.f_ent T ym a, hymR,
    fun a ↦ (TwistCol.mem_grading_iff T).mp hym a, fun a ↦ by
      have h := congrArg (fun z ↦ TwistCol.ent T z a) hdym
      rw [TwistCol.ent_d] at h; exact h⟩

/-- Generic row contraction for a `DrinfeldTest` inside `drinAlg P`. -/
theorem drinRow_contract_gen {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {D : QuiverDGData R (n := n)} {κ : Type} (P : κ → DrinfeldTest D) (k : κ)
    {l : Fin n} {q : ℤ} {x : Fin (P k).size → (@drinAlg R _ n Q D κ P).A}
    (hxL : ∀ a, (@drinHom R _ n Q D κ P).toAlgebraHom (vertexIdempotent R l) * x a = x a)
    (hxR : ∀ a, x a * (@drinHom R _ n Q D κ P).toAlgebraHom (vertexIdempotent R ((P k).v a)) = x a)
    (hxM : ∀ a, x a ∈ (@drinAlg R _ n Q D κ P).grading (q + (P k).deg a))
    (hdx : ∀ c, (@drinAlg R _ n Q D κ P).d (x c) =
      (q.negOnePow : ℤ) • ∑ a, x a * (@drinDelta R _ n Q D κ P k a c)) :
    ∃ y : Fin (P k).size → (@drinAlg R _ n Q D κ P).A,
      (∀ b, (@drinHom R _ n Q D κ P).toAlgebraHom (vertexIdempotent R l) * y b = y b) ∧
      (∀ b, y b * (@drinHom R _ n Q D κ P).toAlgebraHom (vertexIdempotent R ((P k).v b)) = y b) ∧
      (∀ b, y b ∈ (@drinAlg R _ n Q D κ P).grading (q - 1 + (P k).deg b)) ∧
      (∀ b, x b = ∑ c, y c * (@drinDelta R _ n Q D κ P k c b) +
        (q.negOnePow : ℤ) • (@drinAlg R _ n Q D κ P).d (y b)) := by
  let A := @drinAlg R _ n Q D κ P
  let h : Fin (P k).size → Fin (P k).size → A.A :=
    fun a b ↦ @drinGen R _ n Q D κ P k a b
  let δ : Fin (P k).size → Fin (P k).size → A.A :=
    fun a b ↦ @drinDelta R _ n Q D κ P k a b
  let y : Fin (P k).size → A.A := fun b ↦ ∑ a, x a * h a b
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro b
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← mul_assoc, hxL a]
  · intro b
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by
      rw [mul_assoc]
      change x a * (h a b * drinInclAlg P (vertexIdempotent R ((P k).v b))) = _
      rw [@drinInclAlg_vertexIdempotent R _ n Q D κ P ((P k).v b)]
      exact congrArg (x a * ·) (@drinGen_r R _ n Q D κ P k a b)
  · intro b
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    have hm := SetLike.mul_mem_graded (hxM a) (@drinGen_mem R _ n Q D κ P k a b)
    have hd : q + (P k).deg a + ((P k).deg b - (P k).deg a - 1) = q - 1 + (P k).deg b := by ring
    exact hd ▸ hm
  · intro b
    have hdh : ∀ a, ((((P k).deg a).negOnePow : ℤ)) • A.d (h a b) =
        (if a = b then (@drinHom R _ n Q D κ P).toAlgebraHom (vertexIdempotent R ((P k).v a)) else 0) -
        ∑ c, δ a c * h c b - ∑ c, h a c * δ c b := fun a ↦ by
      have hg : A.d (h a b) = @drinGenBoundary R _ n Q D κ P k a b :=
        @drin_d_gen R _ n Q D κ P k a b
      rw [hg]
      change dSign D (P k) a • ((if a = b then dSign D (P k) a • _ else 0) -
        dSign D (P k) a • ∑ c, δ a c * h c b - dSign D (P k) a • ∑ c, h a c * δ c b) = _
      rw [smul_sub, smul_sub, negOnePow_zsmul_zsmul, negOnePow_zsmul_zsmul]
      congr 2
      split_ifs with hab
      · rw [negOnePow_zsmul_zsmul]
        exact (@drinInclAlg_vertexIdempotent R _ n Q D κ P ((P k).v a)).symm
      · exact smul_zero _
    have hdy : A.d (y b) = ∑ a, (A.d (x a) * h a b +
        (q.negOnePow : ℤ) • (x a * ((((P k).deg a).negOnePow : ℤ)) • A.d (h a b))) := by
      dsimp only [y]; rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [DGA.leibniz_left A (hxM a) (h a b), Int.negOnePow_add, Units.val_mul,
        mul_smul, ← mul_smul_comm]
    have hsdy : (q.negOnePow : ℤ) • A.d (y b) =
        (∑ c, ∑ a, x a * δ a c * h c b) + x b -
        (∑ a, ∑ c, x a * δ a c * h c b) - (∑ a, ∑ c, x a * h a c * δ c b) := by
      rw [hdy, Finset.smul_sum]
      have hterm : ∀ a, (q.negOnePow : ℤ) • (A.d (x a) * h a b +
          (q.negOnePow : ℤ) • (x a * ((((P k).deg a).negOnePow : ℤ)) • A.d (h a b))) =
          (∑ c, x c * δ c a * h a b) +
          (if a = b then x a else 0) -
          (∑ c, x a * δ a c * h c b) - (∑ c, x a * h a c * δ c b) := fun a ↦ by
        rw [smul_add, negOnePow_zsmul_zsmul, hdx a, smul_mul_assoc, negOnePow_zsmul_zsmul,
          Finset.sum_mul, hdh a, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
        have hite : x a * (if a = b then (@drinHom R _ n Q D κ P).toAlgebraHom
            (vertexIdempotent R ((P k).v a)) else 0) = if a = b then x a else 0 := by
          split_ifs with hab
          · exact hxR a
          · exact mul_zero _
        rw [hite]; simp_rw [← mul_assoc]; dsimp only [δ]; abel
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    rw [hsdy]
    have hc1 : ∑ c, ∑ a, x a * δ a c * h c b = ∑ a, ∑ c, x a * δ a c * h c b := Finset.sum_comm
    have hc2 : ∑ c, y c * δ c b = ∑ a, ∑ c, x a * h a c * δ c b := by
      dsimp only [y]; simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    rw [hc1, hc2]; abel

variable (R : Type) [CommRing R]

/-- Shorthand for a `DrinfeldTest` in `p1TestsV R true` with explicit quiver instance. -/
abbrev p1TV (k : Fin 10 ⊕ Fin 2) : P1Test R true := p1TestsV R true k

/-- Size of the `k`-th Drinfeld test in `p1TestsV R true`. -/
abbrev p1TVSize (k : Fin 10 ⊕ Fin 2) : ℕ :=
  @DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k)

/-- Shorthand for a Drinfeld generator `h_{k, a, b}` in `vAlg R`. -/
abbrev hV (k : Fin 10 ⊕ Fin 2) (a b : Fin (p1TVSize R k)) : (vAlg R).A :=
  @drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) k a b

/-- Shorthand for a Drinfeld differential entry `δ_{k, j, i}` mapped into `vAlg R`. -/
abbrev δV (k : Fin 10 ⊕ Fin 2) (j i : Fin (p1TVSize R k)) : (vAlg R).A :=
  @drinDelta R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) k j i
/-- Cast an index `i : Fin s` into `Fin (p1TVSize R k)` via `h : p1TVSize R k = s`. -/
abbrev hVCast (k : Fin 10 ⊕ Fin 2) {s : ℕ} (hs : p1TVSize R k = s) (a b : Fin s) : (vAlg R).A :=
  hV R k (Fin.cast hs.symm a) (Fin.cast hs.symm b)

private lemma eV_eq_drin (v : Fin 8) :
    (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
      (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) v) = eV R v := rfl

lemma hV_spec (k : Fin 10 ⊕ Fin 2) (a b : Fin (p1TVSize R k)) :
    VSpec R
      (@DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) a)
      (@DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) b)
      (@DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) b -
       @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) a - 1)
      (hV R k a b) where
  left := by
    rw [← eV_eq_drin R, @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)]
    exact @drinGen_l R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) k a b
  right := by
    rw [← eV_eq_drin R, @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)]
    exact @drinGen_r R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) k a b
  mem := @drinGen_mem R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) k a b

lemma hV_d (k : Fin 10 ⊕ Fin 2) (a b : Fin (p1TVSize R k)) :
    (vAlg R).d (hV R k a b) =
      (if a = b then
        ((@DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) a).negOnePow : ℤ) •
          eV R (@DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) a)
       else 0) -
      ((@DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) a).negOnePow : ℤ) •
        ∑ c, δV R k a c * hV R k c b -
      ((@DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) a).negOnePow : ℤ) •
        ∑ c, hV R k a c * δV R k c b := by
  have h := @drin_d_gen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)
    (p1TestsV R true) k a b
  refine h.trans ?_
  dsimp only [drinGenBoundary, drinDelta, dSign, δV]
  congr 2
  split_ifs with hab
  · congr 1
    rw [← eV_eq_drin R]
    exact (@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)
      (p1TestsV R true) _).symm
  · rfl

/-- Specialized column contraction on `p1TestsV R true k` with a fixed size `s`. -/
theorem p1V_col_contract (k : Fin 10 ⊕ Fin 2) {s : ℕ} (hs : p1TVSize R k = s)
    (v : Fin s → Fin 8) (deg : Fin s → ℤ) (δ : Fin s → Fin s → (vAlg R).A)
    (hv : ∀ i, @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) (Fin.cast hs.symm i) = v i)
    (hdg : ∀ i, @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) (Fin.cast hs.symm i) = deg i)
    (hδ : ∀ j i, δV R k (Fin.cast hs.symm j) (Fin.cast hs.symm i) = δ j i)
    {r : Fin 8} {q : ℤ} (x : Fin s → (vAlg R).A)
    (hx : ∀ b, VSpec R (v b) r (q - deg b) (x b))
    (hdx : ∀ b, ∑ c, δ b c * x c + ((deg b).negOnePow : ℤ) • (vAlg R).d (x b) = 0) :
    ∃ y : Fin s → (vAlg R).A,
      (∀ a, VSpec R (v a) r (q - 1 - deg a) (y a)) ∧
      (∀ a, ∑ c, δ a c * y c + ((deg a).negOnePow : ℤ) • (vAlg R).d (y a) = x a) := by
  let e := Fin.cast hs
  obtain ⟨y, hyL, hyR, hyM, hdy⟩ :=
    @drinCol_contract_gen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)
      (p1TestsV R true) k r q (fun i ↦ x (e i))
      (fun b ↦ by
        have hb : @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k) b = v (e b) := hv (e b)
        change eV R _ * x (e b) = x (e b); rw [hb]; exact (hx (e b)).left)
      (fun b ↦ (hx (e b)).right)
      (fun b ↦ by
        have hb : @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k) b = deg (e b) := hdg (e b)
        change x (e b) ∈ (vAlg R).grading _; rw [hb]; exact (hx (e b)).mem)
      (fun b ↦ by
        have hsum : ∑ c : Fin (p1TVSize R k), δV R k b c * x (e c) = ∑ c : Fin s, δ (e b) c * x c := by
          refine Fintype.sum_equiv (Fin.castOrderIso hs).toEquiv _ _ fun c ↦ ?_
          exact congrArg (· * x (e c)) (hδ (e b) (e c))
        have hdb : @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k) b = deg (e b) := hdg (e b)
        change (∑ c, δV R k b c * x (e c)) + ((@DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true)
          (p1TestsV R true k) b).negOnePow : ℤ) • (vAlg R).d (x (e b)) = 0
        rw [hsum, hdb]; exact hdx (e b))
  let y' : Fin s → (vAlg R).A := fun a ↦ y (Fin.cast hs.symm a)
  refine ⟨y', fun a ↦ ⟨?_, hyR _, ?_⟩, fun a ↦ ?_⟩
  · have ha : @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k) (Fin.cast hs.symm a) = v a := hv a
    have hl := hyL (Fin.cast hs.symm a); change eV R _ * y' a = y' a at hl; rwa [ha] at hl
  · have ha : @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k) (Fin.cast hs.symm a) = deg a := hdg a
    have hm := hyM (Fin.cast hs.symm a); rwa [ha] at hm
  · have hsum : ∑ c : Fin (p1TVSize R k), δV R k (Fin.cast hs.symm a) c * y' (e c) =
        ∑ c : Fin s, δ a c * y' c := by
      refine Fintype.sum_equiv (Fin.castOrderIso hs).toEquiv _ _ fun c ↦ ?_
      exact congrArg (· * y' (e c)) (hδ a (e c))
    have hda : @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k) (Fin.cast hs.symm a) = deg a := hdg a
    have hya := hdy (Fin.cast hs.symm a)
    change (∑ c, δV R k (Fin.cast hs.symm a) c * y' (e c)) +
      ((@DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k) (Fin.cast hs.symm a)).negOnePow : ℤ) •
        (vAlg R).d (y' a) = x a at hya
    rwa [hsum, hda] at hya

/-- Specialized row contraction on `p1TestsV R true k` with a fixed size `s`. -/
theorem p1V_row_contract (k : Fin 10 ⊕ Fin 2) {s : ℕ} (hs : p1TVSize R k = s)
    (v : Fin s → Fin 8) (deg : Fin s → ℤ) (δ : Fin s → Fin s → (vAlg R).A)
    (hv : ∀ i, @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) (Fin.cast hs.symm i) = v i)
    (hdg : ∀ i, @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) (Fin.cast hs.symm i) = deg i)
    (hδ : ∀ j i, δV R k (Fin.cast hs.symm j) (Fin.cast hs.symm i) = δ j i)
    {l : Fin 8} {q : ℤ} (x : Fin s → (vAlg R).A)
    (hx : ∀ a, VSpec R l (v a) (q + deg a) (x a))
    (hdx : ∀ c, (vAlg R).d (x c) = (q.negOnePow : ℤ) • ∑ a, x a * δ a c) :
    ∃ y : Fin s → (vAlg R).A,
      (∀ b, VSpec R l (v b) (q - 1 + deg b) (y b)) ∧
      (∀ b, x b = ∑ c, y c * δ c b + (q.negOnePow : ℤ) • (vAlg R).d (y b)) := by
  let e := Fin.cast hs
  obtain ⟨y, hyL, hyR, hyM, hdy⟩ :=
    @drinRow_contract_gen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)
      (p1TestsV R true) k l q (fun i ↦ x (e i))
      (fun a ↦ (hx (e a)).left)
      (fun a ↦ by
        have ha : @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k) a = v (e a) := hv (e a)
        change x (e a) * eV R _ = x (e a); rw [ha]; exact (hx (e a)).right)
      (fun a ↦ by
        have ha : @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k) a = deg (e a) := hdg (e a)
        change x (e a) ∈ (vAlg R).grading _; rw [ha]; exact (hx (e a)).mem)
      (fun c ↦ by
        have hsum : ∑ a : Fin (p1TVSize R k), x (e a) * δV R k a c = ∑ a : Fin s, x a * δ a (e c) := by
          refine Fintype.sum_equiv (Fin.castOrderIso hs).toEquiv _ _ fun a ↦ ?_
          exact congrArg (x (e a) * ·) (hδ (e a) (e c))
        change (vAlg R).d (x (e c)) = (q.negOnePow : ℤ) • ∑ a, x (e a) * δV R k a c
        rw [hsum]; exact hdx (e c))
  let y' : Fin s → (vAlg R).A := fun b ↦ y (Fin.cast hs.symm b)
  refine ⟨y', fun b ↦ ⟨hyL _, ?_, ?_⟩, fun b ↦ ?_⟩
  · have hb : @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k) (Fin.cast hs.symm b) = v b := hv b
    have hr := hyR (Fin.cast hs.symm b); change y' b * eV R _ = y' b at hr; rwa [hb] at hr
  · have hb : @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k) (Fin.cast hs.symm b) = deg b := hdg b
    have hm := hyM (Fin.cast hs.symm b); rwa [hb] at hm
  · have hsum : ∑ c : Fin (p1TVSize R k), y' (e c) * δV R k c (Fin.cast hs.symm b) =
        ∑ c : Fin s, y' c * δ c b := by
      refine Fintype.sum_equiv (Fin.castOrderIso hs).toEquiv _ _ fun c ↦ ?_
      exact congrArg (y' (e c) * ·) (hδ (e c) b)
    have hdb := hdy (Fin.cast hs.symm b)
    change x b = (∑ c, y' (e c) * δV R k c (Fin.cast hs.symm b)) +
      (q.negOnePow : ℤ) • (vAlg R).d (y' b) at hdb
    rwa [hsum] at hdb

/-- Explicit homotopy inverse `t⁻¹ : 4 ⟶ 5` (`VSpec 5 4 0`) of `t` in `vAlg R`. -/
def tInv : (vAlg R).A := hVCast R (.inl 0) (s := 2) rfl 1 0

/-- Left inverse homotopy `d(tHomL) = t⁻¹ * t - e₅`. -/
def tHomL : (vAlg R).A := hVCast R (.inl 0) (s := 2) rfl 1 1

/-- Right inverse homotopy `d(tHomR) = t * t⁻¹ - e₄`. -/
def tHomR : (vAlg R).A := -hVCast R (.inl 0) (s := 2) rfl 0 0

lemma tInv_spec : VSpec R 5 4 0 (tInv R) := hV_spec R (.inl 0) (Fin.cast rfl (1 : Fin 2)) (Fin.cast rfl (0 : Fin 2))
lemma tHomL_spec : VSpec R 5 5 (-1) (tHomL R) := hV_spec R (.inl 0) (Fin.cast rfl (1 : Fin 2)) (Fin.cast rfl (1 : Fin 2))
lemma tHomR_spec : VSpec R 4 4 (-1) (tHomR R) := (hV_spec R (.inl 0) (Fin.cast rfl (0 : Fin 2)) (Fin.cast rfl (0 : Fin 2))).neg

lemma hV_d_cast (k : Fin 10 ⊕ Fin 2) {s : ℕ} (hs : p1TVSize R k = s)
    (v : Fin s → Fin 8) (deg : Fin s → ℤ) (δ : Fin s → Fin s → (vAlg R).A)
    (hv : ∀ i, @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) (Fin.cast hs.symm i) = v i)
    (hdg : ∀ i, @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) (Fin.cast hs.symm i) = deg i)
    (hδ : ∀ j i, δV R k (Fin.cast hs.symm j) (Fin.cast hs.symm i) = δ j i)
    (a b : Fin s) :
    (vAlg R).d (hVCast R k hs a b) =
      (if a = b then ((deg a).negOnePow : ℤ) • eV R (v a) else 0) -
      ((deg a).negOnePow : ℤ) • ∑ c, δ a c * hVCast R k hs c b -
      ((deg a).negOnePow : ℤ) • ∑ c, hVCast R k hs a c * δ c b := by
  have h := hV_d R k (Fin.cast hs.symm a) (Fin.cast hs.symm b)
  rw [hv a, hdg a] at h
  have hite : (Fin.cast hs.symm a = Fin.cast hs.symm b) ↔ a = b := Fin.cast_inj hs.symm
  simp only [hite] at h
  have hs1 : ∑ c : Fin (p1TVSize R k), δV R k (Fin.cast hs.symm a) c * hV R k c (Fin.cast hs.symm b) =
      ∑ c : Fin s, δ a c * hVCast R k hs c b :=
    Fintype.sum_equiv (Fin.castOrderIso hs).toEquiv _ _ fun c ↦
      congrArg (· * hV R k c (Fin.cast hs.symm b)) (hδ a (Fin.cast hs c))
  have hs2 : ∑ c : Fin (p1TVSize R k), hV R k (Fin.cast hs.symm a) c * δV R k c (Fin.cast hs.symm b) =
      ∑ c : Fin s, hVCast R k hs a c * δ c b :=
    Fintype.sum_equiv (Fin.castOrderIso hs).toEquiv _ _ fun c ↦
      congrArg (hV R k (Fin.cast hs.symm a) c * ·) (hδ (Fin.cast hs c) b)
  rw [hs1, hs2] at h; exact h

private lemma hV_d_tInv (a b : Fin 2) :
    (vAlg R).d (hVCast R (.inl 0) (s := 2) rfl a b) =
      (if a = b then (((![0, -1] : Fin 2 → ℤ) a).negOnePow : ℤ) • eV R ((![4, 5] : Fin 2 → Fin 8) a) else 0) -
      (((![0, -1] : Fin 2 → ℤ) a).negOnePow : ℤ) • ∑ c : Fin 2, (match a.1, c.1 with | 0, 1 => p1V R (at_ R) | _, _ => 0) * hVCast R (.inl 0) (s := 2) rfl c b -
      (((![0, -1] : Fin 2 → ℤ) a).negOnePow : ℤ) • ∑ c : Fin 2, hVCast R (.inl 0) (s := 2) rfl a c * (match c.1, b.1 with | 0, 1 => p1V R (at_ R) | _, _ => 0) :=
  hV_d_cast R (.inl 0) rfl ![4, 5] ![0, -1] (fun j i ↦ match j.1, i.1 with | 0, 1 => p1V R (at_ R) | _, _ => 0)
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R) a b

lemma tInv_d : (vAlg R).d (tInv R) = 0 := by
  unfold tInv; rw [hV_d_tInv, Fin.sum_univ_two, Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte, Fin.val_one, Fin.val_zero, zero_mul, mul_zero, add_zero, smul_zero,
    sub_self]

private lemma np1 : ((Int.negOnePow 1 : ℤˣ) : ℤ) = -1 := by decide
private lemma npm1 : ((Int.negOnePow (-1) : ℤˣ) : ℤ) = -1 := by decide
private lemma np0 : ((Int.negOnePow 0 : ℤˣ) : ℤ) = 1 := by decide

lemma tInv_mul_t : (vAlg R).d (tHomL R) = tInv R * p1V R (at_ R) - eV R 5 := by
  unfold tHomL tInv; rw [hV_d_tInv, Fin.sum_univ_two, Fin.sum_univ_two]
  change ((-1 : ℤ).negOnePow : ℤ) • eV R 5 -
    ((-1 : ℤ).negOnePow : ℤ) • (0 * hVCast R (.inl 0) (s := 2) rfl 0 1 + 0 * hVCast R (.inl 0) (s := 2) rfl 1 1) -
    ((-1 : ℤ).negOnePow : ℤ) • (hVCast R (.inl 0) (s := 2) rfl 1 0 * p1V R (at_ R) + hVCast R (.inl 0) (s := 2) rfl 1 1 * 0) = _
  rw [zero_mul, zero_mul, add_zero, mul_zero, add_zero, smul_zero, sub_zero, npm1,
    neg_one_zsmul, neg_one_zsmul, sub_neg_eq_add]
  abel

lemma t_mul_tInv : (vAlg R).d (tHomR R) = p1V R (at_ R) * tInv R - eV R 4 := by
  unfold tHomR tInv; rw [vd_neg, hV_d_tInv, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [↓reduceIte, Matrix.cons_val_zero, Fin.val_zero, Fin.val_one,
    zero_mul, mul_zero, add_zero, zero_add, smul_zero, sub_zero,
    Int.negOnePow_zero, Units.val_one, one_zsmul, neg_sub]

/-- Pin homotopy in `vAlg R`: `d(η) = g - t`. -/
lemma p1V_d_eta : (vAlg R).d (p1V R (aEta R)) = p1V R (ag R) - p1V R (at_ R) := by
  rw [p1V_d, dP1_aEta, p1V_sub]

/-- Left homotopy inverse of `g` (via the pin `η`): `d(gHomL) = t⁻¹ * g - e₅`. -/
def gHomL : (vAlg R).A := tInv R * p1V R (aEta R) + tHomL R

/-- Right homotopy inverse of `g` (via the pin `η`): `d(gHomR) = g * t⁻¹ - e₄`. -/
def gHomR : (vAlg R).A := p1V R (aEta R) * tInv R + tHomR R

lemma gHomL_spec : VSpec R 5 5 (-1) (gHomL R) :=
  ((tInv_spec R).mul (VSpec.ofHS (hs_aEta R))).cast_deg (by ring) |>.add (tHomL_spec R)

lemma gHomR_spec : VSpec R 4 4 (-1) (gHomR R) :=
  ((VSpec.ofHS (hs_aEta R)).mul (tInv_spec R)).cast_deg (by ring) |>.add (tHomR_spec R)

lemma tInv_mul_g : (vAlg R).d (gHomL R) = tInv R * p1V R (ag R) - eV R 5 := by
  unfold gHomL
  rw [vd_add, vd_mul0_cl R (tInv_spec R).mem (tInv_d R), p1V_d_eta, tInv_mul_t, mul_sub]
  abel

lemma g_mul_tInv : (vAlg R).d (gHomR R) = p1V R (ag R) * tInv R - eV R 4 := by
  unfold gHomR
  rw [vd_add, vd_mul_rcl R (VSpec.ofHS (hs_aEta R)).mem (tInv_d R), p1V_d_eta, t_mul_tInv, sub_mul]
  abel

end DrinContract

/-! ## Section 3: Kronecker restriction and division primitives -/

section Primitives

variable (R : Type) [CommRing R]

/-- A nullhomotopy of a map `(x₁, x₀) : P|_p → W` (where `p` is cut out by `sP : 1 ⟶ 0`),
meaning `d h₁ = x₁` and `d h₀ = x₀ - sP * h₁`. -/
structure PNullAt (r : Fin 8) (sP : (vAlg R).A) (m : ℤ) (x₁ x₀ : (vAlg R).A) : Type where
  h₁ : (vAlg R).A
  h₀ : (vAlg R).A
  h₁_spec : VSpec R 1 r (m - 1) h₁
  h₀_spec : VSpec R 0 r (m - 2) h₀
  dh₁ : (vAlg R).d h₁ = x₁
  dh₀ : (vAlg R).d h₀ = x₀ - sP * h₁

/-- A nullhomotopy of a map `x : W → Q|_p` (where `p` is cut out by `sQ : 7 ⟶ 6`),
meaning `d h₆ = 0` and `d h₇ = x - h₆ * sQ`. -/
structure QNullAt (l : Fin 8) (sQ : (vAlg R).A) (m : ℤ) (x : (vAlg R).A) : Type where
  h₆ : (vAlg R).A
  h₇ : (vAlg R).A
  h₆_spec : VSpec R l 6 m h₆
  h₇_spec : VSpec R l 7 (m - 1) h₇
  dh₆ : (vAlg R).d h₆ = 0
  dh₇ : (vAlg R).d h₇ = x - h₆ * sQ

/-- A nullhomotopy of a map `(x₁, x₀) : P|_p → Q|_q` (cut out by `sP : 1 ⟶ 0` and `sQ : 7 ⟶ 6`). -/
structure PQNullAt (sP sQ : (vAlg R).A) (m : ℤ) (x₁ x₀ : (vAlg R).A) : Type where
  b₁ : (vAlg R).A
  b₀ : (vAlg R).A
  c₁ : (vAlg R).A
  c₀ : (vAlg R).A
  b₁_spec : VSpec R 1 6 m b₁
  b₀_spec : VSpec R 0 6 (m - 1) b₀
  c₁_spec : VSpec R 1 7 (m - 1) c₁
  c₀_spec : VSpec R 0 7 (m - 2) c₀
  db₁ : (vAlg R).d b₁ = 0
  db₀ : (vAlg R).d b₀ = sP * b₁
  dc₁ : (vAlg R).d c₁ = x₁ + b₁ * sQ
  dc₀ : (vAlg R).d c₀ = x₀ + b₀ * sQ - sP * c₁

variable {R}

def PNullAt.add {r : Fin 8} {sP : (vAlg R).A} {m : ℤ} {x₁ x₀ y₁ y₀ : (vAlg R).A}
    (hx : PNullAt R r sP m x₁ x₀) (hy : PNullAt R r sP m y₁ y₀) :
    PNullAt R r sP m (x₁ + y₁) (x₀ + y₀) where
  h₁ := hx.h₁ + hy.h₁
  h₀ := hx.h₀ + hy.h₀
  h₁_spec := hx.h₁_spec.add hy.h₁_spec
  h₀_spec := hx.h₀_spec.add hy.h₀_spec
  dh₁ := by rw [vd_add, hx.dh₁, hy.dh₁]
  dh₀ := by rw [vd_add, hx.dh₀, hy.dh₀, mul_add]; abel

def PNullAt.neg {r : Fin 8} {sP : (vAlg R).A} {m : ℤ} {x₁ x₀ : (vAlg R).A}
    (hx : PNullAt R r sP m x₁ x₀) : PNullAt R r sP m (-x₁) (-x₀) where
  h₁ := -hx.h₁
  h₀ := -hx.h₀
  h₁_spec := hx.h₁_spec.neg
  h₀_spec := hx.h₀_spec.neg
  dh₁ := by rw [vd_neg, hx.dh₁]
  dh₀ := by rw [vd_neg, hx.dh₀, mul_neg]; abel

def PNullAt.sub {r : Fin 8} {sP : (vAlg R).A} {m : ℤ} {x₁ x₀ y₁ y₀ : (vAlg R).A}
    (hx : PNullAt R r sP m x₁ x₀) (hy : PNullAt R r sP m y₁ y₀) :
    PNullAt R r sP m (x₁ - y₁) (x₀ - y₀) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

def PNullAt.congr {r : Fin 8} {sP : (vAlg R).A} {m : ℤ} {x₁ x₀ y₁ y₀ : (vAlg R).A}
    (hx : PNullAt R r sP m x₁ x₀) (h₁ : x₁ = y₁) (h₀ : x₀ = y₀) : PNullAt R r sP m y₁ y₀ :=
  h₁ ▸ h₀ ▸ hx

def PNullAt.mulRight {r r' : Fin 8} {sP : (vAlg R).A} {m : ℤ} {x₁ x₀ z : (vAlg R).A}
    (hx : PNullAt R r sP m x₁ x₀) (hz : VClosed0 R r r' z) :
    PNullAt R r' sP m (x₁ * z) (x₀ * z) where
  h₁ := hx.h₁ * z
  h₀ := hx.h₀ * z
  h₁_spec := (hx.h₁_spec.mul hz.spec).cast_deg (by ring)
  h₀_spec := (hx.h₀_spec.mul hz.spec).cast_deg (by ring)
  dh₁ := by rw [vd_mul_rcl R hx.h₁_spec.mem hz.closed, hx.dh₁]
  dh₀ := by rw [vd_mul_rcl R hx.h₀_spec.mem hz.closed, hx.dh₀, sub_mul, mul_assoc]

/-- Cancel a right factor `z : r' ⟶ r` of degree 0 admitting a right homotopy inverse. -/
def PNullAt.cancelRight {r r' : Fin 8} {sP : (vAlg R).A} {m : ℤ}
    {x₁ x₀ z inv hom : (vAlg R).A}
    (hx₁ : VSpec R 1 r m x₁) (hx₀ : VSpec R 0 r (m - 1) x₀)
    (hdx₁ : (vAlg R).d x₁ = 0) (hdx₀ : (vAlg R).d x₀ = sP * x₁)
    (hinv : VClosed0 R r' r inv) (hhom : VSpec R r r (-1) hom)
    (hdhom : (vAlg R).d hom = z * inv - eV R r)
    (h : PNullAt R r' sP m (x₁ * z) (x₀ * z)) : PNullAt R r sP m x₁ x₀ where
  h₁ := h.h₁ * inv - (m.negOnePow : ℤ) • (x₁ * hom)
  h₀ := h.h₀ * inv + (m.negOnePow : ℤ) • (x₀ * hom)
  h₁_spec := ((h.h₁_spec.mul hinv.spec).cast_deg (by ring)).sub
    ((hx₁.mul hhom).zsmul _ |>.cast_deg (by ring))
  h₀_spec := ((h.h₀_spec.mul hinv.spec).cast_deg (by ring)).add
    ((hx₀.mul hhom).zsmul _ |>.cast_deg (by ring))
  dh₁ := by
    rw [vd_sub, vd_mul_rcl R h.h₁_spec.mem hinv.closed, h.dh₁, vd_zsmul, vd_mul R hx₁.mem,
      hdx₁, zero_mul, zero_add, negOnePow_zsmul_zsmul, hdhom, mul_sub, mul_assoc, hx₁.right]
    abel
  dh₀ := by
    have hs : ((m - 1).negOnePow : ℤ) = -(m.negOnePow : ℤ) := by
      rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
    rw [vd_add, vd_mul_rcl R h.h₀_spec.mem hinv.closed, h.dh₀, vd_zsmul, vd_mul R hx₀.mem,
      hdx₀, hs, neg_smul, smul_add, smul_neg, negOnePow_zsmul_zsmul, hdhom,
      sub_mul, mul_sub, mul_sub, mul_smul_comm, mul_assoc, mul_assoc, mul_assoc,
      hx₀.right]
    abel

def PNullAt.cancelT {sP x₁ x₀ : (vAlg R).A} {m : ℤ}
    (hx₁ : VSpec R 1 4 m x₁) (hx₀ : VSpec R 0 4 (m - 1) x₀)
    (hdx₁ : (vAlg R).d x₁ = 0) (hdx₀ : (vAlg R).d x₀ = sP * x₁)
    (h : PNullAt R 5 sP m (x₁ * p1V R (at_ R)) (x₀ * p1V R (at_ R))) : PNullAt R 4 sP m x₁ x₀ :=
  h.cancelRight hx₁ hx₀ hdx₁ hdx₀ ⟨tInv_spec R, tInv_d R⟩ (tHomR_spec R) (t_mul_tInv R)

def PNullAt.cancelG {sP x₁ x₀ : (vAlg R).A} {m : ℤ}
    (hx₁ : VSpec R 1 4 m x₁) (hx₀ : VSpec R 0 4 (m - 1) x₀)
    (hdx₁ : (vAlg R).d x₁ = 0) (hdx₀ : (vAlg R).d x₀ = sP * x₁)
    (h : PNullAt R 5 sP m (x₁ * p1V R (ag R)) (x₀ * p1V R (ag R))) : PNullAt R 4 sP m x₁ x₀ :=
  h.cancelRight hx₁ hx₀ hdx₁ hdx₀ ⟨tInv_spec R, tInv_d R⟩ (gHomR_spec R) (g_mul_tInv R)

def QNullAt.congr {l : Fin 8} {sQ : (vAlg R).A} {m : ℤ} {x y : (vAlg R).A}
    (hx : QNullAt R l sQ m x) (h : x = y) : QNullAt R l sQ m y := h ▸ hx

def QNullAt.add {l : Fin 8} {sQ : (vAlg R).A} {m : ℤ} {x y : (vAlg R).A}
    (hx : QNullAt R l sQ m x) (hy : QNullAt R l sQ m y) : QNullAt R l sQ m (x + y) where
  h₆ := hx.h₆ + hy.h₆
  h₇ := hx.h₇ + hy.h₇
  h₆_spec := hx.h₆_spec.add hy.h₆_spec
  h₇_spec := hx.h₇_spec.add hy.h₇_spec
  dh₆ := by rw [vd_add, hx.dh₆, hy.dh₆, add_zero]
  dh₇ := by rw [vd_add, hx.dh₇, hy.dh₇, add_mul]; abel

def QNullAt.mulLeft {l' l : Fin 8} {sQ : (vAlg R).A} {m : ℤ} {z x : (vAlg R).A}
    (hz : VClosed0 R l' l z) (hx : QNullAt R l sQ m x) : QNullAt R l' sQ m (z * x) where
  h₆ := z * hx.h₆
  h₇ := z * hx.h₇
  h₆_spec := (hz.spec.mul hx.h₆_spec).cast_deg (by ring)
  h₇_spec := (hz.spec.mul hx.h₇_spec).cast_deg (by ring)
  dh₆ := vd_mul_cl R hz.spec.mem hz.closed hx.dh₆
  dh₇ := by rw [vd_mul0_cl R hz.spec.mem hz.closed, hx.dh₇, mul_sub, mul_assoc]

/-- Cancel a left factor `t` from `QNullAt`. -/
def QNullAt.cancelT {sQ x : (vAlg R).A} (hx : VSpec R 5 7 0 x) (hdx : (vAlg R).d x = 0)
    (h : QNullAt R 4 sQ 0 (p1V R (at_ R) * x)) : QNullAt R 5 sQ 0 x where
  h₆ := tInv R * h.h₆
  h₇ := tInv R * h.h₇ - tHomL R * x
  h₆_spec := (tInv_spec R).mul h.h₆_spec
  h₇_spec := ((tInv_spec R).mul h.h₇_spec).sub ((tHomL_spec R).mul hx |>.cast_deg (by ring))
  dh₆ := vd_mul_cl R (tInv_spec R).mem (tInv_d R) h.dh₆
  dh₇ := by
    rw [vd_sub, vd_mul0_cl R (tInv_spec R).mem (tInv_d R), h.dh₇,
      vd_mul_rcl R (tHomL_spec R).mem hdx, tInv_mul_t, mul_sub, sub_mul, mul_assoc, mul_assoc,
      hx.left]
    abel

def PQNullAt.congr {sP sQ : (vAlg R).A} {m : ℤ} {x₁ x₀ y₁ y₀ : (vAlg R).A}
    (hx : PQNullAt R sP sQ m x₁ x₀) (h₁ : x₁ = y₁) (h₀ : x₀ = y₀) :
    PQNullAt R sP sQ m y₁ y₀ where
  b₁ := hx.b₁; b₀ := hx.b₀; c₁ := hx.c₁; c₀ := hx.c₀
  b₁_spec := hx.b₁_spec; b₀_spec := hx.b₀_spec; c₁_spec := hx.c₁_spec; c₀_spec := hx.c₀_spec
  db₁ := hx.db₁; db₀ := hx.db₀; dc₁ := h₁ ▸ hx.dc₁; dc₀ := h₀ ▸ hx.dc₀

def PQNullAt.add {sP sQ : (vAlg R).A} {m : ℤ} {x₁ x₀ y₁ y₀ : (vAlg R).A}
    (hx : PQNullAt R sP sQ m x₁ x₀) (hy : PQNullAt R sP sQ m y₁ y₀) :
    PQNullAt R sP sQ m (x₁ + y₁) (x₀ + y₀) where
  b₁ := hx.b₁ + hy.b₁
  b₀ := hx.b₀ + hy.b₀
  c₁ := hx.c₁ + hy.c₁
  c₀ := hx.c₀ + hy.c₀
  b₁_spec := hx.b₁_spec.add hy.b₁_spec
  b₀_spec := hx.b₀_spec.add hy.b₀_spec
  c₁_spec := hx.c₁_spec.add hy.c₁_spec
  c₀_spec := hx.c₀_spec.add hy.c₀_spec
  db₁ := by rw [vd_add, hx.db₁, hy.db₁, add_zero]
  db₀ := by rw [vd_add, hx.db₀, hy.db₀, mul_add]
  dc₁ := by rw [vd_add, hx.dc₁, hy.dc₁, add_mul]; abel
  dc₀ := by rw [vd_add, hx.dc₀, hy.dc₀, add_mul, mul_add]; abel

def PQNullAt.neg {sP sQ : (vAlg R).A} {m : ℤ} {x₁ x₀ : (vAlg R).A}
    (hx : PQNullAt R sP sQ m x₁ x₀) : PQNullAt R sP sQ m (-x₁) (-x₀) where
  b₁ := -hx.b₁
  b₀ := -hx.b₀
  c₁ := -hx.c₁
  c₀ := -hx.c₀
  b₁_spec := hx.b₁_spec.neg
  b₀_spec := hx.b₀_spec.neg
  c₁_spec := hx.c₁_spec.neg
  c₀_spec := hx.c₀_spec.neg
  db₁ := by rw [vd_neg, hx.db₁, neg_zero]
  db₀ := by rw [vd_neg, hx.db₀, mul_neg]
  dc₁ := by rw [vd_neg, hx.dc₁, neg_mul]; abel
  dc₀ := by rw [vd_neg, hx.dc₀, neg_mul, mul_neg]; abel

def PQNullAt.sub {sP sQ : (vAlg R).A} {m : ℤ} {x₁ x₀ y₁ y₀ : (vAlg R).A}
    (hx : PQNullAt R sP sQ m x₁ x₀) (hy : PQNullAt R sP sQ m y₁ y₀) :
    PQNullAt R sP sQ m (x₁ - y₁) (x₀ - y₀) where
  b₁ := hx.b₁ - hy.b₁; b₀ := hx.b₀ - hy.b₀; c₁ := hx.c₁ - hy.c₁; c₀ := hx.c₀ - hy.c₀
  b₁_spec := hx.b₁_spec.sub hy.b₁_spec; b₀_spec := hx.b₀_spec.sub hy.b₀_spec
  c₁_spec := hx.c₁_spec.sub hy.c₁_spec; c₀_spec := hx.c₀_spec.sub hy.c₀_spec
  db₁ := by rw [vd_sub, hx.db₁, hy.db₁, sub_zero]
  db₀ := by rw [vd_sub, hx.db₀, hy.db₀, mul_sub]
  dc₁ := by rw [vd_sub, hx.dc₁, hy.dc₁, sub_mul]; abel
  dc₀ := by rw [vd_sub, hx.dc₀, hy.dc₀, sub_mul, mul_sub]; abel

def PQNullAt.ofPNull {r : Fin 8} {sP sQ : (vAlg R).A} {m : ℤ} {x₁ x₀ z : (vAlg R).A}
    (hx : PNullAt R r sP m x₁ x₀) (hz : VClosed0 R r 7 z) :
    PQNullAt R sP sQ m (x₁ * z) (x₀ * z) where
  b₁ := 0; b₀ := 0
  c₁ := hx.h₁ * z; c₀ := hx.h₀ * z
  b₁_spec := VSpec.zero; b₀_spec := VSpec.zero
  c₁_spec := (hx.h₁_spec.mul hz.spec).cast_deg (by ring)
  c₀_spec := (hx.h₀_spec.mul hz.spec).cast_deg (by ring)
  db₁ := vd_zero R
  db₀ := by rw [vd_zero, mul_zero]
  dc₁ := by rw [vd_mul_rcl R hx.h₁_spec.mem hz.closed, hx.dh₁, zero_mul, add_zero]
  dc₀ := by rw [vd_mul_rcl R hx.h₀_spec.mem hz.closed, hx.dh₀, zero_mul, add_zero, sub_mul, mul_assoc]

def PNullAt.ofPNull {r : Fin 8} {sP sQ : (vAlg R).A} {m : ℤ} {x₁ x₀ z : (vAlg R).A}
    (hx : PNullAt R r sP m x₁ x₀) (hz : VClosed0 R r 7 z) :
    PQNullAt R sP sQ m (x₁ * z) (x₀ * z) :=
  PQNullAt.ofPNull hx hz

def PQNullAt.ofQNull {l : Fin 8} {sP sQ : (vAlg R).A} {x₁ x₀ z : (vAlg R).A}
    (hx₁ : VSpec R 1 l 0 x₁) (hx₀ : VSpec R 0 l (-1) x₀)
    (hdx₁ : (vAlg R).d x₁ = 0) (hdx₀ : (vAlg R).d x₀ = sP * x₁)
    (hz : QNullAt R l sQ 0 z) : PQNullAt R sP sQ 0 (x₁ * z) (x₀ * z) where
  b₁ := -(x₁ * hz.h₆)
  b₀ := -(x₀ * hz.h₆)
  c₁ := x₁ * hz.h₇
  c₀ := -(x₀ * hz.h₇)
  b₁_spec := (hx₁.mul hz.h₆_spec).neg
  b₀_spec := (hx₀.mul hz.h₆_spec).neg
  c₁_spec := hx₁.mul hz.h₇_spec
  c₀_spec := (hx₀.mul hz.h₇_spec).neg
  db₁ := by rw [vd_neg, vd_mul_cl R hx₁.mem hdx₁ hz.dh₆, neg_zero]
  db₀ := by rw [vd_neg, vd_mul_rcl R hx₀.mem hz.dh₆, hdx₀, mul_neg, mul_assoc]
  dc₁ := by rw [vd_mul0_cl R hx₁.mem hdx₁, hz.dh₇, mul_sub, neg_mul, mul_assoc]; abel
  dc₀ := by rw [vd_neg, vd_mul_m1 R hx₀.mem, hdx₀, hz.dh₇, mul_sub, neg_mul, mul_assoc, mul_assoc]; abel

def PQNullAt.ofExactRight {l : Fin 8} {sP sQ : (vAlg R).A} {x₁ x₀ z w : (vAlg R).A}
    (hx₁ : VSpec R 1 l 0 x₁) (hx₀ : VSpec R 0 l (-1) x₀)
    (hdx₁ : (vAlg R).d x₁ = 0) (hdx₀ : (vAlg R).d x₀ = sP * x₁)
    (hw : VSpec R l 7 (-1) w) (hdw : (vAlg R).d w = z) :
    PQNullAt R sP sQ 0 (x₁ * z) (x₀ * z) where
  b₁ := 0; b₀ := 0
  c₁ := x₁ * w; c₀ := -(x₀ * w)
  b₁_spec := VSpec.zero; b₀_spec := VSpec.zero
  c₁_spec := hx₁.mul hw
  c₀_spec := (hx₀.mul hw).neg
  db₁ := vd_zero R
  db₀ := by rw [vd_zero, mul_zero]
  dc₁ := by rw [vd_mul0_cl R hx₁.mem hdx₁, hdw, zero_mul, add_zero]
  dc₀ := by rw [vd_neg, vd_mul_m1 R hx₀.mem, hdx₀, hdw, zero_mul, add_zero, mul_assoc]; abel

def PQNullAt.ofPath {sP sQ x₁ x₀ b₁ b₀ c₁ c₀ : pathAlgebra R (P1V true)}
    (hb₁ : Closed0 (withPin := true) R 1 6 b₁) (hb₀ : HasSpec (withPin := true) R 0 6 (-1) b₀)
    (hc₁ : HasSpec (withPin := true) R 1 7 (-1) c₁) (hc₀ : HasSpec (withPin := true) R 0 7 (-2) c₀)
    (hdb₀ : dP1 R b₀ = sP * b₁)
    (hdc₁ : dP1 R c₁ = x₁ + b₁ * sQ)
    (hdc₀ : dP1 R c₀ = x₀ + b₀ * sQ - sP * c₁) :
    PQNullAt R (p1V R sP) (p1V R sQ) 0 (p1V R x₁) (p1V R x₀) where
  b₁ := p1V R b₁; b₀ := p1V R b₀; c₁ := p1V R c₁; c₀ := p1V R c₀
  b₁_spec := VSpec.ofC0 hb₁; b₀_spec := VSpec.ofHS hb₀
  c₁_spec := VSpec.ofHS hc₁; c₀_spec := VSpec.ofHS hc₀
  db₁ := by rw [p1V_d, hb₁.closed, p1V_zero]
  db₀ := by rw [p1V_d, hdb₀, p1V_mul]
  dc₁ := by rw [p1V_d, hdc₁, p1V_add, p1V_mul]
  dc₀ := by rw [p1V_d, hdc₀, p1V_sub, p1V_add, p1V_mul, p1V_mul]

/-- Data certifying that `p1TestsV R true k` is a `mkCone3 0 1 4 sP f₁ f₀` test. -/
structure IsCone3Test (R : Type) [CommRing R] (k : Fin 10 ⊕ Fin 2)
    (sP f₁ f₀ : pathAlgebra R (P1V true)) : Prop where
  size : p1TVSize R k = 3
  v : ∀ i, @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) (Fin.cast size.symm i) =
    (![0, 1, 4] : Fin 3 → Fin 8) i
  deg : ∀ i, @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) (Fin.cast size.symm i) =
    (![1, 0, -1] : Fin 3 → ℤ) i
  δ : ∀ j i, δV R k (Fin.cast size.symm j) (Fin.cast size.symm i) =
    match j.1, i.1 with | 0, 1 => p1V R sP | 1, 2 => p1V R f₁ | 0, 2 => p1V R f₀ | _, _ => 0

/-- Data certifying that `p1TestsV R true k` is a `mkFork3 5 6 7 fQ sQ` test. -/
structure IsFork3Test (R : Type) [CommRing R] (k : Fin 10 ⊕ Fin 2)
    (fQ sQ : pathAlgebra R (P1V true)) : Prop where
  size : p1TVSize R k = 3
  v : ∀ i, @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) (Fin.cast size.symm i) =
    (![5, 6, 7] : Fin 3 → Fin 8) i
  deg : ∀ i, @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TV R k) (Fin.cast size.symm i) =
    (![0, 0, -1] : Fin 3 → ℤ) i
  δ : ∀ j i, δV R k (Fin.cast size.symm j) (Fin.cast size.symm i) =
    match j.1, i.1 with | 0, 2 => p1V R fQ | 1, 2 => p1V R sQ | _, _ => 0

lemma isCone3_p0Zero (R : Type) [CommRing R] :
    IsCone3Test R (.inl 1) (yP R) (pa0 R) (spa0 R) :=
  ⟨rfl, fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl,
   fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R⟩

lemma isCone3_p1Inf (R : Type) [CommRing R] :
    IsCone3Test R (.inl 2) (xP R) (pb1 R) (spb2 R) :=
  ⟨rfl, fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl,
   fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R⟩

lemma isCone3_vZero (R : Type) [CommRing R] :
    IsCone3Test R (.inr 1) (yP R) (pa0 R - aiota1 R * ab R 0)
      (spa0 R - (aiota00 R * abR R 0 - aiotaRY R * ab R 0)) :=
  ⟨rfl, fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl,
   fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R⟩

lemma isFork3_q1Zero (R : Type) [CommRing R] :
    IsFork3Test R (.inl 3) (aq1 R 0 * xQ R) (yQ R) :=
  ⟨rfl, fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl,
   fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R⟩

lemma isFork3_q0Inf (R : Type) [CommRing R] :
    IsFork3Test R (.inl 4) (aq0 R 2 * yQ R) (xQ R) :=
  ⟨rfl, fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl,
   fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R⟩

/-- Factor a map `(b₁, b₀) : P|_p → W` through an acyclic `mkCone3` test `P|_p → E`. -/
theorem cone3_factor {k : Fin 10 ⊕ Fin 2} {sP f₁ f₀ : pathAlgebra R (P1V true)}
    (hk : IsCone3Test R k sP f₁ f₀) {r : Fin 8} {m : ℤ} {b₁ b₀ : (vAlg R).A}
    (hb₁ : VSpec R 1 r m b₁) (hb₀ : VSpec R 0 r (m - 1) b₀)
    (hdb₁ : (vAlg R).d b₁ = 0) (hdb₀ : (vAlg R).d b₀ = p1V R sP * b₁) :
    ∃ (z₂ z₁ z₀ : (vAlg R).A),
      VSpec R 4 r m z₂ ∧ VSpec R 1 r (m - 1) z₁ ∧ VSpec R 0 r (m - 2) z₀ ∧
      (vAlg R).d z₂ = 0 ∧
      b₁ = p1V R f₁ * z₂ + (vAlg R).d z₁ ∧
      b₀ = p1V R f₀ * z₂ + p1V R sP * z₁ + (vAlg R).d z₀ := by
  let x : Fin 3 → (vAlg R).A := fun i ↦ match i.1 with | 0 => b₀ | 1 => b₁ | _ => 0
  obtain ⟨y, hy, hdy⟩ := p1V_col_contract R k hk.size ![0, 1, 4] ![1, 0, -1]
    (fun j i ↦ match j.1, i.1 with | 0, 1 => p1V R sP | 1, 2 => p1V R f₁ | 0, 2 => p1V R f₀ | _, _ => 0)
    hk.v hk.deg hk.δ (r := r) (q := m) x
    (fun b ↦ by
      fin_cases b
      · exact hb₀
      · exact hb₁.cast_deg (by simp)
      · exact VSpec.zero)
    (fun b ↦ by
      fin_cases b
      · rw [Fin.sum_univ_three]
        change 0 * b₀ + p1V R sP * b₁ + p1V R f₀ * 0 + ((1 : ℤ).negOnePow : ℤ) • (vAlg R).d b₀ = 0
        rw [zero_mul, zero_add, mul_zero, add_zero, hdb₀, np1, neg_one_zsmul]; abel
      · rw [Fin.sum_univ_three]
        change 0 * b₀ + 0 * b₁ + p1V R f₁ * 0 + ((0 : ℤ).negOnePow : ℤ) • (vAlg R).d b₁ = 0
        rw [zero_mul, zero_add, zero_mul, zero_add, mul_zero, zero_add, hdb₁, smul_zero]
      · rw [Fin.sum_univ_three]
        change 0 * b₀ + 0 * b₁ + 0 * 0 + ((-1 : ℤ).negOnePow : ℤ) • (vAlg R).d 0 = 0
        rw [zero_mul, zero_add, zero_mul, zero_add, zero_mul, zero_add, vd_zero, smul_zero])
  have h0 := hdy 0; have h1 := hdy 1; have h2 := hdy 2
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, x,
    zero_mul, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg,
    Units.val_neg, Units.val_one, one_zsmul, neg_one_zsmul] at h0 h1 h2
  exact ⟨y 2, y 1, -y 0,
    (hy 2).cast_deg (by dsimp; ring), (hy 1).cast_deg (by dsimp; ring), (hy 0).neg.cast_deg (by dsimp; ring),
    neg_eq_zero.mp h2, h1.symm, by rw [vd_neg, ← h0]; abel⟩

/-- Cancel an acyclic `mkCone3` map `(f₁, f₀) : P|_p → E` from a nullhomotopy of `(f₁ * a, f₀ * a)`. -/
theorem cone3_cancel {k : Fin 10 ⊕ Fin 2} {sP f₁ f₀ : pathAlgebra R (P1V true)}
    (hk : IsCone3Test R k sP f₁ f₀) {r : Fin 8} {m : ℤ} {a c₁ c₀ : (vAlg R).A}
    (ha : VSpec R 4 r m a) (hc₁ : VSpec R 1 r (m - 1) c₁) (hc₀ : VSpec R 0 r (m - 2) c₀)
    (hda : (vAlg R).d a = 0) (hdc₁ : (vAlg R).d c₁ = p1V R f₁ * a)
    (hdc₀ : (vAlg R).d c₀ = p1V R f₀ * a - p1V R sP * c₁) :
    ∃ w : (vAlg R).A, VSpec R 4 r (m - 1) w ∧ (vAlg R).d w = a := by
  let x : Fin 3 → (vAlg R).A := fun i ↦ match i.1 with | 0 => c₀ | 1 => -c₁ | _ => a
  obtain ⟨y, hy, hdy⟩ := p1V_col_contract R k hk.size ![0, 1, 4] ![1, 0, -1]
    (fun j i ↦ match j.1, i.1 with | 0, 1 => p1V R sP | 1, 2 => p1V R f₁ | 0, 2 => p1V R f₀ | _, _ => 0)
    hk.v hk.deg hk.δ (r := r) (q := m - 1) x
    (fun b ↦ by
      fin_cases b
      · exact hc₀.cast_deg (by dsimp; ring)
      · exact hc₁.neg.cast_deg (by dsimp; ring)
      · exact ha.cast_deg (by dsimp; ring))
    (fun b ↦ by
      fin_cases b
      · rw [Fin.sum_univ_three]
        change 0 * c₀ + p1V R sP * (-c₁) + p1V R f₀ * a + ((1 : ℤ).negOnePow : ℤ) • (vAlg R).d c₀ = 0
        rw [zero_mul, zero_add, hdc₀, np1, neg_one_zsmul, mul_neg]; abel
      · rw [Fin.sum_univ_three]
        change 0 * c₀ + 0 * (-c₁) + p1V R f₁ * a + ((0 : ℤ).negOnePow : ℤ) • (vAlg R).d (-c₁) = 0
        rw [zero_mul, zero_add, zero_mul, zero_add, vd_neg, hdc₁, np0, one_zsmul]; abel
      · rw [Fin.sum_univ_three]
        change 0 * c₀ + 0 * (-c₁) + 0 * a + ((-1 : ℤ).negOnePow : ℤ) • (vAlg R).d a = 0
        rw [zero_mul, zero_add, zero_mul, zero_add, zero_mul, zero_add, hda, smul_zero])
  have h2 := hdy 2
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, x,
    zero_mul, add_zero, zero_add, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul] at h2
  exact ⟨-y 2, (hy 2).neg.cast_deg (by dsimp; ring), by rw [vd_neg]; exact h2⟩

/-- Cancel an acyclic `mkCone3` map `(f₁, f₀) : P|_p → E` modulo `sQ` on the right. -/
theorem cone3_cancel_modQ {k : Fin 10 ⊕ Fin 2} {sP f₁ f₀ : pathAlgebra R (P1V true)}
    (hk : IsCone3Test R k sP f₁ f₀) {sQ a : (vAlg R).A} {m : ℤ} (hsQ : VClosed0 R 6 7 sQ)
    (ha : VSpec R 4 7 m a) (hda : (vAlg R).d a = 0)
    (h : PQNullAt R (p1V R sP) sQ m (p1V R f₁ * a) (p1V R f₀ * a)) :
    Nonempty (QNullAt R 4 sQ m a) := by
  obtain ⟨z₂, z₁, z₀, hz₂, hz₁, hz₀, hdz₂, hb₁, hb₀⟩ :=
    cone3_factor hk h.b₁_spec h.b₀_spec h.db₁ h.db₀
  obtain ⟨w, hw, hdw⟩ := cone3_cancel hk
    (a := a + z₂ * sQ) (c₁ := h.c₁ - z₁ * sQ) (c₀ := h.c₀ - z₀ * sQ)
    (ha.add ((hz₂.mul hsQ.spec).cast_deg (by ring)))
    (h.c₁_spec.sub ((hz₁.mul hsQ.spec).cast_deg (by ring)))
    (h.c₀_spec.sub ((hz₀.mul hsQ.spec).cast_deg (by ring)))
    (by rw [vd_add, hda, vd_mul_rcl R hz₂.mem hsQ.closed, hdz₂, zero_mul, add_zero])
    (by rw [vd_sub, h.dc₁, vd_mul_rcl R hz₁.mem hsQ.closed, hb₁, mul_add, add_mul, mul_assoc]; abel)
    (by rw [vd_sub, h.dc₀, vd_mul_rcl R hz₀.mem hsQ.closed, hb₀, mul_add, add_mul, add_mul,
          mul_sub, mul_assoc, mul_assoc]; abel)
  exact ⟨⟨-z₂, w, hz₂.neg, hw, by rw [vd_neg, hdz₂, neg_zero],
    by rw [hdw, neg_mul, sub_neg_eq_add]⟩⟩

/-- Cancel an acyclic `mkFork3` test `H ⊕ Q₀ → Q₁` on a single row cocycle. -/
theorem fork3_cancel_row {k : Fin 10 ⊕ Fin 2} {fQ sQ : pathAlgebra R (P1V true)}
    (hk : IsFork3Test R k fQ sQ) {l : Fin 8} {q : ℤ} {x₀ x₁ x₂ : (vAlg R).A}
    (hx₀ : VSpec R l 5 q x₀) (hx₁ : VSpec R l 6 q x₁) (hx₂ : VSpec R l 7 (q - 1) x₂)
    (hdx₀ : (vAlg R).d x₀ = 0) (hdx₁ : (vAlg R).d x₁ = 0)
    (hdx₂ : (vAlg R).d x₂ = x₀ * p1V R fQ + x₁ * p1V R sQ) :
    ∃ (u₀ u₁ u₂ : (vAlg R).A),
      VSpec R l 5 (q - 1) u₀ ∧ VSpec R l 6 (q - 1) u₁ ∧ VSpec R l 7 (q - 2) u₂ ∧
      (vAlg R).d u₀ = x₀ ∧ (vAlg R).d u₁ = x₁ ∧
      x₂ = u₀ * p1V R fQ + u₁ * p1V R sQ + (vAlg R).d u₂ := by
  let x : Fin 3 → (vAlg R).A := fun i ↦ match i.1 with | 0 => x₀ | 1 => x₁ | _ => (q.negOnePow : ℤ) • x₂
  obtain ⟨y, hy, hdy⟩ := p1V_row_contract R k hk.size ![5, 6, 7] ![0, 0, -1]
    (fun j i ↦ match j.1, i.1 with | 0, 2 => p1V R fQ | 1, 2 => p1V R sQ | _, _ => 0)
    hk.v hk.deg hk.δ (l := l) (q := q) x
    (fun a ↦ by
      fin_cases a
      · exact hx₀.cast_deg (by simp)
      · exact hx₁.cast_deg (by simp)
      · exact (hx₂.zsmul _).cast_deg (by simp; ring))
    (fun c ↦ by
      fin_cases c <;> simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        x, mul_zero, add_zero, smul_zero, hdx₀, hdx₁, vd_zsmul, hdx₂])
  have h0 := hdy 0; have h1 := hdy 1; have h2 := hdy 2
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, x,
    mul_zero, add_zero, zero_add] at h0 h1 h2
  refine ⟨(q.negOnePow : ℤ) • y 0, (q.negOnePow : ℤ) • y 1, y 2,
    (hy 0).zsmul _ |>.cast_deg (by simp), (hy 1).zsmul _ |>.cast_deg (by simp),
    (hy 2).cast_deg (by simp; ring),
    by rw [vd_zsmul]; exact h0.symm, by rw [vd_zsmul]; exact h1.symm, ?_⟩
  have h2' := congrArg ((q.negOnePow : ℤ) • ·) h2
  rw [negOnePow_zsmul_zsmul, smul_add, smul_add, negOnePow_zsmul_zsmul,
    ← smul_mul_assoc, ← smul_mul_assoc] at h2'
  exact h2'

/-- Two-step `mkFork3` cancellation on a `P|_p → Q|_q` nullhomotopy, yielding nullhomotopies
for BOTH the `H`-component `(a₁, a₀)` and the `Q₀`-component `(h.b₁, h.b₀)`. -/
theorem fork3_cancel_PQ {k : Fin 10 ⊕ Fin 2} {fQ sQ : pathAlgebra R (P1V true)}
    (hk : IsFork3Test R k fQ sQ) {sP a₁ a₀ : (vAlg R).A} {m : ℤ} (hsP : VClosed0 R 0 1 sP)
    (ha₁ : VSpec R 1 5 m a₁) (ha₀ : VSpec R 0 5 (m - 1) a₀)
    (hda₁ : (vAlg R).d a₁ = 0) (hda₀ : (vAlg R).d a₀ = sP * a₁)
    (h : PQNullAt R sP (p1V R sQ) m (a₁ * p1V R fQ) (a₀ * p1V R fQ)) :
    Nonempty (PNullAt R 5 sP m a₁ a₀ × PNullAt R 6 sP m h.b₁ h.b₀) := by
  obtain ⟨u₁, v₁, w₁, hu₁, hv₁, hw₁, hdu₁, hdv₁, hc₁⟩ :=
    fork3_cancel_row hk ha₁ h.b₁_spec h.c₁_spec hda₁ h.db₁ h.dc₁
  obtain ⟨u₀, v₀, _, hu₀, hv₀, _, hdu₀, hdv₀, _⟩ :=
    fork3_cancel_row hk (q := m - 1)
      (ha₀.sub ((hsP.spec.mul hu₁).cast_deg (by ring)))
      (h.b₀_spec.sub ((hsP.spec.mul hv₁).cast_deg (by ring)))
      ((h.c₀_spec.add ((hsP.spec.mul hw₁).cast_deg (by ring))).cast_deg (by ring))
      (by rw [vd_sub, hda₀, vd_mul0_cl R hsP.spec.mem hsP.closed, hdu₁, sub_self])
      (by rw [vd_sub, h.db₀, vd_mul0_cl R hsP.spec.mem hsP.closed, hdv₁, sub_self])
      (by rw [vd_add, h.dc₀, vd_mul0_cl R hsP.spec.mem hsP.closed, hc₁,
            sub_mul, sub_mul, mul_add, mul_add, mul_assoc, mul_assoc]; abel)
  exact ⟨⟨⟨u₁, u₀, hu₁, hu₀.cast_deg (by ring), hdu₁, hdu₀⟩,
    ⟨v₁, v₀, hv₁, hv₀.cast_deg (by ring), hdv₁, hdv₀⟩⟩⟩

end Primitives

/-! ## Section 4: Path-algebra helpers and point-`0` restriction identities -/

section ZeroIdentities

variable (R : Type) [CommRing R]

-- Reusable Leibniz wrappers on `pathAlgebra R (P1V true)`
lemma dp_pA (l : P1Label) (hl : l.isPin = false) :
    dP1 R (pA (withPin := true) R l hl) = p1LabelBoundary R l := dP1_pA R l hl

lemma dp_c0_m {j k : P1V true} {x y : pathAlgebra R (P1V true)}
    (hx : Closed0 R j k x) : dP1 R (x * y) = x * dP1 R y := dP1_mul_deg0 R hx.spec hx.closed

lemma dp_m_c0 {j k : P1V true} {d : ℤ} {x y : pathAlgebra R (P1V true)}
    (hx : HasSpec R j k d x) (hdy : dP1 R y = 0) : dP1 R (x * y) = dP1 R x * y :=
  dP1_mul_right_closed R hx hdy

lemma dp_m1 {j k : P1V true} {x y : pathAlgebra R (P1V true)}
    (hx : HasSpec R j k (-1) x) : dP1 R (x * y) = dP1 R x * y - x * dP1 R y :=
  dP1_mul_degNeg1 R hx

/-- Boundary-shift identity for `q₀ t p₀ + q₁ t p₁ = 0` at `k = 0`:
`d(qpK1) = pa0 t q0₀ + pa1 t q0₁ + pb0 t q1₀ + pb1 t q1₁`. -/
def qpK1 : pathAlgebra R (P1V true) :=
  ah1 R * xR R * ar2 R - ah1 R * aaR R 3 * at_ R * aq0 R 2 - ah1 R * abR R 3 * at_ R * aq1 R 2 +
  ar1 R 0 * at_ R * aV R 0 + ar1 R 1 * at_ R * aV R 1 + ar1 R 2 * at_ R * aV R 2 +
  ah1 R * acR R 4 * at_ R * aV R 3

lemma hs_qpK1 : HasSpec (withPin := true) R 1 6 (-1) (qpK1 R) := by
  have hx := ((c0_h1 (withPin := true) R).mul (c0_xR R)).spec
  have hh := (c0_h1 (withPin := true) R).spec
  have ht := (c0_t (withPin := true) R).spec
  refine ((((((hx.mul (HasSpec.ofLabel R .rel2 rfl)).sub
    (((hh.mul (HasSpec.ofLabel R (.abvR 0 3) rfl)).mul ht).mul (c0_aq0 R 2).spec)).sub
    (((hh.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).mul ht).mul (c0_aq1 R 2).spec)).add
    (((HasSpec.ofLabel R (.rel1 0) rfl).mul ht).mul (c0_aV R 0).spec)).add
    (((HasSpec.ofLabel R (.rel1 1) rfl).mul ht).mul (c0_aV R 1).spec)).add
    (((HasSpec.ofLabel R (.rel1 2) rfl).mul ht).mul (c0_aV R 2).spec)).add
    (((hh.mul (HasSpec.ofLabel R (.cR 4) rfl)).mul ht).mul (c0_aV R 3).spec)

lemma d_qpK1 : dP1 R (qpK1 R) =
    pa0 R * at_ R * aq0 R 0 + pa1 R * at_ R * aq0 R 1 +
    pb0 R * at_ R * aq1 R 0 + pb1 R * at_ R * aq1 R 1 := by
  unfold qpK1 pa0 pa1 pb0 pb1
  simp only [map_add, map_sub]
  rw [dp_c0_m R ((c0_h1 R).mul (c0_xR R)),
    dp_m_c0 R ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 0 3) rfl) |>.mul (c0_t R).spec) (c0_aq0 R 2).closed,
    dp_m_c0 R ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 0 3) rfl)) (c0_t R).closed,
    dp_c0_m R (c0_h1 R),
    dp_m_c0 R ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl) |>.mul (c0_t R).spec) (c0_aq1 R 2).closed,
    dp_m_c0 R ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)) (c0_t R).closed,
    dp_c0_m R (c0_h1 R),
    dp_m_c0 R ((HasSpec.ofLabel R (.rel1 0) rfl).mul (c0_t R).spec) (c0_aV R 0).closed,
    dp_m_c0 R (HasSpec.ofLabel R (.rel1 0) rfl) (c0_t R).closed,
    dp_m_c0 R ((HasSpec.ofLabel R (.rel1 1) rfl).mul (c0_t R).spec) (c0_aV R 1).closed,
    dp_m_c0 R (HasSpec.ofLabel R (.rel1 1) rfl) (c0_t R).closed,
    dp_m_c0 R ((HasSpec.ofLabel R (.rel1 2) rfl).mul (c0_t R).spec) (c0_aV R 2).closed,
    dp_m_c0 R (HasSpec.ofLabel R (.rel1 2) rfl) (c0_t R).closed,
    dp_m_c0 R ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 4) rfl) |>.mul (c0_t R).spec) (c0_aV R 3).closed,
    dp_m_c0 R ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 4) rfl)) (c0_t R).closed,
    dp_c0_m R (c0_h1 R)]
  simp only [dP1_ar2, dP1_pA, p1LabelBoundary, dot3, dot4, mul_add, mul_sub, add_mul, sub_mul,
    mul_assoc]
  abel

/-- `u₀ = (b ι)|_0` at `1 ⟶ 4` and its `yP`-syzygy `su₀` at `0 ⟶ 4`. -/
abbrev u0 : pathAlgebra R (P1V true) := aiota1 R * ab R 0
abbrev su0 : pathAlgebra R (P1V true) := aiota00 R * abR R 0 - aiotaRY R * ab R 0

/-- `w₀ = (a ι)|_0` at `1 ⟶ 4` and its `yP`-syzygy `sw₀` at `0 ⟶ 4`. -/
abbrev w0 : pathAlgebra R (P1V true) := aiota1 R * aa R 0
abbrev sw0 : pathAlgebra R (P1V true) := aiota00 R * aaR R 0 - aiotaRY R * aa R 0

lemma c0_u0 : Closed0 R 1 4 (u0 R) := (c0_iota1 R).mul (c0_ab R 0)
lemma c0_w0 : Closed0 R 1 4 (w0 R) := (c0_iota1 R).mul (c0_aa R 0)
lemma hs_su0 : HasSpec R 0 4 (-1) (su0 R) :=
  ((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)).sub
    ((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 0).spec)
lemma hs_sw0 : HasSpec R 0 4 (-1) (sw0 R) :=
  ((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 0 0) rfl)).sub
    ((HasSpec.ofLabel R .iotaRY rfl).mul (c0_aa R 0).spec)

lemma d_su0 : dP1 R (su0 R) = yP R * u0 R := by
  unfold su0 u0
  rw [map_sub, dp_c0_m R (c0_iota00 R), dp_m_c0 R (HasSpec.ofLabel R .iotaRY rfl) (c0_ab R 0).closed,
    dP1_pA, dP1_pA]
  simp only [p1LabelBoundary, sub_mul, mul_assoc]; abel

lemma d_sw0 : dP1 R (sw0 R) = yP R * w0 R := by
  unfold sw0 w0
  rw [map_sub, dp_c0_m R (c0_iota00 R), dp_m_c0 R (HasSpec.ofLabel R .iotaRY rfl) (c0_aa R 0).closed,
    dP1_pA, dP1_pA]
  simp only [p1LabelBoundary, sub_mul, mul_assoc]; abel

/-- Helper: `d(x * s * y)` when `x` is closed deg 0, `s` closed deg 0, `y` arbitrary. -/
lemma dp_c0_c0_m {a b c : P1V true} {x s y : pathAlgebra R (P1V true)}
    (hx : Closed0 R a b x) (hs : Closed0 R b c s) : dP1 R (x * s * y) = x * s * dP1 R y :=
  dp_c0_m R (hx.mul hs)

/-- Helper: `d(x * s * y)` when `x` has deg `-1`, `s` closed deg 0, `y` arbitrary. -/
lemma dp_m1_c0_m {a b c : P1V true} {x s y : pathAlgebra R (P1V true)}
    (hx : HasSpec R a b (-1) x) (hs : Closed0 R b c s) :
    dP1 R (x * s * y) = dP1 R x * s * y - x * s * dP1 R y := by
  rw [dp_m1 R (hx.mul hs.spec), dp_m_c0 R hx hs.closed]

/-- Helper: `d(x * s * y)` when `x` has deg `-1`, `s` closed deg 0, `y` closed deg 0. -/
lemma dp_m1_c0_c0 {a b c e : P1V true} {x s y : pathAlgebra R (P1V true)}
    (hx : HasSpec R a b (-1) x) (hs : Closed0 R b c s) (hy : Closed0 R c e y) :
    dP1 R (x * s * y) = dP1 R x * s * y := by
  rw [dp_m1_c0_m R hx hs, hy.closed, mul_zero, sub_zero]

/-- Helper: `d(x * s * y * z)` when `x` has deg `-1` or `-2` and `s, y, z` are closed deg 0. -/
lemma dp_m_c0_c0_c0 {a b c e f : P1V true} {d : ℤ} {x s y z : pathAlgebra R (P1V true)}
    (hx : HasSpec R a b d x) (hs : Closed0 R b c s) (hy : Closed0 R c e y) (hz : Closed0 R e f z) :
    dP1 R (x * s * y * z) = dP1 R x * s * y * z := by
  rw [dp_m_c0 R ((hx.mul hs.spec).mul hy.spec) hz.closed,
    dp_m_c0 R (hx.mul hs.spec) hy.closed, dp_m_c0 R hx hs.closed]

set_option maxHeartbeats 800000 in
/-- Graph relation `qp = 0` restricted to `0`:
`((pa₀ t q0₀ + pb₀ t q1₀) xQ, (spa₀ t q0₀ + spb₀ t q1₀) xQ)` is nullhomotopic mod `yQ`. -/
def qpZero_pq :
    PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R ((pa0 R * at_ R * aq0 R 0 + pb0 R * at_ R * aq1 R 0) * xQ R))
      (p1V R ((spa0 R * at_ R * aq0 R 0 + spb0 R * at_ R * aq1 R 0) * xQ R)) := by
  let b1 : pathAlgebra R (P1V true) := pa1 R * at_ R * aq0 R 0 + pb1 R * at_ R * aq1 R 0
  let b0 : pathAlgebra R (P1V true) := xP R * qpK1 R - spa1 R * at_ R * aq0 R 0 - spb1 R * at_ R * aq1 R 0 -
    spa2 R * at_ R * aq0 R 1 - spb2 R * at_ R * aq1 R 1
  let c1 : pathAlgebra R (P1V true) := qpK1 R * xQ R + pa1 R * at_ R * aq0R R 0 + pb1 R * at_ R * aq1R R 0
  let c0 : pathAlgebra R (P1V true) := -(ah0 R * ar2 R * xQ R) - xP R * ah1 R * pA R .rel2S rfl +
    spa1 R * at_ R * aq0R R 0 + spa2 R * at_ R * aq0R R 1 +
    spb1 R * at_ R * aq1R R 0 + spb2 R * at_ R * aq1R R 1 -
    pA R (.rel1S 0) rfl * at_ R * aV R 0 * xQ R +
    pA R (.rel1S 1) rfl * at_ R * aV R 1 * xQ R +
    pA R (.rel1S 2) rfl * at_ R * aV R 2 * xQ R +
    pA R (.rel1S 3) rfl * at_ R * aV R 3 * xQ R -
    xP R * ar1 R 0 * at_ R * aVR R 0 -
    xP R * ar1 R 1 * at_ R * aVR R 1 -
    xP R * ar1 R 2 * at_ R * aVR R 2
  have ht := c0_t (withPin := true) R
  have hxQ := c0_xQ (withPin := true) R
  have hxP := c0_xP (withPin := true) R
  have hxh := hxP.mul (c0_h1 (withPin := true) R)
  refine PQNullAt.ofPath (b₁ := b1) (b₀ := b0) (c₁ := c1) (c₀ := c0)
    ((((c0_pa1 R).mul ht).mul (c0_aq0 R 0)).add (((c0_pb1 R).mul ht).mul (c0_aq1 R 0)))
    (by
      exact ((((hxP.spec.mul (hs_qpK1 R)).sub
        (((hs_spa1 R).mul ht.spec).mul (c0_aq0 R 0).spec)).sub
        (((hs_spb1 R).mul ht.spec).mul (c0_aq1 R 0).spec)).sub
        (((hs_spa2 R).mul ht.spec).mul (c0_aq0 R 1).spec)).sub
        (((hs_spb2 R).mul ht.spec).mul (c0_aq1 R 1).spec))
    (by
      refine (((hs_qpK1 R).mul hxQ.spec).add
        (((c0_pa1 R).mul ht).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl))).add
        (((c0_pb1 R).mul ht).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl)))
    (by
      have h1 := (((HasSpec.ofLabel R .h0 rfl).mul (HasSpec.ofLabel R .rel2 rfl)).mul hxQ.spec).neg.sub
        (hxh.spec.mul (HasSpec.ofLabel R .rel2S rfl))
      have h2 := (h1.add (((hs_spa1 R).mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 0) rfl))).add
        (((hs_spa2 R).mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 1) rfl))
      have h3 := (h2.add (((hs_spb1 R).mul ht.spec).mul (HasSpec.ofLabel R (.qR 1 0) rfl))).add
        (((hs_spb2 R).mul ht.spec).mul (HasSpec.ofLabel R (.qR 1 1) rfl))
      have h4 := (h3.sub ((((HasSpec.ofLabel R (.rel1S 0) rfl).mul ht.spec).mul (c0_aV R 0).spec).mul hxQ.spec)).add
        ((((HasSpec.ofLabel R (.rel1S 1) rfl).mul ht.spec).mul (c0_aV R 1).spec).mul hxQ.spec)
      have h5 := (h4.add ((((HasSpec.ofLabel R (.rel1S 2) rfl).mul ht.spec).mul (c0_aV R 2).spec).mul hxQ.spec)).add
        ((((HasSpec.ofLabel R (.rel1S 3) rfl).mul ht.spec).mul (c0_aV R 3).spec).mul hxQ.spec)
      have h6 := (h5.sub (((hxP.spec.mul (HasSpec.ofLabel R (.rel1 0) rfl)).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 0) rfl))).sub
        (((hxP.spec.mul (HasSpec.ofLabel R (.rel1 1) rfl)).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 1) rfl))
      exact h6.sub (((hxP.spec.mul (HasSpec.ofLabel R (.rel1 2) rfl)).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 2) rfl)))
    ?hdb0 ?hdc1 ?hdc0
  case hdb0 =>
    dsimp only [b0, b1]
    simp only [map_sub]
    rw [dp_c0_m R hxP, d_qpK1,
      dp_m1_c0_c0 R (hs_spa1 R) ht (c0_aq0 R 0), dP1_spa1,
      dp_m1_c0_c0 R (hs_spb1 R) ht (c0_aq1 R 0), dP1_spb1,
      dp_m1_c0_c0 R (hs_spa2 R) ht (c0_aq0 R 1), dP1_spa2,
      dp_m1_c0_c0 R (hs_spb2 R) ht (c0_aq1 R 1), dP1_spb2]
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel
  case hdc1 =>
    dsimp only [c1, b1]
    simp only [map_add]
    rw [dp_m_c0 R (hs_qpK1 R) hxQ.closed, d_qpK1,
      dp_c0_c0_m R (c0_pa1 R) ht, dp_c0_c0_m R (c0_pb1 R) ht, dp_pA, dp_pA]
    simp only [p1LabelBoundary, mul_sub, add_mul, mul_assoc]; abel
  case hdc0 =>
    dsimp only [c0, b0, c1]
    simp only [map_add, map_sub, map_neg]
    rw [dp_m_c0 R ((HasSpec.ofLabel R .h0 rfl).mul (HasSpec.ofLabel R .rel2 rfl)) hxQ.closed,
      dp_m1 R (HasSpec.ofLabel R .h0 rfl),
      dp_c0_m R hxh,
      dp_m1_c0_m R (hs_spa1 R) ht, dP1_spa1,
      dp_m1_c0_m R (hs_spa2 R) ht, dP1_spa2,
      dp_m1_c0_m R (hs_spb1 R) ht, dP1_spb1,
      dp_m1_c0_m R (hs_spb2 R) ht, dP1_spb2,
      dp_m_c0_c0_c0 R (HasSpec.ofLabel R (.rel1S 0) rfl) ht (c0_aV R 0) hxQ,
      dp_m_c0_c0_c0 R (HasSpec.ofLabel R (.rel1S 1) rfl) ht (c0_aV R 1) hxQ,
      dp_m_c0_c0_c0 R (HasSpec.ofLabel R (.rel1S 2) rfl) ht (c0_aV R 2) hxQ,
      dp_m_c0_c0_c0 R (HasSpec.ofLabel R (.rel1S 3) rfl) ht (c0_aV R 3) hxQ,
      dp_m1_c0_m R (hxP.spec.mul (HasSpec.ofLabel R (.rel1 0) rfl)) ht, dp_c0_m R hxP,
      dp_m1_c0_m R (hxP.spec.mul (HasSpec.ofLabel R (.rel1 1) rfl)) ht, dp_c0_m R hxP,
      dp_m1_c0_m R (hxP.spec.mul (HasSpec.ofLabel R (.rel1 2) rfl)) ht, dp_c0_m R hxP]
    simp only [dP1_ar2, dP1_ar2S, dP1_pA, p1LabelBoundary, qpK1, dot3, dot4, tele3, tele4,
      pa0, pa1, pb0, pb1, spa0, spa1, spa2, spb0, spb1, spb2,
      mul_add, mul_sub, mul_neg, add_mul, sub_mul, neg_mul, mul_assoc]
    abel

/-- Explicit `yQ`-coefficient `(rel7Z_B1, rel7Z_B0)` in `rel7|_0`, reused for `N|_0`. -/
def rel7Z_B1 : pathAlgebra R (P1V true) :=
  aiota1 R * ab R 1 * at_ R * aq0 R 0 + aiota1 R * ab R 2 * at_ R * aq0 R 1 -
  aN R * ag R * aq1 R 0 + pb1 R * ag R * aq1 R 1

def rel7Z_B0 : pathAlgebra R (P1V true) :=
  ar7_0 R - aiotaRY R * ab R 1 * at_ R * aq0 R 0 - aiota00 R * abR R 1 * at_ R * aq0 R 0 -
  aiotaRY R * ab R 2 * at_ R * aq0 R 1 - aiota00 R * abR R 2 * at_ R * aq0 R 1 -
  aiota00 R * abR R 3 * at_ R * aq0 R 2 - aNR R false * ag R * aq1 R 0 -
  spb1 R * ag R * aq1 R 1

lemma c0_rel7Z_B1 : Closed0 R 1 6 (rel7Z_B1 R) :=
  (((((c0_iota1 R).mul (c0_ab R 1)).mul (c0_t R)).mul (c0_aq0 R 0)).add
    ((((c0_iota1 R).mul (c0_ab R 2)).mul (c0_t R)).mul (c0_aq0 R 1))).sub
    (((c0_aN R).mul (c0_g R)).mul (c0_aq1 R 0)) |>.add
    (((c0_pb1 R).mul (c0_g R)).mul (c0_aq1 R 1))

lemma hs_rel7Z_B0 : HasSpec (withPin := true) R 0 6 (-1) (rel7Z_B0 R) := by
  have ht := (c0_t (withPin := true) R).spec; have hg := (c0_g (withPin := true) R).spec
  refine (((((((HasSpec.ofLabel R .rel7_0 rfl).sub
    ((((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 1).spec).mul ht).mul (c0_aq0 R 0).spec)).sub
    ((((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)).mul ht).mul (c0_aq0 R 0).spec)).sub
    ((((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 2).spec).mul ht).mul (c0_aq0 R 1).spec)).sub
    ((((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)).mul ht).mul (c0_aq0 R 1).spec)).sub
    ((((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).mul ht).mul (c0_aq0 R 2).spec)).sub
    (((HasSpec.ofLabel R (.mnR 1 false) rfl).mul hg).mul (c0_aq1 R 0).spec)).sub
    (((hs_spb1 R).mul hg).mul (c0_aq1 R 1).spec)

/-- Relation 7 restricted to `0`, preserving `(rel7Z_B1, rel7Z_B0)` explicitly. -/
def rel7Zero_pq :
    { h : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
        (p1V R ((u0 R * at_ R * aq0 R 0 + pb0 R * ag R * aq1 R 0) * xQ R))
        (p1V R ((su0 R * at_ R * aq0 R 0 + spb0 R * ag R * aq1 R 0) * xQ R)) //
      h.b₁ = p1V R (rel7Z_B1 R) ∧ h.b₀ = p1V R (rel7Z_B0 R) } := by
  let c1 : pathAlgebra R (P1V true) := ar7_1 R * xQ R + aiota1 R * ab R 1 * at_ R * aq0R R 0 +
    aiota1 R * ab R 2 * at_ R * aq0R R 1 - aN R * ag R * aq1R R 0 + pb1 R * ag R * aq1R R 1
  let c0 : pathAlgebra R (P1V true) := pA R (.rel7S false) rfl +
    aiota00 R * abR R 1 * at_ R * aq0R R 0 + aiotaRY R * ab R 1 * at_ R * aq0R R 0 +
    aiota00 R * abR R 2 * at_ R * aq0R R 1 + aiotaRY R * ab R 2 * at_ R * aq0R R 1 +
    aNR R false * ag R * aq1R R 0
  have ht := c0_t (withPin := true) R; have hg := c0_g (withPin := true) R; have hxQ := c0_xQ (withPin := true) R
  refine ⟨PQNullAt.ofPath (b₁ := rel7Z_B1 R) (b₀ := rel7Z_B0 R) (c₁ := c1) (c₀ := c0)
    (c0_rel7Z_B1 R) (hs_rel7Z_B0 R) ?_ ?_ ?_ ?_ ?_, rfl, rfl⟩
  · refine (((((HasSpec.ofLabel R .rel7_1 rfl).mul hxQ.spec).add
      ((((c0_iota1 R).mul (c0_ab R 1)).mul ht).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl))).add
      ((((c0_iota1 R).mul (c0_ab R 2)).mul ht).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl))).sub
      (((c0_aN R).mul hg).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl))).add
      (((c0_pb1 R).mul hg).spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl))
  · refine (((((HasSpec.ofLabel R (.rel7S false) rfl).add
      ((((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)).mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 0) rfl))).add
      ((((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 1).spec).mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 0) rfl))).add
      ((((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)).mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 1) rfl))).add
      ((((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 2).spec).mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 1) rfl))).add
      (((HasSpec.ofLabel R (.mnR 1 false) rfl).mul hg.spec).mul (HasSpec.ofLabel R (.qR 1 0) rfl))
  · unfold rel7Z_B0 rel7Z_B1
    simp only [map_sub]
    rw [dp_m1_c0_c0 R ((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 1).spec) ht (c0_aq0 R 0),
      dp_m_c0 R (HasSpec.ofLabel R .iotaRY rfl) (c0_ab R 1).closed,
      dp_m1_c0_c0 R ((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)) ht (c0_aq0 R 0),
      dp_c0_m R (c0_iota00 R),
      dp_m1_c0_c0 R ((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 2).spec) ht (c0_aq0 R 1),
      dp_m_c0 R (HasSpec.ofLabel R .iotaRY rfl) (c0_ab R 2).closed,
      dp_m1_c0_c0 R ((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)) ht (c0_aq0 R 1),
      dp_c0_m R (c0_iota00 R),
      dp_m1_c0_c0 R ((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)) ht (c0_aq0 R 2),
      dp_c0_m R (c0_iota00 R),
      dp_m1_c0_c0 R (HasSpec.ofLabel R (.mnR 1 false) rfl) hg (c0_aq1 R 0),
      dp_m1_c0_c0 R (hs_spb1 R) hg (c0_aq1 R 1), dP1_spb1, dp_pA]
    simp only [dP1_pA, p1LabelBoundary, dot3, mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel
  · dsimp only [c1]; unfold rel7Z_B1 u0
    simp only [map_add, map_sub]
    rw [dp_m_c0 R (HasSpec.ofLabel R .rel7_1 rfl) hxQ.closed,
      dp_c0_c0_m R ((c0_iota1 R).mul (c0_ab R 1)) ht,
      dp_c0_c0_m R ((c0_iota1 R).mul (c0_ab R 2)) ht,
      dp_c0_c0_m R (c0_aN R) hg, dp_c0_c0_m R (c0_pb1 R) hg]
    simp only [dP1_pA, p1LabelBoundary, dot3, mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel
  · dsimp only [c0, c1]; unfold rel7Z_B0 su0
    simp only [map_add]
    rw [dp_m1_c0_m R ((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)) ht, dp_c0_m R (c0_iota00 R),
      dp_m1_c0_m R ((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 1).spec) ht,
      dp_m_c0 R (HasSpec.ofLabel R .iotaRY rfl) (c0_ab R 1).closed,
      dp_m1_c0_m R ((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)) ht, dp_c0_m R (c0_iota00 R),
      dp_m1_c0_m R ((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 2).spec) ht,
      dp_m_c0 R (HasSpec.ofLabel R .iotaRY rfl) (c0_ab R 2).closed,
      dp_m1_c0_m R (HasSpec.ofLabel R (.mnR 1 false) rfl) hg]
    simp only [dP1_pA, p1LabelBoundary, dot3, tele3, mul_add, mul_sub, mul_neg,
      add_mul, sub_mul, neg_mul, mul_assoc]
    abel

/-- Relation 2 + Relation 5 (`d₀ = 0`) restricted to `0`:
`((w₀ t q0₀ + u₀ t q1₀) xQ, (sw₀ t q0₀ + su₀ t q1₀) xQ)` is nullhomotopic mod `yQ`. -/
def rel2Zero_pq :
    PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R ((w0 R * at_ R * aq0 R 0 + u0 R * at_ R * aq1 R 0) * xQ R))
      (p1V R ((sw0 R * at_ R * aq0 R 0 + su0 R * at_ R * aq1 R 0) * xQ R)) := by
  let b1 : pathAlgebra R (P1V true) := aiota1 R * aa R 1 * at_ R * aq0 R 0 + aiota1 R * aa R 2 * at_ R * aq0 R 1 +
    aiota1 R * ab R 1 * at_ R * aq1 R 0 + aiota1 R * ab R 2 * at_ R * aq1 R 1 -
    aiota1 R * ac R 1 * at_ R * aV R 0 - aiota1 R * ac R 2 * at_ R * aV R 1 -
    aiota1 R * ac R 3 * at_ R * aV R 2
  let b0 : pathAlgebra R (P1V true) := aiota00 R * xR R * ar2 R -
    (aiotaRY R * aa R 1 + aiota00 R * aaR R 1) * at_ R * aq0 R 0 -
    (aiotaRY R * aa R 2 + aiota00 R * aaR R 2) * at_ R * aq0 R 1 -
    aiota00 R * aaR R 3 * at_ R * aq0 R 2 -
    (aiotaRY R * ab R 1 + aiota00 R * abR R 1) * at_ R * aq1 R 0 -
    (aiotaRY R * ab R 2 + aiota00 R * abR R 2) * at_ R * aq1 R 1 -
    aiota00 R * abR R 3 * at_ R * aq1 R 2 +
    (aiotaRY R * ac R 1 + aiota00 R * acR R 1) * at_ R * aV R 0 +
    (aiotaRY R * ac R 2 + aiota00 R * acR R 2) * at_ R * aV R 1 +
    (aiotaRY R * ac R 3 + aiota00 R * acR R 3) * at_ R * aV R 2 +
    aiota00 R * acR R 4 * at_ R * aV R 3
  let c1 : pathAlgebra R (P1V true) := aiota1 R * ar2 R * xQ R + ar5 R 0 * aV R 0 * xQ R +
    aiota1 R * aa R 1 * at_ R * aq0R R 0 + aiota1 R * aa R 2 * at_ R * aq0R R 1 +
    aiota1 R * ab R 1 * at_ R * aq1R R 0 + aiota1 R * ab R 2 * at_ R * aq1R R 1 -
    aiota1 R * ac R 1 * at_ R * aVR R 0 - aiota1 R * ac R 2 * at_ R * aVR R 1 -
    aiota1 R * ac R 3 * at_ R * aVR R 2
  let c0 : pathAlgebra R (P1V true) := -(aiota00 R * pA R .rel2S rfl) + aiotaRY R * ar2 R * xQ R -
    pA R (.rel5S 0) rfl * aV R 0 * xQ R +
    (aiota00 R * aaR R 1 + aiotaRY R * aa R 1) * at_ R * aq0R R 0 +
    (aiota00 R * aaR R 2 + aiotaRY R * aa R 2) * at_ R * aq0R R 1 +
    (aiota00 R * abR R 1 + aiotaRY R * ab R 1) * at_ R * aq1R R 0 +
    (aiota00 R * abR R 2 + aiotaRY R * ab R 2) * at_ R * aq1R R 1 -
    (aiota00 R * acR R 1 + aiotaRY R * ac R 1) * at_ R * aVR R 0 -
    (aiota00 R * acR R 2 + aiotaRY R * ac R 2) * at_ R * aVR R 1 -
    (aiota00 R * acR R 3 + aiotaRY R * ac R 3) * at_ R * aVR R 2
  have ht := c0_t (withPin := true) R; have hxQ := c0_xQ (withPin := true) R; have hi0 := c0_iota00 (withPin := true) R; have hi1 := c0_iota1 (withPin := true) R
  have hRY := HasSpec.ofLabel (withPin := true) R .iotaRY rfl
  refine PQNullAt.ofPath (b₁ := b1) (b₀ := b0) (c₁ := c1) (c₀ := c0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((((((hi1.mul (c0_aa R 1) |>.mul ht).mul (c0_aq0 R 0)).add
      ((hi1.mul (c0_aa R 2) |>.mul ht).mul (c0_aq0 R 1))).add
      ((hi1.mul (c0_ab R 1) |>.mul ht).mul (c0_aq1 R 0))).add
      ((hi1.mul (c0_ab R 2) |>.mul ht).mul (c0_aq1 R 1))).sub
      ((hi1.mul (c0_ac R 1) |>.mul ht).mul (c0_aV R 0))).sub
      ((hi1.mul (c0_ac R 2) |>.mul ht).mul (c0_aV R 1)) |>.sub
      ((hi1.mul (c0_ac R 3) |>.mul ht).mul (c0_aV R 2))
  · exact (((((((((((hi0.mul (c0_xR R)).spec.mul (HasSpec.ofLabel R .rel2 rfl)).sub
      (((hRY.mul (c0_aa R 1).spec |>.add (hi0.spec.mul (HasSpec.ofLabel R (.abvR 0 1) rfl))).mul ht.spec).mul (c0_aq0 R 0).spec)).sub
      (((hRY.mul (c0_aa R 2).spec |>.add (hi0.spec.mul (HasSpec.ofLabel R (.abvR 0 2) rfl))).mul ht.spec).mul (c0_aq0 R 1).spec)).sub
      (((hi0.spec.mul (HasSpec.ofLabel R (.abvR 0 3) rfl)).mul ht.spec).mul (c0_aq0 R 2).spec)).sub
      (((hRY.mul (c0_ab R 1).spec |>.add (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl))).mul ht.spec).mul (c0_aq1 R 0).spec)).sub
      (((hRY.mul (c0_ab R 2).spec |>.add (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))).mul ht.spec).mul (c0_aq1 R 1).spec)).sub
      (((hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).mul ht.spec).mul (c0_aq1 R 2).spec)).add
      (((hRY.mul (c0_ac R 1).spec |>.add (hi0.spec.mul (HasSpec.ofLabel R (.cR 1) rfl))).mul ht.spec).mul (c0_aV R 0).spec)).add
      (((hRY.mul (c0_ac R 2).spec |>.add (hi0.spec.mul (HasSpec.ofLabel R (.cR 2) rfl))).mul ht.spec).mul (c0_aV R 1).spec)).add
      (((hRY.mul (c0_ac R 3).spec |>.add (hi0.spec.mul (HasSpec.ofLabel R (.cR 3) rfl))).mul ht.spec).mul (c0_aV R 2).spec)).add
      (((hi0.spec.mul (HasSpec.ofLabel R (.cR 4) rfl)).mul ht.spec).mul (c0_aV R 3).spec)
  · exact ((((((((hi1.spec.mul (HasSpec.ofLabel R .rel2 rfl) |>.mul hxQ.spec).add
      (((HasSpec.ofLabel R (.rel5 0) rfl).mul (c0_aV R 0).spec).mul hxQ.spec)).add
      ((hi1.mul (c0_aa R 1) |>.mul ht).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl))).add
      ((hi1.mul (c0_aa R 2) |>.mul ht).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl))).add
      ((hi1.mul (c0_ab R 1) |>.mul ht).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl))).add
      ((hi1.mul (c0_ab R 2) |>.mul ht).spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl))).sub
      ((hi1.mul (c0_ac R 1) |>.mul ht).spec.mul (HasSpec.ofLabel R (.vzR 0 0) rfl))).sub
      ((hi1.mul (c0_ac R 2) |>.mul ht).spec.mul (HasSpec.ofLabel R (.vzR 0 1) rfl))).sub
      ((hi1.mul (c0_ac R 3) |>.mul ht).spec.mul (HasSpec.ofLabel R (.vzR 0 2) rfl))
  · exact (((((((((hi0.spec.mul (HasSpec.ofLabel R .rel2S rfl)).neg.add
      ((hRY.mul (HasSpec.ofLabel R .rel2 rfl)).mul hxQ.spec)).sub
      (((HasSpec.ofLabel R (.rel5S 0) rfl).mul (c0_aV R 0).spec).mul hxQ.spec)).add
      (((hi0.spec.mul (HasSpec.ofLabel R (.abvR 0 1) rfl) |>.add (hRY.mul (c0_aa R 1).spec)).mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 0) rfl))).add
      (((hi0.spec.mul (HasSpec.ofLabel R (.abvR 0 2) rfl) |>.add (hRY.mul (c0_aa R 2).spec)).mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 1) rfl))).add
      (((hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl) |>.add (hRY.mul (c0_ab R 1).spec)).mul ht.spec).mul (HasSpec.ofLabel R (.qR 1 0) rfl))).add
      (((hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl) |>.add (hRY.mul (c0_ab R 2).spec)).mul ht.spec).mul (HasSpec.ofLabel R (.qR 1 1) rfl))).sub
      (((hi0.spec.mul (HasSpec.ofLabel R (.cR 1) rfl) |>.add (hRY.mul (c0_ac R 1).spec)).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 0) rfl))).sub
      (((hi0.spec.mul (HasSpec.ofLabel R (.cR 2) rfl) |>.add (hRY.mul (c0_ac R 2).spec)).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 1) rfl))).sub
      (((hi0.spec.mul (HasSpec.ofLabel R (.cR 3) rfl) |>.add (hRY.mul (c0_ac R 3).spec)).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 2) rfl))
  · have hpair : ∀ (x y : pathAlgebra R (P1V true)) (hx : Closed0 R 3 4 x)
        (hy : HasSpec R 2 4 (-1) y),
        dP1 R (aiotaRY R * x + aiota00 R * y) =
          (aiota00 R * yR R - yP R * aiota1 R) * x + aiota00 R * dP1 R y := fun x y hx hy ↦ by
      rw [map_add, dp_m_c0 R hRY hx.closed, dp_c0_m R hi0, dp_pA]; rfl
    dsimp only [b0, b1]; simp only [map_add, map_sub]
    rw [dp_c0_m R (hi0.mul (c0_xR R)),
      dp_m1_c0_c0 R (hRY.mul (c0_aa R 1).spec |>.add (hi0.spec.mul (HasSpec.ofLabel R (.abvR 0 1) rfl))) ht (c0_aq0 R 0),
      dp_m1_c0_c0 R (hRY.mul (c0_aa R 2).spec |>.add (hi0.spec.mul (HasSpec.ofLabel R (.abvR 0 2) rfl))) ht (c0_aq0 R 1),
      dp_m1_c0_c0 R (hi0.spec.mul (HasSpec.ofLabel R (.abvR 0 3) rfl)) ht (c0_aq0 R 2),
      dp_m1_c0_c0 R (hRY.mul (c0_ab R 1).spec |>.add (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl))) ht (c0_aq1 R 0),
      dp_m1_c0_c0 R (hRY.mul (c0_ab R 2).spec |>.add (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))) ht (c0_aq1 R 1),
      dp_m1_c0_c0 R (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)) ht (c0_aq1 R 2),
      dp_m1_c0_c0 R (hRY.mul (c0_ac R 1).spec |>.add (hi0.spec.mul (HasSpec.ofLabel R (.cR 1) rfl))) ht (c0_aV R 0),
      dp_m1_c0_c0 R (hRY.mul (c0_ac R 2).spec |>.add (hi0.spec.mul (HasSpec.ofLabel R (.cR 2) rfl))) ht (c0_aV R 1),
      dp_m1_c0_c0 R (hRY.mul (c0_ac R 3).spec |>.add (hi0.spec.mul (HasSpec.ofLabel R (.cR 3) rfl))) ht (c0_aV R 2),
      dp_m1_c0_c0 R (hi0.spec.mul (HasSpec.ofLabel R (.cR 4) rfl)) ht (c0_aV R 3),
      hpair _ _ (c0_aa R 1) (HasSpec.ofLabel R (.abvR 0 1) rfl),
      hpair _ _ (c0_aa R 2) (HasSpec.ofLabel R (.abvR 0 2) rfl),
      hpair _ _ (c0_ab R 1) (HasSpec.ofLabel R (.abvR 1 1) rfl),
      hpair _ _ (c0_ab R 2) (HasSpec.ofLabel R (.abvR 1 2) rfl),
      hpair _ _ (c0_ac R 1) (HasSpec.ofLabel R (.cR 1) rfl),
      hpair _ _ (c0_ac R 2) (HasSpec.ofLabel R (.cR 2) rfl),
      hpair _ _ (c0_ac R 3) (HasSpec.ofLabel R (.cR 3) rfl),
      dp_c0_m R hi0, dp_c0_m R hi0, dp_c0_m R hi0]
    simp only [dP1_ar2, dP1_pA, p1LabelBoundary, dot3, dot4, mul_add, mul_sub, add_mul, sub_mul,
      mul_assoc]; abel
  · dsimp only [c1, b1]; unfold w0 u0; simp only [map_add, map_sub]
    rw [dp_m_c0 R (hi1.spec.mul (HasSpec.ofLabel R .rel2 rfl)) hxQ.closed, dp_c0_m R hi1,
      dp_m_c0 R ((HasSpec.ofLabel R (.rel5 0) rfl).mul (c0_aV R 0).spec) hxQ.closed,
      dp_m_c0 R (HasSpec.ofLabel R (.rel5 0) rfl) (c0_aV R 0).closed,
      dp_c0_c0_m R (hi1.mul (c0_aa R 1)) ht, dp_c0_c0_m R (hi1.mul (c0_aa R 2)) ht,
      dp_c0_c0_m R (hi1.mul (c0_ab R 1)) ht, dp_c0_c0_m R (hi1.mul (c0_ab R 2)) ht,
      dp_c0_c0_m R (hi1.mul (c0_ac R 1)) ht, dp_c0_c0_m R (hi1.mul (c0_ac R 2)) ht,
      dp_c0_c0_m R (hi1.mul (c0_ac R 3)) ht]
    simp only [dP1_ar2, dP1_pA, p1LabelBoundary, dot3, dot4, mul_add, mul_sub, add_mul, sub_mul,
      mul_assoc]; abel
  · have hpair' : ∀ (y x : pathAlgebra R (P1V true)) (hy : HasSpec R 2 4 (-1) y)
        (hx : Closed0 R 3 4 x),
        dP1 R (aiota00 R * y + aiotaRY R * x) =
          aiota00 R * dP1 R y + (aiota00 R * yR R - yP R * aiota1 R) * x := fun y x hy hx ↦ by
      rw [map_add, dp_c0_m R hi0, dp_m_c0 R hRY hx.closed, dp_pA]; rfl
    dsimp only [c0, b0, c1]; unfold sw0 su0; simp only [map_add, map_sub, map_neg]
    rw [dp_c0_m R hi0,
      dp_m_c0 R (hRY.mul (HasSpec.ofLabel R .rel2 rfl)) hxQ.closed, dp_m1 R hRY,
      dp_m_c0 R ((HasSpec.ofLabel R (.rel5S 0) rfl).mul (c0_aV R 0).spec) hxQ.closed,
      dp_m_c0 R (HasSpec.ofLabel R (.rel5S 0) rfl) (c0_aV R 0).closed,
      dp_m1_c0_m R (hi0.spec.mul (HasSpec.ofLabel R (.abvR 0 1) rfl) |>.add (hRY.mul (c0_aa R 1).spec)) ht,
      dp_m1_c0_m R (hi0.spec.mul (HasSpec.ofLabel R (.abvR 0 2) rfl) |>.add (hRY.mul (c0_aa R 2).spec)) ht,
      dp_m1_c0_m R (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl) |>.add (hRY.mul (c0_ab R 1).spec)) ht,
      dp_m1_c0_m R (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl) |>.add (hRY.mul (c0_ab R 2).spec)) ht,
      dp_m1_c0_m R (hi0.spec.mul (HasSpec.ofLabel R (.cR 1) rfl) |>.add (hRY.mul (c0_ac R 1).spec)) ht,
      dp_m1_c0_m R (hi0.spec.mul (HasSpec.ofLabel R (.cR 2) rfl) |>.add (hRY.mul (c0_ac R 2).spec)) ht,
      dp_m1_c0_m R (hi0.spec.mul (HasSpec.ofLabel R (.cR 3) rfl) |>.add (hRY.mul (c0_ac R 3).spec)) ht,
      hpair' _ _ (HasSpec.ofLabel R (.abvR 0 1) rfl) (c0_aa R 1),
      hpair' _ _ (HasSpec.ofLabel R (.abvR 0 2) rfl) (c0_aa R 2),
      hpair' _ _ (HasSpec.ofLabel R (.abvR 1 1) rfl) (c0_ab R 1),
      hpair' _ _ (HasSpec.ofLabel R (.abvR 1 2) rfl) (c0_ab R 2),
      hpair' _ _ (HasSpec.ofLabel R (.cR 1) rfl) (c0_ac R 1),
      hpair' _ _ (HasSpec.ofLabel R (.cR 2) rfl) (c0_ac R 2),
      hpair' _ _ (HasSpec.ofLabel R (.cR 3) rfl) (c0_ac R 3)]
    simp only [dP1_ar2, dP1_ar2S, dP1_pA, p1LabelBoundary, dot3, dot4, tele3, tele4,
      mul_add, mul_sub, mul_neg, add_mul, sub_mul, neg_mul, mul_assoc]
    abel

/-- Relation 4 (`q t α = β t p`) restricted to `0`. -/
def rel4Zero_pq :
    PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R ((aM R * at_ R * aq0 R 0 + aN R * at_ R * aq1 R 0 -
        pa0 R * at_ R * aV R 0 + pb0 R * at_ R * aZ R 0) * xQ R))
      (p1V R ((aMR R false * at_ R * aq0 R 0 + aNR R false * at_ R * aq1 R 0 -
        spa0 R * at_ R * aV R 0 + spb0 R * at_ R * aZ R 0) * xQ R)) := by
  let b1 : pathAlgebra R (P1V true) := -(pa1 R * at_ R * aV R 0) + pb1 R * at_ R * aZ R 0
  let b0 : pathAlgebra R (P1V true) := xP R * ar4 R 0 + spa1 R * at_ R * aV R 0 - spb1 R * at_ R * aZ R 0 +
    spa2 R * at_ R * aV R 1 - spb2 R * at_ R * aZ R 1 -
    aMR R true * at_ R * aq0 R 0 - aNR R true * at_ R * aq1 R 0
  let c1 : pathAlgebra R (P1V true) := ar4 R 0 * xQ R - pa1 R * at_ R * aVR R 0 + pb1 R * at_ R * aZR R 0
  let c0 : pathAlgebra R (P1V true) := xP R * ar4S R 0 - ar4U R 0 * xQ R +
    aMR R true * at_ R * aq0R R 0 + aNR R true * at_ R * aq1R R 0 -
    spa1 R * at_ R * aVR R 0 - spa2 R * at_ R * aVR R 1 +
    spb1 R * at_ R * aZR R 0 + spb2 R * at_ R * aZR R 1
  have ht := c0_t (withPin := true) R; have hxP := c0_xP (withPin := true) R; have hxQ := c0_xQ (withPin := true) R
  refine PQNullAt.ofPath (b₁ := b1) (b₀ := b0) (c₁ := c1) (c₀ := c0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (((c0_pa1 R).mul ht).mul (c0_aV R 0)).neg.add (((c0_pb1 R).mul ht).mul (c0_aZ R 0))
  · exact ((((((hxP.spec.mul (HasSpec.ofLabel R (.rel4 0) rfl)).add
      (((hs_spa1 R).mul ht.spec).mul (c0_aV R 0).spec)).sub
      (((hs_spb1 R).mul ht.spec).mul (c0_aZ R 0).spec)).add
      (((hs_spa2 R).mul ht.spec).mul (c0_aV R 1).spec)).sub
      (((hs_spb2 R).mul ht.spec).mul (c0_aZ R 1).spec)).sub
      (((HasSpec.ofLabel R (.mnR 0 true) rfl).mul ht.spec).mul (c0_aq0 R 0).spec)).sub
      (((HasSpec.ofLabel R (.mnR 1 true) rfl).mul ht.spec).mul (c0_aq1 R 0).spec)
  · exact (((HasSpec.ofLabel R (.rel4 0) rfl).mul hxQ.spec).sub
      (((c0_pa1 R).mul ht).spec.mul (HasSpec.ofLabel R (.vzR 0 0) rfl))).add
      (((c0_pb1 R).mul ht).spec.mul (HasSpec.ofLabel R (.vzR 1 0) rfl))
  · exact (((((((hxP.spec.mul (HasSpec.ofLabel R (.rel4S 0) rfl)).sub
      ((HasSpec.ofLabel R (.rel4U 0) rfl).mul hxQ.spec)).add
      (((HasSpec.ofLabel R (.mnR 0 true) rfl).mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 0) rfl))).add
      (((HasSpec.ofLabel R (.mnR 1 true) rfl).mul ht.spec).mul (HasSpec.ofLabel R (.qR 1 0) rfl))).sub
      (((hs_spa1 R).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 0) rfl))).sub
      (((hs_spa2 R).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 1) rfl))).add
      (((hs_spb1 R).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 1 0) rfl))).add
      (((hs_spb2 R).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 1 1) rfl))
  · dsimp only [b0, b1]; simp only [map_add, map_sub]
    rw [dp_c0_m R hxP,
      dp_m1_c0_c0 R (hs_spa1 R) ht (c0_aV R 0), dP1_spa1,
      dp_m1_c0_c0 R (hs_spb1 R) ht (c0_aZ R 0), dP1_spb1,
      dp_m1_c0_c0 R (hs_spa2 R) ht (c0_aV R 1), dP1_spa2,
      dp_m1_c0_c0 R (hs_spb2 R) ht (c0_aZ R 1), dP1_spb2,
      dp_m1_c0_c0 R (HasSpec.ofLabel R (.mnR 0 true) rfl) ht (c0_aq0 R 0),
      dp_m1_c0_c0 R (HasSpec.ofLabel R (.mnR 1 true) rfl) ht (c0_aq1 R 0), dp_pA]
    simp only [dP1_pA, p1LabelBoundary, lhs4, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      mul_add, mul_sub, mul_neg, add_mul, sub_mul, mul_assoc]; abel
  · dsimp only [c1, b1]; simp only [map_add, map_sub]
    rw [dp_m_c0 R (HasSpec.ofLabel R (.rel4 0) rfl) hxQ.closed,
      dp_c0_c0_m R (c0_pa1 R) ht, dp_c0_c0_m R (c0_pb1 R) ht]
    simp only [dP1_pA, p1LabelBoundary, lhs4, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      mul_sub, add_mul, sub_mul, neg_mul, mul_assoc]; abel
  · dsimp only [c0, b0, c1]; simp only [map_add, map_sub]
    rw [dp_c0_m R hxP, dp_m_c0 R (HasSpec.ofLabel R (.rel4U 0) rfl) hxQ.closed,
      dp_m1_c0_m R (HasSpec.ofLabel R (.mnR 0 true) rfl) ht,
      dp_m1_c0_m R (HasSpec.ofLabel R (.mnR 1 true) rfl) ht,
      dp_m1_c0_m R (hs_spa1 R) ht, dP1_spa1,
      dp_m1_c0_m R (hs_spa2 R) ht, dP1_spa2,
      dp_m1_c0_m R (hs_spb1 R) ht, dP1_spb1,
      dp_m1_c0_m R (hs_spb2 R) ht, dP1_spb2]
    simp only [dP1_pA, p1LabelBoundary, corrS4, corrU4, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, mul_add, mul_sub, mul_neg, add_mul, sub_mul, neg_mul, mul_assoc]; abel

set_option maxHeartbeats 800000 in
/-- Explicit decomposition of `rel7Z_B1 * xQ` and `rel7Z_B0 * xQ` using `ar7S true`,
isolating `(-aN g q1₀ xQ, -aNR_Y g q1₀ xQ)` modulo `yQ` and `q0₀ xQ`. -/
private def rel7Z_lin_pq (hq0 : QNullAt R 5 (p1V R (yQ R)) 0 (p1V R (aq0 R 0 * xQ R)))
    (hB : PNullAt R 6 (p1V R (yP R)) 0 (p1V R (rel7Z_B1 R)) (p1V R (rel7Z_B0 R))) :
    PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (-(aN R * ag R * aq1 R 0 * xQ R)))
      (p1V R (-(aNR R false * ag R * aq1 R 0 * xQ R))) := by
  let q1 : pathAlgebra R (P1V true) := aiota1 R * ab R 1
  let q0 : pathAlgebra R (P1V true) := aiotaR0 R * ab R 0 + aiota01 R * abR R 0 - aiotaRY R * ab R 1 - aiota00 R * abR R 1
  have ht := c0_t (withPin := true) R; have hg := c0_g (withPin := true) R; have hxQ := c0_xQ (withPin := true) R; have hi0 := c0_iota00 (withPin := true) R
  have hi01 := c0_iota01 (withPin := true) R; have hi1 := c0_iota1 (withPin := true) R; have hxP := c0_xP (withPin := true) R
  have hR0 := HasSpec.ofLabel (withPin := true) R .iotaR0 rfl
  have hRX := HasSpec.ofLabel (withPin := true) R .iotaRX rfl
  have hRY := HasSpec.ofLabel (withPin := true) R .iotaRY rfl
  have hq0_spec : HasSpec R 0 4 (-1) q0 :=
    (((hR0.mul (c0_ab R 0).spec).add (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl))).sub
      (hRY.mul (c0_ab R 1).spec)).sub (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl))
  have hd_q0 : dP1 R q0 = yP R * q1 := by
    dsimp only [q0, q1]; simp only [map_add, map_sub]
    rw [dp_m_c0 R hR0 (c0_ab R 0).closed, dp_c0_m R hi01,
      dp_m_c0 R hRY (c0_ab R 1).closed, dp_c0_m R hi0]
    simp only [dP1_pA, p1LabelBoundary, mul_sub, sub_mul, mul_assoc]; abel
  let e1 : pathAlgebra R (P1V true) := aiota1 R * ab R 2 * at_ R * aq0 R 0 + pb1 R * ag R * aq1 R 0
  let e0 : pathAlgebra R (P1V true) := xP R * ar7_1 R +
    (aiotaR0 R * ab R 1 - aiota01 R * abR R 1 - aiotaRY R * ab R 2 - aiota00 R * abR R 2) * at_ R * aq0 R 0 +
    (aiotaR0 R * ab R 2 - aiota01 R * abR R 2 - aiota00 R * abR R 3) * at_ R * aq0 R 1 -
    aiota01 R * abR R 3 * at_ R * aq0 R 2 +
    aiotaRX R * dot3 R (ab R) (at_ R) (aq0 R) +
    aNR R true * ag R * aq1 R 1 - spb2 R * ag R * aq1 R 2 - spb1 R * ag R * aq1 R 0
  let d1 : pathAlgebra R (P1V true) := -(aiota1 R * ab R 2 * at_ R * aq0R R 0) - pb1 R * ag R * aq1R R 0
  let d0 : pathAlgebra R (P1V true) := pA R (.rel7S true) rfl +
    (aiotaR0 R * ab R 1 - aiota01 R * abR R 1 - aiotaRY R * ab R 2 - aiota00 R * abR R 2) * at_ R * aq0R R 0 +
    (aiotaR0 R * ab R 2 - aiota01 R * abR R 2 - aiota00 R * abR R 3) * at_ R * aq0R R 1 -
    spb1 R * ag R * aq1R R 0
  -- Check path-algebra identity: `d(d1) = (q1 t q0₀ xQ - aN g q1₀ xQ) + e1 yQ - rel7Z_B1 xQ`
  have hd_d1 : dP1 R (-d1) =
      (q1 * at_ R * aq0 R 0 - aN R * ag R * aq1 R 0) * xQ R - rel7Z_B1 R * xQ R + e1 * yQ R := by
    dsimp only [d1, q1, e1]; unfold rel7Z_B1
    simp only [map_neg, map_sub, neg_sub, neg_neg]
    rw [dp_c0_c0_m R (hi1.mul (c0_ab R 2)) ht, dp_c0_c0_m R (c0_pb1 R) hg]
    simp only [dP1_pA, p1LabelBoundary, mul_sub, add_mul, sub_mul, mul_assoc]; abel
  have hd_e0 : dP1 R e0 = yP R * e1 := by
    dsimp only [e0, e1]; simp only [map_add, map_sub]
    have hdot_cl : dP1 R (dot3 R (ab (withPin := true) R) (at_ R) (aq0 R)) = 0 := by
      exact ((((c0_ab (withPin := true) R 0).mul ht).mul (c0_aq0 R 0)).add
        (((c0_ab (withPin := true) R 1).mul ht).mul (c0_aq0 R 1)) |>.add
        (((c0_ab (withPin := true) R 2).mul ht).mul (c0_aq0 R 2))).closed
    rw [dp_c0_m R hxP,
      dp_m1_c0_c0 R ((((hR0.mul (c0_ab R 1).spec).sub (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl))).sub
        (hRY.mul (c0_ab R 2).spec)).sub (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))) ht (c0_aq0 R 0),
      dp_m1_c0_c0 R (((hR0.mul (c0_ab R 2).spec).sub (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))).sub
        (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl))) ht (c0_aq0 R 1),
      dp_m1_c0_c0 R (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)) ht (c0_aq0 R 2),
      dp_m_c0 R hRX hdot_cl,
      dp_m1_c0_c0 R (HasSpec.ofLabel R (.mnR 1 true) rfl) hg (c0_aq1 R 1),
      dp_m1_c0_c0 R (hs_spb2 R) hg (c0_aq1 R 2), dP1_spb2,
      dp_m1_c0_c0 R (hs_spb1 R) hg (c0_aq1 R 0), dP1_spb1]
    simp only [map_sub]
    rw [dp_m_c0 R hR0 (c0_ab R 1).closed, dp_c0_m R hi01,
      dp_m_c0 R hRY (c0_ab R 2).closed, dp_c0_m R hi0,
      dp_m_c0 R hR0 (c0_ab R 2).closed, dp_c0_m R hi01, dp_c0_m R hi0, dp_c0_m R hi01]
    simp only [dP1_pA, p1LabelBoundary, dot3, mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel
  have hd_d0 : dP1 R (-d0) =
      (q0 * at_ R * aq0 R 0 - aNR R false * ag R * aq1 R 0) * xQ R - rel7Z_B0 R * xQ R +
      e0 * yQ R - yP R * (-d1) := by
    dsimp only [d0, d1, q0, e0]; unfold rel7Z_B0
    simp only [map_neg, map_add, map_sub]
    rw [dp_m1_c0_m R ((((hR0.mul (c0_ab R 1).spec).sub (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl))).sub
        (hRY.mul (c0_ab R 2).spec)).sub (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))) ht,
      dp_m1_c0_m R (((hR0.mul (c0_ab R 2).spec).sub (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))).sub
        (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl))) ht,
      dp_m1_c0_m R (hs_spb1 R) hg, dP1_spb1]
    simp only [map_sub]
    rw [dp_m_c0 R hR0 (c0_ab R 1).closed, dp_c0_m R hi01,
      dp_m_c0 R hRY (c0_ab R 2).closed, dp_c0_m R hi0,
      dp_m_c0 R hR0 (c0_ab R 2).closed, dp_c0_m R hi01, dp_c0_m R hi0]
    simp only [dP1_pA, p1LabelBoundary, dot3, tele3, mul_add, mul_sub, mul_neg,
      add_mul, sub_mul, neg_mul, mul_assoc]; abel
  have hbase : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R ((q1 * at_ R * aq0 R 0 - aN R * ag R * aq1 R 0) * xQ R - rel7Z_B1 R * xQ R))
      (p1V R ((q0 * at_ R * aq0 R 0 - aNR R false * ag R * aq1 R 0) * xQ R - rel7Z_B0 R * xQ R)) :=
    PQNullAt.ofPath
      (b₁ := e1) (b₀ := e0) (c₁ := -d1) (c₀ := -d0)
      ((((hi1.mul (c0_ab R 2)).mul ht).mul (c0_aq0 R 0)).add (((c0_pb1 R).mul hg).mul (c0_aq1 R 0)))
      (by
        have k1 := (((hR0.mul (c0_ab R 1).spec).sub (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl))).sub
          (hRY.mul (c0_ab R 2).spec)).sub (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))
        have k2 := ((hR0.mul (c0_ab R 2).spec).sub (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))).sub
          (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl))
        have hdot := ((((c0_ab (withPin := true) R 0).mul ht).mul (c0_aq0 R 0)).add
          (((c0_ab (withPin := true) R 1).mul ht).mul (c0_aq0 R 1))).add
          (((c0_ab (withPin := true) R 2).mul ht).mul (c0_aq0 R 2))
        have s1 := ((hxP.spec.mul (HasSpec.ofLabel R .rel7_1 rfl)).add
          ((k1.mul ht.spec).mul (c0_aq0 R 0).spec)).add ((k2.mul ht.spec).mul (c0_aq0 R 1).spec)
        have s2 := (s1.sub (((hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).mul ht.spec).mul (c0_aq0 R 2).spec)).add
          (hRX.mul hdot.spec)
        exact ((s2.add (((HasSpec.ofLabel R (.mnR 1 true) rfl).mul hg.spec).mul (c0_aq1 R 1).spec)).sub
          (((hs_spb2 R).mul hg.spec).mul (c0_aq1 R 2).spec)).sub
          (((hs_spb1 R).mul hg.spec).mul (c0_aq1 R 0).spec))
      ((((hi1.mul (c0_ab R 2) |>.mul ht).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl)).neg.sub
        (((c0_pb1 R).mul hg).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl))).neg)
      (by
        have k1 := (((hR0.mul (c0_ab R 1).spec).sub (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl))).sub
          (hRY.mul (c0_ab R 2).spec)).sub (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))
        have k2 := ((hR0.mul (c0_ab R 2).spec).sub (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))).sub
          (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl))
        exact ((((HasSpec.ofLabel R (.rel7S true) rfl).add
          ((k1.mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 0) rfl))).add
          ((k2.mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 1) rfl))).sub
          (((hs_spb1 R).mul hg.spec).mul (HasSpec.ofLabel R (.qR 1 0) rfl))).neg)
      hd_e0 hd_d1 hd_d0
  have hB' : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (rel7Z_B1 R * xQ R)) (p1V R (rel7Z_B0 R * xQ R)) :=
    (hB.ofPNull (VClosed0.ofC0 hxQ)).congr (p1V_mul R _ _).symm (p1V_mul R _ _).symm
  have hq : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (q1 * at_ R * aq0 R 0 * xQ R)) (p1V R (q0 * at_ R * aq0 R 0 * xQ R)) := by
    have h := PQNullAt.ofQNull (sP := p1V R (yP R))
      (VSpec.ofC0 ((hi1.mul (c0_ab R 1)).mul ht))
      (VSpec.ofHS (hq0_spec.mul ht.spec))
      (by rw [p1V_d, ((hi1.mul (c0_ab R 1)).mul ht).closed, p1V_zero])
      (by rw [p1V_d, dp_m_c0 R hq0_spec ht.closed, hd_q0, mul_assoc, p1V_mul])
      hq0
    exact h.congr (by dsimp only [q1]; simp only [p1V_mul, mul_assoc]) (by simp only [p1V_mul, mul_assoc])
  exact ((hbase.add hB').sub hq).congr
    (by simp only [p1V_sub, p1V_add, p1V_neg, sub_mul, p1V_mul, mul_assoc]; abel)
    (by simp only [p1V_sub, p1V_add, p1V_neg, sub_mul, p1V_mul, mul_assoc]; abel)

end ZeroIdentities

/-! ## Section 5: `PredZeroData` and existence (Proposition 3.9, Step 2) -/

section PredZero

variable (R : Type) [CommRing R]

/-- All five point-`0` (`Y = 0`) division nullhomotopies of Proposition 3.9, Step 2,
inside `vAlg R = p1LocV R true`. -/
structure PredZeroData : Type where
  /-- Nullhomotopy of `p₁|_0 = (pb0, spb0)`. -/
  p1 : PNullAt R 4 (p1V R (yP R)) 0 (p1V R (pb0 R)) (p1V R (spb0 R))
  /-- Nullhomotopy of `q₀|_0 = aq0 0 * xQ`. -/
  q0 : QNullAt R 5 (p1V R (yQ R)) 0 (p1V R (aq0 R 0 * xQ R))
  /-- Nullhomotopy of `u|_0 = (iota1 * b 0, iota00 * bR 0 - iotaRY * b 0)`. -/
  u : PNullAt R 4 (p1V R (yP R)) 0 (p1V R (u0 R)) (p1V R (su0 R))
  /-- Nullhomotopy of `N|_0 = (aN, aNR false)`. -/
  n : PNullAt R 4 (p1V R (yP R)) 0 (p1V R (aN R)) (p1V R (aNR R false))
  /-- Nullhomotopy of `V|_0 = aV 0 * xQ`. -/
  v : QNullAt R 5 (p1V R (yQ R)) 0 (p1V R (aV R 0 * xQ R))

/-- **Proposition 3.9, Step 2**: all five point-`0` nullhomotopies exist in `p1LocV R true`. -/
theorem exists_predZeroData : Nonempty (PredZeroData R) := by
  have hyP : VClosed0 R 0 1 (p1V R (yP R)) := VClosed0.ofC0 (c0_yP R)
  have hyQ : VClosed0 R 6 7 (p1V R (yQ R)) := VClosed0.ofC0 (c0_yQ R)
  have hxQ : VClosed0 R 6 7 (p1V R (xQ R)) := VClosed0.ofC0 (c0_xQ R)
  have ht : VClosed0 R 4 5 (p1V R (at_ R)) := VClosed0.ofC0 (c0_t R)
  have hpa0 : VClosed0 R 1 4 (p1V R (pa0 R)) := VClosed0.ofC0 (c0_pa0 R)
  have hpb0 : VClosed0 R 1 4 (p1V R (pb0 R)) := VClosed0.ofC0 (c0_pb0 R)
  have hu0 : VClosed0 R 1 4 (p1V R (u0 R)) := VClosed0.ofC0 (c0_u0 R)
  have hspa0 : VSpec R 0 4 (-1) (p1V R (spa0 R)) := VSpec.ofHS (hs_spa0 R)
  have hspb0 : VSpec R 0 4 (-1) (p1V R (spb0 R)) := VSpec.ofHS (hs_spb0 R)
  have hsu0 : VSpec R 0 4 (-1) (p1V R (su0 R)) := VSpec.ofHS (hs_su0 R)
  have hd_spa0 : (vAlg R).d (p1V R (spa0 R)) = p1V R (yP R) * p1V R (pa0 R) := by
    rw [p1V_d, dP1_spa0, p1V_mul]
  have hd_spb0 : (vAlg R).d (p1V R (spb0 R)) = p1V R (yP R) * p1V R (pb0 R) := by
    rw [p1V_d, dP1_spb0, p1V_mul]
  have hd_su0 : (vAlg R).d (p1V R (su0 R)) = p1V R (yP R) * p1V R (u0 R) := by
    rw [p1V_d, d_su0, p1V_mul]
  have htq0 : VClosed0 R 4 7 (p1V R (at_ R * aq0 R 0 * xQ R)) :=
    VClosed0.ofC0 (((c0_t R).mul (c0_aq0 R 0)).mul (c0_xQ R))
  have htq1 : VClosed0 R 4 7 (p1V R (at_ R * aq1 R 0 * xQ R)) :=
    VClosed0.ofC0 (((c0_t R).mul (c0_aq1 R 0)).mul (c0_xQ R))
  have hq1_0x : VClosed0 R 5 7 (p1V R (aq1 R 0 * xQ R)) :=
    VClosed0.ofC0 ((c0_aq1 R 0).mul (c0_xQ R))
  -- Step 2.1a: Factor `(pb0, spb0) ≈ (pa0, spa0) * r0` via `P0Zero`.
  obtain ⟨r0, z1, z0, hr0, hz1, hz0, hdr0, hpb0_eq, hspb0_eq⟩ :=
    cone3_factor (isCone3_p0Zero R) hpb0.spec hspb0 hpb0.closed hd_spb0
  have hp1_sub_r0 : PNullAt R 4 (p1V R (yP R)) 0
      (p1V R (pb0 R) - p1V R (pa0 R) * r0) (p1V R (spb0 R) - p1V R (spa0 R) * r0) :=
    ⟨z1, z0, hz1, hz0, by rw [hpb0_eq]; abel, by rw [hspb0_eq]; abel⟩
  -- Step 2.1b: Plug into `qp|_0` to get `t q0₀ xQ + r0 t q1₀ xQ ≈ 0 mod yQ`.
  have hqp_r0 : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (pa0 R) * (p1V R (at_ R * aq0 R 0 * xQ R) + r0 * p1V R (at_ R * aq1 R 0 * xQ R)))
      (p1V R (spa0 R) * (p1V R (at_ R * aq0 R 0 * xQ R) + r0 * p1V R (at_ R * aq1 R 0 * xQ R))) :=
    ((qpZero_pq R).sub (hp1_sub_r0.ofPNull htq1)).congr
      (by simp only [add_mul, p1V_add, p1V_mul, mul_add, sub_mul, mul_assoc]; abel)
      (by simp only [add_mul, p1V_add, p1V_mul, mul_add, sub_mul, mul_assoc]; abel)
  obtain ⟨hq0_r0⟩ := cone3_cancel_modQ (isCone3_p0Zero R)
    hyQ (htq0.spec.add (hr0.mul htq1.spec))
    (by rw [vd_add, htq0.closed, vd_mul_cl R hr0.mem hdr0 htq1.closed, add_zero])
    hqp_r0
  -- Step 2.1c: Plug into `rel7|_0` (with `g = t + d η`) to get `(pa0 - u0) * (r0 t q1₀ xQ) ≈ 0 mod yQ`.
  obtain ⟨hr7, hr7_b1, hr7_b0⟩ := rel7Zero_pq R
  have heta_pb0 : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (pb0 R) * (p1V R (ag R - at_ R) * p1V R (aq1 R 0 * xQ R)))
      (p1V R (spb0 R) * (p1V R (ag R - at_ R) * p1V R (aq1 R 0 * xQ R))) :=
    PQNullAt.ofExactRight hpb0.spec hspb0 hpb0.closed hd_spb0
      ((VSpec.ofHS (hs_aEta R)).mul hq1_0x.spec |>.cast_deg (by ring))
      (by rw [vd_mul_rcl R (VSpec.ofHS (hs_aEta R)).mem hq1_0x.closed, p1V_d_eta, p1V_sub])
  have hu0_q0r0 : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (u0 R) * (p1V R (at_ R * aq0 R 0 * xQ R) + r0 * p1V R (at_ R * aq1 R 0 * xQ R)))
      (p1V R (su0 R) * (p1V R (at_ R * aq0 R 0 * xQ R) + r0 * p1V R (at_ R * aq1 R 0 * xQ R))) :=
    PQNullAt.ofQNull hu0.spec hsu0 hu0.closed hd_su0 hq0_r0
  have hvzero_pq : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (pa0 R - u0 R) * (r0 * p1V R (at_ R * aq1 R 0 * xQ R)))
      (p1V R (spa0 R - su0 R) * (r0 * p1V R (at_ R * aq1 R 0 * xQ R))) :=
    ((hr7.sub heta_pb0 |>.sub (hp1_sub_r0.ofPNull htq1)).sub hu0_q0r0).congr
      (by simp only [add_mul, sub_mul, mul_add, mul_sub, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, sub_mul, mul_add, mul_sub, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
  -- Step 2.1d: Cancel `VZero`, then `Q1Zero`, then `t` to get `r0 ≈ 0`, hence `p₁|_0 ≈ 0`.
  obtain ⟨hr0_tq1⟩ := cone3_cancel_modQ (isCone3_vZero R)
    hyQ (hr0.mul htq1.spec) (vd_mul_cl R hr0.mem hdr0 htq1.closed) hvzero_pq
  obtain ⟨w_r0t, _, _, hw_r0t, _, _, hdw_r0t, _, _⟩ :=
    fork3_cancel_row (isFork3_q1Zero R)
      (hr0.mul ht.spec) hr0_tq1.h₆_spec.neg hr0_tq1.h₇_spec
      (vd_mul_cl R hr0.mem hdr0 ht.closed) (by rw [vd_neg, hr0_tq1.dh₆, neg_zero])
      (by rw [hr0_tq1.dh₇, neg_mul]; simp only [p1V_mul, mul_assoc]; abel)
  have hr0_null : ∃ w : (vAlg R).A, VSpec R 4 4 (-1) w ∧ (vAlg R).d w = r0 :=
    ⟨w_r0t * tInv R - r0 * tHomR R,
     ((hw_r0t.mul (tInv_spec R)).cast_deg (by ring)).sub (hr0.mul (tHomR_spec R)),
     by rw [vd_sub, vd_mul_rcl R hw_r0t.mem (tInv_d R), hdw_r0t,
          vd_mul0_cl R hr0.mem hdr0, t_mul_tInv, mul_sub, mul_assoc, hr0.right]; abel⟩
  obtain ⟨w_r0, hw_r0, hdw_r0⟩ := hr0_null
  have hp1_null : PNullAt R 4 (p1V R (yP R)) 0 (p1V R (pb0 R)) (p1V R (spb0 R)) :=
    ⟨p1V R (pa0 R) * w_r0 + z1, -(p1V R (spa0 R) * w_r0) + z0,
     (hpa0.spec.mul hw_r0).add hz1, (hspa0.mul hw_r0).neg.add hz0,
     by rw [vd_add, vd_mul0_cl R hpa0.spec.mem hpa0.closed, hdw_r0, hpb0_eq],
     by rw [vd_add, vd_neg, vd_mul_m1 R hspa0.mem, hd_spa0, hdw_r0, hspb0_eq, mul_add, mul_assoc]; abel⟩
  -- Step 2.2: `q₀|_0 ≈ 0` from `hq0_r0` and `r0 ≈ 0`, then cancel `t`.
  have htq0_null : QNullAt R 4 (p1V R (yQ R)) 0 (p1V R (at_ R * aq0 R 0 * xQ R)) :=
    (hq0_r0.add ⟨0, -(w_r0 * p1V R (at_ R * aq1 R 0 * xQ R)), VSpec.zero,
      (hw_r0.mul htq1.spec).neg, vd_zero R,
      by rw [vd_neg, vd_mul_rcl R hw_r0.mem htq1.closed, hdw_r0, zero_mul, sub_zero]⟩).congr
      (by abel)
  have hq0_null : QNullAt R 5 (p1V R (yQ R)) 0 (p1V R (aq0 R 0 * xQ R)) :=
    (htq0_null.congr (by simp only [p1V_mul, mul_assoc])).cancelT
      (VSpec.ofC0 ((c0_aq0 R 0).mul (c0_xQ R)))
      (VClosed0.ofC0 ((c0_aq0 R 0).mul (c0_xQ R))).closed
  -- Step 2.3: `u|_0 ≈ 0` from `rel2|_0` and `q₀|_0 ≈ 0`, cancel `Q1Zero` and `t`.
  have hw0_q0 : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (w0 R * at_ R * aq0 R 0 * xQ R)) (p1V R (sw0 R * at_ R * aq0 R 0 * xQ R)) :=
    (PQNullAt.ofQNull (VSpec.ofC0 ((c0_w0 R).mul (c0_t R)))
      (VSpec.ofHS ((hs_sw0 R).mul (c0_t R).spec))
      (VClosed0.ofC0 ((c0_w0 R).mul (c0_t R))).closed
      (by rw [p1V_d, dp_m_c0 R (hs_sw0 R) (c0_t R).closed, d_sw0, mul_assoc, p1V_mul])
      hq0_null).congr (by simp only [p1V_mul, mul_assoc]) (by simp only [p1V_mul, mul_assoc])
  have hu0_tq1 : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (u0 R * at_ R) * p1V R (aq1 R 0 * xQ R))
      (p1V R (su0 R * at_ R) * p1V R (aq1 R 0 * xQ R)) :=
    ((rel2Zero_pq R).sub hw0_q0).congr
      (by simp only [add_mul, p1V_add, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, p1V_add, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hu0t_null, _⟩⟩ := fork3_cancel_PQ (isFork3_q1Zero R)
    hyP (hu0.spec.mul ht.spec |> fun h ↦ by simpa [p1V_mul] using h)
    (hsu0.mul ht.spec |> fun h ↦ by simpa [p1V_mul] using h)
    (by rw [p1V_mul]; exact vd_mul_cl R hu0.spec.mem hu0.closed ht.closed)
    (by rw [p1V_mul, p1V_mul, vd_mul_rcl R hsu0.mem ht.closed, hd_su0, mul_assoc])
    hu0_tq1
  have hu0_null : PNullAt R 4 (p1V R (yP R)) 0 (p1V R (u0 R)) (p1V R (su0 R)) :=
    (hu0t_null.congr (p1V_mul R _ _) (p1V_mul R _ _)).cancelT hu0.spec hsu0 hu0.closed hd_su0
  -- Step 2.4: `N|_0 ≈ 0` from `(rel7Z_B1, rel7Z_B0) ≈ 0` and `rel7Z_lin_pq`.
  let hr7_0 : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0 (0 * p1V R (aq1 R 0 * xQ R))
      (0 * p1V R (aq1 R 0 * xQ R)) :=
    ((hr7.sub (hu0_null.ofPNull htq0)).sub
      (hp1_null.ofPNull (VClosed0.ofC0 (((c0_g R).mul (c0_aq1 R 0)).mul (c0_xQ R))))).congr
      (by simp only [add_mul, p1V_add, p1V_mul, zero_mul, mul_assoc]; abel)
      (by simp only [add_mul, p1V_add, p1V_mul, zero_mul, mul_assoc]; abel)
  obtain ⟨⟨_, hB_raw⟩⟩ := fork3_cancel_PQ (isFork3_q1Zero R)
    hyP VSpec.zero VSpec.zero (vd_zero R) (by rw [vd_zero, mul_zero]) hr7_0
  have hB_null : PNullAt R 6 (p1V R (yP R)) 0 (p1V R (rel7Z_B1 R)) (p1V R (rel7Z_B0 R)) :=
    hB_raw.congr (by change hr7.b₁ - 0 - 0 = _; rw [hr7_b1]; abel)
      (by change hr7.b₀ - 0 - 0 = _; rw [hr7_b0]; abel)
  have hNg_pq : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (aN R * ag R) * p1V R (aq1 R 0 * xQ R))
      (p1V R (aNR R false * ag R) * p1V R (aq1 R 0 * xQ R)) :=
    (rel7Z_lin_pq R hq0_null hB_null).neg.congr
      (by simp only [p1V_neg, neg_neg, p1V_mul, mul_assoc])
      (by simp only [p1V_neg, neg_neg, p1V_mul, mul_assoc])
  have haN : VClosed0 R 1 4 (p1V R (aN R)) := VClosed0.ofC0 (c0_aN R)
  have haNR : VSpec R 0 4 (-1) (p1V R (aNR R false)) :=
    VSpec.ofHS (HasSpec.ofLabel R (.mnR 1 false) rfl)
  have hd_aNR : (vAlg R).d (p1V R (aNR R false)) = p1V R (yP R) * p1V R (aN R) := by
    rw [p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_mul]
  obtain ⟨⟨hNg_null, _⟩⟩ := fork3_cancel_PQ (isFork3_q1Zero R)
    hyP (VSpec.ofC0 ((c0_aN R).mul (c0_g R)))
    (VSpec.ofHS ((HasSpec.ofLabel R (.mnR 1 false) rfl).mul (c0_g R).spec))
    (VClosed0.ofC0 ((c0_aN R).mul (c0_g R))).closed
    (by rw [p1V_mul, p1V_mul, vd_mul_rcl R haNR.mem (VClosed0.ofC0 (c0_g R)).closed, hd_aNR, mul_assoc])
    hNg_pq
  have hN_null : PNullAt R 4 (p1V R (yP R)) 0 (p1V R (aN R)) (p1V R (aNR R false)) :=
    (hNg_null.congr (p1V_mul R _ _) (p1V_mul R _ _)).cancelG haN.spec haNR haN.closed hd_aNR
  -- Step 2.5: `V|_0 ≈ 0` from `rel4|_0` and `q₀|_0, N|_0, p₁|_0 ≈ 0`, cancel `P0Zero` and `t`.
  have hM_q0 : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (aM R * at_ R * aq0 R 0 * xQ R)) (p1V R (aMR R false * at_ R * aq0 R 0 * xQ R)) :=
    (PQNullAt.ofQNull (VSpec.ofC0 ((c0_aM R).mul (c0_t R)))
      (VSpec.ofHS ((HasSpec.ofLabel R (.mnR 0 false) rfl).mul (c0_t R).spec))
      (VClosed0.ofC0 ((c0_aM R).mul (c0_t R))).closed
      (by rw [p1V_d, dp_m_c0 R (HasSpec.ofLabel R (.mnR 0 false) rfl) (c0_t R).closed, dp_pA]
          simp only [p1LabelBoundary, p1V_mul, mul_assoc])
      hq0_null).congr (by simp only [p1V_mul, mul_assoc]) (by simp only [p1V_mul, mul_assoc])
  have hV_pq : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (pa0 R) * p1V R (at_ R * aV R 0 * xQ R))
      (p1V R (spa0 R) * p1V R (at_ R * aV R 0 * xQ R)) :=
    ((((rel4Zero_pq R).sub hM_q0).sub (hN_null.ofPNull htq1)).sub
      (hp1_null.ofPNull (VClosed0.ofC0 (((c0_t R).mul (c0_aZ R 0)).mul (c0_xQ R))))).neg.congr
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
  obtain ⟨htV_null⟩ := cone3_cancel_modQ (isCone3_p0Zero R)
    hyQ (VSpec.ofC0 (((c0_t R).mul (c0_aV R 0)).mul (c0_xQ R)))
    (VClosed0.ofC0 (((c0_t R).mul (c0_aV R 0)).mul (c0_xQ R))).closed hV_pq
  have hV_null : QNullAt R 5 (p1V R (yQ R)) 0 (p1V R (aV R 0 * xQ R)) :=
    (htV_null.congr (by simp only [p1V_mul, mul_assoc])).cancelT
      (VSpec.ofC0 ((c0_aV R 0).mul (c0_xQ R)))
      (VClosed0.ofC0 ((c0_aV R 0).mul (c0_xQ R))).closed
  exact ⟨⟨hp1_null, hq0_null, hu0_null, hN_null, hV_null⟩⟩

end PredZero

end IntegralARC.ProjectiveLine
