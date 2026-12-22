/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.Successor
public import IntegralARC.ProjectiveLine.PredRel
public import IntegralARC.ProjectiveLine.PredIotaData

/-! # Comparison of divided predecessor maps under `p1SuccHom` (`Pred ∘ Succ`)

Provides the `p1LocU R true` helper layer (`uAlg`, `eU`, `USpec`, `UClosed0`, `succVal`,
`uTInv`/`uGInv`, `uCone3_cancel_full`, `uFork3_cancel_PQ`) and the `PredSuccDivCompare R D`
record comparing the three divided predecessor entries `D.zero.q0.h₇`, `D.inf.q1.h₇`,
`D.zero.v.h₇` (used in `p1PredDelta`) against `aq0 0`, `-aq1 2`, `aV 0` under `p1SuccHom R true`
at both `.q1r` (`kq0, kq1, kv`) and `.q1x`/`.q1y` (`lq0, lq1, lv`).

Also proves:
- `exists_kq0_lq0` from `(D, H, I)` (via `I.r70` and `H.qp0`),
- `exists_kv_lv` from `(D, H, R4, I)` (via `I.r70L`, `H.qp0`, and `R4.r40`),
- `exists_kq1_lq1_of_p0InfNull` from `(D, H)` together with `PredSuccP0InfNull R D` (via `H.qpInf`),
- `exists_predSuccDivCompare_of_p0InfNull` assembling all six homotopies.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

/-! ## Section 1: `uAlg R := p1LocU R true`, `USpec`, and `succVal` helpers -/

section UBasics

variable (R : Type) [CommRing R]

/-- Shorthand for the localized DG algebra `p1LocU R true`. -/
abbrev uAlg : DifferentialGradedAlgebra.{0, 0} R := p1LocU R true

/-- Shorthand for the image of a vertex idempotent `e_v` in `uAlg R`. -/
abbrev eU (v : Fin 8) : (uAlg R).A := p1U R (eP1 (withPin := true) R v)

/-- Shorthand for `p1SuccDataU R true`. -/
abbrev uS : TwistCol.Data (uAlg R) SuccIdx := p1SuccDataU R true

/-- Entry `(j, i)` of `(p1SuccHom R true) x` in `uAlg R`. -/
def succVal (x : (vAlg R).A) (j i : SuccIdx) : (uAlg R).A :=
  TwistEnd.val (uS R) ((p1SuccHom R true).toAlgebraHom x) j i

variable {R}

lemma p1u_zero : p1U R (0 : pathAlgebra R (P1V true)) = 0 := map_zero _
lemma p1u_add (x y : pathAlgebra R (P1V true)) : p1U R (x + y) = p1U R x + p1U R y := map_add _ _ _
lemma p1u_sub (x y : pathAlgebra R (P1V true)) : p1U R (x - y) = p1U R x - p1U R y := map_sub _ _ _
lemma p1u_neg (x : pathAlgebra R (P1V true)) : p1U R (-x) = -p1U R x := map_neg _ _
lemma p1u_mul (x y : pathAlgebra R (P1V true)) : p1U R (x * y) = p1U R x * p1U R y := map_mul _ _ _

lemma p1u_d (x : pathAlgebra R (P1V true)) : (uAlg R).d (p1U R x) = p1U R (dP1 R x) :=
  ((p1LocUHom R true).map_d x).symm

lemma p1u_d_eta : (uAlg R).d (p1U R (aEta R)) = p1U R (ag R) - p1U R (at_ R) := by
  rw [p1u_d, dP1_aEta, p1u_sub]

lemma ud_zero : (uAlg R).d (0 : (uAlg R).A) = 0 := map_zero _
lemma ud_neg (x : (uAlg R).A) : (uAlg R).d (-x) = -(uAlg R).d x := map_neg _ _
lemma ud_add (x y : (uAlg R).A) : (uAlg R).d (x + y) = (uAlg R).d x + (uAlg R).d y := map_add _ _ _
lemma ud_sub (x y : (uAlg R).A) : (uAlg R).d (x - y) = (uAlg R).d x - (uAlg R).d y := map_sub _ _ _
lemma ud_zsmul (c : ℤ) (x : (uAlg R).A) : (uAlg R).d (c • x) = c • (uAlg R).d x := map_zsmul _ _ _

lemma ud_mul {m : ℤ} {x : (uAlg R).A} (hx : x ∈ (uAlg R).grading m) (y : (uAlg R).A) :
    (uAlg R).d (x * y) = (uAlg R).d x * y + (m.negOnePow : ℤ) • (x * (uAlg R).d y) :=
  DGA.leibniz_left (uAlg R) hx y

lemma ud_mul0 {x : (uAlg R).A} (hx : x ∈ (uAlg R).grading 0) (y : (uAlg R).A) :
    (uAlg R).d (x * y) = (uAlg R).d x * y + x * (uAlg R).d y := by
  rw [ud_mul hx, Int.negOnePow_zero, Units.val_one, one_zsmul]

lemma ud_mul0_cl {x : (uAlg R).A} (hx : x ∈ (uAlg R).grading 0) (hdx : (uAlg R).d x = 0)
    (y : (uAlg R).A) : (uAlg R).d (x * y) = x * (uAlg R).d y := by
  rw [ud_mul0 hx, hdx, zero_mul, zero_add]

lemma ud_mul_m1 {x : (uAlg R).A} (hx : x ∈ (uAlg R).grading (-1)) (y : (uAlg R).A) :
    (uAlg R).d (x * y) = (uAlg R).d x * y - x * (uAlg R).d y := by
  rw [ud_mul hx, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul,
    sub_eq_add_neg]

lemma ud_mul_m2 {x : (uAlg R).A} (hx : x ∈ (uAlg R).grading (-2)) (y : (uAlg R).A) :
    (uAlg R).d (x * y) = (uAlg R).d x * y + x * (uAlg R).d y := by
  rw [ud_mul hx, show ((-2 : ℤ).negOnePow : ℤ) = 1 from by decide, one_zsmul]

lemma ud_mul_rcl {m : ℤ} {x y : (uAlg R).A} (hx : x ∈ (uAlg R).grading m)
    (hdy : (uAlg R).d y = 0) : (uAlg R).d (x * y) = (uAlg R).d x * y := by
  rw [ud_mul hx, hdy, mul_zero, smul_zero, add_zero]

/-- Two-sided idempotent and grading specification in `uAlg R`. -/
structure USpec (R : Type) [CommRing R] (l r : Fin 8) (m : ℤ) (x : (uAlg R).A) : Prop where
  left : eU R l * x = x
  right : x * eU R r = x
  mem : x ∈ (uAlg R).grading m

lemma USpec.zero {l r : Fin 8} {m : ℤ} : USpec R l r m 0 :=
  ⟨mul_zero _, zero_mul _, Submodule.zero_mem _⟩

lemma USpec.ofHS {l r : Fin 8} {m : ℤ} {x : pathAlgebra R (P1V true)}
    (hx : HasSpec (withPin := true) R (P1V.of true l) (P1V.of true r) m x) :
    USpec R l r m (p1U R x) :=
  ⟨by rw [← p1u_mul, hx.left], by rw [← p1u_mul, hx.right],
   (p1LocUHom R true).map_grading m x hx.deg⟩

lemma USpec.ofC0 {l r : Fin 8} {x : pathAlgebra R (P1V true)}
    (hx : Closed0 (withPin := true) R (P1V.of true l) (P1V.of true r) x) :
    USpec R l r 0 (p1U R x) :=
  USpec.ofHS hx.spec

lemma USpec.neg {l r : Fin 8} {m : ℤ} {x : (uAlg R).A} (hx : USpec R l r m x) :
    USpec R l r m (-x) :=
  ⟨by rw [mul_neg, hx.left], by rw [neg_mul, hx.right], neg_mem hx.mem⟩

lemma USpec.add {l r : Fin 8} {m : ℤ} {x y : (uAlg R).A}
    (hx : USpec R l r m x) (hy : USpec R l r m y) : USpec R l r m (x + y) :=
  ⟨by rw [mul_add, hx.left, hy.left], by rw [add_mul, hx.right, hy.right], add_mem hx.mem hy.mem⟩

lemma USpec.sub {l r : Fin 8} {m : ℤ} {x y : (uAlg R).A}
    (hx : USpec R l r m x) (hy : USpec R l r m y) : USpec R l r m (x - y) :=
  ⟨by rw [mul_sub, hx.left, hy.left], by rw [sub_mul, hx.right, hy.right], sub_mem hx.mem hy.mem⟩

lemma USpec.mul {l k r : Fin 8} {m n : ℤ} {x y : (uAlg R).A}
    (hx : USpec R l k m x) (hy : USpec R k r n y) : USpec R l r (m + n) (x * y) :=
  ⟨by rw [← mul_assoc, hx.left], by rw [mul_assoc, hy.right], SetLike.mul_mem_graded hx.mem hy.mem⟩

lemma USpec.cast_deg {l r : Fin 8} {m n : ℤ} {x : (uAlg R).A}
    (hx : USpec R l r m x) (h : m = n) : USpec R l r n x := h ▸ hx

lemma USpec.eU (v : Fin 8) : USpec R v v 0 (eU R v) :=
  ⟨by rw [← p1u_mul, eP1_idem], by rw [← p1u_mul, eP1_idem],
   (p1LocUHom R true).map_grading 0 _ (eP1_mem R v)⟩

/-- Closed degree-0 element of `uAlg R` with left/right vertex idempotent cuts. -/
structure UClosed0 (R : Type) [CommRing R] (l r : Fin 8) (x : (uAlg R).A) : Prop where
  spec : USpec R l r 0 x
  closed : (uAlg R).d x = 0

lemma UClosed0.ofC0 {l r : Fin 8} {x : pathAlgebra R (P1V true)}
    (hx : Closed0 (withPin := true) R (P1V.of true l) (P1V.of true r) x) :
    UClosed0 R l r (p1U R x) :=
  ⟨USpec.ofC0 hx, by rw [p1u_d, hx.closed, p1u_zero]⟩

lemma UClosed0.mul {l k r : Fin 8} {x y : (uAlg R).A}
    (hx : UClosed0 R l k x) (hy : UClosed0 R k r y) : UClosed0 R l r (x * y) :=
  ⟨(hx.spec.mul hy.spec).cast_deg (by ring), by rw [ud_mul0_cl hx.spec.mem hx.closed, hy.closed, mul_zero]⟩

lemma succVal_zero (j i : SuccIdx) : succVal R 0 j i = 0 := by
  unfold succVal; rw [map_zero]; rfl

lemma succVal_add (x y : (vAlg R).A) (j i : SuccIdx) :
    succVal R (x + y) j i = succVal R x j i + succVal R y j i := by
  unfold succVal; rw [map_add]; rfl

lemma succVal_sub (x y : (vAlg R).A) (j i : SuccIdx) :
    succVal R (x - y) j i = succVal R x j i - succVal R y j i := by
  unfold succVal; rw [map_sub]; rfl

lemma succVal_neg (x : (vAlg R).A) (j i : SuccIdx) :
    succVal R (-x) j i = -succVal R x j i := by
  unfold succVal; rw [map_neg]; rfl

lemma succVal_mul (x y : (vAlg R).A) (j i : SuccIdx) :
    succVal R (x * y) j i = ∑ l : SuccIdx, succVal R x j l * succVal R y l i := by
  unfold succVal; rw [map_mul]; rfl

lemma succVal_spec {l r : Fin 8} {m : ℤ} {x : (vAlg R).A}
    (hx : VSpec R l r m x) (j i : SuccIdx) :
    USpec R j.base i.base (m + i.deg - j.deg) (succVal R x j i) :=
  ⟨(((p1SuccHom R true).toAlgebraHom x).cut j i).1,
   (((p1SuccHom R true).toAlgebraHom x).cut j i).2,
   (p1SuccHom R true).map_grading m x hx.mem j i⟩

lemma succVal_eq_zero_of_ne_left {l r : Fin 8} {m : ℤ} {x : (vAlg R).A}
    (hx : VSpec R l r m x) {j i : SuccIdx} (hj : j.vert ≠ l) :
    succVal R x j i = 0 := by
  have h := congrArg (fun z ↦ succVal R z j i) hx.left.symm
  rw [succVal_mul] at h
  refine h.trans (Finset.sum_eq_zero fun k _ ↦ ?_)
  have he : succVal R (eV R l) j k = if j = k ∧ j.vert = l then eU R j.base else 0 := by
    unfold succVal eV p1V
    change TwistEnd.val (uS R) (((p1SuccHom R true).comp (p1LocVHom R true)).toAlgebraHom (eP1 R l)) j k = _
    rw [p1SuccHom_comp_incl]; exact p1SuccBaseHom_vertexMap R true (p1SuccNu R true) l j k
  rw [he, ite_eq_right (by rintro ⟨_, h'⟩; exact hj h'), zero_mul]

lemma succVal_eq_zero_of_ne_right {l r : Fin 8} {m : ℤ} {x : (vAlg R).A}
    (hx : VSpec R l r m x) {j i : SuccIdx} (hi : i.vert ≠ r) :
    succVal R x j i = 0 := by
  have h := congrArg (fun z ↦ succVal R z j i) hx.right.symm
  rw [succVal_mul] at h
  refine h.trans (Finset.sum_eq_zero fun k _ ↦ ?_)
  have he : succVal R (eV R r) k i = if k = i ∧ k.vert = r then eU R k.base else 0 := by
    unfold succVal eV p1V
    change TwistEnd.val (uS R) (((p1SuccHom R true).comp (p1LocVHom R true)).toAlgebraHom (eP1 R r)) k i = _
    rw [p1SuccHom_comp_incl]; exact p1SuccBaseHom_vertexMap R true (p1SuccNu R true) r k i
  rw [he, ite_eq_right (by rintro ⟨rfl, h'⟩; exact hi h'), mul_zero]

lemma succHom_p1V (x : pathAlgebra R (P1V true)) :
    (p1SuccHom R true).toAlgebraHom (p1V R x) =
      (p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom x := by
  change ((p1SuccHom R true).comp (p1LocVHom R true)).toAlgebraHom x = _
  rw [p1SuccHom_comp_incl]

lemma succVal_pA (l : P1Label) (hl : l.isPin = false) (j i : SuccIdx) :
    succVal R (p1V R (pA (withPin := true) R l hl)) j i =
      TwistEnd.val (uS R) (p1SuccLabelImg R true (p1SuccNu R true) l) j i := by
  unfold succVal; rw [succHom_p1V, p1SuccBaseHom_pA]

lemma succVal_d {m : ℤ} {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading m) (j l : SuccIdx) :
    succVal R ((vAlg R).d x) j l =
      (∑ i : SuccIdx, (uS R).δ j i * succVal R x i l) +
        TwistCol.sgn (uS R) j • (uAlg R).d (succVal R x j l) -
        (m.negOnePow : ℤ) • ∑ i : SuccIdx, succVal R x j i * (uS R).δ i l := by
  unfold succVal
  rw [(p1SuccHom R true).map_d]
  exact TwistEnd.val_dLin_homog (uS R) ((p1SuccHom R true).map_grading m x hx) j l

/-- Evaluation of `succVal (d x)` on the key projection slots `(j, .q1r)`, `(j, .q1x)`,
`(j, .q1y)`, and `(j, .e)`. -/
lemma succVal_d_h_q1r {m : ℤ} {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading m) :
    succVal R ((vAlg R).d x) .h .q1r = (uAlg R).d (succVal R x .h .q1r) := by
  rw [succVal_d hx]
  have h1 : ∑ i : SuccIdx, (uS R).δ .h i * succVal R x i .q1r = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have : p1SuccDelta R true .h i = 0 := by cases i <;> rfl
      change p1U R (p1SuccDelta R true .h i) * _ = 0; rw [this, p1u_zero, zero_mul]
  have h2 : ∑ i : SuccIdx, succVal R x .h i * (uS R).δ i .q1r = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have : p1SuccDelta R true i .q1r = 0 := by cases i <;> rfl
      change _ * p1U R (p1SuccDelta R true i .q1r) = 0; rw [this, p1u_zero, mul_zero]
  rw [h1, h2, zero_add, smul_zero, sub_zero]
  change ((0 : ℤ).negOnePow : ℤ) • _ = _; simp

lemma succVal_d_h_q1x {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading (-1)) :
    succVal R ((vAlg R).d x) .h .q1x =
      (uAlg R).d (succVal R x .h .q1x) + succVal R x .h .q1r * p1U R (yQ R) := by
  rw [succVal_d hx]
  have h1 : ∑ i : SuccIdx, (uS R).δ .h i * succVal R x i .q1x = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have : p1SuccDelta R true .h i = 0 := by cases i <;> rfl
      change p1U R (p1SuccDelta R true .h i) * _ = 0; rw [this, p1u_zero, zero_mul]
  have h2 : ∑ i : SuccIdx, succVal R x .h i * (uS R).δ i .q1x =
      succVal R x .h .q1r * p1U R (yQ R) := by
    rw [Finset.sum_eq_single .q1r (fun i _ hi ↦ by
      have : p1SuccDelta R true i .q1x = 0 := by cases i <;> simp_all [p1SuccDelta]
      change _ * p1U R (p1SuccDelta R true i .q1x) = 0; rw [this, p1u_zero, mul_zero]) (by simp)]
    rfl
  rw [h1, h2, zero_add, show (((-1 : ℤ).negOnePow) : ℤ) = -1 from by decide, neg_one_zsmul, sub_neg_eq_add]
  change ((0 : ℤ).negOnePow : ℤ) • _ + _ = _; simp

lemma succVal_d_h_q1y {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading (-1)) :
    succVal R ((vAlg R).d x) .h .q1y =
      (uAlg R).d (succVal R x .h .q1y) - succVal R x .h .q1r * p1U R (xQ R) := by
  rw [succVal_d hx]
  have h1 : ∑ i : SuccIdx, (uS R).δ .h i * succVal R x i .q1y = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have : p1SuccDelta R true .h i = 0 := by cases i <;> rfl
      change p1U R (p1SuccDelta R true .h i) * _ = 0; rw [this, p1u_zero, zero_mul]
  have h2 : ∑ i : SuccIdx, succVal R x .h i * (uS R).δ i .q1y =
      succVal R x .h .q1r * (-p1U R (xQ R)) := by
    rw [Finset.sum_eq_single .q1r (fun i _ hi ↦ by
      have : p1SuccDelta R true i .q1y = 0 := by cases i <;> simp_all [p1SuccDelta]
      change _ * p1U R (p1SuccDelta R true i .q1y) = 0; rw [this, p1u_zero, mul_zero]) (by simp)]
    change _ * p1U R (-xQ R) = _; rw [p1u_neg]
  rw [h1, h2, zero_add, mul_neg, show (((-1 : ℤ).negOnePow) : ℤ) = -1 from by decide,
    neg_one_zsmul, neg_neg, sub_eq_add_neg]
  change ((0 : ℤ).negOnePow : ℤ) • _ + _ = _; simp [sub_eq_add_neg]

private lemma sum_uS_delta_p0r (f : SuccIdx → (uAlg R).A) :
    ∑ i : SuccIdx, (uS R).δ .p0r i * f i = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    have : p1SuccDelta R true .p0r i = 0 := by cases i <;> rfl
    change p1U R (p1SuccDelta R true .p0r i) * _ = 0; rw [this, p1u_zero, zero_mul]

private lemma sum_uS_delta_p0x (f : SuccIdx → (uAlg R).A) :
    ∑ i : SuccIdx, (uS R).δ .p0x i * f i = p1U R (yP R) * f .p0r := by
  rw [Finset.sum_eq_single .p0r (fun i _ hi ↦ by
    have : p1SuccDelta R true .p0x i = 0 := by cases i <;> simp_all [p1SuccDelta]
    change p1U R (p1SuccDelta R true .p0x i) * _ = 0; rw [this, p1u_zero, zero_mul]) (by simp)]
  rfl

private lemma sum_uS_delta_p0y (f : SuccIdx → (uAlg R).A) :
    ∑ i : SuccIdx, (uS R).δ .p0y i * f i = -(p1U R (xP R) * f .p0r) := by
  rw [Finset.sum_eq_single .p0r (fun i _ hi ↦ by
    have : p1SuccDelta R true .p0y i = 0 := by cases i <;> simp_all [p1SuccDelta]
    change p1U R (p1SuccDelta R true .p0y i) * _ = 0; rw [this, p1u_zero, zero_mul]) (by simp)]
  change p1U R (-xP R) * _ = _; rw [p1u_neg, neg_mul]

private lemma sum_uS_delta_col_zero (l : SuccIdx)
    (hl : ∀ i, p1SuccDelta R true i l = 0) (f : SuccIdx → (uAlg R).A) :
    ∑ i : SuccIdx, f i * (uS R).δ i l = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    change _ * p1U R (p1SuccDelta R true i l) = 0; rw [hl i, p1u_zero, mul_zero]

lemma succVal_d_p0r_q1r {m : ℤ} {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading m) :
    succVal R ((vAlg R).d x) .p0r .q1r = -(uAlg R).d (succVal R x .p0r .q1r) := by
  rw [succVal_d hx, sum_uS_delta_p0r, sum_uS_delta_col_zero .q1r (fun i ↦ by cases i <;> rfl)]
  change 0 + (((-1 : ℤ).negOnePow) : ℤ) • _ - _ = _; simp

lemma succVal_d_p0x_q1r {m : ℤ} {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading m) :
    succVal R ((vAlg R).d x) .p0x .q1r =
      p1U R (yP R) * succVal R x .p0r .q1r + (uAlg R).d (succVal R x .p0x .q1r) := by
  rw [succVal_d hx, sum_uS_delta_p0x, sum_uS_delta_col_zero .q1r (fun i ↦ by cases i <;> rfl)]
  change _ + ((0 : ℤ).negOnePow : ℤ) • _ - _ = _; simp

lemma succVal_d_p0y_q1r {m : ℤ} {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading m) :
    succVal R ((vAlg R).d x) .p0y .q1r =
      -(p1U R (xP R) * succVal R x .p0r .q1r) + (uAlg R).d (succVal R x .p0y .q1r) := by
  rw [succVal_d hx, sum_uS_delta_p0y, sum_uS_delta_col_zero .q1r (fun i ↦ by cases i <;> rfl)]
  change _ + ((0 : ℤ).negOnePow : ℤ) • _ - _ = _; simp

lemma succVal_d_p0r_q1x {m : ℤ} {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading m) :
    succVal R ((vAlg R).d x) .p0r .q1x =
      -(uAlg R).d (succVal R x .p0r .q1x) - (m.negOnePow : ℤ) • (succVal R x .p0r .q1r * p1U R (yQ R)) := by
  rw [succVal_d hx, sum_uS_delta_p0r]
  have h2 : ∑ i : SuccIdx, succVal R x .p0r i * (uS R).δ i .q1x =
      succVal R x .p0r .q1r * p1U R (yQ R) := by
    rw [Finset.sum_eq_single .q1r (fun i _ hi ↦ by
      have : p1SuccDelta R true i .q1x = 0 := by cases i <;> simp_all [p1SuccDelta]
      change _ * p1U R (p1SuccDelta R true i .q1x) = 0; rw [this, p1u_zero, mul_zero]) (by simp)]
    rfl
  rw [h2]; change 0 + (((-1 : ℤ).negOnePow) : ℤ) • _ - _ = _; simp

lemma succVal_d_p0x_q1x {m : ℤ} {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading m) :
    succVal R ((vAlg R).d x) .p0x .q1x =
      p1U R (yP R) * succVal R x .p0r .q1x + (uAlg R).d (succVal R x .p0x .q1x) -
        (m.negOnePow : ℤ) • (succVal R x .p0x .q1r * p1U R (yQ R)) := by
  rw [succVal_d hx, sum_uS_delta_p0x]
  have h2 : ∑ i : SuccIdx, succVal R x .p0x i * (uS R).δ i .q1x =
      succVal R x .p0x .q1r * p1U R (yQ R) := by
    rw [Finset.sum_eq_single .q1r (fun i _ hi ↦ by
      have : p1SuccDelta R true i .q1x = 0 := by cases i <;> simp_all [p1SuccDelta]
      change _ * p1U R (p1SuccDelta R true i .q1x) = 0; rw [this, p1u_zero, mul_zero]) (by simp)]
    rfl
  rw [h2]; change _ + ((0 : ℤ).negOnePow : ℤ) • _ - _ = _; simp

lemma succVal_d_p0r_q1y {m : ℤ} {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading m) :
    succVal R ((vAlg R).d x) .p0r .q1y =
      -(uAlg R).d (succVal R x .p0r .q1y) + (m.negOnePow : ℤ) • (succVal R x .p0r .q1r * p1U R (xQ R)) := by
  rw [succVal_d hx, sum_uS_delta_p0r]
  have h2 : ∑ i : SuccIdx, succVal R x .p0r i * (uS R).δ i .q1y =
      -(succVal R x .p0r .q1r * p1U R (xQ R)) := by
    rw [Finset.sum_eq_single .q1r (fun i _ hi ↦ by
      have : p1SuccDelta R true i .q1y = 0 := by cases i <;> simp_all [p1SuccDelta]
      change _ * p1U R (p1SuccDelta R true i .q1y) = 0; rw [this, p1u_zero, mul_zero]) (by simp)]
    change _ * p1U R (-xQ R) = _; rw [p1u_neg, mul_neg]
  rw [h2, smul_neg, sub_neg_eq_add]; change 0 + (((-1 : ℤ).negOnePow) : ℤ) • _ + _ = _; simp

lemma succVal_d_p0y_q1y {m : ℤ} {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading m) :
    succVal R ((vAlg R).d x) .p0y .q1y =
      -(p1U R (xP R) * succVal R x .p0r .q1y) + (uAlg R).d (succVal R x .p0y .q1y) +
        (m.negOnePow : ℤ) • (succVal R x .p0y .q1r * p1U R (xQ R)) := by
  rw [succVal_d hx, sum_uS_delta_p0y]
  have h2 : ∑ i : SuccIdx, succVal R x .p0y i * (uS R).δ i .q1y =
      -(succVal R x .p0y .q1r * p1U R (xQ R)) := by
    rw [Finset.sum_eq_single .q1r (fun i _ hi ↦ by
      have : p1SuccDelta R true i .q1y = 0 := by cases i <;> simp_all [p1SuccDelta]
      change _ * p1U R (p1SuccDelta R true i .q1y) = 0; rw [this, p1u_zero, mul_zero]) (by simp)]
    change _ * p1U R (-xQ R) = _; rw [p1u_neg, mul_neg]
  rw [h2, smul_neg, sub_neg_eq_add]; change _ + ((0 : ℤ).negOnePow : ℤ) • _ + _ = _; simp

lemma succVal_d_p0r_e {m : ℤ} {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading m) :
    succVal R ((vAlg R).d x) .p0r .e = -(uAlg R).d (succVal R x .p0r .e) := by
  rw [succVal_d hx, sum_uS_delta_p0r, sum_uS_delta_col_zero .e (fun i ↦ by cases i <;> rfl)]
  change 0 + (((-1 : ℤ).negOnePow) : ℤ) • _ - _ = _; simp

lemma succVal_d_p0x_e {m : ℤ} {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading m) :
    succVal R ((vAlg R).d x) .p0x .e =
      p1U R (yP R) * succVal R x .p0r .e + (uAlg R).d (succVal R x .p0x .e) := by
  rw [succVal_d hx, sum_uS_delta_p0x, sum_uS_delta_col_zero .e (fun i ↦ by cases i <;> rfl)]
  change _ + ((0 : ℤ).negOnePow : ℤ) • _ - _ = _; simp

lemma succVal_d_p0y_e {m : ℤ} {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading m) :
    succVal R ((vAlg R).d x) .p0y .e =
      -(p1U R (xP R) * succVal R x .p0r .e) + (uAlg R).d (succVal R x .p0y .e) := by
  rw [succVal_d hx, sum_uS_delta_p0y, sum_uS_delta_col_zero .e (fun i ↦ by cases i <;> rfl)]
  change _ + ((0 : ℤ).negOnePow : ℤ) • _ - _ = _; simp

lemma succVal_d_p0r_q0 {m : ℤ} {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading m) :
    succVal R ((vAlg R).d x) .p0r .q0 = -(uAlg R).d (succVal R x .p0r .q0) := by
  rw [succVal_d hx, sum_uS_delta_p0r, sum_uS_delta_col_zero .q0 (fun i ↦ by cases i <;> rfl)]
  change 0 + (((-1 : ℤ).negOnePow) : ℤ) • _ - _ = _; simp

lemma succVal_d_p0x_q0 {m : ℤ} {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading m) :
    succVal R ((vAlg R).d x) .p0x .q0 =
      p1U R (yP R) * succVal R x .p0r .q0 + (uAlg R).d (succVal R x .p0x .q0) := by
  rw [succVal_d hx, sum_uS_delta_p0x, sum_uS_delta_col_zero .q0 (fun i ↦ by cases i <;> rfl)]
  change _ + ((0 : ℤ).negOnePow : ℤ) • _ - _ = _; simp

/-- Entrywise multiplication with a single-entry `sSingle` matrix on the right. -/
lemma succVal_mul_sSingle_right (x : (vAlg R).A) {y : pathAlgebra R (P1V true)}
    {a b : SuccIdx} {c : pathAlgebra R (P1V true)}
    (hy : (p1SuccHom R true).toAlgebraHom (p1V R y) = sToUMat R true (sSingle R a b c))
    (hc : eP1 R a.base * c * eP1 R b.base = c := by first | exact by rw [eP1_idem, eP1_idem] | assumption)
    (j i : SuccIdx) :
    succVal R (x * p1V R y) j i = if i = b then succVal R x j a * p1U R c else 0 := by
  rw [succVal_mul]
  have h : ∀ l : SuccIdx, succVal R (p1V R y) l i =
      if l = a ∧ i = b then p1U R c else 0 := fun l ↦ by
    unfold succVal; rw [hy]
    change p1U R (sVal R (sSingle R a b c) l i) = _
    rw [val_sSingle, hc]; split_ifs <;> simp [p1u_zero]
  simp_rw [h]
  split_ifs with hib
  · rw [Finset.sum_eq_single a (fun l _ hla ↦ by simp [hla]) (by simp), ite_eq_left ⟨rfl, hib⟩]
  · exact Finset.sum_eq_zero fun l _ ↦ by simp [hib]

/-- Entrywise multiplication with a single-entry `sSingle` matrix on the left. -/
lemma succVal_mul_sSingle_left {x : pathAlgebra R (P1V true)} (y : (vAlg R).A)
    {a b : SuccIdx} {c : pathAlgebra R (P1V true)}
    (hx : (p1SuccHom R true).toAlgebraHom (p1V R x) = sToUMat R true (sSingle R a b c))
    (hc : eP1 R a.base * c * eP1 R b.base = c := by first | exact by rw [eP1_idem, eP1_idem] | assumption)
    (j i : SuccIdx) :
    succVal R (p1V R x * y) j i = if j = a then p1U R c * succVal R y b i else 0 := by
  rw [succVal_mul]
  have h : ∀ l : SuccIdx, succVal R (p1V R x) j l =
      if j = a ∧ l = b then p1U R c else 0 := fun l ↦ by
    unfold succVal; rw [hx]
    change p1U R (sVal R (sSingle R a b c) j l) = _
    rw [val_sSingle, hc]; split_ifs <;> simp [p1u_zero]
  simp_rw [h]
  split_ifs with hja
  · rw [Finset.sum_eq_single b (fun l _ hlb ↦ by simp [hlb]) (by simp), ite_eq_left ⟨hja, rfl⟩]
  · exact Finset.sum_eq_zero fun l _ ↦ by simp [hja]

lemma succHom_p1V_mul (x y : pathAlgebra R (P1V true)) :
    (p1SuccHom R true).toAlgebraHom (p1V R (x * y)) =
      (p1SuccHom R true).toAlgebraHom (p1V R x) * (p1SuccHom R true).toAlgebraHom (p1V R y) := by
  rw [p1V_mul, map_mul]

lemma succHom_p1V_add (x y : pathAlgebra R (P1V true)) :
    (p1SuccHom R true).toAlgebraHom (p1V R (x + y)) =
      (p1SuccHom R true).toAlgebraHom (p1V R x) + (p1SuccHom R true).toAlgebraHom (p1V R y) := by
  rw [p1V_add, map_add]

lemma succHom_p1V_sub (x y : pathAlgebra R (P1V true)) :
    (p1SuccHom R true).toAlgebraHom (p1V R (x - y)) =
      (p1SuccHom R true).toAlgebraHom (p1V R x) - (p1SuccHom R true).toAlgebraHom (p1V R y) := by
  rw [p1V_sub, map_sub]

lemma succHom_p1V_neg (x : pathAlgebra R (P1V true)) :
    (p1SuccHom R true).toAlgebraHom (p1V R (-x)) =
      -(p1SuccHom R true).toAlgebraHom (p1V R x) := by
  rw [p1V_neg, map_neg]

lemma succHom_pA (l : P1Label) (hl : l.isPin = false) :
    (p1SuccHom R true).toAlgebraHom (p1V R (pA (withPin := true) R l hl)) =
      p1SuccLabelImg R true (p1SuccNu R true) l := by
  rw [succHom_p1V, p1SuccBaseHom_pA]

lemma succHom_eta :
    (p1SuccHom R true).toAlgebraHom (p1V R (aEta R)) = sToUMat R true (succEta R) :=
  p1SuccHom_eta R

private lemma sToU_m (M N : SMat (withPin := true) R) :
    (sToUMat R true M : (TwistEnd.dga (p1SuccDataU R true)).A) * sToUMat R true N = sToUMat R true (M * N) :=
  (map_mul (sToUMat R true) M N).symm
private lemma sToU_a (M N : SMat (withPin := true) R) :
    (sToUMat R true M : (TwistEnd.dga (p1SuccDataU R true)).A) + sToUMat R true N = sToUMat R true (M + N) :=
  (map_add (sToUMat R true) M N).symm
private lemma sToU_s (M N : SMat (withPin := true) R) :
    (sToUMat R true M : (TwistEnd.dga (p1SuccDataU R true)).A) - sToUMat R true N = sToUMat R true (M - N) :=
  (map_sub (sToUMat R true) M N).symm
private lemma sToU_n (M : SMat (withPin := true) R) :
    -(sToUMat R true M : (TwistEnd.dga (p1SuccDataU R true)).A) = sToUMat R true (-M) :=
  (map_neg (sToUMat R true) M).symm

lemma succVal_of_sMat {x : (vAlg R).A} {M : SMat (withPin := true) R}
    (hx : (p1SuccHom R true).toAlgebraHom x = sToUMat R true M) (j i : SuccIdx) :
    succVal R x j i = p1U R (sVal R M j i) := by
  unfold succVal; rw [hx]; rfl

private lemma dga_z0 : (0 : TwistEnd.Mat (p1SuccDataU R true)) =
    (0 : (TwistEnd.dga (p1SuccDataU R true)).A) := rfl
private lemma dga_mz (M : (TwistEnd.dga (p1SuccDataU R true)).A) : M * 0 = 0 := mul_zero M
private lemma dga_zm (M : (TwistEnd.dga (p1SuccDataU R true)).A) : 0 * M = 0 := zero_mul M
private lemma dga_az (M : (TwistEnd.dga (p1SuccDataU R true)).A) : M + 0 = M := add_zero M
private lemma dga_zs (M : (TwistEnd.dga (p1SuccDataU R true)).A) : 0 - M = -M := zero_sub M

private lemma succHom_mul_sMat {a b : pathAlgebra R (P1V true)} {M N : SMat (withPin := true) R}
    (ha : (p1SuccHom R true).toAlgebraHom (p1V R a) = sToUMat R true M)
    (hb : (p1SuccHom R true).toAlgebraHom (p1V R b) = sToUMat R true N) :
    (p1SuccHom R true).toAlgebraHom (p1V R (a * b)) = sToUMat R true (M * N) := by
  rw [succHom_p1V_mul, ha, hb]
  exact sToU_m M N

/-- Exact `sToUMat` formulas for `spa0..spb2` and `pa0..pb1`. -/
lemma succHom_spa0 : (p1SuccHom R true).toAlgebraHom (p1V R (spa0 R)) =
    sToUMat R true (sSingle R .p0x .e (spa0 R) + sSingle R .p0r .e (-pa0 R)) := by
  have h : (p1SuccHom R true).toAlgebraHom (p1V R (spa0 R)) =
      (sToUMat R true (succH0 R) : (TwistEnd.dga _).A) * sToUMat R true (succA R 0) := by
    unfold spa0 ah0 aa xP ah1 aaR
    simp only [succHom_p1V_add, succHom_p1V_mul, succHom_pA, p1SuccLabelImg]
    rw [dga_z0, dga_mz, dga_az]; rfl
  rw [h, sToU_m]; exact congrArg (sToUMat R true) (succSpa0_eq R)

lemma succHom_spa1 : (p1SuccHom R true).toAlgebraHom (p1V R (spa1 R)) =
    sToUMat R true (sSingle R .p0x .e (spa1 R) + sSingle R .p0r .e (pa1 R)) := by
  have h : (p1SuccHom R true).toAlgebraHom (p1V R (spa1 R)) =
      -((sToUMat R true (succH0 R) : (TwistEnd.dga _).A) * sToUMat R true (succA R 1)) := by
    unfold spa1 ah0 aa xP ah1 aaR
    simp only [succHom_p1V_add, succHom_p1V_neg, succHom_p1V_mul, succHom_pA, p1SuccLabelImg]
    rw [dga_z0, dga_mz, dga_az]; rfl
  rw [h, sToU_m, sToU_n]
  exact congrArg (sToUMat R true) (by rw [succSpa1_eq, neg_add, ← sSingle_neg, neg_neg, ← sSingle_neg, neg_neg])

lemma succHom_spa2 : (p1SuccHom R true).toAlgebraHom (p1V R (spa2 R)) =
    sToUMat R true (sSingle R .p0x .e (spa2 R)) := by
  have h : (p1SuccHom R true).toAlgebraHom (p1V R (spa2 R)) =
      -((sToUMat R true (succH0 R) : (TwistEnd.dga _).A) * sToUMat R true (succA R 2)) := by
    unfold spa2 ah0 aa xP yP ah1 aaR
    simp only [succHom_p1V_add, succHom_p1V_neg, succHom_p1V_mul, succHom_pA, p1SuccLabelImg]
    rw [dga_z0, dga_mz, dga_mz, dga_az, dga_az]; rfl
  rw [h, sToU_m, sToU_n]
  exact congrArg (sToUMat R true) (by rw [succSpa2_eq, ← sSingle_neg, neg_neg])

lemma succHom_spb0 : (p1SuccHom R true).toAlgebraHom (p1V R (spb0 R)) =
    sToUMat R true (sSingle R .p0y .e (spb0 R)) := by
  have h : (p1SuccHom R true).toAlgebraHom (p1V R (spb0 R)) =
      (sToUMat R true (succH0 R) : (TwistEnd.dga _).A) * sToUMat R true (succB R 0) := by
    unfold spb0 ah0 ab xP ah1 abR
    simp only [succHom_p1V_add, succHom_p1V_mul, succHom_pA, p1SuccLabelImg]
    rw [dga_z0, dga_mz, dga_az]; rfl
  rw [h, sToU_m]; exact congrArg (sToUMat R true) (succSpb0_eq R)

lemma succHom_spb1 : (p1SuccHom R true).toAlgebraHom (p1V R (spb1 R)) =
    sToUMat R true (sSingle R .p0y .e (spb1 R) + sSingle R .p0r .e (pb0 R)) := by
  have h : (p1SuccHom R true).toAlgebraHom (p1V R (spb1 R)) =
      -((sToUMat R true (succH0 R) : (TwistEnd.dga _).A) * sToUMat R true (succB R 1)) := by
    unfold spb1 ah0 ab xP ah1 abR
    simp only [succHom_p1V_add, succHom_p1V_neg, succHom_p1V_mul, succHom_pA, p1SuccLabelImg]
    rw [dga_z0, dga_mz, dga_az]; rfl
  rw [h, sToU_m, sToU_n]
  exact congrArg (sToUMat R true) (by rw [succSpb1_eq, neg_add, ← sSingle_neg, neg_neg, ← sSingle_neg, neg_neg])

lemma succHom_spb2 : (p1SuccHom R true).toAlgebraHom (p1V R (spb2 R)) =
    sToUMat R true (sSingle R .p0y .e (spb2 R) + sSingle R .p0r .e (pb1 R)) := by
  have h : (p1SuccHom R true).toAlgebraHom (p1V R (spb2 R)) =
      -((sToUMat R true (succH0 R) : (TwistEnd.dga _).A) * sToUMat R true (succB R 2)) := by
    unfold spb2 ah0 ab xP yP ah1 abR
    simp only [succHom_p1V_add, succHom_p1V_neg, succHom_p1V_mul, succHom_pA, p1SuccLabelImg]
    rw [dga_z0, dga_mz, dga_mz, dga_az, dga_az]; rfl
  rw [h, sToU_m, sToU_n]
  exact congrArg (sToUMat R true) (by rw [succSpb2_eq, neg_add, ← sSingle_neg, neg_neg, ← sSingle_neg, neg_neg])

lemma succHom_pa0 : (p1SuccHom R true).toAlgebraHom (p1V R (pa0 R)) =
    sToUMat R true (sSingle R .p1 .e (xP R * pa0 R)) := by
  unfold pa0 ah1 xR aa; simp only [succHom_p1V_mul, succHom_pA, p1SuccLabelImg]
  exact ((congrArg (· * _) (map_mul (sToUMat R true) _ _).symm).trans
    (map_mul (sToUMat R true) _ _).symm).trans (congrArg (sToUMat R true) (succPa0_eq R))

lemma succHom_pb1 : (p1SuccHom R true).toAlgebraHom (p1V R (pb1 R)) =
    sToUMat R true (sSingle R .p1 .e (yP R * pb1 R)) := by
  unfold pb1 ah1 xR ab; simp only [succHom_p1V_mul, succHom_pA, p1SuccLabelImg]
  exact ((congrArg (· * _) (map_mul (sToUMat R true) _ _).symm).trans
    (map_mul (sToUMat R true) _ _).symm).trans (congrArg (sToUMat R true) (succPb1_eq R))

lemma succHom_xP : (p1SuccHom R true).toAlgebraHom (p1V R (xP R)) = sToUMat R true (sSingle R .p0x .p1 (eP1 R 0)) :=
  succHom_pA (.kron 0 true) rfl
lemma succHom_yP : (p1SuccHom R true).toAlgebraHom (p1V R (yP R)) = sToUMat R true (sSingle R .p0y .p1 (eP1 R 0)) :=
  succHom_pA (.kron 0 false) rfl
lemma succHom_xQ : (p1SuccHom R true).toAlgebraHom (p1V R (xQ R)) = sToUMat R true (sSingle R .q0 .q1x (eP1 R 7)) :=
  succHom_pA (.kron 2 true) rfl
lemma succHom_yQ : (p1SuccHom R true).toAlgebraHom (p1V R (yQ R)) = sToUMat R true (sSingle R .q0 .q1y (eP1 R 7)) :=
  succHom_pA (.kron 2 false) rfl
lemma succHom_t : (p1SuccHom R true).toAlgebraHom (p1V R (at_ R)) = sToUMat R true (sSingle R .e .h (at_ R)) :=
  succHom_pA .t rfl
lemma succHom_g : (p1SuccHom R true).toAlgebraHom (p1V R (ag R)) = sToUMat R true (sSingle R .e .h (ag R)) :=
  succHom_pA .g rfl
lemma succHom_q0 (k : Fin 3) : (p1SuccHom R true).toAlgebraHom (p1V R (aq0 R k)) =
    sToUMat R true (sSingle R .h .q0 (aq0 R k * yQ R)) := succHom_pA (.q 0 k) rfl
lemma succHom_q1 (k : Fin 3) : (p1SuccHom R true).toAlgebraHom (p1V R (aq1 R k)) =
    sToUMat R true (sSingle R .h .q0 (aq1 R k * xQ R)) := succHom_pA (.q 1 k) rfl
lemma succHom_v (k : Fin 4) : (p1SuccHom R true).toAlgebraHom (p1V R (aV R k)) =
    sToUMat R true (sSingle R .h .q0 (aV R k * yQ R)) := succHom_pA (.vz 0 k) rfl
lemma succHom_z (k : Fin 4) : (p1SuccHom R true).toAlgebraHom (p1V R (aZ R k)) =
    sToUMat R true (sSingle R .h .q0 (aZ R k * xQ R)) := succHom_pA (.vz 1 k) rfl

/-- Helper: `succVal` of a product `x * p1V (s * q * r)` where `q ∈ {q0, q1, v, z}` and `r ∈ {xQ, yQ}`. -/
lemma succVal_mul_q1x {x : (vAlg R).A} {s q : pathAlgebra R (P1V true)}
    (hs : (p1SuccHom R true).toAlgebraHom (p1V R s) = sToUMat R true (sSingle R .e .h s))
    (hs_spec : Closed0 (withPin := true) R 4 5 s)
    {qs : pathAlgebra R (P1V true)}
    (hq : (p1SuccHom R true).toAlgebraHom (p1V R q) = sToUMat R true (sSingle R .h .q0 qs))
    (hqs : Closed0 (withPin := true) R 5 7 qs) (j i : SuccIdx) :
    succVal R (x * p1V R (s * q * xQ R)) j i =
      if i = .q1x then succVal R x j .e * p1U R (s * qs) else 0 := by
  have heq : (p1SuccHom R true).toAlgebraHom (p1V R (s * q * xQ R)) =
      sToUMat R true (sSingle R .e .q1x (s * qs)) := by
    rw [succHom_p1V_mul, succHom_p1V_mul, hs, hq, succHom_xQ]
    refine ((congrArg (· * _) (map_mul (sToUMat R true) _ _).symm).trans
      (map_mul (sToUMat R true) _ _).symm).trans (congrArg (sToUMat R true) ?_)
    rw [sSingle_mul, ite_eq_left rfl, sSingle_mul, ite_eq_left rfl]
    congr 1; exact (by
      rw [mul_eP1_right R hs_spec.spec 5, mul_assoc s, mul_eP1_right R hqs.spec 7, mul_assoc s,
        mul_eP1_right R hqs.spec 7] : s * eP1 R SuccIdx.h.base * qs * eP1 R SuccIdx.q0.base * eP1 R 7 = s * qs)
  exact succVal_mul_sSingle_right x heq (by
    change eP1 R 4 * (s * qs) * eP1 R 7 = s * qs
    rw [eP1_mul_left R (hs_spec.mul hqs).spec 4, mul_eP1_right R (hs_spec.mul hqs).spec 7]) j i

lemma succVal_mul_q1y {x : (vAlg R).A} {s q : pathAlgebra R (P1V true)}
    (hs : (p1SuccHom R true).toAlgebraHom (p1V R s) = sToUMat R true (sSingle R .e .h s))
    (hs_spec : Closed0 (withPin := true) R 4 5 s)
    {qs : pathAlgebra R (P1V true)}
    (hq : (p1SuccHom R true).toAlgebraHom (p1V R q) = sToUMat R true (sSingle R .h .q0 qs))
    (hqs : Closed0 (withPin := true) R 5 7 qs) (j i : SuccIdx) :
    succVal R (x * p1V R (s * q * yQ R)) j i =
      if i = .q1y then succVal R x j .e * p1U R (s * qs) else 0 := by
  have heq : (p1SuccHom R true).toAlgebraHom (p1V R (s * q * yQ R)) =
      sToUMat R true (sSingle R .e .q1y (s * qs)) := by
    rw [succHom_p1V_mul, succHom_p1V_mul, hs, hq, succHom_yQ]
    refine ((congrArg (· * _) (map_mul (sToUMat R true) _ _).symm).trans
      (map_mul (sToUMat R true) _ _).symm).trans (congrArg (sToUMat R true) ?_)
    rw [sSingle_mul, ite_eq_left rfl, sSingle_mul, ite_eq_left rfl]
    congr 1; exact (by
      rw [mul_eP1_right R hs_spec.spec 5, mul_assoc s, mul_eP1_right R hqs.spec 7, mul_assoc s,
        mul_eP1_right R hqs.spec 7] : s * eP1 R SuccIdx.h.base * qs * eP1 R SuccIdx.q0.base * eP1 R 7 = s * qs)
  exact succVal_mul_sSingle_right x heq (by
    change eP1 R 4 * (s * qs) * eP1 R 7 = s * qs
    rw [eP1_mul_left R (hs_spec.mul hqs).spec 4, mul_eP1_right R (hs_spec.mul hqs).spec 7]) j i

lemma succVal_t_mul (y : (vAlg R).A) (j i : SuccIdx) :
    succVal R (p1V R (at_ R) * y) j i = if j = .e then p1U R (at_ R) * succVal R y .h i else 0 :=
  succVal_mul_sSingle_left y succHom_t (by
    change eP1 R 4 * at_ R * eP1 R 5 = at_ R
    rw [eP1_mul_left R (c0_t (withPin := true) R).spec 4, mul_eP1_right R (c0_t (withPin := true) R).spec 5]) j i

lemma succVal_spa0_mul (y : (vAlg R).A) (j i : SuccIdx) :
    succVal R (p1V R (spa0 R) * y) j i =
      (if j = .p0x then p1U R (spa0 R) * succVal R y .e i else 0) +
        (if j = .p0r then -p1U R (pa0 R) * succVal R y .e i else 0) := by
  rw [succVal_mul]
  have h : ∀ l, succVal R (p1V R (spa0 R)) j l =
      (if j = .p0x ∧ l = .e then p1U R (spa0 R) else 0) +
        (if j = .p0r ∧ l = .e then -p1U R (pa0 R) else 0) := fun l ↦ by
    rw [succVal_of_sMat succHom_spa0, sVal_add, p1u_add, val_sSingle, val_sSingle,
      show eP1 R SuccIdx.p0x.base * spa0 R * eP1 R SuccIdx.e.base = spa0 R from by
        change eP1 R 0 * spa0 R * eP1 R 4 = spa0 R; rw [eP1_mul_left R (hs_spa0 R) 0, mul_eP1_right R (hs_spa0 R) 4],
      show eP1 R SuccIdx.p0r.base * (-pa0 R) * eP1 R SuccIdx.e.base = -pa0 R from by
        change eP1 R 1 * (-pa0 R) * eP1 R 4 = -pa0 R; rw [mul_neg, eP1_mul_left R (c0_pa0 R).spec 1, neg_mul, mul_eP1_right R (c0_pa0 R).spec 4]]
    split_ifs <;> simp [p1u_zero, p1u_neg]
  simp_rw [h, add_mul, Finset.sum_add_distrib]
  congr 1
  · split_ifs with hj
    · rw [Finset.sum_eq_single .e (fun l _ hl ↦ by simp [hl]) (by simp), ite_eq_left ⟨hj, rfl⟩]
    · exact Finset.sum_eq_zero fun _ _ ↦ by simp [hj]
  · split_ifs with hj
    · rw [Finset.sum_eq_single .e (fun l _ hl ↦ by simp [hl]) (by simp), ite_eq_left ⟨hj, rfl⟩]
    · exact Finset.sum_eq_zero fun _ _ ↦ by simp [hj]

lemma succVal_spb2_mul (y : (vAlg R).A) (j i : SuccIdx) :
    succVal R (p1V R (spb2 R) * y) j i =
      (if j = .p0y then p1U R (spb2 R) * succVal R y .e i else 0) +
        (if j = .p0r then p1U R (pb1 R) * succVal R y .e i else 0) := by
  rw [succVal_mul]
  have h : ∀ l, succVal R (p1V R (spb2 R)) j l =
      (if j = .p0y ∧ l = .e then p1U R (spb2 R) else 0) +
        (if j = .p0r ∧ l = .e then p1U R (pb1 R) else 0) := fun l ↦ by
    rw [succVal_of_sMat succHom_spb2, sVal_add, p1u_add, val_sSingle, val_sSingle,
      show eP1 R SuccIdx.p0y.base * spb2 R * eP1 R SuccIdx.e.base = spb2 R from by
        change eP1 R 0 * spb2 R * eP1 R 4 = spb2 R; rw [eP1_mul_left R (hs_spb2 R) 0, mul_eP1_right R (hs_spb2 R) 4],
      show eP1 R SuccIdx.p0r.base * pb1 R * eP1 R SuccIdx.e.base = pb1 R from by
        change eP1 R 1 * pb1 R * eP1 R 4 = pb1 R; rw [eP1_mul_left R (c0_pb1 R).spec 1, mul_eP1_right R (c0_pb1 R).spec 4]]
    split_ifs <;> simp [p1u_zero]
  simp_rw [h, add_mul, Finset.sum_add_distrib]
  congr 1
  · split_ifs with hj
    · rw [Finset.sum_eq_single .e (fun l _ hl ↦ by simp [hl]) (by simp), ite_eq_left ⟨hj, rfl⟩]
    · exact Finset.sum_eq_zero fun _ _ ↦ by simp [hj]
  · split_ifs with hj
    · rw [Finset.sum_eq_single .e (fun l _ hl ↦ by simp [hl]) (by simp), ite_eq_left ⟨hj, rfl⟩]
    · exact Finset.sum_eq_zero fun _ _ ↦ by simp [hj]

end UBasics

/-! ## Section 2: Drinfeld contractions and `t`/`g` inverses in `uAlg R` -/

section UContractions

variable (R : Type) [CommRing R]

set_option backward.isDefEq.respectTransparency false in
abbrev p1TU (k : Fin 10) : P1Test R true := p1TestsU R true k
abbrev p1TUSize (k : Fin 10) : ℕ :=
  @DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TU R k)
abbrev δU (k : Fin 10) (a b : Fin (p1TUSize R k)) : (uAlg R).A :=
  @drinDelta R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) k a b
abbrev hU (k : Fin 10) (a b : Fin (p1TUSize R k)) : (uAlg R).A :=
  @drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) k a b
abbrev hUCast (k : Fin 10) {s : ℕ} (hs : p1TUSize R k = s) (a b : Fin s) : (uAlg R).A :=
  hU R k (Fin.cast hs.symm a) (Fin.cast hs.symm b)

private lemma eU_eq_drin (v : Fin 8) :
    (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
      (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) v) = eU R v := rfl

private lemma p1U_col_contract (k : Fin 10) {s : ℕ} (hs : p1TUSize R k = s)
    (v : Fin s → Fin 8) (deg : Fin s → ℤ) (δ : Fin s → Fin s → (uAlg R).A)
    (hv : ∀ i, @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TU R k) (Fin.cast hs.symm i) = v i)
    (hdg : ∀ i, @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TU R k) (Fin.cast hs.symm i) = deg i)
    (hδ : ∀ j i, δU R k (Fin.cast hs.symm j) (Fin.cast hs.symm i) = δ j i)
    {r : Fin 8} {q : ℤ} (x : Fin s → (uAlg R).A)
    (hx : ∀ b, USpec R (v b) r (q - deg b) (x b))
    (hdx : ∀ b, ∑ c, δ b c * x c + ((deg b).negOnePow : ℤ) • (uAlg R).d (x b) = 0) :
    ∃ y : Fin s → (uAlg R).A,
      (∀ a, USpec R (v a) r (q - 1 - deg a) (y a)) ∧
      (∀ a, ∑ c, δ a c * y c + ((deg a).negOnePow : ℤ) • (uAlg R).d (y a) = x a) := by
  let e := Fin.cast hs
  have hcb : ∀ b : Fin (p1TUSize R k), Fin.cast hs.symm (e b) = b := fun b ↦ by ext; rfl
  obtain ⟨y, hyL, hyR, hyM, hdy⟩ :=
    @drinCol_contract_gen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10)
      (p1TestsU R true) k r q (fun i ↦ x (e i))
      (fun b ↦ by
        have hb := hv (e b); rw [hcb b] at hb
        change eU R _ * x (e b) = x (e b); rw [hb]; exact (hx (e b)).left)
      (fun b ↦ (hx (e b)).right)
      (fun b ↦ by
        have hb := hdg (e b); rw [hcb b] at hb
        change x (e b) ∈ (uAlg R).grading _; rw [hb]; exact (hx (e b)).mem)
      (fun b ↦ by
        have hsum : ∑ c : Fin (p1TUSize R k), δU R k b c * x (e c) = ∑ c : Fin s, δ (e b) c * x c :=
          Fintype.sum_equiv (Fin.castOrderIso hs).toEquiv _ _ fun c ↦ by
            have h := hδ (e b) (e c); rw [hcb b, hcb c] at h; exact congrArg (· * x (e c)) h
        have hdb := hdg (e b); rw [hcb b] at hdb
        change (∑ c, δU R k b c * x (e c)) +
          ((@DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true)
            (p1TestsU R true k) b).negOnePow : ℤ) • (uAlg R).d (x (e b)) = 0
        rw [hsum, hdb]; exact hdx (e b))
  let y' : Fin (p1TUSize R k) → (uAlg R).A := fun c ↦ y c
  refine ⟨fun a ↦ y' (Fin.cast hs.symm a), fun a ↦ ⟨?_, hyR _, ?_⟩, fun a ↦ ?_⟩
  · have hl := hyL (Fin.cast hs.symm a); change eU R _ * _ = _ at hl; rwa [hv a] at hl
  · have hm := hyM (Fin.cast hs.symm a); rwa [hdg a] at hm
  · have hsum : ∑ c : Fin (p1TUSize R k), δU R k (Fin.cast hs.symm a) c * y' c =
        ∑ c : Fin s, δ a c * y' (Fin.cast hs.symm c) :=
      Fintype.sum_equiv (Fin.castOrderIso hs).toEquiv _ _ fun c ↦ by
        have h := hδ a (e c); rw [hcb c] at h
        change δU R k (Fin.cast hs.symm a) c * y' c = δ a (e c) * y' (Fin.cast hs.symm (e c))
        rw [h, hcb c]
    have hya := hdy (Fin.cast hs.symm a)
    change (∑ c, δU R k (Fin.cast hs.symm a) c * y' c) +
      ((@DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true)
        (p1TestsU R true k) (Fin.cast hs.symm a)).negOnePow : ℤ) • _ = _ at hya
    rwa [hsum, hdg a] at hya

private lemma p1U_row_contract (k : Fin 10) {s : ℕ} (hs : p1TUSize R k = s)
    (v : Fin s → Fin 8) (deg : Fin s → ℤ) (δ : Fin s → Fin s → (uAlg R).A)
    (hv : ∀ i, @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TU R k) (Fin.cast hs.symm i) = v i)
    (hdg : ∀ i, @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TU R k) (Fin.cast hs.symm i) = deg i)
    (hδ : ∀ j i, δU R k (Fin.cast hs.symm j) (Fin.cast hs.symm i) = δ j i)
    {l : Fin 8} {q : ℤ} (x : Fin s → (uAlg R).A)
    (hx : ∀ a, USpec R l (v a) (q + deg a) (x a))
    (hdx : ∀ c, (uAlg R).d (x c) = (q.negOnePow : ℤ) • ∑ a, x a * δ a c) :
    ∃ y : Fin s → (uAlg R).A,
      (∀ b, USpec R l (v b) (q - 1 + deg b) (y b)) ∧
      (∀ b, x b = ∑ c, y c * δ c b + (q.negOnePow : ℤ) • (uAlg R).d (y b)) := by
  let e := Fin.cast hs
  have hcb : ∀ b : Fin (p1TUSize R k), Fin.cast hs.symm (e b) = b := fun b ↦ by ext; rfl
  obtain ⟨y, hyL, hyR, hyM, hdy⟩ :=
    @drinRow_contract_gen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10)
      (p1TestsU R true) k l q (fun i ↦ x (e i))
      (fun a ↦ (hx (e a)).left)
      (fun a ↦ by
        have ha := hv (e a); rw [hcb a] at ha
        change x (e a) * eU R _ = x (e a); rw [ha]; exact (hx (e a)).right)
      (fun a ↦ by
        have ha := hdg (e a); rw [hcb a] at ha
        change x (e a) ∈ (uAlg R).grading _; rw [ha]; exact (hx (e a)).mem)
      (fun c ↦ by
        have hsum : ∑ a : Fin (p1TUSize R k), x (e a) * δU R k a c = ∑ a : Fin s, x a * δ a (e c) :=
          Fintype.sum_equiv (Fin.castOrderIso hs).toEquiv _ _ fun a ↦ by
            have h := hδ (e a) (e c); rw [hcb a, hcb c] at h; exact congrArg (x (e a) * ·) h
        exact (hdx (e c)).trans (congrArg ((q.negOnePow : ℤ) • ·) hsum.symm))
  let y' : Fin (p1TUSize R k) → (uAlg R).A := fun c ↦ y c
  refine ⟨fun b ↦ y' (Fin.cast hs.symm b), fun b ↦ ⟨hyL _, ?_, ?_⟩, fun b ↦ ?_⟩
  · have hr := hyR (Fin.cast hs.symm b); change _ * eU R _ = _ at hr; rwa [hv b] at hr
  · have hm := hyM (Fin.cast hs.symm b); rwa [hdg b] at hm
  · have hsum : ∑ c : Fin (p1TUSize R k), y' c * δU R k c (Fin.cast hs.symm b) =
        ∑ c : Fin s, y' (Fin.cast hs.symm c) * δ c b :=
      Fintype.sum_equiv (Fin.castOrderIso hs).toEquiv _ _ fun c ↦ by
        have h := hδ (e c) b; rw [hcb c] at h
        change y' c * δU R k c (Fin.cast hs.symm b) = y' (Fin.cast hs.symm (e c)) * δ (e c) b
        rw [h, hcb c]
    have hyb := hdy (Fin.cast hs.symm b)
    change x b = (∑ c, y' c * δU R k c (Fin.cast hs.symm b)) + _ at hyb
    rwa [hsum] at hyb

/-- Explicit homotopy inverse of `t` in `uAlg R`. -/
def uTInv : (uAlg R).A := hUCast R 0 (s := 2) rfl 1 0
def uTHomL : (uAlg R).A := hUCast R 0 (s := 2) rfl 1 1
def uTHomR : (uAlg R).A := -hUCast R 0 (s := 2) rfl 0 0

private lemma hU_spec (k : Fin 10) (a b : Fin (p1TUSize R k)) :
    USpec R
      (@DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TU R k) a)
      (@DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TU R k) b)
      (@DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TU R k) b -
        @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TU R k) a - 1)
      (hU R k a b) where
  left := by
    rw [← eU_eq_drin R, @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10)]
    exact @drinGen_l R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) k a b
  right := by
    rw [← eU_eq_drin R, @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10)]
    exact @drinGen_r R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) k a b
  mem := @drinGen_mem R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) k a b

private lemma hU_d (k : Fin 10) (a b : Fin (p1TUSize R k)) :
    (uAlg R).d (hU R k a b) =
      (if a = b then
        ((@DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TU R k) a).negOnePow : ℤ) •
          eU R (@DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TU R k) a)
       else 0) -
      ((@DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TU R k) a).negOnePow : ℤ) •
        ∑ c, δU R k a c * hU R k c b -
      ((@DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TU R k) a).negOnePow : ℤ) •
        ∑ c, hU R k a c * δU R k c b := by
  have h := @drin_d_gen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) k a b
  refine h.trans ?_
  dsimp only [drinGenBoundary, drinDelta, dSign, δU]
  congr 2; split_ifs with hab
  · congr 1
    exact (@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10)
      (p1TestsU R true) _).symm
  · rfl

lemma uTInv_spec : USpec R 5 4 0 (uTInv R) := hU_spec R 0 (Fin.cast rfl (1 : Fin 2)) (Fin.cast rfl (0 : Fin 2))
lemma uTHomL_spec : USpec R 5 5 (-1) (uTHomL R) := hU_spec R 0 (Fin.cast rfl (1 : Fin 2)) (Fin.cast rfl (1 : Fin 2))
lemma uTHomR_spec : USpec R 4 4 (-1) (uTHomR R) := (hU_spec R 0 (Fin.cast rfl (0 : Fin 2)) (Fin.cast rfl (0 : Fin 2))).neg

private lemma hU_d_tInv (a b : Fin 2) :
    (uAlg R).d (hUCast R 0 (s := 2) rfl a b) =
      (if a = b then (((![0, -1] : Fin 2 → ℤ) a).negOnePow : ℤ) • eU R ((![4, 5] : Fin 2 → Fin 8) a) else 0) -
      (((![0, -1] : Fin 2 → ℤ) a).negOnePow : ℤ) •
        ∑ c : Fin 2, (match a.1, c.1 with | 0, 1 => p1U R (at_ R) | _, _ => 0) * hUCast R 0 (s := 2) rfl c b -
      (((![0, -1] : Fin 2 → ℤ) a).negOnePow : ℤ) •
        ∑ c : Fin 2, hUCast R 0 (s := 2) rfl a c * (match c.1, b.1 with | 0, 1 => p1U R (at_ R) | _, _ => 0) := by
  have h := hU_d R 0 (Fin.cast rfl a) (Fin.cast rfl b)
  refine h.trans ?_
  have hs1 : ∑ c : Fin (p1TUSize R 0), δU R 0 (Fin.cast rfl a) c * hU R 0 c (Fin.cast rfl b) =
      ∑ c : Fin 2, (match a.1, c.1 with | 0, 1 => p1U R (at_ R) | _, _ => 0) * hUCast R 0 (s := 2) rfl c b :=
    Finset.sum_congr rfl fun c _ ↦ by
      have hδ : ∀ i j : Fin 2, δU R 0 (Fin.cast rfl i) (Fin.cast rfl j) =
          match i.1, j.1 with | 0, 1 => p1U R (at_ R) | _, _ => 0 := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> first | rfl | exact p1u_zero
      exact congrArg (· * hUCast R 0 (s := 2) rfl c b) (hδ a c)
  have hs2 : ∑ c : Fin (p1TUSize R 0), hU R 0 (Fin.cast rfl a) c * δU R 0 c (Fin.cast rfl b) =
      ∑ c : Fin 2, hUCast R 0 (s := 2) rfl a c * (match c.1, b.1 with | 0, 1 => p1U R (at_ R) | _, _ => 0) :=
    Finset.sum_congr rfl fun c _ ↦ by
      have hδ : ∀ i j : Fin 2, δU R 0 (Fin.cast rfl i) (Fin.cast rfl j) =
          match i.1, j.1 with | 0, 1 => p1U R (at_ R) | _, _ => 0 := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> first | rfl | exact p1u_zero
      exact congrArg (hUCast R 0 (s := 2) rfl a c * ·) (hδ c b)
  rw [hs1, hs2]; fin_cases a <;> fin_cases b <;> rfl

lemma uTInv_d : (uAlg R).d (uTInv R) = 0 := by
  unfold uTInv; rw [hU_d_tInv, Fin.sum_univ_two, Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
    zero_mul, mul_zero, add_zero, smul_zero, sub_self]

lemma uTHomL_d : (uAlg R).d (uTHomL R) = uTInv R * p1U R (at_ R) - eU R 5 := by
  unfold uTHomL uTInv; rw [hU_d_tInv, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
    zero_mul, mul_zero, add_zero, smul_zero, sub_zero,
    show ((-1 : ℤ).negOnePow : ℤ) = -1 from by decide, neg_one_zsmul]; abel

lemma uTHomR_d : (uAlg R).d (uTHomR R) = p1U R (at_ R) * uTInv R - eU R 4 := by
  unfold uTHomR uTInv; rw [ud_neg, hU_d_tInv, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
    zero_mul, mul_zero, add_zero, zero_add, smul_zero, sub_zero,
    Int.negOnePow_zero, Units.val_one, one_zsmul]; abel

def uGHomR : (uAlg R).A := p1U R (aEta R) * uTInv R + uTHomR R

lemma uGHomR_spec : USpec R 4 4 (-1) (uGHomR R) :=
  ((USpec.ofHS (hs_aEta R)).mul (uTInv_spec R)).cast_deg (by ring) |>.add (uTHomR_spec R)

lemma uGHomR_d : (uAlg R).d (uGHomR R) = p1U R (ag R) * uTInv R - eU R 4 := by
  unfold uGHomR
  rw [ud_add, ud_mul_rcl (USpec.ofHS (hs_aEta R)).mem (uTInv_d R), p1u_d_eta, uTHomR_d, sub_mul]; abel

/-- Cancel `p1U R (at_ R)` on the left of a closed element `a` given `d w = t * a`. -/
lemma uCancelT_left {r : Fin 8} {m : ℤ} {a w : (uAlg R).A}
    (ha : USpec R 5 r m a) (hw : USpec R 4 r (m - 1) w)
    (hda : (uAlg R).d a = 0) (hdw : (uAlg R).d w = p1U R (at_ R) * a) :
    ∃ z : (uAlg R).A, USpec R 5 r (m - 1) z ∧ (uAlg R).d z = a := by
  refine ⟨uTInv R * w - uTHomL R * a,
    ((uTInv_spec R).mul hw).cast_deg (by ring) |>.sub (((uTHomL_spec R).mul ha).cast_deg (by ring)), ?_⟩
  rw [ud_sub, ud_mul0_cl (uTInv_spec R).mem (uTInv_d R) w, hdw,
    ud_mul_rcl (uTHomL_spec R).mem hda, uTHomL_d, sub_mul, ha.left, mul_assoc]; abel

/-- Cancel `p1U R (ag R)` on the right of a closed `(a₁, a₀)` pair. -/
lemma uCancelG_right {sP : pathAlgebra R (P1V true)} {m : ℤ}
    {a₁ a₀ w₁ w₀ : (uAlg R).A} (hsP : Closed0 (withPin := true) R 0 1 sP)
    (ha₁ : USpec R 1 4 m a₁) (ha₀ : USpec R 0 4 (m - 1) a₀)
    (hw₁ : USpec R 1 5 (m - 1) w₁) (hw₀ : USpec R 0 5 (m - 2) w₀)
    (hda₁ : (uAlg R).d a₁ = 0) (hda₀ : (uAlg R).d a₀ = p1U R sP * a₁)
    (hdw₁ : (uAlg R).d w₁ = a₁ * p1U R (ag R))
    (hdw₀ : (uAlg R).d w₀ = a₀ * p1U R (ag R) - p1U R sP * w₁) :
    ∃ z₁ z₀ : (uAlg R).A,
      USpec R 1 4 (m - 1) z₁ ∧ USpec R 0 4 (m - 2) z₀ ∧
      (uAlg R).d z₁ = a₁ ∧ (uAlg R).d z₀ = a₀ - p1U R sP * z₁ := by
  have hg := UClosed0.ofC0 (c0_g (withPin := true) R)
  have hs := UClosed0.ofC0 hsP
  let ε : ℤ := (m.negOnePow : ℤ)
  refine ⟨w₁ * uTInv R - ε • (a₁ * uGHomR R),
    w₀ * uTInv R + ε • (a₀ * uGHomR R),
    ((hw₁.mul (uTInv_spec R)).cast_deg (by ring)).sub
      ⟨by rw [mul_smul_comm, ← mul_assoc, ha₁.left],
       by rw [smul_mul_assoc, mul_assoc, (uGHomR_spec R).right],
       zsmul_mem ((ha₁.mul (uGHomR_spec R)).cast_deg (by ring)).mem _⟩,
    ((hw₀.mul (uTInv_spec R)).cast_deg (by ring)).add
      ⟨by rw [mul_smul_comm, ← mul_assoc, ha₀.left],
       by rw [smul_mul_assoc, mul_assoc, (uGHomR_spec R).right],
       zsmul_mem ((ha₀.mul (uGHomR_spec R)).cast_deg (by ring)).mem _⟩, ?_, ?_⟩
  · have hε : ε * ε = 1 := by simp [ε, ← Units.val_mul]
    rw [ud_sub, ud_mul_rcl hw₁.mem (uTInv_d R), hdw₁, ud_zsmul, ud_mul ha₁.mem, hda₁, zero_mul,
      zero_add, uGHomR_d, smul_smul, hε, one_zsmul, mul_sub, ha₁.right, mul_assoc]; abel
  · have hε : ε * ((m - 1).negOnePow : ℤ) = -1 := by
      rw [show m - 1 = m + (-1) by ring, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one]
      simp [ε, ← mul_assoc, ← Units.val_mul]
    rw [ud_add, ud_mul_rcl hw₀.mem (uTInv_d R), hdw₀, ud_zsmul, ud_mul ha₀.mem, hda₀, uGHomR_d,
      smul_add, smul_smul, hε, neg_one_zsmul, sub_mul, mul_sub, mul_sub,
      ha₀.right, mul_assoc]; simp only [mul_assoc, mul_smul_comm]; abel

/-- Full `cone3` cancellation in `uAlg R` (tests `1 = P0Zero`, `2 = P1Inf`). -/
lemma uCone3_cancel_full {k : Fin 10} {sP f₁ f₀ : pathAlgebra R (P1V true)}
    (hsz : p1TUSize R k = 3)
    (hv : ∀ i : Fin 3, @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TU R k) (Fin.cast hsz.symm i) =
      match i.1 with | 0 => 0 | 1 => 1 | _ => 4)
    (hdg : ∀ i : Fin 3, @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TU R k) (Fin.cast hsz.symm i) =
      match i.1 with | 0 => 1 | 1 => 0 | _ => -1)
    (hδ : ∀ j i : Fin 3, δU R k (Fin.cast hsz.symm j) (Fin.cast hsz.symm i) =
      match j.1, i.1 with | 0, 1 => p1U R sP | 1, 2 => p1U R f₁ | 0, 2 => p1U R f₀ | _, _ => 0)
    {r : Fin 8} {m : ℤ} {a c₁ c₀ : (uAlg R).A}
    (ha : USpec R 4 r m a) (hc₁ : USpec R 1 r (m - 1) c₁) (hc₀ : USpec R 0 r (m - 2) c₀)
    (hda : (uAlg R).d a = 0) (hdc₁ : (uAlg R).d c₁ = p1U R f₁ * a)
    (hdc₀ : (uAlg R).d c₀ = p1U R f₀ * a - p1U R sP * c₁) :
    ∃ w w₁ w₀ : (uAlg R).A,
      USpec R 4 r (m - 1) w ∧ USpec R 1 r (m - 2) w₁ ∧ USpec R 0 r (m - 3) w₀ ∧
      (uAlg R).d w = a ∧
      (uAlg R).d w₁ = p1U R f₁ * w - c₁ ∧
      (uAlg R).d w₀ = p1U R f₀ * w - p1U R sP * w₁ + c₀ := by
  let x : Fin 3 → (uAlg R).A := fun i ↦ match i.1 with | 0 => c₀ | 1 => -c₁ | _ => a
  obtain ⟨y, hy, hdy⟩ := p1U_col_contract R k hsz
    (fun i ↦ match i.1 with | 0 => 0 | 1 => 1 | _ => 4)
    (fun i ↦ match i.1 with | 0 => 1 | 1 => 0 | _ => -1)
    (fun j i ↦ match j.1, i.1 with | 0, 1 => p1U R sP | 1, 2 => p1U R f₁ | 0, 2 => p1U R f₀ | _, _ => 0)
    hv hdg hδ (r := r) (q := m - 1) x
    (fun b ↦ by
      fin_cases b
      · exact hc₀.cast_deg (by change m - 2 = m - 1 - 1; ring)
      · exact hc₁.neg.cast_deg (by change m - 1 = m - 1 - 0; ring)
      · exact ha.cast_deg (by change m = m - 1 - (-1); ring))
    (fun b ↦ by
      fin_cases b <;> rw [Fin.sum_univ_three]
      · change 0 * c₀ + p1U R sP * (-c₁) + p1U R f₀ * a + ((1 : ℤ).negOnePow : ℤ) • (uAlg R).d c₀ = 0
        rw [zero_mul, zero_add, hdc₀, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul, mul_neg]; abel
      · change 0 * c₀ + 0 * (-c₁) + p1U R f₁ * a + ((0 : ℤ).negOnePow : ℤ) • (uAlg R).d (-c₁) = 0
        rw [zero_mul, zero_add, zero_mul, zero_add, ud_neg, hdc₁, Int.negOnePow_zero, Units.val_one, one_zsmul]; abel
      · change 0 * c₀ + 0 * (-c₁) + 0 * a + ((-1 : ℤ).negOnePow : ℤ) • (uAlg R).d a = 0
        rw [zero_mul, zero_add, zero_mul, zero_add, zero_mul, zero_add, hda, smul_zero])
  have h0 := hdy 0; have h1 := hdy 1; have h2 := hdy 2
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, x,
    zero_mul, add_zero, zero_add, Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg,
    Units.val_neg, Units.val_one, one_zsmul, neg_one_zsmul] at h0 h1 h2
  refine ⟨-y 2, y 1, -y 0,
    (hy 2).neg.cast_deg (by change m - 1 - 1 - (-1) = m - 1; ring),
    (hy 1).cast_deg (by change m - 1 - 1 - 0 = m - 2; ring),
    (hy 0).neg.cast_deg (by change m - 1 - 1 - 1 = m - 3; ring),
    by rw [ud_neg]; exact h2,
    by rw [mul_neg, eq_sub_of_add_eq' h1]; abel,
    by rw [ud_neg, mul_neg]
       have h0' : (uAlg R).d (y 0) = p1U R sP * y 1 + p1U R f₀ * y 2 - c₀ := by rw [← h0]; abel
       rw [h0']; abel⟩

lemma uCone3_p0Zero {r : Fin 8} {m : ℤ} {a c₁ c₀ : (uAlg R).A}
    (ha : USpec R 4 r m a) (hc₁ : USpec R 1 r (m - 1) c₁) (hc₀ : USpec R 0 r (m - 2) c₀)
    (hda : (uAlg R).d a = 0) (hdc₁ : (uAlg R).d c₁ = p1U R (pa0 R) * a)
    (hdc₀ : (uAlg R).d c₀ = p1U R (spa0 R) * a - p1U R (yP R) * c₁) :
    ∃ w w₁ w₀ : (uAlg R).A,
      USpec R 4 r (m - 1) w ∧ USpec R 1 r (m - 2) w₁ ∧ USpec R 0 r (m - 3) w₀ ∧
      (uAlg R).d w = a ∧
      (uAlg R).d w₁ = p1U R (pa0 R) * w - c₁ ∧
      (uAlg R).d w₀ = p1U R (spa0 R) * w - p1U R (yP R) * w₁ + c₀ :=
  uCone3_cancel_full R (k := 1) rfl (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> rfl) (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1u_zero)
    ha hc₁ hc₀ hda hdc₁ hdc₀

lemma uCone3_p1Inf {r : Fin 8} {m : ℤ} {a c₁ c₀ : (uAlg R).A}
    (ha : USpec R 4 r m a) (hc₁ : USpec R 1 r (m - 1) c₁) (hc₀ : USpec R 0 r (m - 2) c₀)
    (hda : (uAlg R).d a = 0) (hdc₁ : (uAlg R).d c₁ = p1U R (pb1 R) * a)
    (hdc₀ : (uAlg R).d c₀ = p1U R (spb2 R) * a - p1U R (xP R) * c₁) :
    ∃ w w₁ w₀ : (uAlg R).A,
      USpec R 4 r (m - 1) w ∧ USpec R 1 r (m - 2) w₁ ∧ USpec R 0 r (m - 3) w₀ ∧
      (uAlg R).d w = a ∧
      (uAlg R).d w₁ = p1U R (pb1 R) * w - c₁ ∧
      (uAlg R).d w₀ = p1U R (spb2 R) * w - p1U R (xP R) * w₁ + c₀ :=
  uCone3_cancel_full R (k := 2) rfl (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> rfl) (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1u_zero)
    ha hc₁ hc₀ hda hdc₁ hdc₀

/-- Row cancellation for `p1TestQ1Zero` (`k = 3`: `0 ↦ 5`, `1 ↦ 6`, `2 ↦ 7`, `δ 0 2 = q1₀ xQ`, `δ 1 2 = yQ`). -/
lemma uFork3_q1Zero_row {l : Fin 8} {q : ℤ} {a b c : (uAlg R).A}
    (ha : USpec R l 5 q a) (hb : USpec R l 6 q b) (hc : USpec R l 7 (q - 1) c)
    (hda : (uAlg R).d a = 0) (hdb : (uAlg R).d b = 0)
    (hdc : (uAlg R).d c = a * p1U R (aq1 R 0 * xQ R) + b * p1U R (yQ R)) :
    ∃ u v w : (uAlg R).A,
      USpec R l 5 (q - 1) u ∧ USpec R l 6 (q - 1) v ∧ USpec R l 7 (q - 2) w ∧
      (uAlg R).d u = a ∧ (uAlg R).d v = b ∧
      (uAlg R).d w = c - (u * p1U R (aq1 R 0 * xQ R) + v * p1U R (yQ R)) := by
  let ε : ℤ := (q.negOnePow : ℤ)
  have hε : ε * ε = 1 := by simp [ε, ← Units.val_mul]
  let x : Fin 3 → (uAlg R).A := fun i ↦ match i.1 with | 0 => a | 1 => b | _ => ε • c
  obtain ⟨y, hy, hdy⟩ := p1U_row_contract R 3 (s := 3) rfl
    (fun i ↦ match i.1 with | 0 => 5 | 1 => 6 | _ => 7)
    (fun i ↦ match i.1 with | 0 => 0 | 1 => 0 | _ => -1)
    (fun j i ↦ match j.1, i.1 with | 0, 2 => p1U R (aq1 R 0 * xQ R) | 1, 2 => p1U R (yQ R) | _, _ => 0)
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1u_zero)
    (l := l) (q := q) x
    (fun i ↦ by
      fin_cases i
      · exact ha.cast_deg (by change q = q + 0; ring)
      · exact hb.cast_deg (by change q = q + 0; ring)
      · exact ⟨by change eU R l * (ε • c) = ε • c; rw [mul_smul_comm, hc.left],
          by change (ε • c) * eU R 7 = ε • c; rw [smul_mul_assoc, hc.right],
          by change ε • c ∈ _; exact zsmul_mem (hc.cast_deg (by change q - 1 = q + (-1); ring)).mem _⟩)
    (fun i ↦ by
      fin_cases i <;> rw [Fin.sum_univ_three]
      · change (uAlg R).d a = ε • (a * 0 + b * 0 + _ * 0); simp [hda]
      · change (uAlg R).d b = ε • (a * 0 + b * 0 + _ * 0); simp [hdb]
      · change (uAlg R).d (ε • c) = ε • (a * p1U R (aq1 R 0 * xQ R) + b * p1U R (yQ R) + _ * 0)
        rw [ud_zsmul, hdc, mul_zero, add_zero])
  have h0 := hdy 0; have h1 := hdy 1; have h2 := hdy 2
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, x,
    mul_zero, add_zero, zero_add] at h0 h1 h2
  refine ⟨ε • y 0, ε • y 1, y 2,
    ⟨by rw [mul_smul_comm, (hy 0).left], by rw [smul_mul_assoc]; exact congrArg (ε • ·) (hy 0).right,
     zsmul_mem ((hy 0).cast_deg (by change q - 1 + 0 = q - 1; ring)).mem _⟩,
    ⟨by rw [mul_smul_comm, (hy 1).left], by rw [smul_mul_assoc]; exact congrArg (ε • ·) (hy 1).right,
     zsmul_mem ((hy 1).cast_deg (by change q - 1 + 0 = q - 1; ring)).mem _⟩,
    (hy 2).cast_deg (by change q - 1 + (-1) = q - 2; ring),
    by rw [ud_zsmul]; exact h0.symm,
    by rw [ud_zsmul]; exact h1.symm,
    by have h2' := congrArg (ε • ·) h2
       rw [smul_smul, hε, one_zsmul, smul_add, smul_smul, hε, one_zsmul] at h2'
       rw [h2', smul_add, smul_mul_assoc, smul_mul_assoc]; abel⟩

/-- Two-row `yP`-compatible cancellation of `q1₀ xQ` mod `yQ` in `uAlg R`. -/
lemma uFork3_q1Zero_PQ {m : ℤ} {a₁ a₀ b₁ b₀ c₁ c₀ : (uAlg R).A}
    (ha₁ : USpec R 1 5 m a₁) (ha₀ : USpec R 0 5 (m - 1) a₀)
    (hb₁ : USpec R 1 6 m b₁) (hb₀ : USpec R 0 6 (m - 1) b₀)
    (hc₁ : USpec R 1 7 (m - 1) c₁) (hc₀ : USpec R 0 7 (m - 2) c₀)
    (hda₁ : (uAlg R).d a₁ = 0) (hda₀ : (uAlg R).d a₀ = p1U R (yP R) * a₁)
    (hdb₁ : (uAlg R).d b₁ = 0) (hdb₀ : (uAlg R).d b₀ = p1U R (yP R) * b₁)
    (hdc₁ : (uAlg R).d c₁ = a₁ * p1U R (aq1 R 0 * xQ R) + b₁ * p1U R (yQ R))
    (hdc₀ : (uAlg R).d c₀ = a₀ * p1U R (aq1 R 0 * xQ R) + b₀ * p1U R (yQ R) - p1U R (yP R) * c₁) :
    ∃ u₁ u₀ : (uAlg R).A,
      USpec R 1 5 (m - 1) u₁ ∧ USpec R 0 5 (m - 2) u₀ ∧
      (uAlg R).d u₁ = a₁ ∧ (uAlg R).d u₀ = a₀ - p1U R (yP R) * u₁ := by
  have hyP := UClosed0.ofC0 (c0_yP (withPin := true) R)
  obtain ⟨u₁, v₁, w₁, hu₁, hv₁, hw₁, hdu₁, hdv₁, hdw₁⟩ :=
    uFork3_q1Zero_row R ha₁ hb₁ hc₁ hda₁ hdb₁ hdc₁
  obtain ⟨u₀, _, _, hu₀, _, _, hdu₀, _, _⟩ := uFork3_q1Zero_row R (q := m - 1)
    (ha₀.sub ((hyP.spec.mul hu₁).cast_deg (by ring)))
    (hb₀.sub ((hyP.spec.mul hv₁).cast_deg (by ring)))
    ((hc₀.add ((hyP.spec.mul hw₁).cast_deg (by ring))).cast_deg (by ring))
    (by rw [ud_sub, hda₀, ud_mul0_cl hyP.spec.mem hyP.closed, hdu₁, sub_self])
    (by rw [ud_sub, hdb₀, ud_mul0_cl hyP.spec.mem hyP.closed, hdv₁, sub_self])
    (by rw [ud_add, hdc₀, ud_mul0_cl hyP.spec.mem hyP.closed, hdw₁, sub_mul, sub_mul, mul_sub,
          mul_add, mul_assoc, mul_assoc]; abel)
  exact ⟨u₁, u₀, hu₁, hu₀.cast_deg (by ring), hdu₁, hdu₀⟩

end UContractions

/-! ## Section 3: `PredSuccDivCompare` and existence from `(H, R4, I)` -/

section DivCompare

variable (R : Type) [CommRing R]

/-- Homotopy comparison of the three divided predecessor entries `D.zero.q0.h₇`, `D.inf.q1.h₇`,
`D.zero.v.h₇` (appearing in `p1PredDelta`) against `aq0 0`, `-aq1 2`, `aV 0` under `p1SuccHom`
at both `.q1r` (`kq0, kq1, kv`) and `.q1x`/`.q1y` (`lq0, lq1, lv`). -/
structure PredSuccDivCompare (D : PredData R) : Type where
  kq0 : (uAlg R).A
  kq0_spec : USpec R 5 6 (-1) kq0
  d_kq0 : (uAlg R).d kq0 = succVal R D.zero.q0.h₇ .h .q1r - p1U R (aq0 R 0)
  lq0 : (uAlg R).A
  lq0_spec : USpec R 5 7 (-2) lq0
  d_lq0 : (uAlg R).d lq0 = succVal R D.zero.q0.h₇ .h .q1x + kq0 * p1U R (yQ R)
  kq1 : (uAlg R).A
  kq1_spec : USpec R 5 6 (-1) kq1
  d_kq1 : (uAlg R).d kq1 = -succVal R D.inf.q1.h₇ .h .q1r - p1U R (aq1 R 2)
  lq1 : (uAlg R).A
  lq1_spec : USpec R 5 7 (-2) lq1
  d_lq1 : (uAlg R).d lq1 = -succVal R D.inf.q1.h₇ .h .q1y - kq1 * p1U R (xQ R)
  kv : (uAlg R).A
  kv_spec : USpec R 5 6 (-1) kv
  d_kv : (uAlg R).d kv = succVal R D.zero.v.h₇ .h .q1r - p1U R (aV R 0)
  lv : (uAlg R).A
  lv_spec : USpec R 5 7 (-2) lv
  d_lv : (uAlg R).d lv = succVal R D.zero.v.h₇ .h .q1x + kv * p1U R (yQ R)

/-- Nullhomotopy of `sv D.zero.p1.h₀` at `(.p0r, .e)` and `(.p0x, .e)`. -/
structure PredSuccP1ZeroNull (D : PredData R) : Type where
  r : (uAlg R).A
  x : (uAlg R).A
  r_spec : USpec R 1 4 (-2) r
  x_spec : USpec R 0 4 (-3) x
  dr : (uAlg R).d r = succVal R D.zero.p1.h₀ .p0r .e
  dx : (uAlg R).d x = succVal R D.zero.p1.h₀ .p0x .e + p1U R (yP R) * r

/-- Nullhomotopy of `sv D.zero.n.h₀` at `(.p0r, .e)` and `(.p0x, .e)`. -/
structure PredSuccNZeroNull (D : PredData R) : Type where
  r : (uAlg R).A
  x : (uAlg R).A
  r_spec : USpec R 1 4 (-2) r
  x_spec : USpec R 0 4 (-3) x
  dr : (uAlg R).d r = succVal R D.zero.n.h₀ .p0r .e
  dx : (uAlg R).d x = succVal R D.zero.n.h₀ .p0x .e + p1U R (yP R) * r

/-- Nullhomotopy of `sv D.inf.p0.h₀` at `(.p0r, .e)` and `(.p0y, .e)`. -/
structure PredSuccP0InfNull (D : PredData R) : Type where
  r : (uAlg R).A
  y : (uAlg R).A
  r_spec : USpec R 1 4 (-2) r
  y_spec : USpec R 0 4 (-3) y
  dr : (uAlg R).d r = succVal R D.inf.p0.h₀ .p0r .e
  dy : (uAlg R).d y = succVal R D.inf.p0.h₀ .p0y .e - p1U R (xP R) * r

variable {R}

lemma succVal_mul_xQ (x : (vAlg R).A) (j i : SuccIdx) :
    succVal R (x * p1V R (xQ R)) j i = if i = .q1x then succVal R x j .q0 * eU R 7 else 0 :=
  succVal_mul_sSingle_right x succHom_xQ (by change eP1 R 7 * eP1 R 7 * eP1 R 7 = eP1 R 7; rw [eP1_idem, eP1_idem]) j i

lemma succVal_mul_yQ (x : (vAlg R).A) (j i : SuccIdx) :
    succVal R (x * p1V R (yQ R)) j i = if i = .q1y then succVal R x j .q0 * eU R 7 else 0 :=
  succVal_mul_sSingle_right x succHom_yQ (by change eP1 R 7 * eP1 R 7 * eP1 R 7 = eP1 R 7; rw [eP1_idem, eP1_idem]) j i

lemma succVal_xP_mul (y : (vAlg R).A) (j i : SuccIdx) :
    succVal R (p1V R (xP R) * y) j i = if j = .p0x then eU R 0 * succVal R y .p1 i else 0 :=
  succVal_mul_sSingle_left y succHom_xP (by change eP1 R 0 * eP1 R 0 * eP1 R 0 = eP1 R 0; rw [eP1_idem, eP1_idem]) j i

lemma succVal_yP_mul (y : (vAlg R).A) (j i : SuccIdx) :
    succVal R (p1V R (yP R) * y) j i = if j = .p0y then eU R 0 * succVal R y .p1 i else 0 :=
  succVal_mul_sSingle_left y succHom_yP (by change eP1 R 0 * eP1 R 0 * eP1 R 0 = eP1 R 0; rw [eP1_idem, eP1_idem]) j i

lemma succVal_q0_h7_d_q1r (D : PredData R) :
    (uAlg R).d (succVal R D.zero.q0.h₇ .h .q1r) = 0 := by
  have h := congrArg (fun z ↦ succVal R z .h .q1r) D.zero.q0.dh₇
  rw [succVal_d_h_q1r D.zero.q0.h₇_spec.mem, succVal_sub,
    succVal_mul_yQ, ite_eq_right (by decide), sub_zero] at h
  rw [h, p1V_mul, succVal_mul_xQ, ite_eq_right (by decide)]

lemma succVal_v_h7_d_q1r (D : PredData R) :
    (uAlg R).d (succVal R D.zero.v.h₇ .h .q1r) = 0 := by
  have h := congrArg (fun z ↦ succVal R z .h .q1r) D.zero.v.dh₇
  rw [succVal_d_h_q1r D.zero.v.h₇_spec.mem, succVal_sub,
    succVal_mul_yQ, ite_eq_right (by decide), sub_zero] at h
  rw [h, p1V_mul, succVal_mul_xQ, ite_eq_right (by decide)]

lemma succVal_q1_h7_d_q1r (D : PredData R) :
    (uAlg R).d (succVal R D.inf.q1.h₇ .h .q1r) = 0 := by
  have h := congrArg (fun z ↦ succVal R z .h .q1r) D.inf.q1.dh₇
  rw [succVal_d_h_q1r D.inf.q1.h₇_spec.mem, succVal_sub,
    succVal_mul_xQ, ite_eq_right (by decide), sub_zero] at h
  rw [h, p1V_mul, succVal_mul_yQ, ite_eq_right (by decide)]

lemma succVal_p1V_mul_q1x {a : pathAlgebra R (P1V true)} {m : SMat (withPin := true) R}
    (ha : (p1SuccHom R true).toAlgebraHom (p1V R a) = sToUMat R true m)
    {b : pathAlgebra R (P1V true)} (hb : m = sSingle R .h .q0 b)
    (hbr : eP1 R 5 * b * eP1 R 7 = b) (hb7 : b * eP1 R 7 = b) (i : SuccIdx) :
    succVal R (p1V R (a * xQ R)) .h i = if i = .q1x then p1U R b else 0 := by
  rw [p1V_mul, succVal_mul_xQ, succVal_of_sMat ha, hb, val_sSingle,
    if_pos (show SuccIdx.h = .h ∧ SuccIdx.q0 = .q0 from ⟨rfl, rfl⟩)]
  split_ifs
  · change p1U R (eP1 R 5 * b * eP1 R 7) * eU R 7 = p1U R b; rw [hbr, ← p1u_mul, hb7]
  · rfl

lemma succVal_q0_h7_d_q1x (D : PredData R) :
    (uAlg R).d (succVal R D.zero.q0.h₇ .h .q1x) =
      p1U R (aq0 R 0 * yQ R) - succVal R D.zero.q0.h₇ .h .q1r * p1U R (yQ R) := by
  have h := congrArg (fun z ↦ succVal R z .h .q1x) D.zero.q0.dh₇
  have hr : succVal R (p1V R (aq0 R 0 * xQ R)) .h .q1x = p1U R (aq0 R 0 * yQ R) := by
    have hs := (c0_aq0 (withPin := true) R 0).mul (c0_yQ (withPin := true) R)
    exact (succVal_p1V_mul_q1x (succHom_q0 0) rfl
      (by rw [eP1_mul_left R hs.spec 5, mul_eP1_right R hs.spec 7]) (mul_eP1_right R hs.spec 7) .q1x).trans
      (if_pos rfl)
  rw [succVal_d_h_q1x D.zero.q0.h₇_spec.mem, succVal_sub,
    succVal_mul_yQ, ite_eq_right (by decide), sub_zero, hr] at h
  exact eq_sub_of_add_eq h

lemma succVal_q0_h7_d_q1y (D : PredData R) :
    (uAlg R).d (succVal R D.zero.q0.h₇ .h .q1y) =
      -succVal R D.zero.q0.h₆ .h .q0 + succVal R D.zero.q0.h₇ .h .q1r * p1U R (xQ R) := by
  have h := congrArg (fun z ↦ succVal R z .h .q1y) D.zero.q0.dh₇
  have hr : succVal R (p1V R (aq0 R 0 * xQ R)) .h .q1y = 0 := by
    rw [p1V_mul, succVal_mul_xQ, ite_eq_right (by decide)]
  rw [succVal_d_h_q1y D.zero.q0.h₇_spec.mem, succVal_sub, succVal_mul_yQ, ite_eq_left rfl,
    (succVal_spec D.zero.q0.h₆_spec .h .q0).right, hr, zero_sub] at h
  exact eq_add_of_sub_eq h

lemma succVal_v_h7_d_q1x (D : PredData R) :
    (uAlg R).d (succVal R D.zero.v.h₇ .h .q1x) =
      p1U R (aV R 0 * yQ R) - succVal R D.zero.v.h₇ .h .q1r * p1U R (yQ R) := by
  have h := congrArg (fun z ↦ succVal R z .h .q1x) D.zero.v.dh₇
  have hr : succVal R (p1V R (aV R 0 * xQ R)) .h .q1x = p1U R (aV R 0 * yQ R) := by
    have hs := (c0_aV (withPin := true) R 0).mul (c0_yQ (withPin := true) R)
    exact (succVal_p1V_mul_q1x (succHom_v 0) rfl
      (by rw [eP1_mul_left R hs.spec 5, mul_eP1_right R hs.spec 7]) (mul_eP1_right R hs.spec 7) .q1x).trans
      (if_pos rfl)
  rw [succVal_d_h_q1x D.zero.v.h₇_spec.mem, succVal_sub,
    succVal_mul_yQ, ite_eq_right (by decide), sub_zero, hr] at h
  exact eq_sub_of_add_eq h

lemma succVal_v_h7_d_q1y (D : PredData R) :
    (uAlg R).d (succVal R D.zero.v.h₇ .h .q1y) =
      -succVal R D.zero.v.h₆ .h .q0 + succVal R D.zero.v.h₇ .h .q1r * p1U R (xQ R) := by
  have h := congrArg (fun z ↦ succVal R z .h .q1y) D.zero.v.dh₇
  have hr : succVal R (p1V R (aV R 0 * xQ R)) .h .q1y = 0 := by
    rw [p1V_mul, succVal_mul_xQ, ite_eq_right (by decide)]
  rw [succVal_d_h_q1y D.zero.v.h₇_spec.mem, succVal_sub, succVal_mul_yQ, ite_eq_left rfl,
    (succVal_spec D.zero.v.h₆_spec .h .q0).right, hr, zero_sub] at h
  exact eq_add_of_sub_eq h

lemma succVal_q1_h7_d_q1y (D : PredData R) :
    (uAlg R).d (succVal R D.inf.q1.h₇ .h .q1y) =
      p1U R (aq1 R 2 * xQ R) + succVal R D.inf.q1.h₇ .h .q1r * p1U R (xQ R) := by
  have h := congrArg (fun z ↦ succVal R z .h .q1y) D.inf.q1.dh₇
  have hr : succVal R (p1V R (aq1 R 2 * yQ R)) .h .q1y = p1U R (aq1 R 2 * xQ R) := by
    have hs := (c0_aq1 (withPin := true) R 2).mul (c0_xQ (withPin := true) R)
    rw [p1V_mul, succVal_mul_yQ, if_pos rfl, succVal_of_sMat (succHom_q1 2), val_sSingle,
      if_pos ⟨rfl, rfl⟩]
    change p1U R (eP1 R 5 * (aq1 R 2 * xQ R) * eP1 R 7) * eU R 7 = _
    rw [eP1_mul_left R hs.spec 5, mul_eP1_right R hs.spec 7, ← p1u_mul, mul_eP1_right R hs.spec 7]
  rw [succVal_d_h_q1y D.inf.q1.h₇_spec.mem, succVal_sub,
    succVal_mul_xQ, ite_eq_right (by decide), sub_zero, hr] at h
  exact eq_add_of_sub_eq h

lemma succVal_q1_h7_d_q1x (D : PredData R) :
    (uAlg R).d (succVal R D.inf.q1.h₇ .h .q1x) =
      -succVal R D.inf.q1.h₆ .h .q0 - succVal R D.inf.q1.h₇ .h .q1r * p1U R (yQ R) := by
  have h := congrArg (fun z ↦ succVal R z .h .q1x) D.inf.q1.dh₇
  have hr : succVal R (p1V R (aq1 R 2 * yQ R)) .h .q1x = 0 := by
    rw [p1V_mul, succVal_mul_yQ, ite_eq_right (by decide)]
  rw [succVal_d_h_q1x D.inf.q1.h₇_spec.mem, succVal_sub, succVal_mul_xQ, ite_eq_left rfl,
    (succVal_spec D.inf.q1.h₆_spec .h .q0).right, hr, zero_sub] at h
  exact eq_sub_of_add_eq h

private lemma uTHom2_d :
    (uAlg R).d (hUCast R 0 (s := 2) rfl 0 1) =
      uTHomR R * p1U R (at_ R) - p1U R (at_ R) * uTHomL R := by
  unfold uTHomR uTHomL
  rw [hU_d_tInv, Fin.sum_univ_two, Fin.sum_univ_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [h01, ↓reduceIte, Matrix.cons_val_zero, Fin.val_zero, Fin.val_one,
    zero_mul, mul_zero, add_zero, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul, neg_mul]
  abel

/-- Convenience: cancel `(pa0, spa0)` then left-cancel `t` in `uAlg R`. -/
private lemma uCone3_p0Zero_T {r : Fin 8} {m : ℤ} {a c₁ c₀ : (uAlg R).A}
    (ha : USpec R 5 r m a) (hc₁ : USpec R 1 r (m - 1) c₁) (hc₀ : USpec R 0 r (m - 2) c₀)
    (hda : (uAlg R).d a = 0)
    (hdc₁ : (uAlg R).d c₁ = p1U R (pa0 R) * (p1U R (at_ R) * a))
    (hdc₀ : (uAlg R).d c₀ = p1U R (spa0 R) * (p1U R (at_ R) * a) - p1U R (yP R) * c₁) :
    ∃ z w₁ w₀ : (uAlg R).A,
      USpec R 5 r (m - 1) z ∧ USpec R 1 r (m - 2) w₁ ∧ USpec R 0 r (m - 3) w₀ ∧
      (uAlg R).d z = a ∧
      (uAlg R).d w₁ = p1U R (pa0 R) * (p1U R (at_ R) * z) - c₁ ∧
      (uAlg R).d w₀ = p1U R (spa0 R) * (p1U R (at_ R) * z) - p1U R (yP R) * w₁ + c₀ := by
  have ht := UClosed0.ofC0 (c0_t (withPin := true) R)
  have hpa := UClosed0.ofC0 (c0_pa0 (withPin := true) R)
  have hspa := USpec.ofHS (hs_spa0 (withPin := true) R)
  have hdspa : (uAlg R).d (p1U R (spa0 R)) = p1U R (yP R) * p1U R (pa0 R) := by
    rw [p1u_d, dP1_spa0, p1u_mul]
  obtain ⟨w, u₁, u₀, hw, hu₁, hu₀, hdw, hdu₁, hdu₀⟩ := uCone3_p0Zero R
    ((ht.spec.mul ha).cast_deg (by ring)) hc₁ hc₀ (by rw [ud_mul0_cl ht.spec.mem ht.closed, hda, mul_zero])
    hdc₁ hdc₀
  let uTHom2 : (uAlg R).A := hUCast R 0 (s := 2) rfl 0 1
  have h2s : USpec R 4 5 (-2) uTHom2 := hU_spec R 0 (Fin.cast rfl (0 : Fin 2)) (Fin.cast rfl (1 : Fin 2))
  let z' : (uAlg R).A := uTInv R * w - uTHomL R * a
  have hz' : USpec R 5 r (m - 1) z' :=
    ((uTInv_spec R).mul hw).cast_deg (by ring) |>.sub (((uTHomL_spec R).mul ha).cast_deg (by ring))
  have hdz' : (uAlg R).d z' = a := by
    dsimp only [z']; rw [ud_sub, ud_mul0_cl (uTInv_spec R).mem (uTInv_d R), hdw,
      ud_mul_rcl (uTHomL_spec R).mem hda, uTHomL_d, sub_mul, ha.left, mul_assoc]; abel
  let dz : (uAlg R).A := uTHomR R * w + uTHom2 * a
  have hdzs : USpec R 4 r (m - 2) dz :=
    ((uTHomR_spec R).mul hw).cast_deg (by ring) |>.add ((h2s.mul ha).cast_deg (by ring))
  have hddz : (uAlg R).d dz = p1U R (at_ R) * z' - w := by
    dsimp only [dz, z']; rw [ud_add, ud_mul_m1 (uTHomR_spec R).mem, uTHomR_d, hdw,
      ud_mul_rcl h2s.mem hda, show (uAlg R).d uTHom2 = _ from uTHom2_d (R := R),
      sub_mul, sub_mul, mul_sub, hw.left, mul_assoc, mul_assoc, mul_assoc]; abel
  refine ⟨z', u₁ + p1U R (pa0 R) * dz, u₀ - p1U R (spa0 R) * dz,
    hz', hu₁.add ((hpa.spec.mul hdzs).cast_deg (by ring)),
    hu₀.sub ((hspa.mul hdzs).cast_deg (by ring)), hdz', ?_, ?_⟩
  · rw [ud_add, hdu₁, ud_mul0_cl hpa.spec.mem hpa.closed, hddz, mul_sub]; abel
  · rw [ud_sub, hdu₀, ud_mul_m1 hspa.mem, hdspa, hddz, mul_sub, mul_add]
    dsimp only [dz]; simp only [mul_add, mul_assoc]; abel

private lemma uCone3_p1Inf_T {r : Fin 8} {m : ℤ} {a c₁ c₀ : (uAlg R).A}
    (ha : USpec R 5 r m a) (hc₁ : USpec R 1 r (m - 1) c₁) (hc₀ : USpec R 0 r (m - 2) c₀)
    (hda : (uAlg R).d a = 0)
    (hdc₁ : (uAlg R).d c₁ = p1U R (pb1 R) * (p1U R (at_ R) * a))
    (hdc₀ : (uAlg R).d c₀ = p1U R (spb2 R) * (p1U R (at_ R) * a) - p1U R (xP R) * c₁) :
    ∃ z w₁ w₀ : (uAlg R).A,
      USpec R 5 r (m - 1) z ∧ USpec R 1 r (m - 2) w₁ ∧ USpec R 0 r (m - 3) w₀ ∧
      (uAlg R).d z = a ∧
      (uAlg R).d w₁ = p1U R (pb1 R) * (p1U R (at_ R) * z) - c₁ ∧
      (uAlg R).d w₀ = p1U R (spb2 R) * (p1U R (at_ R) * z) - p1U R (xP R) * w₁ + c₀ := by
  have ht := UClosed0.ofC0 (c0_t (withPin := true) R)
  have hpb := UClosed0.ofC0 (c0_pb1 (withPin := true) R)
  have hspb := USpec.ofHS (hs_spb2 (withPin := true) R)
  have hdspb : (uAlg R).d (p1U R (spb2 R)) = p1U R (xP R) * p1U R (pb1 R) := by
    rw [p1u_d, dP1_spb2, p1u_mul]
  obtain ⟨w, u₁, u₀, hw, hu₁, hu₀, hdw, hdu₁, hdu₀⟩ := uCone3_p1Inf R
    ((ht.spec.mul ha).cast_deg (by ring)) hc₁ hc₀ (by rw [ud_mul0_cl ht.spec.mem ht.closed, hda, mul_zero])
    hdc₁ hdc₀
  let uTHom2 : (uAlg R).A := hUCast R 0 (s := 2) rfl 0 1
  have h2s : USpec R 4 5 (-2) uTHom2 := hU_spec R 0 (Fin.cast rfl (0 : Fin 2)) (Fin.cast rfl (1 : Fin 2))
  let z' : (uAlg R).A := uTInv R * w - uTHomL R * a
  have hz' : USpec R 5 r (m - 1) z' :=
    ((uTInv_spec R).mul hw).cast_deg (by ring) |>.sub (((uTHomL_spec R).mul ha).cast_deg (by ring))
  have hdz' : (uAlg R).d z' = a := by
    dsimp only [z']; rw [ud_sub, ud_mul0_cl (uTInv_spec R).mem (uTInv_d R), hdw,
      ud_mul_rcl (uTHomL_spec R).mem hda, uTHomL_d, sub_mul, ha.left, mul_assoc]; abel
  let dz : (uAlg R).A := uTHomR R * w + uTHom2 * a
  have hdzs : USpec R 4 r (m - 2) dz :=
    ((uTHomR_spec R).mul hw).cast_deg (by ring) |>.add ((h2s.mul ha).cast_deg (by ring))
  have hddz : (uAlg R).d dz = p1U R (at_ R) * z' - w := by
    dsimp only [dz, z']; rw [ud_add, ud_mul_m1 (uTHomR_spec R).mem, uTHomR_d, hdw,
      ud_mul_rcl h2s.mem hda, show (uAlg R).d uTHom2 = _ from uTHom2_d (R := R),
      sub_mul, sub_mul, mul_sub, hw.left, mul_assoc, mul_assoc, mul_assoc]; abel
  refine ⟨z', u₁ + p1U R (pb1 R) * dz, u₀ - p1U R (spb2 R) * dz,
    hz', hu₁.add ((hpb.spec.mul hdzs).cast_deg (by ring)),
    hu₀.sub ((hspb.mul hdzs).cast_deg (by ring)), hdz', ?_, ?_⟩
  · rw [ud_add, hdu₁, ud_mul0_cl hpb.spec.mem hpb.closed, hddz, mul_sub]; abel
  · rw [ud_sub, hdu₀, ud_mul_m1 hspb.mem, hdspb, hddz, mul_sub, mul_add]
    dsimp only [dz]; simp only [mul_add, mul_assoc]; abel

/-! ### Path-algebra `succVal` evaluations for `qp0`, `qpInf`, `r40`, `r70` -/

private lemma succHom_mul_zero_of_pA {x : pathAlgebra R (P1V true)} {l : P1Label}
    (hl : l.isPin = false)
    (h0 : p1SuccLabelImg R true (p1SuccNu R true) l = 0) :
    (p1SuccHom R true).toAlgebraHom (p1V R (x * pA R l hl)) = 0 := by
  rw [succHom_p1V_mul, succHom_pA, h0, dga_z0, dga_mz]

private lemma succHom_rel1_zero (k : Fin 3) :
    (p1SuccHom R true).toAlgebraHom (p1V R (ar1 R k)) = 0 := by
  rw [ar1, succHom_pA]; rfl

private lemma succHom_rel1S_zero (k : Fin 4) :
    (p1SuccHom R true).toAlgebraHom (p1V R (pA R (.rel1S k) rfl)) = 0 := by
  rw [succHom_pA]; rfl

private lemma succVal_spa_t_q0R {s : pathAlgebra R (P1V true)} {ms : SMat (withPin := true) R}
    (hs : (p1SuccHom R true).toAlgebraHom (p1V R s) = sToUMat R true ms) (k : Fin 2)
    (j i : SuccIdx) :
    succVal R (p1V R (s * at_ R * aq0R R k)) j i =
      if i = .q1r then p1U R (sVal R ms j .e * at_ R * (-aq0 R k.succ))
      else if i = .q1y then p1U R (sVal R ms j .e * at_ R * aq0R R k)
      else 0 := by
  rw [succVal_of_sMat (M := ms * succT R * succQ0R R k) (by
    rw [succHom_p1V_mul, succHom_p1V_mul, hs, succHom_t, aq0R, succHom_pA (.qR 0 k) rfl]
    change (sToUMat R true ms : (TwistEnd.dga _).A) * sToUMat R true (succT R) * sToUMat R true (succQ0R R k) = _
    rw [sToU_m, sToU_m])]
  unfold succT succQ0R
  simp only [mul_add, sVal_add, sVal_mul, val_sSingle, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Finset.sum_eq_single .h (fun l _ hl ↦ by simp [hl]) (by simp),
      Finset.sum_eq_single .e (fun l _ hl ↦ by simp [hl]) (by simp),
      Finset.sum_eq_single .h (fun l _ hl ↦ by simp [hl]) (by simp),
      Finset.sum_eq_single .e (fun l _ hl ↦ by simp [hl]) (by simp)]
  simp only [SuccIdx.base, ↓reduceIte, and_self, eP1_mul_left R (c0_t (withPin := true) R).spec 4,
    mul_eP1_right R (c0_t (withPin := true) R).spec 5,
    eP1_mul_left R (c0_aq0 R k.succ).spec.neg 5, mul_eP1_right R (c0_aq0 R k.succ).spec.neg 6,
    eP1_mul_left R (HasSpec.ofLabel R (.qR 0 k) rfl) 5, mul_eP1_right R (HasSpec.ofLabel R (.qR 0 k) rfl) 7]
  cases i <;> simp [p1u_zero, mul_assoc]

private lemma succVal_spb_t_q1R {s : pathAlgebra R (P1V true)} {ms : SMat (withPin := true) R}
    (hs : (p1SuccHom R true).toAlgebraHom (p1V R s) = sToUMat R true ms) (k : Fin 2)
    (j i : SuccIdx) :
    succVal R (p1V R (s * at_ R * aq1R R k)) j i =
      if i = .q1r then p1U R (sVal R ms j .e * at_ R * (-aq1 R k.castSucc))
      else if i = .q1x then p1U R (sVal R ms j .e * at_ R * aq1R R k)
      else 0 := by
  rw [succVal_of_sMat (M := ms * succT R * succQ1R R k) (by
    rw [succHom_p1V_mul, succHom_p1V_mul, hs, succHom_t, aq1R, succHom_pA (.qR 1 k) rfl]
    change (sToUMat R true ms : (TwistEnd.dga _).A) * sToUMat R true (succT R) * sToUMat R true (succQ1R R k) = _
    rw [sToU_m, sToU_m])]
  unfold succT succQ1R
  simp only [mul_add, sVal_add, sVal_mul, val_sSingle, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Finset.sum_eq_single .h (fun l _ hl ↦ by simp [hl]) (by simp),
      Finset.sum_eq_single .e (fun l _ hl ↦ by simp [hl]) (by simp),
      Finset.sum_eq_single .h (fun l _ hl ↦ by simp [hl]) (by simp),
      Finset.sum_eq_single .e (fun l _ hl ↦ by simp [hl]) (by simp)]
  simp only [SuccIdx.base, ↓reduceIte, and_self, eP1_mul_left R (c0_t (withPin := true) R).spec 4,
    mul_eP1_right R (c0_t (withPin := true) R).spec 5,
    eP1_mul_left R (c0_aq1 R k.castSucc).spec.neg 5, mul_eP1_right R (c0_aq1 R k.castSucc).spec.neg 6,
    eP1_mul_left R (HasSpec.ofLabel R (.qR 1 k) rfl) 5, mul_eP1_right R (HasSpec.ofLabel R (.qR 1 k) rfl) 7]
  cases i <;> simp [p1u_zero, mul_assoc]

private lemma succVal_spa_t_aVR {s : pathAlgebra R (P1V true)} {ms : SMat (withPin := true) R}
    (hs : (p1SuccHom R true).toAlgebraHom (p1V R s) = sToUMat R true ms) (k : Fin 3)
    (j i : SuccIdx) :
    succVal R (p1V R (s * at_ R * aVR R k)) j i =
      if i = .q1r then p1U R (sVal R ms j .e * at_ R * (-aV R k.succ))
      else if i = .q1y then p1U R (sVal R ms j .e * at_ R * aVR R k)
      else 0 := by
  rw [succVal_of_sMat (M := ms * succT R * succVR R k) (by
    rw [succHom_p1V_mul, succHom_p1V_mul, hs, succHom_t, aVR, succHom_pA (.vzR 0 k) rfl]
    change (sToUMat R true ms : (TwistEnd.dga _).A) * sToUMat R true (succT R) * sToUMat R true (succVR R k) = _
    rw [sToU_m, sToU_m])]
  unfold succT succVR
  simp only [mul_add, sVal_add, sVal_mul, val_sSingle, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Finset.sum_eq_single .h (fun l _ hl ↦ by simp [hl]) (by simp),
      Finset.sum_eq_single .e (fun l _ hl ↦ by simp [hl]) (by simp),
      Finset.sum_eq_single .h (fun l _ hl ↦ by simp [hl]) (by simp),
      Finset.sum_eq_single .e (fun l _ hl ↦ by simp [hl]) (by simp)]
  simp only [SuccIdx.base, ↓reduceIte, and_self, eP1_mul_left R (c0_t (withPin := true) R).spec 4,
    mul_eP1_right R (c0_t (withPin := true) R).spec 5,
    eP1_mul_left R (c0_aV R k.succ).spec.neg 5, mul_eP1_right R (c0_aV R k.succ).spec.neg 6,
    eP1_mul_left R (HasSpec.ofLabel R (.vzR 0 k) rfl) 5, mul_eP1_right R (HasSpec.ofLabel R (.vzR 0 k) rfl) 7]
  cases i <;> simp [p1u_zero, mul_assoc]

private lemma succVal_spb_t_aZR {s : pathAlgebra R (P1V true)} {ms : SMat (withPin := true) R}
    (hs : (p1SuccHom R true).toAlgebraHom (p1V R s) = sToUMat R true ms) (k : Fin 3)
    (j i : SuccIdx) :
    succVal R (p1V R (s * at_ R * aZR R k)) j i =
      if i = .q1r then p1U R (sVal R ms j .e * at_ R * (-aZ R k.castSucc))
      else if i = .q1x then p1U R (sVal R ms j .e * at_ R * aZR R k)
      else 0 := by
  rw [succVal_of_sMat (M := ms * succT R * succZR R k) (by
    rw [succHom_p1V_mul, succHom_p1V_mul, hs, succHom_t, aZR, succHom_pA (.vzR 1 k) rfl]
    change (sToUMat R true ms : (TwistEnd.dga _).A) * sToUMat R true (succT R) * sToUMat R true (succZR R k) = _
    rw [sToU_m, sToU_m])]
  unfold succT succZR
  simp only [mul_add, sVal_add, sVal_mul, val_sSingle, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Finset.sum_eq_single .h (fun l _ hl ↦ by simp [hl]) (by simp),
      Finset.sum_eq_single .e (fun l _ hl ↦ by simp [hl]) (by simp),
      Finset.sum_eq_single .h (fun l _ hl ↦ by simp [hl]) (by simp),
      Finset.sum_eq_single .e (fun l _ hl ↦ by simp [hl]) (by simp)]
  simp only [SuccIdx.base, ↓reduceIte, and_self, eP1_mul_left R (c0_t (withPin := true) R).spec 4,
    mul_eP1_right R (c0_t (withPin := true) R).spec 5,
    eP1_mul_left R (c0_aZ R k.castSucc).spec.neg 5, mul_eP1_right R (c0_aZ R k.castSucc).spec.neg 6,
    eP1_mul_left R (HasSpec.ofLabel R (.vzR 1 k) rfl) 5, mul_eP1_right R (HasSpec.ofLabel R (.vzR 1 k) rfl) 7]
  cases i <;> simp [p1u_zero, mul_assoc]

private lemma succH1_r0q_eq_yP_qpK1 :
    succH1_r0q (withPin := true) R =
      yP R * qpK1 R - spa0 R * at_ R * aq0 R 0 + spa1 R * at_ R * aq0 R 1 + spa2 R * at_ R * aq0 R 2 := by
  unfold succH1_r0q qpK1 spa2
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel

private lemma succH0_r1q_r_eq_qpK1 :
    succH0_r1q_r (withPin := true) R =
      -(qpK1 R * yQ R) + pb0 R * at_ R * aq1R R 0 + pb1 R * at_ R * aq1R R 1 := by
  unfold succH0_r1q_r qpK1
  simp only [add_mul, sub_mul, neg_add, neg_sub, mul_assoc]; abel

/-- Key `succVal` identity for `qpZero_pq.c₀` at `.p0r, .p0x` and `.q1r, .q1x`. -/
private lemma succVal_qpZero_c0 :
    succVal R (qpZero_pq R).c₀ .p0r .q1r =
      p1U R (-(pa1 R * at_ R * aq0 R 1 + pb0 R * at_ R * aq1 R 0 + pb1 R * at_ R * aq1 R 1)) ∧
    succVal R (qpZero_pq R).c₀ .p0x .q1r =
      p1U R (yP R * qpK1 R - spa0 R * at_ R * aq0 R 0) ∧
    succVal R (qpZero_pq R).c₀ .p0r .q1x = p1U R (qpK1 R * yQ R) ∧
    succVal R (qpZero_pq R).c₀ .p0x .q1x = 0 := by
  have hc0 : (qpZero_pq R).c₀ = p1V R (-(ah0 R * ar2 R * xQ R) - xP R * ah1 R * pA R .rel2S rfl +
      spa1 R * at_ R * aq0R R 0 + spa2 R * at_ R * aq0R R 1 +
      spb1 R * at_ R * aq1R R 0 + spb2 R * at_ R * aq1R R 1 -
      pA R (.rel1S 0) rfl * at_ R * aV R 0 * xQ R +
      pA R (.rel1S 1) rfl * at_ R * aV R 1 * xQ R +
      pA R (.rel1S 2) rfl * at_ R * aV R 2 * xQ R +
      pA R (.rel1S 3) rfl * at_ R * aV R 3 * xQ R -
      xP R * ar1 R 0 * at_ R * aVR R 0 -
      xP R * ar1 R 1 * at_ R * aVR R 1 -
      xP R * ar1 R 2 * at_ R * aVR R 2) := rfl
  have h1S : ∀ k : Fin 4, ∀ (j i : SuccIdx),
      succVal R (p1V R (pA R (.rel1S k) rfl * at_ R * aV R k * xQ R)) j i = 0 := fun k j i ↦ by
    unfold succVal; simp only [succHom_p1V_mul, succHom_rel1S_zero, dga_z0, dga_zm]; rfl
  have hr1 : ∀ k : Fin 3, ∀ (j i : SuccIdx),
      succVal R (p1V R (xP R * ar1 R k * at_ R * aVR R k)) j i = 0 := fun k j i ↦ by
    unfold succVal; simp only [succHom_p1V_mul, succHom_rel1_zero, dga_z0, dga_mz, dga_zm]; rfl
  have hh0 : ∀ j i, succVal R (p1V R (ah0 R * ar2 R * xQ R)) j i =
      if i = .q1x then p1U R (sVal R (succH0 R) j .r1q) else 0 := fun j i ↦ by
    rw [succVal_of_sMat (M := succH0 R * succRel2 R * succXQ R) (by
      rw [succHom_p1V_mul, succHom_p1V_mul, ah0, ar2, succHom_pA .h0 rfl, succHom_pA .rel2 rfl, succHom_xQ]
      change (sToUMat R true (succH0 R) : (TwistEnd.dga _).A) * sToUMat R true (succRel2 R) * sToUMat R true (succXQ R) = _
      rw [sToU_m, sToU_m])]
    unfold succRel2 succXQ
    rw [mul_assoc, sSingle_mul, ite_eq_left rfl, eP1_idem]
    simp only [sVal_mul, val_sSingle, mul_ite, mul_zero]
    split_ifs with hi
    · rw [Finset.sum_eq_single .r1q (fun l _ hl ↦ by simp [hl]) (by simp)]
      simp only [hi, and_self, ↓reduceIte, SuccIdx.base, eP1_idem]
      exact congrArg (p1U R) ((succH0 R).cut j .r1q).2
    · rw [Finset.sum_eq_zero fun _ _ ↦ by simp [hi], p1u_zero]
  have hxrel : ∀ j i, succVal R (p1V R (xP R * ah1 R * pA R .rel2S rfl)) j i =
      if j = .p0x ∧ i = .q1r then p1U R (-succH1_r0q R) else 0 := fun j i ↦ by
    rw [succVal_of_sMat (M := succXP R * succH1 R * succRel2S R) (by
      rw [succHom_p1V_mul, succHom_p1V_mul, succHom_xP, ah1, succHom_pA .h1 rfl, succHom_pA .rel2S rfl]
      change (sToUMat R true (succXP R) : (TwistEnd.dga _).A) * sToUMat R true (succH1 R) * sToUMat R true (succRel2S R) = _
      rw [sToU_m, sToU_m])]
    unfold succXP succH1 succRel2S
    simp only [mul_add, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, add_zero, zero_add,
      val_sSingle, mul_neg, mul_assoc]
    split_ifs with h
    · simp only [SuccIdx.base, eP1_idem, neg_mul]
      rw [mul_eP1_right R (hs_succH1_r0q R) 6, eP1_mul_left R (hs_succH1_r0q R) 0,
        eP1_mul_left R (hs_succH1_r0q R) 0, eP1_mul_left R (hs_succH1_r0q R) 0,
        mul_eP1_right R (hs_succH1_r0q R) 6]
    · exact p1u_zero
  rw [hc0]
  simp only [p1V_add, p1V_sub, p1V_neg, succVal_add, succVal_sub, succVal_neg,
    h1S, hr1, hh0, hxrel,
    succVal_spa_t_q0R succHom_spa1, succVal_spa_t_q0R succHom_spa2,
    succVal_spb_t_q1R succHom_spb1, succVal_spb_t_q1R succHom_spb2]
  have hs0r : sVal R (succH0 (withPin := true) R) .p0r .r1q = succH0_r1q_r R := by
    unfold succH0; simp only [sVal_add, val_sSingle, reduceCtorEq, false_and, and_false, and_self,
      ↓reduceIte, add_zero, zero_add, SuccIdx.base]
    rw [eP1_mul_left R (hs_succH0_r1q_r R) 1, mul_eP1_right R (hs_succH0_r1q_r R) 7]
  have hs0x : sVal R (succH0 (withPin := true) R) .p0x .r1q = 0 := by
    unfold succH0; simp [sVal_add, val_sSingle]
  have hcut1 : eP1 (withPin := true) R 1 * pa1 R * eP1 R 4 = pa1 R := by
    rw [eP1_mul_left R (c0_pa1 (withPin := true) R).spec 1, mul_eP1_right R (c0_pa1 R).spec 4]
  have hcut2 : eP1 (withPin := true) R 1 * pb0 R * eP1 R 4 = pb0 R := by
    rw [eP1_mul_left R (c0_pb0 (withPin := true) R).spec 1, mul_eP1_right R (c0_pb0 R).spec 4]
  have hcut3 : eP1 (withPin := true) R 1 * pb1 R * eP1 R 4 = pb1 R := by
    rw [eP1_mul_left R (c0_pb1 (withPin := true) R).spec 1, mul_eP1_right R (c0_pb1 R).spec 4]
  have hcuta1 : eP1 (withPin := true) R 0 * spa1 R * eP1 R 4 = spa1 R := by
    rw [eP1_mul_left R (hs_spa1 (withPin := true) R) 0, mul_eP1_right R (hs_spa1 R) 4]
  have hcuta2 : eP1 (withPin := true) R 0 * spa2 R * eP1 R 4 = spa2 R := by
    rw [eP1_mul_left R (hs_spa2 (withPin := true) R) 0, mul_eP1_right R (hs_spa2 R) 4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [SuccIdx.base, Fin.isValue, Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.castSucc_one,
      reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, sVal_add, val_sSingle,
      hcut1, hcut2, hcut3, zero_add, add_zero, sub_zero, zero_sub, neg_zero, zero_mul, mul_neg,
      p1u_zero, ← p1u_neg, ← p1u_add, ← p1u_sub]
    congr 1; abel
  · simp only [SuccIdx.base, Fin.isValue, Fin.succ_zero_eq_one, show Fin.succ (1 : Fin 2) = 2 from rfl,
      Fin.castSucc_zero, Fin.castSucc_one,
      reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, sVal_add, val_sSingle,
      hcuta1, hcuta2, zero_add, add_zero, sub_zero, zero_sub, neg_zero, zero_mul, mul_neg,
      p1u_zero, ← p1u_neg, ← p1u_add, ← p1u_sub, succH1_r0q_eq_yP_qpK1]
    congr 1; abel
  · simp only [SuccIdx.base, Fin.isValue, Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.castSucc_one,
      reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, hs0r, succH0_r1q_r_eq_qpK1,
      sVal_add, val_sSingle, hcut2, hcut3, zero_add, add_zero, sub_zero, zero_sub, neg_zero, zero_mul,
      ← p1u_neg, ← p1u_add, ← p1u_sub]
    congr 1; abel
  · simp only [reduceCtorEq, false_and, and_false, ↓reduceIte, hs0x, sVal_add, val_sSingle,
      zero_add, add_zero, sub_zero, zero_sub, neg_zero, zero_mul, p1u_zero]

/-- **Point-0 `p₁` nullhomotopy** from `I.r70`. -/
theorem exists_p1ZeroNull_of_r70 (D : PredData R) (I : PredIotaData R D) :
    Nonempty (PredSuccP1ZeroNull R D) := by
  have hB : ∀ (k : Fin 3) (j : SuccIdx),
      sVal R (succIotaRY (withPin := true) R * succB R k) j .e = sVal R (succIotaRY R) j (.r1b k) := fun k j ↦ by
    unfold succB; simp only [sVal_mul, val_sSingle, mul_ite, mul_zero]
    rw [Finset.sum_eq_single (.r1b k) (fun l _ hl ↦ by simp [hl]) (by simp)]
    simp only [and_self, ↓reduceIte, SuccIdx.base, eP1_idem]
    exact ((succIotaRY R).cut j (.r1b k)).2
  have hsu0_eq : (p1SuccHom R true).toAlgebraHom (p1V R (su0 R)) =
      sToUMat R true (-(succIotaRY R * succB R 0)) := by
    have h0 : (p1SuccHom R true).toAlgebraHom (p1V R (aiota00 R * abR R 0)) = 0 := by
      rw [succHom_p1V_mul, abR, succHom_pA (.abvR 1 0) rfl,
        show p1SuccLabelImg R true (p1SuccNu R true) (.abvR 1 0) = (0 : (TwistEnd.dga (p1SuccDataU R true)).A) from rfl]
      exact mul_zero _
    rw [su0, succHom_p1V_sub, h0, dga_zs, succHom_p1V_mul, aiotaRY, ab, succHom_pA, succHom_pA]
    exact (congrArg (-·) (map_mul (sToUMat R true) (succIotaRY R) (succB R 0)).symm).trans
      (map_neg (sToUMat R true) _).symm
  have hu_r : succVal R (p1V R (su0 R)) .p0r .e = 0 := by
    rw [succVal_of_sMat hsu0_eq, sVal_neg, hB]; unfold succIotaRY
    simp [sVal_add, val_sSingle, p1u_zero]
  have hu_x : succVal R (p1V R (su0 R)) .p0x .e = 0 := by
    rw [succVal_of_sMat hsu0_eq, sVal_neg, hB]; unfold succIotaRY
    simp [sVal_add, val_sSingle, p1u_zero]
  have hspb0_r : succVal R (p1V R (spb0 R)) .p0r .e = 0 := by
    rw [succVal_of_sMat succHom_spb0, val_sSingle, ite_eq_right (by decide), p1u_zero]
  have hspb0_x : succVal R (p1V R (spb0 R)) .p0x .e = 0 := by
    rw [succVal_of_sMat succHom_spb0, val_sSingle, ite_eq_right (by decide), p1u_zero]
  have hp1_dr : (uAlg R).d (succVal R D.zero.p1.h₀ .p0r .e) = 0 := by
    have h := congrArg (fun z ↦ succVal R z .p0r .e) D.zero.p1.dh₀
    rw [succVal_d_p0r_e D.zero.p1.h₀_spec.mem, succVal_sub, hspb0_r,
      succVal_yP_mul, ite_eq_right (by decide), sub_zero] at h
    exact neg_eq_zero.mp h
  have hp1_dx : (uAlg R).d (succVal R D.zero.p1.h₀ .p0x .e) =
      -(p1U R (yP R) * succVal R D.zero.p1.h₀ .p0r .e) := by
    have h := congrArg (fun z ↦ succVal R z .p0x .e) D.zero.p1.dh₀
    rw [succVal_d_p0x_e D.zero.p1.h₀_spec.mem, succVal_sub, hspb0_x,
      succVal_yP_mul, ite_eq_right (by decide), sub_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hu_dr : (uAlg R).d (succVal R D.zero.u.h₀ .p0r .e) = 0 := by
    have h := congrArg (fun z ↦ succVal R z .p0r .e) D.zero.u.dh₀
    rw [succVal_d_p0r_e D.zero.u.h₀_spec.mem, succVal_sub, hu_r,
      succVal_yP_mul, ite_eq_right (by decide), sub_zero] at h
    exact neg_eq_zero.mp h
  have hu_dx : (uAlg R).d (succVal R D.zero.u.h₀ .p0x .e) =
      -(p1U R (yP R) * succVal R D.zero.u.h₀ .p0r .e) := by
    have h := congrArg (fun z ↦ succVal R z .p0x .e) D.zero.u.dh₀
    rw [succVal_d_p0x_e D.zero.u.h₀_spec.mem, succVal_sub, hu_x,
      succVal_yP_mul, ite_eq_right (by decide), sub_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  -- Check `rel7Zero_pq.c₀` vanishes at `.p0r, .p0x` and `.q1r, .q1x`!
  have hr7c0 : ∀ j i, (j = .p0r ∨ j = .p0x) → (i = .q1r ∨ i = .q1x) →
      succVal R (rel7Zero_pq R).1.c₀ j i = 0 := by
    intro j i hj hi
    have hc : (rel7Zero_pq R).1.c₀ = p1V R (pA R (.rel7S false) rfl +
        aiota00 R * abR R 1 * at_ R * aq0R R 0 + aiotaRY R * ab R 1 * at_ R * aq0R R 0 +
        aiota00 R * abR R 2 * at_ R * aq0R R 1 + aiotaRY R * ab R 2 * at_ R * aq0R R 1 +
        aNR R false * ag R * aq1R R 0) := rfl
    have habR : ∀ (k : Fin 4) (m : Fin 2),
        succVal R (p1V R (aiota00 R * abR R k * at_ R * aq0R R m)) j i = 0 := fun k m ↦ by
      have hz : (p1SuccHom R true).toAlgebraHom (p1V R (aiota00 R * abR R k * at_ R * aq0R R m)) = 0 := by
        rw [succHom_p1V_mul, succHom_p1V_mul, succHom_p1V_mul, abR, succHom_pA (.abvR 1 k) rfl,
          show p1SuccLabelImg R true (p1SuccNu R true) (.abvR 1 k) = (0 : (TwistEnd.dga (p1SuccDataU R true)).A) from rfl,
          dga_mz, dga_zm, dga_zm]
      unfold succVal; rw [hz]; rfl
    have hi_eq : ∀ k : Fin 3, (p1SuccHom R true).toAlgebraHom (p1V R (aiotaRY R * ab R k)) =
        sToUMat R true (succIotaRY R * succB R k) := fun k ↦
      succHom_mul_sMat (M := succIotaRY R) (N := succB R k)
        (succHom_pA .iotaRY rfl) (succHom_pA (.abv 1 k) rfl)
    have hnr : succVal R (p1V R (aNR R false * ag R * aq1R R 0)) j i = 0 := by
      rw [p1V_mul, succVal_mul]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [p1V_mul, succVal_mul, Finset.sum_eq_zero fun m _ ↦ ?_, zero_mul]
      rw [succVal_of_sMat (M := succNR R false) (succHom_pA (.mnR 1 false) rfl), succNR, val_sSingle,
        ite_eq_right (by rintro ⟨rfl, _⟩; rcases hj with h | h <;> cases h), p1u_zero, zero_mul]
    rw [hc]; simp only [p1V_add, succVal_add, habR, hnr, add_zero,
      succVal_spa_t_q0R (hi_eq 1), succVal_spa_t_q0R (hi_eq 2), hB]
    rw [succVal_of_sMat (M := succRel7S R false) (succHom_pA (.rel7S false) rfl)]
    rcases hj with rfl | rfl <;> rcases hi with rfl | rfl
    · simp only [succRel7S, r7Sf_rr, succIotaRY, sVal_add, val_sSingle, reduceCtorEq, and_self,
        and_false, false_and, ↓reduceIte, zero_add, add_zero, SuccIdx.base,
        SuccIdx.r1b.injEq, Fin.isValue, Fin.reduceEq]
      rw [← p1u_add, ← p1u_add]
      have c1 : eP1 (withPin := true) R 1 * aiota1 R * ab R 0 * eP1 R 4 = aiota1 R * ab R 0 := by
        rw [mul_assoc (eP1 R 1), eP1_mul_left R ((c0_iota1 R).mul (c0_ab R 0)).spec 1, mul_eP1_right R ((c0_iota1 R).mul (c0_ab R 0)).spec 4]
      have c2 : eP1 (withPin := true) R 1 * aiota1 R * ab R 1 * eP1 R 4 = aiota1 R * ab R 1 := by
        rw [mul_assoc (eP1 R 1), eP1_mul_left R ((c0_iota1 R).mul (c0_ab R 1)).spec 1, mul_eP1_right R ((c0_iota1 R).mul (c0_ab R 1)).spec 4]
      have c3 : ∀ (x : pathAlgebra R (P1V true)) (k : Fin 3),
          eP1 R 1 * aiota1 R * x * at_ R * aq0 R k * eP1 R 6 = aiota1 R * x * at_ R * aq0 R k := fun x k ↦ by
        rw [eP1_mul_left R (c0_iota1 (withPin := true) R).spec 1, mul_assoc (aiota1 R * x * at_ R),
          mul_eP1_right R (c0_aq0 R k).spec 6]
      simp only [c1, c2, mul_neg, mul_add, add_mul, Fin.succ_zero_eq_one,
        show Fin.succ (1 : Fin 2) = 2 from rfl, ← mul_assoc, c3]
      convert p1u_zero (R := R); abel
    · simp [succRel7S, sVal_add, val_sSingle, p1u_zero]
    · simp only [succRel7S, r7Sf_xr, succIotaRY, sVal_add, val_sSingle, reduceCtorEq, and_self,
        and_false, false_and, ↓reduceIte, zero_add, add_zero, SuccIdx.base,
        SuccIdx.r1b.injEq, Fin.isValue, Fin.reduceEq]
      rw [← p1u_add, ← p1u_add]
      have c1 : eP1 (withPin := true) R 0 * aiotaRY R * ab R 0 * eP1 R 4 = aiotaRY R * ab R 0 := by
        rw [mul_assoc (eP1 R 0), eP1_mul_left R ((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 0).spec) 0,
            mul_eP1_right R ((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 0).spec) 4]
      have c2 : eP1 (withPin := true) R 0 * aiotaRY R * ab R 1 * eP1 R 4 = aiotaRY R * ab R 1 := by
        rw [mul_assoc (eP1 R 0), eP1_mul_left R ((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 1).spec) 0,
            mul_eP1_right R ((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 1).spec) 4]
      have c3 : ∀ (x : pathAlgebra R (P1V true)) (k : Fin 3),
          eP1 R 0 * aiotaRY R * x * at_ R * aq0 R k * eP1 R 6 = aiotaRY R * x * at_ R * aq0 R k := fun x k ↦ by
        rw [eP1_mul_left R (HasSpec.ofLabel (withPin := true) R .iotaRY rfl) 0,
          mul_assoc (aiotaRY R * x * at_ R), mul_eP1_right R (c0_aq0 R k).spec 6]
      simp only [c1, c2, mul_add, add_mul, mul_neg, Fin.succ_zero_eq_one,
        show Fin.succ (1 : Fin 2) = 2 from rfl, ← mul_assoc, c3]
      convert p1u_zero (R := R); abel
    · simp [succRel7S, sVal_add, val_sSingle, p1u_zero]
  -- Project `I.r70.dw₀`
  have hw_m : ((-3 : ℤ).negOnePow : ℤ) = -1 := by decide
  have hr_r : (uAlg R).d (succVal R I.r70.w₀ .p0r .q1r) = 0 := by
    have h := congrArg (fun z ↦ succVal R z .p0r .q1r) I.r70.dw₀
    rw [succVal_d_p0r_q1r I.r70.w₀_spec.mem, succVal_add, succVal_sub, succVal_sub, succVal_sub,
      hr7c0 .p0r .q1r (Or.inl rfl) (Or.inl rfl),
      succVal_mul_q1x succHom_t (c0_t (withPin := true) R) (succHom_q0 0) ((c0_aq0 R 0).mul (c0_yQ R)),
      succVal_mul_q1x succHom_g (c0_g (withPin := true) R) (succHom_q1 0) ((c0_aq1 R 0).mul (c0_xQ R)),
      succVal_mul_yQ, succVal_yP_mul] at h
    simp only [reduceCtorEq, ↓reduceIte, sub_zero, add_zero] at h
    exact neg_eq_zero.mp h
  have hr_x : (uAlg R).d (succVal R I.r70.w₀ .p0x .q1r) =
      -(p1U R (yP R) * succVal R I.r70.w₀ .p0r .q1r) := by
    have h := congrArg (fun z ↦ succVal R z .p0x .q1r) I.r70.dw₀
    rw [succVal_d_p0x_q1r I.r70.w₀_spec.mem, succVal_add, succVal_sub, succVal_sub, succVal_sub,
      hr7c0 .p0x .q1r (Or.inr rfl) (Or.inl rfl),
      succVal_mul_q1x succHom_t (c0_t (withPin := true) R) (succHom_q0 0) ((c0_aq0 R 0).mul (c0_yQ R)),
      succVal_mul_q1x succHom_g (c0_g (withPin := true) R) (succHom_q1 0) ((c0_aq1 R 0).mul (c0_xQ R)),
      succVal_mul_yQ, succVal_yP_mul] at h
    simp only [reduceCtorEq, ↓reduceIte, sub_zero, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hx_r : (uAlg R).d (succVal R I.r70.w₀ .p0r .q1x) =
      (succVal R D.zero.p1.h₀ .p0r .e * p1U R (ag R)) * p1U R (aq1 R 0 * xQ R) +
        (succVal R I.r70.w₀ .p0r .q1r + succVal R D.zero.u.h₀ .p0r .e * p1U R (at_ R * aq0 R 0)) * p1U R (yQ R) := by
    have h := congrArg (fun z ↦ succVal R z .p0r .q1x) I.r70.dw₀
    rw [succVal_d_p0r_q1x I.r70.w₀_spec.mem, hw_m, neg_one_zsmul, sub_neg_eq_add,
      succVal_add, succVal_sub, succVal_sub, succVal_sub,
      hr7c0 .p0r .q1x (Or.inl rfl) (Or.inr rfl),
      succVal_mul_q1x succHom_t (c0_t (withPin := true) R) (succHom_q0 0) ((c0_aq0 R 0).mul (c0_yQ R)),
      succVal_mul_q1x succHom_g (c0_g (withPin := true) R) (succHom_q1 0) ((c0_aq1 R 0).mul (c0_xQ R)),
      succVal_mul_yQ, succVal_yP_mul] at h
    simp only [reduceCtorEq, ↓reduceIte, zero_sub, sub_zero, add_zero, p1u_mul, add_mul, mul_assoc] at h ⊢
    have h' := congrArg (-·) (eq_sub_of_add_eq h)
    rw [neg_neg] at h'; rw [h']; abel
  have hx_x' : (uAlg R).d (succVal R I.r70.w₀ .p0x .q1x) =
      (-(succVal R D.zero.p1.h₀ .p0x .e) * p1U R (ag R)) * p1U R (aq1 R 0 * xQ R) +
        (-(succVal R I.r70.w₀ .p0x .q1r) + (-(succVal R D.zero.u.h₀ .p0x .e)) * p1U R (at_ R * aq0 R 0)) * p1U R (yQ R) -
        p1U R (yP R) * succVal R I.r70.w₀ .p0r .q1x := by
    have h := congrArg (fun z ↦ succVal R z .p0x .q1x) I.r70.dw₀
    rw [succVal_d_p0x_q1x I.r70.w₀_spec.mem, hw_m, neg_one_zsmul, sub_neg_eq_add,
      succVal_add, succVal_sub, succVal_sub, succVal_sub,
      hr7c0 .p0x .q1x (Or.inr rfl) (Or.inr rfl),
      succVal_mul_q1x succHom_t (c0_t (withPin := true) R) (succHom_q0 0) ((c0_aq0 R 0).mul (c0_yQ R)),
      succVal_mul_q1x succHom_g (c0_g (withPin := true) R) (succHom_q1 0) ((c0_aq1 R 0).mul (c0_xQ R)),
      succVal_mul_yQ, succVal_yP_mul] at h
    simp only [reduceCtorEq, ↓reduceIte, zero_sub, sub_zero, add_zero, p1u_mul, add_mul,
      neg_mul, mul_assoc] at h ⊢
    rw [eq_sub_of_add_eq' (eq_sub_of_add_eq h)]; abel
  have hg := UClosed0.ofC0 (c0_g (withPin := true) R)
  have htq0 := UClosed0.ofC0 ((c0_t (withPin := true) R).mul (c0_aq0 R 0))
  obtain ⟨u₁, u₀, hu₁, hu₀, hdu₁, hdu₀⟩ := uFork3_q1Zero_PQ R (m := -1)
    ((succVal_spec D.zero.p1.h₀_spec .p0r .e).mul hg.spec |>.cast_deg (by decide))
    ((succVal_spec D.zero.p1.h₀_spec .p0x .e).neg.mul hg.spec |>.cast_deg (by decide))
    ((succVal_spec I.r70.w₀_spec .p0r .q1r).cast_deg (by decide) |>.add
      ((succVal_spec D.zero.u.h₀_spec .p0r .e).mul htq0.spec |>.cast_deg (by decide)))
    ((succVal_spec I.r70.w₀_spec .p0x .q1r).neg.cast_deg (by decide) |>.add
      ((succVal_spec D.zero.u.h₀_spec .p0x .e).neg.mul htq0.spec |>.cast_deg (by decide)))
    ((succVal_spec I.r70.w₀_spec .p0r .q1x).cast_deg (by decide))
    ((succVal_spec I.r70.w₀_spec .p0x .q1x).cast_deg (by decide))
    (by rw [ud_mul_rcl (succVal_spec D.zero.p1.h₀_spec .p0r .e).mem hg.closed, hp1_dr, zero_mul])
    (by rw [ud_mul_rcl (succVal_spec D.zero.p1.h₀_spec .p0x .e).neg.mem hg.closed, ud_neg, hp1_dx,
          neg_neg, mul_assoc])
    (by rw [ud_add, hr_r, ud_mul_rcl (succVal_spec D.zero.u.h₀_spec .p0r .e).mem htq0.closed,
          hu_dr, zero_mul, add_zero])
    (by rw [ud_add, ud_neg, hr_x, neg_neg,
          ud_mul_rcl (succVal_spec D.zero.u.h₀_spec .p0x .e).neg.mem htq0.closed, ud_neg, hu_dx,
          neg_neg, mul_add]
        exact congrArg (_ + ·) (mul_assoc _ _ _))
    hx_r hx_x'
  obtain ⟨z₁, z₀, hz₁, hz₀, hdz₁, hdz₀⟩ := uCancelG_right R (c0_yP (withPin := true) R) (m := -1)
    ((succVal_spec D.zero.p1.h₀_spec .p0r .e).cast_deg (by decide))
    ((succVal_spec D.zero.p1.h₀_spec .p0x .e).neg.cast_deg (by decide))
    hu₁ hu₀ hp1_dr (by rw [ud_neg, hp1_dx, neg_neg]) hdu₁ hdu₀
  exact ⟨⟨z₁, -z₀, hz₁.cast_deg (by decide), hz₀.neg.cast_deg (by decide), hdz₁, by rw [ud_neg, hdz₀]; abel⟩⟩

/-- **`(kq0, lq0)`** from `(D, H, I)` via `H.qp0` and `exists_p1ZeroNull_of_r70`. -/
theorem exists_kq0_lq0 (D : PredData R) (H : PredHData R D) (I : PredIotaData R D) :
    ∃ (kq0 lq0 : (uAlg R).A),
      USpec R 5 6 (-1) kq0 ∧ USpec R 5 7 (-2) lq0 ∧
      (uAlg R).d kq0 = succVal R D.zero.q0.h₇ .h .q1r - p1U R (aq0 R 0) ∧
      (uAlg R).d lq0 = succVal R D.zero.q0.h₇ .h .q1x + kq0 * p1U R (yQ R) := by
  obtain ⟨P1⟩ := exists_p1ZeroNull_of_r70 D I
  obtain ⟨hqp_rr, hqp_xr, hqp_rx, hqp_xx⟩ := succVal_qpZero_c0 (R := R)
  have ht := UClosed0.ofC0 (c0_t (withPin := true) R)
  have hyP := UClosed0.ofC0 (c0_yP (withPin := true) R)
  have hyQ := UClosed0.ofC0 (c0_yQ (withPin := true) R)
  have hpa := UClosed0.ofC0 (c0_pa0 (withPin := true) R)
  have hspa := USpec.ofHS (hs_spa0 (withPin := true) R)
  have htq1 := UClosed0.ofC0 ((c0_t (withPin := true) R).mul ((c0_aq1 R 0).mul (c0_xQ R)))
  have hw_m : ((-3 : ℤ).negOnePow : ℤ) = -1 := by decide
  let a : (uAlg R).A := succVal R D.zero.q0.h₇ .h .q1r - p1U R (aq0 R 0)
  have ha : USpec R 5 6 0 a :=
    (succVal_spec D.zero.q0.h₇_spec .h .q1r).cast_deg (by decide) |>.sub (USpec.ofC0 (c0_aq0 R 0))
  have hda : (uAlg R).d a = 0 := by
    dsimp only [a]; rw [ud_sub, succVal_q0_h7_d_q1r, (UClosed0.ofC0 (c0_aq0 R 0)).closed, sub_zero]
  let c₁ : (uAlg R).A := succVal R H.qp0.w₀ .p0r .q1r - p1U R (qpK1 R)
  let c₀ : (uAlg R).A := succVal R H.qp0.w₀ .p0x .q1r
  have hdc₁ : (uAlg R).d c₁ = p1U R (pa0 R) * (p1U R (at_ R) * a) := by
    have h := congrArg (fun z ↦ succVal R z .p0r .q1r) H.qp0.dw₀
    rw [succVal_d_p0r_q1r H.qp0.w₀_spec.mem, succVal_add, succVal_sub, succVal_add, succVal_sub,
      hqp_rr, succVal_mul_q1x succHom_t (c0_t (withPin := true) R) (succHom_q1 0) ((c0_aq1 R 0).mul (c0_xQ R)),
      succVal_spa0_mul, succVal_t_mul, succVal_mul_yQ,
      succVal_yP_mul] at h
    simp only [reduceCtorEq, ↓reduceIte, zero_add, add_zero, sub_zero] at h
    dsimp only [c₁, a]; rw [ud_sub, p1u_d, d_qpK1]
    simp only [p1u_add, p1u_neg, p1u_mul, mul_sub, neg_mul, mul_assoc] at h ⊢
    rw [← neg_neg ((uAlg R).d (succVal R H.qp0.w₀ .p0r .q1r)), h]; abel
  have hdc₀ : (uAlg R).d c₀ = p1U R (spa0 R) * (p1U R (at_ R) * a) - p1U R (yP R) * c₁ := by
    have h := congrArg (fun z ↦ succVal R z .p0x .q1r) H.qp0.dw₀
    rw [succVal_d_p0x_q1r H.qp0.w₀_spec.mem, succVal_add, succVal_sub, succVal_add, succVal_sub,
      hqp_xr, succVal_mul_q1x succHom_t (c0_t (withPin := true) R) (succHom_q1 0) ((c0_aq1 R 0).mul (c0_xQ R)),
      succVal_spa0_mul, succVal_t_mul, succVal_mul_yQ,
      succVal_yP_mul] at h
    simp only [reduceCtorEq, ↓reduceIte, add_zero, sub_zero] at h
    dsimp only [c₀, c₁, a]
    simp only [p1u_sub, p1u_mul, mul_sub, mul_assoc] at h ⊢
    rw [eq_sub_of_add_eq' h]; abel
  obtain ⟨kq0, w₁, w₀, hkq0, hw₁, hw₀, hdkq0, hdw₁, hdw₀⟩ := uCone3_p0Zero_T ha
    ((succVal_spec H.qp0.w₀_spec .p0r .q1r).cast_deg (by decide) |>.sub (USpec.ofHS (hs_qpK1 R)))
    ((succVal_spec H.qp0.w₀_spec .p0x .q1r).cast_deg (by decide))
    hda hdc₁ hdc₀
  -- Now extract `lq0` from `(.p0r, .q1x)` and `(.p0x, .q1x)`!
  let a' : (uAlg R).A := succVal R D.zero.q0.h₇ .h .q1x + kq0 * p1U R (yQ R)
  have ha' : USpec R 5 7 (-1) a' :=
    (succVal_spec D.zero.q0.h₇_spec .h .q1x).cast_deg (by decide) |>.add
      ((hkq0.mul hyQ.spec).cast_deg (by decide))
  have hda' : (uAlg R).d a' = 0 := by
    dsimp only [a']; rw [ud_add, succVal_q0_h7_d_q1x, ud_mul_rcl hkq0.mem hyQ.closed, hdkq0,
      p1u_mul, sub_mul]; abel
  let c₁' : (uAlg R).A := succVal R H.qp0.w₀ .p0r .q1x + w₁ * p1U R (yQ R) - P1.r * p1U R (at_ R * (aq1 R 0 * xQ R))
  let c₀' : (uAlg R).A := succVal R H.qp0.w₀ .p0x .q1x + w₀ * p1U R (yQ R) + P1.x * p1U R (at_ R * (aq1 R 0 * xQ R))
  have hdc₁' : (uAlg R).d c₁' = p1U R (pa0 R) * (p1U R (at_ R) * a') := by
    have h := congrArg (fun z ↦ succVal R z .p0r .q1x) H.qp0.dw₀
    rw [succVal_d_p0r_q1x H.qp0.w₀_spec.mem, hw_m, neg_one_zsmul, sub_neg_eq_add,
      succVal_add, succVal_sub, succVal_add, succVal_sub,
      hqp_rx, succVal_mul_q1x succHom_t (c0_t (withPin := true) R) (succHom_q1 0) ((c0_aq1 R 0).mul (c0_xQ R)),
      succVal_spa0_mul, succVal_t_mul, succVal_mul_yQ, succVal_yP_mul] at h
    simp only [reduceCtorEq, ↓reduceIte, zero_add, add_zero, sub_zero, neg_mul] at h
    dsimp only [c₁', a']
    rw [ud_sub, ud_add, ud_mul_rcl hw₁.mem hyQ.closed, hdw₁,
      ud_mul_rcl P1.r_spec.mem htq1.closed, P1.dr]
    simp only [c₁, p1u_mul, mul_add, sub_mul, mul_assoc] at h ⊢
    have h' := congrArg (-·) (eq_sub_of_add_eq h); rw [neg_neg] at h'; rw [h']; abel
  have hdc₀' : (uAlg R).d c₀' = p1U R (spa0 R) * (p1U R (at_ R) * a') - p1U R (yP R) * c₁' := by
    have h := congrArg (fun z ↦ succVal R z .p0x .q1x) H.qp0.dw₀
    rw [succVal_d_p0x_q1x H.qp0.w₀_spec.mem, hw_m, neg_one_zsmul, sub_neg_eq_add,
      succVal_add, succVal_sub, succVal_add, succVal_sub,
      hqp_xx, succVal_mul_q1x succHom_t (c0_t (withPin := true) R) (succHom_q1 0) ((c0_aq1 R 0).mul (c0_xQ R)),
      succVal_spa0_mul, succVal_t_mul, succVal_mul_yQ, succVal_yP_mul] at h
    simp only [reduceCtorEq, ↓reduceIte, add_zero, sub_zero, zero_sub] at h
    dsimp only [c₀', c₁', a']
    rw [ud_add, ud_add, ud_mul_rcl hw₀.mem hyQ.closed, hdw₀,
      ud_mul_rcl P1.x_spec.mem htq1.closed, P1.dx]
    simp only [c₀, mul_add, mul_sub, add_mul, sub_mul, mul_assoc] at h ⊢
    rw [show (uAlg R).d (succVal R H.qp0.w₀ .p0x .q1x) = _ from eq_sub_of_add_eq' (eq_sub_of_add_eq h)]; abel
  obtain ⟨lq0, _, _, hlq0, _, _, hdlq0, _, _⟩ := uCone3_p0Zero_T ha'
    (((succVal_spec H.qp0.w₀_spec .p0r .q1x).cast_deg (by decide)).add
      ((hw₁.mul hyQ.spec).cast_deg (by decide)) |>.sub ((P1.r_spec.mul htq1.spec).cast_deg (by decide)))
    (((succVal_spec H.qp0.w₀_spec .p0x .q1x).cast_deg (by decide)).add
      ((hw₀.mul hyQ.spec).cast_deg (by decide)) |>.add ((P1.x_spec.mul htq1.spec).cast_deg (by decide)))
    hda' hdc₁' hdc₀'
  exact ⟨kq0, lq0, hkq0, hlq0, hdkq0, hdlq0⟩

/-! ### `exists_kq1_lq1_of_p0InfNull`, `exists_kv_lv_of_nulls`, and `exists_predSuccDivCompare_of_nulls` -/

private lemma succVal_aMR_false_mul (y : (vAlg R).A) (j i : SuccIdx) :
    succVal R (p1V R (aMR R false) * y) j i =
      (if j = .p0x then p1U R (aMR R false) * succVal R y .e i else 0) +
        (if j = .p0r then -p1U R (aM R) * succVal R y .e i else 0) := by
  have hm : (p1SuccHom R true).toAlgebraHom (p1V R (aMR R false)) =
      sToUMat R true (sSingle R .p0x .e (aMR R false) + sSingle R .p0r .e (-aM R)) := by
    rw [aMR, succHom_pA (.mnR 0 false) rfl]; rfl
  rw [succVal_mul]
  have h : ∀ l, succVal R (p1V R (aMR R false)) j l =
      (if j = .p0x ∧ l = .e then p1U R (aMR R false) else 0) +
        (if j = .p0r ∧ l = .e then -p1U R (aM R) else 0) := fun l ↦ by
    rw [succVal_of_sMat hm, sVal_add, p1u_add, val_sSingle, val_sSingle,
      show eP1 R SuccIdx.p0x.base * aMR R false * eP1 R SuccIdx.e.base = aMR R false from by
        change eP1 R 0 * _ * eP1 R 4 = _; rw [eP1_mul_left R (HasSpec.ofLabel R (.mnR 0 false) rfl) 0,
          mul_eP1_right R (HasSpec.ofLabel R (.mnR 0 false) rfl) 4],
      show eP1 R SuccIdx.p0r.base * (-aM R) * eP1 R SuccIdx.e.base = -aM R from by
        change eP1 R 1 * _ * eP1 R 4 = _; rw [mul_neg, eP1_mul_left R (c0_aM (withPin := true) R).spec 1,
          neg_mul, mul_eP1_right R (c0_aM R).spec 4]]
    split_ifs <;> simp [p1u_zero, p1u_neg]
  simp_rw [h, add_mul, Finset.sum_add_distrib]
  congr 1
  · split_ifs with hj
    · rw [Finset.sum_eq_single .e (fun l _ hl ↦ by simp [hl]) (by simp), if_pos ⟨hj, rfl⟩]
    · exact Finset.sum_eq_zero fun _ _ ↦ by simp [hj]
  · split_ifs with hj
    · rw [Finset.sum_eq_single .e (fun l _ hl ↦ by simp [hl]) (by simp), if_pos ⟨hj, rfl⟩]
    · exact Finset.sum_eq_zero fun _ _ ↦ by simp [hj]

set_option maxHeartbeats 400000 in
private lemma succVal_qpInf_c0 :
    succVal R (qpInf_pq R).c₀ .p0r .q1r =
      p1U R (-(pa0 R * at_ R * aq0 R 1 + pa1 R * at_ R * aq0 R 2 + pb0 R * at_ R * aq1 R 1)) ∧
    succVal R (qpInf_pq R).c₀ .p0y .q1r =
      p1U R (-succH1_r0q R + spb0 R * at_ R * aq1 R 0 - spb1 R * at_ R * aq1 R 1) ∧
    succVal R (qpInf_pq R).c₀ .p0r .q1y =
      p1U R (succH0_r1q_r R + pa0 R * at_ R * aq0R R 0 + pa1 R * at_ R * aq0R R 1) ∧
    succVal R (qpInf_pq R).c₀ .p0y .q1y = p1U R (succH0_r1q_y R) := by
  have hc0 : (qpInf_pq R).c₀ = p1V R (ah0 R * ar2 R * yQ R + yP R * ah1 R * pA R .rel2S rfl -
      spa0 R * at_ R * aq0R R 0 + spa1 R * at_ R * aq0R R 1 -
      spb0 R * at_ R * aq1R R 0 + spb1 R * at_ R * aq1R R 1 +
      pA R (.rel1S 0) rfl * at_ R * aV R 0 * yQ R -
      pA R (.rel1S 1) rfl * at_ R * aV R 1 * yQ R -
      pA R (.rel1S 2) rfl * at_ R * aV R 2 * yQ R -
      pA R (.rel1S 3) rfl * at_ R * aV R 3 * yQ R +
      yP R * ar1 R 0 * at_ R * aVR R 0 +
      yP R * ar1 R 1 * at_ R * aVR R 1 +
      yP R * ar1 R 2 * at_ R * aVR R 2) := rfl
  have h1S : ∀ k : Fin 4, ∀ (j i : SuccIdx),
      succVal R (p1V R (pA R (.rel1S k) rfl * at_ R * aV R k * yQ R)) j i = 0 := fun k j i ↦ by
    unfold succVal; simp only [succHom_p1V_mul, succHom_rel1S_zero, dga_zm]; rfl
  have hr1 : ∀ k : Fin 3, ∀ (j i : SuccIdx),
      succVal R (p1V R (yP R * ar1 R k * at_ R * aVR R k)) j i = 0 := fun k j i ↦ by
    unfold succVal; simp only [succHom_p1V_mul, succHom_rel1_zero, dga_mz, dga_zm]; rfl
  have hh0 : ∀ j i, succVal R (p1V R (ah0 R * ar2 R * yQ R)) j i =
      if i = .q1y then p1U R (sVal R (succH0 R) j .r1q) else 0 := fun j i ↦ by
    rw [succVal_of_sMat (M := succH0 R * succRel2 R * succYQ R) (by
      rw [succHom_p1V_mul, succHom_p1V_mul, ah0, ar2, succHom_pA .h0 rfl, succHom_pA .rel2 rfl, succHom_yQ]
      change (sToUMat R true (succH0 R) : (TwistEnd.dga _).A) * sToUMat R true (succRel2 R) * sToUMat R true (succYQ R) = _
      rw [sToU_m, sToU_m])]
    unfold succRel2 succYQ
    rw [mul_assoc, sSingle_mul, if_pos rfl, eP1_idem]
    simp only [sVal_mul, val_sSingle, mul_ite, mul_zero]
    split_ifs with hi
    · rw [Finset.sum_eq_single .r1q (fun l _ hl ↦ by simp [hl]) (by simp)]
      simp only [hi, and_self, ↓reduceIte, SuccIdx.base, eP1_idem]
      exact congrArg (p1U R) ((succH0 R).cut j .r1q).2
    · rw [Finset.sum_eq_zero fun _ _ ↦ by simp [hi], p1u_zero]
  have hyrel : ∀ j i, succVal R (p1V R (yP R * ah1 R * pA R .rel2S rfl)) j i =
      if j = .p0y ∧ i = .q1r then p1U R (-succH1_r0q R) else 0 := fun j i ↦ by
    rw [succVal_of_sMat (M := succYP R * succH1 R * succRel2S R) (by
      rw [succHom_p1V_mul, succHom_p1V_mul, succHom_yP, ah1, succHom_pA .h1 rfl, succHom_pA .rel2S rfl]
      change (sToUMat R true (succYP R) : (TwistEnd.dga _).A) * sToUMat R true (succH1 R) * sToUMat R true (succRel2S R) = _
      rw [sToU_m, sToU_m])]
    unfold succYP succH1 succRel2S
    simp only [mul_add, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, add_zero, zero_add,
      val_sSingle, mul_neg, mul_assoc]
    split_ifs with h
    · simp only [SuccIdx.base, eP1_idem, neg_mul]
      rw [mul_eP1_right R (hs_succH1_r0q R) 6, eP1_mul_left R (hs_succH1_r0q R) 0,
        eP1_mul_left R (hs_succH1_r0q R) 0, eP1_mul_left R (hs_succH1_r0q R) 0,
        mul_eP1_right R (hs_succH1_r0q R) 6]
    · exact p1u_zero
  rw [hc0]
  simp only [p1V_add, p1V_sub, p1V_neg, succVal_add, succVal_sub, succVal_neg,
    h1S, hr1, hh0, hyrel,
    succVal_spa_t_q0R succHom_spa0, succVal_spa_t_q0R succHom_spa1,
    succVal_spb_t_q1R succHom_spb0, succVal_spb_t_q1R succHom_spb1]
  have hs0r : sVal R (succH0 (withPin := true) R) .p0r .r1q = succH0_r1q_r R := by
    unfold succH0; simp only [sVal_add, val_sSingle, reduceCtorEq, false_and, and_false, and_self,
      ↓reduceIte, add_zero, zero_add, SuccIdx.base]
    rw [eP1_mul_left R (hs_succH0_r1q_r R) 1, mul_eP1_right R (hs_succH0_r1q_r R) 7]
  have hs0y : sVal R (succH0 (withPin := true) R) .p0y .r1q = succH0_r1q_y R := by
    unfold succH0; simp only [sVal_add, val_sSingle, reduceCtorEq, false_and, and_false, and_self,
      ↓reduceIte, add_zero, zero_add, SuccIdx.base]
    rw [eP1_mul_left R (hs_succH0_r1q_y R) 0, mul_eP1_right R (hs_succH0_r1q_y R) 7]
  have hc_pa0 : eP1 (withPin := true) R 1 * pa0 R * eP1 R 4 = pa0 R := by
    rw [eP1_mul_left R (c0_pa0 (withPin := true) R).spec 1, mul_eP1_right R (c0_pa0 R).spec 4]
  have hc_pa1 : eP1 (withPin := true) R 1 * pa1 R * eP1 R 4 = pa1 R := by
    rw [eP1_mul_left R (c0_pa1 (withPin := true) R).spec 1, mul_eP1_right R (c0_pa1 R).spec 4]
  have hc_pb0 : eP1 (withPin := true) R 1 * pb0 R * eP1 R 4 = pb0 R := by
    rw [eP1_mul_left R (c0_pb0 (withPin := true) R).spec 1, mul_eP1_right R (c0_pb0 R).spec 4]
  have hc_sb0 : eP1 (withPin := true) R 0 * spb0 R * eP1 R 4 = spb0 R := by
    rw [eP1_mul_left R (hs_spb0 (withPin := true) R) 0, mul_eP1_right R (hs_spb0 R) 4]
  have hc_sb1 : eP1 (withPin := true) R 0 * spb1 R * eP1 R 4 = spb1 R := by
    rw [eP1_mul_left R (hs_spb1 (withPin := true) R) 0, mul_eP1_right R (hs_spb1 R) 4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [SuccIdx.base, Fin.isValue, Fin.succ_zero_eq_one, show Fin.succ (1 : Fin 2) = 2 from rfl,
      Fin.castSucc_zero, Fin.castSucc_one, reduceCtorEq, false_and, and_false, and_self, ↓reduceIte,
      sVal_add, val_sSingle, hc_pa0, hc_pa1, hc_pb0, zero_add, add_zero, sub_zero, zero_sub,
      neg_zero, zero_mul, mul_neg, neg_mul, neg_neg, p1u_zero]
    simp only [p1u_neg]; rw [← neg_add, ← neg_add, ← p1u_add, ← p1u_add, ← p1u_neg]
  · simp only [SuccIdx.base, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, sVal_add, val_sSingle,
      hc_sb0, hc_sb1, zero_add, add_zero, sub_zero, zero_sub, neg_zero, zero_mul, mul_neg,
      neg_mul, neg_neg, p1u_zero, ← p1u_neg, ← p1u_add, ← p1u_sub, sub_neg_eq_add]
    rw [← sub_eq_add_neg]
  · simp only [SuccIdx.base, reduceCtorEq, false_and, and_false, and_self, ↓reduceIte,
      hs0r, sVal_add, val_sSingle, hc_pa0, hc_pa1, zero_add, add_zero, sub_zero, zero_sub,
      neg_zero, zero_mul, mul_neg, neg_mul, neg_neg, p1u_zero, p1u_neg, sub_neg_eq_add]
    rw [← p1u_add, ← p1u_add]
  · simp only [reduceCtorEq, false_and, and_false, ↓reduceIte, hs0y, sVal_add, val_sSingle,
      zero_add, add_zero, sub_zero, zero_sub, neg_zero, zero_mul, p1u_zero]

/-- **`(kq1, lq1)`** from `(D, H)` and `P0 : PredSuccP0InfNull R D` via `H.qpInf`. -/
theorem exists_kq1_lq1_of_p0InfNull (D : PredData R) (H : PredHData R D)
    (P0 : PredSuccP0InfNull R D) :
    ∃ (kq1 lq1 : (uAlg R).A),
      USpec R 5 6 (-1) kq1 ∧ USpec R 5 7 (-2) lq1 ∧
      (uAlg R).d kq1 = -succVal R D.inf.q1.h₇ .h .q1r - p1U R (aq1 R 2) ∧
      (uAlg R).d lq1 = -succVal R D.inf.q1.h₇ .h .q1y - kq1 * p1U R (xQ R) := by
  obtain ⟨hqp_rr, hqp_yr, hqp_ry, hqp_yy⟩ := succVal_qpInf_c0 (R := R)
  have hxQ := UClosed0.ofC0 (c0_xQ (withPin := true) R)
  have htq0 := UClosed0.ofC0 ((c0_t (withPin := true) R).mul ((c0_aq0 R 2).mul (c0_yQ R)))
  have hw_m : ((-3 : ℤ).negOnePow : ℤ) = -1 := by decide
  have hS_eq : succH1_r0q (withPin := true) R - dP1 R (qpS R) =
      xP R * qpK2 R + spb0 R * at_ R * aq1 R 0 - spb1 R * at_ R * aq1 R 1 - spb2 R * at_ R * aq1 R 2 := by
    rw [succH1_r0q_eq_yP_qpK1, d_qpS]; abel
  have h12_eq : succH0_r1q_r (withPin := true) R + pa0 R * at_ R * aq0R R 0 + pa1 R * at_ R * aq0R R 1 =
      dP1 R (qp12 R) - qpK2 R * xQ R := by
    rw [succH0_r1q_r_eq_qpK1, d_qp12]; abel
  have hy_eq : succH0_r1q_y (withPin := true) R = qpS R * xQ R + xP R * qp12 R := by
    unfold succH0_r1q_y qpS qp12; simp only [add_mul, sub_mul, mul_add, mul_assoc]; abel
  let a : (uAlg R).A := -succVal R D.inf.q1.h₇ .h .q1r - p1U R (aq1 R 2)
  have ha : USpec R 5 6 0 a :=
    (succVal_spec D.inf.q1.h₇_spec .h .q1r).neg.cast_deg (by decide) |>.sub (USpec.ofC0 (c0_aq1 R 2))
  have hda : (uAlg R).d a = 0 := by
    dsimp only [a]; rw [ud_sub, ud_neg, succVal_q1_h7_d_q1r, neg_zero, (UClosed0.ofC0 (c0_aq1 R 2)).closed, sub_zero]
  let c₁ : (uAlg R).A := succVal R H.qpInf.w₀ .p0r .q1r - p1U R (qpK2 R)
  let c₀ : (uAlg R).A := -(succVal R H.qpInf.w₀ .p0y .q1r + p1U R (qpS R))
  have hdc₁ : (uAlg R).d c₁ = p1U R (pb1 R) * (p1U R (at_ R) * a) := by
    have h := congrArg (fun z ↦ succVal R z .p0r .q1r) H.qpInf.dw₀
    rw [succVal_d_p0r_q1r H.qpInf.w₀_spec.mem, succVal_add, succVal_sub, succVal_add, succVal_sub,
      hqp_rr, succVal_mul_q1y succHom_t (c0_t (withPin := true) R) (succHom_q0 2) ((c0_aq0 R 2).mul (c0_yQ R)),
      succVal_spb2_mul, succVal_t_mul, succVal_mul_xQ, succVal_xP_mul] at h
    simp only [reduceCtorEq, ↓reduceIte, zero_add, add_zero, sub_zero] at h
    dsimp only [c₁, a]; rw [ud_sub, p1u_d, d_qpK2]
    simp only [p1u_add, p1u_neg, p1u_mul, mul_sub, mul_neg, mul_assoc] at h ⊢
    rw [← neg_neg ((uAlg R).d (succVal R H.qpInf.w₀ .p0r .q1r)), h]; abel
  have hdc₀ : (uAlg R).d c₀ = p1U R (spb2 R) * (p1U R (at_ R) * a) - p1U R (xP R) * c₁ := by
    have h := congrArg (fun z ↦ succVal R z .p0y .q1r) H.qpInf.dw₀
    rw [succVal_d_p0y_q1r H.qpInf.w₀_spec.mem, succVal_add, succVal_sub, succVal_add, succVal_sub,
      hqp_yr, succVal_mul_q1y succHom_t (c0_t (withPin := true) R) (succHom_q0 2) ((c0_aq0 R 2).mul (c0_yQ R)),
      succVal_spb2_mul, succVal_t_mul, succVal_mul_xQ, succVal_xP_mul] at h
    simp only [reduceCtorEq, ↓reduceIte, add_zero, sub_zero] at h
    have hS' := congrArg (p1U R) hS_eq
    simp only [p1u_add, p1u_sub, p1u_mul, ← p1u_d] at hS'
    dsimp only [c₀, c₁, a]; rw [ud_neg, ud_add, eq_sub_of_add_eq' h]
    simp only [p1u_add, p1u_sub, p1u_neg, p1u_mul, mul_sub, mul_neg, mul_assoc] at hS' ⊢
    rw [show (uAlg R).d (p1U R (qpS R)) = _ from by
      have := congrArg (fun z ↦ p1U R (succH1_r0q R) - z) hS'; simp at this; exact this]
    abel
  obtain ⟨kq1, w₁, w₀, hkq1, hw₁, hw₀, hdkq1, hdw₁, hdw₀⟩ := uCone3_p1Inf_T ha
    ((succVal_spec H.qpInf.w₀_spec .p0r .q1r).cast_deg (by decide) |>.sub (USpec.ofHS (hs_qpK2 R)))
    ((succVal_spec H.qpInf.w₀_spec .p0y .q1r).cast_deg (by decide) |>.add (USpec.ofHS (hs_qpS R)) |>.neg)
    hda hdc₁ hdc₀
  let a' : (uAlg R).A := -succVal R D.inf.q1.h₇ .h .q1y - kq1 * p1U R (xQ R)
  have ha' : USpec R 5 7 (-1) a' :=
    (succVal_spec D.inf.q1.h₇_spec .h .q1y).neg.cast_deg (by decide) |>.sub
      ((hkq1.mul hxQ.spec).cast_deg (by decide))
  have hda' : (uAlg R).d a' = 0 := by
    dsimp only [a']; rw [ud_sub, ud_neg, succVal_q1_h7_d_q1y, ud_mul_rcl hkq1.mem hxQ.closed, hdkq1,
      p1u_mul, sub_mul, neg_mul]; abel
  let c₁' : (uAlg R).A := succVal R H.qpInf.w₀ .p0r .q1y + p1U R (qp12 R) - w₁ * p1U R (xQ R) -
      P0.r * p1U R (at_ R * (aq0 R 2 * yQ R))
  let c₀' : (uAlg R).A := -succVal R H.qpInf.w₀ .p0y .q1y - w₀ * p1U R (xQ R) -
      P0.y * p1U R (at_ R * (aq0 R 2 * yQ R))
  have hdc₁' : (uAlg R).d c₁' = p1U R (pb1 R) * (p1U R (at_ R) * a') := by
    have h := congrArg (fun z ↦ succVal R z .p0r .q1y) H.qpInf.dw₀
    rw [succVal_d_p0r_q1y H.qpInf.w₀_spec.mem, hw_m, neg_one_zsmul, ← sub_eq_add_neg,
      succVal_add, succVal_sub, succVal_add, succVal_sub,
      hqp_ry, h12_eq, succVal_mul_q1y succHom_t (c0_t (withPin := true) R) (succHom_q0 2) ((c0_aq0 R 2).mul (c0_yQ R)),
      succVal_spb2_mul, succVal_t_mul, succVal_mul_xQ, succVal_xP_mul] at h
    simp only [reduceCtorEq, ↓reduceIte, zero_add, add_zero, sub_zero] at h
    dsimp only [c₁', a']
    rw [ud_sub, ud_sub, ud_add, p1u_d, ud_mul_rcl hw₁.mem hxQ.closed, hdw₁,
      ud_mul_rcl P0.r_spec.mem htq0.closed, P0.dr]
    have h' := congrArg (-·) (eq_add_of_sub_eq h); rw [neg_neg] at h'; rw [h']
    simp only [p1u_sub, p1u_mul, mul_sub, mul_neg, sub_mul, mul_assoc]; abel
  have hdc₀' : (uAlg R).d c₀' = p1U R (spb2 R) * (p1U R (at_ R) * a') - p1U R (xP R) * c₁' := by
    have h := congrArg (fun z ↦ succVal R z .p0y .q1y) H.qpInf.dw₀
    rw [succVal_d_p0y_q1y H.qpInf.w₀_spec.mem, hw_m, neg_one_zsmul, ← sub_eq_add_neg,
      succVal_add, succVal_sub, succVal_add, succVal_sub,
      hqp_yy, hy_eq, succVal_mul_q1y succHom_t (c0_t (withPin := true) R) (succHom_q0 2) ((c0_aq0 R 2).mul (c0_yQ R)),
      succVal_spb2_mul, succVal_t_mul, succVal_mul_xQ, succVal_xP_mul] at h
    simp only [reduceCtorEq, ↓reduceIte, add_zero, sub_zero] at h
    dsimp only [c₀', c₁', a']
    rw [ud_sub, ud_sub, ud_neg, ud_mul_rcl hw₀.mem hxQ.closed, hdw₀,
      ud_mul_rcl P0.y_spec.mem htq0.closed, P0.dy,
      eq_sub_of_add_eq' (eq_add_of_sub_eq h)]
    simp only [p1u_add, p1u_mul, mul_add, mul_sub, mul_neg, add_mul, sub_mul, neg_mul, mul_assoc]; abel
  obtain ⟨lq1, _, _, hlq1, _, _, hdlq1, _, _⟩ := uCone3_p1Inf_T ha'
    ((((succVal_spec H.qpInf.w₀_spec .p0r .q1y).cast_deg (by decide)).add
      (USpec.ofHS (hs_qp12 R))).sub ((hw₁.mul hxQ.spec).cast_deg (by decide)) |>.sub
      ((P0.r_spec.mul htq0.spec).cast_deg (by decide)))
    (((succVal_spec H.qpInf.w₀_spec .p0y .q1y).neg.cast_deg (by decide)).sub
      ((hw₀.mul hxQ.spec).cast_deg (by decide)) |>.sub
      ((P0.y_spec.mul htq0.spec).cast_deg (by decide)))
    hda' hdc₁' hdc₀'
  exact ⟨kq1, lq1, hkq1, hlq1, hdkq1, hdlq1⟩

private lemma succVal_rel4Zero_c0 :
    succVal R (rel4Zero_pq R).c₀ .p0r .q1r =
      p1U R (-(aN R * at_ R * aq1 R 0) + pa1 R * at_ R * aV R 1 - pb0 R * at_ R * aZ R 0 - pb1 R * at_ R * aZ R 1) ∧
    succVal R (rel4Zero_pq R).c₀ .p0x .q1r =
      p1U R (r4SR R 0 - aMR R true * at_ R * aq0 R 1 + spa1 R * at_ R * aV R 1 + spa2 R * at_ R * aV R 2) ∧
    succVal R (rel4Zero_pq R).c₀ .p0r .q1x = p1U R (ar4 R 0 * yQ R) ∧
    succVal R (rel4Zero_pq R).c₀ .p0x .q1x = p1U R (-(ar4U R 0 * yQ R)) := by
  have hc0 : (rel4Zero_pq R).c₀ = p1V R (xP R * ar4S R 0 - ar4U R 0 * xQ R +
      aMR R true * at_ R * aq0R R 0 + aNR R true * at_ R * aq1R R 0 -
      spa1 R * at_ R * aVR R 0 - spa2 R * at_ R * aVR R 1 +
      spb1 R * at_ R * aZR R 0 + spb2 R * at_ R * aZR R 1) := rfl
  have hmT : (p1SuccHom R true).toAlgebraHom (p1V R (aMR R true)) =
      sToUMat R true (sSingle R .p0x .e (aMR R true)) := by rw [aMR, succHom_pA (.mnR 0 true) rfl]; rfl
  have hnT : (p1SuccHom R true).toAlgebraHom (p1V R (aNR R true)) =
      sToUMat R true (sSingle R .p0y .e (aNR R true) + sSingle R .p0r .e (aN R)) := by
    rw [aNR, succHom_pA (.mnR 1 true) rfl]; rfl
  have hx4 : ∀ j i, succVal R (p1V R (xP R * ar4S R 0)) j i =
      if j = .p0x then
        if i = .q1r then p1U R (r4SR R 0) else if i = .q1x then p1U R (r4SX R 0)
        else if i = .q1y then p1U R (r4SY R 0) else 0
      else 0 := fun j i ↦ by
    rw [p1V_mul, succVal_xP_mul]
    by_cases hj : j = .p0x
    · rw [if_pos hj, if_pos hj, ar4S, succVal_of_sMat (M := succRel4S R 0) (succHom_pA (.rel4S 0) rfl)]
      unfold succRel4S; simp only [sVal_add, val_sSingle, ↓reduceIte, true_and, SuccIdx.base, ← p1u_mul]
      cases i <;> simp [p1u_zero, eP1_mul_left R (hs_r4SR R 0) 0, mul_eP1_right R (hs_r4SR R 0) 6,
        eP1_mul_left R (hs_r4SX R 0) 0, mul_eP1_right R (hs_r4SX R 0) 7,
        eP1_mul_left R (hs_r4SY R 0) 0, mul_eP1_right R (hs_r4SY R 0) 7]
    · rw [if_neg hj, if_neg hj]
  have hu4 : ∀ j i, succVal R (p1V R (ar4U R 0 * xQ R)) j i =
      if i = .q1x then
        if j = .p0r then p1U R (r4UR R 0) else if j = .p0x then p1U R (r4UX R 0)
        else if j = .p0y then p1U R (r4UY R 0) else 0
      else 0 := fun j i ↦ by
    rw [p1V_mul, succVal_mul_xQ]
    by_cases hi : i = .q1x
    · rw [if_pos hi, if_pos hi, ar4U, succVal_of_sMat (M := succRel4U R 0) (succHom_pA (.rel4U 0) rfl)]
      unfold succRel4U; simp only [sVal_add, val_sSingle, ↓reduceIte, and_true, SuccIdx.base, ← p1u_mul]
      cases j <;> simp [p1u_zero, eP1_mul_left R (hs_r4UR R 0) 1, mul_eP1_right R (hs_r4UR R 0) 7,
        eP1_mul_left R (hs_r4UX R 0) 0, mul_eP1_right R (hs_r4UX R 0) 7,
        eP1_mul_left R (hs_r4UY R 0) 0, mul_eP1_right R (hs_r4UY R 0) 7]
    · rw [if_neg hi, if_neg hi]
  rw [hc0]
  simp only [p1V_add, p1V_sub, succVal_add, succVal_sub, hx4, hu4,
    succVal_spa_t_q0R hmT, succVal_spb_t_q1R hnT,
    succVal_spa_t_aVR succHom_spa1, succVal_spa_t_aVR succHom_spa2,
    succVal_spb_t_aZR succHom_spb1, succVal_spb_t_aZR succHom_spb2]
  have hc_n : eP1 (withPin := true) R 1 * aN R * eP1 R 4 = aN R := by
    rw [eP1_mul_left R (c0_aN (withPin := true) R).spec 1, mul_eP1_right R (c0_aN R).spec 4]
  have hc_mT : eP1 (withPin := true) R 0 * aMR R true * eP1 R 4 = aMR R true := by
    rw [eP1_mul_left R (HasSpec.ofLabel R (.mnR 0 true) rfl) 0, mul_eP1_right R (HasSpec.ofLabel R (.mnR 0 true) rfl) 4]
  have hc_pa1 : eP1 (withPin := true) R 1 * pa1 R * eP1 R 4 = pa1 R := by
    rw [eP1_mul_left R (c0_pa1 (withPin := true) R).spec 1, mul_eP1_right R (c0_pa1 R).spec 4]
  have hc_pb0 : eP1 (withPin := true) R 1 * pb0 R * eP1 R 4 = pb0 R := by
    rw [eP1_mul_left R (c0_pb0 (withPin := true) R).spec 1, mul_eP1_right R (c0_pb0 R).spec 4]
  have hc_pb1 : eP1 (withPin := true) R 1 * pb1 R * eP1 R 4 = pb1 R := by
    rw [eP1_mul_left R (c0_pb1 (withPin := true) R).spec 1, mul_eP1_right R (c0_pb1 R).spec 4]
  have hc_sa1 : eP1 (withPin := true) R 0 * spa1 R * eP1 R 4 = spa1 R := by
    rw [eP1_mul_left R (hs_spa1 (withPin := true) R) 0, mul_eP1_right R (hs_spa1 R) 4]
  have hc_sa2 : eP1 (withPin := true) R 0 * spa2 R * eP1 R 4 = spa2 R := by
    rw [eP1_mul_left R (hs_spa2 (withPin := true) R) 0, mul_eP1_right R (hs_spa2 R) 4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [SuccIdx.base, Fin.isValue, Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.castSucc_one,
      reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, sVal_add, val_sSingle,
      hc_n, hc_pa1, hc_pb0, hc_pb1, zero_add, add_zero, sub_zero, zero_sub, neg_zero, zero_mul,
      mul_neg, ← p1u_neg, ← p1u_add, ← p1u_sub]
    congr 1; abel
  · simp only [SuccIdx.base, Fin.isValue, Fin.succ_zero_eq_one, show Fin.succ (1 : Fin 3) = 2 from rfl,
      reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, sVal_add, val_sSingle,
      hc_mT, hc_sa1, hc_sa2, zero_add, add_zero, sub_zero, zero_sub, neg_zero, zero_mul,
      mul_neg, ← p1u_neg, ← p1u_add, ← p1u_sub]
    congr 1; abel
  · simp only [SuccIdx.base, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      reduceCtorEq, false_and, and_false, and_self, ↓reduceIte,
      sVal_add, val_sSingle, hc_n, hc_pb0, hc_pb1, zero_add, add_zero, sub_zero, zero_sub,
      zero_mul, p1u_zero, ← p1u_neg, ← p1u_add, ← p1u_sub, r4UR]
    congr 1; abel
  · simp only [reduceCtorEq, false_and, and_false, ↓reduceIte, sVal_add, val_sSingle,
      zero_add, add_zero, sub_zero, zero_sub, zero_mul, p1u_zero, ← p1u_sub, r4SX, r4UX]
    congr 1; abel

/-- **`(kv, lv)`** from `(D, R4)`, `P1`, `N`, and `(kq0, lq0)` via `R4.r40`. -/
theorem exists_kv_lv_of_nulls (D : PredData R) (R4 : PredRel4Data R D)
    (P1 : PredSuccP1ZeroNull R D) (N : PredSuccNZeroNull R D)
    {kq0 lq0 : (uAlg R).A} (hkq0 : USpec R 5 6 (-1) kq0) (hlq0 : USpec R 5 7 (-2) lq0)
    (hdkq0 : (uAlg R).d kq0 = succVal R D.zero.q0.h₇ .h .q1r - p1U R (aq0 R 0))
    (hdlq0 : (uAlg R).d lq0 = succVal R D.zero.q0.h₇ .h .q1x + kq0 * p1U R (yQ R)) :
    ∃ (kv lv : (uAlg R).A),
      USpec R 5 6 (-1) kv ∧ USpec R 5 7 (-2) lv ∧
      (uAlg R).d kv = succVal R D.zero.v.h₇ .h .q1r - p1U R (aV R 0) ∧
      (uAlg R).d lv = succVal R D.zero.v.h₇ .h .q1x + kv * p1U R (yQ R) := by
  obtain ⟨hr_rr, hr_xr, hr_rx, hr_xx⟩ := succVal_rel4Zero_c0 (R := R)
  have ht := UClosed0.ofC0 (c0_t (withPin := true) R)
  have hyQ := UClosed0.ofC0 (c0_yQ (withPin := true) R)
  have haM := UClosed0.ofC0 (c0_aM (withPin := true) R)
  have haMR := USpec.ofHS (HasSpec.ofLabel (withPin := true) R (.mnR 0 false) rfl)
  have hdaMR : (uAlg R).d (p1U R (aMR R false)) = p1U R (yP R) * p1U R (aM R) := by
    rw [p1u_d, aMR, dP1_pA]; simp [p1LabelBoundary, p1u_mul]
  have htq1 := UClosed0.ofC0 ((c0_t (withPin := true) R).mul ((c0_aq1 R 0).mul (c0_xQ R)))
  have htZ0 := UClosed0.ofC0 ((c0_t (withPin := true) R).mul ((c0_aZ R 0).mul (c0_xQ R)))
  have hw_m : ((-3 : ℤ).negOnePow : ℤ) = -1 := by decide
  have hdr4 : (uAlg R).d (p1U R (ar4 R 0)) = p1U R (lhs4 R 0) := by rw [p1u_d, ar4, dP1_pA]; rfl
  have hdr4U : (uAlg R).d (p1U R (ar4U R 0)) =
      p1U R (yP R * ar4 R 0 - xP R * ar4 R 1 - corrU4 R 0) := by rw [p1u_d, ar4U, dP1_pA]; rfl
  let a : (uAlg R).A := succVal R D.zero.v.h₇ .h .q1r - p1U R (aV R 0)
  have ha : USpec R 5 6 0 a :=
    (succVal_spec D.zero.v.h₇_spec .h .q1r).cast_deg (by decide) |>.sub (USpec.ofC0 (c0_aV R 0))
  have hda : (uAlg R).d a = 0 := by
    dsimp only [a]; rw [ud_sub, succVal_v_h7_d_q1r, (UClosed0.ofC0 (c0_aV R 0)).closed, sub_zero]
  let c₁ : (uAlg R).A := succVal R R4.r40.w₀ .p0r .q1r + p1U R (ar4 R 0) +
      p1U R (aM R) * (p1U R (at_ R) * kq0)
  let c₀ : (uAlg R).A := succVal R R4.r40.w₀ .p0x .q1r - p1U R (ar4U R 0) -
      p1U R (aMR R false) * (p1U R (at_ R) * kq0)
  have hdc₁ : (uAlg R).d c₁ = p1U R (pa0 R) * (p1U R (at_ R) * a) := by
    have h := congrArg (fun z ↦ succVal R z .p0r .q1r) R4.r40.dw₀
    rw [succVal_d_p0r_q1r R4.r40.w₀_spec.mem, succVal_add, succVal_sub, succVal_add, succVal_add,
      succVal_add, succVal_sub, succVal_neg, hr_rr, succVal_aMR_false_mul, succVal_spa0_mul,
      succVal_t_mul, succVal_t_mul,
      succVal_mul_q1x succHom_t (c0_t (withPin := true) R) (succHom_q1 0) ((c0_aq1 R 0).mul (c0_xQ R)),
      succVal_mul_q1x succHom_t (c0_t (withPin := true) R) (succHom_z 0) ((c0_aZ R 0).mul (c0_xQ R)),
      succVal_mul_yQ, succVal_yP_mul] at h
    simp only [reduceCtorEq, ↓reduceIte, zero_add, add_zero, sub_zero] at h
    dsimp only [c₁, a]
    rw [ud_add, ud_add, hdr4, lhs4, ud_mul0_cl haM.spec.mem haM.closed,
      ud_mul0_cl ht.spec.mem ht.closed, hdkq0,
      ← neg_neg ((uAlg R).d (succVal R R4.r40.w₀ .p0r .q1r)), h]
    simp only [Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      p1u_add, p1u_sub, p1u_neg, p1u_mul, mul_sub, neg_mul, mul_assoc]; abel
  have hdc₀ : (uAlg R).d c₀ = p1U R (spa0 R) * (p1U R (at_ R) * a) - p1U R (yP R) * c₁ := by
    have h := congrArg (fun z ↦ succVal R z .p0x .q1r) R4.r40.dw₀
    rw [succVal_d_p0x_q1r R4.r40.w₀_spec.mem, succVal_add, succVal_sub, succVal_add, succVal_add,
      succVal_add, succVal_sub, succVal_neg, hr_xr, succVal_aMR_false_mul, succVal_spa0_mul,
      succVal_t_mul, succVal_t_mul,
      succVal_mul_q1x succHom_t (c0_t (withPin := true) R) (succHom_q1 0) ((c0_aq1 R 0).mul (c0_xQ R)),
      succVal_mul_q1x succHom_t (c0_t (withPin := true) R) (succHom_z 0) ((c0_aZ R 0).mul (c0_xQ R)),
      succVal_mul_yQ, succVal_yP_mul] at h
    simp only [reduceCtorEq, ↓reduceIte, zero_add, add_zero, sub_zero] at h
    dsimp only [c₀, c₁, a]
    rw [ud_sub, ud_sub, hdr4U, ud_mul_m1 haMR.mem, hdaMR, ud_mul0_cl ht.spec.mem ht.closed, hdkq0,
      eq_sub_of_add_eq' h]
    simp only [r4SR, corrU4, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      show Fin.succ (1 : Fin 3) = 2 from rfl,
      p1u_add, p1u_sub, p1u_neg, p1u_mul, mul_add, mul_sub, add_mul, sub_mul, neg_mul, mul_assoc]; abel
  obtain ⟨kv, w₁, w₀, hkv, hw₁, hw₀, hdkv, hdw₁, hdw₀⟩ := uCone3_p0Zero_T ha
    (((succVal_spec R4.r40.w₀_spec .p0r .q1r).cast_deg (by decide)).add
      (USpec.ofHS (HasSpec.ofLabel R (.rel4 0) rfl)) |>.add
      ((haM.spec.mul (ht.spec.mul hkq0)).cast_deg (by decide)))
    (((succVal_spec R4.r40.w₀_spec .p0x .q1r).cast_deg (by decide)).sub
      (USpec.ofHS (HasSpec.ofLabel R (.rel4U 0) rfl)) |>.sub
      ((haMR.mul (ht.spec.mul hkq0)).cast_deg (by decide)))
    hda hdc₁ hdc₀
  let a' : (uAlg R).A := succVal R D.zero.v.h₇ .h .q1x + kv * p1U R (yQ R)
  have ha' : USpec R 5 7 (-1) a' :=
    (succVal_spec D.zero.v.h₇_spec .h .q1x).cast_deg (by decide) |>.add
      ((hkv.mul hyQ.spec).cast_deg (by decide))
  have hda' : (uAlg R).d a' = 0 := by
    dsimp only [a']; rw [ud_add, succVal_v_h7_d_q1x, ud_mul_rcl hkv.mem hyQ.closed, hdkv,
      p1u_mul, sub_mul]; abel
  let c₁' : (uAlg R).A := succVal R R4.r40.w₀ .p0r .q1x + p1U R (aM R) * (p1U R (at_ R) * lq0) +
      w₁ * p1U R (yQ R) + N.r * p1U R (at_ R * (aq1 R 0 * xQ R)) +
      P1.r * p1U R (at_ R * (aZ R 0 * xQ R))
  let c₀' : (uAlg R).A := succVal R R4.r40.w₀ .p0x .q1x - p1U R (aMR R false) * (p1U R (at_ R) * lq0) +
      w₀ * p1U R (yQ R) - N.x * p1U R (at_ R * (aq1 R 0 * xQ R)) -
      P1.x * p1U R (at_ R * (aZ R 0 * xQ R))
  have hdc₁' : (uAlg R).d c₁' = p1U R (pa0 R) * (p1U R (at_ R) * a') := by
    have h := congrArg (fun z ↦ succVal R z .p0r .q1x) R4.r40.dw₀
    rw [succVal_d_p0r_q1x R4.r40.w₀_spec.mem, hw_m, neg_one_zsmul, sub_neg_eq_add,
      succVal_add, succVal_sub, succVal_add, succVal_add, succVal_add, succVal_sub, succVal_neg,
      hr_rx, succVal_aMR_false_mul, succVal_spa0_mul, succVal_t_mul, succVal_t_mul,
      succVal_mul_q1x succHom_t (c0_t (withPin := true) R) (succHom_q1 0) ((c0_aq1 R 0).mul (c0_xQ R)),
      succVal_mul_q1x succHom_t (c0_t (withPin := true) R) (succHom_z 0) ((c0_aZ R 0).mul (c0_xQ R)),
      succVal_mul_yQ, succVal_yP_mul] at h
    simp only [reduceCtorEq, ↓reduceIte, zero_add, add_zero, sub_zero, neg_mul] at h
    dsimp only [c₁', a']
    rw [ud_add, ud_add, ud_add, ud_add, ud_mul0_cl haM.spec.mem haM.closed,
      ud_mul0_cl ht.spec.mem ht.closed, hdlq0, ud_mul_rcl hw₁.mem hyQ.closed, hdw₁,
      ud_mul_rcl N.r_spec.mem htq1.closed, N.dr, ud_mul_rcl P1.r_spec.mem htZ0.closed, P1.dr]
    have h' := congrArg (-·) (eq_sub_of_add_eq h); rw [neg_neg] at h'; rw [h']
    simp only [p1u_mul, mul_add, add_mul, sub_mul, mul_assoc]; abel
  have hdc₀' : (uAlg R).d c₀' = p1U R (spa0 R) * (p1U R (at_ R) * a') - p1U R (yP R) * c₁' := by
    have h := congrArg (fun z ↦ succVal R z .p0x .q1x) R4.r40.dw₀
    rw [succVal_d_p0x_q1x R4.r40.w₀_spec.mem, hw_m, neg_one_zsmul, sub_neg_eq_add,
      succVal_add, succVal_sub, succVal_add, succVal_add, succVal_add, succVal_sub, succVal_neg,
      hr_xx, succVal_aMR_false_mul, succVal_spa0_mul, succVal_t_mul, succVal_t_mul,
      succVal_mul_q1x succHom_t (c0_t (withPin := true) R) (succHom_q1 0) ((c0_aq1 R 0).mul (c0_xQ R)),
      succVal_mul_q1x succHom_t (c0_t (withPin := true) R) (succHom_z 0) ((c0_aZ R 0).mul (c0_xQ R)),
      succVal_mul_yQ, succVal_yP_mul] at h
    simp only [reduceCtorEq, ↓reduceIte, zero_add, add_zero, sub_zero] at h
    dsimp only [c₀', c₁', a']
    rw [ud_sub, ud_sub, ud_add, ud_sub, ud_mul_m1 haMR.mem, hdaMR,
      ud_mul0_cl ht.spec.mem ht.closed, hdlq0, ud_mul_rcl hw₀.mem hyQ.closed, hdw₀,
      ud_mul_rcl N.x_spec.mem htq1.closed, N.dx, ud_mul_rcl P1.x_spec.mem htZ0.closed, P1.dx,
      eq_sub_of_add_eq' (eq_sub_of_add_eq h)]
    simp only [p1u_neg, p1u_mul, mul_add, mul_sub, add_mul, sub_mul, neg_mul, mul_assoc]; abel
  obtain ⟨lv, _, _, hlv, _, _, hdlv, _, _⟩ := uCone3_p0Zero_T ha'
    (((((succVal_spec R4.r40.w₀_spec .p0r .q1x).cast_deg (by decide)).add
      ((haM.spec.mul (ht.spec.mul hlq0)).cast_deg (by decide))).add
      ((hw₁.mul hyQ.spec).cast_deg (by decide))).add
      ((N.r_spec.mul htq1.spec).cast_deg (by decide)) |>.add
      ((P1.r_spec.mul htZ0.spec).cast_deg (by decide)))
    (((((succVal_spec R4.r40.w₀_spec .p0x .q1x).cast_deg (by decide)).sub
      ((haMR.mul (ht.spec.mul hlq0)).cast_deg (by decide))).add
      ((hw₀.mul hyQ.spec).cast_deg (by decide))).sub
      ((N.x_spec.mul htq1.spec).cast_deg (by decide)) |>.sub
      ((P1.x_spec.mul htZ0.spec).cast_deg (by decide)))
    hda' hdc₁' hdc₀'
  exact ⟨kv, lv, hkv, hlv, hdkv, hdlv⟩

/-- Assemble all six divided-entry comparison homotopies `PredSuccDivCompare R D` from
`(D, H, R4, I)` together with the two nullhomotopies `PredSuccNZeroNull R D` and
`PredSuccP0InfNull R D`. -/
theorem exists_predSuccDivCompare_of_nulls (D : PredData R) (H : PredHData R D)
    (R4 : PredRel4Data R D) (I : PredIotaData R D)
    (N : PredSuccNZeroNull R D) (P0 : PredSuccP0InfNull R D) :
    Nonempty (PredSuccDivCompare R D) := by
  obtain ⟨P1⟩ := exists_p1ZeroNull_of_r70 D I
  obtain ⟨kq0, lq0, hkq0, hlq0, hdkq0, hdlq0⟩ := exists_kq0_lq0 D H I
  obtain ⟨kq1, lq1, hkq1, hlq1, hdkq1, hdlq1⟩ := exists_kq1_lq1_of_p0InfNull D H P0
  obtain ⟨kv, lv, hkv, hlv, hdkv, hdlv⟩ := exists_kv_lv_of_nulls D R4 P1 N hkq0 hlq0 hdkq0 hdlq0
  exact ⟨⟨kq0, hkq0, hdkq0, lq0, hlq0, hdlq0, kq1, hkq1, hdkq1, lq1, hlq1, hdlq1, kv, hkv, hdkv, lv, hlv, hdlv⟩⟩

end DivCompare

end IntegralARC.ProjectiveLine
