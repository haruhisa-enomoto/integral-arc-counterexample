/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.Localization
public import IntegralARC.Kernel.DrinfeldTwisted

/-! # Successor twisted-complex model `p1SuccData` (Construction 3.7, part 1)

Defines the 29-generator strictly weighted finite twisted complex `p1SuccData R withPin` over
`p1Alg R withPin`, representing the 8 shifted/fibre vertices of Construction 3.7:
- `P' = P(-1)` (`0`: `fib(P₀² → P₁)`, `1`: `P₀`),
- `R' = fib(E² ⊕ E(1) → Q')` (`2`: `E²⊗k² ⊕ E⊗k³ → Q₀`, `3`: `E²⊗k³ ⊕ E⊗k⁴ → Q₁`),
- `E' = E` (`4`), `H' = H` (`5`),
- `Q' = Q(1)` (`6`: `Q₁`, `7`: `cone(Q₀ → Q₁²)`).

Also provides `twistColMap`, `twistEndMapHom`, fast `sSingle` matrix constructors, and the
explicit `SMat` definitions for the `ν`-free basic arrows (`kron`, `t, g, η`, `q, qR`, `vz, vzR`,
`mn, mnR`, `a, b, c`, `rel2, rel2S`, `h1, h0`, `rel1`).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

/-! ## Section 1: The 29-generator index `SuccIdx` -/

/-- The 29 generators of the successor twisted complex of Construction 3.7. -/
inductive SuccIdx : Type
  | p0x | p0y | p0r
  | p1
  | r0a (k : Fin 2) | r0b (k : Fin 2) | r0c (k : Fin 3) | r0q
  | r1a (k : Fin 3) | r1b (k : Fin 3) | r1c (k : Fin 4) | r1q
  | e | h
  | q0
  | q1r | q1x | q1y
  deriving DecidableEq

namespace SuccIdx

/-- Complete list of the 29 generators. -/
def all : List SuccIdx :=
  [.p0x, .p0y, .p0r, .p1,
   .r0a 0, .r0a 1, .r0b 0, .r0b 1, .r0c 0, .r0c 1, .r0c 2, .r0q,
   .r1a 0, .r1a 1, .r1a 2, .r1b 0, .r1b 1, .r1b 2, .r1c 0, .r1c 1, .r1c 2, .r1c 3, .r1q,
   .e, .h, .q0, .q1r, .q1x, .q1y]

theorem nodup_all : all.Nodup := by decide

theorem mem_all (i : SuccIdx) : i ∈ all := by
  cases i with
  | r0a k | r0b k => fin_cases k <;> decide
  | r0c k | r1a k | r1b k => fin_cases k <;> decide
  | r1c k => fin_cases k <;> decide
  | _ => decide

instance : Fintype SuccIdx := Fintype.ofList all mem_all

/-- Target vertex `v ∈ Fin 8` of the new 8-vertex diagram. -/
@[reducible] def vert : SuccIdx → Fin 8
  | .p0x | .p0y | .p0r => 0
  | .p1 => 1
  | .r0a _ | .r0b _ | .r0c _ | .r0q => 2
  | .r1a _ | .r1b _ | .r1c _ | .r1q => 3
  | .e => 4
  | .h => 5
  | .q0 => 6
  | .q1r | .q1x | .q1y => 7

/-- Underlying vertex `base ∈ Fin 8` of the original 8-vertex algebra `A` (or `A₀`). -/
@[reducible] def base : SuccIdx → Fin 8
  | .p0x | .p0y | .p1 => 0
  | .p0r => 1
  | .r0a _ | .r0b _ | .r0c _ | .r1a _ | .r1b _ | .r1c _ | .e => 4
  | .h => 5
  | .r0q | .q1r => 6
  | .r1q | .q0 | .q1x | .q1y => 7

/-- Cohomological degree of each generator in `TwistCol`. -/
@[reducible] def deg : SuccIdx → ℤ
  | .p0r | .r0q | .r1q => -1
  | .q1r => 1
  | _ => 0

/-- Strict weight function (`δ j i ≠ 0 → wt j < wt i`). -/
@[reducible] def wt : SuccIdx → ℕ
  | .p0r | .r0q | .r1q | .q1x | .q1y => 1
  | _ => 0

theorem wt_le_one (i : SuccIdx) : i.wt ≤ 1 := by cases i <;> simp [wt]

end SuccIdx

/-! ## Section 2: `TwistCol.Data` for `p1SuccData` and base-change maps -/

section BaseChange

/-- Push forward a `TwistCol.Data` along any DG algebra homomorphism `f : A → B`. -/
def twistColMap {k : Type} [CommRing k] {A B : DifferentialGradedAlgebra.{0, 0} k}
    {ι : Type} [Fintype ι] (f : A.Hom B) (T : TwistCol.Data A ι) : TwistCol.Data B ι where
  deg := T.deg
  f i := f.toAlgebraHom (T.f i)
  f_mem i := f.map_grading 0 _ (T.f_mem i)
  f_idem i := by rw [← map_mul, T.f_idem]
  f_d i := by rw [← f.map_d, T.f_d, map_zero]
  δ j i := f.toAlgebraHom (T.δ j i)
  δ_mem j i := f.map_grading _ _ (T.δ_mem j i)
  δ_left j i := by rw [← map_mul, T.δ_left]
  δ_right j i := by rw [← map_mul, T.δ_right]
  mc j l := by
    have h := congrArg f.toAlgebraHom (T.mc j l)
    rw [map_add, map_sum, map_zsmul, map_zero, f.map_d] at h
    simpa only [map_mul] using h

/-- Underlying `k`-algebra map pushing forward a `TwistEnd` matrix along `f : A → B`. -/
def twistEndMapAlg {k : Type} [CommRing k] {A B : DifferentialGradedAlgebra.{0, 0} k}
    {ι : Type} [Fintype ι] [DecidableEq ι] (f : A.Hom B) (T : TwistCol.Data A ι) :
    TwistEnd.Mat T →ₐ[k] TwistEnd.Mat (twistColMap f T) where
  toFun M := ⟨Matrix.of fun j i ↦ f.toAlgebraHom (TwistEnd.val T M j i), fun j i ↦ by
    dsimp only [Matrix.of_apply, twistColMap]
    rw [← map_mul, ← map_mul, ((M : TwistEnd.Mat T).cut j i).1, ((M : TwistEnd.Mat T).cut j i).2]
    exact ⟨rfl, rfl⟩⟩
  map_one' := TwistEnd.ext _ fun j i ↦ by
    change f.toAlgebraHom (Matrix.diagonal T.f j i) =
      Matrix.diagonal (fun l ↦ f.toAlgebraHom (T.f l)) j i
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  map_mul' M N := TwistEnd.ext _ fun j i ↦ by
    change f.toAlgebraHom (∑ l, TwistEnd.val T M j l * TwistEnd.val T N l i) =
      ∑ l, f.toAlgebraHom (TwistEnd.val T M j l) * f.toAlgebraHom (TwistEnd.val T N l i)
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_mul _ _ _
  map_zero' := TwistEnd.ext _ fun j i ↦ f.toAlgebraHom.map_zero
  map_add' M N := TwistEnd.ext _ fun j i ↦
    f.toAlgebraHom.map_add (TwistEnd.val T M j i) (TwistEnd.val T N j i)
  commutes' c := TwistEnd.ext _ fun j i ↦ by
    change f.toAlgebraHom (c • Matrix.diagonal T.f j i) =
      c • Matrix.diagonal (fun l ↦ f.toAlgebraHom (T.f l)) j i
    rw [map_smul]
    by_cases h : j = i
    · subst h; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero, smul_zero]

/-- Push forward a `TwistEnd` matrix along a DG algebra homomorphism `f : A → B`. -/
def twistEndMapHom {k : Type} [CommRing k] {A B : DifferentialGradedAlgebra.{0, 0} k}
    {ι : Type} [Fintype ι] [DecidableEq ι] (f : A.Hom B) (T : TwistCol.Data A ι) :
    (TwistEnd.dga T).Hom (TwistEnd.dga (twistColMap f T)) where
  toAlgebraHom := twistEndMapAlg f T
  map_grading m M hM j i := by
    change f.toAlgebraHom (TwistEnd.val T M j i) ∈ B.grading (m + T.deg i - T.deg j)
    exact f.map_grading _ _ (hM j i)
  map_d M := by
    let g := twistEndMapAlg f T
    have hM : ∀ u v, TwistEnd.val (twistColMap f T) (g M) u v = f.toAlgebraHom (TwistEnd.val T M u v) :=
      fun _ _ ↦ rfl
    refine TwistEnd.ext (twistColMap f T) fun j l ↦ ?_
    have hsign : ∀ a : A.A, f.toAlgebraHom (signTwist A a) = signTwist B (f.toAlgebraHom a) := by
      intro a
      induction a using DirectSum.Decomposition.inductionOn A.grading with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | homogeneous x =>
        rw [signTwist_of_mem A x.2, map_zsmul, signTwist_of_mem B (f.map_grading _ _ x.2)]
    change f.toAlgebraHom (TwistEnd.dFun T (M : TwistEnd.Mat T) j l) =
      TwistEnd.dFun (twistColMap f T) (g (M : TwistEnd.Mat T)) j l
    simp only [TwistEnd.dFun, map_sub, map_add, map_sum, map_mul, map_zsmul, f.map_d, hsign, hM]
    rfl

end BaseChange

section SuccData

variable (R : Type) [CommRing R] (withPin : Bool)

/-- Bundled closed degree-0 helper lemmas not already in `Localization.lean`. -/
lemma c0_g {withPin : Bool} : Closed0 (withPin := withPin) R 4 5 (ag R) := Closed0.ofLabel R .g rfl rfl rfl
lemma c0_aZ {withPin : Bool} (k : Fin 4) : Closed0 (withPin := withPin) R 5 6 (aZ R k) := Closed0.ofLabel R (.vz 1 k) rfl rfl rfl
lemma c0_aM {withPin : Bool} : Closed0 (withPin := withPin) R 1 4 (aM R) := Closed0.ofLabel R (.mn 0) rfl rfl rfl
lemma c0_aN {withPin : Bool} : Closed0 (withPin := withPin) R 1 4 (aN R) := Closed0.ofLabel R (.mn 1) rfl rfl rfl

/-- Shorthand for a vertex idempotent in `pathAlgebra R (P1V withPin)`. -/
abbrev eP1 {withPin : Bool} (v : Fin 8) : pathAlgebra R (P1V withPin) :=
  @vertexIdempotent R (P1V withPin) _ (instP1VQuiver withPin) (P1V.of withPin v)

lemma eP1_idem {withPin : Bool} (v : Fin 8) :
    eP1 (withPin := withPin) R v * eP1 R v = eP1 R v :=
  vertexIdempotent_mul_self (P1V.of withPin v)

lemma eP1_mem {withPin : Bool} (v : Fin 8) :
    eP1 (withPin := withPin) R v ∈ gradeBy R (p1DiagDeg (withPin := withPin)) 0 :=
  vertexIdempotent_mem_gradeBy_zero (p1DiagDeg (withPin := withPin)) (P1V.of withPin v)

lemma eP1_d {withPin : Bool} (v : Fin 8) :
    dP1 R (eP1 (withPin := withPin) R v) = 0 :=
  liftDerivation_vertexIdempotent R (p1DiagDeg (withPin := withPin)) (p1DiagBoundary R)
    (P1V.of withPin v)
/-- Internal differential matrix of `p1SuccData` over `p1Alg R withPin`. -/
def p1SuccDelta (j i : SuccIdx) : pathAlgebra R (P1V withPin) :=
  match j, i with
  | .p0x, .p0r => yP R
  | .p0y, .p0r => -xP R
  | .r0a k, .r0q => at_ R * aq0 R k.succ
  | .r0b k, .r0q => at_ R * aq1 R k.castSucc
  | .r0c k, .r0q => -(at_ R * aV R k.succ)
  | .r1a k, .r1q => at_ R * aq0 R k * yQ R
  | .r1b k, .r1q => at_ R * aq1 R k * xQ R
  | .r1c k, .r1q => -(at_ R * aV R k * yQ R)
  | .q1r, .q1x => yQ R
  | .q1r, .q1y => -xQ R
  | _, _ => 0

theorem p1SuccDelta_wt (j i : SuccIdx) (h : p1SuccDelta R withPin j i ≠ 0) :
    j.wt < i.wt := by
  unfold p1SuccDelta at h
  split at h
  all_goals first | exact (h rfl).elim | simp [SuccIdx.wt]

theorem p1SuccDelta_spec (j i : SuccIdx) :
    HasSpec R (P1V.of withPin j.base) (P1V.of withPin i.base) (i.deg - j.deg + 1)
      (p1SuccDelta R withPin j i) := by
  unfold p1SuccDelta
  split
  · exact (c0_yP R).spec
  · exact (c0_xP R).spec.neg
  · exact ((c0_t R).mul (c0_aq0 R _)).spec
  · exact ((c0_t R).mul (c0_aq1 R _)).spec
  · exact ((c0_t R).mul (c0_aV R _)).spec.neg
  · exact (((c0_t R).mul (c0_aq0 R _)).mul (c0_yQ R)).spec
  · exact (((c0_t R).mul (c0_aq1 R _)).mul (c0_xQ R)).spec
  · exact (((c0_t R).mul (c0_aV R _)).mul (c0_yQ R)).spec.neg
  · exact (c0_yQ R).spec
  · exact (c0_xQ R).spec.neg
  · exact HasSpec.zero R

theorem p1SuccDelta_closed (j i : SuccIdx) :
    dP1 R (p1SuccDelta R withPin j i) = 0 := by
  unfold p1SuccDelta
  split
  · exact (c0_yP R).closed
  · exact (c0_xP R).neg.closed
  · exact ((c0_t R).mul (c0_aq0 R _)).closed
  · exact ((c0_t R).mul (c0_aq1 R _)).closed
  · exact ((c0_t R).mul (c0_aV R _)).neg.closed
  · exact (((c0_t R).mul (c0_aq0 R _)).mul (c0_yQ R)).closed
  · exact (((c0_t R).mul (c0_aq1 R _)).mul (c0_xQ R)).closed
  · exact (((c0_t R).mul (c0_aV R _)).mul (c0_yQ R)).neg.closed
  · exact (c0_yQ R).closed
  · exact (c0_xQ R).neg.closed
  · exact map_zero _

theorem p1SuccDelta_mul_zero (j i l : SuccIdx) :
    p1SuccDelta R withPin j i * p1SuccDelta R withPin i l = 0 := by
  by_cases h1 : p1SuccDelta R withPin j i = 0
  · rw [h1, zero_mul]
  · by_cases h2 : p1SuccDelta R withPin i l = 0
    · rw [h2, mul_zero]
    · have := p1SuccDelta_wt R withPin j i h1
      have := p1SuccDelta_wt R withPin i l h2
      have := j.wt_le_one; have := i.wt_le_one; have := l.wt_le_one
      omega

/-- The 29-generator successor `TwistCol.Data` over `p1Alg R withPin`. -/
def p1SuccData : TwistCol.Data (p1Alg R withPin) SuccIdx where
  deg := SuccIdx.deg
  f i := eP1 R i.base
  f_mem i := eP1_mem R i.base
  f_idem i := eP1_idem R i.base
  f_d i := eP1_d R i.base
  δ := p1SuccDelta R withPin
  δ_mem j i := (p1SuccDelta_spec R withPin j i).deg
  δ_left j i := (p1SuccDelta_spec R withPin j i).left
  δ_right j i := (p1SuccDelta_spec R withPin j i).right
  mc j l := by
    change ∑ i, p1SuccDelta R withPin j i * p1SuccDelta R withPin i l +
      ((j.deg).negOnePow : ℤ) • dP1 R (p1SuccDelta R withPin j l) = 0
    simp [p1SuccDelta_mul_zero, p1SuccDelta_closed]

/-- The 29-generator successor `TwistCol.Data` over `p1LocU R withPin`. -/
abbrev p1SuccDataU : TwistCol.Data (p1LocU R withPin) SuccIdx :=
  twistColMap (p1LocUHom R withPin) (p1SuccData R withPin)

theorem p1SuccDataU_wt (j i : SuccIdx) (h : (p1SuccDataU R withPin).δ j i ≠ 0) :
    j.wt < i.wt :=
  p1SuccDelta_wt R withPin j i fun h0 ↦ h (by
    change (p1LocUHom R withPin).toAlgebraHom (p1SuccDelta R withPin j i) = 0
    rw [h0]; exact map_zero (p1LocUHom R withPin).toAlgebraHom)

end SuccData

/-! ## Section 3: `sSingle` matrix algebra and basic arrow images -/

section BasicArrows

variable (R : Type) [CommRing R] {withPin : Bool}

/-- Shorthand for an endomorphism matrix of `p1SuccData R withPin`. -/
abbrev SMat := TwistEnd.Mat (p1SuccData R withPin)

/-- Shorthand for a single-entry matrix `E_{a, b}(x)` cut by `e_{a.base}` and `e_{b.base}`. -/
abbrev sSingle (a b : SuccIdx) (x : pathAlgebra R (P1V withPin)) : SMat (withPin := withPin) R :=
  TwistEnd.single (p1SuccData R withPin) a b x

/-- Vertex idempotent `e_k` in `SMat` (sum of `E_{i, i}(e_{i.base})` over `i.vert = k`). -/
def sIdem (k : Fin 8) : SMat (withPin := withPin) R :=
  ∑ i : SuccIdx, if i.vert = k then sSingle R i i (eP1 R i.base) else 0

/-- View an entry of `SMat` as an element of `pathAlgebra R (P1V withPin)`. -/
abbrev sVal (M : SMat (withPin := withPin) R) (j i : SuccIdx) : pathAlgebra R (P1V withPin) :=
  TwistEnd.val (p1SuccData R withPin) M j i

lemma val_sSingle (a b j i : SuccIdx) (x : pathAlgebra R (P1V withPin)) :
    sVal R (sSingle R a b x) j i =
      if j = a ∧ i = b then eP1 R a.base * x * eP1 R b.base else 0 := rfl

lemma val_sSingle_spec {a b : SuccIdx} {d : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R (P1V.of withPin a.base) (P1V.of withPin b.base) d x) (j i : SuccIdx) :
    sVal R (sSingle R a b x) j i = if j = a ∧ i = b then x else 0 := by
  rw [val_sSingle, hx.left, hx.right]

lemma sSingle_mem {a b : SuccIdx} {m : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : x ∈ gradeBy R (p1DiagDeg (withPin := withPin)) (m + b.deg - a.deg)) :
    sSingle R a b x ∈ TwistEnd.gr (p1SuccData R withPin) m := by
  have hm := TwistEnd.single_mem (p1SuccData R withPin) a b hx
  have hd : m + b.deg - a.deg - b.deg + a.deg = m := by ring
  exact hd ▸ hm

lemma sVal_ext {M N : SMat (withPin := withPin) R} (h : ∀ j i, sVal R M j i = sVal R N j i) :
    M = N := TwistEnd.ext _ h

lemma sVal_add (M N : SMat (withPin := withPin) R) (j i : SuccIdx) :
    sVal R (M + N) j i = sVal R M j i + sVal R N j i := rfl

lemma sVal_neg (M : SMat (withPin := withPin) R) (j i : SuccIdx) :
    sVal R (-M) j i = -sVal R M j i := rfl

lemma sVal_zsmul (c : ℤ) (M : SMat (withPin := withPin) R) (j i : SuccIdx) :
    sVal R (c • M) j i = c • sVal R M j i := rfl

lemma sVal_sum {α : Type*} (s : Finset α) (g : α → SMat (withPin := withPin) R) (j i : SuccIdx) :
    sVal R (∑ a ∈ s, g a) j i = ∑ a ∈ s, sVal R (g a) j i :=
  TwistEnd.val_sum _ s g j i

lemma sVal_mul (M N : SMat (withPin := withPin) R) (j i : SuccIdx) :
    sVal R (M * N) j i = ∑ l, sVal R M j l * sVal R N l i := rfl

lemma sSingle_mul (a b a' b' : SuccIdx) (x y : pathAlgebra R (P1V withPin)) :
    sSingle R a b x * sSingle R a' b' y =
      if b = a' then sSingle R a b' (x * eP1 R b.base * y) else 0 := by
  refine sVal_ext R fun j i ↦ ?_
  rw [sVal_mul]
  rw [Finset.sum_eq_single b (fun l _ hl ↦ by
    rw [val_sSingle, ite_eq_right (fun ⟨_, h⟩ ↦ hl h), zero_mul]) (by simp)]
  rw [val_sSingle, val_sSingle]
  by_cases hbc : b = a'
  · subst hbc
    rw [ite_eq_left rfl, val_sSingle]
    by_cases hji : j = a ∧ i = b'
    · rcases hji with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, mul_assoc]
      have hid : eP1 (withPin := withPin) R b.base * (eP1 R b.base * (y * eP1 R i.base)) =
          eP1 R b.base * (y * eP1 R i.base) := by
        rw [← mul_assoc, eP1_idem]
      rw [hid]
    · rw [ite_eq_right hji]
      by_cases hja : j = a
      · have hib : i ≠ b' := fun h ↦ hji ⟨hja, h⟩
        simp only [hja, hib, true_and, and_false, ↓reduceIte, mul_zero]
      · simp only [hja, false_and, ↓reduceIte, zero_mul]
  · simp only [hbc, false_and, ↓reduceIte, mul_zero]; rfl

lemma sSingle_mul_spec {a b c d : SuccIdx} {dx : ℤ} {x y : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R (P1V.of withPin a.base) (P1V.of withPin b.base) dx x) :
    sSingle R a b x * sSingle R c d y = if b = c then sSingle R a d (x * y) else 0 := by
  rw [sSingle_mul, hx.right]

lemma val_sIdem (k : Fin 8) (j i : SuccIdx) :
    sVal R (sIdem (withPin := withPin) R k) j i =
      if j = i ∧ j.vert = k then eP1 R j.base else 0 := by
  unfold sIdem
  rw [sVal_sum]
  rw [Finset.sum_eq_single j (fun l _ hl ↦ by
    split_ifs
    · rw [val_sSingle, ite_eq_right (fun ⟨h, _⟩ ↦ hl h.symm)]
    · rfl) (by simp)]
  by_cases hv : j.vert = k
  · rw [ite_eq_left hv, val_sSingle]
    by_cases hji : j = i
    · subst hji; simp only [hv, and_self, ↓reduceIte, eP1_idem]
    · simp only [hji, Ne.symm hji, and_false, false_and, ↓reduceIte]
  · rw [ite_eq_right hv]
    change 0 = if j = i ∧ j.vert = k then eP1 R j.base else 0
    simp only [hv, and_false, ↓reduceIte]

lemma sIdem_mem (k : Fin 8) : sIdem (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) 0 :=
  fun j i ↦ by
    change sVal R (sIdem R k) j i ∈ _
    rw [val_sIdem]
    split_ifs with h
    · rcases h with ⟨rfl, _⟩
      have hd : (0 : ℤ) + j.deg - j.deg = 0 := by ring
      change eP1 R j.base ∈ gradeBy _ _ (0 + j.deg - j.deg)
      rw [hd]; exact eP1_mem R j.base
    · exact Submodule.zero_mem _

lemma sIdem_mul_sSingle_left (k : Fin 8) (a b : SuccIdx) (x : pathAlgebra R (P1V withPin)) :
    sIdem R k * sSingle R a b x = if a.vert = k then sSingle R a b x else 0 := by
  refine sVal_ext R fun j i ↦ ?_
  rw [sVal_mul,
    Finset.sum_eq_single a (fun l _ hl ↦ by rw [val_sSingle, ite_eq_right (fun ⟨h, _⟩ ↦ hl h), mul_zero]) (by simp),
    val_sIdem, val_sSingle]
  by_cases ha : a.vert = k
  · rw [ite_eq_left ha, val_sSingle]
    by_cases hja : j = a
    · subst hja; by_cases hib : i = b
      · subst hib; simp only [ha, and_self, ↓reduceIte, ← mul_assoc, eP1_idem]
      · simp only [hib, and_false, ↓reduceIte, mul_zero]
    · simp only [hja, false_and, ↓reduceIte, zero_mul]
  · rw [ite_eq_right ha]
    change _ = 0
    by_cases hja : j = a
    · subst hja; simp only [ha, and_false, ↓reduceIte, zero_mul]
    · simp only [hja, false_and, ↓reduceIte, zero_mul]

lemma sSingle_mul_sIdem_right (k : Fin 8) (a b : SuccIdx) (x : pathAlgebra R (P1V withPin)) :
    sSingle R a b x * sIdem R k = if b.vert = k then sSingle R a b x else 0 := by
  refine sVal_ext R fun j i ↦ ?_
  rw [sVal_mul,
    Finset.sum_eq_single b (fun l _ hl ↦ by rw [val_sSingle, ite_eq_right (fun ⟨_, h⟩ ↦ hl h), zero_mul]) (by simp),
    val_sIdem, val_sSingle]
  by_cases hb : b.vert = k
  · rw [ite_eq_left hb, val_sSingle]
    by_cases hja : j = a
    · subst hja; by_cases hbi : b = i
      · subst hbi; simp only [hb, and_self, ↓reduceIte, mul_assoc, eP1_idem]
      · simp only [hbi, Ne.symm hbi, and_false, false_and, ↓reduceIte, mul_zero]
    · simp only [hja, false_and, ↓reduceIte, zero_mul]
  · rw [ite_eq_right hb]
    change _ = 0
    simp only [hb, and_false, ↓reduceIte, mul_zero]

/-- `d(E_{a, b}(x))` for `x` homogeneous of degree `q` (so `E_{a, b}(x)` has degree `q - b.deg + a.deg`). -/
lemma dLin_sSingle {a b : SuccIdx} {q : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R (P1V.of withPin a.base) (P1V.of withPin b.base) q x) :
    TwistEnd.dLin (p1SuccData R withPin) (sSingle R a b x) =
      (∑ j : SuccIdx, sSingle R j b (p1SuccDelta R withPin j a * x))
      + (a.deg.negOnePow : ℤ) • sSingle R a b (dP1 R x)
      - ((q - b.deg + a.deg).negOnePow : ℤ) • (∑ l : SuccIdx, sSingle R a l (x * p1SuccDelta R withPin b l)) := by
  have hm := TwistEnd.single_mem (p1SuccData R withPin) a b hx.deg
  have hdxL : eP1 R a.base * dP1 R x = dP1 R x := by
    have := dP1_mul R (eP1_mem R a.base) (y := x)
    rw [hx.left, eP1_d, zero_mul, zero_add, Int.negOnePow_zero, one_smul] at this
    exact this.symm
  have hdxR : dP1 R x * eP1 R b.base = dP1 R x := by
    have := dP1_mul R hx.deg (y := eP1 R b.base)
    rw [hx.right, eP1_d, mul_zero, smul_zero, add_zero] at this
    exact this.symm
  refine sVal_ext R fun j l ↦ ?_
  have hd_eq : sVal R (TwistEnd.dLin (p1SuccData R withPin) (sSingle R a b x)) j l =
      ∑ i, p1SuccDelta R withPin j i * sVal R (sSingle R a b x) i l +
        (j.deg.negOnePow : ℤ) • dP1 R (sVal R (sSingle R a b x) j l) -
        ((q - b.deg + a.deg).negOnePow : ℤ) • ∑ i, sVal R (sSingle R a b x) j i * p1SuccDelta R withPin i l :=
    TwistEnd.val_dLin_homog _ hm j l
  rw [hd_eq]
  change _ = sVal R (∑ r : SuccIdx, sSingle R r b (p1SuccDelta R withPin r a * x)) j l +
      sVal R ((a.deg.negOnePow : ℤ) • sSingle R a b (dP1 R x)) j l -
      sVal R (((q - b.deg + a.deg).negOnePow : ℤ) • ∑ r : SuccIdx, sSingle R a r (x * p1SuccDelta R withPin b r)) j l
  have h1 : ∑ i, p1SuccDelta R withPin j i * sVal R (sSingle R a b x) i l =
      sVal R (∑ r : SuccIdx, sSingle R r b (p1SuccDelta R withPin r a * x)) j l := by
    rw [sVal_sum,
      Finset.sum_eq_single a (fun i _ hi ↦ by rw [val_sSingle, ite_eq_right (fun ⟨h, _⟩ ↦ hi h), mul_zero]) (by simp),
      Finset.sum_eq_single j (fun r _ hr ↦ by rw [val_sSingle, ite_eq_right (fun ⟨h, _⟩ ↦ hr h.symm)]) (by simp),
      val_sSingle_spec R hx, val_sSingle]
    by_cases hlb : l = b
    · subst hlb; simp only [and_self, ↓reduceIte, ← mul_assoc, (p1SuccDelta_spec R withPin j a).left]
      rw [mul_assoc, hx.right]
    · simp only [hlb, and_false, ↓reduceIte, mul_zero]
  have h2 : (j.deg.negOnePow : ℤ) • dP1 R (sVal R (sSingle R a b x) j l) =
      sVal R ((a.deg.negOnePow : ℤ) • sSingle R a b (dP1 R x)) j l := by
    rw [sVal_zsmul, val_sSingle_spec R hx, val_sSingle, hdxL, hdxR]
    by_cases hjl : j = a ∧ l = b
    · rcases hjl with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
    · rw [ite_eq_right hjl, map_zero, smul_zero, ite_eq_right hjl, smul_zero]
  have h3 : ∑ i, sVal R (sSingle R a b x) j i * p1SuccDelta R withPin i l =
      sVal R (∑ r : SuccIdx, sSingle R a r (x * p1SuccDelta R withPin b r)) j l := by
    rw [sVal_sum,
      Finset.sum_eq_single b (fun i _ hi ↦ by rw [val_sSingle, ite_eq_right (fun ⟨_, h⟩ ↦ hi h), zero_mul]) (by simp),
      Finset.sum_eq_single l (fun r _ hr ↦ by rw [val_sSingle, ite_eq_right (fun ⟨_, h⟩ ↦ hr h.symm)]) (by simp),
      val_sSingle_spec R hx, val_sSingle]
    by_cases hja : j = a
    · subst hja; simp only [and_self, ↓reduceIte, ← mul_assoc, hx.left]
      rw [mul_assoc, (p1SuccDelta_spec R withPin b l).right]
    · simp only [hja, false_and, ↓reduceIte, zero_mul]
  rw [h1, h2, h3]; rfl

lemma sSingle_zero (a b : SuccIdx) : sSingle (withPin := withPin) R a b 0 = 0 :=
  sVal_ext R fun j i ↦ by rw [val_sSingle, mul_zero, zero_mul, ite_self]; rfl

lemma sSingle_add (a b : SuccIdx) (x y : pathAlgebra R (P1V withPin)) :
    sSingle R a b (x + y) = sSingle R a b x + sSingle R a b y :=
  sVal_ext R fun j i ↦ by
    rw [sVal_add, val_sSingle, val_sSingle, val_sSingle]
    split_ifs
    · rw [mul_add, add_mul]
    · rw [add_zero]

lemma sSingle_neg (a b : SuccIdx) (x : pathAlgebra R (P1V withPin)) :
    sSingle R a b (-x) = -sSingle R a b x :=
  sVal_ext R fun j i ↦ by
    rw [sVal_neg, val_sSingle, val_sSingle]
    split_ifs
    · rw [mul_neg, neg_mul]
    · rw [neg_zero]

lemma sSingle_sub (a b : SuccIdx) (x y : pathAlgebra R (P1V withPin)) :
    sSingle R a b (x - y) = sSingle R a b x - sSingle R a b y := by
  rw [sub_eq_add_neg, sSingle_add, sSingle_neg, sub_eq_add_neg]

/-! ### Explicit `sSingle`-based arrow definitions -/

def succXP : SMat (withPin := withPin) R := sSingle R .p0x .p1 (eP1 R 0)
def succYP : SMat (withPin := withPin) R := sSingle R .p0y .p1 (eP1 R 0)
def succXQ : SMat (withPin := withPin) R := sSingle R .q0 .q1x (eP1 R 7)
def succYQ : SMat (withPin := withPin) R := sSingle R .q0 .q1y (eP1 R 7)

def succXR : SMat (withPin := withPin) R :=
  (∑ k : Fin 2, sSingle R (.r0a k) (.r1a k.castSucc) (eP1 R 4)) +
  (∑ k : Fin 2, sSingle R (.r0b k) (.r1b k.castSucc) (eP1 R 4)) +
  (∑ k : Fin 3, sSingle R (.r0c k) (.r1c k.castSucc) (eP1 R 4)) +
  sSingle R .r0q .r1q (xQ R) +
  (∑ k : Fin 2, sSingle R (.r0a k) .r1q (at_ R * aq0R R k)) +
  (∑ k : Fin 3, sSingle R (.r0c k) .r1q (-(at_ R * aVR R k)))

def succYR : SMat (withPin := withPin) R :=
  (∑ k : Fin 2, sSingle R (.r0a k) (.r1a k.succ) (eP1 R 4)) +
  (∑ k : Fin 2, sSingle R (.r0b k) (.r1b k.succ) (eP1 R 4)) +
  (∑ k : Fin 3, sSingle R (.r0c k) (.r1c k.succ) (eP1 R 4)) +
  sSingle R .r0q .r1q (yQ R) +
  (∑ k : Fin 2, sSingle R (.r0b k) .r1q (-(at_ R * aq1R R k)))

def succT : SMat (withPin := withPin) R := sSingle R .e .h (at_ R)
def succG : SMat (withPin := withPin) R := sSingle R .e .h (ag R)
def succA (k : Fin 3) : SMat (withPin := withPin) R := sSingle R (.r1a k) .e (eP1 R 4)
def succB (k : Fin 3) : SMat (withPin := withPin) R := sSingle R (.r1b k) .e (eP1 R 4)
def succC (k : Fin 4) : SMat (withPin := withPin) R := sSingle R (.r1c k) .e (eP1 R 4)

def succQ0 (k : Fin 3) : SMat (withPin := withPin) R := sSingle R .h .q0 (aq0 R k * yQ R)
def succQ0R (k : Fin 2) : SMat (withPin := withPin) R :=
  sSingle R .h .q1r (-aq0 R k.succ) + sSingle R .h .q1y (aq0R R k)
def succQ1 (k : Fin 3) : SMat (withPin := withPin) R := sSingle R .h .q0 (aq1 R k * xQ R)
def succQ1R (k : Fin 2) : SMat (withPin := withPin) R :=
  sSingle R .h .q1r (-aq1 R k.castSucc) + sSingle R .h .q1x (aq1R R k)
def succV (k : Fin 4) : SMat (withPin := withPin) R := sSingle R .h .q0 (aV R k * yQ R)
def succVR (k : Fin 3) : SMat (withPin := withPin) R :=
  sSingle R .h .q1r (-aV R k.succ) + sSingle R .h .q1y (aVR R k)
def succZ (k : Fin 4) : SMat (withPin := withPin) R := sSingle R .h .q0 (aZ R k * xQ R)
def succZR (k : Fin 3) : SMat (withPin := withPin) R :=
  sSingle R .h .q1r (-aZ R k.castSucc) + sSingle R .h .q1x (aZR R k)

def succM : SMat (withPin := withPin) R := sSingle R .p1 .e (xP R * aM R)
def succMR : Bool → SMat (withPin := withPin) R
  | false => sSingle R .p0x .e (aMR R false) + sSingle R .p0r .e (-aM R)
  | true => sSingle R .p0x .e (aMR R true)
def succN : SMat (withPin := withPin) R := sSingle R .p1 .e (yP R * aN R)
def succNR : Bool → SMat (withPin := withPin) R
  | false => sSingle R .p0y .e (aNR R false)
  | true => sSingle R .p0y .e (aNR R true) + sSingle R .p0r .e (aN R)

def succRel2 : SMat (withPin := withPin) R := sSingle R .r1q .q0 (eP1 R 7)
def succRel2S : SMat (withPin := withPin) R := sSingle R .r0q .q1r (-eP1 R 6)

end BasicArrows

end IntegralARC.ProjectiveLine