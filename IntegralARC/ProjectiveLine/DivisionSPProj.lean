/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.DivisionSPVert

/-! # Projection-bimodule bridge `SPProjBimMap → P1IdBimMap` for `Succ ∘ Pred`

Over an arbitrary commutative ring `R : Type`, constructs the explicit 8-vertex projection
`spPiRaw : Fin 8 → SPIdx → (vAlg R).A` (matching `spPi2` on `R₀`, `spPi3` on `R₁`, `-e_0, xP, yP`
on `P₀`, `-e_7` on `Q₁`, and `+e_v` on `P₁, E, H, Q₀`), defines the `P_Δ`-compatible projection
structure `SPProjBimMap` assigning an explicit arrow homotopy `α l : SPIdx → (vAlg R).A` (zero
for `g.vert ≠ l.src`, degree `l.deg - 1 + g.deg`) to every `l : P1Label`, and proves the bridge
theorem `exists_spIdBimMap_of_proj`:

Given any `SPProjBimMap`, builds the strict `P1IdBimMap` `BSP` (with `BSP.ηVert = ηVertSP`, hence
all 8 vertex cones acyclic via `spVertexCone_acyclic_of_idBimMap`) used in
`Crossing.predecessor_successor`.

Because `SPProjBimMap` eliminates `spSec2`, `spSec3`, `spHom2`, and `spHom3` completely, verifying
the arrow homotopies for `Succ ∘ Pred` reduces to pure explicit identities in `vAlg R`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open MulOpposite TauCeti TauCeti.PathAlgebra
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA IntegralARC.Kernel
  IntegralARC.Kernel.TwistCol IntegralARC.Kernel.Env IntegralARC.Crossing
  IntegralARC.PuncturedSquare
open scoped TensorProduct GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) dspAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) dspModModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

/-! ## Section 1: Pure tensors in `Aᵒᵖ ⊗ V` and generic lifting across a QI -/

section Helpers

variable {R : Type} [CommRing R]

private lemma dsp_np_add_smul {M : Type*} [AddCommGroup M] (a b : ℤ) (x : M) :
    (a.negOnePow : ℤ) • (b.negOnePow : ℤ) • x = ((a + b).negOnePow : ℤ) • x := by
  rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]

private lemma dsp_np_congr_smul {M : Type*} [AddCommGroup M] {a b : ℤ} (h : Even (a - b)) (x : M) :
    (a.negOnePow : ℤ) • x = (b.negOnePow : ℤ) • x := by
  rw [show a = (a - b) + b by ring, Int.negOnePow_add, Int.negOnePow_even _ h,
    Units.val_mul, Units.val_one, one_mul]

private lemma dsp_np_sq_smul {M : Type*} [AddCommGroup M] (a : ℤ) (x : M) :
    (a.negOnePow : ℤ) • (a.negOnePow : ℤ) • x = x := by
  rw [dsp_np_add_smul, Int.negOnePow_even _ ⟨a, rfl⟩, Units.val_one, one_zsmul]

private lemma dsp_np_odd_add_zero {M : Type*} [AddCommGroup M] {a b : ℤ} (h : Even (a - b - 1)) (x : M) :
    (a.negOnePow : ℤ) • x + (b.negOnePow : ℤ) • x = 0 := by
  rw [dsp_np_congr_smul (b := b + 1) (by simpa [sub_sub] using h) x, Int.negOnePow_add,
    Int.negOnePow_one, mul_neg_one, Units.val_neg, neg_zsmul, neg_add_cancel]

private abbrev p1A (R : Type) [CommRing R] : DifferentialGradedAlgebra.{0, 0} R :=
  p1Alg R true

private abbrev p1Env (R : Type) [CommRing R] : DifferentialGradedAlgebra.{0, 0} R :=
  Env.E (p1PinFD R).toDGA

private abbrev p1AV (R : Type) [CommRing R] : DifferentialGradedAlgebra.{0, 0} R :=
  tensorAlgebra (p1Alg R true) (vAlg R)

private def tptL (R : Type) [CommRing R] :
    (p1Alg R true).A →ₗ[R] (vAlg R).A →ₗ[R] (p1AV R).A :=
  ((TensorProduct.mk R (oppAlgebra (p1Alg R true)).A (vAlg R).A).compl₁₂
    (Env.lo (p1Alg R true)).toLinearMap LinearMap.id).compr₂
    (GradedTensorProduct.of R (oppAlgebra (p1Alg R true)).grading (vAlg R).grading).toLinearMap

private def tpt (r : (p1Alg R true).A) (v : (vAlg R).A) : (p1AV R).A :=
  tptL R r v

private lemma tpt_def (r : (p1Alg R true).A) (v : (vAlg R).A) :
    tpt r v = (Env.lo (p1Alg R true) r ᵍ⊗ₜ[R] v :
      (oppAlgebra (p1Alg R true)).grading ᵍ⊗[R] (vAlg R).grading) := rfl

private lemma tpt_zero_left (v : (vAlg R).A) : tpt (0 : (p1Alg R true).A) v = 0 := by
  simp only [tpt, map_zero, LinearMap.zero_apply]

private lemma tpt_zero_right (r : (p1Alg R true).A) : tpt r (0 : (vAlg R).A) = 0 := by
  simp only [tpt, map_zero]

private lemma op_sum {M : Type*} [AddCommMonoid M] {ι : Type*} (s : Finset ι) (f : ι → M) :
    op (∑ i ∈ s, f i) = ∑ i ∈ s, op (f i) := map_sum (MulOpposite.opAddEquiv (α := M)) f s

private lemma op_zsmul {M : Type*} [AddCommGroup M] (n : ℤ) (x : M) :
    op (n • x) = n • op x := map_zsmul (MulOpposite.opAddEquiv (α := M)) n x

private lemma zero_rsmul {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (x : M.M) :
    HSMul.hSMul (β := M.M) (0 : A.Aᵐᵒᵖ) x = 0 := by
  letI := M.rmodule; exact zero_smul A.Aᵐᵒᵖ x

private lemma tc_ent_sub {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data A ι) (x y : (TwistCol.module T).M) :
    TwistCol.ent T (x - y) = TwistCol.ent T x - TwistCol.ent T y := rfl

private lemma tc_gen_mem {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data A ι) (i : ι) :
    TwistCol.gen T i ∈ (TwistCol.module T).grading (T.deg i) := by
  intro j; change TwistCol.ent T (TwistCol.gen T i) j ∈ A.grading (T.deg i - T.deg j)
  rw [TwistCol.ent_gen, Pi.single_apply]; split_ifs with h
  · subst h; rw [sub_self]; exact T.f_mem j
  · exact Submodule.zero_mem _

private lemma tpt_add_left (r₁ r₂ : (p1Alg R true).A) (v : (vAlg R).A) :
    tpt (r₁ + r₂) v = tpt r₁ v + tpt r₂ v := by
  simp only [tpt, map_add, LinearMap.add_apply]

private lemma tpt_add_right (r : (p1Alg R true).A) (v₁ v₂ : (vAlg R).A) :
    tpt r (v₁ + v₂) = tpt r v₁ + tpt r v₂ := by
  simp only [tpt, map_add]

private lemma tpt_neg_left (r : (p1Alg R true).A) (v : (vAlg R).A) :
    tpt (-r) v = -tpt r v := by
  simp only [tpt, map_neg, LinearMap.neg_apply]

private lemma tpt_neg_right (r : (p1Alg R true).A) (v : (vAlg R).A) :
    tpt r (-v) = -tpt r v := by
  simp only [tpt, map_neg]

private lemma tpt_sub_left (r₁ r₂ : (p1Alg R true).A) (v : (vAlg R).A) :
    tpt (r₁ - r₂) v = tpt r₁ v - tpt r₂ v := by
  simp only [tpt, map_sub, LinearMap.sub_apply]

private lemma tpt_sub_right (r : (p1Alg R true).A) (v₁ v₂ : (vAlg R).A) :
    tpt r (v₁ - v₂) = tpt r v₁ - tpt r v₂ := by
  simp only [tpt, map_sub]

private lemma tpt_smul_left (c : R) (r : (p1Alg R true).A) (v : (vAlg R).A) :
    tpt (c • r) v = c • tpt r v := by
  simp only [tpt, map_smul, LinearMap.smul_apply]

private lemma tpt_smul_right (c : R) (r : (p1Alg R true).A) (v : (vAlg R).A) :
    tpt r (c • v) = c • tpt r v := by
  simp only [tpt, map_smul]

private lemma tpt_zsmul_left (c : ℤ) (r : (p1Alg R true).A) (v : (vAlg R).A) :
    tpt (c • r) v = c • tpt r v := by
  simp only [tpt, map_zsmul, LinearMap.smul_apply]

private lemma tpt_zsmul_right (c : ℤ) (r : (p1Alg R true).A) (v : (vAlg R).A) :
    tpt r (c • v) = c • tpt r v := by
  simp only [tpt, map_zsmul]

private lemma tpt_sum_left {ι : Type*} (s : Finset ι) (r : ι → (p1Alg R true).A) (v : (vAlg R).A) :
    tpt (∑ i ∈ s, r i) v = ∑ i ∈ s, tpt (r i) v := by
  simp only [tpt, map_sum, LinearMap.sum_apply]

private lemma tpt_sum_right {ι : Type*} (s : Finset ι) (r : (p1Alg R true).A) (v : ι → (vAlg R).A) :
    tpt r (∑ i ∈ s, v i) = ∑ i ∈ s, tpt r (v i) := by
  simp only [tpt, map_sum]

private lemma tpt_mem {p q : ℤ} {r : (p1Alg R true).A} {v : (vAlg R).A}
    (hr : r ∈ (p1Alg R true).grading p) (hv : v ∈ (vAlg R).grading q) :
    tpt r v ∈ (p1AV R).grading (p + q) :=
  tmul_mem_grading (oppAlgebra (p1Alg R true)) (vAlg R) p q (Env.lo (p1Alg R true) r) v
    (Env.lo_mem (p1Alg R true) hr) hv

private lemma tpt_mul {p q p' q' : ℤ} {r r' : (p1Alg R true).A} {v v' : (vAlg R).A}
    (hr : r ∈ (p1Alg R true).grading p) (hv : v ∈ (vAlg R).grading q)
    (hr' : r' ∈ (p1Alg R true).grading p') (hv' : v' ∈ (vAlg R).grading q') :
    tpt r v * tpt r' v' = ((q * p' + p * p').negOnePow : ℤ) • tpt (r' * r) (v * v') := by
  have h := tmul_mul (oppAlgebra (p1Alg R true)) (vAlg R) p q p' q'
    ⟨Env.lo (p1Alg R true) r, Env.lo_mem (p1Alg R true) hr⟩ ⟨v, hv⟩
    ⟨Env.lo (p1Alg R true) r', Env.lo_mem (p1Alg R true) hr'⟩ ⟨v', hv'⟩
  change tpt r v * tpt r' v' = (q * p').negOnePow •
    ((Env.lo (p1Alg R true) r * Env.lo (p1Alg R true) r') ᵍ⊗ₜ[R] (v * v') :
      (oppAlgebra (p1Alg R true)).grading ᵍ⊗[R] (vAlg R).grading) at h
  rw [h, Env.lo_mul (p1Alg R true) hr hr', units_smul_tmul_left, smul_smul, Int.negOnePow_add]
  rfl

private lemma tpt_mul_of_left_zero {q p' q' : ℤ} {r r' : (p1Alg R true).A} {v v' : (vAlg R).A}
    (hr : r ∈ (p1Alg R true).grading 0) (hv : v ∈ (vAlg R).grading q)
    (hr' : r' ∈ (p1Alg R true).grading p') (hv' : v' ∈ (vAlg R).grading q') :
    tpt r v * tpt r' v' = ((q * p').negOnePow : ℤ) • tpt (r' * r) (v * v') := by
  rw [tpt_mul hr hv hr' hv', zero_mul, add_zero]

private lemma tpt_mul_of_zero {e : (p1Alg R true).A} {f : (vAlg R).A}
    (he : e ∈ (p1Alg R true).grading 0) (hf : f ∈ (vAlg R).grading 0)
    (r : (p1Alg R true).A) (v : (vAlg R).A) :
    tpt e f * tpt r v = tpt (r * e) (f * v) := by
  induction r using DirectSum.Decomposition.inductionOn (p1Alg R true).grading with
  | zero => rw [tpt_zero_left, mul_zero, zero_mul, tpt_zero_left]
  | add r₁ r₂ h₁ h₂ => rw [tpt_add_left, mul_add, h₁, h₂, add_mul, tpt_add_left]
  | @homogeneous p' r =>
  induction v using DirectSum.Decomposition.inductionOn (vAlg R).grading with
  | zero => rw [tpt_zero_right, mul_zero, mul_zero, tpt_zero_right]
  | add v₁ v₂ h₁ h₂ => rw [tpt_add_right, mul_add, h₁, h₂, mul_add, tpt_add_right]
  | @homogeneous q' v =>
  rw [tpt_mul he hf r.2 v.2]; simp

private lemma tpt_mul_tpt_one (r : (p1Alg R true).A) (v v' : (vAlg R).A) :
    tpt r v * tpt 1 v' = tpt r (v * v') := by
  induction r using DirectSum.Decomposition.inductionOn (p1Alg R true).grading with
  | zero => rw [tpt_zero_left, zero_mul, tpt_zero_left]
  | add r₁ r₂ h₁ h₂ => rw [tpt_add_left, add_mul, h₁, h₂, tpt_add_left]
  | @homogeneous p r =>
  induction v using DirectSum.Decomposition.inductionOn (vAlg R).grading with
  | zero => rw [tpt_zero_right, zero_mul, zero_mul, tpt_zero_right]
  | add v₁ v₂ h₁ h₂ => rw [tpt_add_right, add_mul, h₁, h₂, add_mul, tpt_add_right]
  | @homogeneous q v =>
  induction v' using DirectSum.Decomposition.inductionOn (vAlg R).grading with
  | zero => rw [tpt_zero_right, mul_zero, mul_zero, tpt_zero_right]
  | add w₁ w₂ h₁ h₂ => rw [tpt_add_right, mul_add, h₁, h₂, mul_add, tpt_add_right]
  | @homogeneous q' w =>
  rw [tpt_mul r.2 v.2 (SetLike.one_mem_graded _) w.2]; simp

private lemma tpt_d {p : ℤ} {r : (p1Alg R true).A} (hr : r ∈ (p1Alg R true).grading p)
    (v : (vAlg R).A) :
    (p1AV R).d (tpt r v) = tpt ((p1Alg R true).d r) v + (p.negOnePow : ℤ) • tpt r ((vAlg R).d v) := by
  have h := tensorProductDifferential_tmul (oppAlgebra (p1Alg R true)) (vAlg R) p
    ⟨Env.lo (p1Alg R true) r, Env.lo_mem (p1Alg R true) hr⟩ v
  rw [tpt_def, tpt_def, tpt_def, ← Env.lo_d]; exact h

private lemma tpt_d_of_left_zero {r : (p1Alg R true).A}
    (hr : r ∈ (p1Alg R true).grading 0) (hdr : (p1Alg R true).d r = 0) (v : (vAlg R).A) :
    (p1AV R).d (tpt r v) = tpt r ((vAlg R).d v) := by
  rw [tpt_d hr v, hdr, tpt_zero_left, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul]

private def liftAV {W : Type} [AddCommGroup W] [Module R W]
    (β : (p1Alg R true).A →ₗ[R] (vAlg R).A →ₗ[R] W) : (p1AV R).A →ₗ[R] W :=
  (TensorProduct.lift (β.compl₁₂ (opposite R (p1Alg R true)).equiv.toLinearMap LinearMap.id)) ∘ₗ
    (GradedTensorProduct.of R (oppAlgebra (p1Alg R true)).grading (vAlg R).grading).symm.toLinearMap

private lemma liftAV_tpt {W : Type} [AddCommGroup W] [Module R W]
    (β : (p1Alg R true).A →ₗ[R] (vAlg R).A →ₗ[R] W) (r : (p1Alg R true).A) (v : (vAlg R).A) :
    liftAV β (tpt r v) = β r v := by
  change (TensorProduct.lift _)
    ((GradedTensorProduct.of R (oppAlgebra (p1Alg R true)).grading (vAlg R).grading).symm
      ((GradedTensorProduct.of R (oppAlgebra (p1Alg R true)).grading (vAlg R).grading)
        (Env.lo (p1Alg R true) r ⊗ₜ[R] v))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul]
  exact congrArg (β · v) (Env.equiv_lo (p1Alg R true) r)

private lemma induction_tpt {P : (p1AV R).A → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (htpt : ∀ (p q : ℤ) (r : (p1Alg R true).A) (v : (vAlg R).A),
      r ∈ (p1Alg R true).grading p → v ∈ (vAlg R).grading q → P (tpt r v))
    (x : (p1AV R).A) : P x := by
  obtain ⟨z, rfl⟩ := (GradedTensorProduct.of R (oppAlgebra (p1Alg R true)).grading (vAlg R).grading).surjective x
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  | tmul a v =>
    obtain ⟨r, rfl⟩ := (Env.lo (p1Alg R true)).surjective a
    induction r using DirectSum.Decomposition.inductionOn (p1Alg R true).grading with
    | zero => rw [map_zero, TensorProduct.zero_tmul, map_zero]; exact h0
    | add r₁ r₂ h₁ h₂ =>
      rw [map_add, TensorProduct.add_tmul, map_add]; exact hadd _ _ h₁ h₂
    | @homogeneous p r =>
    induction v using DirectSum.Decomposition.inductionOn (vAlg R).grading with
    | zero => rw [TensorProduct.tmul_zero, map_zero]; exact h0
    | add v₁ v₂ h₁ h₂ =>
      rw [TensorProduct.tmul_add, map_add]; exact hadd _ _ h₁ h₂
    | @homogeneous q v => exact htpt p q r.1 v.1 r.2 v.2

private lemma eP1_d_true (v : Fin 8) :
    (p1Alg R true).d (eP1 (withPin := true) R v) = 0 :=
  eP1_d (R := R) (withPin := true) v

private lemma p1EnvPush_pt (r s : (p1Alg R true).A) :
    (p1EnvPush (p1LocVHom R true)).toAlgebraHom (Env.pt (p1PinFD R).toDGA r s) =
      tpt r (p1V R s) := by
  rw [p1EnvPush, Env.pt_def, DifferentialGradedAlgebra.tensorHomPair_tmul]
  exact congrArg (· ᵍ⊗ₜ[R] p1V R s) rfl

private lemma p1ArrowElem_eq_pA (l : P1Label) (hl : l.isPin = false) :
    p1ArrowElem R l = pA R l hl := by
  unfold p1ArrowElem pA; rfl

private lemma p1ArrowElem_mem (l : P1Label) :
    p1ArrowElem R l ∈ (p1Alg R true).grading l.deg := by
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
  exact ofArrow_mem_gradeBy (p1DiagDeg (withPin := true)) ⟨l, Or.inl rfl, rfl, rfl⟩

private lemma p1ArrowElem_left (l : P1Label) :
    (show (p1Alg R true).A from eP1 (withPin := true) R l.tgt) * p1ArrowElem R l = p1ArrowElem R l := by
  have hs : HasSpec (R := R) (withPin := true) l.tgt l.src l.deg (p1ArrowElem R l) := by
    by_cases h : l.isPin = false
    · exact HasSpec.ofLabel (R := R) (withPin := true) l h
    · cases l <;> first | exact absurd rfl h | exact hs_aEta R
  exact hs.left

private lemma p1ArrowElem_right (l : P1Label) :
    p1ArrowElem R l * (show (p1Alg R true).A from eP1 (withPin := true) R l.src) = p1ArrowElem R l := by
  have hs : HasSpec (R := R) (withPin := true) l.tgt l.src l.deg (p1ArrowElem R l) := by
    by_cases h : l.isPin = false
    · exact HasSpec.ofLabel (R := R) (withPin := true) l h
    · cases l <;> first | exact absurd rfl h | exact hs_aEta R
  exact hs.right

private lemma regPhi_act_tpt {p m : ℤ} {r : (p1Alg R true).A} {x v : (vAlg R).A}
    (hr : r ∈ (p1Alg R true).grading p) (hv : v ∈ (vAlg R).grading m) :
    HSMul.hSMul (β := (toTensorModule (p1Alg R true) (vAlg R) (regular (p1LocVHom R true))).M)
      (op (tpt r x)) ((regToTensorEquiv (vAlg R)).symm v) =
      (regToTensorEquiv (vAlg R)).symm (((p * m).negOnePow : ℤ) • (p1V R r * v * x)) := by
  let reg := toTensorModule (p1Alg R true) (vAlg R) (regular (p1LocVHom R true))
  change reg.rmodule.smul (op (tpt r x)) ((regToTensorEquiv (vAlg R)).symm v) = _
  have hsplit : tpt r x =
      (tensorInclLeft (oppAlgebra (p1Alg R true)) (vAlg R)).toAlgebraHom (Env.lo (p1Alg R true) r) *
        (tensorInclRight (oppAlgebra (p1Alg R true)) (vAlg R)).toAlgebraHom x := by
    rw [show (tensorInclLeft (oppAlgebra (p1Alg R true)) (vAlg R)).toAlgebraHom (Env.lo (p1Alg R true) r) =
          GradedTensorProduct.includeLeft (oppAlgebra (p1Alg R true)).grading (vAlg R).grading (Env.lo (p1Alg R true) r) from rfl,
      show (tensorInclRight (oppAlgebra (p1Alg R true)) (vAlg R)).toAlgebraHom x =
          GradedTensorProduct.includeRight (oppAlgebra (p1Alg R true)).grading (vAlg R).grading x from rfl,
      GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
    exact ((GradedTensorProduct.tmul_zero_coe_mul_coe_tmul (oppAlgebra (p1Alg R true)).grading (vAlg R).grading
      (Env.lo (p1Alg R true) r) ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ x).trans
      (by rw [mul_one, one_mul]; exact (tpt_def r x).symm)).symm
  rw [hsplit, MulOpposite.op_mul,
    show reg.rmodule.smul (_ * _) _ = reg.rmodule.smul _ (reg.rmodule.smul _ _) from
      reg.rmodule.mul_smul _ _ _]
  have hL : reg.rmodule.smul
      (op ((tensorInclLeft (oppAlgebra (p1Alg R true)) (vAlg R)).toAlgebraHom (Env.lo (p1Alg R true) r)))
      v = ((p * m).negOnePow : ℤ) • (p1V R r * v) := by
    change tensorActionApply (p1Alg R true) (vAlg R) (regular (p1LocVHom R true))
      (GradedTensorProduct.includeLeft (oppAlgebra (p1Alg R true)).grading (vAlg R).grading
        (Env.lo (p1Alg R true) r)) v = _
    rw [tensorActionApply_includeLeft (p1Alg R true) (vAlg R) (regular (p1LocVHom R true))
      ⟨Env.lo (p1Alg R true) r, Env.lo_mem (p1Alg R true) hr⟩ ⟨v, hv⟩, Env.equiv_lo, Units.smul_def,
      leftActionTotal_apply (p1Alg R true) (vAlg R) _ _ p ⟨r, hr⟩]
    congr 1
    exact (totalizeCochain_apply_of_eq (vAlg R) (regular (p1LocVHom R true)).rightModule p m (m + p) rfl _ ⟨v, hv⟩)
  change reg.rmodule.smul _ (reg.rmodule.smul _ v) = _
  rw [hL]
  change tensorActionApply (p1Alg R true) (vAlg R) (regular (p1LocVHom R true))
    (GradedTensorProduct.includeRight (oppAlgebra (p1Alg R true)).grading (vAlg R).grading x) _ = _
  rw [tensorActionApply_includeRight]
  change ((p * m).negOnePow : ℤ) • (p1V R r * v) * x = ((p * m).negOnePow : ℤ) • (p1V R r * v * x)
  exact smul_mul_assoc _ _ _

private lemma dgm_lift_of_qi {A : DifferentialGradedAlgebra.{0, 0} R}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (g : X ⟶ Y)
    (hsurj : ∀ (m : ℤ) (y : Y.M), y ∈ Y.grading m → Y.d y = 0 →
      ∃ (x : X.M) (h : Y.M), x ∈ X.grading m ∧ X.d x = 0 ∧ h ∈ Y.grading (m - 1) ∧ Y.d h = g.toFun x - y)
    (hinj : ∀ (m : ℤ) (x : X.M), x ∈ X.grading (m + 1) → X.d x = 0 →
      (∃ y : Y.M, y ∈ Y.grading m ∧ Y.d y = g.toFun x) → ∃ u : X.M, u ∈ X.grading m ∧ X.d u = x)
    {m : ℤ} {a : X.M} {b : Y.M}
    (ha_mem : a ∈ X.grading (m + 1)) (ha_d : X.d a = 0)
    (hb_mem : b ∈ Y.grading m) (hb_d : Y.d b = g.toFun a) :
    ∃ (u : X.M) (h : Y.M), u ∈ X.grading m ∧ h ∈ Y.grading (m - 1) ∧
      X.d u = a ∧ g.toFun u - b = Y.d h := by
  obtain ⟨u₀, hu₀_mem, hu₀_d⟩ := hinj m a ha_mem ha_d ⟨b, hb_mem, hb_d⟩
  have hc_mem : b - g.toFun u₀ ∈ Y.grading m := sub_mem hb_mem (g.map_grading m u₀ hu₀_mem)
  have hc_d : Y.d (b - g.toFun u₀) = 0 := by
    rw [map_sub, hb_d]
    have hg := congrArg (fun f : X.M →ₗ[R] Y.M ↦ f u₀) g.map_d
    change g.toFun (X.d u₀) = Y.d (g.toFun u₀) at hg
    rw [← hg, hu₀_d, sub_self]
  obtain ⟨c, h, hc_x, hc_xd, hh_mem, hh_d⟩ := hsurj m (b - g.toFun u₀) hc_mem hc_d
  refine ⟨u₀ + c, h, add_mem hu₀_mem hc_x, hh_mem, ?_, ?_⟩
  · rw [map_add, hu₀_d, hc_xd, add_zero]
  · rw [map_add, hh_d]; abel

end Helpers

/-! ## Section 2: Explicit 8-vertex projection `spPiRaw` and `spProjAct` -/

section ExplicitProj

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)
  (σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))) (hv : spDiagHyp R D σ)
  (hφ : PredBasicAgree R D H (σ.comp (p1LocUHom R true)))

/-- Explicit vertex-`v` projection weights `SPIdx → (vAlg R).A` (zero for `g.vert ≠ v`). -/
def spPiRaw (v : Fin 8) (g : SPIdx) : (vAlg R).A :=
  match v with
  | 0 =>
    if g = mkSP .p0r .p1r then -eV R 0
    else if g = mkSP .p0x .p0 then p1V R (xP R)
    else if g = mkSP .p0y .p0 then p1V R (yP R)
    else 0
  | 1 => if g = mkSP .p1 .p0 then eV R 1 else 0
  | 2 => if hg : g.vert = 2 then (spPi2 R D H σ hv hφ).φ () ⟨g, hg⟩ else 0
  | 3 => if hg : g.vert = 3 then (spPi3 R D H σ hv hφ).φ () ⟨g, hg⟩ else 0
  | 4 => if g = mkSP .e .e then eV R 4 else 0
  | 5 => if g = mkSP .h .h then eV R 5 else 0
  | 6 => if g = mkSP .q0 .q1 then eV R 6 else 0
  | 7 => if g = mkSP .q1r .q0r then -eV R 7 else 0

lemma spPiRaw_eq_zero_of_ne {v : Fin 8} {g : SPIdx} (hg : g.vert ≠ v) :
    spPiRaw R D H σ hv hφ v g = 0 := by
  fin_cases v
  · dsimp only [spPiRaw]; split_ifs with h1 h2 h3
    all_goals first | rfl | exact absurd (by subst ‹_›; rfl) hg
  · dsimp only [spPiRaw]; split_ifs with h1
    · exact absurd (by subst h1; rfl) hg
    · rfl
  · exact dif_neg hg
  · exact dif_neg hg
  · dsimp only [spPiRaw]; split_ifs with h1
    · exact absurd (by subst h1; rfl) hg
    · rfl
  · dsimp only [spPiRaw]; split_ifs with h1
    · exact absurd (by subst h1; rfl) hg
    · rfl
  · dsimp only [spPiRaw]; split_ifs with h1
    · exact absurd (by subst h1; rfl) hg
    · rfl
  · dsimp only [spPiRaw]; split_ifs with h1
    · exact absurd (by subst h1; rfl) hg
    · rfl

lemma spPiRaw_mem (v : Fin 8) (g : SPIdx) :
    spPiRaw R D H σ hv hφ v g ∈ (vAlg R).grading ((spData R D σ hv).deg g) := by
  fin_cases v
  · dsimp only [spPiRaw]; split_ifs with h1 h2 h3
    · subst h1; exact neg_mem (eV_spec R 0).mem
    · subst h2; exact (VSpec.ofC0 (c0_xP R)).mem
    · subst h3; exact (VSpec.ofC0 (c0_yP R)).mem
    · exact Submodule.zero_mem _
  · dsimp only [spPiRaw]; split_ifs with h1
    · subst h1; exact (eV_spec R 1).mem
    · exact Submodule.zero_mem _
  · dsimp only [spPiRaw]; split_ifs with hg
    · have h := (spPi2 R D H σ hv hφ).mem () ⟨g, hg⟩
      change _ ∈ (vAlg R).grading ((spData R D σ hv).deg g - 0) at h; rwa [sub_zero] at h
    · exact Submodule.zero_mem _
  · dsimp only [spPiRaw]; split_ifs with hg
    · have h := (spPi3 R D H σ hv hφ).mem () ⟨g, hg⟩
      change _ ∈ (vAlg R).grading ((spData R D σ hv).deg g - 0) at h; rwa [sub_zero] at h
    · exact Submodule.zero_mem _
  · dsimp only [spPiRaw]; split_ifs with h1
    · subst h1; exact (eV_spec R 4).mem
    · exact Submodule.zero_mem _
  · dsimp only [spPiRaw]; split_ifs with h1
    · subst h1; exact (eV_spec R 5).mem
    · exact Submodule.zero_mem _
  · dsimp only [spPiRaw]; split_ifs with h1
    · subst h1; exact (eV_spec R 6).mem
    · exact Submodule.zero_mem _
  · dsimp only [spPiRaw]; split_ifs with h1
    · subst h1; exact neg_mem (eV_spec R 7).mem
    · exact Submodule.zero_mem _

lemma spPiRaw_left (v : Fin 8) (g : SPIdx) :
    eV R v * spPiRaw R D H σ hv hφ v g = spPiRaw R D H σ hv hφ v g := by
  fin_cases v
  · dsimp only [spPiRaw]; split_ifs with h1 h2 h3
    · rw [mul_neg]; exact congrArg (-·) (eV_spec R 0).left
    · exact (VSpec.ofC0 (c0_xP R)).left
    · exact (VSpec.ofC0 (c0_yP R)).left
    · exact mul_zero _
  · dsimp only [spPiRaw]; split_ifs
    · exact (eV_spec R 1).left
    · exact mul_zero _
  · dsimp only [spPiRaw]; split_ifs with hg
    · exact (spPi2 R D H σ hv hφ).left () ⟨g, hg⟩
    · exact mul_zero _
  · dsimp only [spPiRaw]; split_ifs with hg
    · exact (spPi3 R D H σ hv hφ).left () ⟨g, hg⟩
    · exact mul_zero _
  · dsimp only [spPiRaw]; split_ifs
    · exact (eV_spec R 4).left
    · exact mul_zero _
  · dsimp only [spPiRaw]; split_ifs
    · exact (eV_spec R 5).left
    · exact mul_zero _
  · dsimp only [spPiRaw]; split_ifs
    · exact (eV_spec R 6).left
    · exact mul_zero _
  · dsimp only [spPiRaw]; split_ifs
    · rw [mul_neg]; exact congrArg (-·) (eV_spec R 7).left
    · exact mul_zero _

lemma spPiRaw_right (v : Fin 8) (g : SPIdx) :
    spPiRaw R D H σ hv hφ v g * (spData R D σ hv).f g = spPiRaw R D H σ hv hφ v g := by
  fin_cases v
  · dsimp only [spPiRaw]; split_ifs with h1 h2 h3
    · subst h1; rw [neg_mul]; exact congrArg (-·) (eV_spec R 0).right
    · subst h2; exact (VSpec.ofC0 (c0_xP R)).right
    · subst h3; exact (VSpec.ofC0 (c0_yP R)).right
    · exact zero_mul _
  · dsimp only [spPiRaw]; split_ifs with h1
    · subst h1; exact (eV_spec R 1).right
    · exact zero_mul _
  · dsimp only [spPiRaw]; split_ifs with hg
    · exact (spPi2 R D H σ hv hφ).right () ⟨g, hg⟩
    · exact zero_mul _
  · dsimp only [spPiRaw]; split_ifs with hg
    · exact (spPi3 R D H σ hv hφ).right () ⟨g, hg⟩
    · exact zero_mul _
  · dsimp only [spPiRaw]; split_ifs with h1
    · subst h1; exact (eV_spec R 4).right
    · exact zero_mul _
  · dsimp only [spPiRaw]; split_ifs with h1
    · subst h1; exact (eV_spec R 5).right
    · exact zero_mul _
  · dsimp only [spPiRaw]; split_ifs with h1
    · subst h1; exact (eV_spec R 6).right
    · exact zero_mul _
  · dsimp only [spPiRaw]; split_ifs with h1
    · subst h1; rw [neg_mul]; exact congrArg (-·) (eV_spec R 7).right
    · exact zero_mul _

lemma sp_delta_ne_vert {g' g : SPIdx} (h : g'.vert ≠ g.vert) :
    (spData R D σ hv).δ g' g = 0 :=
  p1Diag_delta_eq_zero_of_ne_vert (spData R D σ hv) (spRho R D σ hv) SPIdx.vert
    (spRho_idem R D σ hv) h

private lemma sp_d_singleton {a : SuccIdx} {b : PredIdx} (hab : b.vert = a.base)
    (h1 : p1SuccDelta R true a a = 0) (h2 : p1PredDelta R D b b = 0) :
    (spData R D σ hv).δ (mkSP a b hab) (mkSP a b hab) = 0 := by
  change TwistEnd.val (p1PredData R D) (σ.toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true a a))) b b +
    (if a = a then sgn (p1SuccDataU R true) a • p1PredDelta R D b b else 0) = 0
  rw [h1, map_zero, map_zero, ite_eq_left rfl, h2, smul_zero, add_zero]; rfl

private lemma sp0_delta_pub (hφ : PredBasicAgree R D H (σ.comp (p1LocUHom R true)))
    (g h : SPIdx) (hg : g.vert = 0) (hh : h.vert = 0) :
    (spData R D σ hv).δ g h =
      if g = mkSP .p0x .p0 ∧ h = mkSP .p0r .p1y then eV R 1
      else if g = mkSP .p0y .p0 ∧ h = mkSP .p0r .p1x then -eV R 1
      else if g = mkSP .p0r .p1r ∧ h = mkSP .p0r .p1x then -p1V R (yP R)
      else if g = mkSP .p0r .p1r ∧ h = mkSP .p0r .p1y then p1V R (xP R)
      else 0 := by
  have hyP : ∀ b b' : PredIdx, pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (yP R)) b b' =
      if b = .p0 ∧ b' = .p1y then eV R 1 else 0 := fun b b' ↦ by
    rw [hφ.yP, predYP, val_pSingle_spec R (a := .p0) (b := .p1y) (eV_spec R 1)]
  have hxP : ∀ b b' : PredIdx, pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (-xP R)) b b' =
      if b = .p0 ∧ b' = .p1x then -eV R 1 else 0 := fun b b' ↦ by
    rw [map_neg, hφ.xP, predXP, pVal_neg, val_pSingle_spec R (a := .p0) (b := .p1x) (eV_spec R 1),
      apply_ite Neg.neg, neg_zero]
  have hneq : ∀ {a₁ a₂ : SuccIdx} {b₁ b₂ : PredIdx} (h₁ : b₁.vert = a₁.base) (h₂ : b₂.vert = a₂.base),
      a₁ ≠ a₂ → (spData R D σ hv).δ ⟨(a₁, b₁), h₁⟩ ⟨(a₂, b₂), h₂⟩ =
        pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (p1SuccDelta R true a₁ a₂)) b₁ b₂ := by
    intro a₁ a₂ b₁ b₂ h₁ h₂ hne
    change TwistEnd.val (p1PredData R D) (σ.toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true a₁ a₂))) b₁ b₂ +
      (if a₁ = a₂ then sgn (p1SuccDataU R true) a₂ • p1PredDelta R D b₁ b₂ else 0) = _
    rw [ite_eq_right hne, add_zero]; rfl
  have heq : ∀ {a₁ : SuccIdx} {b₁ b₂ : PredIdx} (h₁ : b₁.vert = a₁.base) (h₂ : b₂.vert = a₁.base),
      (spData R D σ hv).δ ⟨(a₁, b₁), h₁⟩ ⟨(a₁, b₂), h₂⟩ =
        sgn (p1SuccDataU R true) a₁ • p1PredDelta R D b₁ b₂ := by
    intro a₁ b₁ b₂ h₁ h₂
    change TwistEnd.val (p1PredData R D) (σ.toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true a₁ a₁))) b₁ b₂ +
      (if a₁ = a₁ then sgn (p1SuccDataU R true) a₁ • p1PredDelta R D b₁ b₂ else 0) = _
    have h0 : p1SuccDelta (withPin := true) R a₁ a₁ = 0 := by cases a₁ <;> rfl
    rw [h0, map_zero, map_zero, ite_eq_left rfl]
    change (0 : (vAlg R).A) + _ = _; rw [zero_add]
  rcases g with ⟨⟨a, b⟩, hab⟩; rcases h with ⟨⟨a', b'⟩, hab'⟩
  cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
  all_goals cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
  all_goals cases a' <;> try (simp [SPIdx.vert, SuccIdx.vert] at hh; done)
  all_goals cases b' <;> try (simp [SuccIdx.base, PredIdx.vert] at hab'; done)
  all_goals first
    | (rw [heq]; simp [p1PredDelta, sgn, p1SuccDataU, p1SuccData, twistColMap, SuccIdx.deg, mkSP])
    | (rw [hneq _ _ (by decide)]; exact (hyP _ _).trans (by simp [mkSP]))
    | (rw [hneq _ _ (by decide)]; exact (hxP _ _).trans (by simp [mkSP]))
    | (rw [hneq _ _ (by decide), show p1SuccDelta R true _ _ = 0 from rfl, map_zero]; simp [pVal, mkSP]; rfl)

lemma spPiRaw_chain (v : Fin 8) (g : SPIdx) :
    (vAlg R).d (spPiRaw R D H σ hv hφ v g) =
      ∑ g' : SPIdx, spPiRaw R D H σ hv hφ v g' * (spData R D σ hv).δ g' g := by
  by_cases hg : g.vert = v
  · rcases v with ⟨v, hv'⟩; interval_cases v
    · -- `v = 0`
      change (vAlg R).d (spPiRaw R D H σ hv hφ 0 g) =
        ∑ g' : SPIdx, spPiRaw R D H σ hv hφ 0 g' * (spData R D σ hv).δ g' g
      have hsub : ∑ g' : SPIdx, spPiRaw R D H σ hv hφ 0 g' * (spData R D σ hv).δ g' g =
          (-eV R 0) * (spData R D σ hv).δ (mkSP .p0r .p1r) g +
          p1V R (xP R) * (spData R D σ hv).δ (mkSP .p0x .p0) g +
          p1V R (yP R) * (spData R D σ hv).δ (mkSP .p0y .p0) g := by
        let S : Finset SPIdx := {mkSP .p0r .p1r, mkSP .p0x .p0, mkSP .p0y .p0}
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun g' _ hg' ↦ by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hg'
          simp [spPiRaw, hg'.1, hg'.2.1, hg'.2.2])]
        simp [S, spPiRaw, mkSP, add_assoc]
      rw [hsub]
      rcases g with ⟨⟨a, b⟩, hab⟩
      have h0 : a.vert = 0 := hg
      cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at h0; done)
      all_goals cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
      · -- p0x.p0
        rw [sp0_delta_pub R D H σ hv hφ _ _ rfl rfl, sp0_delta_pub R D H σ hv hφ _ _ rfl rfl,
          sp0_delta_pub R D H σ hv hφ _ _ rfl rfl]
        simp [spPiRaw, mkSP, (VClosed0.ofC0 (c0_xP R)).closed]
      · -- p0y.p0
        rw [sp0_delta_pub R D H σ hv hφ _ _ rfl rfl, sp0_delta_pub R D H σ hv hφ _ _ rfl rfl,
          sp0_delta_pub R D H σ hv hφ _ _ rfl rfl]
        simp [spPiRaw, mkSP, (VClosed0.ofC0 (c0_yP R)).closed]
      · -- p0r.p1r
        rw [sp0_delta_pub R D H σ hv hφ _ _ rfl rfl, sp0_delta_pub R D H σ hv hφ _ _ rfl rfl,
          sp0_delta_pub R D H σ hv hφ _ _ rfl rfl]
        simp [spPiRaw, mkSP, map_neg, eV_d]
      · -- p0r.p1x
        rw [sp0_delta_pub R D H σ hv hφ _ _ rfl rfl, sp0_delta_pub R D H σ hv hφ _ _ rfl rfl,
          sp0_delta_pub R D H σ hv hφ _ _ rfl rfl]
        simp [spPiRaw, mkSP]
        rw [show eV R 0 * p1V R (yP R) = p1V R (yP R) from (VSpec.ofC0 (c0_yP R)).left,
          show p1V R (yP R) * eV R 1 = p1V R (yP R) from (VSpec.ofC0 (c0_yP R)).right, add_neg_cancel]
      · -- p0r.p1y
        rw [sp0_delta_pub R D H σ hv hφ _ _ rfl rfl, sp0_delta_pub R D H σ hv hφ _ _ rfl rfl,
          sp0_delta_pub R D H σ hv hφ _ _ rfl rfl]
        simp [spPiRaw, mkSP]
        rw [show eV R 0 * p1V R (xP R) = p1V R (xP R) from (VSpec.ofC0 (c0_xP R)).left,
          show p1V R (xP R) * eV R 1 = p1V R (xP R) from (VSpec.ofC0 (c0_xP R)).right, neg_add_cancel]
    · -- `v = 1`
      change (vAlg R).d (spPiRaw R D H σ hv hφ 1 g) =
        ∑ g' : SPIdx, spPiRaw R D H σ hv hφ 1 g' * (spData R D σ hv).δ g' g
      rw [Finset.sum_eq_single (mkSP .p1 .p0) (fun g' _ hg' ↦ by simp [spPiRaw, hg']) (by simp)]
      rcases g with ⟨⟨a, b⟩, hab⟩
      have h1 : a.vert = 1 := hg
      cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at h1; done)
      cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
      simp only [spPiRaw, ↓reduceIte, eV_d, sp_d_singleton R D σ hv (a := .p1) (b := .p0) rfl rfl (by simp [p1PredDelta]), mul_zero]
    · -- `v = 2`
      change (vAlg R).d (spPiRaw R D H σ hv hφ 2 g) =
        ∑ g' : SPIdx, spPiRaw R D H σ hv hφ 2 g' * (spData R D σ hv).δ g' g
      rw [sum_subtype_of_zero (fun g' : SPIdx ↦ g'.vert = 2)
        (fun g' ↦ spPiRaw R D H σ hv hφ 2 g' * (spData R D σ hv).δ g' g) (fun g' hg' ↦ by
        rw [spPiRaw_eq_zero_of_ne R D H σ hv hφ hg', zero_mul])]
      have hc := (spPi2 R D H σ hv hφ).chain () ⟨g, ‹_›⟩
      simp only [idemVData, idemLeftData, Fintype.sum_unique, zero_mul, zero_add, sgn,
        Int.negOnePow_zero, Units.val_one, one_zsmul] at hc
      rw [show spPiRaw R D H σ hv hφ 2 g = (spPi2 R D H σ hv hφ).φ () ⟨g, ‹_›⟩ from dite_eq_left ‹_›]
      exact hc.trans (Finset.sum_congr rfl fun g' _ ↦ by
        rw [show spPiRaw R D H σ hv hφ 2 g'.1 = (spPi2 R D H σ hv hφ).φ () g' from dite_eq_left g'.2]; rfl)
    · -- `v = 3`
      change (vAlg R).d (spPiRaw R D H σ hv hφ 3 g) =
        ∑ g' : SPIdx, spPiRaw R D H σ hv hφ 3 g' * (spData R D σ hv).δ g' g
      rw [sum_subtype_of_zero (fun g' : SPIdx ↦ g'.vert = 3)
        (fun g' ↦ spPiRaw R D H σ hv hφ 3 g' * (spData R D σ hv).δ g' g) (fun g' hg' ↦ by
        rw [spPiRaw_eq_zero_of_ne R D H σ hv hφ hg', zero_mul])]
      have hc := (spPi3 R D H σ hv hφ).chain () ⟨g, ‹_›⟩
      simp only [idemVData, idemLeftData, Fintype.sum_unique, zero_mul, zero_add, sgn,
        Int.negOnePow_zero, Units.val_one, one_zsmul] at hc
      rw [show spPiRaw R D H σ hv hφ 3 g = (spPi3 R D H σ hv hφ).φ () ⟨g, ‹_›⟩ from dite_eq_left ‹_›]
      exact hc.trans (Finset.sum_congr rfl fun g' _ ↦ by
        rw [show spPiRaw R D H σ hv hφ 3 g'.1 = (spPi3 R D H σ hv hφ).φ () g' from dite_eq_left g'.2]; rfl)
    · -- `v = 4`
      change (vAlg R).d (spPiRaw R D H σ hv hφ 4 g) =
        ∑ g' : SPIdx, spPiRaw R D H σ hv hφ 4 g' * (spData R D σ hv).δ g' g
      rw [Finset.sum_eq_single (mkSP .e .e) (fun g' _ hg' ↦ by simp [spPiRaw, hg']) (by simp)]
      rcases g with ⟨⟨a, b⟩, hab⟩
      have h4 : a.vert = 4 := hg
      cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at h4; done)
      cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
      simp only [spPiRaw, ↓reduceIte, eV_d, sp_d_singleton R D σ hv (a := .e) (b := .e) rfl rfl (by simp [p1PredDelta]), mul_zero]
    · -- `v = 5`
      change (vAlg R).d (spPiRaw R D H σ hv hφ 5 g) =
        ∑ g' : SPIdx, spPiRaw R D H σ hv hφ 5 g' * (spData R D σ hv).δ g' g
      rw [Finset.sum_eq_single (mkSP .h .h) (fun g' _ hg' ↦ by simp [spPiRaw, hg']) (by simp)]
      rcases g with ⟨⟨a, b⟩, hab⟩
      have h5 : a.vert = 5 := hg
      cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at h5; done)
      cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
      simp only [spPiRaw, ↓reduceIte, eV_d, sp_d_singleton R D σ hv (a := .h) (b := .h) rfl rfl (by simp [p1PredDelta]), mul_zero]
    · -- `v = 6`
      change (vAlg R).d (spPiRaw R D H σ hv hφ 6 g) =
        ∑ g' : SPIdx, spPiRaw R D H σ hv hφ 6 g' * (spData R D σ hv).δ g' g
      rw [Finset.sum_eq_single (mkSP .q0 .q1) (fun g' _ hg' ↦ by simp [spPiRaw, hg']) (by simp)]
      rcases g with ⟨⟨a, b⟩, hab⟩
      have h6 : a.vert = 6 := hg
      cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at h6; done)
      cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
      simp only [spPiRaw, ↓reduceIte, eV_d, sp_d_singleton R D σ hv (a := .q0) (b := .q1) rfl rfl (by simp [p1PredDelta]), mul_zero]
    · -- `v = 7`
      change (vAlg R).d (spPiRaw R D H σ hv hφ 7 g) =
        ∑ g' : SPIdx, spPiRaw R D H σ hv hφ 7 g' * (spData R D σ hv).δ g' g
      rw [Finset.sum_eq_single (mkSP .q1r .q0r) (fun g' _ hg' ↦ by simp [spPiRaw, hg']) (by simp)]
      have h7d : (spData R D σ hv).δ (mkSP .q1r .q0r) g = 0 := by
        rcases g with ⟨⟨a, b⟩, hab⟩
        have h7 : a.vert = 7 := hg
        have hneq' : ∀ {a₁ a₂ : SuccIdx} {b₁ b₂ : PredIdx} (h₁ : b₁.vert = a₁.base) (h₂ : b₂.vert = a₂.base),
            a₁ ≠ a₂ → (spData R D σ hv).δ ⟨(a₁, b₁), h₁⟩ ⟨(a₂, b₂), h₂⟩ =
              pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (p1SuccDelta R true a₁ a₂)) b₁ b₂ := by
          intro a₁ a₂ b₁ b₂ h₁ h₂ hne
          change TwistEnd.val (p1PredData R D) _ _ _ + (if a₁ = a₂ then _ else 0) = _
          rw [ite_eq_right hne, add_zero]; rfl
        have hyQ' : pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (yQ R)) .q0r .q1 = 0 := by
          rw [hφ.yQ, predYQ, val_pSingle_spec R (a := .q0y) (b := .q1) (eV_spec R 6)]; simp
        have hxQ' : pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (-xQ R)) .q0r .q1 = 0 := by
          rw [map_neg, hφ.xQ, predXQ, pVal_neg, val_pSingle_spec R (a := .q0x) (b := .q1) (eV_spec R 6)]; simp
        have heq' : ∀ {a₁ : SuccIdx} {b₁ b₂ : PredIdx} (h₁ : b₁.vert = a₁.base) (h₂ : b₂.vert = a₁.base),
            p1SuccDelta (withPin := true) R a₁ a₁ = 0 →
            (spData R D σ hv).δ ⟨(a₁, b₁), h₁⟩ ⟨(a₁, b₂), h₂⟩ =
              sgn (p1SuccDataU R true) a₁ • p1PredDelta R D b₁ b₂ := by
          intro a₁ b₁ b₂ h₁ h₂ h0
          change TwistEnd.val (p1PredData R D) (σ.toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true a₁ a₁))) b₁ b₂ +
            (if a₁ = a₁ then sgn (p1SuccDataU R true) a₁ • p1PredDelta R D b₁ b₂ else 0) = _
          rw [h0, map_zero, map_zero, ite_eq_left rfl]; change (0 : (vAlg R).A) + _ = _; rw [zero_add]
        cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at h7; done)
        all_goals cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        all_goals first
          | (rw [heq' _ _ rfl]; simp [p1PredDelta])
          | (rw [hneq' _ _ (by decide)]; exact hyQ')
          | (rw [hneq' _ _ (by decide)]; exact hxQ')
      rw [h7d, mul_zero]
      dsimp only [spPiRaw]; split_ifs
      · rw [map_neg, eV_d, neg_zero]
      · exact map_zero _
  · rw [spPiRaw_eq_zero_of_ne R D H σ hv hφ hg, map_zero]
    refine (Finset.sum_eq_zero fun g' _ ↦ ?_).symm
    by_cases hg' : g'.vert = v
    · rw [sp_delta_ne_vert R D σ hv (fun heq ↦ hg (heq.symm.trans hg')), mul_zero]
    · rw [spPiRaw_eq_zero_of_ne R D H σ hv hφ hg', zero_mul]

/-- The vertex-`v` `TwistCol.MapData` `spVertSub v ⟶ idemVData v` induced by `spPiRaw`. -/
def spPiMap (v : Fin 8) : MapData (spVertSub R D σ hv v) (idemVData R v) where
  φ _ g := spPiRaw R D H σ hv hφ v g.1
  mem _ g := by
    change spPiRaw R D H σ hv hφ v g.1 ∈ (vAlg R).grading ((spData R D σ hv).deg g.1 - 0)
    rw [sub_zero]; exact spPiRaw_mem R D H σ hv hφ v g.1
  left _ g := spPiRaw_left R D H σ hv hφ v g.1
  right _ g := spPiRaw_right R D H σ hv hφ v g.1
  chain _ g := by
    simp only [idemVData, idemLeftData, Fintype.sum_unique, zero_mul, zero_add, sgn,
      Int.negOnePow_zero, Units.val_one, one_zsmul]
    rw [spPiRaw_chain R D H σ hv hφ v g.1,
      sum_subtype_of_zero (fun g' : SPIdx ↦ g'.vert = v) _ (fun g' hg' ↦ by
        rw [spPiRaw_eq_zero_of_ne R D H σ hv hφ hg', zero_mul])]
    rfl

private theorem isAcyclic_of_congr_p {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι] {T₁ T₂ : Data A ι}
    (h1 : IsAcyclic T₁) (hdeg : ∀ i, T₁.deg i = T₂.deg i)
    (hf : ∀ i, T₁.f i = T₂.f i) (hδ : ∀ j i, T₁.δ j i = T₂.δ j i) : IsAcyclic T₂ :=
  isAcyclic_of_congr hdeg hf hδ h1

private lemma isAcyclic_of_reindex_p {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {T : Data A ι} (e : ι' ≃ ι) (h : IsAcyclic (reindex T e)) : IsAcyclic T :=
  isAcyclic_of_congr_p R (isAcyclic_reindex e.symm h)
    (fun _ ↦ by simp [reindex]) (fun _ ↦ by simp [reindex]) (fun _ _ ↦ by simp [reindex])

private lemma isAcyclic_of_sum_split {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (T : Data (vAlg R) (α ⊕ β))
    (hzero : ∀ b a, T.δ (.inr b) (.inl a) = 0)
    (hL : IsAcyclic (Data.mk (A := vAlg R) (fun a ↦ T.deg (.inl a)) (fun a ↦ T.f (.inl a))
      (fun a ↦ T.f_mem _) (fun a ↦ T.f_idem _) (fun a ↦ T.f_d _)
      (fun a' a ↦ T.δ (.inl a') (.inl a)) (fun _ _ ↦ T.δ_mem _ _)
      (fun _ _ ↦ T.δ_left _ _) (fun _ _ ↦ T.δ_right _ _)
      (fun a' a ↦ by
        have h := T.mc (.inl a') (.inl a)
        rw [Fintype.sum_sum_type,
          show (∑ b : β, T.δ (.inl a') (.inr b) * T.δ (.inr b) (.inl a)) = 0 from
            Finset.sum_eq_zero fun b _ ↦ by rw [hzero b a, mul_zero], add_zero] at h
        exact h)))
    (hR : IsAcyclic (Data.mk (A := vAlg R) (fun b ↦ T.deg (.inr b)) (fun b ↦ T.f (.inr b))
      (fun b ↦ T.f_mem _) (fun b ↦ T.f_idem _) (fun b ↦ T.f_d _)
      (fun b' b ↦ T.δ (.inr b') (.inr b)) (fun _ _ ↦ T.δ_mem _ _)
      (fun _ _ ↦ T.δ_left _ _) (fun _ _ ↦ T.δ_right _ _)
      (fun b' b ↦ by
        have h := T.mc (.inr b') (.inr b)
        rw [Fintype.sum_sum_type,
          show (∑ a : α, T.δ (.inr b') (.inl a) * T.δ (.inl a) (.inr b)) = 0 from
            Finset.sum_eq_zero fun a _ ↦ by rw [hzero b' a, zero_mul], zero_add] at h
        exact h))) :
    IsAcyclic T := by
  have hp : ∀ j i : α ⊕ β, i.isLeft → ¬ j.isLeft → T.δ j i = 0 := by
    rintro (_ | b) (a | _) hi hj
    · exact absurd rfl hj
    · exact absurd hi (by simp)
    · exact hzero b a
    · exact absurd hi (by simp)
  let eL : α ≃ { x : α ⊕ β // x.isLeft } :=
    { toFun := fun a ↦ ⟨.inl a, rfl⟩
      invFun := fun p ↦ match p with | ⟨.inl x, _⟩ => x | ⟨.inr _, hx⟩ => absurd hx (by simp)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x; rfl; simp at hx }
  let eR : β ≃ { x : α ⊕ β // ¬ x.isLeft } :=
    { toFun := fun b ↦ ⟨.inr b, by simp⟩
      invFun := fun p ↦ match p with | ⟨.inr x, _⟩ => x | ⟨.inl _, hx⟩ => absurd hx (by simp)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x; simp at hx; rfl }
  refine isAcyclic_of_split T (fun x ↦ x.isLeft) hp
    (isAcyclic_of_reindex_p R eL (isAcyclic_of_congr_p R hL (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)))
    (isAcyclic_of_reindex_p R eR (isAcyclic_of_congr_p R hR (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)))

private lemma isAcyclic_pair1 (T : Data (vAlg R) (Unit ⊕ Unit)) (s : ℤˣ)
    (hdeg : T.deg (.inl ()) = T.deg (.inr ()) + 1)
    (hf : T.f (.inl ()) = T.f (.inr ()))
    (hz : T.δ (.inr ()) (.inl ()) = 0)
    (hd : T.δ (.inl ()) (.inr ()) = (s : ℤ) • T.f (.inl ())) :
    IsAcyclic T :=
  isAcyclic_pairMatch T (fun _ ↦ s) (fun _ ↦ hdeg) (fun _ ↦ hf) (fun _ _ ↦ hz)
    (fun _ _ ↦ by simpa using hd)

private lemma spPiRaw_etaVert (v : Fin 8) :
    (∑ g : SPIdx, spPiRaw R D H σ hv hφ v g * ent (spData R D σ hv) (ηVertSP R D H σ hv hφ v) g) +
      (vAlg R).d (match v with | 2 => spHom2 R D H σ hv hφ | 3 => spHom3 R D H σ hv hφ | _ => 0) =
    eV R v := by
  have he : ∀ v g, ent (spData R D σ hv) (ηVertSP R D H σ hv hφ v) g = ηVertSPEnt R D H σ hv hφ v g :=
    fun _ _ ↦ rfl
  simp_rw [he]
  rcases v with ⟨v, hv'⟩; interval_cases v
  · rw [Finset.sum_eq_single (mkSP .p0r .p1r) (fun g _ hg ↦ by simp [ηVertSPEnt, hg]) (by simp)]
    change (-eV R 0) * (-eV R 0) + (vAlg R).d 0 = eV R 0; rw [neg_mul_neg, (eV_spec R 0).left, map_zero, add_zero]
  · rw [Finset.sum_eq_single (mkSP .p1 .p0) (fun g _ hg ↦ by simp [ηVertSPEnt, hg]) (by simp)]
    change eV R 1 * eV R 1 + (vAlg R).d 0 = eV R 1; rw [(eV_spec R 1).left, map_zero, add_zero]
  · change (∑ g : SPIdx, spPiRaw R D H σ hv hφ 2 g * ηVertSPEnt R D H σ hv hφ 2 g) + (vAlg R).d (spHom2 R D H σ hv hφ) = eV R 2
    rw [sum_subtype_of_zero (fun g : SPIdx ↦ g.vert = 2)
      (fun g ↦ spPiRaw R D H σ hv hφ 2 g * ηVertSPEnt R D H σ hv hφ 2 g) (fun g hg ↦ by
      rw [spPiRaw_eq_zero_of_ne R D H σ hv hφ hg, zero_mul])]
    convert (spSec2_spec R D H σ hv hφ).2.2.2.2.2.2.2 using 2
    exact Finset.sum_congr rfl fun g _ ↦ by simp [spPiRaw, ηVertSPEnt, g.2]
  · change (∑ g : SPIdx, spPiRaw R D H σ hv hφ 3 g * ηVertSPEnt R D H σ hv hφ 3 g) + (vAlg R).d (spHom3 R D H σ hv hφ) = eV R 3
    rw [sum_subtype_of_zero (fun g : SPIdx ↦ g.vert = 3)
      (fun g ↦ spPiRaw R D H σ hv hφ 3 g * ηVertSPEnt R D H σ hv hφ 3 g) (fun g hg ↦ by
      rw [spPiRaw_eq_zero_of_ne R D H σ hv hφ hg, zero_mul])]
    convert (spSec3_spec R D H σ hv hφ).2.2.2.2.2.2.2 using 2
    exact Finset.sum_congr rfl fun g _ ↦ by simp [spPiRaw, ηVertSPEnt, g.2]
  · rw [Finset.sum_eq_single (mkSP .e .e) (fun g _ hg ↦ by simp [ηVertSPEnt, hg]) (by simp)]
    change eV R 4 * eV R 4 + (vAlg R).d 0 = eV R 4; rw [(eV_spec R 4).left, map_zero, add_zero]
  · rw [Finset.sum_eq_single (mkSP .h .h) (fun g _ hg ↦ by simp [ηVertSPEnt, hg]) (by simp)]
    change eV R 5 * eV R 5 + (vAlg R).d 0 = eV R 5; rw [(eV_spec R 5).left, map_zero, add_zero]
  · rw [Finset.sum_eq_single (mkSP .q0 .q1) (fun g _ hg ↦ by simp [ηVertSPEnt, hg]) (by simp)]
    change eV R 6 * eV R 6 + (vAlg R).d 0 = eV R 6; rw [(eV_spec R 6).left, map_zero, add_zero]
  · rw [Finset.sum_eq_single (mkSP .q1r .q0r) (fun g _ hg ↦ by simp [spPiRaw, hg]) (by simp)]
    change (-eV R 7) * (-eV R 7) + (vAlg R).d 0 = eV R 7; rw [neg_mul_neg, (eV_spec R 7).left, map_zero, add_zero]

private lemma spPiMap_acyclic (v : Fin 8) :
    IsAcyclic (cone (spPiMap R D H σ hv hφ v)) := by
  have h1s : ∀ (v : Fin 8) (a : SuccIdx) (b : PredIdx) (hab : b.vert = a.base) (hav : a.vert = v)
      (hdeg : a.deg + b.deg = 0) (hbv : b.base = v)
      (huniq : ∀ x : { g : SPIdx // g.vert = v }, x = ⟨mkSP a b hab, hav⟩)
      (hval : spPiRaw R D H σ hv hφ v (mkSP a b hab) = eV R v),
      IsAcyclic (cone (spPiMap R D H σ hv hφ v)) := fun v a b hab hav hdeg hbv huniq hval ↦ by
    let e : Unit ⊕ Unit ≃ Unit ⊕ { g : SPIdx // g.vert = v } :=
      Equiv.sumCongr (.refl _)
        { toFun := fun _ ↦ ⟨mkSP a b hab, hav⟩
          invFun := fun _ ↦ ()
          left_inv := fun _ ↦ rfl
          right_inv := fun x ↦ (huniq x).symm }
    refine isAcyclic_of_reindex_p R e (isAcyclic_pair1 R _ 1
      (by change (0 : ℤ) = a.deg + b.deg - 1 + 1; omega)
      (by change eV R v = eV R b.base; rw [hbv])
      rfl
      (by change spPiRaw R D H σ hv hφ v (mkSP a b hab) = (1 : ℤ) • eV R v; rw [hval, one_zsmul]))
  fin_cases v
  · -- `v = 0`
    let e0 : (Unit ⊕ Unit) ⊕ (Bool ⊕ Bool) ≃ Unit ⊕ { g : SPIdx // g.vert = 0 } :=
      { toFun := fun
          | .inl (.inl ()) => .inl ()
          | .inl (.inr ()) => .inr ⟨mkSP .p0r .p1r, rfl⟩
          | .inr (.inl false) => .inr ⟨mkSP .p0x .p0, rfl⟩
          | .inr (.inl true) => .inr ⟨mkSP .p0y .p0, rfl⟩
          | .inr (.inr false) => .inr ⟨mkSP .p0r .p1y, rfl⟩
          | .inr (.inr true) => .inr ⟨mkSP .p0r .p1x, rfl⟩
        invFun := fun
          | .inl () => .inl (.inl ())
          | .inr ⟨⟨⟨.p0r, .p1r⟩, _⟩, _⟩ => .inl (.inr ())
          | .inr ⟨⟨⟨.p0x, .p0⟩, _⟩, _⟩ => .inr (.inl false)
          | .inr ⟨⟨⟨.p0y, .p0⟩, _⟩, _⟩ => .inr (.inl true)
          | .inr ⟨⟨⟨.p0r, .p1y⟩, _⟩, _⟩ => .inr (.inr false)
          | .inr ⟨⟨⟨.p0r, .p1x⟩, _⟩, _⟩ => .inr (.inr true)
          | _ => .inl (.inl ())
        left_inv := fun
          | .inl (.inl ()) | .inl (.inr ()) => rfl
          | .inr (.inl b) | .inr (.inr b) => by cases b <;> rfl
        right_inv := fun
          | .inl () => rfl
          | .inr ⟨⟨⟨a, b⟩, hab⟩, ha⟩ => by
            cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at ha; done)
            all_goals cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab ⊢ <;> rfl }
    refine isAcyclic_of_reindex_p R e0 (isAcyclic_of_sum_split R _ ?_ ?_ ?_)
    · rintro (b | b) (⟨⟩ | ⟨⟩)
      all_goals try (cases b)
      all_goals first
        | (change -(spData R D σ hv).δ _ _ = 0; rw [sp0_delta_pub R D H σ hv hφ _ _ rfl rfl]; simp [mkSP])
        | rfl
    · refine isAcyclic_pair1 R _ (-1) rfl rfl rfl ?_
      change -eV R 0 = (-1 : ℤ) • eV R 0; simp
    · refine isAcyclic_pairMatch _ (fun | false => -1 | true => 1)
        (fun | false => rfl | true => rfl) (fun | false => rfl | true => rfl)
        (fun a b ↦ by cases a <;> cases b <;> (change -(spData R D σ hv).δ _ _ = 0; rw [sp0_delta_pub R D H σ hv hφ _ _ rfl rfl]; simp [mkSP]))
        (fun a b ↦ by cases a <;> cases b <;> (change -(spData R D σ hv).δ _ _ = _; rw [sp0_delta_pub R D H σ hv hφ _ _ rfl rfl]; simp [mkSP]; try rfl))
  · exact h1s 1 .p1 .p0 rfl rfl rfl rfl (fun ⟨⟨⟨a, b⟩, hab⟩, ha⟩ ↦ by
      cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at ha; done)
      cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl) rfl
  · exact isAcyclic_of_congr_p R (spPi2_acyclic R D H σ hv hφ) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun j i ↦ by
      rcases j with ⟨⟩ | g <;> rcases i with ⟨⟩ | g'
      all_goals try rfl
      change (spPi2 R D H σ hv hφ).φ () g' = if hg : g'.1.vert = 2 then _ else 0
      split_ifs with hg
      · exact congrArg _ (Subtype.ext rfl)
      · exact absurd g'.2 hg)
  · exact isAcyclic_of_congr_p R (spPi3_acyclic R D H σ hv hφ) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun j i ↦ by
      rcases j with ⟨⟩ | g <;> rcases i with ⟨⟩ | g'
      all_goals try rfl
      change (spPi3 R D H σ hv hφ).φ () g' = if hg : g'.1.vert = 3 then _ else 0
      split_ifs with hg
      · exact congrArg _ (Subtype.ext rfl)
      · exact absurd g'.2 hg)
  · exact h1s 4 .e .e rfl rfl rfl rfl (fun ⟨⟨⟨a, b⟩, hab⟩, ha⟩ ↦ by
      cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at ha; done)
      cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl) rfl
  · exact h1s 5 .h .h rfl rfl rfl rfl (fun ⟨⟨⟨a, b⟩, hab⟩, ha⟩ ↦ by
      cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at ha; done)
      cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl) rfl
  · exact h1s 6 .q0 .q1 rfl rfl rfl rfl (fun ⟨⟨⟨a, b⟩, hab⟩, ha⟩ ↦ by
      cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at ha; done)
      cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl) rfl
  · -- `v = 7`
    let e7 : (Bool ⊕ Bool) ⊕ (Unit ⊕ Unit) ≃ Unit ⊕ { g : SPIdx // g.vert = 7 } :=
      { toFun := fun
          | .inl (.inl false) => .inr ⟨mkSP .q1r .q0x, rfl⟩
          | .inl (.inl true) => .inr ⟨mkSP .q1r .q0y, rfl⟩
          | .inl (.inr false) => .inr ⟨mkSP .q1y .q1, rfl⟩
          | .inl (.inr true) => .inr ⟨mkSP .q1x .q1, rfl⟩
          | .inr (.inl ()) => .inl ()
          | .inr (.inr ()) => .inr ⟨mkSP .q1r .q0r, rfl⟩
        invFun := fun
          | .inl () => .inr (.inl ())
          | .inr ⟨⟨⟨.q1r, .q0r⟩, _⟩, _⟩ => .inr (.inr ())
          | .inr ⟨⟨⟨.q1r, .q0x⟩, _⟩, _⟩ => .inl (.inl false)
          | .inr ⟨⟨⟨.q1r, .q0y⟩, _⟩, _⟩ => .inl (.inl true)
          | .inr ⟨⟨⟨.q1y, .q1⟩, _⟩, _⟩ => .inl (.inr false)
          | .inr ⟨⟨⟨.q1x, .q1⟩, _⟩, _⟩ => .inl (.inr true)
          | _ => .inr (.inl ())
        left_inv := fun
          | .inl (.inl b) | .inl (.inr b) => by cases b <;> rfl
          | .inr (.inl ()) | .inr (.inr ()) => rfl
        right_inv := fun
          | .inl () => rfl
          | .inr ⟨⟨⟨a, b⟩, hab⟩, ha⟩ => by
            cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at ha; done)
            all_goals cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab ⊢ <;> rfl }
    have h7d : ∀ g h : SPIdx, g.vert = 7 → h.vert = 7 →
        (spData R D σ hv).δ g h =
          if g = mkSP .q1r .q0x ∧ h = mkSP .q1r .q0r then -p1V R (yQ R)
          else if g = mkSP .q1r .q0y ∧ h = mkSP .q1r .q0r then p1V R (xQ R)
          else if g = mkSP .q1r .q0y ∧ h = mkSP .q1x .q1 then eV R 6
          else if g = mkSP .q1r .q0x ∧ h = mkSP .q1y .q1 then -eV R 6
          else 0 := fun g h hg hh ↦ by
      have hyQ : ∀ b b' : PredIdx, pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (yQ R)) b b' =
          if b = .q0y ∧ b' = .q1 then eV R 6 else 0 := fun b b' ↦ by
        rw [hφ.yQ, predYQ, val_pSingle_spec R (a := .q0y) (b := .q1) (eV_spec R 6)]
      have hxQ : ∀ b b' : PredIdx, pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (-xQ R)) b b' =
          if b = .q0x ∧ b' = .q1 then -eV R 6 else 0 := fun b b' ↦ by
        rw [map_neg, hφ.xQ, predXQ, pVal_neg, val_pSingle_spec R (a := .q0x) (b := .q1) (eV_spec R 6),
          apply_ite Neg.neg, neg_zero]
      rcases g with ⟨⟨a, b⟩, hab⟩; rcases h with ⟨⟨a', b'⟩, hab'⟩
      have hneq : ∀ {a₁ a₂ : SuccIdx} {b₁ b₂ : PredIdx} (h₁ : b₁.vert = a₁.base) (h₂ : b₂.vert = a₂.base),
          a₁ ≠ a₂ → (spData R D σ hv).δ ⟨(a₁, b₁), h₁⟩ ⟨(a₂, b₂), h₂⟩ =
            pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (p1SuccDelta R true a₁ a₂)) b₁ b₂ := by
        intro a₁ a₂ b₁ b₂ h₁ h₂ hne
        change TwistEnd.val (p1PredData R D) (σ.toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true a₁ a₂))) b₁ b₂ +
          (if a₁ = a₂ then sgn (p1SuccDataU R true) a₂ • p1PredDelta R D b₁ b₂ else 0) = _
        rw [ite_eq_right hne, add_zero]; rfl
      have heq : ∀ {a₁ : SuccIdx} {b₁ b₂ : PredIdx} (h₁ : b₁.vert = a₁.base) (h₂ : b₂.vert = a₁.base),
          (spData R D σ hv).δ ⟨(a₁, b₁), h₁⟩ ⟨(a₁, b₂), h₂⟩ =
            sgn (p1SuccDataU R true) a₁ • p1PredDelta R D b₁ b₂ := by
        intro a₁ b₁ b₂ h₁ h₂
        change TwistEnd.val (p1PredData R D) (σ.toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true a₁ a₁))) b₁ b₂ +
          (if a₁ = a₁ then sgn (p1SuccDataU R true) a₁ • p1PredDelta R D b₁ b₂ else 0) = _
        have h0 : p1SuccDelta (withPin := true) R a₁ a₁ = 0 := by cases a₁ <;> rfl
        rw [h0, map_zero, map_zero, ite_eq_left rfl]
        change (0 : (vAlg R).A) + _ = _; rw [zero_add]
      cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
      all_goals cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
      all_goals cases a' <;> try (simp [SPIdx.vert, SuccIdx.vert] at hh; done)
      all_goals cases b' <;> try (simp [SuccIdx.base, PredIdx.vert] at hab'; done)
      all_goals first
        | (rw [heq]; simp [p1PredDelta, sgn, p1SuccDataU, p1SuccData, twistColMap, SuccIdx.deg, mkSP])
        | (rw [hneq _ _ (by decide)]; exact (hyQ _ _).trans (by simp [mkSP]))
        | (rw [hneq _ _ (by decide)]; exact (hxQ _ _).trans (by simp [mkSP]))
        | (rw [hneq _ _ (by decide), show p1SuccDelta R true _ _ = 0 from rfl, map_zero]; simp [pVal, mkSP]; rfl)
    refine isAcyclic_of_reindex_p R e7 (isAcyclic_of_sum_split R _ ?_ ?_ ?_)
    · rintro (⟨⟩ | ⟨⟩) (b | b)
      all_goals try (cases b)
      all_goals first
        | (change -(spData R D σ hv).δ _ _ = 0; rw [h7d _ _ rfl rfl]; simp [mkSP])
        | (change spPiRaw R D H σ hv hφ 7 _ = 0; simp [spPiRaw, mkSP])
        | rfl
    · refine isAcyclic_pairMatch _ (fun | false => 1 | true => -1)
        (fun | false => rfl | true => rfl) (fun | false => rfl | true => rfl)
        (fun a b ↦ by cases a <;> cases b <;> (change -(spData R D σ hv).δ _ _ = 0; rw [h7d _ _ rfl rfl]; simp [mkSP]))
        (fun a b ↦ by cases a <;> cases b <;> (change -(spData R D σ hv).δ _ _ = _; rw [h7d _ _ rfl rfl]; simp [mkSP]; try rfl))
    · refine isAcyclic_pair1 R _ (-1) rfl rfl rfl ?_
      change -eV R 7 = (-1 : ℤ) • eV R 7; simp

/-- Evaluation of `u ∈ (p1PinFD R)ᵉ` on a homogeneous degree-`k` functional `F : SPIdx → (vAlg R).A`,
sending `Env.pt r s` (`r ∈ A^p`) to `g ↦ (-1)^(p * k) • (p1V r * ∑ g', F g' * val (spRho s) g' g)`. -/
def spProjAct (F : SPIdx → (vAlg R).A) (k : ℤ) (g : SPIdx) :
    (Env.E (p1PinFD R).toDGA).A →ₗ[R] (vAlg R).A :=
  Env.liftE (p1PinFD R).toDGA
    { toFun := fun r ↦
        { toFun := fun s ↦
            p1V R (Env.tw (p1PinFD R).toDGA k r) *
              ∑ g' : SPIdx, F g' * TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom s) g' g
          map_add' := fun s₁ s₂ ↦ by
            have hadd : ∀ g', TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (s₁ + s₂)) g' g =
                TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom s₁) g' g +
                TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom s₂) g' g := fun g' ↦
              congrArg (fun M ↦ TwistEnd.val (spData R D σ hv) M g' g) ((spRho R D σ hv).toAlgebraHom.map_add' s₁ s₂)
            simp_rw [hadd, mul_add, Finset.sum_add_distrib]
            exact mul_add _ _ _
          map_smul' := fun c s ↦ by
            have hsm : ∀ g', TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (c • s)) g' g =
                c • TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom s) g' g := fun g' ↦
              congrArg (fun M ↦ TwistEnd.val (spData R D σ hv) M g' g) ((spRho R D σ hv).toAlgebraHom.map_smul' c s)
            simp_rw [hsm, mul_smul_comm, ← Finset.smul_sum]; exact mul_smul_comm _ _ _ }
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun s ↦ by
        change p1V R (Env.tw (p1PinFD R).toDGA k (r₁ + r₂)) * _ = p1V R _ * _ + p1V R _ * _
        rw [map_add, p1V_add, add_mul]
      map_smul' := fun c r ↦ LinearMap.ext fun s ↦ by
        change p1V R (Env.tw (p1PinFD R).toDGA k (c • r)) * _ = c • (p1V R _ * _)
        rw [map_smul, show p1V R (c • Env.tw (p1PinFD R).toDGA k r) = c • p1V R (Env.tw (p1PinFD R).toDGA k r) from
          (p1LocVHom R true).toAlgebraHom.map_smul' c _, smul_mul_assoc] }

lemma spProjAct_pt (F : SPIdx → (vAlg R).A) (k : ℤ) (g : SPIdx)
    {p : ℤ} {r s : (p1Alg R true).A} (hr : r ∈ (p1Alg R true).grading p) :
    spProjAct R D σ hv F k g (Env.pt (p1PinFD R).toDGA r s) =
      ((p * k).negOnePow : ℤ) •
        (p1V R r * ∑ g' : SPIdx, F g' *
          TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom s) g' g) := by
  unfold spProjAct; rw [Env.liftE_pt]; dsimp only
  change p1V R (Env.tw (p1PinFD R).toDGA k r) * _ = _
  rw [Env.tw_of_mem (p1PinFD R).toDGA k hr,
    show p1V R (((p * k).negOnePow : ℤ) • r) = ((p * k).negOnePow : ℤ) • p1V R r from
      map_zsmul (p1LocVHom R true).toAlgebraHom _ r, smul_mul_assoc]

lemma spProjAct_pt_zero (F : SPIdx → (vAlg R).A) (k : ℤ) (g : SPIdx)
    {r s : (p1Alg R true).A} (hr : r ∈ (p1Alg R true).grading 0) :
    spProjAct R D σ hv F k g (Env.pt (p1PinFD R).toDGA r s) =
      p1V R r * ∑ g' : SPIdx, F g' *
        TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom s) g' g := by
  rw [spProjAct_pt R D σ hv F k g hr, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]

lemma spProjAct_zero_fun (k : ℤ) (g : SPIdx) (u : (Env.E (p1PinFD R).toDGA).A) :
    spProjAct R D σ hv (fun _ ↦ 0) k g u = 0 := by
  unfold spProjAct
  induction u using Env.induction_pt (p1PinFD R).toDGA with
  | h0 => exact map_zero _
  | hadd x y hx hy => rw [map_add, hx, hy, add_zero]
  | hpt r s => rw [Env.liftE_pt]; simp

/-- Explicit Fox-derivative evaluation helper for `SPProjBimMap`: given `α : P1Label → SPIdx → (vAlg R).A`,
sums `spProjAct (α β) (β.deg - 1) g (foxDeriv β x)` over all `β : P1Label`. -/
def spProjFox (α : P1Label → SPIdx → (vAlg R).A) (x : (p1Alg R true).A) (g : SPIdx) : (vAlg R).A :=
  ∑ β : Crossing.P1Arrow,
    spProjAct R D σ hv (α (p1LabelEquivArrow.symm β)) ((p1LabelEquivArrow.symm β).deg - 1) g
      (letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
       letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
       foxDeriv (p1Data R true).toQuiverDGData β x)

lemma spProjFox_zero (α : P1Label → SPIdx → (vAlg R).A) (g : SPIdx) :
    spProjFox R D σ hv α 0 g = 0 := by
  unfold spProjFox; refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [map_zero, map_zero]

lemma spProjFox_add (α : P1Label → SPIdx → (vAlg R).A) (x y : (p1Alg R true).A) (g : SPIdx) :
    spProjFox R D σ hv α (x + y) g = spProjFox R D σ hv α x g + spProjFox R D σ hv α y g := by
  unfold spProjFox; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ by rw [map_add, map_add]

lemma spProjFox_neg (α : P1Label → SPIdx → (vAlg R).A) (x : (p1Alg R true).A) (g : SPIdx) :
    spProjFox R D σ hv α (-x) g = -spProjFox R D σ hv α x g := by
  unfold spProjFox; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ by rw [map_neg, map_neg]

lemma spProjFox_sub (α : P1Label → SPIdx → (vAlg R).A) (x y : (p1Alg R true).A) (g : SPIdx) :
    spProjFox R D σ hv α (x - y) g = spProjFox R D σ hv α x g - spProjFox R D σ hv α y g := by
  rw [sub_eq_add_neg, spProjFox_add, spProjFox_neg, ← sub_eq_add_neg]

lemma spProjFox_ofLabel (α : P1Label → SPIdx → (vAlg R).A)
    (hα_v : ∀ l g, g.vert ≠ l.src → α l g = 0)
    (hα_L : ∀ l g, eV R l.tgt * α l g = α l g)
    (hα_R : ∀ l g, α l g * (spData R D σ hv).f g = α l g) (l : P1Label) (g : SPIdx) :
    spProjFox R D σ hv α (p1ArrowElem R l) g = α l g := by
  unfold spProjFox
  rw [Finset.sum_eq_single (p1LabelEquivArrow l) (fun β _ hβ ↦ ?_) (by simp)]
  · rw [Equiv.symm_apply_apply]
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
    rw [show p1ArrowElem R l = ofArrow (⟨l, Or.inl rfl, rfl, rfl⟩ : l.src ⟶ l.tgt) from rfl,
      foxDeriv_ofArrow]
    change spProjAct R D σ hv (α l) (l.deg - 1) g
      (if p1LabelEquivArrow l = p1LabelEquivArrow l then
        Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R l.tgt) (eP1 (withPin := true) R l.src) else 0) = α l g
    rw [if_pos rfl, spProjAct_pt_zero R D σ hv _ _ _ (eP1_mem R l.tgt)]
    rw [Finset.sum_eq_single g (fun g' _ hg' ↦ by
          rw [spRho_idem R D σ hv l.src g' g, ite_eq_right (fun h ↦ hg' h.1), mul_zero]) (by simp),
      spRho_idem R D σ hv l.src g g]
    by_cases hg : g.vert = l.src
    · rw [ite_eq_left ⟨rfl, hg⟩, hα_R, hα_L]
    · rw [ite_eq_right (fun h ↦ hg h.2), mul_zero, mul_zero, hα_v l g hg]
  · letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
    rw [show p1ArrowElem R l = ofArrow (⟨l, Or.inl rfl, rfl, rfl⟩ : l.src ⟶ l.tgt) from rfl,
      foxDeriv_ofArrow]
    change spProjAct R D σ hv _ _ g (if β = p1LabelEquivArrow l then _ else 0) = 0
    rw [if_neg hβ, map_zero]

lemma spProjFox_mul (α : P1Label → SPIdx → (vAlg R).A)
    {p q : ℤ} {a b : (p1Alg R true).A} (ha : a ∈ (p1Alg R true).grading p) (hb : b ∈ (p1Alg R true).grading q)
    (g : SPIdx) :
    spProjFox R D σ hv α (a * b) g =
      (∑ g' : SPIdx, spProjFox R D σ hv α a g' *
        TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom b) g' g) +
      (p.negOnePow : ℤ) • (p1V R a * spProjFox R D σ hv α b g) := by
  have hact_mulR : ∀ (F : SPIdx → (vAlg R).A) (k : ℤ) (u : (p1Env R).A) (s : (p1Alg R true).A),
      spProjAct R D σ hv F k g (u * Env.pt (p1PinFD R).toDGA 1 s) =
        ∑ g' : SPIdx, spProjAct R D σ hv F k g' u *
          TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom s) g' g := fun F k u s ↦ by
    induction u using Env.induction_pt (p1PinFD R).toDGA with
    | h0 => simp [zero_mul, map_zero]
    | hadd x y hx hy =>
      rw [add_mul, map_add, hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g' _ ↦ by rw [map_add, add_mul]
    | hpt p' q' r' t' hr' ht' =>
      rw [Env.pt_mul_pt_one, spProjAct_pt R D σ hv F k g hr', map_mul]
      simp_rw [spProjAct_pt R D σ hv F k _ hr', smul_mul_assoc, ← Finset.smul_sum, mul_assoc,
        ← Finset.mul_sum, Finset.sum_mul, mul_assoc]
      refine congrArg (fun z ↦ ((p' * k).negOnePow : ℤ) • (p1V R r' * z)) ?_
      have hmul : ∀ g', TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom t' * (spRho R D σ hv).toAlgebraHom s) g' g =
          ∑ g'', TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom t') g' g'' *
            TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom s) g'' g := fun _ ↦ rfl
      refine (Finset.sum_congr rfl fun g' _ ↦ by
        rw [hmul, Finset.mul_sum]).trans ?_
      rw [Finset.sum_comm]
  have hact_mulL : ∀ (F : SPIdx → (vAlg R).A) (k : ℤ) (u : (p1Env R).A)
      {m : ℤ} (hu : u ∈ (p1Env R).grading m) (r : (p1Alg R true).A) {pr : ℤ} (hr : r ∈ (p1Alg R true).grading pr),
      spProjAct R D σ hv F k g (u * Env.pt (p1PinFD R).toDGA r 1) =
        (((m + k) * pr).negOnePow : ℤ) • (p1V R r * spProjAct R D σ hv F k g u) := fun F k u {m} hu r {pr} hr ↦ by
    have hpt : ∀ (p' q' : ℤ) (r' s' : (p1Alg R true).A),
        r' ∈ (p1Alg R true).grading p' → s' ∈ (p1Alg R true).grading q' →
        spProjAct R D σ hv F k g (Env.pt (p1PinFD R).toDGA r' s' * Env.pt (p1PinFD R).toDGA r 1) =
          (((p' + q' + k) * pr).negOnePow : ℤ) •
            (p1V R r * spProjAct R D σ hv F k g (Env.pt (p1PinFD R).toDGA r' s')) :=
      fun p' q' r' s' hr' hs' ↦ by
        rw [Env.pt_mul (p1PinFD R).toDGA hr' hs' hr (SetLike.one_mem_graded _), Units.smul_def,
          map_zsmul, mul_one,
          spProjAct_pt R D σ hv F k g (SetLike.mul_mem_graded hr hr'),
          spProjAct_pt R D σ hv F k g hr', p1V_mul, mul_smul_comm, mul_assoc, dsp_np_add_smul,
          dsp_np_add_smul]
        exact dsp_np_congr_smul ⟨0, by ring⟩ _
    have hdecomp : ∀ (w : (p1Env R).A),
        spProjAct R D σ hv F k g ((DirectSum.decompose (p1Env R).grading w m).1 * Env.pt (p1PinFD R).toDGA r 1) =
          (((m + k) * pr).negOnePow : ℤ) •
            (p1V R r * spProjAct R D σ hv F k g (DirectSum.decompose (p1Env R).grading w m).1) := fun w ↦ by
      induction w using Env.induction_pt (p1PinFD R).toDGA with
      | h0 => simp [map_zero, zero_mul]
      | hadd x y hx hy =>
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, add_mul, map_add, hx, hy, map_add, mul_add, smul_add]
      | hpt p' q' r' s' hr' hs' =>
        by_cases hm' : p' + q' = m
        · subst hm'
          rw [DirectSum.decompose_of_mem_same _ (Env.pt_mem (p1PinFD R).toDGA hr' hs')]
          exact hpt p' q' r' s' hr' hs'
        · rw [DirectSum.decompose_of_mem_ne _ (Env.pt_mem (p1PinFD R).toDGA hr' hs') hm',
            zero_mul, map_zero, mul_zero, smul_zero]
    have := hdecomp u
    rwa [DirectSum.decompose_of_mem_same _ hu] at this
  unfold spProjFox
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := SPIdx)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
  have hfd : (foxDeriv (p1Data R true).toQuiverDGData β (a * b) : (Env.E (p1Data R true).algebra).A) =
    foxDeriv (p1Data R true).toQuiverDGData β a * Env.pt (p1Data R true).algebra 1 b +
    ((p * q).negOnePow : ℤ) • (foxDeriv (p1Data R true).toQuiverDGData β b * Env.pt (p1Data R true).algebra a 1) :=
    foxDeriv_mul (p1Data R true).toQuiverDGData β ha hb
  rw [hfd]
  change spProjAct R D σ hv _ _ g (_ * Env.pt (p1PinFD R).toDGA 1 b +
      ((p * q).negOnePow : ℤ) • (_ * Env.pt (p1PinFD R).toDGA a 1)) = _
  rw [map_add, map_zsmul,
    hact_mulR, hact_mulL _ _ _ (foxDeriv_mem (p1Data R true).toQuiverDGData β hb) a ha,
    dsp_np_add_smul]
  congr 1
  refine dsp_np_congr_smul ⟨p * (q - 1), ?_⟩ _
  change p * q + (q - β.2.2.1.deg + (β.2.2.1.deg - 1)) * p - p =
    p * (q - 1) + p * (q - 1)
  ring

/-- Explicit `P_Δ`-compatible projection datum `spData ⟶ vAlg R` with zero `Classical.choose`. -/
structure SPProjBimMap : Type where
  α : P1Label → SPIdx → (vAlg R).A
  α_mem : ∀ l g, α l g ∈ (vAlg R).grading (l.deg - 1 + (spData R D σ hv).deg g)
  α_vert : ∀ l g, g.vert ≠ l.src → α l g = 0
  α_left : ∀ l g, eV R l.tgt * α l g = α l g
  α_right : ∀ l g, α l g * (spData R D σ hv).f g = α l g
  α_d : ∀ (l : P1Label) (g : SPIdx), g.vert = l.src →
    (vAlg R).d (α l g) - ((l.deg - 1).negOnePow : ℤ) •
        ∑ g' : SPIdx, α l g' * (spData R D σ hv).δ g' g =
      (∑ g' : SPIdx, spPiRaw R D H σ hv hφ l.tgt g' *
        TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) g' g) -
      p1V R (p1ArrowElem R l) * spPiRaw R D H σ hv hφ l.src g -
      spProjFox R D σ hv α ((p1Alg R true).d (p1ArrowElem R l)) g

end ExplicitProj

/-! ## Section 3: The balanced resolution `P_Δ ⊗_A M` and its two quasi-isomorphisms -/

section Bridge

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)
  (σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))) (hv : spDiagHyp R D σ)
  (hφ : PredBasicAgree R D H (σ.comp (p1LocUHom R true)))

/-- Evaluate `Env.E A` into `(SPIdx × SPIdx) → Aᵒᵖ ⊗ V` via `pt a b ↦ (g', g ↦ (-1)^(p * deg g') • (a ⊗ ρ(b)_{g', g}))`. -/
private def evPM (g' g : SPIdx) : (p1Env R).A →ₗ[R] (p1AV R).A :=
  Env.liftE (p1PinFD R).toDGA
    { toFun := fun a ↦
        { toFun := fun b ↦
            tpt (Env.tw (p1PinFD R).toDGA ((spData R D σ hv).deg g') a)
              (TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom b) g' g)
          map_add' := fun b₁ b₂ ↦ by
            have hadd : TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (b₁ + b₂)) g' g =
                TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom b₁) g' g +
                TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom b₂) g' g := by rw [map_add]; rfl
            rw [hadd]; exact tpt_add_right _ _ _
          map_smul' := fun c b ↦ by
            have hsm : TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (c • b)) g' g =
                c • TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom b) g' g := by rw [map_smul]; rfl
            rw [hsm]; exact tpt_smul_right c _ _ }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by
        change tpt (Env.tw (p1PinFD R).toDGA _ (a₁ + a₂)) _ = tpt _ _ + tpt _ _
        rw [map_add, tpt_add_left]
      map_smul' := fun c a ↦ LinearMap.ext fun b ↦ by
        change tpt (Env.tw (p1PinFD R).toDGA _ (c • a)) _ = c • tpt _ _
        rw [map_smul, tpt_smul_left] }

private lemma evPM_pt (g' g : SPIdx) {p : ℤ} {a b : (p1Alg R true).A}
    (ha : a ∈ (p1Alg R true).grading p) :
    evPM R D σ hv g' g (Env.pt (p1PinFD R).toDGA a b) =
      ((p * (spData R D σ hv).deg g').negOnePow : ℤ) •
        tpt a (TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom b) g' g) := by
  unfold evPM; rw [Env.liftE_pt]; dsimp only
  change tpt (Env.tw (p1PinFD R).toDGA ((spData R D σ hv).deg g') a) _ = _
  rw [Env.tw_of_mem (p1PinFD R).toDGA _ ha, tpt_zsmul_left, mul_comm p]

private lemma evPM_pt_zero (g' g : SPIdx) {a : (p1Alg R true).A}
    (ha : a ∈ (p1Alg R true).grading 0) (b : (p1Alg R true).A) :
    evPM R D σ hv g' g (Env.pt (p1PinFD R).toDGA a b) =
      tpt a (TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom b) g' g) := by
  rw [evPM_pt R D σ hv g' g ha, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]

private lemma evPM_mem (g' g : SPIdx) {m : ℤ} {u : (p1Env R).A}
    (hu : u ∈ (p1Env R).grading m) :
    evPM R D σ hv g' g u ∈ (p1AV R).grading (m + (spData R D σ hv).deg g - (spData R D σ hv).deg g') := by
  have h : ∀ (w : (p1Env R).A),
      evPM R D σ hv g' g (DirectSum.decompose (p1Env R).grading w m).1 ∈
        (p1AV R).grading (m + (spData R D σ hv).deg g - (spData R D σ hv).deg g') := fun w ↦ by
    induction w using Env.induction_pt (p1PinFD R).toDGA with
    | h0 => simp [map_zero]
    | hadd x y hx hy =>
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add]; exact add_mem hx hy
    | hpt p q a b ha hb =>
      by_cases hm : p + q = m
      · subst hm
        rw [DirectSum.decompose_of_mem_same _ (Env.pt_mem (p1PinFD R).toDGA ha hb),
          evPM_pt R D σ hv g' g ha]
        refine zsmul_mem ?_ _
        have h := tpt_mem ha ((spRho R D σ hv).map_grading q b hb g' g)
        convert h using 2; ring
      · rw [DirectSum.decompose_of_mem_ne _ (Env.pt_mem (p1PinFD R).toDGA ha hb) hm,
          map_zero]; exact Submodule.zero_mem _
  have := h u
  rwa [DirectSum.decompose_of_mem_same _ hu] at this

private lemma evPM_mul (g' g : SPIdx) (u₁ u₂ : (p1Env R).A) :
    evPM R D σ hv g' g (u₁ * u₂) =
      ∑ gm : SPIdx, evPM R D σ hv g' gm u₁ * evPM R D σ hv gm g u₂ := by
  induction u₁ using Env.induction_pt (p1PinFD R).toDGA generalizing u₂ with
  | h0 => simp [zero_mul, map_zero]
  | hadd x y hx hy =>
    rw [add_mul, map_add, hx, hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun gm _ ↦ by rw [map_add, add_mul]
  | hpt p₁ q₁ a₁ b₁ ha₁ hb₁ =>
  induction u₂ using Env.induction_pt (p1PinFD R).toDGA with
  | h0 => simp [mul_zero, map_zero]
  | hadd x y hx hy =>
    rw [mul_add, map_add, hx, hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun gm _ ↦ by rw [map_add, mul_add]
  | hpt p₂ q₂ a₂ b₂ ha₂ hb₂ =>
    have ha21 : a₂ * a₁ ∈ (p1Alg R true).grading (p₁ + p₂) := by
      have := SetLike.mul_mem_graded ha₂ ha₁; rwa [add_comm] at this
    rw [Env.pt_mul (p1PinFD R).toDGA ha₁ hb₁ ha₂ hb₂, Units.smul_def, map_zsmul,
      evPM_pt R D σ hv g' g ha21, map_mul, dsp_np_add_smul]
    change _ • tpt (a₂ * a₁) (∑ gm : SPIdx,
        TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom b₁) g' gm *
        TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom b₂) gm g) = _
    rw [tpt_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun gm _ ↦ ?_
    rw [evPM_pt R D σ hv g' gm ha₁, evPM_pt R D σ hv gm g ha₂,
      smul_mul_assoc, mul_smul_comm, dsp_np_add_smul,
      tpt_mul ha₁ ((spRho R D σ hv).map_grading _ _ hb₁ g' gm) ha₂ ((spRho R D σ hv).map_grading _ _ hb₂ gm g),
      dsp_np_add_smul]
    exact dsp_np_congr_smul ⟨p₂ * (spData R D σ hv).deg g' - p₂ * (spData R D σ hv).deg gm, by ring⟩ _

set_option maxHeartbeats 400000 in
private lemma evPM_d (g' g : SPIdx) {m : ℤ} {u : (p1Env R).A}
    (hu : u ∈ (p1Env R).grading m) :
    evPM R D σ hv g' g ((p1Env R).d u) =
      (∑ gm : SPIdx, tpt 1 ((spData R D σ hv).δ g' gm) * evPM R D σ hv gm g u) +
      (((spData R D σ hv).deg g').negOnePow : ℤ) • (p1AV R).d (evPM R D σ hv g' g u) -
      (m.negOnePow : ℤ) • ∑ gm : SPIdx, evPM R D σ hv g' gm u * tpt 1 ((spData R D σ hv).δ gm g) := by
  have h : ∀ (w : (p1Env R).A),
      let z := (DirectSum.decompose (p1Env R).grading w m).1
      evPM R D σ hv g' g ((p1Env R).d z) =
        (∑ gm : SPIdx, tpt 1 ((spData R D σ hv).δ g' gm) * evPM R D σ hv gm g z) +
        (((spData R D σ hv).deg g').negOnePow : ℤ) • (p1AV R).d (evPM R D σ hv g' g z) -
        (m.negOnePow : ℤ) • ∑ gm : SPIdx, evPM R D σ hv g' gm z * tpt 1 ((spData R D σ hv).δ gm g) := fun w ↦ by
    induction w using Env.induction_pt (p1PinFD R).toDGA with
    | h0 => simp [map_zero]
    | hadd x y hx hy =>
      dsimp only at hx hy ⊢
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, map_add, hx, hy]
      simp_rw [map_add, mul_add, add_mul, Finset.sum_add_distrib, smul_add]; abel
    | hpt p q a b ha hb =>
      by_cases hm : p + q = m
      · subst hm
        dsimp only
        have hda : (p1PinFD R).toDGA.d a ∈ (p1Alg R true).grading (p + 1) := (p1Alg R true).d_mem p a ha
        rw [DirectSum.decompose_of_mem_same _ (Env.pt_mem (p1PinFD R).toDGA ha hb),
          Env.pt_d (p1PinFD R).toDGA ha b, map_add, map_zsmul,
          evPM_pt R D σ hv g' g hda,
          evPM_pt R D σ hv g' g ha, dsp_np_add_smul,
          show evPM R D σ hv g' g (Env.pt (p1PinFD R).toDGA a b) = _ from evPM_pt R D σ hv g' g ha,
          map_zsmul, tpt_d ha]
        have hρd := congrArg (fun M : TwistEnd.Mat (spData R D σ hv) ↦ TwistEnd.val (spData R D σ hv) M g' g)
          (show TwistEnd.dLin (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom b) =
            (spRho R D σ hv).toAlgebraHom ((p1PinFD R).toDGA.d b) from ((spRho R D σ hv).map_d b).symm)
        rw [TwistEnd.val_dLin_homog (spData R D σ hv) ((spRho R D σ hv).map_grading q b hb)] at hρd
        rw [← hρd]
        simp only [tpt_sub_right, tpt_add_right, tpt_sum_right, tpt_zsmul_right,
          smul_sub, smul_add, Finset.smul_sum]
        have hS1 : ∑ gm : SPIdx, tpt 1 ((spData R D σ hv).δ g' gm) *
            evPM R D σ hv gm g (Env.pt (p1PinFD R).toDGA a b) =
            ∑ gm : SPIdx, ((p + p * (spData R D σ hv).deg g').negOnePow : ℤ) •
              tpt a ((spData R D σ hv).δ g' gm *
                TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom b) gm g) := by
          refine Finset.sum_congr rfl fun gm _ ↦ ?_
          rw [evPM_pt R D σ hv gm g ha, mul_smul_comm,
            tpt_mul_of_left_zero (SetLike.one_mem_graded _) ((spData R D σ hv).δ_mem g' gm)
              ha ((spRho R D σ hv).map_grading q b hb gm g),
            mul_one, dsp_np_add_smul]
          exact dsp_np_congr_smul ⟨p * (spData R D σ hv).deg gm - p * (spData R D σ hv).deg g', by ring⟩ _
        have hS2 : ∑ gm : SPIdx, (((p + q).negOnePow : ℤ) •
            (evPM R D σ hv g' gm (Env.pt (p1PinFD R).toDGA a b) * tpt 1 ((spData R D σ hv).δ gm g))) =
            ∑ gm : SPIdx, (((p + q) + p * (spData R D σ hv).deg g').negOnePow : ℤ) •
              tpt a (TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom b) g' gm *
                (spData R D σ hv).δ gm g) := by
          refine Finset.sum_congr rfl fun gm _ ↦ ?_
          rw [evPM_pt R D σ hv g' gm ha, smul_mul_assoc, tpt_mul_tpt_one, dsp_np_add_smul]
        rw [hS1, hS2]
        simp_rw [dsp_np_add_smul]
        rw [show (p + 1) * (spData R D σ hv).deg g' =
              (spData R D σ hv).deg g' + p * (spData R D σ hv).deg g' by ring,
          show p + p * (spData R D σ hv).deg g' + (spData R D σ hv).deg g' =
              (spData R D σ hv).deg g' + (p * (spData R D σ hv).deg g' + p) by ring,
          show p + p * (spData R D σ hv).deg g' + q =
              p + q + p * (spData R D σ hv).deg g' by ring]
        change _ + (_ + _ - _) = _ + (_ + _) - _
        exact (show ∀ x y z w : (p1AV R).A, x + (y + z - w) = y + (x + z) - w from
          fun _ _ _ _ ↦ by abel) _ _ _ _
      · dsimp only
        rw [DirectSum.decompose_of_mem_ne _ (Env.pt_mem (p1PinFD R).toDGA ha hb) hm,
          map_zero, map_zero, map_zero, smul_zero, add_zero]
        simp [mul_zero, zero_mul]
  have := h u
  rwa [DirectSum.decompose_of_mem_same _ hu] at this

private abbrev PMIdx : Type := { p : P1DiagIdx × SPIdx // p.2.vert = p1DiagRightV p.1 }

private lemma evPM_eP1_idem (v w : Fin 8) (g' g : SPIdx) :
    evPM R D σ hv g' g (Env.pt (p1PinFD R).toDGA ((p1PinFD R).idem v) ((p1PinFD R).idem w)) =
      if g' = g ∧ g.vert = w then tpt (eP1 (withPin := true) R v) ((spData R D σ hv).f g) else 0 := by
  have hve : (p1PinFD R).idem v = eP1 (withPin := true) R v := rfl
  have hwe : (p1PinFD R).idem w = eP1 (withPin := true) R w := rfl
  rw [hve, hwe, evPM_pt_zero R D σ hv g' g (eP1_mem R v), spRho_idem R D σ hv w g' g]
  by_cases h1 : g' = g ∧ g.vert = w
  · rcases h1 with ⟨rfl, hg⟩; rw [if_pos ⟨rfl, hg⟩, if_pos ⟨rfl, hg⟩]
  · rw [if_neg h1, if_neg (by rintro ⟨rfl, hg⟩; exact h1 ⟨rfl, hg⟩), tpt_zero_right]

private lemma evPM_delta_left_right (s' s : P1DiagIdx) (g' g : SPIdx)
    (hg' : g'.vert = p1DiagRightV s') (hg : g.vert = p1DiagRightV s) :
    tpt (eP1 (withPin := true) R (p1DiagLeftV s')) ((spData R D σ hv).f g') *
        evPM R D σ hv g' g ((p1DiagResData R).δ s' s) =
      evPM R D σ hv g' g ((p1DiagResData R).δ s' s) ∧
    evPM R D σ hv g' g ((p1DiagResData R).δ s' s) *
        tpt (eP1 (withPin := true) R (p1DiagLeftV s)) ((spData R D σ hv).f g) =
      evPM R D σ hv g' g ((p1DiagResData R).δ s' s) := by
  constructor
  · have h := congrArg (evPM R D σ hv g' g) ((p1DiagResData R).δ_left s' s)
    rw [p1DiagResData_f, evPM_mul] at h
    rw [Finset.sum_eq_single g' (fun gm _ hgm ↦ by
          rw [evPM_eP1_idem, ite_eq_right (fun hc ↦ hgm hc.1.symm), zero_mul]) (by simp),
      evPM_eP1_idem, ite_eq_left ⟨rfl, hg'⟩] at h
    exact h
  · have h := congrArg (evPM R D σ hv g' g) ((p1DiagResData R).δ_right s' s)
    rw [p1DiagResData_f, evPM_mul] at h
    rw [Finset.sum_eq_single g (fun gm _ hgm ↦ by
          rw [evPM_eP1_idem, ite_eq_right (fun hc ↦ hgm hc.1), mul_zero]) (by simp),
      evPM_eP1_idem, ite_eq_left ⟨rfl, hg⟩] at h
    exact h

private lemma evPM_delta_eq_zero_of_ne (s' s : P1DiagIdx) (g' g : SPIdx)
    (h : g'.vert ≠ p1DiagRightV s' ∨ g.vert ≠ p1DiagRightV s) :
    evPM R D σ hv g' g ((p1DiagResData R).δ s' s) = 0 := by
  rcases h with h' | h
  · have he := congrArg (evPM R D σ hv g' g) ((p1DiagResData R).δ_left s' s)
    rw [p1DiagResData_f, evPM_mul] at he
    rw [← he]; exact Finset.sum_eq_zero fun gm _ ↦ by
      rw [evPM_eP1_idem, ite_eq_right (by rintro ⟨rfl, hv'⟩; exact h' hv'), zero_mul]
  · have he := congrArg (evPM R D σ hv g' g) ((p1DiagResData R).δ_right s' s)
    rw [p1DiagResData_f, evPM_mul] at he
    rw [← he]; exact Finset.sum_eq_zero fun gm _ ↦ by
      rw [evPM_eP1_idem, ite_eq_right (fun hc ↦ h hc.2), mul_zero]

private lemma eP1_mul_self_true (v : Fin 8) :
    eP1 (withPin := true) R v * eP1 (withPin := true) R v = eP1 (withPin := true) R v :=
  eP1_idem (R := R) (withPin := true) v

private lemma evPM_mul_tpt_eP1 (s' s : P1DiagIdx) (g' g : SPIdx) (v : (vAlg R).A) :
    evPM R D σ hv g' g ((p1DiagResData R).δ s' s) * tpt (eP1 (withPin := true) R (p1DiagLeftV s)) v =
      evPM R D σ hv g' g ((p1DiagResData R).δ s' s) * tpt 1 v := by
  have h := congrArg (evPM R D σ hv g' g) ((p1DiagResData R).δ_right s' s)
  rw [p1DiagResData_f] at h
  have htr : ∀ (u : (p1Env R).A) (e : Fin 8),
      evPM R D σ hv g' g (u * Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R e) 1) *
          tpt (eP1 (withPin := true) R e) v =
        evPM R D σ hv g' g (u * Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R e) 1) * tpt 1 v :=
    fun u e ↦ by
      rw [evPM_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun gm _ ↦ ?_
      have h1 : (spRho R D σ hv).toAlgebraHom (1 : (p1Alg R true).A) = 1 :=
        (spRho R D σ hv).toAlgebraHom.map_one'
      have hval : TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (1 : (p1Alg R true).A)) gm g =
          if gm = g then (spData R D σ hv).f g else 0 := by
        rw [h1]; change Matrix.diagonal (spData R D σ hv).f gm g = _
        rw [Matrix.diagonal_apply (spData R D σ hv).f gm g]; split_ifs with h <;> simp [h]
      rw [mul_assoc, mul_assoc, evPM_pt_zero R D σ hv gm g (eP1_mem R e) 1, hval]
      split_ifs
      · rw [tpt_mul_of_zero (eP1_mem R e) ((spData R D σ hv).f_mem g),
          tpt_mul_of_zero (eP1_mem R e) ((spData R D σ hv).f_mem g), eP1_mul_self_true, one_mul]
      · simp [tpt_zero_right]
  have hf : (p1DiagResData R).δ s' s =
      ((p1DiagResData R).δ s' s) * Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R (p1DiagLeftV s)) 1 := by
    have := (p1DiagResData R).δ_right s' s
    rw [p1DiagResData_f] at this
    calc (p1DiagResData R).δ s' s
        = (p1DiagResData R).δ s' s * Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R (p1DiagLeftV s))
            (eP1 (withPin := true) R (p1DiagRightV s)) := this.symm
      _ = (p1DiagResData R).δ s' s *
            (Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R (p1DiagLeftV s))
              (eP1 (withPin := true) R (p1DiagRightV s)) *
             Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R (p1DiagLeftV s)) 1) := by
          rw [Env.pt_mul (p1PinFD R).toDGA (eP1_mem R _) (eP1_mem R _) (eP1_mem R _) (SetLike.one_mem_graded _),
            eP1_mul_self_true, mul_one]; simp
      _ = _ := by
        rw [← mul_assoc]
        exact congrArg (· * _) this
  rw [hf]; exact htr _ _

private lemma tpt_eP1_mul_evPM (s' s : P1DiagIdx) (g' g : SPIdx) (v : (vAlg R).A) :
    tpt (eP1 (withPin := true) R (p1DiagLeftV s')) v * evPM R D σ hv g' g ((p1DiagResData R).δ s' s) =
      tpt 1 v * evPM R D σ hv g' g ((p1DiagResData R).δ s' s) := by
  have hf : (p1DiagResData R).δ s' s =
      Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R (p1DiagLeftV s')) 1 * (p1DiagResData R).δ s' s := by
    have := (p1DiagResData R).δ_left s' s
    rw [p1DiagResData_f] at this
    calc (p1DiagResData R).δ s' s
        = Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R (p1DiagLeftV s'))
            (eP1 (withPin := true) R (p1DiagRightV s')) * (p1DiagResData R).δ s' s := this.symm
      _ = (Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R (p1DiagLeftV s')) 1 *
            Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R (p1DiagLeftV s'))
              (eP1 (withPin := true) R (p1DiagRightV s'))) * (p1DiagResData R).δ s' s := by
          rw [Env.pt_mul (p1PinFD R).toDGA (eP1_mem R _) (SetLike.one_mem_graded _) (eP1_mem R _) (eP1_mem R _),
            eP1_mul_self_true, one_mul]; simp
      _ = _ := by
        rw [mul_assoc]
        exact congrArg (_ * ·) this
  rw [hf, evPM_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun gm _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, evPM_pt_zero R D σ hv g' gm (eP1_mem R _) 1]
  induction v using DirectSum.Decomposition.inductionOn (vAlg R).grading with
  | zero => simp [tpt_zero_right]
  | add v₁ v₂ h₁ h₂ => simp only [tpt_add_right, add_mul, h₁, h₂]
  | @homogeneous q v =>
  rw [tpt_mul_of_left_zero (eP1_mem R _) v.2 (eP1_mem R _) ((spRho R D σ hv).map_grading 0 1 (SetLike.one_mem_graded _) g' gm),
    tpt_mul_of_left_zero (SetLike.one_mem_graded _) v.2 (eP1_mem R _) ((spRho R D σ hv).map_grading 0 1 (SetLike.one_mem_graded _) g' gm),
    eP1_mul_self_true, mul_one]

private lemma tpt_eP1_idem_left {R : Type} [CommRing R] {v : Fin 8} {x : (vAlg R).A}
    (hx : x ∈ (vAlg R).grading 0) (hid : x * x = x) :
    tpt (eP1 (withPin := true) R v) x * tpt (eP1 (withPin := true) R v) x =
      tpt (eP1 (withPin := true) R v) x := by
  rw [tpt_mul_of_zero (eP1_mem R v) hx, eP1_mul_self_true, hid]

set_option maxHeartbeats 800000 in
/-- The balanced tensor resolution `P_Δ ⊗_A M` as a `TwistCol.Data` over `p1AV R = Aᵒᵖ ⊗ V`. -/
private def pmData : TwistCol.Data (p1AV R) PMIdx where
  deg p := (p1DiagResData R).deg p.1.1 + (spData R D σ hv).deg p.1.2
  f p := tpt (eP1 (withPin := true) R (p1DiagLeftV p.1.1)) ((spData R D σ hv).f p.1.2)
  f_mem p := by simpa using tpt_mem (eP1_mem R _) ((spData R D σ hv).f_mem p.1.2)
  f_idem p := tpt_eP1_idem_left ((spData R D σ hv).f_mem p.1.2) ((spData R D σ hv).f_idem p.1.2)
  f_d p := by rw [tpt_d_of_left_zero (eP1_mem R _) (eP1_d_true _), (spData R D σ hv).f_d, tpt_zero_right]
  δ x y :=
    evPM R D σ hv x.1.2 y.1.2 ((p1DiagResData R).δ x.1.1 y.1.1) +
      if x.1.1 = y.1.1 then
        sgn (p1DiagResData R) y.1.1 •
          tpt (eP1 (withPin := true) R (p1DiagLeftV y.1.1)) ((spData R D σ hv).δ x.1.2 y.1.2)
      else 0
  δ_mem x y := by
    refine add_mem ?_ ?_
    · have h := evPM_mem R D σ hv x.1.2 y.1.2 ((p1DiagResData R).δ_mem x.1.1 y.1.1)
      convert h using 2; ring
    · split_ifs with hs
      · rw [hs]; refine zsmul_mem ?_ _
        have h := tpt_mem (R := R) (eP1_mem R (p1DiagLeftV y.1.1)) ((spData R D σ hv).δ_mem x.1.2 y.1.2)
        convert h using 2; ring
      · exact Submodule.zero_mem _
  δ_left x y := by
    rw [mul_add, (evPM_delta_left_right R D σ hv x.1.1 y.1.1 x.1.2 y.1.2 x.2 y.2).1]
    congr 1; split_ifs with hs
    · rw [hs, mul_smul_comm, tpt_mul_of_zero (eP1_mem R _) ((spData R D σ hv).f_mem _),
        eP1_mul_self_true, (spData R D σ hv).δ_left]
    · exact mul_zero _
  δ_right x y := by
    rw [add_mul, (evPM_delta_left_right R D σ hv x.1.1 y.1.1 x.1.2 y.1.2 x.2 y.2).2]
    congr 1; split_ifs with hs
    · rw [smul_mul_assoc]; congr 1
      rw [tpt_mul_of_left_zero (eP1_mem R _) ((spData R D σ hv).δ_mem _ _) (eP1_mem R _)
        ((spData R D σ hv).f_mem _), eP1_mul_self_true, (spData R D σ hv).δ_right]; simp
    · exact zero_mul _
  mc x y := by
    rcases x with ⟨⟨s', g'⟩, hx⟩; rcases y with ⟨⟨s, g⟩, hy⟩
    let d1 (a b : P1DiagIdx × SPIdx) : (p1AV R).A := evPM R D σ hv a.2 b.2 ((p1DiagResData R).δ a.1 b.1)
    let d2 (a b : P1DiagIdx × SPIdx) : (p1AV R).A :=
      if a.1 = b.1 then sgn (p1DiagResData R) b.1 •
        tpt (eP1 (withPin := true) R (p1DiagLeftV b.1)) ((spData R D σ hv).δ a.2 b.2) else 0
    have hd11 : ∑ m : PMIdx, d1 (s', g') m.1 * d1 m.1 (s, g) =
        ∑ sm : P1DiagIdx, evPM R D σ hv g' g ((p1DiagResData R).δ s' sm * (p1DiagResData R).δ sm s) := by
      have hs := (sum_subtype_of_zero (fun m : P1DiagIdx × SPIdx ↦ m.2.vert = p1DiagRightV m.1)
        (fun m ↦ d1 (s', g') m * d1 m (s, g))
        fun m hm ↦ by rw [show d1 m (s, g) = 0 from evPM_delta_eq_zero_of_ne R D σ hv _ _ _ _ (Or.inl hm), mul_zero]).symm
      exact hs.trans (by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun sm _ ↦
          (evPM_mul R D σ hv g' g ((p1DiagResData R).δ s' sm) ((p1DiagResData R).δ sm s)).symm)
    have hd12 : ∑ m : PMIdx, d1 (s', g') m.1 * d2 m.1 (s, g) =
        sgn (p1DiagResData R) s • ∑ gm : SPIdx, d1 (s', g') (s, gm) * tpt 1 ((spData R D σ hv).δ gm g) := by
      rw [(sum_subtype_of_zero (fun m : P1DiagIdx × SPIdx ↦ m.2.vert = p1DiagRightV m.1)
        (fun m ↦ d1 (s', g') m * d2 m (s, g))
        fun m hm ↦ by rw [show d1 (s', g') m = 0 from evPM_delta_eq_zero_of_ne R D σ hv _ _ _ _ (Or.inr hm), zero_mul]).symm,
        Fintype.sum_prod_type, Finset.sum_eq_single s (fun sm _ hsm ↦
          Finset.sum_eq_zero fun gm _ ↦ by dsimp only [d2]; rw [ite_eq_right hsm, mul_zero]) (by simp),
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun gm _ ↦ by
        dsimp only [d2]; rw [ite_eq_left rfl, mul_smul_comm]; congr 1
        exact evPM_mul_tpt_eP1 R D σ hv s' s g' gm _
    have hd21 : ∑ m : PMIdx, d2 (s', g') m.1 * d1 m.1 (s, g) =
        sgn (p1DiagResData R) s' • ∑ gm : SPIdx, tpt 1 ((spData R D σ hv).δ g' gm) * d1 (s', gm) (s, g) := by
      rw [(sum_subtype_of_zero (fun m : P1DiagIdx × SPIdx ↦ m.2.vert = p1DiagRightV m.1)
        (fun m ↦ d2 (s', g') m * d1 m (s, g))
        fun m hm ↦ by rw [show d1 m (s, g) = 0 from evPM_delta_eq_zero_of_ne R D σ hv _ _ _ _ (Or.inl hm), mul_zero]).symm,
        Fintype.sum_prod_type, Finset.sum_eq_single s' (fun sm _ hsm ↦
          Finset.sum_eq_zero fun gm _ ↦ by dsimp only [d2]; rw [ite_eq_right hsm.symm, zero_mul]) (by simp),
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun gm _ ↦ by
        dsimp only [d2]; rw [ite_eq_left rfl, smul_mul_assoc]; congr 1
        exact tpt_eP1_mul_evPM R D σ hv s' s gm g _
    have hd22 : ∑ m : PMIdx, d2 (s', g') m.1 * d2 m.1 (s, g) =
        if s' = s then ∑ gm : SPIdx, tpt (eP1 (withPin := true) R (p1DiagLeftV s))
          ((spData R D σ hv).δ g' gm * (spData R D σ hv).δ gm g) else 0 := by
      rw [(sum_subtype_of_zero (fun m : P1DiagIdx × SPIdx ↦ m.2.vert = p1DiagRightV m.1)
        (fun m ↦ d2 (s', g') m * d2 m (s, g))
        fun m hm ↦ by
          dsimp only [d2]; split_ifs with h1 h2
          · rw [h2] at hm
            rw [sp_delta_ne_vert R D σ hv (fun heq ↦ hm (heq.trans hy)), tpt_zero_right, smul_zero, mul_zero]
          · exact mul_zero _
          · exact zero_mul _
          · exact mul_zero _).symm, Fintype.sum_prod_type]
      by_cases hs : s' = s
      · subst hs; rw [ite_eq_left rfl, Finset.sum_eq_single s' (fun sm _ hsm ↦
          Finset.sum_eq_zero fun gm _ ↦ by dsimp only [d2]; rw [ite_eq_right hsm, mul_zero]) (by simp)]
        refine Finset.sum_congr rfl fun gm _ ↦ ?_
        dsimp only [d2]; rw [if_pos rfl, if_pos rfl, sgn, smul_mul_assoc,
          show (((p1DiagResData R).deg s').negOnePow : ℤ) •
              (tpt (eP1 (withPin := true) R (p1DiagLeftV s')) ((spData R D σ hv).δ g' gm) *
                (((p1DiagResData R).deg s').negOnePow : ℤ) •
                  tpt (eP1 (withPin := true) R (p1DiagLeftV s')) ((spData R D σ hv).δ gm g)) =
            (((p1DiagResData R).deg s').negOnePow : ℤ) • (((p1DiagResData R).deg s').negOnePow : ℤ) •
              (tpt (eP1 (withPin := true) R (p1DiagLeftV s')) ((spData R D σ hv).δ g' gm) *
                tpt (eP1 (withPin := true) R (p1DiagLeftV s')) ((spData R D σ hv).δ gm g)) by
            rw [mul_smul_comm],
          dsp_np_sq_smul, tpt_mul_of_left_zero (eP1_mem R _) ((spData R D σ hv).δ_mem _ _)
            (eP1_mem R _) ((spData R D σ hv).δ_mem _ _), eP1_mul_self_true]; simp
      · rw [ite_eq_right hs]; refine Finset.sum_eq_zero fun sm _ ↦ Finset.sum_eq_zero fun gm _ ↦ ?_
        dsimp only [d2]; split_ifs with h1 h2
        · exact absurd (h1.trans h2) hs
        · exact mul_zero _
        · exact zero_mul _
        · exact mul_zero _
    change (∑ m : PMIdx, (d1 (s', g') m.1 + d2 (s', g') m.1) * (d1 m.1 (s, g) + d2 m.1 (s, g))) +
      (((p1DiagResData R).deg s' + (spData R D σ hv).deg g').negOnePow : ℤ) •
        (p1AV R).d (d1 (s', g') (s, g) + d2 (s', g') (s, g)) = 0
    have hexp : ∑ m : PMIdx, (d1 (s', g') m.1 + d2 (s', g') m.1) * (d1 m.1 (s, g) + d2 m.1 (s, g)) =
        (∑ m : PMIdx, d1 (s', g') m.1 * d1 m.1 (s, g)) +
        (∑ m : PMIdx, d1 (s', g') m.1 * d2 m.1 (s, g)) +
        (∑ m : PMIdx, d2 (s', g') m.1 * d1 m.1 (s, g)) +
        (∑ m : PMIdx, d2 (s', g') m.1 * d2 m.1 (s, g)) := by
      simp_rw [add_mul, mul_add, Finset.sum_add_distrib]; abel
    rw [hexp, hd11, hd12, hd21, hd22, map_add, smul_add]
    have hmcP := congrArg (evPM R D σ hv g' g) ((p1DiagResData R).mc s' s)
    rw [map_add, map_sum, map_zsmul, map_zero,
      evPM_d R D σ hv g' g ((p1DiagResData R).δ_mem s' s)] at hmcP
    have hpart1 : (∑ sm : P1DiagIdx, evPM R D σ hv g' g ((p1DiagResData R).δ s' sm * (p1DiagResData R).δ sm s)) +
        sgn (p1DiagResData R) s • (∑ gm : SPIdx, d1 (s', g') (s, gm) * tpt 1 ((spData R D σ hv).δ gm g)) +
        sgn (p1DiagResData R) s' • (∑ gm : SPIdx, tpt 1 ((spData R D σ hv).δ g' gm) * d1 (s', gm) (s, g)) +
        (((p1DiagResData R).deg s' + (spData R D σ hv).deg g').negOnePow : ℤ) • (p1AV R).d (d1 (s', g') (s, g)) = 0 := by
      rw [← hmcP]; dsimp only [d1]; simp_rw [sgn, smul_sub, smul_add, dsp_np_add_smul]
      have ha : (((p1DiagResData R).deg s' + ((p1DiagResData R).deg s - (p1DiagResData R).deg s' + 1)).negOnePow : ℤ) =
          -(((p1DiagResData R).deg s).negOnePow : ℤ) := by
        rw [show (p1DiagResData R).deg s' + ((p1DiagResData R).deg s - (p1DiagResData R).deg s' + 1) =
          1 + (p1DiagResData R).deg s by ring, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul,
          Units.val_neg, Units.val_one, neg_one_mul]
      rw [ha, neg_zsmul, sub_neg_eq_add]; abel
    have hpart2 : (if s' = s then ∑ gm : SPIdx, tpt (eP1 (withPin := true) R (p1DiagLeftV s))
          ((spData R D σ hv).δ g' gm * (spData R D σ hv).δ gm g) else 0) +
        (((p1DiagResData R).deg s' + (spData R D σ hv).deg g').negOnePow : ℤ) • (p1AV R).d (d2 (s', g') (s, g)) = 0 := by
      dsimp only [d2]; split_ifs with hs
      · subst hs; rw [sgn, map_zsmul, dsp_np_add_smul,
          tpt_d_of_left_zero (eP1_mem R _) (eP1_d_true _),
          dsp_np_congr_smul ⟨(p1DiagResData R).deg s', by ring⟩ (b := (spData R D σ hv).deg g'),
          ← tpt_zsmul_right, ← tpt_sum_right, ← tpt_add_right]
        exact (congrArg (tpt (eP1 (withPin := true) R (p1DiagLeftV s'))) ((spData R D σ hv).mc g' g)).trans (tpt_zero_right _)
      · rw [map_zero, smul_zero, add_zero]
    rw [show ∀ a b c d e f : (p1AV R).A, a + b + c + d + (e + f) = (a + b + c + e) + (d + f) from
      fun _ _ _ _ _ _ ↦ by abel, hpart1, hpart2, add_zero]

private abbrev pmMod := TwistCol.module (pmData (R := R) (D := D) (σ := σ) (hv := hv))
private abbrev regPhiMod := toTensorModule (p1Alg R true) (vAlg R) (regular (p1LocVHom R true))
private abbrev spBimMod := toTensorModule (p1Alg R true) (vAlg R) (TwistEnd.bimodule (spData R D σ hv) (spRho R D σ hv))

private def twistColOfGen {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data A ι)
    {M : DifferentialGradedModule.{0, 0, 0} A} (v : ι → M.M)
    (hv_mem : ∀ i, v i ∈ M.grading (T.deg i))
    (hv_d : ∀ i, M.d (v i) = ∑ j : ι, ((op (T.δ j i)) • (v j))) :
    TwistCol.module T ⟶ M where
  toFun :=
    { toFun := fun x ↦ ∑ i : ι, HSMul.hSMul (β := M.M) (op (TwistCol.ent T x i)) (v i)
      map_add' := fun x y ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [TwistCol.ent_add, Pi.add_apply, op_add, add_smul]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        change op (c • TwistCol.ent T x i) • v i = c • (op (TwistCol.ent T x i) • v i)
        rw [op_smul, smul_assoc] }
  map_smul := fun x a ↦ by
    change ∑ i : ι, _ = op a • ∑ i : ι, _
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TwistCol.ent_smul, op_mul, mul_smul]
  map_grading := fun m x hx ↦ by
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have h := M.smul_mem (T.deg i) (m - T.deg i) (v i) (TwistCol.ent T x i) (hv_mem i) (hx i)
    rwa [add_sub_cancel] at h
  map_d := LinearMap.ext fun x ↦ by
    change ∑ j : ι, op (TwistCol.ent T ((TwistCol.module T).d x) j) • v j =
      M.d (∑ i : ι, op (TwistCol.ent T x i) • v i)
    rw [map_sum]
    have hl : ∀ j : ι, op (TwistCol.ent T ((TwistCol.module T).d x) j) • v j =
        (∑ i : ι, op (TwistCol.ent T x i) • (op (T.δ j i) • v j)) +
        (sgn T j : ℤ) • (op (A.d (TwistCol.ent T x j)) • v j) := fun j ↦ by
      rw [TwistCol.ent_d, op_add, add_smul, op_sum]
      congr 1
      · rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ ↦ by rw [op_mul, mul_smul]
      · rw [op_zsmul, smul_assoc]
    have hr : ∀ i : ι, M.d (op (TwistCol.ent T x i) • v i) =
        (∑ j : ι, op (TwistCol.ent T x i) • (op (T.δ j i) • v j)) +
        (sgn T i : ℤ) • (op (A.d (TwistCol.ent T x i)) • v i) := fun i ↦ by
      have hd : ∀ (a : A.A), M.d (op a • v i) =
          op a • M.d (v i) + (sgn T i : ℤ) • (op (A.d a) • v i) := fun a ↦ by
        induction a using DirectSum.Decomposition.inductionOn A.grading with
        | zero => simp [op_zero, zero_smul, map_zero]
        | add a₁ a₂ h₁ h₂ =>
          simp only [op_add, add_smul, map_add, h₁, h₂, smul_add]; abel
        | @homogeneous q a => exact M.leibniz (T.deg i) q (v i) a.1 (hv_mem i) a.2
      rw [hd, hv_d i, Finset.smul_sum]
    simp_rw [hl, hr, Finset.sum_add_distrib]
    congr 1; exact Finset.sum_comm

private lemma twistColOfGen_gen {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data A ι)
    {M : DifferentialGradedModule.{0, 0, 0} A} (v : ι → M.M)
    (hv_mem : ∀ i, v i ∈ M.grading (T.deg i))
    (hv_idem : ∀ i, ((op (T.f i)) • (v i)) = v i)
    (hv_d : ∀ i, M.d (v i) = ∑ j : ι, ((op (T.δ j i)) • (v j))) (i : ι) :
    (twistColOfGen T v hv_mem hv_d).toFun (TwistCol.gen T i) = v i := by
  change ∑ j : ι, op (TwistCol.ent T (TwistCol.gen T i) j) • v j = v i
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [TwistCol.ent_gen, Pi.single_eq_of_ne hj, op_zero, zero_smul]) (by simp),
    TwistCol.ent_gen, Pi.single_eq_same]
  exact hv_idem i

set_option maxHeartbeats 800000 in
/-- Right `p1AV R`-module map `P_Δ ⊗_A M ⟶ V` from a `SPProjBimMap`. -/
private def pmQ1 (P : SPProjBimMap R D H σ hv hφ) : pmMod R D σ hv ⟶ regPhiMod R :=
  let val (x : PMIdx) : (regPhiMod R).M :=
    (regToTensorEquiv (vAlg R)).symm (match x.1.1 with
      | .inl v => spPiRaw R D H σ hv hφ v x.1.2
      | .inr α => P.α (p1LabelEquivArrow.symm α) x.1.2)
  twistColOfGen (pmData (R := R) (D := D) (σ := σ) (hv := hv)) val
    (fun x ↦ by
      rcases x with ⟨⟨v | α, g⟩, hx⟩
      · exact show spPiRaw R D H σ hv hφ v g ∈ (vAlg R).grading (0 + (spData R D σ hv).deg g) by
          rw [zero_add]; exact spPiRaw_mem R D H σ hv hφ v g
      · exact P.α_mem (p1LabelEquivArrow.symm α) g)
    (fun y ↦ by
      have hact : ∀ (F : SPIdx → (vAlg R).A) (k : ℤ)
          (hF : ∀ g, F g ∈ (vAlg R).grading (k + (spData R D σ hv).deg g))
          (u : (p1Env R).A) (g' g : SPIdx),
          HSMul.hSMul (β := (regPhiMod R).M) (op (evPM R D σ hv g' g u)) ((regToTensorEquiv (vAlg R)).symm (F g')) =
            (regToTensorEquiv (vAlg R)).symm
              (spProjAct R D σ hv (fun x ↦ if x = g' then F g' else 0) k g u) := fun F k hF u g' g ↦ by
        induction u using Env.induction_pt (p1PinFD R).toDGA with
        | h0 => rw [map_zero, map_zero, map_zero, op_zero]; exact zero_smul _ _
        | hadd u₁ u₂ h₁ h₂ =>
          rw [map_add, MulOpposite.op_add, map_add, map_add, ← h₁, ← h₂]
          exact add_smul _ _ _
        | hpt p q a b ha hb =>
          rw [evPM_pt R D σ hv g' g ha, op_zsmul,
            show ((_ • _) • _) = _ • (_ • _) from smul_assoc _ _ _,
            regPhi_act_tpt ha (hF g'),
            show ((p * (spData R D σ hv).deg g').negOnePow : ℤ) • (regToTensorEquiv (vAlg R)).symm _ =
              (regToTensorEquiv (vAlg R)).symm (((p * (spData R D σ hv).deg g').negOnePow : ℤ) • _) from
                (map_zsmul (regToTensorEquiv (vAlg R)).symm _ _).symm,
            dsp_np_add_smul, spProjAct_pt R D σ hv _ k g ha,
            Finset.sum_eq_single g' (fun x _ hx ↦ by rw [ite_eq_right hx, zero_mul]) (by simp),
            ite_eq_left rfl, mul_assoc]
          congr 1; exact dsp_np_congr_smul ⟨p * (spData R D σ hv).deg g', by ring⟩ _
      have hact_sum : ∀ (F : SPIdx → (vAlg R).A) (k : ℤ) (r : Fin 8)
          (hF : ∀ g, F g ∈ (vAlg R).grading (k + (spData R D σ hv).deg g))
          (hFv : ∀ g, g.vert ≠ r → F g = 0) (u : (p1Env R).A) (g : SPIdx),
          ∑ g' : SPIdx, HSMul.hSMul (β := (regPhiMod R).M) (op (evPM R D σ hv g' g u)) ((regToTensorEquiv (vAlg R)).symm (F g')) =
            (regToTensorEquiv (vAlg R)).symm (spProjAct R D σ hv F k g u) := fun F k r hF hFv u g ↦ by
        simp_rw [hact F k hF u _ g]
        rw [← map_sum (regToTensorEquiv (vAlg R)).symm]; congr 1
        induction u using Env.induction_pt (p1PinFD R).toDGA with
        | h0 => simp [map_zero]
        | hadd u₁ u₂ h₁ h₂ => simp only [map_add, Finset.sum_add_distrib, h₁, h₂]
        | hpt p q a b ha hb =>
          simp_rw [spProjAct_pt R D σ hv _ k g ha, ← Finset.smul_sum, ← Finset.mul_sum]
          refine congrArg (fun z ↦ ((p * k).negOnePow : ℤ) • (p1V R a * z)) ?_
          refine Finset.sum_congr rfl fun g' _ ↦ ?_
          rw [Finset.sum_eq_single g' (fun x _ hx ↦ by rw [ite_eq_right hx, zero_mul]) (by simp), ite_eq_left rfl]
      rcases y with ⟨⟨v | α, g⟩, hy⟩
      · change (regToTensorEquiv (vAlg R)).symm ((vAlg R).d (spPiRaw R D H σ hv hφ v g)) = _
        rw [spPiRaw_chain R D H σ hv hφ v g,
          sum_subtype_of_zero (fun g' : SPIdx ↦ g'.vert = v)
            (fun g' ↦ spPiRaw R D H σ hv hφ v g' * (spData R D σ hv).δ g' g) (fun g' hg' ↦ by
            rw [spPiRaw_eq_zero_of_ne R D H σ hv hφ hg', zero_mul])]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x : PMIdx ↦ x.1.1 = .inl v))
          (fun x _ hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            change ((op (evPM _ _ _ _ _ _ 0 + if x.1.1 = .inl v then _ else 0)) • _) = 0
            rw [map_zero, ite_eq_right hx, add_zero, op_zero, zero_smul])]
        rw [map_sum (regToTensorEquiv (vAlg R)).symm]
        refine Finset.sum_bij (fun g' _ ↦ ⟨(.inl v, g'.1), g'.2⟩)
          (fun g' _ ↦ by simp) (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun p : PMIdx ↦ p.1.2) h))
          (fun ⟨⟨s, g'⟩, hg'⟩ hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            subst hx; exact ⟨⟨g', hg'⟩, Finset.mem_univ _, rfl⟩)
          (fun g' _ ↦ ?_)
        change _ = ((op (evPM _ _ _ _ _ _ 0 +
          if (.inl v : P1DiagIdx) = .inl v then sgn (p1DiagResData R) (.inl v) •
            tpt (eP1 (withPin := true) R v) ((spData R D σ hv).δ g'.1 g) else 0)) • _)
        rw [map_zero, zero_add, ite_eq_left rfl, show sgn (p1DiagResData R) (.inl v) = 1 from rfl, one_zsmul,
          regPhi_act_tpt (eP1_mem R v) (spPiRaw_mem R D H σ hv hφ v g'.1)]
        simp [spPiRaw_left]
      · obtain ⟨l, rfl⟩ := p1LabelEquivArrow.surjective α
        change (regToTensorEquiv (vAlg R)).symm ((vAlg R).d (P.α (p1LabelEquivArrow.symm (p1LabelEquivArrow l)) g)) = _
        rw [Equiv.symm_apply_apply]
        have hsplit : ∑ x : PMIdx, ((op ((pmData R D σ hv).δ x ⟨(.inr (p1LabelEquivArrow l), g), hy⟩)) • (val x)) =
            (∑ x : PMIdx, ((op (evPM R D σ hv x.1.2 g ((p1DiagResData R).δ x.1.1 (.inr (p1LabelEquivArrow l))))) • (val x))) +
            (show (regPhiMod R).M from (regToTensorEquiv (vAlg R)).symm (((l.deg - 1).negOnePow : ℤ) • ∑ g' : SPIdx, P.α l g' * (spData R D σ hv).δ g' g)) := by
          simp_rw [show ∀ x : PMIdx, (pmData R D σ hv).δ x ⟨(.inr (p1LabelEquivArrow l), g), hy⟩ =
              evPM R D σ hv x.1.2 g ((p1DiagResData R).δ x.1.1 (.inr (p1LabelEquivArrow l))) +
              if x.1.1 = .inr (p1LabelEquivArrow l) then sgn (p1DiagResData R) (.inr (p1LabelEquivArrow l)) •
                tpt (eP1 (withPin := true) R l.tgt) ((spData R D σ hv).δ x.1.2 g) else 0 from fun _ ↦ rfl,
            op_add, add_smul, Finset.sum_add_distrib]
          congr 1
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x : PMIdx ↦ x.1.1 = .inr (p1LabelEquivArrow l)))
            (fun x _ hx ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              rw [ite_eq_right hx, op_zero]; exact zero_rsmul (regPhiMod R) _),
            sum_subtype_of_zero (fun g' : SPIdx ↦ g'.vert = l.src) _ (fun g' hg' ↦ by
              rw [P.α_vert l g' hg', zero_mul]),
            Finset.smul_sum, map_sum]
          refine Finset.sum_bij (fun ⟨⟨s, g'⟩, hg'⟩ hx ↦ ⟨g', by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; rwa [hx] at hg'⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun ⟨⟨s₁, g₁⟩, _⟩ h₁ ⟨⟨s₂, g₂⟩, _⟩ h₂ heq ↦ by
              have hs1 := (Finset.mem_filter.mp h₁).2
              have hs2 := (Finset.mem_filter.mp h₂).2
              exact Subtype.ext (Prod.ext (hs1.trans hs2.symm) (Subtype.mk.inj heq)))
            (fun g' _ ↦ ⟨⟨(.inr (p1LabelEquivArrow l), g'.1), g'.2⟩, by simp, rfl⟩)
            (fun ⟨⟨s, g'⟩, hg'⟩ hx ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              subst hx; dsimp only [val]
              rw [ite_eq_left rfl, Equiv.symm_apply_apply, op_zsmul,
                show HSMul.hSMul (β := (regPhiMod R).M)
                    ((sgn (p1DiagResData R) (.inr (p1LabelEquivArrow l)) : ℤ) • op (tpt (eP1 (withPin := true) R l.tgt) ((spData R D σ hv).δ g' g)))
                    ((regToTensorEquiv (vAlg R)).symm (P.α l g')) =
                  (sgn (p1DiagResData R) (.inr (p1LabelEquivArrow l)) : ℤ) •
                    HSMul.hSMul (β := (regPhiMod R).M) (op (tpt (eP1 (withPin := true) R l.tgt) ((spData R D σ hv).δ g' g)))
                      ((regToTensorEquiv (vAlg R)).symm (P.α l g')) from smul_assoc _ _ _,
                regPhi_act_tpt (eP1_mem R l.tgt) (P.α_mem l g'),
                show (sgn (p1DiagResData R) (.inr (p1LabelEquivArrow l)) : ℤ) • (regToTensorEquiv (vAlg R)).symm _ =
                  (regToTensorEquiv (vAlg R)).symm ((sgn (p1DiagResData R) (.inr (p1LabelEquivArrow l)) : ℤ) • _) from
                    (map_zsmul (regToTensorEquiv (vAlg R)).symm _ _).symm]
              congr 1; rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
              exact congrArg (fun z : (vAlg R).A ↦ ((l.deg - 1).negOnePow : ℤ) • (z * (spData R D σ hv).δ g' g)) (P.α_left l g'))
        have hsum1 : ∑ x : PMIdx, ((op (evPM R D σ hv x.1.2 g ((p1DiagResData R).δ x.1.1 (.inr (p1LabelEquivArrow l))))) • (val x)) =
            (regToTensorEquiv (vAlg R)).symm (
              (∑ g' : SPIdx, spPiRaw R D H σ hv hφ l.tgt g' *
                TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) g' g) -
              p1V R (p1ArrowElem R l) * spPiRaw R D H σ hv hφ l.src g -
              spProjFox R D σ hv P.α ((p1Alg R true).d (p1ArrowElem R l)) g) := by
          let F (s : P1DiagIdx) (g' : SPIdx) : (vAlg R).A := match s with
            | .inl v => spPiRaw R D H σ hv hφ v g'
            | .inr β => P.α (p1LabelEquivArrow.symm β) g'
          rw [(sum_subtype_of_zero (fun p : P1DiagIdx × SPIdx ↦ p.2.vert = p1DiagRightV p.1)
            (fun p ↦ HSMul.hSMul (β := (regPhiMod R).M) (op (evPM R D σ hv p.2 g ((p1DiagResData R).δ p.1 (.inr (p1LabelEquivArrow l))))) ((regToTensorEquiv (vAlg R)).symm (F p.1 p.2)))
            (fun p hp ↦ by
              rw [evPM_delta_eq_zero_of_ne R D σ hv _ _ _ _ (Or.inl hp), op_zero]; exact zero_smul _ _)).symm,
            Fintype.sum_prod_type, Fintype.sum_sum_type]
          have hL : ∀ v : Fin 8, ∑ g' : SPIdx, HSMul.hSMul (β := (regPhiMod R).M) (op (evPM R D σ hv g' g ((p1DiagResData R).δ (.inl v) (.inr (p1LabelEquivArrow l))))) ((regToTensorEquiv (vAlg R)).symm (spPiRaw R D H σ hv hφ v g')) =
              (regToTensorEquiv (vAlg R)).symm
                (spProjAct R D σ hv (spPiRaw R D H σ hv hφ v) 0 g
                  ((p1DiagResData R).δ (.inl v) (.inr (p1LabelEquivArrow l)))) := fun v ↦
            hact_sum _ 0 v (fun g' ↦ by simpa using spPiRaw_mem R D H σ hv hφ v g')
              (fun g' hg' ↦ spPiRaw_eq_zero_of_ne R D H σ hv hφ hg') _ g
          have hR : ∀ β : Crossing.P1Arrow, ∑ g' : SPIdx, HSMul.hSMul (β := (regPhiMod R).M) (op (evPM R D σ hv g' g ((p1DiagResData R).δ (.inr β) (.inr (p1LabelEquivArrow l))))) ((regToTensorEquiv (vAlg R)).symm (P.α (p1LabelEquivArrow.symm β) g')) =
              (regToTensorEquiv (vAlg R)).symm
                (spProjAct R D σ hv (P.α (p1LabelEquivArrow.symm β)) ((p1LabelEquivArrow.symm β).deg - 1) g
                  ((p1DiagResData R).δ (.inr β) (.inr (p1LabelEquivArrow l)))) := fun β ↦
            hact_sum _ _ _ (P.α_mem _) (P.α_vert _) _ g
          simp_rw [F, hL, hR]
          rw [← map_sum (regToTensorEquiv (vAlg R)).symm, ← map_sum (regToTensorEquiv (vAlg R)).symm,
            ← map_add (regToTensorEquiv (vAlg R)).symm]; congr 1
          have hv_sum : ∑ v : Fin 8, spProjAct R D σ hv (spPiRaw R D H σ hv hφ v) 0 g
              ((p1DiagResData R).δ (.inl v) (.inr (p1LabelEquivArrow l))) =
              (∑ g' : SPIdx, spPiRaw R D H σ hv hφ l.tgt g' *
                TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) g' g) -
              p1V R (p1ArrowElem R l) * spPiRaw R D H σ hv hφ l.src g := by
            simp_rw [show ∀ v : Fin 8, (p1DiagResData R).δ (.inl v) (.inr (p1LabelEquivArrow l)) =
                (if v = l.tgt then Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R v) (p1ArrowElem R l) else 0) -
                (if v = l.src then Env.pt (p1PinFD R).toDGA (p1ArrowElem R l) (eP1 (withPin := true) R v) else 0) from
                fun _ ↦ rfl, map_sub, Finset.sum_sub_distrib]
            congr 1
            · rw [Finset.sum_eq_single l.tgt (fun v _ hv' ↦ by rw [ite_eq_right hv', map_zero]) (by simp),
                ite_eq_left rfl, spProjAct_pt_zero R D σ hv _ 0 g (eP1_mem R l.tgt), Finset.mul_sum]
              exact Finset.sum_congr rfl fun g' _ ↦ by rw [← mul_assoc, spPiRaw_left]
            · rw [Finset.sum_eq_single l.src (fun v _ hv' ↦ by rw [ite_eq_right hv', map_zero]) (by simp),
                ite_eq_left rfl, spProjAct_pt R D σ hv _ 0 g (p1ArrowElem_mem l), mul_zero,
                Int.negOnePow_zero, Units.val_one, one_zsmul,
                Finset.sum_eq_single g (fun g' _ hg' ↦ by
                  rw [spRho_idem R D σ hv l.src g' g, ite_eq_right (fun h ↦ hg' h.1), mul_zero]) (by simp),
                spRho_idem R D σ hv l.src g g, ite_eq_left ⟨rfl, hy⟩, spPiRaw_right]
          rw [hv_sum]
          refine (show ∀ a b c : (vAlg R).A, b = -c → a + b = a - c from fun _ _ _ h ↦ by rw [h, sub_eq_add_neg]) _ _ _ ?_
          unfold spProjFox; rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun β _ ↦ by
            change spProjAct R D σ hv _ _ g (-_) = _; exact map_neg _ _
        rw [hsplit, hsum1, ← map_add (regToTensorEquiv (vAlg R)).symm]; congr 1
        exact eq_add_of_sub_eq (P.α_d l g hy))

private lemma spBim_act_tpt {p m : ℤ} {r : (p1Alg R true).A} {x : (vAlg R).A}
    {y : (spBimMod R D σ hv).M}
    (hr : r ∈ (p1Alg R true).grading p) (hy : y ∈ (TwistCol.module (spData R D σ hv)).grading m) :
    ((op (tpt r x)) • y) =
      ((p * m).negOnePow : ℤ) • ((op x) • (TwistEnd.mulVec (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom r) y)) := by
  have hsplit : tpt r x =
      (tensorInclLeft (oppAlgebra (p1Alg R true)) (vAlg R)).toAlgebraHom (Env.lo (p1Alg R true) r) *
        (tensorInclRight (oppAlgebra (p1Alg R true)) (vAlg R)).toAlgebraHom x := by
    have hl1 : (tensorInclLeft (oppAlgebra (p1Alg R true)) (vAlg R)).toAlgebraHom (Env.lo (p1Alg R true) r) =
        GradedTensorProduct.includeLeft (oppAlgebra (p1Alg R true)).grading (vAlg R).grading (Env.lo (p1Alg R true) r) := rfl
    have hr1 : (tensorInclRight (oppAlgebra (p1Alg R true)) (vAlg R)).toAlgebraHom x =
        GradedTensorProduct.includeRight (oppAlgebra (p1Alg R true)).grading (vAlg R).grading x := rfl
    rw [hl1, hr1, GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
    exact ((GradedTensorProduct.tmul_zero_coe_mul_coe_tmul (oppAlgebra (p1Alg R true)).grading (vAlg R).grading
      (Env.lo (p1Alg R true) r) ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ x).trans
      (by rw [mul_one, one_mul]; exact (tpt_def r x).symm)).symm
  rw [hsplit, MulOpposite.op_mul, mul_smul]
  have hL : ((op ((tensorInclLeft (oppAlgebra (p1Alg R true)) (vAlg R)).toAlgebraHom (Env.lo (p1Alg R true) r))) • y) =
      ((p * m).negOnePow : ℤ) • TwistEnd.mulVec (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom r) y := by
    have hp := p1EnvAct_pt (p1LocVHom R true) (spData R D σ hv) (spRho R D σ hv) hr (SetLike.one_mem_graded _) hy
    rw [p1EnvAct, p1EnvPush_pt] at hp
    have h1 : p1V R (1 : (p1Alg R true).A) = (1 : (vAlg R).A) := (p1LocVHom R true).toAlgebraHom.map_one'
    rw [h1] at hp
    exact (show HSMul.hSMul (β := (spBimMod R D σ hv).M) (op ((tensorInclLeft (oppAlgebra (p1Alg R true)) (vAlg R)).toAlgebraHom (Env.lo (p1Alg R true) r))) y =
      ((p * m).negOnePow : ℤ) • TwistEnd.mulVec (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom r) y by
      have h1 : (p1LocVHom R true).toAlgebraHom (1 : (p1Alg R true).A) = (1 : (vAlg R).A) :=
        (p1LocVHom R true).toAlgebraHom.map_one'
      rw [h1] at hp
      rw [show (tensorInclLeft (oppAlgebra (p1Alg R true)) (vAlg R)).toAlgebraHom (Env.lo (p1Alg R true) r) = tpt r 1 from
        (GradedTensorProduct.includeLeft_apply _ _ _).trans (tpt_def r 1).symm]
      exact hp.trans (by rw [op_one]; exact congrArg _ ((TwistCol.module (spData R D σ hv)).rmodule.one_smul _)))
  rw [hL]
  change tensorActionApply (p1Alg R true) (vAlg R) _
    (GradedTensorProduct.includeRight (oppAlgebra (p1Alg R true)).grading (vAlg R).grading x) _ = _
  rw [tensorActionApply_includeRight]
  exact smul_comm _ _ _

/-- Canonical augmentation `q₂ : P_Δ ⊗_A M ⟶ M`. -/
private def pmQ2 : pmMod R D σ hv ⟶ spBimMod R D σ hv :=
  let val (x : PMIdx) : (spBimMod R D σ hv).M := match x.1.1 with
    | .inl _ => TwistCol.gen (spData R D σ hv) x.1.2
    | .inr _ => 0
  have hgen_ent : ∀ (gm g' : SPIdx) (r : (p1Alg R true).A) {p : ℤ} (hr : r ∈ (p1Alg R true).grading p)
      (x : (vAlg R).A),
      TwistCol.ent (spData R D σ hv)
        (HSMul.hSMul (β := (spBimMod R D σ hv).M) (op (tpt r x)) (TwistCol.gen (spData R D σ hv) gm)) g' =
      ((p * (spData R D σ hv).deg gm).negOnePow : ℤ) •
        (TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom r) g' gm * x) :=
    fun gm g' r {p} hr x ↦ by
      rw [spBim_act_tpt R D σ hv hr (tc_gen_mem (spData R D σ hv) gm)]
      change ((p * (spData R D σ hv).deg gm).negOnePow : ℤ) •
        TwistCol.ent (spData R D σ hv) (op x • TwistEnd.mulVec (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom r) (TwistCol.gen (spData R D σ hv) gm)) g' = _
      rw [TwistCol.ent_smul, TwistEnd.mulVec_gen]
  twistColOfGen (pmData (R := R) (D := D) (σ := σ) (hv := hv)) val
    (fun x ↦ by
      rcases x with ⟨⟨v | α, g⟩, hx⟩
      · exact show TwistCol.gen (spData R D σ hv) g ∈ (TwistCol.module (spData R D σ hv)).grading (0 + (spData R D σ hv).deg g) by
          rw [zero_add]; exact tc_gen_mem (spData R D σ hv) g
      · exact Submodule.zero_mem _)
    (fun y ↦ by
      rcases y with ⟨⟨v | α, g⟩, hy⟩
      · refine ent_ext _ (funext fun g' ↦ ?_)
        change TwistCol.ent (spData R D σ hv) ((TwistCol.module (spData R D σ hv)).d (TwistCol.gen (spData R D σ hv) g)) g' = _
        rw [ent_d, Finset.sum_eq_single g (fun i _ hi ↦ by
              rw [TwistCol.ent_gen, Pi.single_eq_of_ne hi, mul_zero]) (by simp),
          TwistCol.ent_gen, Pi.single_eq_same, (spData R D σ hv).δ_right]
        have hd0 : (vAlg R).d ((Pi.single g ((spData R D σ hv).f g) : SPIdx → (vAlg R).A) g') = 0 := by
          by_cases h : g' = g
          · subst h; rw [Pi.single_eq_same]; exact (spData R D σ hv).f_d g'
          · rw [Pi.single_eq_of_ne h, map_zero]
        rw [hd0, smul_zero, add_zero, ← Finset.sum_subset
          (Finset.subset_univ (Finset.univ.filter fun x : PMIdx ↦ x.1.1 = .inl v))
          (fun x _ hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases x with ⟨⟨w | β, gm⟩, hgm⟩
            · change ((op (evPM _ _ _ _ _ _ 0 + if (.inl w : P1DiagIdx) = .inl v then _ else 0)) • _) = 0
              rw [map_zero, ite_eq_right hx, add_zero, op_zero, zero_smul]
            · exact smul_zero _)]
        symm
        change TwistCol.ent (spData R D σ hv) (∑ x ∈ _, _) g' = _
        rw [TwistCol.ent_sum, Finset.sum_apply]
        by_cases hg' : g'.vert = v
        · rw [Finset.sum_eq_single ⟨(.inl v, g'), hg'⟩ (fun ⟨⟨s, gm⟩, hgm⟩ hx hne ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; subst hx
                change TwistCol.ent (spData R D σ hv) (HSMul.hSMul (β := (spBimMod R D σ hv).M) (op (evPM _ _ _ _ _ _ 0 + if (.inl v : P1DiagIdx) = .inl v then
                    sgn (p1DiagResData R) (.inl v) • tpt (eP1 (withPin := true) R v) ((spData R D σ hv).δ gm g) else 0)) (TwistCol.gen (spData R D σ hv) gm)) g' = 0
                rw [map_zero, zero_add, ite_eq_left rfl, show sgn (p1DiagResData R) (.inl v) = 1 from rfl,
                  one_zsmul, hgen_ent gm g' _ (eP1_mem R v), spRho_idem R D σ hv v g' gm,
                  ite_eq_right (fun hc ↦ hne (Subtype.ext (Prod.ext rfl hc.1.symm)))]; simp)
              (by simp)]
          change TwistCol.ent (spData R D σ hv) (HSMul.hSMul (β := (spBimMod R D σ hv).M) (op (evPM _ _ _ _ _ _ 0 + if (.inl v : P1DiagIdx) = .inl v then
              sgn (p1DiagResData R) (.inl v) • tpt (eP1 (withPin := true) R v) ((spData R D σ hv).δ g' g) else 0)) (TwistCol.gen (spData R D σ hv) g')) g' = _
          rw [map_zero, zero_add, ite_eq_left rfl, show sgn (p1DiagResData R) (.inl v) = 1 from rfl,
            one_zsmul, hgen_ent g' g' _ (eP1_mem R v), spRho_idem R D σ hv v g' g',
            ite_eq_left ⟨rfl, hg'⟩, (spData R D σ hv).δ_left]; simp
        · rw [sp_delta_ne_vert R D σ hv (fun heq ↦ hg' (heq.trans hy))]
          refine Finset.sum_eq_zero fun ⟨⟨s, gm⟩, hgm⟩ hx ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; subst hx
          change TwistCol.ent (spData R D σ hv) (HSMul.hSMul (β := (spBimMod R D σ hv).M) (op (evPM _ _ _ _ _ _ 0 + if (.inl v : P1DiagIdx) = .inl v then
              sgn (p1DiagResData R) (.inl v) • tpt (eP1 (withPin := true) R v) ((spData R D σ hv).δ gm g) else 0)) (TwistCol.gen (spData R D σ hv) gm)) g' = 0
          rw [map_zero, zero_add, ite_eq_left rfl, show sgn (p1DiagResData R) (.inl v) = 1 from rfl,
            one_zsmul, hgen_ent gm g' _ (eP1_mem R v), spRho_idem R D σ hv v g' gm,
            ite_eq_right (fun hc ↦ hg' hc.2)]; simp
      · obtain ⟨l, rfl⟩ := p1LabelEquivArrow.surjective α
        refine ent_ext _ (funext fun g' ↦ ?_)
        change TwistCol.ent (spData R D σ hv) ((spBimMod R D σ hv).d 0) g' = _
        rw [map_zero]
        symm
        change TwistCol.ent (spData R D σ hv) (∑ x : PMIdx, _) g' = _
        rw [TwistCol.ent_sum, Finset.sum_apply, ← Finset.sum_subset
          (Finset.subset_univ (Finset.univ.filter fun x : PMIdx ↦ x.1.1.isLeft))
          (fun ⟨⟨s, gm⟩, _⟩ _ hx ↦ by
            cases s with
            | inl _ => simp at hx
            | inr _ =>
              change TwistCol.ent (spData R D σ hv) (HSMul.hSMul (β := (spBimMod R D σ hv).M) _ 0) g' = 0
              rw [smul_zero]; rfl)]
        have hsub : ∀ v : Fin 8, ∀ gm : SPIdx, (gm.vert = v) →
            TwistCol.ent (spData R D σ hv) (HSMul.hSMul (β := (spBimMod R D σ hv).M) (op (evPM R D σ hv gm g ((p1DiagResData R).δ (.inl v) (.inr (p1LabelEquivArrow l))) + 0)) (TwistCol.gen (spData R D σ hv) gm)) g' =
            (if v = l.tgt ∧ g' = gm ∧ g'.vert = l.tgt then
              TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) gm g else 0) -
            (if v = l.src ∧ gm = g then
              TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) g' g else 0) :=
          fun v gm hgm ↦ by
            rw [add_zero, show (p1DiagResData R).δ (.inl v) (.inr (p1LabelEquivArrow l)) =
              (if v = l.tgt then Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R v) (p1ArrowElem R l) else 0) -
              (if v = l.src then Env.pt (p1PinFD R).toDGA (p1ArrowElem R l) (eP1 (withPin := true) R v) else 0) from rfl,
              map_sub, op_sub,
              show ((_ - _) • _) = _ - _ from sub_smul _ _ _,
              tc_ent_sub, Pi.sub_apply]
            congr 1
            · by_cases hvt : v = l.tgt
              · subst hvt; rw [ite_eq_left rfl, evPM_pt_zero R D σ hv gm g (eP1_mem R _),
                  hgen_ent gm g' _ (eP1_mem R _), zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul,
                  spRho_idem R D σ hv]
                by_cases h1 : g' = gm ∧ g'.vert = l.tgt
                · rcases h1 with ⟨rfl, hg'⟩; rw [if_pos ⟨rfl, hg'⟩, if_pos ⟨rfl, rfl, hg'⟩]
                  exact ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l) |>.cut g' g).1
                · rw [if_neg h1, if_neg (fun h ↦ h1 h.2), zero_mul]
              · rw [ite_eq_right hvt, map_zero, op_zero, zero_smul,
                  ite_eq_right (fun h ↦ hvt h.1)]; rfl
            · by_cases hvs : v = l.src
              · subst hvs; rw [ite_eq_left rfl, evPM_pt R D σ hv gm g (p1ArrowElem_mem l),
                  spRho_idem R D σ hv]
                by_cases heq : gm = g
                · subst heq; rw [ite_eq_left ⟨rfl, hy⟩, ite_eq_left ⟨rfl, rfl⟩, op_zsmul, smul_assoc,
                    TwistCol.ent_zsmul, Pi.smul_apply, hgen_ent gm g' _ (p1ArrowElem_mem l),
                    dsp_np_sq_smul]
                  exact ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l) |>.cut g' gm).2
                · rw [ite_eq_right (fun h ↦ heq h.1), tpt_zero_right, smul_zero, op_zero,
                    zero_smul, ite_eq_right (fun h ↦ heq h.2)]; rfl
              · rw [ite_eq_right hvs, map_zero, op_zero, zero_smul,
                  ite_eq_right (fun h ↦ hvs h.1)]; rfl
        have hrw : ∑ x ∈ Finset.univ.filter (fun x : PMIdx ↦ x.1.1.isLeft),
            TwistCol.ent (spData R D σ hv) (((op ((pmData R D σ hv).δ x ⟨(.inr (p1LabelEquivArrow l), g), hy⟩)) • (val x))) g' =
            ∑ gm : SPIdx, ((if gm.vert = l.tgt ∧ g' = gm ∧ g'.vert = l.tgt then
              TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) gm g else 0) -
            (if gm.vert = l.src ∧ gm = g then
              TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) g' g else 0)) := by
          refine Finset.sum_bij (fun x _ ↦ x.1.2) (fun _ _ ↦ Finset.mem_univ _)
            (fun ⟨⟨s₁, g₁⟩, hg₁⟩ h₁ ⟨⟨s₂, g₂⟩, hg₂⟩ h₂ heq ↦ by
              cases s₁ with
              | inr _ => simp at h₁
              | inl v₁ => cases s₂ with
                | inr _ => simp at h₂
                | inl v₂ => dsimp only at heq; subst heq; change g₁.vert = v₁ at hg₁; change g₁.vert = v₂ at hg₂
                            cases hg₁; cases hg₂; rfl)
            (fun gm _ ↦ ⟨⟨(.inl gm.vert, gm), rfl⟩, by simp, rfl⟩)
            (fun ⟨⟨s, gm⟩, hgm⟩ hx ↦ by
              cases s with
              | inr _ => simp at hx
              | inl v =>
                change gm.vert = v at hgm; subst hgm
                exact hsub gm.vert gm rfl)
        rw [hrw, Finset.sum_sub_distrib,
          Finset.sum_eq_single g' (fun gm _ hgm ↦ by rw [ite_eq_right (fun h ↦ hgm h.2.1.symm)]) (by simp),
          Finset.sum_eq_single g (fun gm _ hgm ↦ by rw [ite_eq_right (fun h ↦ hgm h.2)]) (by simp)]
        rw [if_pos (show g.vert = l.src ∧ g = g from ⟨hy, rfl⟩)]
        by_cases hgt : g'.vert = l.tgt
        · rw [ite_eq_left ⟨hgt, rfl, hgt⟩, sub_self]; rfl
        · rw [ite_eq_right (fun h ↦ hgt h.1), zero_sub]
          change -_ = (0 : (vAlg R).A)
          rw [neg_eq_zero]
          have hc := congrArg (fun M : TwistEnd.Mat (spData R D σ hv) ↦ TwistEnd.val (spData R D σ hv) M g' g)
            (show (spRho R D σ hv).toAlgebraHom (eP1 (withPin := true) R l.tgt) *
                (spRho R D σ hv).toAlgebraHom (p1ArrowElem R l) =
                (spRho R D σ hv).toAlgebraHom (p1ArrowElem R l) by rw [← map_mul, p1ArrowElem_left])
          rw [← hc]
          change ∑ gm : SPIdx, TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (eP1 (withPin := true) R l.tgt)) g' gm *
            TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) gm g = 0
          exact Finset.sum_eq_zero fun gm _ ↦ by
            rw [spRho_idem R D σ hv l.tgt g' gm, ite_eq_right (fun h ↦ hgt h.2), zero_mul])

/-- Right `V`-linear section `sec : M ⟶ P_Δ ⊗_A M` sending `m ↦ (inl v, g ↦ tpt e_v (ent m g))`. -/
private def pmSecFun (m : (TwistCol.module (spData R D σ hv)).M) : (pmMod R D σ hv).M :=
  (⟨fun x ↦ match x.1.1 with
      | .inl v => tpt (eP1 (withPin := true) R v) (TwistCol.ent (spData R D σ hv) m x.1.2)
      | .inr _ => 0,
    fun x ↦ by
      rcases x with ⟨⟨v | α, g⟩, hx⟩
      · change tpt (eP1 (withPin := true) R v) ((spData R D σ hv).f g) * _ = _
        rw [tpt_mul_of_zero (eP1_mem R v) ((spData R D σ hv).f_mem g), eP1_mul_self_true,
          TwistCol.f_ent]
      · exact mul_zero _⟩ : TwistCol.sub (pmData R D σ hv))

private lemma pmSec_mem {m : ℤ} {x : (TwistCol.module (spData R D σ hv)).M}
    (hx : x ∈ (TwistCol.module (spData R D σ hv)).grading m) :
    pmSecFun R D σ hv x ∈ (pmMod R D σ hv).grading m := by
  rintro ⟨⟨v | α, g⟩, hg⟩
  · exact show tpt (eP1 (withPin := true) R v) (TwistCol.ent (spData R D σ hv) x g) ∈
      (p1AV R).grading (m - (0 + (spData R D σ hv).deg g)) by
      rw [zero_add]; have h := tpt_mem (R := R) (eP1_mem R v) (hx g); rwa [zero_add] at h
  · exact Submodule.zero_mem _

private lemma pmSec_d (x : (TwistCol.module (spData R D σ hv)).M) :
    (pmMod R D σ hv).d (pmSecFun R D σ hv x) = pmSecFun R D σ hv ((TwistCol.module (spData R D σ hv)).d x) := by
  refine ent_ext _ (funext (by
    rintro ⟨⟨v | α, g⟩, hg⟩
    · rw [ent_d, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y : PMIdx ↦ y.1.1 = .inl v))
        (by
          rintro ⟨⟨w | β, gm⟩, _⟩ _ hy
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            change (evPM _ _ _ _ _ _ 0 + if (.inl v : P1DiagIdx) = .inl w then _ else 0) * _ = 0
            rw [map_zero, ite_eq_right (Ne.symm hy), add_zero, zero_mul]
          · exact mul_zero _)]
      change (∑ y ∈ _, _) + sgn (pmData R D σ hv) ⟨(.inl v, g), hg⟩ •
        (p1AV R).d (tpt (eP1 (withPin := true) R v) (TwistCol.ent (spData R D σ hv) x g)) =
        tpt (eP1 (withPin := true) R v) (TwistCol.ent (spData R D σ hv) ((TwistCol.module (spData R D σ hv)).d x) g)
      rw [tpt_d_of_left_zero (eP1_mem R v) (eP1_d_true v), TwistCol.ent_d, tpt_add_right,
        tpt_sum_right, tpt_zsmul_right,
        sum_subtype_of_zero (fun gm : SPIdx ↦ gm.vert = v)
          (fun gm ↦ tpt (eP1 (withPin := true) R v) ((spData R D σ hv).δ g gm * TwistCol.ent (spData R D σ hv) x gm)) (fun gm hgm ↦ by
          rw [sp_delta_ne_vert R D σ hv (fun heq ↦ hgm (heq.symm.trans hg)), zero_mul, tpt_zero_right])]
      congr 1
      · refine Finset.sum_bij (fun ⟨⟨s, gm⟩, hgm⟩ hy ↦ ⟨gm, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy; rwa [hy] at hgm⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun ⟨⟨s₁, g₁⟩, _⟩ h₁ ⟨⟨s₂, g₂⟩, _⟩ h₂ heq ↦ by
            have hs1 := (Finset.mem_filter.mp h₁).2
            have hs2 := (Finset.mem_filter.mp h₂).2
            exact Subtype.ext (Prod.ext (hs1.trans hs2.symm) (Subtype.mk.inj heq)))
          (fun gm _ ↦ ⟨⟨(.inl v, gm.1), gm.2⟩, by simp, rfl⟩)
          (fun ⟨⟨s, gm⟩, hgm⟩ hy ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy; subst hy
            change (evPM _ _ _ _ _ _ 0 + if (.inl v : P1DiagIdx) = .inl v then
              sgn (p1DiagResData R) (.inl v) • tpt (eP1 (withPin := true) R v) ((spData R D σ hv).δ g gm) else 0) *
              tpt (eP1 (withPin := true) R v) (TwistCol.ent (spData R D σ hv) x gm) = _
            rw [map_zero, zero_add, ite_eq_left rfl, show sgn (p1DiagResData R) (.inl v) = 1 from rfl, one_zsmul]
            induction (TwistCol.ent (spData R D σ hv) x gm) using DirectSum.Decomposition.inductionOn (vAlg R).grading with
            | zero => simp [tpt_zero_right]
            | add a b ha hb => simp only [tpt_add_right, mul_add, ha, hb]
            | @homogeneous q a =>
              rw [tpt_mul_of_left_zero (eP1_mem R v) ((spData R D σ hv).δ_mem g gm) (eP1_mem R v) a.2,
                eP1_mul_self_true]; simp)
      · congr 1; simp [sgn, pmData, p1DiagResData, quiverDiagData]
    · rw [ent_d, Finset.sum_eq_zero (by
          rintro ⟨⟨w | β, gm⟩, _⟩ _
          · change (evPM _ _ _ _ _ _ 0 + if (.inr α : P1DiagIdx) = .inl w then _ else 0) * _ = 0
            rw [map_zero, zero_add, ite_eq_right (by intro h; cases h), zero_mul]
          · exact mul_zero _)]
      change 0 + _ • (p1AV R).d 0 = 0; simp))

private lemma pmQ2_sec (x : (TwistCol.module (spData R D σ hv)).M) :
    (pmQ2 R D σ hv).toFun (pmSecFun R D σ hv x) = x := by
  refine ent_ext _ (funext fun g ↦ ?_)
  change TwistCol.ent (spData R D σ hv) (∑ y : PMIdx, _) g = _
  rw [TwistCol.ent_sum, Finset.sum_apply, Finset.sum_eq_single ⟨(.inl g.vert, g), rfl⟩
    (by
      rintro ⟨⟨w | β, gm⟩, hgm⟩ _ hne
      · change TwistCol.ent (spData R D σ hv) (HSMul.hSMul (β := (spBimMod R D σ hv).M)
          (op (tpt (eP1 (withPin := true) R w) (TwistCol.ent (spData R D σ hv) x gm)))
          (TwistCol.gen (spData R D σ hv) gm)) g = 0
        rw [spBim_act_tpt R D σ hv (eP1_mem R w) (tc_gen_mem (spData R D σ hv) gm)]
        change ((0 * (spData R D σ hv).deg gm).negOnePow : ℤ) •
          TwistCol.ent (spData R D σ hv) (op _ • TwistEnd.mulVec (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (eP1 (withPin := true) R w)) (TwistCol.gen (spData R D σ hv) gm)) g = 0
        rw [TwistCol.ent_smul, TwistEnd.mulVec_gen, spRho_idem R D σ hv w g gm,
          ite_eq_right (fun hc ↦ hne (Subtype.ext (by rcases hc with ⟨rfl, rfl⟩; rfl)))]; simp
      · exact (by
          change TwistCol.ent (spData R D σ hv) (HSMul.hSMul (β := (spBimMod R D σ hv).M) _ 0) g = 0
          rw [smul_zero]; rfl))
    (by simp)]
  change TwistCol.ent (spData R D σ hv) (HSMul.hSMul (β := (spBimMod R D σ hv).M)
    (op (tpt (eP1 (withPin := true) R g.vert) (TwistCol.ent (spData R D σ hv) x g)))
    (TwistCol.gen (spData R D σ hv) g)) g = _
  rw [spBim_act_tpt R D σ hv (eP1_mem R g.vert) (tc_gen_mem (spData R D σ hv) g),
    zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
  change TwistCol.ent (spData R D σ hv) (op _ • TwistEnd.mulVec (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (eP1 (withPin := true) R g.vert)) (TwistCol.gen (spData R D σ hv) g)) g = _
  rw [TwistCol.ent_smul, TwistEnd.mulVec_gen, spRho_idem R D σ hv g.vert g g,
    ite_eq_left ⟨rfl, rfl⟩, TwistCol.f_ent]

private lemma pmQ1_sec (P : SPProjBimMap R D H σ hv hφ) (x : (TwistCol.module (spData R D σ hv)).M) :
    (pmQ1 R D H σ hv hφ P).toFun (pmSecFun R D σ hv x) =
      (regToTensorEquiv (vAlg R)).symm (∑ g : SPIdx, spPiRaw R D H σ hv hφ g.vert g * TwistCol.ent (spData R D σ hv) x g) := by
  change ∑ y : PMIdx, _ = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y : PMIdx ↦ y.1.1.isLeft))
    (by
      rintro ⟨⟨w | β, gm⟩, _⟩ _ hy
      · simp at hy
      · change ((op 0) • _) = 0; rw [op_zero]; exact zero_smul _ _),
    map_sum]
  refine Finset.sum_bij (fun y _ ↦ y.1.2) (fun _ _ ↦ Finset.mem_univ _)
    (fun ⟨⟨s₁, g₁⟩, hg₁⟩ h₁ ⟨⟨s₂, g₂⟩, hg₂⟩ h₂ heq ↦ by
      cases s₁ with
      | inr _ => simp at h₁
      | inl v₁ => cases s₂ with
        | inr _ => simp at h₂
        | inl v₂ => dsimp only at heq; subst heq; change g₁.vert = v₁ at hg₁; change g₁.vert = v₂ at hg₂
                    cases hg₁; cases hg₂; rfl)
    (fun gm _ ↦ ⟨⟨(.inl gm.vert, gm), rfl⟩, by simp, rfl⟩)
    (fun ⟨⟨s, gm⟩, hgm⟩ hy ↦ by
      cases s with
      | inr _ => simp at hy
      | inl v =>
        change gm.vert = v at hgm; subst hgm
        change HSMul.hSMul (β := (regPhiMod R).M) (op (tpt (eP1 (withPin := true) R gm.vert) (TwistCol.ent (spData R D σ hv) x gm))) ((regToTensorEquiv (vAlg R)).symm (spPiRaw R D H σ hv hφ gm.vert gm)) = _
        rw [regPhi_act_tpt (eP1_mem R gm.vert) (spPiRaw_mem R D H σ hv hφ gm.vert gm)]
        simp [spPiRaw_left])

set_option maxHeartbeats 800000 in
/-- Fox homotopy `E.A →ₗ[R] E.A` sending `tpt r v` (`r ∈ A^p`) to `(-1)^(p * deg g) • evPM g' g (foxDeriv β r) * tpt 1 v`. -/
private def foxPM (β : Crossing.P1Arrow) (g' g : SPIdx) : (p1AV R).A →ₗ[R] (p1AV R).A :=
  liftAV
    { toFun := fun r ↦
        { toFun := fun v ↦
            evPM R D σ hv g' g
              (letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
               letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
               foxDeriv (p1Data R true).toQuiverDGData β (Env.tw (p1PinFD R).toDGA ((spData R D σ hv).deg g) r)) *
            tpt 1 v
          map_add' := fun v₁ v₂ ↦ by rw [tpt_add_right, mul_add]
          map_smul' := fun c v ↦ by rw [tpt_smul_right, mul_smul_comm]; rfl }
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun v ↦ by
        change evPM R D σ hv g' g _ * _ = evPM R D σ hv g' g _ * _ + evPM R D σ hv g' g _ * _
        simp only [map_add, add_mul]
      map_smul' := fun c r ↦ LinearMap.ext fun v ↦ by
        change evPM R D σ hv g' g _ * _ = c • (evPM R D σ hv g' g _ * _)
        simp only [map_smul, smul_mul_assoc] }

private lemma foxPM_tpt (β : Crossing.P1Arrow) (g' g : SPIdx) {p : ℤ} {r : (p1Alg R true).A}
    (hr : r ∈ (p1Alg R true).grading p) (v : (vAlg R).A) :
    foxPM R D σ hv β g' g (tpt r v) =
      ((p * (spData R D σ hv).deg g).negOnePow : ℤ) •
        (evPM R D σ hv g' g
          (letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
           letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
           foxDeriv (p1Data R true).toQuiverDGData β r) * tpt 1 v) := by
  unfold foxPM; rw [liftAV_tpt]
  change evPM R D σ hv g' g (letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
    foxDeriv (p1Data R true).toQuiverDGData β (Env.tw (p1PinFD R).toDGA ((spData R D σ hv).deg g) r)) * tpt 1 v = _
  rw [Env.tw_of_mem (p1PinFD R).toDGA _ hr, map_zsmul, map_zsmul, smul_mul_assoc]

private lemma foxPM_left (β : Crossing.P1Arrow) (g' g : SPIdx) (hg' : g'.vert = β.1) (u : (p1AV R).A) :
    tpt (eP1 (withPin := true) R β.2.1) ((spData R D σ hv).f g') * foxPM R D σ hv β g' g u =
      foxPM R D σ hv β g' g u := by
  induction u using induction_tpt with
  | h0 => simp [map_zero]
  | hadd x y hx hy => rw [map_add, mul_add, hx, hy]
  | htpt p q r v hr _ =>
    rw [foxPM_tpt R D σ hv β g' g hr v, mul_smul_comm, ← mul_assoc]; congr 1; congr 1
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
    have h1 := congrArg (evPM R D σ hv g' g) (foxDeriv_left (p1Data R true).toQuiverDGData β r)
    rw [show evPM R D σ hv g' g (Env.pt (p1Data R true).algebra (vertexIdempotent R β.2.1) (vertexIdempotent R β.1) *
        foxDeriv (p1Data R true).toQuiverDGData β r) =
      evPM R D σ hv g' g (Env.pt (p1PinFD R).toDGA ((p1PinFD R).idem β.2.1) ((p1PinFD R).idem β.1) *
        (show (p1Env R).A from foxDeriv (p1Data R true).toQuiverDGData β r)) from rfl] at h1
    rw [evPM_mul, Finset.sum_eq_single g' (fun gm _ hgm ↦ by
          rw [evPM_eP1_idem, ite_eq_right (fun hc ↦ hgm hc.1.symm), zero_mul]) (by simp),
      evPM_eP1_idem, ite_eq_left ⟨rfl, hg'⟩] at h1
    dsimp only at h1; exact h1

private lemma foxPM_mem (β : Crossing.P1Arrow) (g' g : SPIdx) {m : ℤ} {u : (p1AV R).A}
    (hu : u ∈ (p1AV R).grading m) :
    foxPM R D σ hv β g' g u ∈ (p1AV R).grading (m - β.2.2.1.deg + (spData R D σ hv).deg g - (spData R D σ hv).deg g') := by
  have h : ∀ (w : (p1AV R).A),
      foxPM R D σ hv β g' g (DirectSum.decompose (p1AV R).grading w m).1 ∈
        (p1AV R).grading (m - β.2.2.1.deg + (spData R D σ hv).deg g - (spData R D σ hv).deg g') := fun w ↦ by
    induction w using induction_tpt with
    | h0 => simp [map_zero]
    | hadd x y hx hy => rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add]; exact add_mem hx hy
    | htpt p q r v hr hv' =>
      by_cases hm : p + q = m
      · subst hm
        rw [DirectSum.decompose_of_mem_same _ (tpt_mem hr hv'), foxPM_tpt R D σ hv β g' g hr v]
        refine zsmul_mem ?_ _
        letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
        letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
        have h1 := evPM_mem R D σ hv g' g (foxDeriv_mem (p1Data R true).toQuiverDGData β hr)
        have h2 := tpt_mem (SetLike.one_mem_graded _) hv'
        convert SetLike.mul_mem_graded h1 h2 using 2
        change p + q - β.2.2.1.deg + (spData R D σ hv).deg g - (spData R D σ hv).deg g' =
          (p - β.2.2.1.deg + (spData R D σ hv).deg g - (spData R D σ hv).deg g') + (0 + q)
        ring
      · rw [DirectSum.decompose_of_mem_ne _ (tpt_mem hr hv') hm, map_zero]
        exact Submodule.zero_mem _
  have := h u; rwa [DirectSum.decompose_of_mem_same _ hu] at this

set_option maxHeartbeats 800000 in
private lemma pmQ2_homotopy_eq (x : (pmMod R D σ hv).M) :
    ∃ h : (pmMod R D σ hv).M,
      (∀ m, x ∈ (pmMod R D σ hv).grading m → h ∈ (pmMod R D σ hv).grading (m - 1)) ∧
      (pmMod R D σ hv).d h = pmSecFun R D σ hv ((pmQ2 R D σ hv).toFun x) - x -
        (show (pmMod R D σ hv).M from ⟨fun y ↦ match y.1.1 with
          | .inl _ => 0
          | .inr β => ∑ g : SPIdx, foxPM R D σ hv β y.1.2 g (TwistCol.ent (pmData R D σ hv) ((pmMod R D σ hv).d x) ⟨(.inl g.vert, g), rfl⟩),
          fun y ↦ by
            rcases y with ⟨⟨v | β, g'⟩, hy⟩
            · exact mul_zero _
            · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ foxPM_left R D σ hv β g' g hy _⟩) := by
  let Hfun (z : (pmMod R D σ hv).M) : (pmMod R D σ hv).M :=
    (⟨fun y ↦ match y.1.1 with
        | .inl _ => 0
        | .inr β => ∑ g : SPIdx, foxPM R D σ hv β y.1.2 g (TwistCol.ent (pmData R D σ hv) z ⟨(.inl g.vert, g), rfl⟩),
      fun y ↦ by
        rcases y with ⟨⟨v | β, g'⟩, hy⟩
        · exact mul_zero _
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ foxPM_left R D σ hv β g' g hy _⟩ :
      TwistCol.sub (pmData R D σ hv))
  refine ⟨Hfun x, ?_, ent_ext _ (funext fun p ↦ ?_)⟩
  · rintro m hm ⟨⟨v | β, g'⟩, hy⟩
    · exact Submodule.zero_mem _
    · change (∑ g : SPIdx, foxPM R D σ hv β g' g (TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩)) ∈
          (p1AV R).grading (m - 1 - (β.2.2.1.deg - 1 + (spData R D σ hv).deg g'))
      refine Submodule.sum_mem _ fun g _ ↦ ?_
      have h := foxPM_mem R D σ hv β g' g (hm ⟨(.inl g.vert, g), rfl⟩)
      have hdeg : (m - (pmData R D σ hv).deg ⟨(.inl g.vert, g), rfl⟩) - β.2.2.1.deg +
          (spData R D σ hv).deg g - (spData R D σ hv).deg g' =
          m - 1 - (β.2.2.1.deg - 1 + (spData R D σ hv).deg g') := by
        change (m - (0 + (spData R D σ hv).deg g)) - _ + _ - _ = _; ring
      exact hdeg ▸ h
  rcases p with ⟨⟨v | γ, g''⟩, hy⟩
  · -- Row `(.inl v, g'')`
    rw [ent_d, tc_ent_sub, tc_ent_sub, Pi.sub_apply, Pi.sub_apply]
    have h0 : TwistCol.ent (pmData R D σ hv) (Hfun x) ⟨(.inl v, g''), hy⟩ = 0 := rfl
    have h0' : TwistCol.ent (pmData R D σ hv) (Hfun ((pmMod R D σ hv).d x)) ⟨(.inl v, g''), hy⟩ = 0 := rfl
    rw [h0, map_zero, smul_zero, add_zero]
    change ∑ y : PMIdx, _ = _ - _ - 0
    rw [sub_zero]
    let F0 (p : P1DiagIdx × SPIdx) : (p1AV R).A := match p.1 with
      | .inl _ => 0
      | .inr β => evPM R D σ hv g'' p.2 ((p1DiagResData R).δ (.inl v) (.inr β)) *
          ∑ g : SPIdx, foxPM R D σ hv β p.2 g (TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩)
    rw [show (∑ y : PMIdx, (pmData R D σ hv).δ ⟨(.inl v, g''), hy⟩ y * TwistCol.ent (pmData R D σ hv) (Hfun x) y) =
          ∑ y : PMIdx, F0 y.1 from
        Finset.sum_congr rfl fun y _ ↦ by
          rcases y with ⟨⟨w | β, gm⟩, hgm⟩
          · exact mul_zero _
          · change (evPM R D σ hv g'' gm ((p1DiagResData R).δ (.inl v) (.inr β)) +
              if (.inl v : P1DiagIdx) = .inr β then _ else 0) * _ = _
            rw [ite_eq_right (by intro h; cases h), add_zero]; rfl]
    rw [(sum_subtype_of_zero (fun p : P1DiagIdx × SPIdx ↦ p.2.vert = p1DiagRightV p.1) F0
      (fun p hp ↦ by
        rcases p with ⟨w | β, gm⟩
        · rfl
        · exact by
            dsimp only [F0]
            rw [evPM_delta_eq_zero_of_ne R D σ hv (.inl v) (.inr β) g'' gm (Or.inr hp), zero_mul])).symm,
      Fintype.sum_prod_type, Fintype.sum_sum_type,
      show (∑ _ : Fin 8, ∑ _ : SPIdx, (0 : (p1AV R).A)) = 0 by simp, zero_add]
    dsimp only [F0]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Crossing.P1Arrow))]
    have hterm : ∀ g : SPIdx,
        ∑ gm : SPIdx, ∑ β : Crossing.P1Arrow,
          evPM R D σ hv g'' gm ((p1DiagResData R).δ (.inl v) (.inr β)) *
            foxPM R D σ hv β gm g (TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩) =
        tpt (eP1 (withPin := true) R v) (TwistCol.ent (spData R D σ hv)
          (HSMul.hSMul (β := (spBimMod R D σ hv).M)
            (op (TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩)) (TwistCol.gen (spData R D σ hv) g)) g'') -
        if g = g'' then TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩ else 0 := fun g ↦ by
      generalize hu : TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩ = u
      have huL : tpt (eP1 (withPin := true) R g.vert) ((spData R D σ hv).f g) * u = u :=
        hu ▸ TwistCol.f_ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩
      rw [← huL]; clear huL hu
      induction u using induction_tpt with
      | h0 => simp [map_zero, op_zero, zero_rsmul (spBimMod R D σ hv), tpt_zero_right]; exact (tpt_zero_right _).symm
      | hadd u₁ u₂ h₁ h₂ =>
        rw [mul_add, op_add,
          show HSMul.hSMul (β := (spBimMod R D σ hv).M) (op (tpt (eP1 (withPin := true) R g.vert) ((spData R D σ hv).f g) * u₁) +
              op (tpt (eP1 (withPin := true) R g.vert) ((spData R D σ hv).f g) * u₂)) (TwistCol.gen (spData R D σ hv) g) =
            HSMul.hSMul (β := (spBimMod R D σ hv).M) (op (tpt (eP1 (withPin := true) R g.vert) ((spData R D σ hv).f g) * u₁)) (TwistCol.gen (spData R D σ hv) g) +
            HSMul.hSMul (β := (spBimMod R D σ hv).M) (op (tpt (eP1 (withPin := true) R g.vert) ((spData R D σ hv).f g) * u₂)) (TwistCol.gen (spData R D σ hv) g) from
            add_smul _ _ _,
          TwistCol.ent_add, Pi.add_apply, tpt_add_right]
        simp_rw [map_add, mul_add, Finset.sum_add_distrib]
        rw [h₁, h₂]; split_ifs <;> abel
      | htpt p q r w hr hw =>
        let eg : (p1Alg R true).A := eP1 (withPin := true) R g.vert
        rw [tpt_mul_of_zero (eP1_mem R g.vert) ((spData R D σ hv).f_mem g)]
        have hre : r * eg ∈ (p1Alg R true).grading p := by
          simpa [eg] using SetLike.mul_mem_graded hr (eP1_mem R g.vert)
        change ∑ gm, ∑ β, evPM R D σ hv g'' gm ((p1DiagResData R).δ (.inl v) (.inr β)) *
            foxPM R D σ hv β gm g (tpt (r * eg) ((spData R D σ hv).f g * w)) = _
        simp_rw [foxPM_tpt R D σ hv _ _ g hre, mul_smul_comm, ← mul_assoc, ← Finset.smul_sum, ← Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [← evPM_mul, ← map_sum]
        letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
        letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
        let ev : (p1Alg R true).A := eP1 (withPin := true) R v
        have hfox : (∑ β : Crossing.P1Arrow, (p1DiagResData R).δ (.inl v) (.inr β) *
              (show (p1Env R).A from foxDeriv (p1Data R true).toQuiverDGData β (r * eg))) =
              Env.pt (p1PinFD R).toDGA ev (ev * (r * eg)) -
              Env.pt (p1PinFD R).toDGA ((r * eg) * ev) ev :=
          sum_diagVertCoeff_mul_foxDeriv (p1Data R true).toQuiverDGData v (r * eg)
        rw [show (∑ β : Crossing.P1Arrow, (p1DiagResData R).δ (.inl v) (.inr β) *
              (show (p1Env R).A from foxDeriv (p1Data R true).toQuiverDGData β (r * eg))) = _ from hfox,
          map_sub, sub_mul, smul_sub,
          evPM_pt_zero R D σ hv g'' g (eP1_mem R v), tpt_mul_tpt_one,
          evPM_pt R D σ hv g'' g (by simpa using SetLike.mul_mem_graded hre (eP1_mem R v)),
          smul_mul_assoc, dsp_np_add_smul, spRho_idem R D σ hv v g'' g,
          spBim_act_tpt R D σ hv hre (tc_gen_mem (spData R D σ hv) g),
          TwistCol.ent_zsmul, Pi.smul_apply, TwistCol.ent_smul, TwistEnd.mulVec_gen, tpt_zsmul_right]
        congr 1
        · congr 2; rw [map_mul, show ∀ M : (TwistEnd.dga (spData R D σ hv)).A, TwistEnd.val (spData R D σ hv)
              ((spRho R D σ hv).toAlgebraHom (eP1 (withPin := true) R v) * M) g'' g =
              TwistEnd.val (spData R D σ hv) M g'' g from fun M ↦ by
            change ∑ gm : SPIdx, TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (eP1 (withPin := true) R v)) g'' gm *
              TwistEnd.val (spData R D σ hv) M gm g = _
            rw [Finset.sum_eq_single g'' (fun gm _ hgm ↦ by
                  rw [spRho_idem R D σ hv v g'' gm, ite_eq_right (fun hc ↦ hgm hc.1.symm), zero_mul]) (by simp),
              spRho_idem R D σ hv v g'' g'', ite_eq_left ⟨rfl, hy⟩, (M.cut g'' g).1]]
        · by_cases heq : g = g''
          · subst heq; change g.vert = v at hy; subst hy
            rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, mul_assoc, eP1_mul_self_true,
              tpt_mul_tpt_one]
            have : (spData R D σ hv).f g * ((spData R D σ hv).f g * w) = (spData R D σ hv).f g * w := by
              rw [← mul_assoc, (spData R D σ hv).f_idem g]
            rw [this, ← dsp_np_add_smul, dsp_np_sq_smul]
          · rw [ite_eq_right (fun hc ↦ heq hc.1.symm), ite_eq_right heq, tpt_zero_right, zero_mul, smul_zero]
    calc _ = ∑ g : SPIdx, ∑ gm : SPIdx, ∑ β : Crossing.P1Arrow,
              evPM R D σ hv g'' gm ((p1DiagResData R).δ (.inl v) (.inr β)) *
                foxPM R D σ hv β gm g (TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩) :=
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ g : SPIdx, (tpt (eP1 (withPin := true) R v) (TwistCol.ent (spData R D σ hv)
            (HSMul.hSMul (β := (spBimMod R D σ hv).M)
              (op (TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩)) (TwistCol.gen (spData R D σ hv) g)) g'') -
            if g = g'' then TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩ else 0) :=
          Finset.sum_congr rfl fun g _ ↦ hterm g
      _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_eq_single g'' (fun g _ hg ↦ ite_eq_right hg) (by simp),
            ite_eq_left rfl, ← tpt_sum_right]
          congr 1
          · congr 1
            change _ = TwistCol.ent (spData R D σ hv) (∑ y : PMIdx, _) g''
            rw [TwistCol.ent_sum, Finset.sum_apply, ← Finset.sum_subset
              (Finset.subset_univ (Finset.univ.filter fun y : PMIdx ↦ y.1.1.isLeft))
              (by
                rintro ⟨⟨_ | _, _⟩, _⟩ _ h
                · simp at h
                · letI := (spBimMod R D σ hv).rmodule
                  change TwistCol.ent (spData R D σ hv) (HSMul.hSMul (β := (spBimMod R D σ hv).M) _ (0 : (spBimMod R D σ hv).M)) g'' = 0
                  rw [smul_zero]; rfl)]
            refine Finset.sum_bij (fun g _ ↦ ⟨(.inl g.vert, g), rfl⟩) (fun _ _ ↦ by simp)
              (fun _ _ _ _ h ↦ (Prod.mk.inj (Subtype.mk.inj h)).2)
              (fun ⟨⟨s, gm⟩, hgm⟩ hx ↦ by
                cases s with
                | inr _ => simp at hx
                | inl w => change gm.vert = w at hgm; subst hgm; exact ⟨gm, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
          · congr 1; apply Subtype.ext; exact Prod.ext (congrArg Sum.inl (show g''.vert = v from hy)) rfl
  · -- Row `(.inr γ, g'')`
    rw [ent_d, tc_ent_sub, tc_ent_sub, Pi.sub_apply, Pi.sub_apply]
    change _ = (0 : (p1AV R).A) - TwistCol.ent (pmData R D σ hv) x ⟨(.inr γ, g''), hy⟩ -
      ∑ g : SPIdx, foxPM R D σ hv γ g'' g (TwistCol.ent (pmData R D σ hv) ((pmMod R D σ hv).d x) ⟨(.inl g.vert, g), rfl⟩)
    rw [zero_sub]
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
    have hD_fox : ∀ (g : SPIdx) (u : (p1AV R).A),
        (∑ β : Crossing.P1Arrow, ∑ gm : SPIdx,
          evPM R D σ hv g'' gm ((p1DiagResData R).δ (.inr γ) (.inr β)) * foxPM R D σ hv β gm g u) +
        sgn (p1DiagResData R) (.inr γ) • (∑ gm : SPIdx, tpt (eP1 (withPin := true) R γ.2.1) ((spData R D σ hv).δ g'' gm) * foxPM R D σ hv γ gm g u) +
        sgn (pmData R D σ hv) ⟨(.inr γ, g''), hy⟩ • (p1AV R).d (foxPM R D σ hv γ g'' g u) +
        (∑ gm : SPIdx, foxPM R D σ hv γ g'' gm (tpt (eP1 (withPin := true) R gm.vert) ((spData R D σ hv).δ gm g) * u)) +
        foxPM R D σ hv γ g'' g (sgn (pmData R D σ hv) ⟨(.inl g.vert, g), rfl⟩ • (p1AV R).d u) = 0 := by
      intro g u
      induction u using induction_tpt with
      | h0 => simp [map_zero]
      | hadd u₁ u₂ h₁ h₂ =>
        simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib] at h₁ h₂ ⊢
        rw [show ∀ a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 : (p1AV R).A,
            (a1 + a2) + (b1 + b2) + (c1 + c2) + (d1 + d2) + (e1 + e2) =
            (a1 + b1 + c1 + d1 + e1) + (a2 + b2 + c2 + d2 + e2) from fun _ _ _ _ _ _ _ _ _ _ ↦ by abel,
          h₁, h₂, add_zero]
      | htpt p q r w hr hw =>
        have h1 : ∑ β : Crossing.P1Arrow, ∑ gm : SPIdx,
            evPM R D σ hv g'' gm ((p1DiagResData R).δ (.inr γ) (.inr β)) * foxPM R D σ hv β gm g (tpt r w) =
            -((p * (spData R D σ hv).deg g).negOnePow : ℤ) •
              (evPM R D σ hv g'' g (foxDeriv (p1Data R true).toQuiverDGData γ ((p1Alg R true).d r) -
                ((γ.2.2.1.deg).negOnePow : ℤ) • (Env.E (p1Data R true).algebra).d (foxDeriv (p1Data R true).toQuiverDGData γ r)) * tpt 1 w) := by
          rw [show (p1Alg R true).d r = (p1Data R true).algebra.d r from rfl,
            show γ.2.2.1.deg = (p1Data R true).degree γ.2.2 from rfl,
            ← eq_sub_of_add_eq (foxDeriv_d (p1Data R true).toQuiverDGData γ r), map_sum,
            Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [evPM_mul, Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun gm _ ↦ ?_
          rw [foxPM_tpt R D σ hv β gm g hr w, mul_smul_comm, ← mul_assoc,
            show (p1DiagResData R).δ (.inr γ) (.inr β) =
              -foxDeriv (p1Data R true).toQuiverDGData γ ((p1Alg R true).d (ofArrow β.2.2)) from rfl,
            map_neg, neg_mul, neg_mul, smul_neg, neg_zsmul]
        have h2 : sgn (p1DiagResData R) (.inr γ) • (∑ gm : SPIdx,
            tpt (eP1 (withPin := true) R γ.2.1) ((spData R D σ hv).δ g'' gm) * foxPM R D σ hv γ gm g (tpt r w)) =
            (((γ.2.2.1.deg - 1) + p * (spData R D σ hv).deg g).negOnePow : ℤ) •
              ((∑ gm : SPIdx, tpt 1 ((spData R D σ hv).δ g'' gm) *
                evPM R D σ hv gm g (foxDeriv (p1Data R true).toQuiverDGData γ r)) * tpt 1 w) := by
          simp_rw [foxPM_tpt R D σ hv γ _ g hr w, mul_smul_comm, ← Finset.smul_sum, sgn,
            Finset.sum_mul, ← mul_assoc]
          rw [show (p1DiagResData R).deg (.inr γ) = γ.2.2.1.deg - 1 from rfl, dsp_np_add_smul]
          refine congrArg _ (Finset.sum_congr rfl fun gm _ ↦ ?_); congr 1
          have := congrArg (evPM R D σ hv gm g) (show Env.pt (p1Data R true).algebra (eP1 (withPin := true) R γ.2.1) 1 *
              foxDeriv (p1Data R true).toQuiverDGData γ r = foxDeriv (p1Data R true).toQuiverDGData γ r by
            rw [← foxDeriv_left (p1Data R true).toQuiverDGData γ r, ← mul_assoc]
            have hm1 : Env.pt (p1Data R true).algebra (eP1 (withPin := true) R γ.2.1) 1 *
                Env.pt (p1Data R true).algebra (vertexIdempotent R γ.2.1) (vertexIdempotent R γ.1) =
                Env.pt (p1Data R true).algebra (vertexIdempotent R γ.2.1) (vertexIdempotent R γ.1) := by
              rw [show (vertexIdempotent R γ.2.1 : (p1Data R true).algebra.A) = eP1 (withPin := true) R γ.2.1 from rfl,
                show (vertexIdempotent R γ.1 : (p1Data R true).algebra.A) = eP1 (withPin := true) R γ.1 from rfl,
                Env.pt_mul (p1Data R true).algebra (eP1_mem R γ.2.1) (SetLike.one_mem_graded _) (eP1_mem R γ.2.1) (eP1_mem R γ.1),
                show (0 * 0 + 0 * 0 : ℤ) = 0 from rfl, Int.negOnePow_zero, one_smul, eP1_mul_self_true, one_mul]
            rw [hm1])
          rw [← this, evPM_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun gn _ ↦ ?_
          rw [← mul_assoc, ← mul_assoc,
            show evPM R D σ hv gm gn (Env.pt (p1Data R true).algebra (eP1 (withPin := true) R γ.2.1) 1) =
              evPM R D σ hv gm gn (Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R γ.2.1) 1) from rfl,
            evPM_pt_zero R D σ hv gm gn (eP1_mem R _) 1,
            tpt_mul_of_left_zero (eP1_mem R _) ((spData R D σ hv).δ_mem _ _) (eP1_mem R _)
              ((spRho R D σ hv).map_grading 0 1 (SetLike.one_mem_graded _) gm gn),
            tpt_mul_of_left_zero (SetLike.one_mem_graded _) ((spData R D σ hv).δ_mem _ _) (eP1_mem R _)
              ((spRho R D σ hv).map_grading 0 1 (SetLike.one_mem_graded _) gm gn),
            eP1_mul_self_true, mul_one]
        have h3 : sgn (pmData R D σ hv) ⟨(.inr γ, g''), hy⟩ • (p1AV R).d (foxPM R D σ hv γ g'' g (tpt r w)) =
            (((γ.2.2.1.deg - 1 + (spData R D σ hv).deg g'') + p * (spData R D σ hv).deg g).negOnePow : ℤ) •
              ((p1AV R).d (evPM R D σ hv g'' g (foxDeriv (p1Data R true).toQuiverDGData γ r)) * tpt 1 w) +
            (((p - 1 + (spData R D σ hv).deg g + p * (spData R D σ hv).deg g)).negOnePow : ℤ) •
              (evPM R D σ hv g'' g (foxDeriv (p1Data R true).toQuiverDGData γ r) * tpt 1 ((vAlg R).d w)) := by
          rw [foxPM_tpt R D σ hv γ g'' g hr w, map_zsmul,
            (p1AV R).leibniz _ q _ _ (evPM_mem R D σ hv g'' g (foxDeriv_mem (p1Data R true).toQuiverDGData γ hr))
              (by simpa using tpt_mem (SetLike.one_mem_graded _) hw),
            tpt_d_of_left_zero (SetLike.one_mem_graded _) (by rw [show (1 : (p1Alg R true).A) = 1 from rfl]; exact (p1Alg R true).d_one),
            smul_add, smul_add,
            show sgn (pmData R D σ hv) ⟨(.inr γ, g''), hy⟩ = ((γ.2.2.1.deg - 1 + (spData R D σ hv).deg g'').negOnePow : ℤ) from rfl,
            dsp_np_add_smul, dsp_np_add_smul]
          congr 1
          rw [dsp_np_add_smul, show (p1Data R true).degree γ.2.2 = γ.2.2.1.deg from rfl]
          exact dsp_np_congr_smul ⟨0, by ring⟩ _
        have h4 : ∑ gm : SPIdx, foxPM R D σ hv γ g'' gm
            (tpt (eP1 (withPin := true) R gm.vert) ((spData R D σ hv).δ gm g) * tpt r w) =
            ((p + p * (spData R D σ hv).deg g).negOnePow : ℤ) •
              ((∑ gm : SPIdx, evPM R D σ hv g'' gm (foxDeriv (p1Data R true).toQuiverDGData γ r) *
                tpt 1 ((spData R D σ hv).δ gm g)) * tpt 1 w) := by
          rw [Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun gm _ ↦ ?_
          rw [tpt_mul_of_left_zero (eP1_mem R _) ((spData R D σ hv).δ_mem gm g) hr hw, map_zsmul,
            foxPM_tpt R D σ hv γ g'' gm (by simpa using SetLike.mul_mem_graded hr (eP1_mem R _)),
            foxDeriv_mul (p1Data R true).toQuiverDGData γ hr (eP1_mem R _),
            foxDeriv_vertexIdempotent, zero_mul, smul_zero, add_zero,
            evPM_mul, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum]
          rw [Finset.sum_eq_single gm (fun gn _ hgn ↦ by
                rw [show evPM R D σ hv gn gm (Env.pt (p1Data R true).algebra 1 (eP1 (withPin := true) R gm.vert)) =
                    evPM R D σ hv gn gm (Env.pt (p1PinFD R).toDGA 1 (eP1 (withPin := true) R gm.vert)) from rfl,
                  evPM_pt_zero R D σ hv gn gm (SetLike.one_mem_graded _),
                  spRho_idem R D σ hv gm.vert gn gm, ite_eq_right (fun hc ↦ hgn hc.1), tpt_zero_right,
                  mul_zero, zero_mul, smul_zero, smul_zero]) (by simp),
            show evPM R D σ hv gm gm (Env.pt (p1Data R true).algebra 1 (eP1 (withPin := true) R gm.vert)) =
              evPM R D σ hv gm gm (Env.pt (p1PinFD R).toDGA 1 (eP1 (withPin := true) R gm.vert)) from rfl,
            evPM_pt_zero R D σ hv gm gm (SetLike.one_mem_graded _),
            spRho_idem R D σ hv gm.vert gm gm, ite_eq_left ⟨rfl, rfl⟩,
            dsp_np_add_smul, mul_assoc, tpt_mul_tpt_one, ← mul_assoc, (spData R D σ hv).δ_left,
            mul_assoc, tpt_mul_tpt_one]
          exact dsp_np_congr_smul ⟨0, by ring⟩ _
        have h5 : foxPM R D σ hv γ g'' g (sgn (pmData R D σ hv) ⟨(.inl g.vert, g), rfl⟩ • (p1AV R).d (tpt r w)) =
            (((spData R D σ hv).deg g + (p + 1) * (spData R D σ hv).deg g).negOnePow : ℤ) •
              (evPM R D σ hv g'' g (foxDeriv (p1Data R true).toQuiverDGData γ ((p1Alg R true).d r)) * tpt 1 w) +
            (((spData R D σ hv).deg g + p + p * (spData R D σ hv).deg g).negOnePow : ℤ) •
              (evPM R D σ hv g'' g (foxDeriv (p1Data R true).toQuiverDGData γ r) * tpt 1 ((vAlg R).d w)) := by
          rw [tpt_d hr w, smul_add, map_add, map_zsmul, map_zsmul, map_zsmul,
            foxPM_tpt R D σ hv γ g'' g ((p1Alg R true).d_mem p r hr) w,
            foxPM_tpt R D σ hv γ g'' g hr ((vAlg R).d w),
            show sgn (pmData R D σ hv) ⟨(.inl g.vert, g), rfl⟩ = (((spData R D σ hv).deg g).negOnePow : ℤ) by
              change ((0 + (spData R D σ hv).deg g).negOnePow : ℤ) = _; rw [zero_add],
            dsp_np_add_smul, dsp_np_add_smul, dsp_np_add_smul]
        have hev_d := evPM_d R D σ hv g'' g (foxDeriv_mem (p1Data R true).toQuiverDGData γ hr)
        rw [h1, h2, h3, h4, h5, map_sub, map_zsmul,
          show evPM R D σ hv g'' g ((Env.E (p1Data R true).algebra).d (foxDeriv (p1Data R true).toQuiverDGData γ r)) = _ from hev_d]
        simp_rw [sub_mul, add_mul, smul_sub, smul_add, dsp_np_add_smul]
        have hs1 : ∀ z : (p1AV R).A, -((p * (spData R D σ hv).deg g).negOnePow : ℤ) • z +
            (((spData R D σ hv).deg g + (p + 1) * (spData R D σ hv).deg g).negOnePow : ℤ) • z = 0 := fun z ↦ by
          rw [dsp_np_congr_smul ⟨(spData R D σ hv).deg g, by ring⟩ (b := p * (spData R D σ hv).deg g) z, neg_zsmul, neg_add_cancel]
        have hs2 : ∀ z : (p1AV R).A,
            ((p * (spData R D σ hv).deg g + γ.2.2.1.deg).negOnePow : ℤ) • z +
            ((γ.2.2.1.deg - 1 + p * (spData R D σ hv).deg g).negOnePow : ℤ) • z = 0 := fun z ↦
          dsp_np_odd_add_zero ⟨0, by ring⟩ z
        have hs3 : ∀ z : (p1AV R).A,
            ((p * (spData R D σ hv).deg g + γ.2.2.1.deg + (spData R D σ hv).deg g'').negOnePow : ℤ) • z +
            ((γ.2.2.1.deg - 1 + (spData R D σ hv).deg g'' + p * (spData R D σ hv).deg g).negOnePow : ℤ) • z = 0 := fun z ↦
          dsp_np_odd_add_zero ⟨0, by ring⟩ z
        have hs4 : ∀ z : (p1AV R).A,
            -((p * (spData R D σ hv).deg g + γ.2.2.1.deg + (p - γ.2.2.1.deg)).negOnePow : ℤ) • z +
            ((p + p * (spData R D σ hv).deg g).negOnePow : ℤ) • z = 0 := fun z ↦ by
          rw [dsp_np_congr_smul ⟨0, by ring⟩ (a := p + p * (spData R D σ hv).deg g)
            (b := p * (spData R D σ hv).deg g + γ.2.2.1.deg + (p - γ.2.2.1.deg)), neg_zsmul, neg_add_cancel]
        have hs5 : ∀ z : (p1AV R).A,
            ((p - 1 + (spData R D σ hv).deg g + p * (spData R D σ hv).deg g).negOnePow : ℤ) • z +
            (((spData R D σ hv).deg g + p + p * (spData R D σ hv).deg g).negOnePow : ℤ) • z = 0 := fun z ↦
          dsp_np_odd_add_zero ⟨-1, by ring⟩ z
        have hdeg_eq : (p - (p1Data R true).toQuiverDGData.degree γ.2.2 : ℤ) = p - γ.2.2.1.deg := rfl
        rw [hdeg_eq]
        -- Combine by cancelling the 5 matched pairs via `hs1..hs5`.
        have hm2 : ∀ (a b c w : (p1AV R).A), (a + b - c) * w = a * w + b * w - c * w := fun _ _ _ _ ↦ by rw [sub_mul, add_mul]
        rw [hm2, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_sub, smul_add,
          neg_zsmul, neg_zsmul, neg_zsmul, neg_zsmul, dsp_np_add_smul, dsp_np_add_smul, dsp_np_add_smul]
        let z1 : (p1AV R).A := evPM R D σ hv g'' g (foxDeriv (p1Data R true).toQuiverDGData γ ((p1Alg R true).d r)) * tpt 1 w
        let z2 : (p1AV R).A := (∑ gm : SPIdx, tpt 1 ((spData R D σ hv).δ g'' gm) * evPM R D σ hv gm g (foxDeriv (p1Data R true).toQuiverDGData γ r)) * tpt 1 w
        let z3 : (p1AV R).A := (p1AV R).d (evPM R D σ hv g'' g (foxDeriv (p1Data R true).toQuiverDGData γ r)) * tpt 1 w
        let z4 : (p1AV R).A := (∑ gm : SPIdx, evPM R D σ hv g'' gm (foxDeriv (p1Data R true).toQuiverDGData γ r) * tpt 1 ((spData R D σ hv).δ gm g)) * tpt 1 w
        let z5 : (p1AV R).A := evPM R D σ hv g'' g (foxDeriv (p1Data R true).toQuiverDGData γ r) * tpt 1 ((vAlg R).d w)
        have h1' : -(((p * (spData R D σ hv).deg g).negOnePow : ℤ) • z1) +
            (((spData R D σ hv).deg g + (p + 1) * (spData R D σ hv).deg g).negOnePow : ℤ) • z1 = 0 := by
          rw [← neg_zsmul]; exact hs1 z1
        have h4' : -(((p * (spData R D σ hv).deg g + (γ.2.2.1.deg + (p - γ.2.2.1.deg))).negOnePow : ℤ) • z4) +
            ((p + p * (spData R D σ hv).deg g).negOnePow : ℤ) • z4 = 0 := by
          rw [← neg_zsmul, ← add_assoc]; exact hs4 z4
        have h3' : (((p * (spData R D σ hv).deg g + (γ.2.2.1.deg + (spData R D σ hv).deg g'')).negOnePow : ℤ) • z3) +
            (((γ.2.2.1.deg - 1 + (spData R D σ hv).deg g'' + p * (spData R D σ hv).deg g).negOnePow : ℤ) • z3) = 0 := by
          rw [← add_assoc]; exact hs3 z3
        have h5z : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : (p1AV R).A,
            (-a₁ + a₂ = 0) → (b₁ + b₂ = 0) → (c₁ + c₂ = 0) → (-d₁ + d₂ = 0) → (e₁ + e₂ = 0) →
            -a₁ - (-b₁ + -c₁ - -d₁) + b₂ + (c₂ + e₁) + d₂ + (a₂ + e₂) = 0 :=
          fun a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ ha hb hc hd he ↦ by
            calc _ = (-a₁ + a₂) + (b₁ + b₂) + (c₁ + c₂) + (-d₁ + d₂) + (e₁ + e₂) := by abel
              _ = 0 := by rw [ha, hb, hc, hd, he]; simp
        rw [show p * (spData R D σ hv).deg g + 1 * (spData R D σ hv).deg g =
            (p + 1) * (spData R D σ hv).deg g by ring]
        exact h5z
          (((p * (spData R D σ hv).deg g).negOnePow : ℤ) • z1)
          ((((spData R D σ hv).deg g + (p + 1) * (spData R D σ hv).deg g).negOnePow : ℤ) • z1)
          (((p * (spData R D σ hv).deg g + γ.2.2.1.deg).negOnePow : ℤ) • z2)
          (((γ.2.2.1.deg - 1 + p * (spData R D σ hv).deg g).negOnePow : ℤ) • z2)
          (((p * (spData R D σ hv).deg g + (γ.2.2.1.deg + (spData R D σ hv).deg g'')).negOnePow : ℤ) • z3)
          (((γ.2.2.1.deg - 1 + (spData R D σ hv).deg g'' + p * (spData R D σ hv).deg g).negOnePow : ℤ) • z3)
          (((p * (spData R D σ hv).deg g + (γ.2.2.1.deg + (p - γ.2.2.1.deg))).negOnePow : ℤ) • z4)
          (((p + p * (spData R D σ hv).deg g).negOnePow : ℤ) • z4)
          (((p - 1 + (spData R D σ hv).deg g + p * (spData R D σ hv).deg g).negOnePow : ℤ) • z5)
          ((((spData R D σ hv).deg g + p + p * (spData R D σ hv).deg g).negOnePow : ℤ) • z5)
          h1' (hs2 z2) h3' h4' (hs5 z5)
    have hD_arr : ∀ (α : Crossing.P1Arrow) (g : SPIdx) (hg : g.vert = α.1) (u : (p1AV R).A),
        tpt (eP1 (withPin := true) R α.2.1) ((spData R D σ hv).f g) * u = u →
        ∑ gm : SPIdx, foxPM R D σ hv γ g'' gm
          (evPM R D σ hv gm g ((p1DiagResData R).δ (.inl gm.vert) (.inr α)) * u) =
        if α = γ ∧ g = g'' then -u else 0 := by
      intro α g hg u huL
      rw [← huL]; clear huL
      obtain ⟨l, rfl⟩ := p1LabelEquivArrow.surjective α
      change g.vert = l.src at hg
      change ∑ gm : SPIdx, foxPM R D σ hv γ g'' gm
          (evPM R D σ hv gm g ((p1DiagResData R).δ (.inl gm.vert) (.inr (p1LabelEquivArrow l))) *
            (tpt (eP1 (withPin := true) R l.tgt) ((spData R D σ hv).f g) * u)) =
        if p1LabelEquivArrow l = γ ∧ g = g'' then
          -(tpt (eP1 (withPin := true) R l.tgt) ((spData R D σ hv).f g) * u) else 0
      induction u using induction_tpt with
      | h0 => simp [map_zero]
      | hadd u₁ u₂ h₁ h₂ =>
        simp only [mul_add, map_add, Finset.sum_add_distrib] at h₁ h₂ ⊢
        rw [h₁, h₂]; split_ifs <;> abel
      | htpt p q r w hr hw =>
        let eTgt : (p1Alg R true).A := eP1 (withPin := true) R l.tgt
        rw [tpt_mul_of_zero (eP1_mem R l.tgt) ((spData R D σ hv).f_mem g)]
        have hre : r * eTgt ∈ (p1Alg R true).grading p := by
          simpa [eTgt] using SetLike.mul_mem_graded hr (eP1_mem R l.tgt)
        have hfw : (spData R D σ hv).f g * w ∈ (vAlg R).grading q := by
          simpa using SetLike.mul_mem_graded ((spData R D σ hv).f_mem g) hw
        simp_rw [show ∀ gm : SPIdx, (p1DiagResData R).δ (.inl gm.vert) (.inr (p1LabelEquivArrow l)) =
            (if gm.vert = l.tgt then Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R gm.vert) (p1ArrowElem R l) else 0) -
            (if gm.vert = l.src then Env.pt (p1PinFD R).toDGA (p1ArrowElem R l) (eP1 (withPin := true) R gm.vert) else 0) from
            fun _ ↦ rfl, map_sub, sub_mul, map_sub, Finset.sum_sub_distrib]
        have hL : ∑ gm : SPIdx, foxPM R D σ hv γ g'' gm
            (evPM R D σ hv gm g (if gm.vert = l.tgt then Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R gm.vert) (p1ArrowElem R l) else 0) *
              tpt (r * eTgt) ((spData R D σ hv).f g * w)) =
            ((p * (l.deg + (spData R D σ hv).deg g)).negOnePow : ℤ) •
              (evPM R D σ hv g'' g (foxDeriv (p1Data R true).toQuiverDGData γ (r * eTgt) *
                Env.pt (p1Data R true).algebra 1 (p1ArrowElem R l)) * tpt 1 ((spData R D σ hv).f g * w)) := by
          rw [evPM_mul, Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun gm _ ↦ ?_
          rw [show evPM R D σ hv gm g (Env.pt (p1Data R true).algebra 1 (p1ArrowElem R l)) =
              evPM R D σ hv gm g (Env.pt (p1PinFD R).toDGA 1 (p1ArrowElem R l)) from rfl,
            evPM_pt_zero R D σ hv gm g (SetLike.one_mem_graded _)]
          by_cases hgm : gm.vert = l.tgt
          · rw [ite_eq_left hgm, evPM_pt_zero R D σ hv gm g (eP1_mem R gm.vert),
              tpt_mul_of_left_zero (eP1_mem R gm.vert) ((spRho R D σ hv).map_grading _ _ (p1ArrowElem_mem l) gm g) hre hfw,
              hgm, mul_assoc, show eTgt * eTgt = eTgt from eP1_mul_self_true R l.tgt,
              map_zsmul, foxPM_tpt R D σ hv γ g'' gm hre,
              dsp_np_add_smul, mul_assoc, tpt_mul_tpt_one]
            exact dsp_np_congr_smul ⟨0, by ring⟩ _
          · rw [ite_eq_right hgm, map_zero, zero_mul, map_zero]
            have hz : TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) gm g = 0 := by
              have hc := congrArg (fun M : TwistEnd.Mat (spData R D σ hv) ↦ TwistEnd.val (spData R D σ hv) M gm g)
                (show (spRho R D σ hv).toAlgebraHom (eP1 (withPin := true) R l.tgt) *
                    (spRho R D σ hv).toAlgebraHom (p1ArrowElem R l) =
                    (spRho R D σ hv).toAlgebraHom (p1ArrowElem R l) by rw [← map_mul, p1ArrowElem_left])
              rw [← hc]
              change ∑ gn : SPIdx, TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (eP1 (withPin := true) R l.tgt)) gm gn *
                TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) gn g = 0
              exact Finset.sum_eq_zero fun gn _ ↦ by
                rw [spRho_idem R D σ hv l.tgt gm gn, ite_eq_right (fun h ↦ hgm h.2), zero_mul]
            rw [hz, tpt_zero_right, mul_zero, zero_mul, smul_zero]
        have hR : ∑ gm : SPIdx, foxPM R D σ hv γ g'' gm
            (evPM R D σ hv gm g (if gm.vert = l.src then Env.pt (p1PinFD R).toDGA (p1ArrowElem R l) (eP1 (withPin := true) R gm.vert) else 0) *
              tpt (r * eTgt) ((spData R D σ hv).f g * w)) =
            (((p + l.deg) * (spData R D σ hv).deg g + l.deg * (spData R D σ hv).deg g + l.deg * p).negOnePow : ℤ) •
              (evPM R D σ hv g'' g (foxDeriv (p1Data R true).toQuiverDGData γ ((r * eTgt) * p1ArrowElem R l)) *
                tpt 1 ((spData R D σ hv).f g * w)) := by
          rw [Finset.sum_eq_single g (fun gm _ hgm ↦ by
                by_cases hmv : gm.vert = l.src
                · rw [ite_eq_left hmv, evPM_pt R D σ hv gm g (p1ArrowElem_mem l),
                    spRho_idem R D σ hv gm.vert gm g, ite_eq_right (fun hc ↦ hgm hc.1),
                    tpt_zero_right, smul_zero, zero_mul, map_zero]
                · rw [ite_eq_right hmv, map_zero, zero_mul, map_zero]) (by simp),
            ite_eq_left hg, evPM_pt R D σ hv g g (p1ArrowElem_mem l),
            spRho_idem R D σ hv g.vert g g, ite_eq_left ⟨rfl, rfl⟩,
            smul_mul_assoc, map_zsmul, tpt_mul (p1ArrowElem_mem l) ((spData R D σ hv).f_mem g) hre hfw,
            zero_mul, zero_add, ← mul_assoc, (spData R D σ hv).f_idem g, map_zsmul,
            foxPM_tpt R D σ hv γ g'' g (SetLike.mul_mem_graded hre (p1ArrowElem_mem l)),
            dsp_np_add_smul, dsp_np_add_smul]
          exact dsp_np_congr_smul ⟨0, by ring⟩ _
        change (∑ gm : SPIdx, _) - (∑ gm : SPIdx, _) = _
        rw [hL, hR, foxDeriv_mul (p1Data R true).toQuiverDGData γ hre (p1ArrowElem_mem l),
          show ∀ (x y : (Env.E (p1Data R true).algebra).A),
            evPM R D σ hv g'' g (x + ((p * l.deg).negOnePow : ℤ) • y) =
            evPM R D σ hv g'' g x + ((p * l.deg).negOnePow : ℤ) • evPM R D σ hv g'' g y from
            fun x y ↦ by rw [map_add, map_zsmul],
          show ∀ (a b c : (p1AV R).A), (a + b) * c = a * c + b * c from fun _ _ _ ↦ add_mul _ _ _,
          smul_mul_assoc, smul_add, dsp_np_add_smul]
        rw [dsp_np_congr_smul ⟨l.deg * (spData R D σ hv).deg g, by ring⟩
          (a := (p + l.deg) * (spData R D σ hv).deg g + l.deg * (spData R D σ hv).deg g + l.deg * p)
          (b := p * (l.deg + (spData R D σ hv).deg g)), sub_add_eq_sub_sub, sub_self, zero_sub]
        rw [show p1ArrowElem R l = ofArrow (⟨l, Or.inl rfl, rfl, rfl⟩ : l.src ⟶ l.tgt) from rfl,
          foxDeriv_ofArrow]
        rw [show (if γ = (⟨l.src, ⟨l.tgt, ⟨l, Or.inl rfl, rfl, rfl⟩⟩⟩ : Crossing.P1Arrow) then
              Env.pt (p1Data R true).algebra (vertexIdempotent R l.tgt) (vertexIdempotent R l.src) else 0) =
            (if γ = p1LabelEquivArrow l then
              Env.pt (p1Data R true).algebra (eP1 (withPin := true) R l.tgt) (eP1 (withPin := true) R l.src) else 0) from rfl]
        by_cases hγ : γ = p1LabelEquivArrow l
        · subst hγ; rw [ite_eq_left rfl]
          rw [Env.pt_mul (p1Data R true).algebra (eP1_mem R l.tgt) (eP1_mem R l.src) hre (SetLike.one_mem_graded _),
            show (0 * p + 0 * p : ℤ) = 0 by ring, Int.negOnePow_zero, one_smul,
            mul_one, show r * eTgt * eTgt = r * eTgt by rw [mul_assoc]; exact congrArg (r * ·) (eP1_mul_self_true R l.tgt),
            show evPM R D σ hv g'' g (Env.pt (p1Data R true).algebra (r * eTgt) (eP1 (withPin := true) R l.src)) =
              evPM R D σ hv g'' g (Env.pt (p1PinFD R).toDGA (r * eTgt) (eP1 (withPin := true) R l.src)) from rfl,
            evPM_pt R D σ hv g'' g hre, spRho_idem R D σ hv l.src g'' g]
          by_cases hgg : g = g''
          · subst hgg; rw [ite_eq_left ⟨rfl, hg⟩, smul_mul_assoc, tpt_mul_tpt_one,
              ← mul_assoc, (spData R D σ hv).f_idem g, dsp_np_add_smul,
              dsp_np_congr_smul ⟨0, by ring⟩ (a := (p + l.deg) * (spData R D σ hv).deg g + l.deg * (spData R D σ hv).deg g + l.deg * p + p * l.deg + p * (spData R D σ hv).deg g)
                (b := p * l.deg + p * l.deg + p * (spData R D σ hv).deg g + p * (spData R D σ hv).deg g + l.deg * (spData R D σ hv).deg g + l.deg * (spData R D σ hv).deg g)]
            have hev : Even (p * l.deg + p * l.deg + p * (spData R D σ hv).deg g + p * (spData R D σ hv).deg g +
                l.deg * (spData R D σ hv).deg g + l.deg * (spData R D σ hv).deg g) :=
              ⟨p * l.deg + p * (spData R D σ hv).deg g + l.deg * (spData R D σ hv).deg g, by ring⟩
            rw [Int.negOnePow_even _ hev, Units.val_one, one_zsmul, ite_eq_left ⟨rfl, rfl⟩]
          · rw [ite_eq_right (fun hc ↦ hgg hc.1.symm), ite_eq_right (fun hc ↦ hgg hc.2), tpt_zero_right,
              smul_zero, zero_mul, smul_zero, neg_zero]
        · rw [ite_eq_right hγ, ite_eq_right (fun hc ↦ hγ hc.1.symm), zero_mul, map_zero,
            zero_mul, smul_zero, neg_zero]
    rw [eq_sub_iff_add_eq]
    have hL_sum : (∑ y : PMIdx, (pmData R D σ hv).δ ⟨(.inr γ, g''), hy⟩ y * TwistCol.ent (pmData R D σ hv) (Hfun x) y) +
        sgn (pmData R D σ hv) ⟨(.inr γ, g''), hy⟩ • (p1AV R).d (TwistCol.ent (pmData R D σ hv) (Hfun x) ⟨(.inr γ, g''), hy⟩) =
        ∑ g : SPIdx,
          ((∑ β : Crossing.P1Arrow, ∑ gm : SPIdx,
            evPM R D σ hv g'' gm ((p1DiagResData R).δ (.inr γ) (.inr β)) *
              foxPM R D σ hv β gm g (TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩)) +
           sgn (p1DiagResData R) (.inr γ) • (∑ gm : SPIdx,
            tpt (eP1 (withPin := true) R γ.2.1) ((spData R D σ hv).δ g'' gm) *
              foxPM R D σ hv γ gm g (TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩)) +
           sgn (pmData R D σ hv) ⟨(.inr γ, g''), hy⟩ •
            (p1AV R).d (foxPM R D σ hv γ g'' g (TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩))) := by
      simp_rw [Finset.sum_add_distrib, Finset.smul_sum]
      have hdt : (∑ g : SPIdx, sgn (pmData R D σ hv) ⟨(.inr γ, g''), hy⟩ •
            (p1AV R).d (foxPM R D σ hv γ g'' g (TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩))) =
          sgn (pmData R D σ hv) ⟨(.inr γ, g''), hy⟩ •
            (p1AV R).d (TwistCol.ent (pmData R D σ hv) (Hfun x) ⟨(.inr γ, g''), hy⟩) := by
        rw [← Finset.smul_sum, ← map_sum]; rfl
      rw [hdt]; refine congrArg (· + _) ?_
      have h1 : ∑ y : PMIdx, (pmData R D σ hv).δ ⟨(.inr γ, g''), hy⟩ y * TwistCol.ent (pmData R D σ hv) (Hfun x) y =
          (∑ y : PMIdx, evPM R D σ hv g'' y.1.2 ((p1DiagResData R).δ (.inr γ) y.1.1) * TwistCol.ent (pmData R D σ hv) (Hfun x) y) +
          (∑ y : PMIdx, (if (.inr γ : P1DiagIdx) = y.1.1 then sgn (p1DiagResData R) y.1.1 •
            tpt (eP1 (withPin := true) R (p1DiagLeftV y.1.1)) ((spData R D σ hv).δ g'' y.1.2) else 0) *
            TwistCol.ent (pmData R D σ hv) (Hfun x) y) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ add_mul _ _ _
      rw [h1]; congr 1
      · let F1 (p : P1DiagIdx × SPIdx) : (p1AV R).A := match p.1 with
          | .inl _ => 0
          | .inr β => evPM R D σ hv g'' p.2 ((p1DiagResData R).δ (.inr γ) (.inr β)) *
              ∑ g : SPIdx, foxPM R D σ hv β p.2 g (TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩)
        rw [show (∑ y : PMIdx, evPM R D σ hv g'' y.1.2 ((p1DiagResData R).δ (.inr γ) y.1.1) *
              TwistCol.ent (pmData R D σ hv) (Hfun x) y) =
            ∑ y : PMIdx, F1 y.1 from
          Finset.sum_congr rfl fun y _ ↦ by
            rcases y with ⟨⟨_ | _, _⟩, _⟩
            · exact mul_zero _
            · rfl]
        rw [(sum_subtype_of_zero (fun p : P1DiagIdx × SPIdx ↦ p.2.vert = p1DiagRightV p.1) F1
          (fun p hp ↦ by
            rcases p with ⟨_ | β, gm⟩
            · rfl
            · dsimp only [F1]
              rw [evPM_delta_eq_zero_of_ne R D σ hv (.inr γ) (.inr β) g'' gm (Or.inr hp), zero_mul])).symm,
          Fintype.sum_prod_type, Fintype.sum_sum_type,
          show (∑ _ : Fin 8, ∑ _ : SPIdx, (0 : (p1AV R).A)) = 0 by simp, zero_add]
        dsimp only [F1]
        simp_rw [Finset.mul_sum]
        exact (Finset.sum_congr rfl fun β _ ↦ Finset.sum_comm).trans Finset.sum_comm
      · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y : PMIdx ↦ y.1.1 = .inr γ))
          (fun y _ h ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
            rw [ite_eq_right (Ne.symm h), zero_mul])]
        rw [Finset.sum_comm]
        let G1 (gm : SPIdx) : (p1AV R).A := ∑ g : SPIdx, sgn (p1DiagResData R) (.inr γ) •
          (tpt (eP1 (withPin := true) R γ.2.1) ((spData R D σ hv).δ g'' gm) *
            foxPM R D σ hv γ gm g (TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩))
        refine (Finset.sum_bij (g := fun gm : {gm : SPIdx // gm.vert = γ.1} ↦ G1 gm.1)
          (t := (Finset.univ : Finset {gm : SPIdx // gm.vert = γ.1}))
          (fun ⟨⟨s, gm⟩, hgm⟩ h ↦ ⟨gm, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; rwa [h] at hgm⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun ⟨⟨s₁, g₁⟩, _⟩ h₁ ⟨⟨s₂, g₂⟩, _⟩ h₂ heq ↦ by
            have hs1 := (Finset.mem_filter.mp h₁).2
            have hs2 := (Finset.mem_filter.mp h₂).2
            exact Subtype.ext (Prod.ext (hs1.trans hs2.symm) (Subtype.mk.inj heq)))
          (fun gm _ ↦ ⟨⟨(.inr γ, gm.1), gm.2⟩, by simp, rfl⟩)
          (fun ⟨⟨s, gm⟩, hgm⟩ h ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; subst h
            change (if (.inr γ : P1DiagIdx) = .inr γ then sgn (p1DiagResData R) (.inr γ) •
              tpt (eP1 (withPin := true) R γ.2.1) ((spData R D σ hv).δ g'' gm) else 0) *
              (∑ g : SPIdx, foxPM R D σ hv γ gm g (TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩)) = G1 gm
            rw [ite_eq_left rfl, smul_mul_assoc, Finset.mul_sum, Finset.smul_sum])).trans ?_
        exact (sum_subtype_of_zero (fun gm : SPIdx ↦ gm.vert = γ.1) G1 (fun gm hgm ↦ by
          refine Finset.sum_eq_zero fun g _ ↦ by
            rw [sp_delta_ne_vert R D σ hv (fun heq ↦ hgm (heq.symm.trans hy)), tpt_zero_right, zero_mul, smul_zero])).symm
    have hR_sum : ∑ g : SPIdx, foxPM R D σ hv γ g'' g
        (TwistCol.ent (pmData R D σ hv) ((pmMod R D σ hv).d x) ⟨(.inl g.vert, g), rfl⟩) =
        (∑ g : SPIdx,
          ((∑ gm : SPIdx, foxPM R D σ hv γ g'' gm
              (tpt (eP1 (withPin := true) R gm.vert) ((spData R D σ hv).δ gm g) *
                TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩)) +
           foxPM R D σ hv γ g'' g
              (sgn (pmData R D σ hv) ⟨(.inl g.vert, g), rfl⟩ •
                (p1AV R).d (TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩)))) +
        (-TwistCol.ent (pmData R D σ hv) x ⟨(.inr γ, g''), hy⟩) := by
      simp_rw [ent_d, map_add, map_sum, Finset.sum_add_distrib]
      rw [show (∑ gm : SPIdx, ∑ y : PMIdx, foxPM R D σ hv γ g'' gm
            ((pmData R D σ hv).δ ⟨(.inl gm.vert, gm), rfl⟩ y * TwistCol.ent (pmData R D σ hv) x y)) =
          (∑ g : SPIdx, ∑ gm : SPIdx, foxPM R D σ hv γ g'' gm
            (tpt (eP1 (withPin := true) R gm.vert) ((spData R D σ hv).δ gm g) *
              TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩)) +
          (∑ y ∈ Finset.univ.filter (fun y : PMIdx ↦ y.1.1.isRight), ∑ gm : SPIdx, foxPM R D σ hv γ g'' gm
            (evPM R D σ hv gm y.1.2 ((p1DiagResData R).δ (.inl gm.vert) y.1.1) * TwistCol.ent (pmData R D σ hv) x y)) by
        rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not _ (fun y : PMIdx ↦ y.1.1.isRight), add_comm]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_bij (fun ⟨⟨s, g⟩, hg⟩ h ↦ g) (fun _ _ ↦ Finset.mem_univ _)
            (fun ⟨⟨s₁, g₁⟩, hg₁⟩ h₁ ⟨⟨s₂, g₂⟩, hg₂⟩ h₂ heq ↦ by
              cases s₁ with
              | inr _ => simp at h₁
              | inl v₁ => cases s₂ with
                | inr _ => simp at h₂
                | inl v₂ => dsimp only at heq; subst heq; change g₁.vert = v₁ at hg₁; change g₁.vert = v₂ at hg₂
                            cases hg₁; cases hg₂; rfl)
            (fun g _ ↦ ⟨⟨(.inl g.vert, g), rfl⟩, by simp, rfl⟩)
            (fun ⟨⟨s, g⟩, hg⟩ h ↦ by
              cases s with
              | inr _ => simp at h
              | inl v =>
                change g.vert = v at hg; subst hg
                refine Finset.sum_congr rfl fun gm _ ↦ ?_
                change foxPM R D σ hv γ g'' gm ((evPM _ _ _ _ _ _ 0 +
                  if (.inl gm.vert : P1DiagIdx) = .inl g.vert then
                    sgn (p1DiagResData R) (.inl g.vert) • tpt (eP1 (withPin := true) R g.vert) ((spData R D σ hv).δ gm g) else 0) * _) = _
                rw [map_zero, zero_add]; by_cases hmv : gm.vert = g.vert
                · rw [ite_eq_left (congrArg Sum.inl hmv), show sgn (p1DiagResData R) (.inl g.vert) = 1 from rfl,
                    one_zsmul, hmv]
                · rw [ite_eq_right (fun hc ↦ hmv (Sum.inl.inj hc)), zero_mul,
                    sp_delta_ne_vert R D σ hv hmv, tpt_zero_right, zero_mul])
        · refine Finset.sum_congr rfl fun ⟨⟨s, g⟩, hg⟩ h ↦ Finset.sum_congr rfl fun gm _ ↦ ?_
          cases s with
          | inl _ => simp at h
          | inr α =>
            change foxPM R D σ hv γ g'' gm ((evPM _ _ _ _ _ _ _ +
              if (.inl gm.vert : P1DiagIdx) = .inr α then _ else 0) * _) = _
            rw [ite_eq_right (by intro hc; cases hc), add_zero]]
      have harr : ∑ y ∈ Finset.univ.filter (fun y : PMIdx ↦ y.1.1.isRight), ∑ gm : SPIdx,
          foxPM R D σ hv γ g'' gm (evPM R D σ hv gm y.1.2 ((p1DiagResData R).δ (.inl gm.vert) y.1.1) *
            TwistCol.ent (pmData R D σ hv) x y) =
          -TwistCol.ent (pmData R D σ hv) x ⟨(.inr γ, g''), hy⟩ := by
        rw [Finset.sum_eq_single ⟨(.inr γ, g''), hy⟩
          (fun ⟨⟨s, g⟩, hg⟩ h hne ↦ by
            cases s with
            | inl _ => simp at h
            | inr α =>
              rw [hD_arr α g hg _ (TwistCol.f_ent (pmData R D σ hv) x ⟨(.inr α, g), hg⟩),
                ite_eq_right (by rintro ⟨rfl, rfl⟩; exact hne rfl)])
          (by simp)]
        rw [hD_arr γ g'' hy _ (TwistCol.f_ent (pmData R D σ hv) x ⟨(.inr γ, g''), hy⟩), ite_eq_left ⟨rfl, rfl⟩]
      rw [harr]; abel
    rw [hL_sum, hR_sum, ← add_assoc, ← Finset.sum_add_distrib,
      Finset.sum_eq_zero fun g _ ↦ by
        have := hD_fox g (TwistCol.ent (pmData R D σ hv) x ⟨(.inl g.vert, g), rfl⟩)
        simpa only [add_assoc] using this, zero_add]

set_option maxHeartbeats 800000 in
private lemma pmQ1_qi (P : SPProjBimMap R D H σ hv hφ) :
    (∀ (m : ℤ) (y : (regPhiMod R).M), y ∈ (regPhiMod R).grading m → (regPhiMod R).d y = 0 →
      ∃ (x : (pmMod R D σ hv).M) (h : (regPhiMod R).M),
        x ∈ (pmMod R D σ hv).grading m ∧ (pmMod R D σ hv).d x = 0 ∧
        h ∈ (regPhiMod R).grading (m - 1) ∧ (regPhiMod R).d h = (pmQ1 R D H σ hv hφ P).toFun x - y) ∧
    (∀ (m : ℤ) (x : (pmMod R D σ hv).M), x ∈ (pmMod R D σ hv).grading (m + 1) → (pmMod R D σ hv).d x = 0 →
      (∃ y : (regPhiMod R).M, y ∈ (regPhiMod R).grading m ∧ (regPhiMod R).d y = (pmQ1 R D H σ hv hφ P).toFun x) →
      ∃ u : (pmMod R D σ hv).M, u ∈ (pmMod R D σ hv).grading m ∧ (pmMod R D σ hv).d u = x) := by
  have hpi_surj : ∀ (v : Fin 8) (m : ℤ) (y : (vAlg R).A),
      y ∈ (vAlg R).grading m → eV R v * y = y → (vAlg R).d y = 0 →
      ∃ (z : (TwistCol.module (spData R D σ hv)).M) (h : (vAlg R).A),
        z ∈ (TwistCol.module (spData R D σ hv)).grading m ∧
        (TwistCol.module (spData R D σ hv)).d z = 0 ∧
        h ∈ (vAlg R).grading (m - 1) ∧
        (vAlg R).d h = (∑ g : SPIdx, spPiRaw R D H σ hv hφ g.vert g * TwistCol.ent (spData R D σ hv) z g) - y :=
    fun v m y hy hyL hyd ↦ by
      let z : (TwistCol.module (spData R D σ hv)).M :=
        ((op y) • (ηVertSP R D H σ hv hφ v))
      let hv0 : (vAlg R).A := match v with | 2 => spHom2 R D H σ hv hφ | 3 => spHom3 R D H σ hv hφ | _ => 0
      have hhv0_mem : hv0 ∈ (vAlg R).grading (-1) := by
        fin_cases v
        all_goals first | exact Submodule.zero_mem _ | exact (spSec2_spec R D H σ hv hφ).2.2.2.2.1 | exact (spSec3_spec R D H σ hv hφ).2.2.2.2.1
      refine ⟨z, -(hv0 * y), ?_, ?_, ?_, ?_⟩
      · have h := (TwistCol.module (spData R D σ hv)).smul_mem 0 m _ _ (ηVertSP_mem R D H σ hv hφ v) hy
        rwa [zero_add] at h
      · rw [(TwistCol.module (spData R D σ hv)).leibniz 0 m _ _ (ηVertSP_mem R D H σ hv hφ v) hy,
          ηVertSP_d, hyd, op_zero, smul_zero, zero_smul, smul_zero, add_zero]
      · refine neg_mem ?_; have h := SetLike.mul_mem_graded hhv0_mem hy; convert h using 2; ring
      · rw [map_neg, (vAlg R).leibniz (-1) m _ _ hhv0_mem hy, hyd, mul_zero, smul_zero, add_zero]
        have hsum : ∑ g : SPIdx, spPiRaw R D H σ hv hφ g.vert g * TwistCol.ent (spData R D σ hv) z g =
            (∑ g : SPIdx, spPiRaw R D H σ hv hφ v g * TwistCol.ent (spData R D σ hv) (ηVertSP R D H σ hv hφ v) g) * y := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ ↦ ?_
          change spPiRaw R D H σ hv hφ g.vert g * (TwistCol.ent (spData R D σ hv) (ηVertSP R D H σ hv hφ v) g * y) = _
          rw [← mul_assoc]; by_cases hg : g.vert = v
          · rw [hg]
          · rw [ηVertSP_left R D H σ hv hφ v g hg, mul_zero, mul_zero, zero_mul]
        rw [hsum, eq_sub_of_add_eq (spPiRaw_etaVert R D H σ hv hφ v), sub_mul, hyL, sub_sub_cancel_left]
        congr 2; congr 1; fin_cases v <;> rfl
  have hpi_inj : ∀ (v : Fin 8) (m : ℤ) (z : (TwistCol.module (spData R D σ hv)).M) (w : (vAlg R).A),
      z ∈ (TwistCol.module (spData R D σ hv)).grading (m + 1) →
      (∀ g, g.vert ≠ v → TwistCol.ent (spData R D σ hv) z g = 0) →
      (TwistCol.module (spData R D σ hv)).d z = 0 →
      w ∈ (vAlg R).grading m → eV R v * w = w →
      (vAlg R).d w = ∑ g : SPIdx, spPiRaw R D H σ hv hφ g.vert g * TwistCol.ent (spData R D σ hv) z g →
      ∃ u : (TwistCol.module (spData R D σ hv)).M,
        u ∈ (TwistCol.module (spData R D σ hv)).grading m ∧
        (TwistCol.module (spData R D σ hv)).d u = z := by
    intro v m z w hz_mem hz_left hz_d hw_mem hwL hdw
    -- Right-cut by `1 = ∑ r : Fin 8, eV R r` and apply `exists_d_eq_of_acyclic_cone` per `r : Fin 8`.
    have hpiece : ∀ r : Fin 8, ∃ ur : (TwistCol.module (spData R D σ hv)).M,
        ur ∈ (TwistCol.module (spData R D σ hv)).grading m ∧
        (TwistCol.module (spData R D σ hv)).d ur =
          ((op (eV R r)) • z) := fun r ↦ by
      obtain ⟨u, hu_mem, hu_L, _, hu_d⟩ := exists_d_eq_of_acyclic_cone (spPiMap R D H σ hv hφ v)
        (spPiMap_acyclic R D H σ hv hφ v)
        (fun g ↦ TwistCol.ent (spData R D σ hv) z g.1 * eV R r)
        (fun g ↦ by have h := SetLike.mul_mem_graded (hz_mem g.1) (eV_spec R r).mem; rwa [add_zero] at h)
        (fun g ↦ by change (spData R D σ hv).f g.1 * (TwistCol.ent (spData R D σ hv) z g.1 * eV R r) = _; rw [← mul_assoc, TwistCol.f_ent])
        (fun g ↦ by rw [mul_assoc, (eV_spec R r).right])
        (fun g ↦ by
          have hd := congrArg (fun a ↦ TwistCol.ent (spData R D σ hv) a g.1 * eV R r) hz_d
          rw [ent_d, add_mul, Finset.sum_mul, smul_mul_assoc] at hd
          change _ = (0 : (vAlg R).A) * eV R r at hd; rw [zero_mul] at hd
          rw [← hd, sum_subtype_of_zero (fun i : SPIdx ↦ i.vert = v)
            (fun i ↦ (spData R D σ hv).δ g.1 i * TwistCol.ent (spData R D σ hv) z i * eV R r) (fun i hi ↦ by
            rw [hz_left i hi, mul_zero, zero_mul])]
          rw [show (vAlg R).d (TwistCol.ent (spData R D σ hv) z g.1 * eV R r) = _ from
              (vAlg R).leibniz _ 0 _ _ (hz_mem g.1) (eV_spec R r).mem, eV_d, mul_zero, smul_zero, add_zero]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm)
        (w * eV R r) (by have h := SetLike.mul_mem_graded hw_mem (eV_spec R r).mem; rwa [add_zero] at h)
        (by rw [← mul_assoc, hwL]) (by rw [mul_assoc, (eV_spec R r).right])
        (by
          rw [(vAlg R).leibniz m 0 _ _ hw_mem (eV_spec R r).mem, eV_d, mul_zero, smul_zero, add_zero,
            hdw, Finset.sum_mul, sum_subtype_of_zero (fun i : SPIdx ↦ i.vert = v)
              (fun i ↦ spPiRaw R D H σ hv hφ i.vert i * TwistCol.ent (spData R D σ hv) z i * eV R r) (fun i hi ↦ by
              rw [hz_left i hi, mul_zero, zero_mul])]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, i.2]; rfl)
      let ur : (TwistCol.module (spData R D σ hv)).M :=
        (⟨fun g ↦ if hg : g.vert = v then u ⟨g, hg⟩ else 0, fun g ↦ by
          by_cases hg : g.vert = v
          · dsimp only; rw [dite_eq_left hg]; exact hu_L ⟨g, hg⟩
          · dsimp only; rw [dite_eq_right hg, mul_zero]⟩ :
          TwistCol.sub (spData R D σ hv))
      refine ⟨ur, fun g ↦ by
          by_cases hg : g.vert = v
          · change (if h : g.vert = v then u ⟨g, h⟩ else 0) ∈ _; rw [dite_eq_left hg]; exact hu_mem ⟨g, hg⟩
          · change (if h : g.vert = v then u ⟨g, h⟩ else 0) ∈ _; rw [dite_eq_right hg]; exact Submodule.zero_mem _,
        ent_ext _ (funext fun g ↦ ?_)⟩
      rw [ent_d]
      by_cases hg : g.vert = v
      · rw [sum_subtype_of_zero (fun i : SPIdx ↦ i.vert = v)
          (fun i ↦ (spData R D σ hv).δ g i * TwistCol.ent (spData R D σ hv) ur i) (fun i hi ↦ by
          change _ * (if h : i.vert = v then _ else 0) = 0; rw [dite_eq_right hi, mul_zero])]
        exact (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by
            change (spData R D σ hv).δ g i.1 * (if h : i.1.vert = v then _ else 0) = _; rw [dite_eq_left i.2]; rfl)
          (by change sgn _ g • (vAlg R).d (if h : g.vert = v then _ else 0) = _; rw [dite_eq_left hg]; rfl)).trans
          (hu_d ⟨g, hg⟩)
      · rw [Finset.sum_eq_zero fun i _ ↦ by
          by_cases hi : i.vert = v
          · rw [sp_delta_ne_vert R D σ hv (fun heq ↦ hg (heq.trans hi)), zero_mul]
          · change _ * (if h : i.vert = v then _ else 0) = 0; rw [dif_neg hi, mul_zero]]
        change 0 + _ • (vAlg R).d (if h : g.vert = v then _ else 0) = TwistCol.ent _ z g * eV R r
        rw [dif_neg hg, map_zero, smul_zero, add_zero, hz_left g hg, zero_mul]
    choose ur hur_mem hur_d using hpiece
    refine ⟨∑ r : Fin 8, ur r, Submodule.sum_mem _ fun r _ ↦ hur_mem r, ?_⟩
    rw [map_sum]; simp_rw [hur_d]
    have hsum1 : ∑ r : Fin 8, eV R r = (1 : (vAlg R).A) := by
      change ∑ r : Fin 8, (p1LocVHom R true).toAlgebraHom (eP1 (withPin := true) R r) = 1
      rw [← map_sum, ← map_one (p1LocVHom R true).toAlgebraHom]
      congr 1; letI : Quiver.{0} (Fin 8) := p1DiagQuiver true; exact (one_def (k := R) (Q := Fin 8)).symm
    refine ent_ext _ (funext fun g ↦ ?_)
    rw [TwistCol.ent_sum, Finset.sum_apply]
    change ∑ r : Fin 8, TwistCol.ent _ z g * eV R r = _
    rw [← Finset.mul_sum, hsum1, mul_one]
  constructor
  · intro m y hy hyd
    let yA : (vAlg R).A := regToTensorEquiv (vAlg R) y
    have hpiece : ∀ v : Fin 8, ∃ (zv : (TwistCol.module (spData R D σ hv)).M) (hv' : (vAlg R).A),
        zv ∈ (TwistCol.module (spData R D σ hv)).grading m ∧
        (TwistCol.module (spData R D σ hv)).d zv = 0 ∧
        hv' ∈ (vAlg R).grading (m - 1) ∧
        (vAlg R).d hv' = (∑ g : SPIdx, spPiRaw R D H σ hv hφ g.vert g * TwistCol.ent (spData R D σ hv) zv g) - eV R v * yA :=
      fun v ↦ hpi_surj v m (eV R v * yA) (by have h := SetLike.mul_mem_graded (eV_spec R v).mem hy; rwa [zero_add] at h)
        (by rw [← mul_assoc, (eV_spec R v).left])
        (by rw [show (vAlg R).d (eV R v * yA) = (vAlg R).d (eV R v) * yA + ((0 : ℤ).negOnePow : ℤ) • (eV R v * (vAlg R).d yA) from
              (vAlg R).leibniz 0 m _ _ (eV_spec R v).mem hy, eV_d, zero_mul, zero_add,
          show (vAlg R).d yA = 0 from hyd, mul_zero, smul_zero])
    choose zv hv' hzv_m hzv_d hhv_m hhv_d using hpiece
    refine ⟨pmSecFun R D σ hv (∑ v : Fin 8, zv v), (regToTensorEquiv (vAlg R)).symm (∑ v : Fin 8, hv' v),
      pmSec_mem R D σ hv (Submodule.sum_mem _ fun v _ ↦ hzv_m v),
      by rw [pmSec_d, map_sum, Finset.sum_eq_zero fun v _ ↦ hzv_d v]
         exact ent_ext _ (funext fun p ↦ by
           rcases p with ⟨⟨_ | _, _⟩, _⟩
           · exact tpt_zero_right _
           · rfl),
      show (∑ v : Fin 8, hv' v) ∈ (vAlg R).grading (m - 1) from
        Submodule.sum_mem (vAlg R |>.grading (m - 1)) fun v _ ↦ hhv_m v, ?_⟩
    rw [pmQ1_sec]
    change (vAlg R).d (∑ v : Fin 8, hv' v) = (∑ g : SPIdx, spPiRaw R D H σ hv hφ g.vert g *
      TwistCol.ent (spData R D σ hv) (∑ v : Fin 8, zv v) g) - yA
    have hsum1 : ∑ v : Fin 8, eV R v = (1 : (vAlg R).A) := by
      change ∑ v : Fin 8, (p1LocVHom R true).toAlgebraHom (eP1 (withPin := true) R v) = 1
      rw [← map_sum, ← map_one (p1LocVHom R true).toAlgebraHom]
      congr 1; letI : Quiver.{0} (Fin 8) := p1DiagQuiver true; exact (one_def (k := R) (Q := Fin 8)).symm
    rw [map_sum]; simp_rw [hhv_d, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [TwistCol.ent_sum, Finset.sum_apply, Finset.mul_sum]
  · intro m x hx hxd ⟨y, hy, hyd⟩
    obtain ⟨h, hh_m, hh_d⟩ := pmQ2_homotopy_eq R D σ hv x
    have hh_d' : (pmMod R D σ hv).d h = pmSecFun R D σ hv ((pmQ2 R D σ hv).toFun x) - x := by
      have h0 : (⟨fun y ↦ match y.1.1 with
          | .inl _ => (0 : (p1AV R).A)
          | .inr β => ∑ g : SPIdx, foxPM R D σ hv β y.1.2 g (TwistCol.ent (pmData R D σ hv) 0 ⟨(.inl g.vert, g), rfl⟩),
        fun y ↦ by rcases y with ⟨⟨_ | β, g'⟩, hy⟩; · exact mul_zero _
                   · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ foxPM_left R D σ hv β g' g hy _⟩ :
        TwistCol.sub (pmData R D σ hv)) = 0 :=
        ent_ext _ (funext (by
          rintro ⟨⟨_ | _, _⟩, _⟩
          · rfl
          · change ∑ g : SPIdx, foxPM R D σ hv _ _ g 0 = 0
            exact Finset.sum_eq_zero fun g _ ↦ map_zero _))
      rw [hh_d, hxd, h0, sub_zero]
    let z := (pmQ2 R D σ hv).toFun x
    have hz_m : z ∈ (TwistCol.module (spData R D σ hv)).grading (m + 1) := (pmQ2 R D σ hv).map_grading _ _ hx
    have hz_d : (TwistCol.module (spData R D σ hv)).d z = 0 := by
      have := congrArg (fun f : (pmMod R D σ hv).M →ₗ[R] (spBimMod R D σ hv).M ↦ f x) (pmQ2 R D σ hv).map_d
      change (pmQ2 R D σ hv).toFun ((pmMod R D σ hv).d x) = (spBimMod R D σ hv).d z at this
      rw [hxd, map_zero] at this; exact this.symm
    let wA : (vAlg R).A := regToTensorEquiv (vAlg R) ((pmQ1 R D H σ hv hφ P).toFun h + y)
    have hw_m : wA ∈ (vAlg R).grading m := add_mem ((pmQ1 R D H σ hv hφ P).map_grading _ _ (by
      simpa using hh_m (m + 1) hx)) hy
    have hdw : (vAlg R).d wA = ∑ g : SPIdx, spPiRaw R D H σ hv hφ g.vert g * TwistCol.ent (spData R D σ hv) z g := by
      have hq1d := congrArg (fun f : (pmMod R D σ hv).M →ₗ[R] (regPhiMod R).M ↦ f h) (pmQ1 R D H σ hv hφ P).map_d
      change (pmQ1 R D H σ hv hφ P).toFun ((pmMod R D σ hv).d h) = (regPhiMod R).d ((pmQ1 R D H σ hv hφ P).toFun h) at hq1d
      change (regPhiMod R).d ((pmQ1 R D H σ hv hφ P).toFun h + y) = _
      rw [map_add, ← hq1d, hh_d', map_sub, hyd, sub_add_cancel, pmQ1_sec]; rfl
    have hpiece : ∀ v : Fin 8, ∃ uv : (TwistCol.module (spData R D σ hv)).M,
        uv ∈ (TwistCol.module (spData R D σ hv)).grading m ∧
        (TwistCol.module (spData R D σ hv)).d uv =
          (⟨fun g ↦ if g.vert = v then TwistCol.ent (spData R D σ hv) z g else 0, fun g ↦ by
            by_cases hg : g.vert = v
            · change (spData R D σ hv).f g * (if g.vert = v then _ else 0) = (if g.vert = v then _ else 0); rw [if_pos hg, TwistCol.f_ent]
            · change (spData R D σ hv).f g * (if g.vert = v then _ else 0) = (if g.vert = v then _ else 0); rw [if_neg hg, mul_zero]⟩ : TwistCol.sub (spData R D σ hv)) :=
      fun v ↦ hpi_inj v m
        (⟨fun g ↦ if g.vert = v then TwistCol.ent (spData R D σ hv) z g else 0, fun g ↦ by
          by_cases hg : g.vert = v
          · change (spData R D σ hv).f g * (if g.vert = v then _ else 0) = (if g.vert = v then _ else 0); rw [if_pos hg, TwistCol.f_ent]
          · change (spData R D σ hv).f g * (if g.vert = v then _ else 0) = (if g.vert = v then _ else 0); rw [if_neg hg, mul_zero]⟩ : TwistCol.sub (spData R D σ hv))
        (eV R v * wA)
        (fun g ↦ by change (if g.vert = v then _ else 0) ∈ _; split_ifs; exacts [hz_m g, Submodule.zero_mem _])
        (fun g hg ↦ ite_eq_right hg)
        (ent_ext _ (funext fun g ↦ by
          rw [ent_d]; by_cases hg : g.vert = v
          · have hdg := congrArg (fun a ↦ TwistCol.ent (spData R D σ hv) a g) hz_d
            rw [ent_d] at hdg; refine (congrArg₂ (· + ·) ?_ ?_).trans hdg
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              change _ * (if i.vert = v then _ else 0) = _
              by_cases hi : i.vert = v
              · rw [ite_eq_left hi]
              · rw [ite_eq_right hi, mul_zero, sp_delta_ne_vert R D σ hv (fun heq ↦ hi (heq.symm.trans hg)), zero_mul]
            · change _ • (vAlg R).d (if g.vert = v then _ else 0) = _; rw [ite_eq_left hg]
          · rw [Finset.sum_eq_zero fun i _ ↦ by
              change _ * (if i.vert = v then _ else 0) = 0
              split_ifs with hi
              · rw [sp_delta_ne_vert R D σ hv (fun heq ↦ hg (heq.trans hi)), zero_mul]
              · exact mul_zero _]
            change 0 + _ • (vAlg R).d (if g.vert = v then _ else 0) = 0
            rw [ite_eq_right hg, map_zero, smul_zero, add_zero]))
        (by simpa using SetLike.mul_mem_graded (eV_spec R v).mem hw_m)
        (by rw [← mul_assoc, (eV_spec R v).left])
        (by
          rw [(vAlg R).leibniz 0 m _ _ (eV_spec R v).mem hw_m, eV_d, zero_mul, zero_add,
            Int.negOnePow_zero, Units.val_one, one_zsmul, hdw, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          change eV R v * (spPiRaw R D H σ hv hφ g.vert g * _) = spPiRaw R D H σ hv hφ g.vert g * (if g.vert = v then _ else 0)
          rw [← mul_assoc]; by_cases hg : g.vert = v
          · rw [hg, spPiRaw_left, ite_eq_left rfl]
          · rw [ite_eq_right hg, mul_zero, ← spPiRaw_left R D H σ hv hφ g.vert g, ← mul_assoc]
            have ho : eV R v * eV R g.vert = 0 := by
              change (p1LocVHom R true).toAlgebraHom (eP1 (withPin := true) R v) *
                (p1LocVHom R true).toAlgebraHom (eP1 (withPin := true) R g.vert) = 0
              rw [← map_mul]; letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
              rw [show eP1 (withPin := true) R v * eP1 (withPin := true) R g.vert = 0 from
                vertexIdempotent_mul_vertexIdempotent_of_ne (Ne.symm hg), map_zero]
            rw [ho, zero_mul, zero_mul])
    choose uv huv_m huv_d using hpiece
    have hsum_d : (TwistCol.module (spData R D σ hv)).d (∑ v : Fin 8, uv v) = z := by
      rw [map_sum]; simp_rw [huv_d]
      refine ent_ext _ (funext fun g ↦ ?_)
      rw [TwistCol.ent_sum, Finset.sum_apply, Finset.sum_eq_single g.vert (fun v _ hv' ↦ by
          change (if g.vert = v then _ else 0) = 0; exact ite_eq_right hv'.symm) (by simp)]
      change (if g.vert = g.vert then _ else 0) = _; exact if_pos rfl
    refine ⟨pmSecFun R D σ hv (∑ v : Fin 8, uv v) - h,
      sub_mem (pmSec_mem R D σ hv (Submodule.sum_mem _ fun v _ ↦ huv_m v)) (by simpa using hh_m (m + 1) hx), ?_⟩
    rw [map_sub, pmSec_d, hsum_d, hh_d']; abel

private lemma p1DiagRank_lt_of_delta_ne {s t : P1DiagIdx}
    (h : (p1DiagResData R).δ s t ≠ 0) : p1DiagRank s < p1DiagRank t := by
  rcases t with v | α
  · exact absurd rfl h
  · rcases s with w | β
    · simp only [p1DiagRank]; omega
    · simp only [p1DiagRank]
      have hdeg := (p1DiagResData R).δ_mem (.inr β) (.inr α)
      have hle : ∀ (m : ℤ) (u : (p1Env R).A), u ∈ (p1Env R).grading m → 0 < m → u = 0 := by
        have hA : ∀ (p : ℤ) (a : (p1Alg R true).A), a ∈ (p1Alg R true).grading p → 0 < p → a = 0 := fun p a ha hp ↦ by
          rw [show (p1Alg R true).grading p = gradeBy R (p1DiagDeg (withPin := true)) p from rfl,
            gradeBy_eq_span_image_basis] at ha
          refine Submodule.span_induction (p := fun u _ ↦ u = 0) ?_ rfl
            (fun _ _ _ _ h1 h2 ↦ by rw [h1, h2, add_zero]) (fun c _ _ h1 ↦ by rw [h1, smul_zero]) ha
          rintro _ ⟨⟨i, j, q⟩, hq, rfl⟩
          exfalso; have hnonpos : ∀ {i j} (q : @Quiver.Path _ (p1DiagQuiver true) i j),
              (q.addWeight (p1DiagDeg (withPin := true)) : ℤ) ≤ 0 := by
            intro i j q; induction q with
            | nil => simp [Quiver.Path.addWeight]
            | @cons _ _ q' e ih =>
              have he : e.1.deg ≤ 0 := by cases e.1 <;> simp [P1Label.deg]
              rw [Quiver.Path.addWeight_cons]
              exact add_nonpos ih he
          have hqp : q.addWeight (p1DiagDeg (withPin := true)) = p := hq
          have := hnonpos q; omega
        intro m u hu hm
        have hd : ∀ (w : (p1Env R).A), (DirectSum.decompose (p1Env R).grading w m).1 = 0 := fun w ↦ by
          induction w using Env.induction_pt (p1PinFD R).toDGA with
          | h0 => rw [DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
          | hadd x y hx hy => rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy, add_zero]
          | hpt p q a b ha hb =>
            by_cases hmq : p + q = m
            · by_cases hp : 0 < p
              · rw [hA p a ha hp, Env.pt_zero_left, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
              · rw [hA q b hb (by omega), Env.pt_zero_right, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
            · rw [DirectSum.decompose_of_mem_ne _ (Env.pt_mem (p1PinFD R).toDGA ha hb) hmq]
        have := hd u; rwa [DirectSum.decompose_of_mem_same _ hu] at this
      have hpos : ¬ (0 < 1 + (p1DiagResData R).deg (.inr α) - (p1DiagResData R).deg (.inr β)) :=
        fun hp ↦ h (hle _ _ hdeg (by omega))
      change ¬ (0 < 1 + (α.2.2.1.deg - 1) - (β.2.2.1.deg - 1)) at hpos
      have hβ0 : β.2.2.1.deg ≤ 0 := by cases β.2.2.1 <;> simp [P1Label.deg]
      have hα0 : α.2.2.1.deg ≤ 0 := by cases α.2.2.1 <;> simp [P1Label.deg]
      omega

set_option maxHeartbeats 800000 in
/-- **Master bridge:** turn any explicit `SPProjBimMap` into a strict `P1IdBimMap` `BSP`
with `BSP.ηVert = ηVertSP` (hence all 8 vertex cones acyclic via `spVertexCone_acyclic_of_idBimMap`). -/
theorem exists_spIdBimMap_of_proj (P : SPProjBimMap R D H σ hv hφ) :
    ∃ BSP : P1IdBimMap (p1LocVHom R true) (spData R D σ hv) (spRho R D σ hv) SPIdx.vert,
      BSP.ηVert = ηVertSP R D H σ hv hφ ∧
      ∀ v : Fin 8, IsAcyclic (BSP.vertexCone (spRho_idem R D σ hv) v) := by
  let Qd : TwistCol.Data (p1AV R) P1DiagIdx := TwistCol.push (p1EnvPush (p1LocVHom R true)) (p1DiagResData R)
  let q1 := pmQ1 R D H σ hv hφ P
  let q2 := pmQ2 R D σ hv
  obtain ⟨hsurj, hinj⟩ := pmQ1_qi R D H σ hv hφ P
  let aug (s : P1DiagIdx) : (regPhiMod R).M := match s with
    | .inl v => (regToTensorEquiv (vAlg R)).symm (eV R v)
    | .inr _ => 0
  have haug_d : ∀ α : Crossing.P1Arrow,
      ∑ t : P1DiagIdx, ((op (Qd.δ t (.inr α))) • (aug t)) = 0 := fun α ↦ by
    obtain ⟨l, rfl⟩ := p1LabelEquivArrow.surjective α
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun β _ ↦ smul_zero _, add_zero]
    simp_rw [show ∀ v : Fin 8, Qd.δ (.inl v) (.inr (p1LabelEquivArrow l)) =
        (if v = l.tgt then tpt (eP1 (withPin := true) R v) (p1V R (p1ArrowElem R l)) else 0) -
        (if v = l.src then tpt (p1ArrowElem R l) (eV R v) else 0) from fun v ↦ by
          change (p1EnvPush (p1LocVHom R true)).toAlgebraHom
            ((if v = l.tgt then Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R v) (p1ArrowElem R l) else 0) -
             (if v = l.src then Env.pt (p1PinFD R).toDGA (p1ArrowElem R l) (eP1 (withPin := true) R v) else 0)) = _
          rw [map_sub]; congr 1
          · by_cases hv' : v = l.tgt
            · rw [if_pos hv', if_pos hv']; exact p1EnvPush_pt _ _
            · rw [if_neg hv', if_neg hv']; exact map_zero _
          · by_cases hv' : v = l.src
            · rw [if_pos hv', if_pos hv']; exact p1EnvPush_pt _ _
            · rw [if_neg hv', if_neg hv']; exact map_zero _,
      op_sub, sub_smul, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single l.tgt (fun v _ hv' ↦ by rw [ite_eq_right hv', op_zero]; exact zero_rsmul (regPhiMod R) _) (by simp),
      Finset.sum_eq_single l.src (fun v _ hv' ↦ by rw [ite_eq_right hv', op_zero]; exact zero_rsmul (regPhiMod R) _) (by simp),
      ite_eq_left rfl, ite_eq_left rfl,
      regPhi_act_tpt (eP1_mem R l.tgt) (eV_spec R l.tgt).mem,
      regPhi_act_tpt (p1ArrowElem_mem l) (eV_spec R l.src).mem]
    simp only [zero_mul, mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, ← map_sub]
    congr 1
    rw [← p1V_mul, ← p1V_mul, ← p1V_mul, ← p1V_mul, eP1_mul_self_true, p1ArrowElem_left,
      p1ArrowElem_right, p1ArrowElem_right, sub_self]
  let h0 (v : Fin 8) : (vAlg R).A := match v with
    | 2 => spHom2 R D H σ hv hφ | 3 => spHom3 R D H σ hv hφ | _ => 0
  have hh0_spec : ∀ v : Fin 8, h0 v ∈ (vAlg R).grading (-1) ∧ eV R v * h0 v = h0 v ∧ h0 v * eV R v = h0 v := by
    intro v; fin_cases v
    all_goals first
      | exact ⟨Submodule.zero_mem _, mul_zero _, zero_mul _⟩
      | exact ⟨(spSec2_spec R D H σ hv hφ).2.2.2.2.1, (spSec2_spec R D H σ hv hφ).2.2.2.2.2.1, (spSec2_spec R D H σ hv hφ).2.2.2.2.2.2.1⟩
      | exact ⟨(spSec3_spec R D H σ hv hφ).2.2.2.2.1, (spSec3_spec R D H σ hv hφ).2.2.2.2.2.1, (spSec3_spec R D H σ hv hφ).2.2.2.2.2.2.1⟩
  have hstep : ∀ n : ℕ, ∃ (η : P1DiagIdx → (pmMod R D σ hv).M) (k : P1DiagIdx → (regPhiMod R).M),
      (∀ v : Fin 8, η (.inl v) = pmSecFun R D σ hv (ηVertSP R D H σ hv hφ v)) ∧
      (∀ s, p1DiagRank s ≤ n → η s ∈ (pmMod R D σ hv).grading (Qd.deg s)) ∧
      (∀ s, p1DiagRank s ≤ n → ((op (Qd.f s)) • (η s)) = η s) ∧
      (∀ s, p1DiagRank s ≤ n → (pmMod R D σ hv).d (η s) =
        ∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (η t))) ∧
      (∀ s, p1DiagRank s ≤ n → k s ∈ (regPhiMod R).grading (Qd.deg s - 1)) ∧
      (∀ s, p1DiagRank s ≤ n → q1.toFun (η s) = aug s +
        (∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (k t))) + (regPhiMod R).d (k s)) := by
    intro n; induction n with
    | zero =>
      refine ⟨fun s ↦ match s with | .inl v => pmSecFun R D σ hv (ηVertSP R D H σ hv hφ v) | .inr _ => 0,
        fun s ↦ match s with | .inl v => (regToTensorEquiv (vAlg R)).symm (-h0 v) | .inr _ => 0,
        fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rintro (v | α) hr; · exact pmSec_mem R D σ hv (ηVertSP_mem R D H σ hv hφ v)
        · simp [p1DiagRank] at hr
      · rintro (v | α) hr
        · refine ent_ext _ (funext fun p ↦ ?_)
          rcases p with ⟨⟨w | β, g⟩, hg⟩
          · change tpt (eP1 (withPin := true) R w) (TwistCol.ent _ (ηVertSP R D H σ hv hφ v) g) *
              (p1EnvPush (p1LocVHom R true)).toAlgebraHom ((p1DiagResData R).f (.inl v)) = _
            rw [p1DiagResData_f, p1DiagLeftV, p1DiagRightV, p1EnvPush_pt]
            by_cases hwv : w = v
            · subst hwv
              rw [show (p1PinFD R).idem w = eP1 (withPin := true) R w from rfl,
                show p1V R (eP1 (withPin := true) R w) = eV R w from rfl,
                show tpt (eP1 (withPin := true) R w) (TwistCol.ent (spData R D σ hv) (ηVertSP R D H σ hv hφ w) g) *
                    tpt (eP1 (withPin := true) R w) (eV R w) =
                    (((0 - (spData R D σ hv).deg g) * 0).negOnePow : ℤ) • tpt (eP1 (withPin := true) R w * eP1 (withPin := true) R w)
                      (TwistCol.ent (spData R D σ hv) (ηVertSP R D H σ hv hφ w) g * eV R w) from
                  tpt_mul_of_left_zero (eP1_mem R w) (ηVertSP_mem R D H σ hv hφ w g) (eP1_mem R w) (eV_spec R w).mem,
                mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, eP1_mul_self_true]
              congr 1; exact (TwistCol.ent_smul _ _ _ g).symm.trans (congrArg (fun a ↦ TwistCol.ent _ a g) (ηVertSP_right R D H σ hv hφ w))
            · rw [ηVertSP_left R D H σ hv hφ v g (fun heq ↦ hwv (hg.symm.trans heq)), tpt_zero_right, zero_mul]
              change 0 = tpt (eP1 (withPin := true) R w) (TwistCol.ent _ (ηVertSP R D H σ hv hφ v) g)
              rw [ηVertSP_left R D H σ hv hφ v g (fun heq ↦ hwv (hg.symm.trans heq)), tpt_zero_right]
          · change (0 : (p1AV R).A) * _ = 0; exact zero_mul _
        · simp [p1DiagRank] at hr
      · rintro (v | α) hr
        · rw [pmSec_d, ηVertSP_d]
          have hsec0 : pmSecFun R D σ hv 0 = 0 := ent_ext _ (funext fun p ↦ by
            rcases p with ⟨⟨_ | _, _⟩, _⟩
            · exact tpt_zero_right _
            · rfl)
          rw [hsec0]; symm
          exact Finset.sum_eq_zero fun t _ ↦ by
            change ((op ((p1EnvPush (p1LocVHom R true)).toAlgebraHom 0)) • _) = 0
            rw [map_zero, op_zero, zero_smul]
        · simp [p1DiagRank] at hr
      · rintro (v | α) hr
        · exact show (regToTensorEquiv (vAlg R)).symm (-h0 v) ∈ (regPhiMod R).grading (0 - 1) by
            rw [zero_sub]; exact neg_mem (hh0_spec v).1
        · simp [p1DiagRank] at hr
      · rintro (v | α) hr
        · have hsum0 : ∑ t : P1DiagIdx, HSMul.hSMul (β := (regPhiMod R).M) (op (Qd.δ t (.inl v))) (match t with | .inl w => (regToTensorEquiv (vAlg R)).symm (-h0 w) | .inr _ => (0 : (regPhiMod R).M)) = 0 :=
            Finset.sum_eq_zero fun t _ ↦ by
              rw [show Qd.δ t (.inl v) = 0 by
                change (p1EnvPush (p1LocVHom R true)).toAlgebraHom ((p1DiagResData R).δ t (.inl v)) = 0
                rw [show (p1DiagResData R).δ t (.inl v) = 0 from rfl, map_zero], op_zero]
              exact zero_rsmul (regPhiMod R) _
          rw [pmQ1_sec]
          change (regToTensorEquiv (vAlg R)).symm _ = (regToTensorEquiv (vAlg R)).symm (eV R v) +
            (∑ t : P1DiagIdx, _) + (regToTensorEquiv (vAlg R)).symm ((vAlg R).d (-h0 v))
          rw [hsum0, add_zero]
          change (regToTensorEquiv (vAlg R)).symm _ = (regToTensorEquiv (vAlg R)).symm (eV R v + (vAlg R).d (-h0 v))
          congr 1; rw [map_neg, ← sub_eq_add_neg, ← eq_sub_of_add_eq (spPiRaw_etaVert R D H σ hv hφ v)]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          by_cases hg : g.vert = v
          · rw [hg]
          · rw [ηVertSP_left R D H σ hv hφ v g hg, mul_zero, mul_zero]
        · simp [p1DiagRank] at hr
    | succ n ih =>
      obtain ⟨η, k, hη0, hηm, hηf, hηd, hkm, hkh⟩ := ih
      have hlift : ∀ s : P1DiagIdx, p1DiagRank s = n + 1 →
          ∃ (u : (pmMod R D σ hv).M) (ks : (regPhiMod R).M),
            u ∈ (pmMod R D σ hv).grading (Qd.deg s) ∧
            ((op (Qd.f s)) • u) = u ∧
            (pmMod R D σ hv).d u = ∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (η t)) ∧
            ks ∈ (regPhiMod R).grading (Qd.deg s - 1) ∧
            q1.toFun u = aug s + (∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (k t))) + (regPhiMod R).d ks := by
        intro s hrs
        have hlt : ∀ t : P1DiagIdx, Qd.δ t s ≠ 0 → p1DiagRank t ≤ n := fun t ht ↦ by
          have := p1DiagRank_lt_of_delta_ne R (fun h0 ↦ ht (by change (p1EnvPush (p1LocVHom R true)).toAlgebraHom _ = 0; rw [h0, map_zero]))
          omega
        let a : (pmMod R D σ hv).M := ∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (η t))
        let b : (regPhiMod R).M := ∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (k t))
        have ha_m : a ∈ (pmMod R D σ hv).grading (Qd.deg s + 1) := Submodule.sum_mem _ fun t _ ↦ by
          by_cases ht : Qd.δ t s = 0
          · rw [ht, op_zero, zero_smul]; exact Submodule.zero_mem _
          · have h := (pmMod R D σ hv).smul_mem _ _ _ _ (hηm t (hlt t ht)) (Qd.δ_mem t s)
            convert h using 2; ring
        have ha_d : (pmMod R D σ hv).d a = 0 := by
          dsimp only [a]; rw [map_sum]
          have hterm : ∀ t : P1DiagIdx, (pmMod R D σ hv).d (((op (Qd.δ t s)) • (η t))) =
              (∑ u : P1DiagIdx, ((op (Qd.δ u t * Qd.δ t s)) • (η u))) +
              sgn Qd t • ((op ((p1AV R).d (Qd.δ t s))) • (η t)) := fun t ↦ by
            by_cases ht : Qd.δ t s = 0
            · rw [ht, op_zero, zero_smul, map_zero, map_zero, op_zero,
                zero_smul, smul_zero, add_zero]
              exact (Finset.sum_eq_zero fun u _ ↦ by rw [mul_zero, op_zero, zero_smul]).symm
            · rw [(pmMod R D σ hv).leibniz _ _ _ _ (hηm t (hlt t ht)) (Qd.δ_mem t s), hηd t (hlt t ht),
                Finset.smul_sum]
              congr 1; exact Finset.sum_congr rfl fun u _ ↦ by rw [← mul_smul, ← op_mul]
          simp_rw [hterm, Finset.sum_add_distrib]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          rw [show (∑ t, ((op (Qd.δ u t * Qd.δ t s)) • (η u))) +
                sgn Qd u • ((op ((p1AV R).d (Qd.δ u s))) • (η u)) =
                ((op ((∑ t, Qd.δ u t * Qd.δ t s) + sgn Qd u • (p1AV R).d (Qd.δ u s))) • (η u)) by
              rw [op_add, add_smul, op_sum, Finset.sum_smul, op_zsmul, smul_assoc],
            Qd.mc u s, op_zero, zero_smul]
        have hb_m : b ∈ (regPhiMod R).grading (Qd.deg s) := Submodule.sum_mem _ fun t _ ↦ by
          by_cases ht : Qd.δ t s = 0
          · rw [ht, op_zero, zero_smul]; exact Submodule.zero_mem _
          · have h := (regPhiMod R).smul_mem _ _ _ _ (hkm t (hlt t ht)) (Qd.δ_mem t s)
            convert h using 2; ring
        have haug_s : aug s = 0 ∧ ∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (aug t)) = 0 := by
          rcases s with v | α
          · simp [p1DiagRank] at hrs
          · exact ⟨rfl, haug_d α⟩
        have hb_d : (regPhiMod R).d b = q1.toFun a := by
          dsimp only [a, b]; rw [map_sum, map_sum]
          have hl : ∀ t : P1DiagIdx, (regPhiMod R).d (((op (Qd.δ t s)) • (k t))) =
              ((op (Qd.δ t s)) • ((regPhiMod R).d (k t))) +
              (((Qd.deg t - 1).negOnePow : ℤ)) • ((op ((p1AV R).d (Qd.δ t s))) • (k t)) := fun t ↦ by
            by_cases ht : Qd.δ t s = 0
            · rw [ht, op_zero, zero_rsmul (regPhiMod R), map_zero, map_zero, op_zero]
              simp only [zero_rsmul (regPhiMod R), map_zero, smul_zero, add_zero]
            · exact (regPhiMod R).leibniz _ _ _ _ (hkm t (hlt t ht)) (Qd.δ_mem t s)
          have hr : ∀ t : P1DiagIdx, q1.toFun (((op (Qd.δ t s)) • (η t))) =
              ((op (Qd.δ t s)) • (aug t)) +
              (∑ u : P1DiagIdx, ((op (Qd.δ u t * Qd.δ t s)) • (k u))) +
              ((op (Qd.δ t s)) • ((regPhiMod R).d (k t))) := fun t ↦ by
            rw [q1.map_smul]; by_cases ht : Qd.δ t s = 0
            · rw [ht, op_zero, zero_rsmul (regPhiMod R), zero_rsmul (regPhiMod R), zero_rsmul (regPhiMod R),
                zero_add, add_zero]
              exact (Finset.sum_eq_zero fun u _ ↦ by rw [mul_zero, op_zero, zero_rsmul (regPhiMod R)]).symm
            · rw [hkh t (hlt t ht), smul_add, smul_add, Finset.smul_sum]
              congr 2; exact Finset.sum_congr rfl fun u _ ↦ by
                rw [← mul_smul, ← op_mul]
          simp_rw [hl, hr, Finset.sum_add_distrib]
          rw [haug_s.2, zero_add, Finset.sum_comm (s := Finset.univ)]
          rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hmc : sgn Qd u • (p1AV R).d (Qd.δ u s) = -(∑ t, Qd.δ u t * Qd.δ t s) :=
            eq_neg_of_add_eq_zero_right (Qd.mc u s)
          have hsgn : ((Qd.deg u - 1).negOnePow : ℤ) = -sgn Qd u := by
            rw [sgn, show Qd.deg u - 1 = Qd.deg u + (-1) by ring, Int.negOnePow_add, Int.negOnePow_neg,
              Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
          rw [hsgn, neg_zsmul,
            show (sgn Qd u : ℤ) • ((op ((p1AV R).d (Qd.δ u s))) • (k u)) =
              ((sgn Qd u : ℤ) • op ((p1AV R).d (Qd.δ u s))) • (k u) from (smul_assoc _ _ _).symm,
            ← op_zsmul, hmc, op_neg, neg_smul, neg_neg, op_sum, Finset.sum_smul]
        obtain ⟨u₀, ks₀, hu₀_m, hks₀_m, hu₀_d, hks₀_d⟩ := dgm_lift_of_qi q1 hsurj hinj ha_m ha_d hb_m hb_d
        refine ⟨((op (Qd.f s)) • u₀),
          ((op (Qd.f s)) • ks₀),
          by have h := (pmMod R D σ hv).smul_mem _ _ _ _ hu₀_m (Qd.f_mem s); rwa [add_zero] at h,
          by rw [← mul_smul, ← op_mul, Qd.f_idem],
          by rw [(pmMod R D σ hv).leibniz _ 0 _ _ hu₀_m (Qd.f_mem s), Qd.f_d, op_zero,
                zero_smul, smul_zero, add_zero, hu₀_d]
             dsimp only [a]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by
               rw [← mul_smul, ← op_mul, Qd.δ_right],
          by have h := (regPhiMod R).smul_mem _ _ _ _ hks₀_m (Qd.f_mem s); rwa [add_zero] at h,
          by rw [q1.map_smul, (regPhiMod R).leibniz _ 0 _ _ hks₀_m (Qd.f_mem s), Qd.f_d, op_zero,
                zero_smul, smul_zero, add_zero, haug_s.1, zero_add]
             have hfb : HSMul.hSMul (β := (regPhiMod R).M) (op (Qd.f s)) b = b := by
               change HSMul.hSMul (β := (regPhiMod R).M) (op (Qd.f s)) (∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (k t))) = _
               rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by
                 rw [← mul_smul, ← op_mul, Qd.δ_right]
             rw [show (∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (k t))) = b from rfl, ← hfb, ← smul_add, eq_add_of_sub_eq hks₀_d, add_comm]⟩
      classical
      let η' (s : P1DiagIdx) : (pmMod R D σ hv).M :=
        if hs : p1DiagRank s = n + 1 then (hlift s hs).choose else η s
      let k' (s : P1DiagIdx) : (regPhiMod R).M :=
        if hs : p1DiagRank s = n + 1 then (hlift s hs).choose_spec.choose else k s
      have hsum_eq : ∀ s, p1DiagRank s ≤ n + 1 →
          (∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (η' t))) =
            ∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (η t)) := fun s hs ↦
        Finset.sum_congr rfl fun t _ ↦ by
          by_cases ht : Qd.δ t s = 0
          · rw [ht, op_zero, zero_rsmul, zero_rsmul]
          · have hlt := p1DiagRank_lt_of_delta_ne R (fun h0 ↦ ht (by change (p1EnvPush (p1LocVHom R true)).toAlgebraHom _ = 0; rw [h0, map_zero]))
            dsimp only [η']; rw [dif_neg (by omega)]
      have hsum_k : ∀ s, p1DiagRank s ≤ n + 1 →
          (∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (k' t))) =
            ∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (k t)) := fun s hs ↦
        Finset.sum_congr rfl fun t _ ↦ by
          by_cases ht : Qd.δ t s = 0
          · rw [ht, op_zero, zero_rsmul, zero_rsmul]
          · have hlt := p1DiagRank_lt_of_delta_ne R (fun h0 ↦ ht (by change (p1EnvPush (p1LocVHom R true)).toAlgebraHom _ = 0; rw [h0, map_zero]))
            dsimp only [k']; rw [dif_neg (by omega)]
      refine ⟨η', k',
        fun v ↦ by dsimp only [η']; rw [dif_neg (by simp [p1DiagRank]), hη0 v],
        fun s hs ↦ by dsimp only [η']; split_ifs with h; exacts [(hlift s h).choose_spec.choose_spec.1, hηm s (by omega)],
        fun s hs ↦ by dsimp only [η']; split_ifs with h; exacts [(hlift s h).choose_spec.choose_spec.2.1, hηf s (by omega)],
        fun s hs ↦ by rw [hsum_eq s hs]; dsimp only [η']; split_ifs with h; exacts [(hlift s h).choose_spec.choose_spec.2.2.1, hηd s (by omega)],
        fun s hs ↦ by dsimp only [k']; split_ifs with h; exacts [(hlift s h).choose_spec.choose_spec.2.2.2.1, hkm s (by omega)],
        fun s hs ↦ by rw [hsum_k s hs]; dsimp only [η', k']; split_ifs with h; exacts [(hlift s h).choose_spec.choose_spec.2.2.2.2, hkh s (by omega)]⟩
  obtain ⟨η, _, hη0, hηm, hηf, hηd, _, _⟩ := hstep 4
  let ηLab (l : P1Label) : (TwistCol.module (spData R D σ hv)).M := q2.toFun (η (.inr (p1LabelEquivArrow l)))
  have hηv : ∀ v : Fin 8, q2.toFun (η (.inl v)) = ηVertSP R D H σ hv hφ v := fun v ↦ by
    rw [hη0 v]; exact pmQ2_sec R D σ hv _
  have hcut : ∀ l : P1Label,
      p1EnvAct (p1LocVHom R true) (spData R D σ hv) (spRho R D σ hv)
        (Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R l.tgt) (eP1 (withPin := true) R l.src)) (ηLab l) = ηLab l :=
    fun l ↦ by
      have hf := congrArg q2.toFun (hηf (.inr (p1LabelEquivArrow l)) (p1DiagRank_le_four _))
      rwa [q2.map_smul, show Qd.f (.inr (p1LabelEquivArrow l)) =
        (p1EnvPush (p1LocVHom R true)).toAlgebraHom
          (Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R l.tgt) (eP1 (withPin := true) R l.src)) from by
          change (p1EnvPush _).toAlgebraHom ((p1DiagResData R).f _) = _; rw [p1DiagResData_f]; rfl] at hf
  have hcutL : ∀ (l : P1Label) (g : SPIdx), g.vert ≠ l.tgt → TwistCol.ent (spData R D σ hv) (ηLab l) g = 0 :=
    fun l g hg ↦ by
      have hc := hcut l
      rw [p1EnvAct_pt (p1LocVHom R true) (spData R D σ hv) (spRho R D σ hv) (eP1_mem R l.tgt) (eP1_mem R l.src)
        (q2.map_grading _ _ (hηm _ (p1DiagRank_le_four _))), zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at hc
      have hcg := congrArg (fun a ↦ TwistCol.ent (spData R D σ hv) a g) hc
      change TwistCol.ent (spData R D σ hv) (op ((p1LocVHom R true).toAlgebraHom (eP1 (withPin := true) R l.src)) •
        TwistEnd.mulVec (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (eP1 (withPin := true) R l.tgt)) (ηLab l)) g = _ at hcg
      rw [TwistCol.ent_smul, TwistEnd.ent_mulVec, Finset.sum_eq_zero fun gm _ ↦ by
        rw [spRho_idem R D σ hv l.tgt g gm, ite_eq_right (fun h ↦ hg h.2), zero_mul], zero_mul] at hcg
      exact hcg.symm
  have hcutR : ∀ l : P1Label,
      ((op (eV R l.src)) • (ηLab l)) = ηLab l := fun l ↦ by
    have hc := hcut l
    rw [p1EnvAct_pt (p1LocVHom R true) (spData R D σ hv) (spRho R D σ hv) (eP1_mem R l.tgt) (eP1_mem R l.src)
      (q2.map_grading _ _ (hηm _ (p1DiagRank_le_four _))), zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at hc
    rw [show TwistEnd.mulVec (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (eP1 (withPin := true) R l.tgt)) (ηLab l) = ηLab l from
      ent_ext _ (funext fun g ↦ by
        rw [TwistEnd.ent_mulVec, Finset.sum_eq_single g (fun gm _ hgm ↦ by
          rw [spRho_idem R D σ hv l.tgt g gm, ite_eq_right (fun h ↦ hgm h.1.symm), zero_mul]) (by simp),
          spRho_idem R D σ hv l.tgt g g]
        by_cases hg : g.vert = l.tgt
        · rw [ite_eq_left ⟨rfl, hg⟩, TwistCol.f_ent]
        · rw [ite_eq_right (fun h ↦ hg h.2), zero_mul, hcutL l g hg])] at hc
    exact hc
  let BSP := P1IdBimMap.ofLabels (p1LocVHom R true) (spData R D σ hv) (spRho R D σ hv) SPIdx.vert
    (ηVertSP R D H σ hv hφ) (ηVertSP_mem R D H σ hv hφ) (ηVertSP_left R D H σ hv hφ)
    (ηVertSP_right R D H σ hv hφ) (ηVertSP_d R D H σ hv hφ)
    ηLab (fun l ↦ q2.map_grading _ _ (hηm (.inr (p1LabelEquivArrow l)) (p1DiagRank_le_four _)))
    hcutL hcutR (fun l ↦ by
      have hd := congrArg q2.toFun (hηd (.inr (p1LabelEquivArrow l)) (p1DiagRank_le_four _))
      have hq2d := congrArg (fun f : (pmMod R D σ hv).M →ₗ[R] (spBimMod R D σ hv).M ↦ f (η (.inr (p1LabelEquivArrow l)))) q2.map_d
      change q2.toFun ((pmMod R D σ hv).d _) = (spBimMod R D σ hv).d (ηLab l) at hq2d
      rw [hq2d, map_sum, Fintype.sum_sum_type] at hd
      simp_rw [q2.map_smul, hηv] at hd
      change (spBimMod R D σ hv).d (ηLab l) = _
      rw [hd]
      have hV : ∑ v : Fin 8, HSMul.hSMul (β := (spBimMod R D σ hv).M) (op (Qd.δ (.inl v) (.inr (p1LabelEquivArrow l))))
            (ηVertSP R D H σ hv hφ v) =
          ((op (p1V R (p1ArrowElem R l))) • (ηVertSP R D H σ hv hφ l.tgt)) -
          TwistEnd.mulVec (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) (ηVertSP R D H σ hv hφ l.src) := by
        simp_rw [show ∀ v : Fin 8, HSMul.hSMul (β := (spBimMod R D σ hv).M) (op (Qd.δ (.inl v) (.inr (p1LabelEquivArrow l))))
            (ηVertSP R D H σ hv hφ v) =
            p1EnvAct (p1LocVHom R true) (spData R D σ hv) (spRho R D σ hv)
              ((if v = l.tgt then Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R v) (p1ArrowElem R l) else 0) -
               (if v = l.src then Env.pt (p1PinFD R).toDGA (p1ArrowElem R l) (eP1 (withPin := true) R v) else 0))
              (ηVertSP R D H σ hv hφ v) from fun _ ↦ rfl,
          p1EnvAct_sub_left, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single l.tgt (fun v _ hv' ↦ by rw [ite_eq_right hv', p1EnvAct_zero_left]) (by simp),
            ite_eq_left rfl, p1EnvAct_pt _ _ _ (eP1_mem R l.tgt) (p1ArrowElem_mem l) (ηVertSP_mem R D H σ hv hφ l.tgt),
            zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
          congr 1; exact ent_ext _ (funext fun g ↦ by
            rw [TwistEnd.ent_mulVec, Finset.sum_eq_single g (fun gm _ hgm ↦ by
              rw [spRho_idem R D σ hv l.tgt g gm, ite_eq_right (fun h ↦ hgm h.1.symm), zero_mul]) (by simp),
              spRho_idem R D σ hv l.tgt g g]
            by_cases hg : g.vert = l.tgt
            · rw [ite_eq_left ⟨rfl, hg⟩, TwistCol.f_ent]
            · rw [ite_eq_right (fun h ↦ hg h.2), zero_mul, ηVertSP_left R D H σ hv hφ l.tgt g hg])
        · rw [Finset.sum_eq_single l.src (fun v _ hv' ↦ by rw [ite_eq_right hv', p1EnvAct_zero_left]) (by simp),
            ite_eq_left rfl, p1EnvAct_pt _ _ _ (p1ArrowElem_mem l) (eP1_mem R l.src) (ηVertSP_mem R D H σ hv hφ l.src),
            mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
          refine ent_ext _ (funext fun g ↦ ?_)
          change TwistCol.ent (spData R D σ hv) (op ((p1LocVHom R true).toAlgebraHom (eP1 (withPin := true) R l.src)) •
            TwistEnd.mulVec (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) (ηVertSP R D H σ hv hφ l.src)) g = _
          rw [TwistCol.ent_smul, TwistEnd.ent_mulVec, Finset.sum_mul]
          refine (Finset.sum_congr rfl fun gm _ ↦ by
            rw [mul_assoc, (TwistCol.ent_smul _ _ _ gm).symm.trans (congrArg (fun a ↦ TwistCol.ent _ a gm) (ηVertSP_right R D H σ hv hφ l.src))]).trans ?_
          exact (TwistEnd.ent_mulVec _ _ _ g).symm
      rw [hV]
      refine (show ∀ a b c : (spBimMod R D σ hv).M, b = -c → a + b = a - c from fun _ _ _ h ↦ by rw [h, sub_eq_add_neg]) _ _ _ ?_
      change ∑ x, _ = -(∑ x, _)
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun β _ ↦ by
        change p1EnvAct (p1LocVHom R true) (spData R D σ hv) (spRho R D σ hv) (-_) _ = _
        rw [p1EnvAct_neg_left]; congr 2; obtain ⟨l', rfl⟩ := p1LabelEquivArrow.surjective β; rw [Equiv.symm_apply_apply])
  exact ⟨BSP, rfl, spVertexCone_acyclic_of_idBimMap R D H σ hv hφ BSP rfl⟩

end Bridge

end IntegralARC.ProjectiveLine

