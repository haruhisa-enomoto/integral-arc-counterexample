/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.DivisionCore

/-! # From a projection to a comparison with the identity bimodule

Let `φ : A → S` be a map from the P¹ algebra and let `T` be a twisted complex over `S` with a left
`A`-action `ρ`.  A `ProjData` consists of closed vertex elements `η v` of `T` and vertex projections
`π v : T → e_v S` that split them up to a homotopy `h0 v`.  A `ProjBimMap` supplies, for each arrow
label, a homotopy showing that the projections are compatible with the arrow.

`exists_idBimMap_of_proj`: if the cones of all vertex projections are acyclic, a `ProjBimMap` gives
a `P1IdBimMap` whose vertex part is `η`.  Only the projections enter the arrow identities, so no
chosen section has to be evaluated.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine.Bridge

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

variable {R : Type} [CommRing R] {S : DifferentialGradedAlgebra.{0, 0} R}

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

private abbrev p1AV {R : Type} [CommRing R] (S : DifferentialGradedAlgebra.{0, 0} R) : DifferentialGradedAlgebra.{0, 0} R :=
  tensorAlgebra (p1Alg R true) S

private def tptL {R : Type} [CommRing R] (S : DifferentialGradedAlgebra.{0, 0} R) :
    (p1Alg R true).A →ₗ[R] S.A →ₗ[R] (p1AV S).A :=
  ((TensorProduct.mk R (oppAlgebra (p1Alg R true)).A S.A).compl₁₂
    (Env.lo (p1Alg R true)).toLinearMap LinearMap.id).compr₂
    (GradedTensorProduct.of R (oppAlgebra (p1Alg R true)).grading S.grading).toLinearMap

private def tpt (r : (p1Alg R true).A) (v : S.A) : (p1AV S).A :=
  tptL S r v

private lemma tpt_def (r : (p1Alg R true).A) (v : S.A) :
    tpt r v = (Env.lo (p1Alg R true) r ᵍ⊗ₜ[R] v :
      (oppAlgebra (p1Alg R true)).grading ᵍ⊗[R] S.grading) := rfl

private lemma tpt_zero_left (v : S.A) : tpt (0 : (p1Alg R true).A) v = 0 := by
  simp only [tpt, map_zero, LinearMap.zero_apply]

private lemma tpt_zero_right (r : (p1Alg R true).A) : tpt r (0 : S.A) = 0 := by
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

private lemma tpt_add_left (r₁ r₂ : (p1Alg R true).A) (v : S.A) :
    tpt (r₁ + r₂) v = tpt r₁ v + tpt r₂ v := by
  simp only [tpt, map_add, LinearMap.add_apply]

private lemma tpt_add_right (r : (p1Alg R true).A) (v₁ v₂ : S.A) :
    tpt r (v₁ + v₂) = tpt r v₁ + tpt r v₂ := by
  simp only [tpt, map_add]

private lemma tpt_neg_left (r : (p1Alg R true).A) (v : S.A) :
    tpt (-r) v = -tpt r v := by
  simp only [tpt, map_neg, LinearMap.neg_apply]

private lemma tpt_neg_right (r : (p1Alg R true).A) (v : S.A) :
    tpt r (-v) = -tpt r v := by
  simp only [tpt, map_neg]

private lemma tpt_sub_left (r₁ r₂ : (p1Alg R true).A) (v : S.A) :
    tpt (r₁ - r₂) v = tpt r₁ v - tpt r₂ v := by
  simp only [tpt, map_sub, LinearMap.sub_apply]

private lemma tpt_sub_right (r : (p1Alg R true).A) (v₁ v₂ : S.A) :
    tpt r (v₁ - v₂) = tpt r v₁ - tpt r v₂ := by
  simp only [tpt, map_sub]

private lemma tpt_smul_left (c : R) (r : (p1Alg R true).A) (v : S.A) :
    tpt (c • r) v = c • tpt r v := by
  simp only [tpt, map_smul, LinearMap.smul_apply]

private lemma tpt_smul_right (c : R) (r : (p1Alg R true).A) (v : S.A) :
    tpt r (c • v) = c • tpt r v := by
  simp only [tpt, map_smul]

private lemma tpt_zsmul_left (c : ℤ) (r : (p1Alg R true).A) (v : S.A) :
    tpt (c • r) v = c • tpt r v := by
  simp only [tpt, map_zsmul, LinearMap.smul_apply]

private lemma tpt_zsmul_right (c : ℤ) (r : (p1Alg R true).A) (v : S.A) :
    tpt r (c • v) = c • tpt r v := by
  simp only [tpt, map_zsmul]

private lemma tpt_sum_left {ι : Type*} (s : Finset ι) (r : ι → (p1Alg R true).A) (v : S.A) :
    tpt (∑ i ∈ s, r i) v = ∑ i ∈ s, tpt (r i) v := by
  simp only [tpt, map_sum, LinearMap.sum_apply]

private lemma tpt_sum_right {ι : Type*} (s : Finset ι) (r : (p1Alg R true).A) (v : ι → S.A) :
    tpt r (∑ i ∈ s, v i) = ∑ i ∈ s, tpt r (v i) := by
  simp only [tpt, map_sum]

private lemma tpt_mem {p q : ℤ} {r : (p1Alg R true).A} {v : S.A}
    (hr : r ∈ (p1Alg R true).grading p) (hv : v ∈ S.grading q) :
    tpt r v ∈ (p1AV S).grading (p + q) :=
  tmul_mem_grading (oppAlgebra (p1Alg R true)) S p q (Env.lo (p1Alg R true) r) v
    (Env.lo_mem (p1Alg R true) hr) hv

private lemma tpt_mul {p q p' q' : ℤ} {r r' : (p1Alg R true).A} {v v' : S.A}
    (hr : r ∈ (p1Alg R true).grading p) (hv : v ∈ S.grading q)
    (hr' : r' ∈ (p1Alg R true).grading p') (hv' : v' ∈ S.grading q') :
    tpt r v * tpt r' v' = ((q * p' + p * p').negOnePow : ℤ) • tpt (r' * r) (v * v') := by
  have h := tmul_mul (oppAlgebra (p1Alg R true)) S p q p' q'
    ⟨Env.lo (p1Alg R true) r, Env.lo_mem (p1Alg R true) hr⟩ ⟨v, hv⟩
    ⟨Env.lo (p1Alg R true) r', Env.lo_mem (p1Alg R true) hr'⟩ ⟨v', hv'⟩
  change tpt r v * tpt r' v' = (q * p').negOnePow •
    ((Env.lo (p1Alg R true) r * Env.lo (p1Alg R true) r') ᵍ⊗ₜ[R] (v * v') :
      (oppAlgebra (p1Alg R true)).grading ᵍ⊗[R] S.grading) at h
  rw [h, Env.lo_mul (p1Alg R true) hr hr', units_smul_tmul_left, smul_smul, Int.negOnePow_add]
  rfl

private lemma tpt_mul_of_left_zero {q p' q' : ℤ} {r r' : (p1Alg R true).A} {v v' : S.A}
    (hr : r ∈ (p1Alg R true).grading 0) (hv : v ∈ S.grading q)
    (hr' : r' ∈ (p1Alg R true).grading p') (hv' : v' ∈ S.grading q') :
    tpt r v * tpt r' v' = ((q * p').negOnePow : ℤ) • tpt (r' * r) (v * v') := by
  rw [tpt_mul hr hv hr' hv', zero_mul, add_zero]

private lemma tpt_mul_of_zero {e : (p1Alg R true).A} {f : S.A}
    (he : e ∈ (p1Alg R true).grading 0) (hf : f ∈ S.grading 0)
    (r : (p1Alg R true).A) (v : S.A) :
    tpt e f * tpt r v = tpt (r * e) (f * v) := by
  induction r using DirectSum.Decomposition.inductionOn (p1Alg R true).grading with
  | zero => rw [tpt_zero_left, mul_zero, zero_mul, tpt_zero_left]
  | add r₁ r₂ h₁ h₂ => rw [tpt_add_left, mul_add, h₁, h₂, add_mul, tpt_add_left]
  | @homogeneous p' r =>
  induction v using DirectSum.Decomposition.inductionOn S.grading with
  | zero => rw [tpt_zero_right, mul_zero, mul_zero, tpt_zero_right]
  | add v₁ v₂ h₁ h₂ => rw [tpt_add_right, mul_add, h₁, h₂, mul_add, tpt_add_right]
  | @homogeneous q' v =>
  rw [tpt_mul he hf r.2 v.2]; simp

private lemma tpt_mul_tpt_one (r : (p1Alg R true).A) (v v' : S.A) :
    tpt r v * tpt 1 v' = tpt r (v * v') := by
  induction r using DirectSum.Decomposition.inductionOn (p1Alg R true).grading with
  | zero => rw [tpt_zero_left, zero_mul, tpt_zero_left]
  | add r₁ r₂ h₁ h₂ => rw [tpt_add_left, add_mul, h₁, h₂, tpt_add_left]
  | @homogeneous p r =>
  induction v using DirectSum.Decomposition.inductionOn S.grading with
  | zero => rw [tpt_zero_right, zero_mul, zero_mul, tpt_zero_right]
  | add v₁ v₂ h₁ h₂ => rw [tpt_add_right, add_mul, h₁, h₂, add_mul, tpt_add_right]
  | @homogeneous q v =>
  induction v' using DirectSum.Decomposition.inductionOn S.grading with
  | zero => rw [tpt_zero_right, mul_zero, mul_zero, tpt_zero_right]
  | add w₁ w₂ h₁ h₂ => rw [tpt_add_right, mul_add, h₁, h₂, mul_add, tpt_add_right]
  | @homogeneous q' w =>
  rw [tpt_mul r.2 v.2 (SetLike.one_mem_graded _) w.2]; simp

private lemma tpt_d {p : ℤ} {r : (p1Alg R true).A} (hr : r ∈ (p1Alg R true).grading p)
    (v : S.A) :
    (p1AV S).d (tpt r v) = tpt ((p1Alg R true).d r) v + (p.negOnePow : ℤ) • tpt r (S.d v) := by
  have h := tensorProductDifferential_tmul (oppAlgebra (p1Alg R true)) S p
    ⟨Env.lo (p1Alg R true) r, Env.lo_mem (p1Alg R true) hr⟩ v
  rw [tpt_def, tpt_def, tpt_def, ← Env.lo_d]; exact h

private lemma tpt_d_of_left_zero {r : (p1Alg R true).A}
    (hr : r ∈ (p1Alg R true).grading 0) (hdr : (p1Alg R true).d r = 0) (v : S.A) :
    (p1AV S).d (tpt r v) = tpt r (S.d v) := by
  rw [tpt_d hr v, hdr, tpt_zero_left, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul]

private def liftAV {W : Type} [AddCommGroup W] [Module R W]
    (β : (p1Alg R true).A →ₗ[R] S.A →ₗ[R] W) : (p1AV S).A →ₗ[R] W :=
  (TensorProduct.lift (β.compl₁₂ (opposite R (p1Alg R true)).equiv.toLinearMap LinearMap.id)) ∘ₗ
    (GradedTensorProduct.of R (oppAlgebra (p1Alg R true)).grading S.grading).symm.toLinearMap

private lemma liftAV_tpt {W : Type} [AddCommGroup W] [Module R W]
    (β : (p1Alg R true).A →ₗ[R] S.A →ₗ[R] W) (r : (p1Alg R true).A) (v : S.A) :
    liftAV β (tpt r v) = β r v := by
  change (TensorProduct.lift _)
    ((GradedTensorProduct.of R (oppAlgebra (p1Alg R true)).grading S.grading).symm
      ((GradedTensorProduct.of R (oppAlgebra (p1Alg R true)).grading S.grading)
        (Env.lo (p1Alg R true) r ⊗ₜ[R] v))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul]
  exact congrArg (β · v) (Env.equiv_lo (p1Alg R true) r)

private lemma induction_tpt {P : (p1AV S).A → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (htpt : ∀ (p q : ℤ) (r : (p1Alg R true).A) (v : S.A),
      r ∈ (p1Alg R true).grading p → v ∈ S.grading q → P (tpt r v))
    (x : (p1AV S).A) : P x := by
  obtain ⟨z, rfl⟩ := (GradedTensorProduct.of R (oppAlgebra (p1Alg R true)).grading S.grading).surjective x
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  | tmul a v =>
    obtain ⟨r, rfl⟩ := (Env.lo (p1Alg R true)).surjective a
    induction r using DirectSum.Decomposition.inductionOn (p1Alg R true).grading with
    | zero => rw [map_zero, TensorProduct.zero_tmul, map_zero]; exact h0
    | add r₁ r₂ h₁ h₂ =>
      rw [map_add, TensorProduct.add_tmul, map_add]; exact hadd _ _ h₁ h₂
    | @homogeneous p r =>
    induction v using DirectSum.Decomposition.inductionOn S.grading with
    | zero => rw [TensorProduct.tmul_zero, map_zero]; exact h0
    | add v₁ v₂ h₁ h₂ =>
      rw [TensorProduct.tmul_add, map_add]; exact hadd _ _ h₁ h₂
    | @homogeneous q v => exact htpt p q r.1 v.1 r.2 v.2

private lemma eP1_d_true (v : Fin 8) :
    (p1Alg R true).d (eP1 (withPin := true) R v) = 0 :=
  eP1_d (R := R) (withPin := true) v

private lemma p1EnvPush_pt (φ : (p1Alg R true).Hom S) (r s : (p1Alg R true).A) :
    (p1EnvPush φ).toAlgebraHom (Env.pt (p1PinFD R).toDGA r s) =
      tpt r (φ.toAlgebraHom s) := by
  rw [p1EnvPush, Env.pt_def, DifferentialGradedAlgebra.tensorHomPair_tmul]
  exact congrArg (· ᵍ⊗ₜ[R] φ.toAlgebraHom s) rfl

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

private lemma regPhi_act_tpt (φ : (p1Alg R true).Hom S) {p m : ℤ} {r : (p1Alg R true).A} {x v : S.A}
    (hr : r ∈ (p1Alg R true).grading p) (hv : v ∈ S.grading m) :
    HSMul.hSMul (β := (toTensorModule (p1Alg R true) S (regular φ)).M)
      (op (tpt r x)) ((regToTensorEquiv S).symm v) =
      (regToTensorEquiv S).symm (((p * m).negOnePow : ℤ) • (φ.toAlgebraHom r * v * x)) := by
  let reg := toTensorModule (p1Alg R true) S (regular φ)
  change reg.rmodule.smul (op (tpt r x)) ((regToTensorEquiv S).symm v) = _
  have hsplit : tpt r x =
      (tensorInclLeft (oppAlgebra (p1Alg R true)) S).toAlgebraHom (Env.lo (p1Alg R true) r) *
        (tensorInclRight (oppAlgebra (p1Alg R true)) S).toAlgebraHom x := by
    rw [show (tensorInclLeft (oppAlgebra (p1Alg R true)) S).toAlgebraHom (Env.lo (p1Alg R true) r) =
          GradedTensorProduct.includeLeft (oppAlgebra (p1Alg R true)).grading S.grading (Env.lo (p1Alg R true) r) from rfl,
      show (tensorInclRight (oppAlgebra (p1Alg R true)) S).toAlgebraHom x =
          GradedTensorProduct.includeRight (oppAlgebra (p1Alg R true)).grading S.grading x from rfl,
      GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
    exact ((GradedTensorProduct.tmul_zero_coe_mul_coe_tmul (oppAlgebra (p1Alg R true)).grading S.grading
      (Env.lo (p1Alg R true) r) ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ x).trans
      (by rw [mul_one, one_mul]; exact (tpt_def r x).symm)).symm
  rw [hsplit, MulOpposite.op_mul,
    show reg.rmodule.smul (_ * _) _ = reg.rmodule.smul _ (reg.rmodule.smul _ _) from
      reg.rmodule.mul_smul _ _ _]
  have hL : reg.rmodule.smul
      (op ((tensorInclLeft (oppAlgebra (p1Alg R true)) S).toAlgebraHom (Env.lo (p1Alg R true) r)))
      v = ((p * m).negOnePow : ℤ) • (φ.toAlgebraHom r * v) := by
    change tensorActionApply (p1Alg R true) S (regular φ)
      (GradedTensorProduct.includeLeft (oppAlgebra (p1Alg R true)).grading S.grading
        (Env.lo (p1Alg R true) r)) v = _
    rw [tensorActionApply_includeLeft (p1Alg R true) S (regular φ)
      ⟨Env.lo (p1Alg R true) r, Env.lo_mem (p1Alg R true) hr⟩ ⟨v, hv⟩, Env.equiv_lo, Units.smul_def,
      leftActionTotal_apply (p1Alg R true) S _ _ p ⟨r, hr⟩]
    congr 1
    exact (totalizeCochain_apply_of_eq S (regular φ).rightModule p m (m + p) rfl _ ⟨v, hv⟩)
  change reg.rmodule.smul _ (reg.rmodule.smul _ v) = _
  rw [hL]
  change tensorActionApply (p1Alg R true) S (regular φ)
    (GradedTensorProduct.includeRight (oppAlgebra (p1Alg R true)).grading S.grading x) _ = _
  rw [tensorActionApply_includeRight]
  change ((p * m).negOnePow : ℤ) • (φ.toAlgebraHom r * v) * x = ((p * m).negOnePow : ℤ) • (φ.toAlgebraHom r * v * x)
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

/-! ## Section 2: Projection data -/

/-- Vertex elements `η`, vertex projections `π` and the homotopies `h0` with `π η + d h0 = e`. -/
structure ProjData (R : Type) [CommRing R] where
  S : DifferentialGradedAlgebra.{0, 0} R
  φ : (p1Alg R true).Hom S
  γ : Type
  [fin : Fintype γ]
  [dec : DecidableEq γ]
  T : TwistCol.Data S γ
  ρ : (p1Alg R true).Hom (TwistEnd.dga T)
  vert : γ → Fin 8
  hρ : ∀ k j i, TwistEnd.val T (ρ.toAlgebraHom (eP1 (withPin := true) R k)) j i =
    if j = i ∧ vert j = k then T.f j else 0
  π : Fin 8 → γ → S.A
  π_eq_zero : ∀ {v g}, vert g ≠ v → π v g = 0
  π_mem : ∀ v g, π v g ∈ S.grading (T.deg g)
  π_left : ∀ v g, φ.toAlgebraHom (eP1 (withPin := true) R v) * π v g = π v g
  π_right : ∀ v g, π v g * T.f g = π v g
  π_chain : ∀ v g, S.d (π v g) = ∑ g' : γ, π v g' * T.δ g' g
  η : Fin 8 → (TwistCol.module T).M
  η_mem : ∀ v, η v ∈ (TwistCol.module T).grading 0
  η_left : ∀ v g, vert g ≠ v → TwistCol.ent T (η v) g = 0
  η_right : ∀ v, (TwistCol.module T).rmodule.smul
    (op (φ.toAlgebraHom (eP1 (withPin := true) R v))) (η v) = η v
  η_d : ∀ v, (TwistCol.module T).d (η v) = 0
  h0 : Fin 8 → S.A
  h0_mem : ∀ v, h0 v ∈ S.grading (-1)
  h0_left : ∀ v, φ.toAlgebraHom (eP1 (withPin := true) R v) * h0 v = h0 v
  h0_right : ∀ v, h0 v * φ.toAlgebraHom (eP1 (withPin := true) R v) = h0 v
  π_η : ∀ v, (∑ g : γ, π v g * TwistCol.ent T (η v) g) + S.d (h0 v) =
    φ.toAlgebraHom (eP1 (withPin := true) R v)

namespace ProjData

attribute [instance] ProjData.fin ProjData.dec

variable {R : Type} [CommRing R] (B : ProjData R)

/-- The image in `S` of an element of the P¹ algebra. -/
abbrev img (x : (p1Alg R true).A) : B.S.A := B.φ.toAlgebraHom x

/-- The image in `S` of a vertex idempotent. -/
abbrev e (v : Fin 8) : B.S.A := B.img (eP1 (withPin := true) R v)

lemma img_mul (x y : (p1Alg R true).A) : B.img (x * y) = B.img x * B.img y := map_mul _ x y

lemma img_add (x y : (p1Alg R true).A) : B.img (x + y) = B.img x + B.img y := map_add _ x y

lemma e_mem (v : Fin 8) : B.e v ∈ B.S.grading 0 := B.φ.map_grading 0 _ (eP1_mem R v)

lemma e_idem (v : Fin 8) : B.e v * B.e v = B.e v :=
  (B.img_mul _ _).symm.trans (congrArg B.img (eP1_idem (R := R) (withPin := true) v))

lemma e_d (v : Fin 8) : B.S.d (B.e v) = 0 :=
  (B.φ.map_d _).symm.trans (by
    rw [show (p1Alg R true).d _ = dP1 R _ from rfl, eP1_d, map_zero])

/-- The three basic facts on a vertex idempotent. -/
structure ESpec (v : Fin 8) : Prop where
  left : B.e v * B.e v = B.e v
  right : B.e v * B.e v = B.e v
  mem : B.e v ∈ B.S.grading 0

lemma e_spec (v : Fin 8) : B.ESpec v := ⟨B.e_idem v, B.e_idem v, B.e_mem v⟩

lemma delta_ne_vert {g' g : B.γ} (h : B.vert g' ≠ B.vert g) : B.T.δ g' g = 0 :=
  p1Diag_delta_eq_zero_of_ne_vert B.T B.ρ B.vert B.hρ h

/-- The right module `e_v S` as a one-generator twisted complex. -/
abbrev idemData (v : Fin 8) : TwistCol.Data B.S Unit :=
  idemLeftData (B.e v) (B.e_mem v) (B.e_idem v) (B.e_d v)

/-- The part of `T` at the left vertex `v`. -/
abbrev vertSub (v : Fin 8) : TwistCol.Data B.S { g : B.γ // B.vert g = v } :=
  p1VertexSubData B.T B.ρ B.vert B.hρ v

/-- The projection at the vertex `v` as a map of twisted complexes. -/
def piMap (v : Fin 8) : MapData (B.vertSub v) (B.idemData v) where
  φ _ g := B.π v g.1
  mem _ g := by
    change B.π v g.1 ∈ B.S.grading (B.T.deg g.1 - 0)
    rw [sub_zero]; exact B.π_mem v g.1
  left _ g := B.π_left v g.1
  right _ g := B.π_right v g.1
  chain _ g := by
    simp only [idemLeftData, Fintype.sum_unique, zero_mul, zero_add, sgn,
      Int.negOnePow_zero, Units.val_one, one_zsmul]
    rw [B.π_chain v g.1,
      sum_subtype_of_zero (fun g' : B.γ ↦ B.vert g' = v) _ (fun g' hg' ↦ by
        rw [B.π_eq_zero hg', zero_mul])]
    rfl

end ProjData

private theorem exists_d_eq_of_acyclic_cone {R : Type} [CommRing R] (B : ProjData R) {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data B.S ι} {v : Fin 8} (π : MapData T (B.idemData v))
    (hπ : IsAcyclic (cone π)) {r : Fin 8} {m : ℤ}
    (z : ι → B.S.A) (hz_mem : ∀ g, z g ∈ B.S.grading (m + 1 - T.deg g))
    (hz_L : ∀ g, T.f g * z g = z g) (hz_R : ∀ g, z g * B.e r = z g)
    (hz_d : ∀ g, ∑ i, T.δ g i * z i + sgn T g • B.S.d (z g) = 0)
    (w : B.S.A) (hw_mem : w ∈ B.S.grading m)
    (hw_L : B.e v * w = w) (hw_R : w * B.e r = w)
    (hπz : ∑ i, π.φ () i * z i = B.S.d w) :
    ∃ u : ι → B.S.A,
      (∀ g, u g ∈ B.S.grading (m - T.deg g)) ∧
      (∀ g, T.f g * u g = u g) ∧
      (∀ g, u g * B.e r = u g) ∧
      (∀ g, ∑ i, T.δ g i * u i + sgn T g • B.S.d (u g) = z g) := by
  let x : (module (cone π)).M :=
    (⟨fun s ↦ match s with | .inl () => -w | .inr g => z g,
      fun s ↦ match s with
        | .inl () => by change B.e v * -w = -w; rw [mul_neg, hw_L]
        | .inr g => hz_L g⟩ : sub (cone π))
  have hx_mem : x ∈ (module (cone π)).grading (m - 1 + 1) := by
    rintro (_ | g)
    · change -w ∈ B.S.grading (m - 1 + 1 - 0)
      rw [sub_add_cancel, sub_zero]; exact neg_mem hw_mem
    · change z g ∈ B.S.grading (m - 1 + 1 - (T.deg g - 1))
      rw [show m - 1 + 1 - (T.deg g - 1) = m + 1 - T.deg g by ring]; exact hz_mem g
  have hx_d : (module (cone π)).d x = 0 := ent_ext (cone π) (funext fun
    | .inl () => by
      rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique]
      change (0 : B.S.A) * -w + ∑ i, π.φ () i * z i + ((0 : ℤ).negOnePow : ℤ) • B.S.d (-w) = 0
      rw [zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul, map_neg, hπz, add_neg_cancel]
    | .inr g => by
      rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique]
      change (0 : B.S.A) * -w + ∑ i, (-T.δ g i) * z i +
        ((T.deg g - 1).negOnePow : ℤ) • B.S.d (z g) = 0
      have hs : ((T.deg g - 1).negOnePow : ℤ) = -sgn T g := by
        rw [sgn, show T.deg g - 1 = T.deg g + (-1) by ring, Int.negOnePow_add, Int.negOnePow_neg,
          Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
      rw [zero_mul, zero_add, hs, neg_zsmul]
      simp_rw [neg_mul, Finset.sum_neg_distrib, ← neg_add, hz_d g, neg_zero])
  have hx_R : ∀ s, ent (cone π) x s * B.e r = ent (cone π) x s
    | .inl () => by change (-w) * B.e r = -w; rw [neg_mul, hw_R]
    | .inr g => hz_R g
  obtain ⟨y, hy_mem, hy_d, hy_R⟩ := exists_d_eq_right hπ (B.e_mem r) (B.e_idem r) (B.e_d r)
    hx_mem hx_d hx_R
  refine ⟨fun g ↦ -ent (cone π) y (.inr g),
    fun g ↦ neg_mem (by
      have h := hy_mem (.inr g)
      change ent (cone π) y (.inr g) ∈ B.S.grading (m - 1 - (T.deg g - 1)) at h
      rwa [show m - 1 - (T.deg g - 1) = m - T.deg g by ring] at h),
    fun g ↦ by rw [mul_neg]; exact congrArg (-·) (f_ent (cone π) y (.inr g)),
    fun g ↦ by rw [neg_mul]; exact congrArg (-·) (hy_R (.inr g)),
    fun g ↦ ?_⟩
  have hg := congrArg (fun a ↦ ent (cone π) a (.inr g)) hy_d
  rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique] at hg
  change (0 : B.S.A) * _ + ∑ i, (-T.δ g i) * ent (cone π) y (.inr i) +
    ((T.deg g - 1).negOnePow : ℤ) • B.S.d (ent (cone π) y (.inr g)) = z g at hg
  have hs : ((T.deg g - 1).negOnePow : ℤ) = -sgn T g := by
    rw [sgn, show T.deg g - 1 = T.deg g + (-1) by ring, Int.negOnePow_add, Int.negOnePow_neg,
      Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
  rw [zero_mul, zero_add, hs, neg_zsmul] at hg
  simp_rw [mul_neg, map_neg, smul_neg]
  simpa only [neg_mul] using hg


section Act

variable {R : Type} [CommRing R] (B : ProjData R)

/-- Evaluation of `u ∈ (p1PinFD R)ᵉ` on a homogeneous degree-`k` functional `F : B.γ → B.S.A`,
sending `Env.pt r s` (`r ∈ A^p`) to `g ↦ (-1)^(p * k) • (p1V r * ∑ g', F g' * val (spRho s) g' g)`. -/
def projAct (F : B.γ → B.S.A) (k : ℤ) (g : B.γ) :
    (Env.E (p1PinFD R).toDGA).A →ₗ[R] B.S.A :=
  Env.liftE (p1PinFD R).toDGA
    { toFun := fun r ↦
        { toFun := fun s ↦
            B.img (Env.tw (p1PinFD R).toDGA k r) *
              ∑ g' : B.γ, F g' * TwistEnd.val B.T (B.ρ.toAlgebraHom s) g' g
          map_add' := fun s₁ s₂ ↦ by
            have hadd : ∀ g', TwistEnd.val B.T (B.ρ.toAlgebraHom (s₁ + s₂)) g' g =
                TwistEnd.val B.T (B.ρ.toAlgebraHom s₁) g' g +
                TwistEnd.val B.T (B.ρ.toAlgebraHom s₂) g' g := fun g' ↦
              congrArg (fun M ↦ TwistEnd.val B.T M g' g) (B.ρ.toAlgebraHom.map_add' s₁ s₂)
            simp_rw [hadd, mul_add, Finset.sum_add_distrib]
            exact mul_add _ _ _
          map_smul' := fun c s ↦ by
            have hsm : ∀ g', TwistEnd.val B.T (B.ρ.toAlgebraHom (c • s)) g' g =
                c • TwistEnd.val B.T (B.ρ.toAlgebraHom s) g' g := fun g' ↦
              congrArg (fun M ↦ TwistEnd.val B.T M g' g) (B.ρ.toAlgebraHom.map_smul' c s)
            simp_rw [hsm, mul_smul_comm, ← Finset.smul_sum]; exact mul_smul_comm _ _ _ }
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun s ↦ by
        change B.img (Env.tw (p1PinFD R).toDGA k (r₁ + r₂)) * _ = B.img _ * _ + B.img _ * _
        rw [map_add, B.img_add, add_mul]
      map_smul' := fun c r ↦ LinearMap.ext fun s ↦ by
        change B.img (Env.tw (p1PinFD R).toDGA k (c • r)) * _ = c • (B.img _ * _)
        rw [map_smul, show B.img (c • Env.tw (p1PinFD R).toDGA k r) = c • B.img (Env.tw (p1PinFD R).toDGA k r) from
          B.φ.toAlgebraHom.map_smul' c _, smul_mul_assoc] }

lemma projAct_pt (F : B.γ → B.S.A) (k : ℤ) (g : B.γ)
    {p : ℤ} {r s : (p1Alg R true).A} (hr : r ∈ (p1Alg R true).grading p) :
    projAct B F k g (Env.pt (p1PinFD R).toDGA r s) =
      ((p * k).negOnePow : ℤ) •
        (B.img r * ∑ g' : B.γ, F g' *
          TwistEnd.val B.T (B.ρ.toAlgebraHom s) g' g) := by
  unfold projAct; rw [Env.liftE_pt]; dsimp only
  change B.img (Env.tw (p1PinFD R).toDGA k r) * _ = _
  rw [Env.tw_of_mem (p1PinFD R).toDGA k hr,
    show B.img (((p * k).negOnePow : ℤ) • r) = ((p * k).negOnePow : ℤ) • B.img r from
      map_zsmul B.φ.toAlgebraHom _ r, smul_mul_assoc]

lemma projAct_pt_zero (F : B.γ → B.S.A) (k : ℤ) (g : B.γ)
    {r s : (p1Alg R true).A} (hr : r ∈ (p1Alg R true).grading 0) :
    projAct B F k g (Env.pt (p1PinFD R).toDGA r s) =
      B.img r * ∑ g' : B.γ, F g' *
        TwistEnd.val B.T (B.ρ.toAlgebraHom s) g' g := by
  rw [projAct_pt B F k g hr, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]

lemma projAct_zero_fun (k : ℤ) (g : B.γ) (u : (Env.E (p1PinFD R).toDGA).A) :
    projAct B (fun _ ↦ 0) k g u = 0 := by
  unfold projAct
  induction u using Env.induction_pt (p1PinFD R).toDGA with
  | h0 => exact map_zero _
  | hadd x y hx hy => rw [map_add, hx, hy, add_zero]
  | hpt r s => rw [Env.liftE_pt]; simp

/-- Explicit Fox-derivative evaluation helper for `ProjBimMap`: given `α : P1Label → B.γ → B.S.A`,
sums `projAct (α β) (β.deg - 1) g (foxDeriv β x)` over all `β : P1Label`. -/
def projFox (α : P1Label → B.γ → B.S.A) (x : (p1Alg R true).A) (g : B.γ) : B.S.A :=
  ∑ β : Crossing.P1Arrow,
    projAct B (α (p1LabelEquivArrow.symm β)) ((p1LabelEquivArrow.symm β).deg - 1) g
      (letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
       letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
       foxDeriv (p1Data R true).toQuiverDGData β x)

lemma projFox_zero (α : P1Label → B.γ → B.S.A) (g : B.γ) :
    projFox B α 0 g = 0 := by
  unfold projFox; refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [map_zero, map_zero]

lemma projFox_add (α : P1Label → B.γ → B.S.A) (x y : (p1Alg R true).A) (g : B.γ) :
    projFox B α (x + y) g = projFox B α x g + projFox B α y g := by
  unfold projFox; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ by rw [map_add, map_add]

lemma projFox_neg (α : P1Label → B.γ → B.S.A) (x : (p1Alg R true).A) (g : B.γ) :
    projFox B α (-x) g = -projFox B α x g := by
  unfold projFox; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ by rw [map_neg, map_neg]

lemma projFox_sub (α : P1Label → B.γ → B.S.A) (x y : (p1Alg R true).A) (g : B.γ) :
    projFox B α (x - y) g = projFox B α x g - projFox B α y g := by
  rw [sub_eq_add_neg, projFox_add, projFox_neg, ← sub_eq_add_neg]

lemma projFox_ofLabel (α : P1Label → B.γ → B.S.A)
    (hα_v : ∀ l g, (B.vert g) ≠ l.src → α l g = 0)
    (hα_L : ∀ l g, B.e l.tgt * α l g = α l g)
    (hα_R : ∀ l g, α l g * B.T.f g = α l g) (l : P1Label) (g : B.γ) :
    projFox B α (p1ArrowElem R l) g = α l g := by
  unfold projFox
  rw [Finset.sum_eq_single (p1LabelEquivArrow l) (fun β _ hβ ↦ ?_) (by simp)]
  · rw [Equiv.symm_apply_apply]
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
    rw [show p1ArrowElem R l = ofArrow (⟨l, Or.inl rfl, rfl, rfl⟩ : l.src ⟶ l.tgt) from rfl,
      foxDeriv_ofArrow]
    change projAct B (α l) (l.deg - 1) g
      (if p1LabelEquivArrow l = p1LabelEquivArrow l then
        Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R l.tgt) (eP1 (withPin := true) R l.src) else 0) = α l g
    rw [if_pos rfl, projAct_pt_zero B _ _ _ (eP1_mem R l.tgt)]
    rw [Finset.sum_eq_single g (fun g' _ hg' ↦ by
          rw [B.hρ l.src g' g, ite_eq_right (fun h ↦ hg' h.1), mul_zero]) (by simp),
      B.hρ l.src g g]
    by_cases hg : (B.vert g) = l.src
    · rw [ite_eq_left ⟨rfl, hg⟩, hα_R, hα_L]
    · rw [ite_eq_right (fun h ↦ hg h.2), mul_zero, mul_zero, hα_v l g hg]
  · letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
    rw [show p1ArrowElem R l = ofArrow (⟨l, Or.inl rfl, rfl, rfl⟩ : l.src ⟶ l.tgt) from rfl,
      foxDeriv_ofArrow]
    change projAct B _ _ g (if β = p1LabelEquivArrow l then _ else 0) = 0
    rw [if_neg hβ, map_zero]

lemma projFox_mul (α : P1Label → B.γ → B.S.A)
    {p q : ℤ} {a b : (p1Alg R true).A} (ha : a ∈ (p1Alg R true).grading p) (hb : b ∈ (p1Alg R true).grading q)
    (g : B.γ) :
    projFox B α (a * b) g =
      (∑ g' : B.γ, projFox B α a g' *
        TwistEnd.val B.T (B.ρ.toAlgebraHom b) g' g) +
      (p.negOnePow : ℤ) • (B.img a * projFox B α b g) := by
  have hact_mulR : ∀ (F : B.γ → B.S.A) (k : ℤ) (u : (p1Env R).A) (s : (p1Alg R true).A),
      projAct B F k g (u * Env.pt (p1PinFD R).toDGA 1 s) =
        ∑ g' : B.γ, projAct B F k g' u *
          TwistEnd.val B.T (B.ρ.toAlgebraHom s) g' g := fun F k u s ↦ by
    induction u using Env.induction_pt (p1PinFD R).toDGA with
    | h0 => simp [zero_mul, map_zero]
    | hadd x y hx hy =>
      rw [add_mul, map_add, hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g' _ ↦ by rw [map_add, add_mul]
    | hpt p' q' r' t' hr' ht' =>
      rw [Env.pt_mul_pt_one, projAct_pt B F k g hr', map_mul]
      simp_rw [projAct_pt B F k _ hr', smul_mul_assoc, ← Finset.smul_sum, mul_assoc,
        ← Finset.mul_sum, Finset.sum_mul, mul_assoc]
      refine congrArg (fun z ↦ ((p' * k).negOnePow : ℤ) • (B.img r' * z)) ?_
      have hmul : ∀ g', TwistEnd.val B.T (B.ρ.toAlgebraHom t' * B.ρ.toAlgebraHom s) g' g =
          ∑ g'', TwistEnd.val B.T (B.ρ.toAlgebraHom t') g' g'' *
            TwistEnd.val B.T (B.ρ.toAlgebraHom s) g'' g := fun _ ↦ rfl
      refine (Finset.sum_congr rfl fun g' _ ↦ by
        rw [hmul, Finset.mul_sum]).trans ?_
      rw [Finset.sum_comm]
  have hact_mulL : ∀ (F : B.γ → B.S.A) (k : ℤ) (u : (p1Env R).A)
      {m : ℤ} (hu : u ∈ (p1Env R).grading m) (r : (p1Alg R true).A) {pr : ℤ} (hr : r ∈ (p1Alg R true).grading pr),
      projAct B F k g (u * Env.pt (p1PinFD R).toDGA r 1) =
        (((m + k) * pr).negOnePow : ℤ) • (B.img r * projAct B F k g u) := fun F k u {m} hu r {pr} hr ↦ by
    have hpt : ∀ (p' q' : ℤ) (r' s' : (p1Alg R true).A),
        r' ∈ (p1Alg R true).grading p' → s' ∈ (p1Alg R true).grading q' →
        projAct B F k g (Env.pt (p1PinFD R).toDGA r' s' * Env.pt (p1PinFD R).toDGA r 1) =
          (((p' + q' + k) * pr).negOnePow : ℤ) •
            (B.img r * projAct B F k g (Env.pt (p1PinFD R).toDGA r' s')) :=
      fun p' q' r' s' hr' hs' ↦ by
        rw [Env.pt_mul (p1PinFD R).toDGA hr' hs' hr (SetLike.one_mem_graded _), Units.smul_def,
          map_zsmul, mul_one,
          projAct_pt B F k g (SetLike.mul_mem_graded hr hr'),
          projAct_pt B F k g hr', B.img_mul, mul_smul_comm, mul_assoc, dsp_np_add_smul,
          dsp_np_add_smul]
        exact dsp_np_congr_smul ⟨0, by ring⟩ _
    have hdecomp : ∀ (w : (p1Env R).A),
        projAct B F k g ((DirectSum.decompose (p1Env R).grading w m).1 * Env.pt (p1PinFD R).toDGA r 1) =
          (((m + k) * pr).negOnePow : ℤ) •
            (B.img r * projAct B F k g (DirectSum.decompose (p1Env R).grading w m).1) := fun w ↦ by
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
  unfold projFox
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := B.γ)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
  have hfd : (foxDeriv (p1Data R true).toQuiverDGData β (a * b) : (Env.E (p1Data R true).algebra).A) =
    foxDeriv (p1Data R true).toQuiverDGData β a * Env.pt (p1Data R true).algebra 1 b +
    ((p * q).negOnePow : ℤ) • (foxDeriv (p1Data R true).toQuiverDGData β b * Env.pt (p1Data R true).algebra a 1) :=
    foxDeriv_mul (p1Data R true).toQuiverDGData β ha hb
  rw [hfd]
  change projAct B _ _ g (_ * Env.pt (p1PinFD R).toDGA 1 b +
      ((p * q).negOnePow : ℤ) • (_ * Env.pt (p1PinFD R).toDGA a 1)) = _
  rw [map_add, map_zsmul,
    hact_mulR, hact_mulL _ _ _ (foxDeriv_mem (p1Data R true).toQuiverDGData β hb) a ha,
    dsp_np_add_smul]
  congr 1
  refine dsp_np_congr_smul ⟨p * (q - 1), ?_⟩ _
  change p * q + (q - β.2.2.1.deg + (β.2.2.1.deg - 1)) * p - p =
    p * (q - 1) + p * (q - 1)
  ring

/-- Explicit `P_Δ`-compatible projection datum `spData ⟶ B.S` with zero `Classical.choose`. -/
structure ProjBimMap where
  α : P1Label → B.γ → B.S.A
  α_mem : ∀ l g, α l g ∈ B.S.grading (l.deg - 1 + B.T.deg g)
  α_vert : ∀ l g, (B.vert g) ≠ l.src → α l g = 0
  α_left : ∀ l g, B.e l.tgt * α l g = α l g
  α_right : ∀ l g, α l g * B.T.f g = α l g
  α_d : ∀ (l : P1Label) (g : B.γ), (B.vert g) = l.src →
    B.S.d (α l g) - ((l.deg - 1).negOnePow : ℤ) •
        ∑ g' : B.γ, α l g' * B.T.δ g' g =
      (∑ g' : B.γ, B.π l.tgt g' *
        TwistEnd.val B.T (B.ρ.toAlgebraHom (p1ArrowElem R l)) g' g) -
      B.img (p1ArrowElem R l) * B.π l.src g -
      projFox B α ((p1Alg R true).d (p1ArrowElem R l)) g

end Act

/-! ## Section 3: The balanced resolution `P_Δ ⊗_A M` and its two quasi-isomorphisms -/

section Bridge

variable {R : Type} [CommRing R] (B : ProjData R)

/-- Evaluate `Env.E A` into `(B.γ × B.γ) → Aᵒᵖ ⊗ V` via `pt a b ↦ (g', g ↦ (-1)^(p * deg g') • (a ⊗ ρ(b)_{g', g}))`. -/
private def evPM (g' g : B.γ) : (p1Env R).A →ₗ[R] (p1AV B.S).A :=
  Env.liftE (p1PinFD R).toDGA
    { toFun := fun a ↦
        { toFun := fun b ↦
            tpt (Env.tw (p1PinFD R).toDGA (B.T.deg g') a)
              (TwistEnd.val B.T (B.ρ.toAlgebraHom b) g' g)
          map_add' := fun b₁ b₂ ↦ by
            have hadd : TwistEnd.val B.T (B.ρ.toAlgebraHom (b₁ + b₂)) g' g =
                TwistEnd.val B.T (B.ρ.toAlgebraHom b₁) g' g +
                TwistEnd.val B.T (B.ρ.toAlgebraHom b₂) g' g := by rw [map_add]; rfl
            rw [hadd]; exact tpt_add_right _ _ _
          map_smul' := fun c b ↦ by
            have hsm : TwistEnd.val B.T (B.ρ.toAlgebraHom (c • b)) g' g =
                c • TwistEnd.val B.T (B.ρ.toAlgebraHom b) g' g := by rw [map_smul]; rfl
            rw [hsm]; exact tpt_smul_right c _ _ }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by
        change tpt (Env.tw (p1PinFD R).toDGA _ (a₁ + a₂)) _ = tpt _ _ + tpt _ _
        rw [map_add, tpt_add_left]
      map_smul' := fun c a ↦ LinearMap.ext fun b ↦ by
        change tpt (Env.tw (p1PinFD R).toDGA _ (c • a)) _ = c • tpt _ _
        rw [map_smul, tpt_smul_left] }

private lemma evPM_pt (g' g : B.γ) {p : ℤ} {a b : (p1Alg R true).A}
    (ha : a ∈ (p1Alg R true).grading p) :
    evPM B g' g (Env.pt (p1PinFD R).toDGA a b) =
      ((p * B.T.deg g').negOnePow : ℤ) •
        tpt a (TwistEnd.val B.T (B.ρ.toAlgebraHom b) g' g) := by
  unfold evPM; rw [Env.liftE_pt]; dsimp only
  change tpt (Env.tw (p1PinFD R).toDGA (B.T.deg g') a) _ = _
  rw [Env.tw_of_mem (p1PinFD R).toDGA _ ha, tpt_zsmul_left, mul_comm p]

private lemma evPM_pt_zero (g' g : B.γ) {a : (p1Alg R true).A}
    (ha : a ∈ (p1Alg R true).grading 0) (b : (p1Alg R true).A) :
    evPM B g' g (Env.pt (p1PinFD R).toDGA a b) =
      tpt a (TwistEnd.val B.T (B.ρ.toAlgebraHom b) g' g) := by
  rw [evPM_pt B g' g ha, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]

private lemma evPM_mem (g' g : B.γ) {m : ℤ} {u : (p1Env R).A}
    (hu : u ∈ (p1Env R).grading m) :
    evPM B g' g u ∈ (p1AV B.S).grading (m + B.T.deg g - B.T.deg g') := by
  have h : ∀ (w : (p1Env R).A),
      evPM B g' g (DirectSum.decompose (p1Env R).grading w m).1 ∈
        (p1AV B.S).grading (m + B.T.deg g - B.T.deg g') := fun w ↦ by
    induction w using Env.induction_pt (p1PinFD R).toDGA with
    | h0 => simp [map_zero]
    | hadd x y hx hy =>
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add]; exact add_mem hx hy
    | hpt p q a b ha hb =>
      by_cases hm : p + q = m
      · subst hm
        rw [DirectSum.decompose_of_mem_same _ (Env.pt_mem (p1PinFD R).toDGA ha hb),
          evPM_pt B g' g ha]
        refine zsmul_mem ?_ _
        have h := tpt_mem ha (B.ρ.map_grading q b hb g' g)
        convert h using 2; ring
      · rw [DirectSum.decompose_of_mem_ne _ (Env.pt_mem (p1PinFD R).toDGA ha hb) hm,
          map_zero]; exact Submodule.zero_mem _
  have := h u
  rwa [DirectSum.decompose_of_mem_same _ hu] at this

private lemma evPM_mul (g' g : B.γ) (u₁ u₂ : (p1Env R).A) :
    evPM B g' g (u₁ * u₂) =
      ∑ gm : B.γ, evPM B g' gm u₁ * evPM B gm g u₂ := by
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
      evPM_pt B g' g ha21, map_mul, dsp_np_add_smul]
    change _ • tpt (a₂ * a₁) (∑ gm : B.γ,
        TwistEnd.val B.T (B.ρ.toAlgebraHom b₁) g' gm *
        TwistEnd.val B.T (B.ρ.toAlgebraHom b₂) gm g) = _
    rw [tpt_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun gm _ ↦ ?_
    rw [evPM_pt B g' gm ha₁, evPM_pt B gm g ha₂,
      smul_mul_assoc, mul_smul_comm, dsp_np_add_smul,
      tpt_mul ha₁ (B.ρ.map_grading _ _ hb₁ g' gm) ha₂ (B.ρ.map_grading _ _ hb₂ gm g),
      dsp_np_add_smul]
    exact dsp_np_congr_smul ⟨p₂ * B.T.deg g' - p₂ * B.T.deg gm, by ring⟩ _

set_option maxHeartbeats 400000 in
private lemma evPM_d (g' g : B.γ) {m : ℤ} {u : (p1Env R).A}
    (hu : u ∈ (p1Env R).grading m) :
    evPM B g' g ((p1Env R).d u) =
      (∑ gm : B.γ, tpt 1 (B.T.δ g' gm) * evPM B gm g u) +
      ((B.T.deg g').negOnePow : ℤ) • (p1AV B.S).d (evPM B g' g u) -
      (m.negOnePow : ℤ) • ∑ gm : B.γ, evPM B g' gm u * tpt 1 (B.T.δ gm g) := by
  have h : ∀ (w : (p1Env R).A),
      let z := (DirectSum.decompose (p1Env R).grading w m).1
      evPM B g' g ((p1Env R).d z) =
        (∑ gm : B.γ, tpt 1 (B.T.δ g' gm) * evPM B gm g z) +
        ((B.T.deg g').negOnePow : ℤ) • (p1AV B.S).d (evPM B g' g z) -
        (m.negOnePow : ℤ) • ∑ gm : B.γ, evPM B g' gm z * tpt 1 (B.T.δ gm g) := fun w ↦ by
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
          evPM_pt B g' g hda,
          evPM_pt B g' g ha, dsp_np_add_smul,
          show evPM B g' g (Env.pt (p1PinFD R).toDGA a b) = _ from evPM_pt B g' g ha,
          map_zsmul, tpt_d ha]
        have hρd := congrArg (fun M : TwistEnd.Mat B.T ↦ TwistEnd.val B.T M g' g)
          (show TwistEnd.dLin B.T (B.ρ.toAlgebraHom b) =
            B.ρ.toAlgebraHom ((p1PinFD R).toDGA.d b) from (B.ρ.map_d b).symm)
        rw [TwistEnd.val_dLin_homog B.T (B.ρ.map_grading q b hb)] at hρd
        rw [← hρd]
        simp only [tpt_sub_right, tpt_add_right, tpt_sum_right, tpt_zsmul_right,
          smul_sub, smul_add, Finset.smul_sum]
        have hS1 : ∑ gm : B.γ, tpt 1 (B.T.δ g' gm) *
            evPM B gm g (Env.pt (p1PinFD R).toDGA a b) =
            ∑ gm : B.γ, ((p + p * B.T.deg g').negOnePow : ℤ) •
              tpt a (B.T.δ g' gm *
                TwistEnd.val B.T (B.ρ.toAlgebraHom b) gm g) := by
          refine Finset.sum_congr rfl fun gm _ ↦ ?_
          rw [evPM_pt B gm g ha, mul_smul_comm,
            tpt_mul_of_left_zero (SetLike.one_mem_graded _) (B.T.δ_mem g' gm)
              ha (B.ρ.map_grading q b hb gm g),
            mul_one, dsp_np_add_smul]
          exact dsp_np_congr_smul ⟨p * B.T.deg gm - p * B.T.deg g', by ring⟩ _
        have hS2 : ∑ gm : B.γ, (((p + q).negOnePow : ℤ) •
            (evPM B g' gm (Env.pt (p1PinFD R).toDGA a b) * tpt 1 (B.T.δ gm g))) =
            ∑ gm : B.γ, (((p + q) + p * B.T.deg g').negOnePow : ℤ) •
              tpt a (TwistEnd.val B.T (B.ρ.toAlgebraHom b) g' gm *
                B.T.δ gm g) := by
          refine Finset.sum_congr rfl fun gm _ ↦ ?_
          rw [evPM_pt B g' gm ha, smul_mul_assoc, tpt_mul_tpt_one, dsp_np_add_smul]
        rw [hS1, hS2]
        simp_rw [dsp_np_add_smul]
        rw [show (p + 1) * B.T.deg g' =
              B.T.deg g' + p * B.T.deg g' by ring,
          show p + p * B.T.deg g' + B.T.deg g' =
              B.T.deg g' + (p * B.T.deg g' + p) by ring,
          show p + p * B.T.deg g' + q =
              p + q + p * B.T.deg g' by ring]
        change _ + (_ + _ - _) = _ + (_ + _) - _
        exact (show ∀ x y z w : (p1AV B.S).A, x + (y + z - w) = y + (x + z) - w from
          fun _ _ _ _ ↦ by abel) _ _ _ _
      · dsimp only
        rw [DirectSum.decompose_of_mem_ne _ (Env.pt_mem (p1PinFD R).toDGA ha hb) hm,
          map_zero, map_zero, map_zero, smul_zero, add_zero]
        simp [mul_zero, zero_mul]
  have := h u
  rwa [DirectSum.decompose_of_mem_same _ hu] at this

private abbrev PMIdx {R : Type} [CommRing R] (B : ProjData R) : Type := { p : P1DiagIdx × B.γ // (B.vert p.2) = p1DiagRightV p.1 }

private lemma evPM_eP1_idem (v w : Fin 8) (g' g : B.γ) :
    evPM B g' g (Env.pt (p1PinFD R).toDGA ((p1PinFD R).idem v) ((p1PinFD R).idem w)) =
      if g' = g ∧ (B.vert g) = w then tpt (eP1 (withPin := true) R v) (B.T.f g) else 0 := by
  have hve : (p1PinFD R).idem v = eP1 (withPin := true) R v := rfl
  have hwe : (p1PinFD R).idem w = eP1 (withPin := true) R w := rfl
  rw [hve, hwe, evPM_pt_zero B g' g (eP1_mem R v), B.hρ w g' g]
  by_cases h1 : g' = g ∧ (B.vert g) = w
  · rcases h1 with ⟨rfl, hg⟩; rw [ite_eq_left ⟨rfl, hg⟩, ite_eq_left ⟨rfl, hg⟩]
  · rw [ite_eq_right h1, ite_eq_right (by rintro ⟨rfl, hg⟩; exact h1 ⟨rfl, hg⟩), tpt_zero_right]

private lemma evPM_delta_left_right (s' s : P1DiagIdx) (g' g : B.γ)
    (hg' : (B.vert g') = p1DiagRightV s') (hg : (B.vert g) = p1DiagRightV s) :
    tpt (eP1 (withPin := true) R (p1DiagLeftV s')) (B.T.f g') *
        evPM B g' g ((p1DiagResData R).δ s' s) =
      evPM B g' g ((p1DiagResData R).δ s' s) ∧
    evPM B g' g ((p1DiagResData R).δ s' s) *
        tpt (eP1 (withPin := true) R (p1DiagLeftV s)) (B.T.f g) =
      evPM B g' g ((p1DiagResData R).δ s' s) := by
  constructor
  · have h := congrArg (evPM B g' g) ((p1DiagResData R).δ_left s' s)
    rw [p1DiagResData_f, evPM_mul] at h
    rw [Finset.sum_eq_single g' (fun gm _ hgm ↦ by
          rw [evPM_eP1_idem, ite_eq_right (fun hc ↦ hgm hc.1.symm), zero_mul]) (by simp),
      evPM_eP1_idem, ite_eq_left ⟨rfl, hg'⟩] at h
    exact h
  · have h := congrArg (evPM B g' g) ((p1DiagResData R).δ_right s' s)
    rw [p1DiagResData_f, evPM_mul] at h
    rw [Finset.sum_eq_single g (fun gm _ hgm ↦ by
          rw [evPM_eP1_idem, ite_eq_right (fun hc ↦ hgm hc.1), mul_zero]) (by simp),
      evPM_eP1_idem, ite_eq_left ⟨rfl, hg⟩] at h
    exact h

private lemma evPM_delta_eq_zero_of_ne (s' s : P1DiagIdx) (g' g : B.γ)
    (h : (B.vert g') ≠ p1DiagRightV s' ∨ (B.vert g) ≠ p1DiagRightV s) :
    evPM B g' g ((p1DiagResData R).δ s' s) = 0 := by
  rcases h with h' | h
  · have he := congrArg (evPM B g' g) ((p1DiagResData R).δ_left s' s)
    rw [p1DiagResData_f, evPM_mul] at he
    rw [← he]; exact Finset.sum_eq_zero fun gm _ ↦ by
      rw [evPM_eP1_idem, ite_eq_right (by rintro ⟨rfl, hv'⟩; exact h' hv'), zero_mul]
  · have he := congrArg (evPM B g' g) ((p1DiagResData R).δ_right s' s)
    rw [p1DiagResData_f, evPM_mul] at he
    rw [← he]; exact Finset.sum_eq_zero fun gm _ ↦ by
      rw [evPM_eP1_idem, ite_eq_right (fun hc ↦ h hc.2), mul_zero]

private lemma eP1_mul_self_true (v : Fin 8) :
    eP1 (withPin := true) R v * eP1 (withPin := true) R v = eP1 (withPin := true) R v :=
  eP1_idem (R := R) (withPin := true) v

private lemma evPM_mul_tpt_eP1 (s' s : P1DiagIdx) (g' g : B.γ) (v : B.S.A) :
    evPM B g' g ((p1DiagResData R).δ s' s) * tpt (eP1 (withPin := true) R (p1DiagLeftV s)) v =
      evPM B g' g ((p1DiagResData R).δ s' s) * tpt 1 v := by
  have h := congrArg (evPM B g' g) ((p1DiagResData R).δ_right s' s)
  rw [p1DiagResData_f] at h
  have htr : ∀ (u : (p1Env R).A) (e : Fin 8),
      evPM B g' g (u * Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R e) 1) *
          tpt (eP1 (withPin := true) R e) v =
        evPM B g' g (u * Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R e) 1) * tpt 1 v :=
    fun u e ↦ by
      rw [evPM_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun gm _ ↦ ?_
      have h1 : B.ρ.toAlgebraHom (1 : (p1Alg R true).A) = 1 :=
        B.ρ.toAlgebraHom.map_one'
      have hval : TwistEnd.val B.T (B.ρ.toAlgebraHom (1 : (p1Alg R true).A)) gm g =
          if gm = g then B.T.f g else 0 := by
        rw [h1]; change Matrix.diagonal B.T.f gm g = _
        rw [Matrix.diagonal_apply B.T.f gm g]; split_ifs with h <;> simp [h]
      rw [mul_assoc, mul_assoc, evPM_pt_zero B gm g (eP1_mem R e) 1, hval]
      split_ifs
      · rw [tpt_mul_of_zero (eP1_mem R e) (B.T.f_mem g),
          tpt_mul_of_zero (eP1_mem R e) (B.T.f_mem g), eP1_mul_self_true, one_mul]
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

private lemma tpt_eP1_mul_evPM (s' s : P1DiagIdx) (g' g : B.γ) (v : B.S.A) :
    tpt (eP1 (withPin := true) R (p1DiagLeftV s')) v * evPM B g' g ((p1DiagResData R).δ s' s) =
      tpt 1 v * evPM B g' g ((p1DiagResData R).δ s' s) := by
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
  rw [← mul_assoc, ← mul_assoc, evPM_pt_zero B g' gm (eP1_mem R _) 1]
  induction v using DirectSum.Decomposition.inductionOn B.S.grading with
  | zero => simp [tpt_zero_right]
  | add v₁ v₂ h₁ h₂ => simp only [tpt_add_right, add_mul, h₁, h₂]
  | @homogeneous q v =>
  rw [tpt_mul_of_left_zero (eP1_mem R _) v.2 (eP1_mem R _) (B.ρ.map_grading 0 1 (SetLike.one_mem_graded _) g' gm),
    tpt_mul_of_left_zero (SetLike.one_mem_graded _) v.2 (eP1_mem R _) (B.ρ.map_grading 0 1 (SetLike.one_mem_graded _) g' gm),
    eP1_mul_self_true, mul_one]

private lemma tpt_eP1_idem_left {R : Type} [CommRing R] {S : DifferentialGradedAlgebra.{0, 0} R} {v : Fin 8} {x : S.A}
    (hx : x ∈ S.grading 0) (hid : x * x = x) :
    tpt (eP1 (withPin := true) R v) x * tpt (eP1 (withPin := true) R v) x =
      tpt (eP1 (withPin := true) R v) x := by
  rw [tpt_mul_of_zero (eP1_mem R v) hx, eP1_mul_self_true, hid]

set_option maxHeartbeats 800000 in
/-- The balanced tensor resolution `P_Δ ⊗_A M` as a `TwistCol.Data` over `p1AV B.S = Aᵒᵖ ⊗ V`. -/
private def pmData : TwistCol.Data (p1AV B.S) (PMIdx B) where
  deg p := (p1DiagResData R).deg p.1.1 + B.T.deg p.1.2
  f p := tpt (eP1 (withPin := true) R (p1DiagLeftV p.1.1)) (B.T.f p.1.2)
  f_mem p := by simpa using tpt_mem (eP1_mem R _) (B.T.f_mem p.1.2)
  f_idem p := tpt_eP1_idem_left (B.T.f_mem p.1.2) (B.T.f_idem p.1.2)
  f_d p := by rw [tpt_d_of_left_zero (eP1_mem R _) (eP1_d_true _), B.T.f_d, tpt_zero_right]
  δ x y :=
    evPM B x.1.2 y.1.2 ((p1DiagResData R).δ x.1.1 y.1.1) +
      if x.1.1 = y.1.1 then
        sgn (p1DiagResData R) y.1.1 •
          tpt (eP1 (withPin := true) R (p1DiagLeftV y.1.1)) (B.T.δ x.1.2 y.1.2)
      else 0
  δ_mem x y := by
    refine add_mem ?_ ?_
    · have h := evPM_mem B x.1.2 y.1.2 ((p1DiagResData R).δ_mem x.1.1 y.1.1)
      convert h using 2; ring
    · split_ifs with hs
      · rw [hs]; refine zsmul_mem ?_ _
        have h := tpt_mem (R := R) (eP1_mem R (p1DiagLeftV y.1.1)) (B.T.δ_mem x.1.2 y.1.2)
        convert h using 2; ring
      · exact Submodule.zero_mem _
  δ_left x y := by
    rw [mul_add, (evPM_delta_left_right B x.1.1 y.1.1 x.1.2 y.1.2 x.2 y.2).1]
    congr 1; split_ifs with hs
    · rw [hs, mul_smul_comm, tpt_mul_of_zero (eP1_mem R _) (B.T.f_mem _),
        eP1_mul_self_true, B.T.δ_left]
    · exact mul_zero _
  δ_right x y := by
    rw [add_mul, (evPM_delta_left_right B x.1.1 y.1.1 x.1.2 y.1.2 x.2 y.2).2]
    congr 1; split_ifs with hs
    · rw [smul_mul_assoc]; congr 1
      rw [tpt_mul_of_left_zero (eP1_mem R _) (B.T.δ_mem _ _) (eP1_mem R _)
        (B.T.f_mem _), eP1_mul_self_true, B.T.δ_right]; simp
    · exact zero_mul _
  mc x y := by
    rcases x with ⟨⟨s', g'⟩, hx⟩; rcases y with ⟨⟨s, g⟩, hy⟩
    let d1 (a b : P1DiagIdx × B.γ) : (p1AV B.S).A := evPM B a.2 b.2 ((p1DiagResData R).δ a.1 b.1)
    let d2 (a b : P1DiagIdx × B.γ) : (p1AV B.S).A :=
      if a.1 = b.1 then sgn (p1DiagResData R) b.1 •
        tpt (eP1 (withPin := true) R (p1DiagLeftV b.1)) (B.T.δ a.2 b.2) else 0
    have hd11 : ∑ m : (PMIdx B), d1 (s', g') m.1 * d1 m.1 (s, g) =
        ∑ sm : P1DiagIdx, evPM B g' g ((p1DiagResData R).δ s' sm * (p1DiagResData R).δ sm s) := by
      have hs := (sum_subtype_of_zero (fun m : P1DiagIdx × B.γ ↦ (B.vert m.2) = p1DiagRightV m.1)
        (fun m ↦ d1 (s', g') m * d1 m (s, g))
        fun m hm ↦ by rw [show d1 m (s, g) = 0 from evPM_delta_eq_zero_of_ne B _ _ _ _ (Or.inl hm), mul_zero]).symm
      exact hs.trans (by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun sm _ ↦
          (evPM_mul B g' g ((p1DiagResData R).δ s' sm) ((p1DiagResData R).δ sm s)).symm)
    have hd12 : ∑ m : (PMIdx B), d1 (s', g') m.1 * d2 m.1 (s, g) =
        sgn (p1DiagResData R) s • ∑ gm : B.γ, d1 (s', g') (s, gm) * tpt 1 (B.T.δ gm g) := by
      rw [(sum_subtype_of_zero (fun m : P1DiagIdx × B.γ ↦ (B.vert m.2) = p1DiagRightV m.1)
        (fun m ↦ d1 (s', g') m * d2 m (s, g))
        fun m hm ↦ by rw [show d1 (s', g') m = 0 from evPM_delta_eq_zero_of_ne B _ _ _ _ (Or.inr hm), zero_mul]).symm,
        Fintype.sum_prod_type, Finset.sum_eq_single s (fun sm _ hsm ↦
          Finset.sum_eq_zero fun gm _ ↦ by dsimp only [d2]; rw [ite_eq_right hsm, mul_zero]) (by simp),
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun gm _ ↦ by
        dsimp only [d2]; rw [ite_eq_left rfl, mul_smul_comm]; congr 1
        exact evPM_mul_tpt_eP1 B s' s g' gm _
    have hd21 : ∑ m : (PMIdx B), d2 (s', g') m.1 * d1 m.1 (s, g) =
        sgn (p1DiagResData R) s' • ∑ gm : B.γ, tpt 1 (B.T.δ g' gm) * d1 (s', gm) (s, g) := by
      rw [(sum_subtype_of_zero (fun m : P1DiagIdx × B.γ ↦ (B.vert m.2) = p1DiagRightV m.1)
        (fun m ↦ d2 (s', g') m * d1 m (s, g))
        fun m hm ↦ by rw [show d1 m (s, g) = 0 from evPM_delta_eq_zero_of_ne B _ _ _ _ (Or.inl hm), mul_zero]).symm,
        Fintype.sum_prod_type, Finset.sum_eq_single s' (fun sm _ hsm ↦
          Finset.sum_eq_zero fun gm _ ↦ by dsimp only [d2]; rw [ite_eq_right hsm.symm, zero_mul]) (by simp),
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun gm _ ↦ by
        dsimp only [d2]; rw [ite_eq_left rfl, smul_mul_assoc]; congr 1
        exact tpt_eP1_mul_evPM B s' s gm g _
    have hd22 : ∑ m : (PMIdx B), d2 (s', g') m.1 * d2 m.1 (s, g) =
        if s' = s then ∑ gm : B.γ, tpt (eP1 (withPin := true) R (p1DiagLeftV s))
          (B.T.δ g' gm * B.T.δ gm g) else 0 := by
      rw [(sum_subtype_of_zero (fun m : P1DiagIdx × B.γ ↦ (B.vert m.2) = p1DiagRightV m.1)
        (fun m ↦ d2 (s', g') m * d2 m (s, g))
        fun m hm ↦ by
          dsimp only [d2]; split_ifs with h1 h2
          · rw [h2] at hm
            rw [B.delta_ne_vert (fun heq ↦ hm (heq.trans hy)), tpt_zero_right, smul_zero, mul_zero]
          · exact mul_zero _
          · exact zero_mul _
          · exact mul_zero _).symm, Fintype.sum_prod_type]
      by_cases hs : s' = s
      · subst hs; rw [ite_eq_left rfl, Finset.sum_eq_single s' (fun sm _ hsm ↦
          Finset.sum_eq_zero fun gm _ ↦ by dsimp only [d2]; rw [ite_eq_right hsm, mul_zero]) (by simp)]
        refine Finset.sum_congr rfl fun gm _ ↦ ?_
        dsimp only [d2]; rw [ite_eq_left rfl, ite_eq_left rfl, sgn, smul_mul_assoc,
          show (((p1DiagResData R).deg s').negOnePow : ℤ) •
              (tpt (eP1 (withPin := true) R (p1DiagLeftV s')) (B.T.δ g' gm) *
                (((p1DiagResData R).deg s').negOnePow : ℤ) •
                  tpt (eP1 (withPin := true) R (p1DiagLeftV s')) (B.T.δ gm g)) =
            (((p1DiagResData R).deg s').negOnePow : ℤ) • (((p1DiagResData R).deg s').negOnePow : ℤ) •
              (tpt (eP1 (withPin := true) R (p1DiagLeftV s')) (B.T.δ g' gm) *
                tpt (eP1 (withPin := true) R (p1DiagLeftV s')) (B.T.δ gm g)) by
            rw [mul_smul_comm],
          dsp_np_sq_smul, tpt_mul_of_left_zero (eP1_mem R _) (B.T.δ_mem _ _)
            (eP1_mem R _) (B.T.δ_mem _ _), eP1_mul_self_true]; simp
      · rw [ite_eq_right hs]; refine Finset.sum_eq_zero fun sm _ ↦ Finset.sum_eq_zero fun gm _ ↦ ?_
        dsimp only [d2]; split_ifs with h1 h2
        · exact absurd (h1.trans h2) hs
        · exact mul_zero _
        · exact zero_mul _
        · exact mul_zero _
    change (∑ m : (PMIdx B), (d1 (s', g') m.1 + d2 (s', g') m.1) * (d1 m.1 (s, g) + d2 m.1 (s, g))) +
      (((p1DiagResData R).deg s' + B.T.deg g').negOnePow : ℤ) •
        (p1AV B.S).d (d1 (s', g') (s, g) + d2 (s', g') (s, g)) = 0
    have hexp : ∑ m : (PMIdx B), (d1 (s', g') m.1 + d2 (s', g') m.1) * (d1 m.1 (s, g) + d2 m.1 (s, g)) =
        (∑ m : (PMIdx B), d1 (s', g') m.1 * d1 m.1 (s, g)) +
        (∑ m : (PMIdx B), d1 (s', g') m.1 * d2 m.1 (s, g)) +
        (∑ m : (PMIdx B), d2 (s', g') m.1 * d1 m.1 (s, g)) +
        (∑ m : (PMIdx B), d2 (s', g') m.1 * d2 m.1 (s, g)) := by
      simp_rw [add_mul, mul_add, Finset.sum_add_distrib]; abel
    rw [hexp, hd11, hd12, hd21, hd22, map_add, smul_add]
    have hmcP := congrArg (evPM B g' g) ((p1DiagResData R).mc s' s)
    rw [map_add, map_sum, map_zsmul, map_zero,
      evPM_d B g' g ((p1DiagResData R).δ_mem s' s)] at hmcP
    have hpart1 : (∑ sm : P1DiagIdx, evPM B g' g ((p1DiagResData R).δ s' sm * (p1DiagResData R).δ sm s)) +
        sgn (p1DiagResData R) s • (∑ gm : B.γ, d1 (s', g') (s, gm) * tpt 1 (B.T.δ gm g)) +
        sgn (p1DiagResData R) s' • (∑ gm : B.γ, tpt 1 (B.T.δ g' gm) * d1 (s', gm) (s, g)) +
        (((p1DiagResData R).deg s' + B.T.deg g').negOnePow : ℤ) • (p1AV B.S).d (d1 (s', g') (s, g)) = 0 := by
      rw [← hmcP]; dsimp only [d1]; simp_rw [sgn, smul_sub, smul_add, dsp_np_add_smul]
      have ha : (((p1DiagResData R).deg s' + ((p1DiagResData R).deg s - (p1DiagResData R).deg s' + 1)).negOnePow : ℤ) =
          -(((p1DiagResData R).deg s).negOnePow : ℤ) := by
        rw [show (p1DiagResData R).deg s' + ((p1DiagResData R).deg s - (p1DiagResData R).deg s' + 1) =
          1 + (p1DiagResData R).deg s by ring, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul,
          Units.val_neg, Units.val_one, neg_one_mul]
      rw [ha, neg_zsmul, sub_neg_eq_add]; abel
    have hpart2 : (if s' = s then ∑ gm : B.γ, tpt (eP1 (withPin := true) R (p1DiagLeftV s))
          (B.T.δ g' gm * B.T.δ gm g) else 0) +
        (((p1DiagResData R).deg s' + B.T.deg g').negOnePow : ℤ) • (p1AV B.S).d (d2 (s', g') (s, g)) = 0 := by
      dsimp only [d2]; split_ifs with hs
      · subst hs; rw [sgn, map_zsmul, dsp_np_add_smul,
          tpt_d_of_left_zero (eP1_mem R _) (eP1_d_true _),
          dsp_np_congr_smul ⟨(p1DiagResData R).deg s', by ring⟩ (b := B.T.deg g'),
          ← tpt_zsmul_right, ← tpt_sum_right, ← tpt_add_right]
        exact (congrArg (tpt (eP1 (withPin := true) R (p1DiagLeftV s'))) (B.T.mc g' g)).trans (tpt_zero_right _)
      · rw [map_zero, smul_zero, add_zero]
    rw [show ∀ a b c d e f : (p1AV B.S).A, a + b + c + d + (e + f) = (a + b + c + e) + (d + f) from
      fun _ _ _ _ _ _ ↦ by abel, hpart1, hpart2, add_zero]

private abbrev pmMod := TwistCol.module (pmData B)
private abbrev regPhiMod := toTensorModule (p1Alg R true) B.S (regular B.φ)
private abbrev bimMod := toTensorModule (p1Alg R true) B.S (TwistEnd.bimodule B.T B.ρ)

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
/-- Right `p1AV B.S`-module map `P_Δ ⊗_A M ⟶ V` from a `ProjBimMap`. -/
private def pmQ1 (P : ProjBimMap B) : pmMod B ⟶ regPhiMod B :=
  let val (x : (PMIdx B)) : (regPhiMod B).M :=
    (regToTensorEquiv B.S).symm (match x.1.1 with
      | .inl v => B.π v x.1.2
      | .inr α => P.α (p1LabelEquivArrow.symm α) x.1.2)
  twistColOfGen (pmData B) val
    (fun x ↦ by
      rcases x with ⟨⟨v | α, g⟩, hx⟩
      · exact show B.π v g ∈ B.S.grading (0 + B.T.deg g) by
          rw [zero_add]; exact B.π_mem v g
      · exact P.α_mem (p1LabelEquivArrow.symm α) g)
    (fun y ↦ by
      have hact : ∀ (F : B.γ → B.S.A) (k : ℤ)
          (hF : ∀ g, F g ∈ B.S.grading (k + B.T.deg g))
          (u : (p1Env R).A) (g' g : B.γ),
          HSMul.hSMul (β := (regPhiMod B).M) (op (evPM B g' g u)) ((regToTensorEquiv B.S).symm (F g')) =
            (regToTensorEquiv B.S).symm
              (projAct B (fun x ↦ if x = g' then F g' else 0) k g u) := fun F k hF u g' g ↦ by
        induction u using Env.induction_pt (p1PinFD R).toDGA with
        | h0 => rw [map_zero, map_zero, map_zero, op_zero]; exact zero_smul _ _
        | hadd u₁ u₂ h₁ h₂ =>
          rw [map_add, MulOpposite.op_add, map_add, map_add, ← h₁, ← h₂]
          exact add_smul _ _ _
        | hpt p q a b ha hb =>
          rw [evPM_pt B g' g ha, op_zsmul,
            show ((_ • _) • _) = _ • (_ • _) from smul_assoc _ _ _,
            regPhi_act_tpt B.φ ha (hF g'),
            show ((p * B.T.deg g').negOnePow : ℤ) • (regToTensorEquiv B.S).symm _ =
              (regToTensorEquiv B.S).symm (((p * B.T.deg g').negOnePow : ℤ) • _) from
                (map_zsmul (regToTensorEquiv B.S).symm _ _).symm,
            dsp_np_add_smul, projAct_pt B _ k g ha,
            Finset.sum_eq_single g' (fun x _ hx ↦ by rw [ite_eq_right hx, zero_mul]) (by simp),
            ite_eq_left rfl, mul_assoc]
          congr 1; exact dsp_np_congr_smul ⟨p * B.T.deg g', by ring⟩ _
      have hact_sum : ∀ (F : B.γ → B.S.A) (k : ℤ) (r : Fin 8)
          (hF : ∀ g, F g ∈ B.S.grading (k + B.T.deg g))
          (hFv : ∀ g, (B.vert g) ≠ r → F g = 0) (u : (p1Env R).A) (g : B.γ),
          ∑ g' : B.γ, HSMul.hSMul (β := (regPhiMod B).M) (op (evPM B g' g u)) ((regToTensorEquiv B.S).symm (F g')) =
            (regToTensorEquiv B.S).symm (projAct B F k g u) := fun F k r hF hFv u g ↦ by
        simp_rw [hact F k hF u _ g]
        rw [← map_sum (regToTensorEquiv B.S).symm]; congr 1
        induction u using Env.induction_pt (p1PinFD R).toDGA with
        | h0 => simp [map_zero]
        | hadd u₁ u₂ h₁ h₂ => simp only [map_add, Finset.sum_add_distrib, h₁, h₂]
        | hpt p q a b ha hb =>
          simp_rw [projAct_pt B _ k g ha, ← Finset.smul_sum, ← Finset.mul_sum]
          refine congrArg (fun z ↦ ((p * k).negOnePow : ℤ) • (B.img a * z)) ?_
          refine Finset.sum_congr rfl fun g' _ ↦ ?_
          rw [Finset.sum_eq_single g' (fun x _ hx ↦ by rw [ite_eq_right hx, zero_mul]) (by simp), ite_eq_left rfl]
      rcases y with ⟨⟨v | α, g⟩, hy⟩
      · change (regToTensorEquiv B.S).symm (B.S.d (B.π v g)) = _
        rw [B.π_chain v g,
          sum_subtype_of_zero (fun g' : B.γ ↦ (B.vert g') = v)
            (fun g' ↦ B.π v g' * B.T.δ g' g) (fun g' hg' ↦ by
            rw [B.π_eq_zero hg', zero_mul])]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x : (PMIdx B) ↦ x.1.1 = .inl v))
          (fun x _ hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            change ((op (evPM _ _ _ 0 + if x.1.1 = .inl v then _ else 0)) • _) = 0
            rw [map_zero, ite_eq_right hx, add_zero, op_zero, zero_smul])]
        rw [map_sum (regToTensorEquiv B.S).symm]
        refine Finset.sum_bij (fun g' _ ↦ ⟨(.inl v, g'.1), g'.2⟩)
          (fun g' _ ↦ by simp) (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun p : (PMIdx B) ↦ p.1.2) h))
          (fun ⟨⟨s, g'⟩, hg'⟩ hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            subst hx; exact ⟨⟨g', hg'⟩, Finset.mem_univ _, rfl⟩)
          (fun g' _ ↦ ?_)
        change _ = ((op (evPM _ _ _ 0 +
          if (.inl v : P1DiagIdx) = .inl v then sgn (p1DiagResData R) (.inl v) •
            tpt (eP1 (withPin := true) R v) (B.T.δ g'.1 g) else 0)) • _)
        rw [map_zero, zero_add, ite_eq_left rfl, show sgn (p1DiagResData R) (.inl v) = 1 from rfl, one_zsmul,
          regPhi_act_tpt B.φ (eP1_mem R v) (B.π_mem v g'.1)]
        simp [B.π_left]
      · obtain ⟨l, rfl⟩ := p1LabelEquivArrow.surjective α
        change (regToTensorEquiv B.S).symm (B.S.d (P.α (p1LabelEquivArrow.symm (p1LabelEquivArrow l)) g)) = _
        rw [Equiv.symm_apply_apply]
        have hsplit : ∑ x : (PMIdx B), ((op ((pmData B).δ x ⟨(.inr (p1LabelEquivArrow l), g), hy⟩)) • (val x)) =
            (∑ x : (PMIdx B), ((op (evPM B x.1.2 g ((p1DiagResData R).δ x.1.1 (.inr (p1LabelEquivArrow l))))) • (val x))) +
            (show (regPhiMod B).M from (regToTensorEquiv B.S).symm (((l.deg - 1).negOnePow : ℤ) • ∑ g' : B.γ, P.α l g' * B.T.δ g' g)) := by
          simp_rw [show ∀ x : (PMIdx B), (pmData B).δ x ⟨(.inr (p1LabelEquivArrow l), g), hy⟩ =
              evPM B x.1.2 g ((p1DiagResData R).δ x.1.1 (.inr (p1LabelEquivArrow l))) +
              if x.1.1 = .inr (p1LabelEquivArrow l) then sgn (p1DiagResData R) (.inr (p1LabelEquivArrow l)) •
                tpt (eP1 (withPin := true) R l.tgt) (B.T.δ x.1.2 g) else 0 from fun _ ↦ rfl,
            op_add, add_smul, Finset.sum_add_distrib]
          congr 1
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x : (PMIdx B) ↦ x.1.1 = .inr (p1LabelEquivArrow l)))
            (fun x _ hx ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              rw [ite_eq_right hx, op_zero]; exact zero_rsmul (regPhiMod B) _),
            sum_subtype_of_zero (fun g' : B.γ ↦ (B.vert g') = l.src) _ (fun g' hg' ↦ by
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
                show HSMul.hSMul (β := (regPhiMod B).M)
                    ((sgn (p1DiagResData R) (.inr (p1LabelEquivArrow l)) : ℤ) • op (tpt (eP1 (withPin := true) R l.tgt) (B.T.δ g' g)))
                    ((regToTensorEquiv B.S).symm (P.α l g')) =
                  (sgn (p1DiagResData R) (.inr (p1LabelEquivArrow l)) : ℤ) •
                    HSMul.hSMul (β := (regPhiMod B).M) (op (tpt (eP1 (withPin := true) R l.tgt) (B.T.δ g' g)))
                      ((regToTensorEquiv B.S).symm (P.α l g')) from smul_assoc _ _ _,
                regPhi_act_tpt B.φ (eP1_mem R l.tgt) (P.α_mem l g'),
                show (sgn (p1DiagResData R) (.inr (p1LabelEquivArrow l)) : ℤ) • (regToTensorEquiv B.S).symm _ =
                  (regToTensorEquiv B.S).symm ((sgn (p1DiagResData R) (.inr (p1LabelEquivArrow l)) : ℤ) • _) from
                    (map_zsmul (regToTensorEquiv B.S).symm _ _).symm]
              congr 1; rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
              exact congrArg (fun z : B.S.A ↦ ((l.deg - 1).negOnePow : ℤ) • (z * B.T.δ g' g)) (P.α_left l g'))
        have hsum1 : ∑ x : (PMIdx B), ((op (evPM B x.1.2 g ((p1DiagResData R).δ x.1.1 (.inr (p1LabelEquivArrow l))))) • (val x)) =
            (regToTensorEquiv B.S).symm (
              (∑ g' : B.γ, B.π l.tgt g' *
                TwistEnd.val B.T (B.ρ.toAlgebraHom (p1ArrowElem R l)) g' g) -
              B.img (p1ArrowElem R l) * B.π l.src g -
              projFox B P.α ((p1Alg R true).d (p1ArrowElem R l)) g) := by
          let F (s : P1DiagIdx) (g' : B.γ) : B.S.A := match s with
            | .inl v => B.π v g'
            | .inr β => P.α (p1LabelEquivArrow.symm β) g'
          rw [(sum_subtype_of_zero (fun p : P1DiagIdx × B.γ ↦ (B.vert p.2) = p1DiagRightV p.1)
            (fun p ↦ HSMul.hSMul (β := (regPhiMod B).M) (op (evPM B p.2 g ((p1DiagResData R).δ p.1 (.inr (p1LabelEquivArrow l))))) ((regToTensorEquiv B.S).symm (F p.1 p.2)))
            (fun p hp ↦ by
              rw [evPM_delta_eq_zero_of_ne B _ _ _ _ (Or.inl hp), op_zero]; exact zero_smul _ _)).symm,
            Fintype.sum_prod_type, Fintype.sum_sum_type]
          have hL : ∀ v : Fin 8, ∑ g' : B.γ, HSMul.hSMul (β := (regPhiMod B).M) (op (evPM B g' g ((p1DiagResData R).δ (.inl v) (.inr (p1LabelEquivArrow l))))) ((regToTensorEquiv B.S).symm (B.π v g')) =
              (regToTensorEquiv B.S).symm
                (projAct B (B.π v) 0 g
                  ((p1DiagResData R).δ (.inl v) (.inr (p1LabelEquivArrow l)))) := fun v ↦
            hact_sum _ 0 v (fun g' ↦ by simpa using B.π_mem v g')
              (fun g' hg' ↦ B.π_eq_zero hg') _ g
          have hR : ∀ β : Crossing.P1Arrow, ∑ g' : B.γ, HSMul.hSMul (β := (regPhiMod B).M) (op (evPM B g' g ((p1DiagResData R).δ (.inr β) (.inr (p1LabelEquivArrow l))))) ((regToTensorEquiv B.S).symm (P.α (p1LabelEquivArrow.symm β) g')) =
              (regToTensorEquiv B.S).symm
                (projAct B (P.α (p1LabelEquivArrow.symm β)) ((p1LabelEquivArrow.symm β).deg - 1) g
                  ((p1DiagResData R).δ (.inr β) (.inr (p1LabelEquivArrow l)))) := fun β ↦
            hact_sum _ _ _ (P.α_mem _) (P.α_vert _) _ g
          simp_rw [F, hL, hR]
          rw [← map_sum (regToTensorEquiv B.S).symm, ← map_sum (regToTensorEquiv B.S).symm,
            ← map_add (regToTensorEquiv B.S).symm]; congr 1
          have hv_sum : ∑ v : Fin 8, projAct B (B.π v) 0 g
              ((p1DiagResData R).δ (.inl v) (.inr (p1LabelEquivArrow l))) =
              (∑ g' : B.γ, B.π l.tgt g' *
                TwistEnd.val B.T (B.ρ.toAlgebraHom (p1ArrowElem R l)) g' g) -
              B.img (p1ArrowElem R l) * B.π l.src g := by
            simp_rw [show ∀ v : Fin 8, (p1DiagResData R).δ (.inl v) (.inr (p1LabelEquivArrow l)) =
                (if v = l.tgt then Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R v) (p1ArrowElem R l) else 0) -
                (if v = l.src then Env.pt (p1PinFD R).toDGA (p1ArrowElem R l) (eP1 (withPin := true) R v) else 0) from
                fun _ ↦ rfl, map_sub, Finset.sum_sub_distrib]
            congr 1
            · rw [Finset.sum_eq_single l.tgt (fun v _ hv' ↦ by rw [ite_eq_right hv', map_zero]) (by simp),
                ite_eq_left rfl, projAct_pt_zero B _ 0 g (eP1_mem R l.tgt), Finset.mul_sum]
              exact Finset.sum_congr rfl fun g' _ ↦ by rw [← mul_assoc, B.π_left]
            · rw [Finset.sum_eq_single l.src (fun v _ hv' ↦ by rw [ite_eq_right hv', map_zero]) (by simp),
                ite_eq_left rfl, projAct_pt B _ 0 g (p1ArrowElem_mem l), mul_zero,
                Int.negOnePow_zero, Units.val_one, one_zsmul,
                Finset.sum_eq_single g (fun g' _ hg' ↦ by
                  rw [B.hρ l.src g' g, ite_eq_right (fun h ↦ hg' h.1), mul_zero]) (by simp),
                B.hρ l.src g g, ite_eq_left ⟨rfl, hy⟩, B.π_right]
          rw [hv_sum]
          refine (show ∀ a b c : B.S.A, b = -c → a + b = a - c from fun _ _ _ h ↦ by rw [h, sub_eq_add_neg]) _ _ _ ?_
          unfold projFox; rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun β _ ↦ by
            change projAct B _ _ g (-_) = _; exact map_neg _ _
        rw [hsplit, hsum1, ← map_add (regToTensorEquiv B.S).symm]; congr 1
        exact eq_add_of_sub_eq (P.α_d l g hy))

private lemma bim_act_tpt {p m : ℤ} {r : (p1Alg R true).A} {x : B.S.A}
    {y : (bimMod B).M}
    (hr : r ∈ (p1Alg R true).grading p) (hy : y ∈ (TwistCol.module B.T).grading m) :
    ((op (tpt r x)) • y) =
      ((p * m).negOnePow : ℤ) • ((op x) • (TwistEnd.mulVec B.T (B.ρ.toAlgebraHom r) y)) := by
  have hsplit : tpt r x =
      (tensorInclLeft (oppAlgebra (p1Alg R true)) B.S).toAlgebraHom (Env.lo (p1Alg R true) r) *
        (tensorInclRight (oppAlgebra (p1Alg R true)) B.S).toAlgebraHom x := by
    have hl1 : (tensorInclLeft (oppAlgebra (p1Alg R true)) B.S).toAlgebraHom (Env.lo (p1Alg R true) r) =
        GradedTensorProduct.includeLeft (oppAlgebra (p1Alg R true)).grading B.S.grading (Env.lo (p1Alg R true) r) := rfl
    have hr1 : (tensorInclRight (oppAlgebra (p1Alg R true)) B.S).toAlgebraHom x =
        GradedTensorProduct.includeRight (oppAlgebra (p1Alg R true)).grading B.S.grading x := rfl
    rw [hl1, hr1, GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
    exact ((GradedTensorProduct.tmul_zero_coe_mul_coe_tmul (oppAlgebra (p1Alg R true)).grading B.S.grading
      (Env.lo (p1Alg R true) r) ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ x).trans
      (by rw [mul_one, one_mul]; exact (tpt_def r x).symm)).symm
  rw [hsplit, MulOpposite.op_mul, mul_smul]
  have hL : ((op ((tensorInclLeft (oppAlgebra (p1Alg R true)) B.S).toAlgebraHom (Env.lo (p1Alg R true) r))) • y) =
      ((p * m).negOnePow : ℤ) • TwistEnd.mulVec B.T (B.ρ.toAlgebraHom r) y := by
    have hp := p1EnvAct_pt B.φ B.T B.ρ hr (SetLike.one_mem_graded _) hy
    rw [p1EnvAct, p1EnvPush_pt] at hp
    have h1 : B.φ.toAlgebraHom (1 : (p1Alg R true).A) = (1 : B.S.A) := B.φ.toAlgebraHom.map_one'
    rw [h1] at hp
    exact (show HSMul.hSMul (β := (bimMod B).M) (op ((tensorInclLeft (oppAlgebra (p1Alg R true)) B.S).toAlgebraHom (Env.lo (p1Alg R true) r))) y =
      ((p * m).negOnePow : ℤ) • TwistEnd.mulVec B.T (B.ρ.toAlgebraHom r) y by
      rw [show (tensorInclLeft (oppAlgebra (p1Alg R true)) B.S).toAlgebraHom (Env.lo (p1Alg R true) r) = tpt r 1 from
        (GradedTensorProduct.includeLeft_apply _ _ _).trans (tpt_def r 1).symm]
      exact hp.trans (by rw [op_one]; exact congrArg _ ((TwistCol.module B.T).rmodule.one_smul _)))
  rw [hL]
  change tensorActionApply (p1Alg R true) B.S _
    (GradedTensorProduct.includeRight (oppAlgebra (p1Alg R true)).grading B.S.grading x) _ = _
  rw [tensorActionApply_includeRight]
  exact smul_comm _ _ _

/-- Canonical augmentation `q₂ : P_Δ ⊗_A M ⟶ M`. -/
private def pmQ2 : pmMod B ⟶ bimMod B :=
  let val (x : (PMIdx B)) : (bimMod B).M := match x.1.1 with
    | .inl _ => TwistCol.gen B.T x.1.2
    | .inr _ => 0
  have hgen_ent : ∀ (gm g' : B.γ) (r : (p1Alg R true).A) {p : ℤ} (hr : r ∈ (p1Alg R true).grading p)
      (x : B.S.A),
      TwistCol.ent B.T
        (HSMul.hSMul (β := (bimMod B).M) (op (tpt r x)) (TwistCol.gen B.T gm)) g' =
      ((p * B.T.deg gm).negOnePow : ℤ) •
        (TwistEnd.val B.T (B.ρ.toAlgebraHom r) g' gm * x) :=
    fun gm g' r {p} hr x ↦ by
      rw [bim_act_tpt B hr (tc_gen_mem B.T gm)]
      change ((p * B.T.deg gm).negOnePow : ℤ) •
        TwistCol.ent B.T (op x • TwistEnd.mulVec B.T (B.ρ.toAlgebraHom r) (TwistCol.gen B.T gm)) g' = _
      rw [TwistCol.ent_smul, TwistEnd.mulVec_gen]
  twistColOfGen (pmData B) val
    (fun x ↦ by
      rcases x with ⟨⟨v | α, g⟩, hx⟩
      · exact show TwistCol.gen B.T g ∈ (TwistCol.module B.T).grading (0 + B.T.deg g) by
          rw [zero_add]; exact tc_gen_mem B.T g
      · exact Submodule.zero_mem _)
    (fun y ↦ by
      rcases y with ⟨⟨v | α, g⟩, hy⟩
      · refine ent_ext _ (funext fun g' ↦ ?_)
        change TwistCol.ent B.T ((TwistCol.module B.T).d (TwistCol.gen B.T g)) g' = _
        rw [ent_d, Finset.sum_eq_single g (fun i _ hi ↦ by
              rw [TwistCol.ent_gen, Pi.single_eq_of_ne hi, mul_zero]) (by simp),
          TwistCol.ent_gen, Pi.single_eq_same, B.T.δ_right]
        have hd0 : B.S.d ((Pi.single g (B.T.f g) : B.γ → B.S.A) g') = 0 := by
          by_cases h : g' = g
          · subst h; rw [Pi.single_eq_same]; exact B.T.f_d g'
          · rw [Pi.single_eq_of_ne h, map_zero]
        rw [hd0, smul_zero, add_zero, ← Finset.sum_subset
          (Finset.subset_univ (Finset.univ.filter fun x : (PMIdx B) ↦ x.1.1 = .inl v))
          (fun x _ hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases x with ⟨⟨w | β, gm⟩, hgm⟩
            · change ((op (evPM _ _ _ 0 + if (.inl w : P1DiagIdx) = .inl v then _ else 0)) • _) = 0
              rw [map_zero, ite_eq_right hx, add_zero, op_zero, zero_smul]
            · exact smul_zero _)]
        symm
        change TwistCol.ent B.T (∑ x ∈ _, _) g' = _
        rw [TwistCol.ent_sum, Finset.sum_apply]
        by_cases hg' : (B.vert g') = v
        · rw [Finset.sum_eq_single ⟨(.inl v, g'), hg'⟩ (fun ⟨⟨s, gm⟩, hgm⟩ hx hne ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; subst hx
                change TwistCol.ent B.T (HSMul.hSMul (β := (bimMod B).M) (op (evPM _ _ _ 0 + if (.inl v : P1DiagIdx) = .inl v then
                    sgn (p1DiagResData R) (.inl v) • tpt (eP1 (withPin := true) R v) (B.T.δ gm g) else 0)) (TwistCol.gen B.T gm)) g' = 0
                rw [map_zero, zero_add, ite_eq_left rfl, show sgn (p1DiagResData R) (.inl v) = 1 from rfl,
                  one_zsmul, hgen_ent gm g' _ (eP1_mem R v), B.hρ v g' gm,
                  ite_eq_right (fun hc ↦ hne (Subtype.ext (Prod.ext rfl hc.1.symm)))]; simp)
              (by simp)]
          change TwistCol.ent B.T (HSMul.hSMul (β := (bimMod B).M) (op (evPM _ _ _ 0 + if (.inl v : P1DiagIdx) = .inl v then
              sgn (p1DiagResData R) (.inl v) • tpt (eP1 (withPin := true) R v) (B.T.δ g' g) else 0)) (TwistCol.gen B.T g')) g' = _
          rw [map_zero, zero_add, ite_eq_left rfl, show sgn (p1DiagResData R) (.inl v) = 1 from rfl,
            one_zsmul, hgen_ent g' g' _ (eP1_mem R v), B.hρ v g' g',
            ite_eq_left ⟨rfl, hg'⟩, B.T.δ_left]; simp
        · rw [B.delta_ne_vert (fun heq ↦ hg' (heq.trans hy))]
          refine Finset.sum_eq_zero fun ⟨⟨s, gm⟩, hgm⟩ hx ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; subst hx
          change TwistCol.ent B.T (HSMul.hSMul (β := (bimMod B).M) (op (evPM _ _ _ 0 + if (.inl v : P1DiagIdx) = .inl v then
              sgn (p1DiagResData R) (.inl v) • tpt (eP1 (withPin := true) R v) (B.T.δ gm g) else 0)) (TwistCol.gen B.T gm)) g' = 0
          rw [map_zero, zero_add, ite_eq_left rfl, show sgn (p1DiagResData R) (.inl v) = 1 from rfl,
            one_zsmul, hgen_ent gm g' _ (eP1_mem R v), B.hρ v g' gm,
            ite_eq_right (fun hc ↦ hg' hc.2)]; simp
      · obtain ⟨l, rfl⟩ := p1LabelEquivArrow.surjective α
        refine ent_ext _ (funext fun g' ↦ ?_)
        change TwistCol.ent B.T ((bimMod B).d 0) g' = _
        rw [map_zero]
        symm
        change TwistCol.ent B.T (∑ x : (PMIdx B), _) g' = _
        rw [TwistCol.ent_sum, Finset.sum_apply, ← Finset.sum_subset
          (Finset.subset_univ (Finset.univ.filter fun x : (PMIdx B) ↦ x.1.1.isLeft))
          (fun ⟨⟨s, gm⟩, _⟩ _ hx ↦ by
            cases s with
            | inl _ => simp at hx
            | inr _ =>
              change TwistCol.ent B.T (HSMul.hSMul (β := (bimMod B).M) _ 0) g' = 0
              rw [smul_zero]; rfl)]
        have hsub : ∀ v : Fin 8, ∀ gm : B.γ, ((B.vert gm) = v) →
            TwistCol.ent B.T (HSMul.hSMul (β := (bimMod B).M) (op (evPM B gm g ((p1DiagResData R).δ (.inl v) (.inr (p1LabelEquivArrow l))) + 0)) (TwistCol.gen B.T gm)) g' =
            (if v = l.tgt ∧ g' = gm ∧ (B.vert g') = l.tgt then
              TwistEnd.val B.T (B.ρ.toAlgebraHom (p1ArrowElem R l)) gm g else 0) -
            (if v = l.src ∧ gm = g then
              TwistEnd.val B.T (B.ρ.toAlgebraHom (p1ArrowElem R l)) g' g else 0) :=
          fun v gm hgm ↦ by
            rw [add_zero, show (p1DiagResData R).δ (.inl v) (.inr (p1LabelEquivArrow l)) =
              (if v = l.tgt then Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R v) (p1ArrowElem R l) else 0) -
              (if v = l.src then Env.pt (p1PinFD R).toDGA (p1ArrowElem R l) (eP1 (withPin := true) R v) else 0) from rfl,
              map_sub, op_sub,
              show ((_ - _) • _) = _ - _ from sub_smul _ _ _,
              tc_ent_sub, Pi.sub_apply]
            congr 1
            · by_cases hvt : v = l.tgt
              · subst hvt; rw [ite_eq_left rfl, evPM_pt_zero B gm g (eP1_mem R _),
                  hgen_ent gm g' _ (eP1_mem R _), zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul,
                  B.hρ]
                by_cases h1 : g' = gm ∧ (B.vert g') = l.tgt
                · rcases h1 with ⟨rfl, hg'⟩; rw [ite_eq_left ⟨rfl, hg'⟩, ite_eq_left ⟨rfl, rfl, hg'⟩]
                  exact (B.ρ.toAlgebraHom (p1ArrowElem R l) |>.cut g' g).1
                · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 h.2), zero_mul]
              · rw [ite_eq_right hvt, map_zero, op_zero, zero_smul,
                  ite_eq_right (fun h ↦ hvt h.1)]; rfl
            · by_cases hvs : v = l.src
              · subst hvs; rw [ite_eq_left rfl, evPM_pt B gm g (p1ArrowElem_mem l),
                  B.hρ]
                by_cases heq : gm = g
                · subst heq; rw [ite_eq_left ⟨rfl, hy⟩, ite_eq_left ⟨rfl, rfl⟩, op_zsmul, smul_assoc,
                    TwistCol.ent_zsmul, Pi.smul_apply, hgen_ent gm g' _ (p1ArrowElem_mem l),
                    dsp_np_sq_smul]
                  exact (B.ρ.toAlgebraHom (p1ArrowElem R l) |>.cut g' gm).2
                · rw [ite_eq_right (fun h ↦ heq h.1), tpt_zero_right, smul_zero, op_zero,
                    zero_smul, ite_eq_right (fun h ↦ heq h.2)]; rfl
              · rw [ite_eq_right hvs, map_zero, op_zero, zero_smul,
                  ite_eq_right (fun h ↦ hvs h.1)]; rfl
        have hrw : ∑ x ∈ Finset.univ.filter (fun x : (PMIdx B) ↦ x.1.1.isLeft),
            TwistCol.ent B.T (((op ((pmData B).δ x ⟨(.inr (p1LabelEquivArrow l), g), hy⟩)) • (val x))) g' =
            ∑ gm : B.γ, ((if (B.vert gm) = l.tgt ∧ g' = gm ∧ (B.vert g') = l.tgt then
              TwistEnd.val B.T (B.ρ.toAlgebraHom (p1ArrowElem R l)) gm g else 0) -
            (if (B.vert gm) = l.src ∧ gm = g then
              TwistEnd.val B.T (B.ρ.toAlgebraHom (p1ArrowElem R l)) g' g else 0)) := by
          refine Finset.sum_bij (fun x _ ↦ x.1.2) (fun _ _ ↦ Finset.mem_univ _)
            (fun ⟨⟨s₁, g₁⟩, hg₁⟩ h₁ ⟨⟨s₂, g₂⟩, hg₂⟩ h₂ heq ↦ by
              cases s₁ with
              | inr _ => simp at h₁
              | inl v₁ => cases s₂ with
                | inr _ => simp at h₂
                | inl v₂ => dsimp only at heq; subst heq; change (B.vert g₁) = v₁ at hg₁; change (B.vert g₁) = v₂ at hg₂
                            cases hg₁; cases hg₂; rfl)
            (fun gm _ ↦ ⟨⟨(.inl (B.vert gm), gm), rfl⟩, by simp, rfl⟩)
            (fun ⟨⟨s, gm⟩, hgm⟩ hx ↦ by
              cases s with
              | inr _ => simp at hx
              | inl v =>
                change (B.vert gm) = v at hgm; subst hgm
                exact hsub (B.vert gm) gm rfl)
        rw [hrw, Finset.sum_sub_distrib,
          Finset.sum_eq_single g' (fun gm _ hgm ↦ by rw [ite_eq_right (fun h ↦ hgm h.2.1.symm)]) (by simp),
          Finset.sum_eq_single g (fun gm _ hgm ↦ by rw [ite_eq_right (fun h ↦ hgm h.2)]) (by simp)]
        rw [ite_eq_left (show (B.vert g) = l.src ∧ g = g from ⟨hy, rfl⟩)]
        by_cases hgt : (B.vert g') = l.tgt
        · rw [ite_eq_left ⟨hgt, rfl, hgt⟩, sub_self]; rfl
        · rw [ite_eq_right (fun h ↦ hgt h.1), zero_sub]
          change -_ = (0 : B.S.A)
          rw [neg_eq_zero]
          have hc := congrArg (fun M : TwistEnd.Mat B.T ↦ TwistEnd.val B.T M g' g)
            (show B.ρ.toAlgebraHom (eP1 (withPin := true) R l.tgt) *
                B.ρ.toAlgebraHom (p1ArrowElem R l) =
                B.ρ.toAlgebraHom (p1ArrowElem R l) by rw [← map_mul, p1ArrowElem_left])
          rw [← hc]
          change ∑ gm : B.γ, TwistEnd.val B.T (B.ρ.toAlgebraHom (eP1 (withPin := true) R l.tgt)) g' gm *
            TwistEnd.val B.T (B.ρ.toAlgebraHom (p1ArrowElem R l)) gm g = 0
          exact Finset.sum_eq_zero fun gm _ ↦ by
            rw [B.hρ l.tgt g' gm, ite_eq_right (fun h ↦ hgt h.2), zero_mul])

/-- Right `V`-linear section `sec : M ⟶ P_Δ ⊗_A M` sending `m ↦ (inl v, g ↦ tpt e_v (ent m g))`. -/
private def pmSecFun (m : (TwistCol.module B.T).M) : (pmMod B).M :=
  (⟨fun x ↦ match x.1.1 with
      | .inl v => tpt (eP1 (withPin := true) R v) (TwistCol.ent B.T m x.1.2)
      | .inr _ => 0,
    fun x ↦ by
      rcases x with ⟨⟨v | α, g⟩, hx⟩
      · change tpt (eP1 (withPin := true) R v) (B.T.f g) * _ = _
        rw [tpt_mul_of_zero (eP1_mem R v) (B.T.f_mem g), eP1_mul_self_true,
          TwistCol.f_ent]
      · exact mul_zero _⟩ : TwistCol.sub (pmData B))

private lemma pmSec_mem {m : ℤ} {x : (TwistCol.module B.T).M}
    (hx : x ∈ (TwistCol.module B.T).grading m) :
    pmSecFun B x ∈ (pmMod B).grading m := by
  rintro ⟨⟨v | α, g⟩, hg⟩
  · exact show tpt (eP1 (withPin := true) R v) (TwistCol.ent B.T x g) ∈
      (p1AV B.S).grading (m - (0 + B.T.deg g)) by
      rw [zero_add]; have h := tpt_mem (R := R) (eP1_mem R v) (hx g); rwa [zero_add] at h
  · exact Submodule.zero_mem _

private lemma pmSec_d (x : (TwistCol.module B.T).M) :
    (pmMod B).d (pmSecFun B x) = pmSecFun B ((TwistCol.module B.T).d x) := by
  refine ent_ext _ (funext (by
    rintro ⟨⟨v | α, g⟩, hg⟩
    · rw [ent_d, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y : (PMIdx B) ↦ y.1.1 = .inl v))
        (by
          rintro ⟨⟨w | β, gm⟩, _⟩ _ hy
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            change (evPM _ _ _ 0 + if (.inl v : P1DiagIdx) = .inl w then _ else 0) * _ = 0
            rw [map_zero, ite_eq_right (Ne.symm hy), add_zero, zero_mul]
          · exact mul_zero _)]
      change (∑ y ∈ _, _) + sgn (pmData B) ⟨(.inl v, g), hg⟩ •
        (p1AV B.S).d (tpt (eP1 (withPin := true) R v) (TwistCol.ent B.T x g)) =
        tpt (eP1 (withPin := true) R v) (TwistCol.ent B.T ((TwistCol.module B.T).d x) g)
      rw [tpt_d_of_left_zero (eP1_mem R v) (eP1_d_true v), TwistCol.ent_d, tpt_add_right,
        tpt_sum_right, tpt_zsmul_right,
        sum_subtype_of_zero (fun gm : B.γ ↦ (B.vert gm) = v)
          (fun gm ↦ tpt (eP1 (withPin := true) R v) (B.T.δ g gm * TwistCol.ent B.T x gm)) (fun gm hgm ↦ by
          rw [B.delta_ne_vert (fun heq ↦ hgm (heq.symm.trans hg)), zero_mul, tpt_zero_right])]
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
            change (evPM _ _ _ 0 + if (.inl v : P1DiagIdx) = .inl v then
              sgn (p1DiagResData R) (.inl v) • tpt (eP1 (withPin := true) R v) (B.T.δ g gm) else 0) *
              tpt (eP1 (withPin := true) R v) (TwistCol.ent B.T x gm) = _
            rw [map_zero, zero_add, ite_eq_left rfl, show sgn (p1DiagResData R) (.inl v) = 1 from rfl, one_zsmul]
            induction (TwistCol.ent B.T x gm) using DirectSum.Decomposition.inductionOn B.S.grading with
            | zero => simp [tpt_zero_right]
            | add a b ha hb => simp only [tpt_add_right, mul_add, ha, hb]
            | @homogeneous q a =>
              rw [tpt_mul_of_left_zero (eP1_mem R v) (B.T.δ_mem g gm) (eP1_mem R v) a.2,
                eP1_mul_self_true]; simp)
      · congr 1; simp [sgn, pmData, p1DiagResData, quiverDiagData]
    · rw [ent_d, Finset.sum_eq_zero (by
          rintro ⟨⟨w | β, gm⟩, _⟩ _
          · change (evPM _ _ _ 0 + if (.inr α : P1DiagIdx) = .inl w then _ else 0) * _ = 0
            rw [map_zero, zero_add, ite_eq_right (by intro h; cases h), zero_mul]
          · exact mul_zero _)]
      change 0 + _ • (p1AV B.S).d 0 = 0; simp))

private lemma pmQ2_sec (x : (TwistCol.module B.T).M) :
    (pmQ2 B).toFun (pmSecFun B x) = x := by
  refine ent_ext _ (funext fun g ↦ ?_)
  change TwistCol.ent B.T (∑ y : (PMIdx B), _) g = _
  rw [TwistCol.ent_sum, Finset.sum_apply, Finset.sum_eq_single ⟨(.inl (B.vert g), g), rfl⟩
    (by
      rintro ⟨⟨w | β, gm⟩, hgm⟩ _ hne
      · change TwistCol.ent B.T (HSMul.hSMul (β := (bimMod B).M)
          (op (tpt (eP1 (withPin := true) R w) (TwistCol.ent B.T x gm)))
          (TwistCol.gen B.T gm)) g = 0
        rw [bim_act_tpt B (eP1_mem R w) (tc_gen_mem B.T gm)]
        change ((0 * B.T.deg gm).negOnePow : ℤ) •
          TwistCol.ent B.T (op _ • TwistEnd.mulVec B.T (B.ρ.toAlgebraHom (eP1 (withPin := true) R w)) (TwistCol.gen B.T gm)) g = 0
        rw [TwistCol.ent_smul, TwistEnd.mulVec_gen, B.hρ w g gm,
          ite_eq_right (fun hc ↦ hne (Subtype.ext (by rcases hc with ⟨rfl, rfl⟩; rfl)))]; simp
      · exact (by
          change TwistCol.ent B.T (HSMul.hSMul (β := (bimMod B).M) _ 0) g = 0
          rw [smul_zero]; rfl))
    (by simp)]
  change TwistCol.ent B.T (HSMul.hSMul (β := (bimMod B).M)
    (op (tpt (eP1 (withPin := true) R (B.vert g)) (TwistCol.ent B.T x g)))
    (TwistCol.gen B.T g)) g = _
  rw [bim_act_tpt B (eP1_mem R (B.vert g)) (tc_gen_mem B.T g),
    zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
  change TwistCol.ent B.T (op _ • TwistEnd.mulVec B.T (B.ρ.toAlgebraHom (eP1 (withPin := true) R (B.vert g))) (TwistCol.gen B.T g)) g = _
  rw [TwistCol.ent_smul, TwistEnd.mulVec_gen, B.hρ (B.vert g) g g,
    ite_eq_left ⟨rfl, rfl⟩, TwistCol.f_ent]

private lemma pmQ1_sec (P : ProjBimMap B) (x : (TwistCol.module B.T).M) :
    (pmQ1 B P).toFun (pmSecFun B x) =
      (regToTensorEquiv B.S).symm (∑ g : B.γ, B.π (B.vert g) g * TwistCol.ent B.T x g) := by
  change ∑ y : (PMIdx B), _ = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y : (PMIdx B) ↦ y.1.1.isLeft))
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
        | inl v₂ => dsimp only at heq; subst heq; change (B.vert g₁) = v₁ at hg₁; change (B.vert g₁) = v₂ at hg₂
                    cases hg₁; cases hg₂; rfl)
    (fun gm _ ↦ ⟨⟨(.inl (B.vert gm), gm), rfl⟩, by simp, rfl⟩)
    (fun ⟨⟨s, gm⟩, hgm⟩ hy ↦ by
      cases s with
      | inr _ => simp at hy
      | inl v =>
        change (B.vert gm) = v at hgm; subst hgm
        change HSMul.hSMul (β := (regPhiMod B).M) (op (tpt (eP1 (withPin := true) R (B.vert gm)) (TwistCol.ent B.T x gm))) ((regToTensorEquiv B.S).symm (B.π (B.vert gm) gm)) = _
        rw [regPhi_act_tpt B.φ (eP1_mem R (B.vert gm)) (B.π_mem (B.vert gm) gm)]
        simp [B.π_left])

set_option maxHeartbeats 800000 in
/-- Fox homotopy `E.A →ₗ[R] E.A` sending `tpt r v` (`r ∈ A^p`) to `(-1)^(p * deg g) • evPM g' g (foxDeriv β r) * tpt 1 v`. -/
private def foxPM (β : Crossing.P1Arrow) (g' g : B.γ) : (p1AV B.S).A →ₗ[R] (p1AV B.S).A :=
  liftAV
    { toFun := fun r ↦
        { toFun := fun v ↦
            evPM B g' g
              (letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
               letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
               foxDeriv (p1Data R true).toQuiverDGData β (Env.tw (p1PinFD R).toDGA (B.T.deg g) r)) *
            tpt 1 v
          map_add' := fun v₁ v₂ ↦ by rw [tpt_add_right, mul_add]
          map_smul' := fun c v ↦ by rw [tpt_smul_right, mul_smul_comm]; rfl }
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun v ↦ by
        change evPM B g' g _ * _ = evPM B g' g _ * _ + evPM B g' g _ * _
        simp only [map_add, add_mul]
      map_smul' := fun c r ↦ LinearMap.ext fun v ↦ by
        change evPM B g' g _ * _ = c • (evPM B g' g _ * _)
        simp only [map_smul, smul_mul_assoc] }

private lemma foxPM_tpt (β : Crossing.P1Arrow) (g' g : B.γ) {p : ℤ} {r : (p1Alg R true).A}
    (hr : r ∈ (p1Alg R true).grading p) (v : B.S.A) :
    foxPM B β g' g (tpt r v) =
      ((p * B.T.deg g).negOnePow : ℤ) •
        (evPM B g' g
          (letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
           letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
           foxDeriv (p1Data R true).toQuiverDGData β r) * tpt 1 v) := by
  unfold foxPM; rw [liftAV_tpt]
  change evPM B g' g (letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
    foxDeriv (p1Data R true).toQuiverDGData β (Env.tw (p1PinFD R).toDGA (B.T.deg g) r)) * tpt 1 v = _
  rw [Env.tw_of_mem (p1PinFD R).toDGA _ hr, map_zsmul, map_zsmul, smul_mul_assoc]

private lemma foxPM_left (β : Crossing.P1Arrow) (g' g : B.γ) (hg' : (B.vert g') = β.1) (u : (p1AV B.S).A) :
    tpt (eP1 (withPin := true) R β.2.1) (B.T.f g') * foxPM B β g' g u =
      foxPM B β g' g u := by
  induction u using induction_tpt with
  | h0 => simp [map_zero]
  | hadd x y hx hy => rw [map_add, mul_add, hx, hy]
  | htpt p q r v hr _ =>
    rw [foxPM_tpt B β g' g hr v, mul_smul_comm, ← mul_assoc]; congr 1; congr 1
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
    have h1 := congrArg (evPM B g' g) (foxDeriv_left (p1Data R true).toQuiverDGData β r)
    rw [show evPM B g' g (Env.pt (p1Data R true).algebra (vertexIdempotent R β.2.1) (vertexIdempotent R β.1) *
        foxDeriv (p1Data R true).toQuiverDGData β r) =
      evPM B g' g (Env.pt (p1PinFD R).toDGA ((p1PinFD R).idem β.2.1) ((p1PinFD R).idem β.1) *
        (show (p1Env R).A from foxDeriv (p1Data R true).toQuiverDGData β r)) from rfl] at h1
    rw [evPM_mul, Finset.sum_eq_single g' (fun gm _ hgm ↦ by
          rw [evPM_eP1_idem, ite_eq_right (fun hc ↦ hgm hc.1.symm), zero_mul]) (by simp),
      evPM_eP1_idem, ite_eq_left ⟨rfl, hg'⟩] at h1
    dsimp only at h1; exact h1

private lemma foxPM_mem (β : Crossing.P1Arrow) (g' g : B.γ) {m : ℤ} {u : (p1AV B.S).A}
    (hu : u ∈ (p1AV B.S).grading m) :
    foxPM B β g' g u ∈ (p1AV B.S).grading (m - β.2.2.1.deg + B.T.deg g - B.T.deg g') := by
  have h : ∀ (w : (p1AV B.S).A),
      foxPM B β g' g (DirectSum.decompose (p1AV B.S).grading w m).1 ∈
        (p1AV B.S).grading (m - β.2.2.1.deg + B.T.deg g - B.T.deg g') := fun w ↦ by
    induction w using induction_tpt with
    | h0 => simp [map_zero]
    | hadd x y hx hy => rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add]; exact add_mem hx hy
    | htpt p q r v hr hv' =>
      by_cases hm : p + q = m
      · subst hm
        rw [DirectSum.decompose_of_mem_same _ (tpt_mem hr hv'), foxPM_tpt B β g' g hr v]
        refine zsmul_mem ?_ _
        letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
        letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
        have h1 := evPM_mem B g' g (foxDeriv_mem (p1Data R true).toQuiverDGData β hr)
        have h2 := tpt_mem (SetLike.one_mem_graded _) hv'
        convert SetLike.mul_mem_graded h1 h2 using 2
        change p + q - β.2.2.1.deg + B.T.deg g - B.T.deg g' =
          (p - β.2.2.1.deg + B.T.deg g - B.T.deg g') + (0 + q)
        ring
      · rw [DirectSum.decompose_of_mem_ne _ (tpt_mem hr hv') hm, map_zero]
        exact Submodule.zero_mem _
  have := h u; rwa [DirectSum.decompose_of_mem_same _ hu] at this

set_option maxHeartbeats 800000 in
private lemma pmQ2_homotopy_eq (x : (pmMod B).M) :
    ∃ h : (pmMod B).M,
      (∀ m, x ∈ (pmMod B).grading m → h ∈ (pmMod B).grading (m - 1)) ∧
      (pmMod B).d h = pmSecFun B ((pmQ2 B).toFun x) - x -
        (show (pmMod B).M from ⟨fun y ↦ match y.1.1 with
          | .inl _ => 0
          | .inr β => ∑ g : B.γ, foxPM B β y.1.2 g (TwistCol.ent (pmData B) ((pmMod B).d x) ⟨(.inl (B.vert g), g), rfl⟩),
          fun y ↦ by
            rcases y with ⟨⟨v | β, g'⟩, hy⟩
            · exact mul_zero _
            · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ foxPM_left B β g' g hy _⟩) := by
  let Hfun (z : (pmMod B).M) : (pmMod B).M :=
    (⟨fun y ↦ match y.1.1 with
        | .inl _ => 0
        | .inr β => ∑ g : B.γ, foxPM B β y.1.2 g (TwistCol.ent (pmData B) z ⟨(.inl (B.vert g), g), rfl⟩),
      fun y ↦ by
        rcases y with ⟨⟨v | β, g'⟩, hy⟩
        · exact mul_zero _
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ foxPM_left B β g' g hy _⟩ :
      TwistCol.sub (pmData B))
  refine ⟨Hfun x, ?_, ent_ext _ (funext fun p ↦ ?_)⟩
  · rintro m hm ⟨⟨v | β, g'⟩, hy⟩
    · exact Submodule.zero_mem _
    · change (∑ g : B.γ, foxPM B β g' g (TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩)) ∈
          (p1AV B.S).grading (m - 1 - (β.2.2.1.deg - 1 + B.T.deg g'))
      refine Submodule.sum_mem _ fun g _ ↦ ?_
      have h := foxPM_mem B β g' g (hm ⟨(.inl (B.vert g), g), rfl⟩)
      have hdeg : (m - (pmData B).deg ⟨(.inl (B.vert g), g), rfl⟩) - β.2.2.1.deg +
          B.T.deg g - B.T.deg g' =
          m - 1 - (β.2.2.1.deg - 1 + B.T.deg g') := by
        change (m - (0 + B.T.deg g)) - _ + _ - _ = _; ring
      exact hdeg ▸ h
  rcases p with ⟨⟨v | γ, g''⟩, hy⟩
  · -- Row `(.inl v, g'')`
    rw [ent_d, tc_ent_sub, tc_ent_sub, Pi.sub_apply, Pi.sub_apply]
    have h0 : TwistCol.ent (pmData B) (Hfun x) ⟨(.inl v, g''), hy⟩ = 0 := rfl
    have h0' : TwistCol.ent (pmData B) (Hfun ((pmMod B).d x)) ⟨(.inl v, g''), hy⟩ = 0 := rfl
    rw [h0, map_zero, smul_zero, add_zero]
    change ∑ y : (PMIdx B), _ = _ - _ - 0
    rw [sub_zero]
    let F0 (p : P1DiagIdx × B.γ) : (p1AV B.S).A := match p.1 with
      | .inl _ => 0
      | .inr β => evPM B g'' p.2 ((p1DiagResData R).δ (.inl v) (.inr β)) *
          ∑ g : B.γ, foxPM B β p.2 g (TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩)
    rw [show (∑ y : (PMIdx B), (pmData B).δ ⟨(.inl v, g''), hy⟩ y * TwistCol.ent (pmData B) (Hfun x) y) =
          ∑ y : (PMIdx B), F0 y.1 from
        Finset.sum_congr rfl fun y _ ↦ by
          rcases y with ⟨⟨w | β, gm⟩, hgm⟩
          · exact mul_zero _
          · change (evPM B g'' gm ((p1DiagResData R).δ (.inl v) (.inr β)) +
              if (.inl v : P1DiagIdx) = .inr β then _ else 0) * _ = _
            rw [ite_eq_right (by intro h; cases h), add_zero]; rfl]
    rw [(sum_subtype_of_zero (fun p : P1DiagIdx × B.γ ↦ (B.vert p.2) = p1DiagRightV p.1) F0
      (fun p hp ↦ by
        rcases p with ⟨w | β, gm⟩
        · rfl
        · exact by
            dsimp only [F0]
            rw [evPM_delta_eq_zero_of_ne B (.inl v) (.inr β) g'' gm (Or.inr hp), zero_mul])).symm,
      Fintype.sum_prod_type, Fintype.sum_sum_type,
      show (∑ _ : Fin 8, ∑ _ : B.γ, (0 : (p1AV B.S).A)) = 0 by simp, zero_add]
    dsimp only [F0]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Crossing.P1Arrow))]
    have hterm : ∀ g : B.γ,
        ∑ gm : B.γ, ∑ β : Crossing.P1Arrow,
          evPM B g'' gm ((p1DiagResData R).δ (.inl v) (.inr β)) *
            foxPM B β gm g (TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩) =
        tpt (eP1 (withPin := true) R v) (TwistCol.ent B.T
          (HSMul.hSMul (β := (bimMod B).M)
            (op (TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩)) (TwistCol.gen B.T g)) g'') -
        if g = g'' then TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩ else 0 := fun g ↦ by
      generalize hu : TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩ = u
      have huL : tpt (eP1 (withPin := true) R (B.vert g)) (B.T.f g) * u = u :=
        hu ▸ TwistCol.f_ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩
      rw [← huL]; clear huL hu
      induction u using induction_tpt with
      | h0 => simp [map_zero, op_zero, zero_rsmul (bimMod B), tpt_zero_right]; exact (tpt_zero_right _).symm
      | hadd u₁ u₂ h₁ h₂ =>
        rw [mul_add, op_add,
          show HSMul.hSMul (β := (bimMod B).M) (op (tpt (eP1 (withPin := true) R (B.vert g)) (B.T.f g) * u₁) +
              op (tpt (eP1 (withPin := true) R (B.vert g)) (B.T.f g) * u₂)) (TwistCol.gen B.T g) =
            HSMul.hSMul (β := (bimMod B).M) (op (tpt (eP1 (withPin := true) R (B.vert g)) (B.T.f g) * u₁)) (TwistCol.gen B.T g) +
            HSMul.hSMul (β := (bimMod B).M) (op (tpt (eP1 (withPin := true) R (B.vert g)) (B.T.f g) * u₂)) (TwistCol.gen B.T g) from
            add_smul _ _ _,
          TwistCol.ent_add, Pi.add_apply, tpt_add_right]
        simp_rw [map_add, mul_add, Finset.sum_add_distrib]
        rw [h₁, h₂]; split_ifs <;> abel
      | htpt p q r w hr hw =>
        let eg : (p1Alg R true).A := eP1 (withPin := true) R (B.vert g)
        rw [tpt_mul_of_zero (eP1_mem R (B.vert g)) (B.T.f_mem g)]
        have hre : r * eg ∈ (p1Alg R true).grading p := by
          simpa [eg] using SetLike.mul_mem_graded hr (eP1_mem R (B.vert g))
        change ∑ gm, ∑ β, evPM B g'' gm ((p1DiagResData R).δ (.inl v) (.inr β)) *
            foxPM B β gm g (tpt (r * eg) (B.T.f g * w)) = _
        simp_rw [foxPM_tpt B _ _ g hre, mul_smul_comm, ← mul_assoc, ← Finset.smul_sum, ← Finset.sum_mul]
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
          evPM_pt_zero B g'' g (eP1_mem R v), tpt_mul_tpt_one,
          evPM_pt B g'' g (by simpa using SetLike.mul_mem_graded hre (eP1_mem R v)),
          smul_mul_assoc, dsp_np_add_smul, B.hρ v g'' g,
          bim_act_tpt B hre (tc_gen_mem B.T g),
          TwistCol.ent_zsmul, Pi.smul_apply, TwistCol.ent_smul, TwistEnd.mulVec_gen, tpt_zsmul_right]
        congr 1
        · congr 2; rw [map_mul, show ∀ M : (TwistEnd.dga B.T).A, TwistEnd.val B.T
              (B.ρ.toAlgebraHom (eP1 (withPin := true) R v) * M) g'' g =
              TwistEnd.val B.T M g'' g from fun M ↦ by
            change ∑ gm : B.γ, TwistEnd.val B.T (B.ρ.toAlgebraHom (eP1 (withPin := true) R v)) g'' gm *
              TwistEnd.val B.T M gm g = _
            rw [Finset.sum_eq_single g'' (fun gm _ hgm ↦ by
                  rw [B.hρ v g'' gm, ite_eq_right (fun hc ↦ hgm hc.1.symm), zero_mul]) (by simp),
              B.hρ v g'' g'', ite_eq_left ⟨rfl, hy⟩, (M.cut g'' g).1]]
        · by_cases heq : g = g''
          · subst heq; change (B.vert g) = v at hy; subst hy
            rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, mul_assoc, eP1_mul_self_true,
              tpt_mul_tpt_one]
            have : B.T.f g * (B.T.f g * w) = B.T.f g * w := by
              rw [← mul_assoc, B.T.f_idem g]
            rw [this, ← dsp_np_add_smul, dsp_np_sq_smul]
          · rw [ite_eq_right (fun hc ↦ heq hc.1.symm), ite_eq_right heq, tpt_zero_right, zero_mul, smul_zero]
    calc _ = ∑ g : B.γ, ∑ gm : B.γ, ∑ β : Crossing.P1Arrow,
              evPM B g'' gm ((p1DiagResData R).δ (.inl v) (.inr β)) *
                foxPM B β gm g (TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩) :=
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ g : B.γ, (tpt (eP1 (withPin := true) R v) (TwistCol.ent B.T
            (HSMul.hSMul (β := (bimMod B).M)
              (op (TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩)) (TwistCol.gen B.T g)) g'') -
            if g = g'' then TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩ else 0) :=
          Finset.sum_congr rfl fun g _ ↦ hterm g
      _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_eq_single g'' (fun g _ hg ↦ ite_eq_right hg) (by simp),
            ite_eq_left rfl, ← tpt_sum_right]
          congr 1
          · congr 1
            change _ = TwistCol.ent B.T (∑ y : (PMIdx B), _) g''
            rw [TwistCol.ent_sum, Finset.sum_apply, ← Finset.sum_subset
              (Finset.subset_univ (Finset.univ.filter fun y : (PMIdx B) ↦ y.1.1.isLeft))
              (by
                rintro ⟨⟨_ | _, _⟩, _⟩ _ h
                · simp at h
                · letI := (bimMod B).rmodule
                  change TwistCol.ent B.T (HSMul.hSMul (β := (bimMod B).M) _ (0 : (bimMod B).M)) g'' = 0
                  rw [smul_zero]; rfl)]
            refine Finset.sum_bij (fun g _ ↦ ⟨(.inl (B.vert g), g), rfl⟩) (fun _ _ ↦ by simp)
              (fun _ _ _ _ h ↦ (Prod.mk.inj (Subtype.mk.inj h)).2)
              (fun ⟨⟨s, gm⟩, hgm⟩ hx ↦ by
                cases s with
                | inr _ => simp at hx
                | inl w => change (B.vert gm) = w at hgm; subst hgm; exact ⟨gm, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
          · congr 1; apply Subtype.ext; exact Prod.ext (congrArg Sum.inl (show (B.vert g'') = v from hy)) rfl
  · -- Row `(.inr γ, g'')`
    rw [ent_d, tc_ent_sub, tc_ent_sub, Pi.sub_apply, Pi.sub_apply]
    change _ = (0 : (p1AV B.S).A) - TwistCol.ent (pmData B) x ⟨(.inr γ, g''), hy⟩ -
      ∑ g : B.γ, foxPM B γ g'' g (TwistCol.ent (pmData B) ((pmMod B).d x) ⟨(.inl (B.vert g), g), rfl⟩)
    rw [zero_sub]
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
    have hD_fox : ∀ (g : B.γ) (u : (p1AV B.S).A),
        (∑ β : Crossing.P1Arrow, ∑ gm : B.γ,
          evPM B g'' gm ((p1DiagResData R).δ (.inr γ) (.inr β)) * foxPM B β gm g u) +
        sgn (p1DiagResData R) (.inr γ) • (∑ gm : B.γ, tpt (eP1 (withPin := true) R γ.2.1) (B.T.δ g'' gm) * foxPM B γ gm g u) +
        sgn (pmData B) ⟨(.inr γ, g''), hy⟩ • (p1AV B.S).d (foxPM B γ g'' g u) +
        (∑ gm : B.γ, foxPM B γ g'' gm (tpt (eP1 (withPin := true) R (B.vert gm)) (B.T.δ gm g) * u)) +
        foxPM B γ g'' g (sgn (pmData B) ⟨(.inl (B.vert g), g), rfl⟩ • (p1AV B.S).d u) = 0 := by
      intro g u
      induction u using induction_tpt with
      | h0 => simp [map_zero]
      | hadd u₁ u₂ h₁ h₂ =>
        simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib] at h₁ h₂ ⊢
        rw [show ∀ a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 : (p1AV B.S).A,
            (a1 + a2) + (b1 + b2) + (c1 + c2) + (d1 + d2) + (e1 + e2) =
            (a1 + b1 + c1 + d1 + e1) + (a2 + b2 + c2 + d2 + e2) from fun _ _ _ _ _ _ _ _ _ _ ↦ by abel,
          h₁, h₂, add_zero]
      | htpt p q r w hr hw =>
        have h1 : ∑ β : Crossing.P1Arrow, ∑ gm : B.γ,
            evPM B g'' gm ((p1DiagResData R).δ (.inr γ) (.inr β)) * foxPM B β gm g (tpt r w) =
            -((p * B.T.deg g).negOnePow : ℤ) •
              (evPM B g'' g (foxDeriv (p1Data R true).toQuiverDGData γ ((p1Alg R true).d r) -
                ((γ.2.2.1.deg).negOnePow : ℤ) • (Env.E (p1Data R true).algebra).d (foxDeriv (p1Data R true).toQuiverDGData γ r)) * tpt 1 w) := by
          rw [show (p1Alg R true).d r = (p1Data R true).algebra.d r from rfl,
            show γ.2.2.1.deg = (p1Data R true).degree γ.2.2 from rfl,
            ← eq_sub_of_add_eq (foxDeriv_d (p1Data R true).toQuiverDGData γ r), map_sum,
            Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [evPM_mul, Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun gm _ ↦ ?_
          rw [foxPM_tpt B β gm g hr w, mul_smul_comm, ← mul_assoc,
            show (p1DiagResData R).δ (.inr γ) (.inr β) =
              -foxDeriv (p1Data R true).toQuiverDGData γ ((p1Alg R true).d (ofArrow β.2.2)) from rfl,
            map_neg, neg_mul, neg_mul, smul_neg, neg_zsmul]
        have h2 : sgn (p1DiagResData R) (.inr γ) • (∑ gm : B.γ,
            tpt (eP1 (withPin := true) R γ.2.1) (B.T.δ g'' gm) * foxPM B γ gm g (tpt r w)) =
            (((γ.2.2.1.deg - 1) + p * B.T.deg g).negOnePow : ℤ) •
              ((∑ gm : B.γ, tpt 1 (B.T.δ g'' gm) *
                evPM B gm g (foxDeriv (p1Data R true).toQuiverDGData γ r)) * tpt 1 w) := by
          simp_rw [foxPM_tpt B γ _ g hr w, mul_smul_comm, ← Finset.smul_sum, sgn,
            Finset.sum_mul, ← mul_assoc]
          rw [show (p1DiagResData R).deg (.inr γ) = γ.2.2.1.deg - 1 from rfl, dsp_np_add_smul]
          refine congrArg _ (Finset.sum_congr rfl fun gm _ ↦ ?_); congr 1
          have := congrArg (evPM B gm g) (show Env.pt (p1Data R true).algebra (eP1 (withPin := true) R γ.2.1) 1 *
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
            show evPM B gm gn (Env.pt (p1Data R true).algebra (eP1 (withPin := true) R γ.2.1) 1) =
              evPM B gm gn (Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R γ.2.1) 1) from rfl,
            evPM_pt_zero B gm gn (eP1_mem R _) 1,
            tpt_mul_of_left_zero (eP1_mem R _) (B.T.δ_mem _ _) (eP1_mem R _)
              (B.ρ.map_grading 0 1 (SetLike.one_mem_graded _) gm gn),
            tpt_mul_of_left_zero (SetLike.one_mem_graded _) (B.T.δ_mem _ _) (eP1_mem R _)
              (B.ρ.map_grading 0 1 (SetLike.one_mem_graded _) gm gn),
            eP1_mul_self_true, mul_one]
        have h3 : sgn (pmData B) ⟨(.inr γ, g''), hy⟩ • (p1AV B.S).d (foxPM B γ g'' g (tpt r w)) =
            (((γ.2.2.1.deg - 1 + B.T.deg g'') + p * B.T.deg g).negOnePow : ℤ) •
              ((p1AV B.S).d (evPM B g'' g (foxDeriv (p1Data R true).toQuiverDGData γ r)) * tpt 1 w) +
            (((p - 1 + B.T.deg g + p * B.T.deg g)).negOnePow : ℤ) •
              (evPM B g'' g (foxDeriv (p1Data R true).toQuiverDGData γ r) * tpt 1 (B.S.d w)) := by
          rw [foxPM_tpt B γ g'' g hr w, map_zsmul,
            (p1AV B.S).leibniz _ q _ _ (evPM_mem B g'' g (foxDeriv_mem (p1Data R true).toQuiverDGData γ hr))
              (by simpa using tpt_mem (SetLike.one_mem_graded _) hw),
            tpt_d_of_left_zero (SetLike.one_mem_graded _) (by rw [show (1 : (p1Alg R true).A) = 1 from rfl]; exact (p1Alg R true).d_one),
            smul_add, smul_add,
            show sgn (pmData B) ⟨(.inr γ, g''), hy⟩ = ((γ.2.2.1.deg - 1 + B.T.deg g'').negOnePow : ℤ) from rfl,
            dsp_np_add_smul, dsp_np_add_smul]
          congr 1
          rw [dsp_np_add_smul, show (p1Data R true).degree γ.2.2 = γ.2.2.1.deg from rfl]
          exact dsp_np_congr_smul ⟨0, by ring⟩ _
        have h4 : ∑ gm : B.γ, foxPM B γ g'' gm
            (tpt (eP1 (withPin := true) R (B.vert gm)) (B.T.δ gm g) * tpt r w) =
            ((p + p * B.T.deg g).negOnePow : ℤ) •
              ((∑ gm : B.γ, evPM B g'' gm (foxDeriv (p1Data R true).toQuiverDGData γ r) *
                tpt 1 (B.T.δ gm g)) * tpt 1 w) := by
          rw [Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun gm _ ↦ ?_
          rw [tpt_mul_of_left_zero (eP1_mem R _) (B.T.δ_mem gm g) hr hw, map_zsmul,
            foxPM_tpt B γ g'' gm (by simpa using SetLike.mul_mem_graded hr (eP1_mem R _)),
            foxDeriv_mul (p1Data R true).toQuiverDGData γ hr (eP1_mem R _),
            foxDeriv_vertexIdempotent, zero_mul, smul_zero, add_zero,
            evPM_mul, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum]
          rw [Finset.sum_eq_single gm (fun gn _ hgn ↦ by
                rw [show evPM B gn gm (Env.pt (p1Data R true).algebra 1 (eP1 (withPin := true) R (B.vert gm))) =
                    evPM B gn gm (Env.pt (p1PinFD R).toDGA 1 (eP1 (withPin := true) R (B.vert gm))) from rfl,
                  evPM_pt_zero B gn gm (SetLike.one_mem_graded _),
                  B.hρ (B.vert gm) gn gm, ite_eq_right (fun hc ↦ hgn hc.1), tpt_zero_right,
                  mul_zero, zero_mul, smul_zero, smul_zero]) (by simp),
            show evPM B gm gm (Env.pt (p1Data R true).algebra 1 (eP1 (withPin := true) R (B.vert gm))) =
              evPM B gm gm (Env.pt (p1PinFD R).toDGA 1 (eP1 (withPin := true) R (B.vert gm))) from rfl,
            evPM_pt_zero B gm gm (SetLike.one_mem_graded _),
            B.hρ (B.vert gm) gm gm, ite_eq_left ⟨rfl, rfl⟩,
            dsp_np_add_smul, mul_assoc, tpt_mul_tpt_one, ← mul_assoc, B.T.δ_left,
            mul_assoc, tpt_mul_tpt_one]
          exact dsp_np_congr_smul ⟨0, by ring⟩ _
        have h5 : foxPM B γ g'' g (sgn (pmData B) ⟨(.inl (B.vert g), g), rfl⟩ • (p1AV B.S).d (tpt r w)) =
            ((B.T.deg g + (p + 1) * B.T.deg g).negOnePow : ℤ) •
              (evPM B g'' g (foxDeriv (p1Data R true).toQuiverDGData γ ((p1Alg R true).d r)) * tpt 1 w) +
            ((B.T.deg g + p + p * B.T.deg g).negOnePow : ℤ) •
              (evPM B g'' g (foxDeriv (p1Data R true).toQuiverDGData γ r) * tpt 1 (B.S.d w)) := by
          rw [tpt_d hr w, smul_add, map_add, map_zsmul, map_zsmul, map_zsmul,
            foxPM_tpt B γ g'' g ((p1Alg R true).d_mem p r hr) w,
            foxPM_tpt B γ g'' g hr (B.S.d w),
            show sgn (pmData B) ⟨(.inl (B.vert g), g), rfl⟩ = ((B.T.deg g).negOnePow : ℤ) by
              change ((0 + B.T.deg g).negOnePow : ℤ) = _; rw [zero_add],
            dsp_np_add_smul, dsp_np_add_smul, dsp_np_add_smul]
        have hev_d := evPM_d B g'' g (foxDeriv_mem (p1Data R true).toQuiverDGData γ hr)
        rw [h1, h2, h3, h4, h5, map_sub, map_zsmul,
          show evPM B g'' g ((Env.E (p1Data R true).algebra).d (foxDeriv (p1Data R true).toQuiverDGData γ r)) = _ from hev_d]
        simp_rw [sub_mul, add_mul, smul_sub, smul_add, dsp_np_add_smul]
        have hs1 : ∀ z : (p1AV B.S).A, -((p * B.T.deg g).negOnePow : ℤ) • z +
            ((B.T.deg g + (p + 1) * B.T.deg g).negOnePow : ℤ) • z = 0 := fun z ↦ by
          rw [dsp_np_congr_smul ⟨B.T.deg g, by ring⟩ (b := p * B.T.deg g) z, neg_zsmul, neg_add_cancel]
        have hs2 : ∀ z : (p1AV B.S).A,
            ((p * B.T.deg g + γ.2.2.1.deg).negOnePow : ℤ) • z +
            ((γ.2.2.1.deg - 1 + p * B.T.deg g).negOnePow : ℤ) • z = 0 := fun z ↦
          dsp_np_odd_add_zero ⟨0, by ring⟩ z
        have hs3 : ∀ z : (p1AV B.S).A,
            ((p * B.T.deg g + γ.2.2.1.deg + B.T.deg g'').negOnePow : ℤ) • z +
            ((γ.2.2.1.deg - 1 + B.T.deg g'' + p * B.T.deg g).negOnePow : ℤ) • z = 0 := fun z ↦
          dsp_np_odd_add_zero ⟨0, by ring⟩ z
        have hs4 : ∀ z : (p1AV B.S).A,
            -((p * B.T.deg g + γ.2.2.1.deg + (p - γ.2.2.1.deg)).negOnePow : ℤ) • z +
            ((p + p * B.T.deg g).negOnePow : ℤ) • z = 0 := fun z ↦ by
          rw [dsp_np_congr_smul ⟨0, by ring⟩ (a := p + p * B.T.deg g)
            (b := p * B.T.deg g + γ.2.2.1.deg + (p - γ.2.2.1.deg)), neg_zsmul, neg_add_cancel]
        have hs5 : ∀ z : (p1AV B.S).A,
            ((p - 1 + B.T.deg g + p * B.T.deg g).negOnePow : ℤ) • z +
            ((B.T.deg g + p + p * B.T.deg g).negOnePow : ℤ) • z = 0 := fun z ↦
          dsp_np_odd_add_zero ⟨-1, by ring⟩ z
        have hdeg_eq : (p - (p1Data R true).toQuiverDGData.degree γ.2.2 : ℤ) = p - γ.2.2.1.deg := rfl
        rw [hdeg_eq]
        -- Combine by cancelling the 5 matched pairs via `hs1..hs5`.
        have hm2 : ∀ (a b c w : (p1AV B.S).A), (a + b - c) * w = a * w + b * w - c * w := fun _ _ _ _ ↦ by rw [sub_mul, add_mul]
        rw [hm2, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_sub, smul_add,
          neg_zsmul, neg_zsmul, neg_zsmul, neg_zsmul, dsp_np_add_smul, dsp_np_add_smul, dsp_np_add_smul]
        let z1 : (p1AV B.S).A := evPM B g'' g (foxDeriv (p1Data R true).toQuiverDGData γ ((p1Alg R true).d r)) * tpt 1 w
        let z2 : (p1AV B.S).A := (∑ gm : B.γ, tpt 1 (B.T.δ g'' gm) * evPM B gm g (foxDeriv (p1Data R true).toQuiverDGData γ r)) * tpt 1 w
        let z3 : (p1AV B.S).A := (p1AV B.S).d (evPM B g'' g (foxDeriv (p1Data R true).toQuiverDGData γ r)) * tpt 1 w
        let z4 : (p1AV B.S).A := (∑ gm : B.γ, evPM B g'' gm (foxDeriv (p1Data R true).toQuiverDGData γ r) * tpt 1 (B.T.δ gm g)) * tpt 1 w
        let z5 : (p1AV B.S).A := evPM B g'' g (foxDeriv (p1Data R true).toQuiverDGData γ r) * tpt 1 (B.S.d w)
        have h1' : -(((p * B.T.deg g).negOnePow : ℤ) • z1) +
            ((B.T.deg g + (p + 1) * B.T.deg g).negOnePow : ℤ) • z1 = 0 := by
          rw [← neg_zsmul]; exact hs1 z1
        have h4' : -(((p * B.T.deg g + (γ.2.2.1.deg + (p - γ.2.2.1.deg))).negOnePow : ℤ) • z4) +
            ((p + p * B.T.deg g).negOnePow : ℤ) • z4 = 0 := by
          rw [← neg_zsmul, ← add_assoc]; exact hs4 z4
        have h3' : (((p * B.T.deg g + (γ.2.2.1.deg + B.T.deg g'')).negOnePow : ℤ) • z3) +
            (((γ.2.2.1.deg - 1 + B.T.deg g'' + p * B.T.deg g).negOnePow : ℤ) • z3) = 0 := by
          rw [← add_assoc]; exact hs3 z3
        have h5z : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : (p1AV B.S).A,
            (-a₁ + a₂ = 0) → (b₁ + b₂ = 0) → (c₁ + c₂ = 0) → (-d₁ + d₂ = 0) → (e₁ + e₂ = 0) →
            -a₁ - (-b₁ + -c₁ - -d₁) + b₂ + (c₂ + e₁) + d₂ + (a₂ + e₂) = 0 :=
          fun a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ ha hb hc hd he ↦ by
            calc _ = (-a₁ + a₂) + (b₁ + b₂) + (c₁ + c₂) + (-d₁ + d₂) + (e₁ + e₂) := by abel
              _ = 0 := by rw [ha, hb, hc, hd, he]; simp
        rw [show p * B.T.deg g + 1 * B.T.deg g =
            (p + 1) * B.T.deg g by ring]
        exact h5z
          (((p * B.T.deg g).negOnePow : ℤ) • z1)
          (((B.T.deg g + (p + 1) * B.T.deg g).negOnePow : ℤ) • z1)
          (((p * B.T.deg g + γ.2.2.1.deg).negOnePow : ℤ) • z2)
          (((γ.2.2.1.deg - 1 + p * B.T.deg g).negOnePow : ℤ) • z2)
          (((p * B.T.deg g + (γ.2.2.1.deg + B.T.deg g'')).negOnePow : ℤ) • z3)
          (((γ.2.2.1.deg - 1 + B.T.deg g'' + p * B.T.deg g).negOnePow : ℤ) • z3)
          (((p * B.T.deg g + (γ.2.2.1.deg + (p - γ.2.2.1.deg))).negOnePow : ℤ) • z4)
          (((p + p * B.T.deg g).negOnePow : ℤ) • z4)
          (((p - 1 + B.T.deg g + p * B.T.deg g).negOnePow : ℤ) • z5)
          (((B.T.deg g + p + p * B.T.deg g).negOnePow : ℤ) • z5)
          h1' (hs2 z2) h3' h4' (hs5 z5)
    have hD_arr : ∀ (α : Crossing.P1Arrow) (g : B.γ) (hg : (B.vert g) = α.1) (u : (p1AV B.S).A),
        tpt (eP1 (withPin := true) R α.2.1) (B.T.f g) * u = u →
        ∑ gm : B.γ, foxPM B γ g'' gm
          (evPM B gm g ((p1DiagResData R).δ (.inl (B.vert gm)) (.inr α)) * u) =
        if α = γ ∧ g = g'' then -u else 0 := by
      intro α g hg u huL
      rw [← huL]; clear huL
      obtain ⟨l, rfl⟩ := p1LabelEquivArrow.surjective α
      change (B.vert g) = l.src at hg
      change ∑ gm : B.γ, foxPM B γ g'' gm
          (evPM B gm g ((p1DiagResData R).δ (.inl (B.vert gm)) (.inr (p1LabelEquivArrow l))) *
            (tpt (eP1 (withPin := true) R l.tgt) (B.T.f g) * u)) =
        if p1LabelEquivArrow l = γ ∧ g = g'' then
          -(tpt (eP1 (withPin := true) R l.tgt) (B.T.f g) * u) else 0
      induction u using induction_tpt with
      | h0 => simp [map_zero]
      | hadd u₁ u₂ h₁ h₂ =>
        simp only [mul_add, map_add, Finset.sum_add_distrib] at h₁ h₂ ⊢
        rw [h₁, h₂]; split_ifs <;> abel
      | htpt p q r w hr hw =>
        let eTgt : (p1Alg R true).A := eP1 (withPin := true) R l.tgt
        rw [tpt_mul_of_zero (eP1_mem R l.tgt) (B.T.f_mem g)]
        have hre : r * eTgt ∈ (p1Alg R true).grading p := by
          simpa [eTgt] using SetLike.mul_mem_graded hr (eP1_mem R l.tgt)
        have hfw : B.T.f g * w ∈ B.S.grading q := by
          simpa using SetLike.mul_mem_graded (B.T.f_mem g) hw
        simp_rw [show ∀ gm : B.γ, (p1DiagResData R).δ (.inl (B.vert gm)) (.inr (p1LabelEquivArrow l)) =
            (if (B.vert gm) = l.tgt then Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R (B.vert gm)) (p1ArrowElem R l) else 0) -
            (if (B.vert gm) = l.src then Env.pt (p1PinFD R).toDGA (p1ArrowElem R l) (eP1 (withPin := true) R (B.vert gm)) else 0) from
            fun _ ↦ rfl, map_sub, sub_mul, map_sub, Finset.sum_sub_distrib]
        have hL : ∑ gm : B.γ, foxPM B γ g'' gm
            (evPM B gm g (if (B.vert gm) = l.tgt then Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R (B.vert gm)) (p1ArrowElem R l) else 0) *
              tpt (r * eTgt) (B.T.f g * w)) =
            ((p * (l.deg + B.T.deg g)).negOnePow : ℤ) •
              (evPM B g'' g (foxDeriv (p1Data R true).toQuiverDGData γ (r * eTgt) *
                Env.pt (p1Data R true).algebra 1 (p1ArrowElem R l)) * tpt 1 (B.T.f g * w)) := by
          rw [evPM_mul, Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun gm _ ↦ ?_
          rw [show evPM B gm g (Env.pt (p1Data R true).algebra 1 (p1ArrowElem R l)) =
              evPM B gm g (Env.pt (p1PinFD R).toDGA 1 (p1ArrowElem R l)) from rfl,
            evPM_pt_zero B gm g (SetLike.one_mem_graded _)]
          by_cases hgm : (B.vert gm) = l.tgt
          · rw [ite_eq_left hgm, evPM_pt_zero B gm g (eP1_mem R (B.vert gm)),
              tpt_mul_of_left_zero (eP1_mem R (B.vert gm)) (B.ρ.map_grading _ _ (p1ArrowElem_mem l) gm g) hre hfw,
              hgm, mul_assoc, show eTgt * eTgt = eTgt from eP1_mul_self_true l.tgt,
              map_zsmul, foxPM_tpt B γ g'' gm hre,
              dsp_np_add_smul, mul_assoc, tpt_mul_tpt_one]
            exact dsp_np_congr_smul ⟨0, by ring⟩ _
          · rw [ite_eq_right hgm, map_zero, zero_mul, map_zero]
            have hz : TwistEnd.val B.T (B.ρ.toAlgebraHom (p1ArrowElem R l)) gm g = 0 := by
              have hc := congrArg (fun M : TwistEnd.Mat B.T ↦ TwistEnd.val B.T M gm g)
                (show B.ρ.toAlgebraHom (eP1 (withPin := true) R l.tgt) *
                    B.ρ.toAlgebraHom (p1ArrowElem R l) =
                    B.ρ.toAlgebraHom (p1ArrowElem R l) by rw [← map_mul, p1ArrowElem_left])
              rw [← hc]
              change ∑ gn : B.γ, TwistEnd.val B.T (B.ρ.toAlgebraHom (eP1 (withPin := true) R l.tgt)) gm gn *
                TwistEnd.val B.T (B.ρ.toAlgebraHom (p1ArrowElem R l)) gn g = 0
              exact Finset.sum_eq_zero fun gn _ ↦ by
                rw [B.hρ l.tgt gm gn, ite_eq_right (fun h ↦ hgm h.2), zero_mul]
            rw [hz, tpt_zero_right, mul_zero, zero_mul, smul_zero]
        have hR : ∑ gm : B.γ, foxPM B γ g'' gm
            (evPM B gm g (if (B.vert gm) = l.src then Env.pt (p1PinFD R).toDGA (p1ArrowElem R l) (eP1 (withPin := true) R (B.vert gm)) else 0) *
              tpt (r * eTgt) (B.T.f g * w)) =
            (((p + l.deg) * B.T.deg g + l.deg * B.T.deg g + l.deg * p).negOnePow : ℤ) •
              (evPM B g'' g (foxDeriv (p1Data R true).toQuiverDGData γ ((r * eTgt) * p1ArrowElem R l)) *
                tpt 1 (B.T.f g * w)) := by
          rw [Finset.sum_eq_single g (fun gm _ hgm ↦ by
                by_cases hmv : (B.vert gm) = l.src
                · rw [ite_eq_left hmv, evPM_pt B gm g (p1ArrowElem_mem l),
                    B.hρ (B.vert gm) gm g, ite_eq_right (fun hc ↦ hgm hc.1),
                    tpt_zero_right, smul_zero, zero_mul, map_zero]
                · rw [ite_eq_right hmv, map_zero, zero_mul, map_zero]) (by simp),
            ite_eq_left hg, evPM_pt B g g (p1ArrowElem_mem l),
            B.hρ (B.vert g) g g, ite_eq_left ⟨rfl, rfl⟩,
            smul_mul_assoc, map_zsmul, tpt_mul (p1ArrowElem_mem l) (B.T.f_mem g) hre hfw,
            zero_mul, zero_add, ← mul_assoc, B.T.f_idem g, map_zsmul,
            foxPM_tpt B γ g'' g (SetLike.mul_mem_graded hre (p1ArrowElem_mem l)),
            dsp_np_add_smul, dsp_np_add_smul]
          exact dsp_np_congr_smul ⟨0, by ring⟩ _
        change (∑ gm : B.γ, _) - (∑ gm : B.γ, _) = _
        rw [hL, hR, foxDeriv_mul (p1Data R true).toQuiverDGData γ hre (p1ArrowElem_mem l),
          show ∀ (x y : (Env.E (p1Data R true).algebra).A),
            evPM B g'' g (x + ((p * l.deg).negOnePow : ℤ) • y) =
            evPM B g'' g x + ((p * l.deg).negOnePow : ℤ) • evPM B g'' g y from
            fun x y ↦ by rw [map_add, map_zsmul],
          show ∀ (a b c : (p1AV B.S).A), (a + b) * c = a * c + b * c from fun _ _ _ ↦ add_mul _ _ _,
          smul_mul_assoc, smul_add, dsp_np_add_smul]
        rw [dsp_np_congr_smul ⟨l.deg * B.T.deg g, by ring⟩
          (a := (p + l.deg) * B.T.deg g + l.deg * B.T.deg g + l.deg * p)
          (b := p * (l.deg + B.T.deg g)), sub_add_eq_sub_sub, sub_self, zero_sub]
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
            mul_one, show r * eTgt * eTgt = r * eTgt by rw [mul_assoc]; exact congrArg (r * ·) (eP1_mul_self_true l.tgt),
            show evPM B g'' g (Env.pt (p1Data R true).algebra (r * eTgt) (eP1 (withPin := true) R l.src)) =
              evPM B g'' g (Env.pt (p1PinFD R).toDGA (r * eTgt) (eP1 (withPin := true) R l.src)) from rfl,
            evPM_pt B g'' g hre, B.hρ l.src g'' g]
          by_cases hgg : g = g''
          · subst hgg; rw [ite_eq_left ⟨rfl, hg⟩, smul_mul_assoc, tpt_mul_tpt_one,
              ← mul_assoc, B.T.f_idem g, dsp_np_add_smul,
              dsp_np_congr_smul ⟨0, by ring⟩ (a := (p + l.deg) * B.T.deg g + l.deg * B.T.deg g + l.deg * p + p * l.deg + p * B.T.deg g)
                (b := p * l.deg + p * l.deg + p * B.T.deg g + p * B.T.deg g + l.deg * B.T.deg g + l.deg * B.T.deg g)]
            have hev : Even (p * l.deg + p * l.deg + p * B.T.deg g + p * B.T.deg g +
                l.deg * B.T.deg g + l.deg * B.T.deg g) :=
              ⟨p * l.deg + p * B.T.deg g + l.deg * B.T.deg g, by ring⟩
            rw [Int.negOnePow_even _ hev, Units.val_one, one_zsmul, ite_eq_left ⟨rfl, rfl⟩]
          · rw [ite_eq_right (fun hc ↦ hgg hc.1.symm), ite_eq_right (fun hc ↦ hgg hc.2), tpt_zero_right,
              smul_zero, zero_mul, smul_zero, neg_zero]
        · rw [ite_eq_right hγ, ite_eq_right (fun hc ↦ hγ hc.1.symm), zero_mul, map_zero,
            zero_mul, smul_zero, neg_zero]
    rw [eq_sub_iff_add_eq]
    have hL_sum : (∑ y : (PMIdx B), (pmData B).δ ⟨(.inr γ, g''), hy⟩ y * TwistCol.ent (pmData B) (Hfun x) y) +
        sgn (pmData B) ⟨(.inr γ, g''), hy⟩ • (p1AV B.S).d (TwistCol.ent (pmData B) (Hfun x) ⟨(.inr γ, g''), hy⟩) =
        ∑ g : B.γ,
          ((∑ β : Crossing.P1Arrow, ∑ gm : B.γ,
            evPM B g'' gm ((p1DiagResData R).δ (.inr γ) (.inr β)) *
              foxPM B β gm g (TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩)) +
           sgn (p1DiagResData R) (.inr γ) • (∑ gm : B.γ,
            tpt (eP1 (withPin := true) R γ.2.1) (B.T.δ g'' gm) *
              foxPM B γ gm g (TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩)) +
           sgn (pmData B) ⟨(.inr γ, g''), hy⟩ •
            (p1AV B.S).d (foxPM B γ g'' g (TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩))) := by
      simp_rw [Finset.sum_add_distrib, Finset.smul_sum]
      have hdt : (∑ g : B.γ, sgn (pmData B) ⟨(.inr γ, g''), hy⟩ •
            (p1AV B.S).d (foxPM B γ g'' g (TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩))) =
          sgn (pmData B) ⟨(.inr γ, g''), hy⟩ •
            (p1AV B.S).d (TwistCol.ent (pmData B) (Hfun x) ⟨(.inr γ, g''), hy⟩) := by
        rw [← Finset.smul_sum, ← map_sum]; rfl
      rw [hdt]; refine congrArg (· + _) ?_
      have h1 : ∑ y : (PMIdx B), (pmData B).δ ⟨(.inr γ, g''), hy⟩ y * TwistCol.ent (pmData B) (Hfun x) y =
          (∑ y : (PMIdx B), evPM B g'' y.1.2 ((p1DiagResData R).δ (.inr γ) y.1.1) * TwistCol.ent (pmData B) (Hfun x) y) +
          (∑ y : (PMIdx B), (if (.inr γ : P1DiagIdx) = y.1.1 then sgn (p1DiagResData R) y.1.1 •
            tpt (eP1 (withPin := true) R (p1DiagLeftV y.1.1)) (B.T.δ g'' y.1.2) else 0) *
            TwistCol.ent (pmData B) (Hfun x) y) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ add_mul _ _ _
      rw [h1]; congr 1
      · let F1 (p : P1DiagIdx × B.γ) : (p1AV B.S).A := match p.1 with
          | .inl _ => 0
          | .inr β => evPM B g'' p.2 ((p1DiagResData R).δ (.inr γ) (.inr β)) *
              ∑ g : B.γ, foxPM B β p.2 g (TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩)
        rw [show (∑ y : (PMIdx B), evPM B g'' y.1.2 ((p1DiagResData R).δ (.inr γ) y.1.1) *
              TwistCol.ent (pmData B) (Hfun x) y) =
            ∑ y : (PMIdx B), F1 y.1 from
          Finset.sum_congr rfl fun y _ ↦ by
            rcases y with ⟨⟨_ | _, _⟩, _⟩
            · exact mul_zero _
            · rfl]
        rw [(sum_subtype_of_zero (fun p : P1DiagIdx × B.γ ↦ (B.vert p.2) = p1DiagRightV p.1) F1
          (fun p hp ↦ by
            rcases p with ⟨_ | β, gm⟩
            · rfl
            · dsimp only [F1]
              rw [evPM_delta_eq_zero_of_ne B (.inr γ) (.inr β) g'' gm (Or.inr hp), zero_mul])).symm,
          Fintype.sum_prod_type, Fintype.sum_sum_type,
          show (∑ _ : Fin 8, ∑ _ : B.γ, (0 : (p1AV B.S).A)) = 0 by simp, zero_add]
        dsimp only [F1]
        simp_rw [Finset.mul_sum]
        exact (Finset.sum_congr rfl fun β _ ↦ Finset.sum_comm).trans Finset.sum_comm
      · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y : (PMIdx B) ↦ y.1.1 = .inr γ))
          (fun y _ h ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
            rw [ite_eq_right (Ne.symm h), zero_mul])]
        rw [Finset.sum_comm]
        let G1 (gm : B.γ) : (p1AV B.S).A := ∑ g : B.γ, sgn (p1DiagResData R) (.inr γ) •
          (tpt (eP1 (withPin := true) R γ.2.1) (B.T.δ g'' gm) *
            foxPM B γ gm g (TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩))
        refine (Finset.sum_bij (g := fun gm : {gm : B.γ // (B.vert gm) = γ.1} ↦ G1 gm.1)
          (t := (Finset.univ : Finset {gm : B.γ // (B.vert gm) = γ.1}))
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
              tpt (eP1 (withPin := true) R γ.2.1) (B.T.δ g'' gm) else 0) *
              (∑ g : B.γ, foxPM B γ gm g (TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩)) = G1 gm
            rw [ite_eq_left rfl, smul_mul_assoc, Finset.mul_sum, Finset.smul_sum])).trans ?_
        exact (sum_subtype_of_zero (fun gm : B.γ ↦ (B.vert gm) = γ.1) G1 (fun gm hgm ↦ by
          refine Finset.sum_eq_zero fun g _ ↦ by
            rw [B.delta_ne_vert (fun heq ↦ hgm (heq.symm.trans hy)), tpt_zero_right, zero_mul, smul_zero])).symm
    have hR_sum : ∑ g : B.γ, foxPM B γ g'' g
        (TwistCol.ent (pmData B) ((pmMod B).d x) ⟨(.inl (B.vert g), g), rfl⟩) =
        (∑ g : B.γ,
          ((∑ gm : B.γ, foxPM B γ g'' gm
              (tpt (eP1 (withPin := true) R (B.vert gm)) (B.T.δ gm g) *
                TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩)) +
           foxPM B γ g'' g
              (sgn (pmData B) ⟨(.inl (B.vert g), g), rfl⟩ •
                (p1AV B.S).d (TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩)))) +
        (-TwistCol.ent (pmData B) x ⟨(.inr γ, g''), hy⟩) := by
      simp_rw [ent_d, map_add, map_sum, Finset.sum_add_distrib]
      rw [show (∑ gm : B.γ, ∑ y : (PMIdx B), foxPM B γ g'' gm
            ((pmData B).δ ⟨(.inl (B.vert gm), gm), rfl⟩ y * TwistCol.ent (pmData B) x y)) =
          (∑ g : B.γ, ∑ gm : B.γ, foxPM B γ g'' gm
            (tpt (eP1 (withPin := true) R (B.vert gm)) (B.T.δ gm g) *
              TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩)) +
          (∑ y ∈ Finset.univ.filter (fun y : (PMIdx B) ↦ y.1.1.isRight), ∑ gm : B.γ, foxPM B γ g'' gm
            (evPM B gm y.1.2 ((p1DiagResData R).δ (.inl (B.vert gm)) y.1.1) * TwistCol.ent (pmData B) x y)) by
        rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not _ (fun y : (PMIdx B) ↦ y.1.1.isRight), add_comm]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_bij (fun ⟨⟨s, g⟩, hg⟩ h ↦ g) (fun _ _ ↦ Finset.mem_univ _)
            (fun ⟨⟨s₁, g₁⟩, hg₁⟩ h₁ ⟨⟨s₂, g₂⟩, hg₂⟩ h₂ heq ↦ by
              cases s₁ with
              | inr _ => simp at h₁
              | inl v₁ => cases s₂ with
                | inr _ => simp at h₂
                | inl v₂ => dsimp only at heq; subst heq; change (B.vert g₁) = v₁ at hg₁; change (B.vert g₁) = v₂ at hg₂
                            cases hg₁; cases hg₂; rfl)
            (fun g _ ↦ ⟨⟨(.inl (B.vert g), g), rfl⟩, by simp, rfl⟩)
            (fun ⟨⟨s, g⟩, hg⟩ h ↦ by
              cases s with
              | inr _ => simp at h
              | inl v =>
                change (B.vert g) = v at hg; subst hg
                refine Finset.sum_congr rfl fun gm _ ↦ ?_
                change foxPM B γ g'' gm ((evPM _ _ _ 0 +
                  if (.inl (B.vert gm) : P1DiagIdx) = .inl (B.vert g) then
                    sgn (p1DiagResData R) (.inl (B.vert g)) • tpt (eP1 (withPin := true) R (B.vert g)) (B.T.δ gm g) else 0) * _) = _
                rw [map_zero, zero_add]; by_cases hmv : (B.vert gm) = (B.vert g)
                · rw [ite_eq_left (congrArg Sum.inl hmv), show sgn (p1DiagResData R) (.inl (B.vert g)) = 1 from rfl,
                    one_zsmul, hmv]
                · rw [ite_eq_right (fun hc ↦ hmv (Sum.inl.inj hc)), zero_mul,
                    B.delta_ne_vert hmv, tpt_zero_right, zero_mul])
        · refine Finset.sum_congr rfl fun ⟨⟨s, g⟩, hg⟩ h ↦ Finset.sum_congr rfl fun gm _ ↦ ?_
          cases s with
          | inl _ => simp at h
          | inr α =>
            change foxPM B γ g'' gm ((evPM _ _ _ _ +
              if (.inl (B.vert gm) : P1DiagIdx) = .inr α then _ else 0) * _) = _
            rw [ite_eq_right (by intro hc; cases hc), add_zero]]
      have harr : ∑ y ∈ Finset.univ.filter (fun y : (PMIdx B) ↦ y.1.1.isRight), ∑ gm : B.γ,
          foxPM B γ g'' gm (evPM B gm y.1.2 ((p1DiagResData R).δ (.inl (B.vert gm)) y.1.1) *
            TwistCol.ent (pmData B) x y) =
          -TwistCol.ent (pmData B) x ⟨(.inr γ, g''), hy⟩ := by
        rw [Finset.sum_eq_single ⟨(.inr γ, g''), hy⟩
          (fun ⟨⟨s, g⟩, hg⟩ h hne ↦ by
            cases s with
            | inl _ => simp at h
            | inr α =>
              rw [hD_arr α g hg _ (TwistCol.f_ent (pmData B) x ⟨(.inr α, g), hg⟩),
                ite_eq_right (by rintro ⟨rfl, rfl⟩; exact hne rfl)])
          (by simp)]
        rw [hD_arr γ g'' hy _ (TwistCol.f_ent (pmData B) x ⟨(.inr γ, g''), hy⟩), ite_eq_left ⟨rfl, rfl⟩]
      rw [harr]; abel
    rw [hL_sum, hR_sum, ← add_assoc, ← Finset.sum_add_distrib,
      Finset.sum_eq_zero fun g _ ↦ by
        have := hD_fox g (TwistCol.ent (pmData B) x ⟨(.inl (B.vert g), g), rfl⟩)
        simpa only [add_assoc] using this, zero_add]

set_option maxHeartbeats 800000 in
private lemma pmQ1_qi (hB : ∀ v, IsAcyclic (cone (B.piMap v))) (P : ProjBimMap B) :
    (∀ (m : ℤ) (y : (regPhiMod B).M), y ∈ (regPhiMod B).grading m → (regPhiMod B).d y = 0 →
      ∃ (x : (pmMod B).M) (h : (regPhiMod B).M),
        x ∈ (pmMod B).grading m ∧ (pmMod B).d x = 0 ∧
        h ∈ (regPhiMod B).grading (m - 1) ∧ (regPhiMod B).d h = (pmQ1 B P).toFun x - y) ∧
    (∀ (m : ℤ) (x : (pmMod B).M), x ∈ (pmMod B).grading (m + 1) → (pmMod B).d x = 0 →
      (∃ y : (regPhiMod B).M, y ∈ (regPhiMod B).grading m ∧ (regPhiMod B).d y = (pmQ1 B P).toFun x) →
      ∃ u : (pmMod B).M, u ∈ (pmMod B).grading m ∧ (pmMod B).d u = x) := by
  have hpi_surj : ∀ (v : Fin 8) (m : ℤ) (y : B.S.A),
      y ∈ B.S.grading m → B.e v * y = y → B.S.d y = 0 →
      ∃ (z : (TwistCol.module B.T).M) (h : B.S.A),
        z ∈ (TwistCol.module B.T).grading m ∧
        (TwistCol.module B.T).d z = 0 ∧
        h ∈ B.S.grading (m - 1) ∧
        B.S.d h = (∑ g : B.γ, B.π (B.vert g) g * TwistCol.ent B.T z g) - y :=
    fun v m y hy hyL hyd ↦ by
      let z : (TwistCol.module B.T).M :=
        ((op y) • (B.η v))
      let hv0 : B.S.A := B.h0 v
      have hhv0_mem : hv0 ∈ B.S.grading (-1) := B.h0_mem v
      refine ⟨z, -(hv0 * y), ?_, ?_, ?_, ?_⟩
      · have h := (TwistCol.module B.T).smul_mem 0 m _ _ (B.η_mem v) hy
        rwa [zero_add] at h
      · rw [(TwistCol.module B.T).leibniz 0 m _ _ (B.η_mem v) hy,
          B.η_d, hyd, op_zero, smul_zero, zero_smul, smul_zero, add_zero]
      · refine neg_mem ?_; have h := SetLike.mul_mem_graded hhv0_mem hy; convert h using 2; ring
      · rw [map_neg, B.S.leibniz (-1) m _ _ hhv0_mem hy, hyd, mul_zero, smul_zero, add_zero]
        have hsum : ∑ g : B.γ, B.π (B.vert g) g * TwistCol.ent B.T z g =
            (∑ g : B.γ, B.π v g * TwistCol.ent B.T (B.η v) g) * y := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ ↦ ?_
          change B.π (B.vert g) g * (TwistCol.ent B.T (B.η v) g * y) = _
          rw [← mul_assoc]; by_cases hg : (B.vert g) = v
          · rw [hg]
          · rw [B.η_left v g hg, mul_zero, mul_zero, zero_mul]
        rw [hsum, eq_sub_of_add_eq (B.π_η v), sub_mul, hyL, sub_sub_cancel_left]
  have hpi_inj : ∀ (v : Fin 8) (m : ℤ) (z : (TwistCol.module B.T).M) (w : B.S.A),
      z ∈ (TwistCol.module B.T).grading (m + 1) →
      (∀ g, (B.vert g) ≠ v → TwistCol.ent B.T z g = 0) →
      (TwistCol.module B.T).d z = 0 →
      w ∈ B.S.grading m → B.e v * w = w →
      B.S.d w = ∑ g : B.γ, B.π (B.vert g) g * TwistCol.ent B.T z g →
      ∃ u : (TwistCol.module B.T).M,
        u ∈ (TwistCol.module B.T).grading m ∧
        (TwistCol.module B.T).d u = z := by
    intro v m z w hz_mem hz_left hz_d hw_mem hwL hdw
    -- Right-cut by `1 = ∑ r : Fin 8, B.e r` and apply `exists_d_eq_of_acyclic_cone` per `r : Fin 8`.
    have hpiece : ∀ r : Fin 8, ∃ ur : (TwistCol.module B.T).M,
        ur ∈ (TwistCol.module B.T).grading m ∧
        (TwistCol.module B.T).d ur =
          ((op (B.e r)) • z) := fun r ↦ by
      obtain ⟨u, hu_mem, hu_L, _, hu_d⟩ := exists_d_eq_of_acyclic_cone B (B.piMap v)
        (hB v)
        (fun g ↦ TwistCol.ent B.T z g.1 * B.e r)
        (fun g ↦ by have h := SetLike.mul_mem_graded (hz_mem g.1) (B.e_spec r).mem; rwa [add_zero] at h)
        (fun g ↦ by change B.T.f g.1 * (TwistCol.ent B.T z g.1 * B.e r) = _; rw [← mul_assoc, TwistCol.f_ent])
        (fun g ↦ by rw [mul_assoc, (B.e_spec r).right])
        (fun g ↦ by
          have hd := congrArg (fun a ↦ TwistCol.ent B.T a g.1 * B.e r) hz_d
          rw [ent_d, add_mul, Finset.sum_mul, smul_mul_assoc] at hd
          change _ = (0 : B.S.A) * B.e r at hd; rw [zero_mul] at hd
          rw [← hd, sum_subtype_of_zero (fun i : B.γ ↦ (B.vert i) = v)
            (fun i ↦ B.T.δ g.1 i * TwistCol.ent B.T z i * B.e r) (fun i hi ↦ by
            rw [hz_left i hi, mul_zero, zero_mul])]
          rw [show B.S.d (TwistCol.ent B.T z g.1 * B.e r) = _ from
              B.S.leibniz _ 0 _ _ (hz_mem g.1) (B.e_spec r).mem, B.e_d, mul_zero, smul_zero, add_zero]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm)
        (w * B.e r) (by have h := SetLike.mul_mem_graded hw_mem (B.e_spec r).mem; rwa [add_zero] at h)
        (by rw [← mul_assoc, hwL]) (by rw [mul_assoc, (B.e_spec r).right])
        (by
          rw [B.S.leibniz m 0 _ _ hw_mem (B.e_spec r).mem, B.e_d, mul_zero, smul_zero, add_zero,
            hdw, Finset.sum_mul, sum_subtype_of_zero (fun i : B.γ ↦ (B.vert i) = v)
              (fun i ↦ B.π (B.vert i) i * TwistCol.ent B.T z i * B.e r) (fun i hi ↦ by
              rw [hz_left i hi, mul_zero, zero_mul])]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, i.2]; rfl)
      let ur : (TwistCol.module B.T).M :=
        (⟨fun g ↦ if hg : (B.vert g) = v then u ⟨g, hg⟩ else 0, fun g ↦ by
          by_cases hg : (B.vert g) = v
          · dsimp only; rw [dite_eq_left hg]; exact hu_L ⟨g, hg⟩
          · dsimp only; rw [dite_eq_right hg, mul_zero]⟩ :
          TwistCol.sub B.T)
      refine ⟨ur, fun g ↦ by
          by_cases hg : (B.vert g) = v
          · change (if h : (B.vert g) = v then u ⟨g, h⟩ else 0) ∈ _; rw [dite_eq_left hg]; exact hu_mem ⟨g, hg⟩
          · change (if h : (B.vert g) = v then u ⟨g, h⟩ else 0) ∈ _; rw [dite_eq_right hg]; exact Submodule.zero_mem _,
        ent_ext _ (funext fun g ↦ ?_)⟩
      rw [ent_d]
      by_cases hg : (B.vert g) = v
      · rw [sum_subtype_of_zero (fun i : B.γ ↦ (B.vert i) = v)
          (fun i ↦ B.T.δ g i * TwistCol.ent B.T ur i) (fun i hi ↦ by
          change _ * (if h : (B.vert i) = v then _ else 0) = 0; rw [dite_eq_right hi, mul_zero])]
        exact (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by
            change B.T.δ g i.1 * (if h : (B.vert i.1) = v then _ else 0) = _; rw [dite_eq_left i.2]; rfl)
          (by change sgn _ g • B.S.d (if h : (B.vert g) = v then _ else 0) = _; rw [dite_eq_left hg]; rfl)).trans
          (hu_d ⟨g, hg⟩)
      · rw [Finset.sum_eq_zero fun i _ ↦ by
          by_cases hi : (B.vert i) = v
          · rw [B.delta_ne_vert (fun heq ↦ hg (heq.trans hi)), zero_mul]
          · change _ * (if h : (B.vert i) = v then _ else 0) = 0; rw [dite_eq_right hi, mul_zero]]
        change 0 + _ • B.S.d (if h : (B.vert g) = v then _ else 0) = TwistCol.ent _ z g * B.e r
        rw [dite_eq_right hg, map_zero, smul_zero, add_zero, hz_left g hg, zero_mul]
    choose ur hur_mem hur_d using hpiece
    refine ⟨∑ r : Fin 8, ur r, Submodule.sum_mem _ fun r _ ↦ hur_mem r, ?_⟩
    rw [map_sum]; simp_rw [hur_d]
    have hsum1 : ∑ r : Fin 8, B.e r = (1 : B.S.A) := by
      change ∑ r : Fin 8, B.φ.toAlgebraHom (eP1 (withPin := true) R r) = 1
      rw [← map_sum, ← map_one B.φ.toAlgebraHom]
      congr 1; letI : Quiver.{0} (Fin 8) := p1DiagQuiver true; exact (one_def (k := R) (Q := Fin 8)).symm
    refine ent_ext _ (funext fun g ↦ ?_)
    rw [TwistCol.ent_sum, Finset.sum_apply]
    change ∑ r : Fin 8, TwistCol.ent _ z g * B.e r = _
    rw [← Finset.mul_sum, hsum1, mul_one]
  constructor
  · intro m y hy hyd
    let yA : B.S.A := regToTensorEquiv B.S y
    have hpiece : ∀ v : Fin 8, ∃ (zv : (TwistCol.module B.T).M) (hv' : B.S.A),
        zv ∈ (TwistCol.module B.T).grading m ∧
        (TwistCol.module B.T).d zv = 0 ∧
        hv' ∈ B.S.grading (m - 1) ∧
        B.S.d hv' = (∑ g : B.γ, B.π (B.vert g) g * TwistCol.ent B.T zv g) - B.e v * yA :=
      fun v ↦ hpi_surj v m (B.e v * yA) (by have h := SetLike.mul_mem_graded (B.e_spec v).mem hy; rwa [zero_add] at h)
        (by rw [← mul_assoc, (B.e_spec v).left])
        (by rw [show B.S.d (B.e v * yA) = B.S.d (B.e v) * yA + ((0 : ℤ).negOnePow : ℤ) • (B.e v * B.S.d yA) from
              B.S.leibniz 0 m _ _ (B.e_spec v).mem hy, B.e_d, zero_mul, zero_add,
          show B.S.d yA = 0 from hyd, mul_zero, smul_zero])
    choose zv hv' hzv_m hzv_d hhv_m hhv_d using hpiece
    refine ⟨pmSecFun B (∑ v : Fin 8, zv v), (regToTensorEquiv B.S).symm (∑ v : Fin 8, hv' v),
      pmSec_mem B (Submodule.sum_mem _ fun v _ ↦ hzv_m v),
      by rw [pmSec_d, map_sum, Finset.sum_eq_zero fun v _ ↦ hzv_d v]
         exact ent_ext _ (funext fun p ↦ by
           rcases p with ⟨⟨_ | _, _⟩, _⟩
           · exact tpt_zero_right _
           · rfl),
      show (∑ v : Fin 8, hv' v) ∈ B.S.grading (m - 1) from
        Submodule.sum_mem (B.S |>.grading (m - 1)) fun v _ ↦ hhv_m v, ?_⟩
    rw [pmQ1_sec]
    change B.S.d (∑ v : Fin 8, hv' v) = (∑ g : B.γ, B.π (B.vert g) g *
      TwistCol.ent B.T (∑ v : Fin 8, zv v) g) - yA
    have hsum1 : ∑ v : Fin 8, B.e v = (1 : B.S.A) := by
      change ∑ v : Fin 8, B.φ.toAlgebraHom (eP1 (withPin := true) R v) = 1
      rw [← map_sum, ← map_one B.φ.toAlgebraHom]
      congr 1; letI : Quiver.{0} (Fin 8) := p1DiagQuiver true; exact (one_def (k := R) (Q := Fin 8)).symm
    rw [map_sum]; simp_rw [hhv_d, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [TwistCol.ent_sum, Finset.sum_apply, Finset.mul_sum]
  · intro m x hx hxd ⟨y, hy, hyd⟩
    obtain ⟨h, hh_m, hh_d⟩ := pmQ2_homotopy_eq B x
    have hh_d' : (pmMod B).d h = pmSecFun B ((pmQ2 B).toFun x) - x := by
      have h0 : (⟨fun y ↦ match y.1.1 with
          | .inl _ => (0 : (p1AV B.S).A)
          | .inr β => ∑ g : B.γ, foxPM B β y.1.2 g (TwistCol.ent (pmData B) 0 ⟨(.inl (B.vert g), g), rfl⟩),
        fun y ↦ by rcases y with ⟨⟨_ | β, g'⟩, hy⟩; · exact mul_zero _
                   · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ foxPM_left B β g' g hy _⟩ :
        TwistCol.sub (pmData B)) = 0 :=
        ent_ext _ (funext (by
          rintro ⟨⟨_ | _, _⟩, _⟩
          · rfl
          · change ∑ g : B.γ, foxPM B _ _ g 0 = 0
            exact Finset.sum_eq_zero fun g _ ↦ map_zero _))
      rw [hh_d, hxd, h0, sub_zero]
    let z := (pmQ2 B).toFun x
    have hz_m : z ∈ (TwistCol.module B.T).grading (m + 1) := (pmQ2 B).map_grading _ _ hx
    have hz_d : (TwistCol.module B.T).d z = 0 := by
      have := congrArg (fun f : (pmMod B).M →ₗ[R] (bimMod B).M ↦ f x) (pmQ2 B).map_d
      change (pmQ2 B).toFun ((pmMod B).d x) = (bimMod B).d z at this
      rw [hxd, map_zero] at this; exact this.symm
    let wA : B.S.A := regToTensorEquiv B.S ((pmQ1 B P).toFun h + y)
    have hw_m : wA ∈ B.S.grading m := add_mem ((pmQ1 B P).map_grading _ _ (by
      simpa using hh_m (m + 1) hx)) hy
    have hdw : B.S.d wA = ∑ g : B.γ, B.π (B.vert g) g * TwistCol.ent B.T z g := by
      have hq1d := congrArg (fun f : (pmMod B).M →ₗ[R] (regPhiMod B).M ↦ f h) (pmQ1 B P).map_d
      change (pmQ1 B P).toFun ((pmMod B).d h) = (regPhiMod B).d ((pmQ1 B P).toFun h) at hq1d
      change (regPhiMod B).d ((pmQ1 B P).toFun h + y) = _
      rw [map_add, ← hq1d, hh_d', map_sub, hyd, sub_add_cancel, pmQ1_sec]; rfl
    have hpiece : ∀ v : Fin 8, ∃ uv : (TwistCol.module B.T).M,
        uv ∈ (TwistCol.module B.T).grading m ∧
        (TwistCol.module B.T).d uv =
          (⟨fun g ↦ if (B.vert g) = v then TwistCol.ent B.T z g else 0, fun g ↦ by
            by_cases hg : (B.vert g) = v
            · change B.T.f g * (if (B.vert g) = v then _ else 0) = (if (B.vert g) = v then _ else 0); rw [ite_eq_left hg, TwistCol.f_ent]
            · change B.T.f g * (if (B.vert g) = v then _ else 0) = (if (B.vert g) = v then _ else 0); rw [ite_eq_right hg, mul_zero]⟩ : TwistCol.sub B.T) :=
      fun v ↦ hpi_inj v m
        (⟨fun g ↦ if (B.vert g) = v then TwistCol.ent B.T z g else 0, fun g ↦ by
          by_cases hg : (B.vert g) = v
          · change B.T.f g * (if (B.vert g) = v then _ else 0) = (if (B.vert g) = v then _ else 0); rw [ite_eq_left hg, TwistCol.f_ent]
          · change B.T.f g * (if (B.vert g) = v then _ else 0) = (if (B.vert g) = v then _ else 0); rw [ite_eq_right hg, mul_zero]⟩ : TwistCol.sub B.T)
        (B.e v * wA)
        (fun g ↦ by change (if (B.vert g) = v then _ else 0) ∈ _; split_ifs; exacts [hz_m g, Submodule.zero_mem _])
        (fun g hg ↦ ite_eq_right hg)
        (ent_ext _ (funext fun g ↦ by
          rw [ent_d]; by_cases hg : (B.vert g) = v
          · have hdg := congrArg (fun a ↦ TwistCol.ent B.T a g) hz_d
            rw [ent_d] at hdg; refine (congrArg₂ (· + ·) ?_ ?_).trans hdg
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              change _ * (if (B.vert i) = v then _ else 0) = _
              by_cases hi : (B.vert i) = v
              · rw [ite_eq_left hi]
              · rw [ite_eq_right hi, mul_zero, B.delta_ne_vert (fun heq ↦ hi (heq.symm.trans hg)), zero_mul]
            · change _ • B.S.d (if (B.vert g) = v then _ else 0) = _; rw [ite_eq_left hg]
          · rw [Finset.sum_eq_zero fun i _ ↦ by
              change _ * (if (B.vert i) = v then _ else 0) = 0
              split_ifs with hi
              · rw [B.delta_ne_vert (fun heq ↦ hg (heq.trans hi)), zero_mul]
              · exact mul_zero _]
            change 0 + _ • B.S.d (if (B.vert g) = v then _ else 0) = 0
            rw [ite_eq_right hg, map_zero, smul_zero, add_zero]))
        (by simpa using SetLike.mul_mem_graded (B.e_spec v).mem hw_m)
        (by rw [← mul_assoc, (B.e_spec v).left])
        (by
          rw [B.S.leibniz 0 m _ _ (B.e_spec v).mem hw_m, B.e_d, zero_mul, zero_add,
            Int.negOnePow_zero, Units.val_one, one_zsmul, hdw, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          change B.e v * (B.π (B.vert g) g * _) = B.π (B.vert g) g * (if (B.vert g) = v then _ else 0)
          rw [← mul_assoc]; by_cases hg : (B.vert g) = v
          · rw [hg, B.π_left, ite_eq_left rfl]
          · rw [ite_eq_right hg, mul_zero, ← B.π_left (B.vert g) g, ← mul_assoc]
            have ho : B.e v * B.e (B.vert g) = 0 := by
              change B.φ.toAlgebraHom (eP1 (withPin := true) R v) *
                B.φ.toAlgebraHom (eP1 (withPin := true) R (B.vert g)) = 0
              rw [← map_mul]; letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
              rw [show eP1 (withPin := true) R v * eP1 (withPin := true) R (B.vert g) = 0 from
                vertexIdempotent_mul_vertexIdempotent_of_ne (Ne.symm hg), map_zero]
            rw [ho, zero_mul, zero_mul])
    choose uv huv_m huv_d using hpiece
    have hsum_d : (TwistCol.module B.T).d (∑ v : Fin 8, uv v) = z := by
      rw [map_sum]; simp_rw [huv_d]
      refine ent_ext _ (funext fun g ↦ ?_)
      rw [TwistCol.ent_sum, Finset.sum_apply, Finset.sum_eq_single (B.vert g) (fun v _ hv' ↦ by
          change (if (B.vert g) = v then _ else 0) = 0; exact ite_eq_right hv'.symm) (by simp)]
      change (if (B.vert g) = (B.vert g) then _ else 0) = _; exact ite_eq_left rfl
    refine ⟨pmSecFun B (∑ v : Fin 8, uv v) - h,
      sub_mem (pmSec_mem B (Submodule.sum_mem _ fun v _ ↦ huv_m v)) (by simpa using hh_m (m + 1) hx), ?_⟩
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
/-- **Master bridge:** an explicit `ProjBimMap` gives a strict `P1IdBimMap` whose vertex part is `B.η`. -/
theorem exists_idBimMap_of_proj (hB : ∀ v, IsAcyclic (cone (B.piMap v)))
    (P : ProjBimMap B) :
    ∃ BM : P1IdBimMap B.φ B.T B.ρ B.vert, BM.ηVert = B.η := by
  let Qd : TwistCol.Data (p1AV B.S) P1DiagIdx := TwistCol.push (p1EnvPush B.φ) (p1DiagResData R)
  let q1 := pmQ1 B P
  let q2 := pmQ2 B
  obtain ⟨hsurj, hinj⟩ := pmQ1_qi B hB P
  let aug (s : P1DiagIdx) : (regPhiMod B).M := match s with
    | .inl v => (regToTensorEquiv B.S).symm (B.e v)
    | .inr _ => 0
  have haug_d : ∀ α : Crossing.P1Arrow,
      ∑ t : P1DiagIdx, ((op (Qd.δ t (.inr α))) • (aug t)) = 0 := fun α ↦ by
    obtain ⟨l, rfl⟩ := p1LabelEquivArrow.surjective α
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun β _ ↦ smul_zero _, add_zero]
    simp_rw [show ∀ v : Fin 8, Qd.δ (.inl v) (.inr (p1LabelEquivArrow l)) =
        (if v = l.tgt then tpt (eP1 (withPin := true) R v) (B.img (p1ArrowElem R l)) else 0) -
        (if v = l.src then tpt (p1ArrowElem R l) (B.e v) else 0) from fun v ↦ by
          change (p1EnvPush B.φ).toAlgebraHom
            ((if v = l.tgt then Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R v) (p1ArrowElem R l) else 0) -
             (if v = l.src then Env.pt (p1PinFD R).toDGA (p1ArrowElem R l) (eP1 (withPin := true) R v) else 0)) = _
          rw [map_sub]; congr 1
          · by_cases hv' : v = l.tgt
            · rw [ite_eq_left hv', ite_eq_left hv']; exact p1EnvPush_pt B.φ _ _
            · rw [ite_eq_right hv', ite_eq_right hv']; exact map_zero _
          · by_cases hv' : v = l.src
            · rw [ite_eq_left hv', ite_eq_left hv']; exact p1EnvPush_pt B.φ _ _
            · rw [ite_eq_right hv', ite_eq_right hv']; exact map_zero _,
      op_sub, sub_smul, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single l.tgt (fun v _ hv' ↦ by rw [ite_eq_right hv', op_zero]; exact zero_rsmul (regPhiMod B) _) (by simp),
      Finset.sum_eq_single l.src (fun v _ hv' ↦ by rw [ite_eq_right hv', op_zero]; exact zero_rsmul (regPhiMod B) _) (by simp),
      ite_eq_left rfl, ite_eq_left rfl,
      regPhi_act_tpt B.φ (eP1_mem R l.tgt) (B.e_spec l.tgt).mem,
      regPhi_act_tpt B.φ (p1ArrowElem_mem l) (B.e_spec l.src).mem]
    simp only [zero_mul, mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, ← map_sub]
    congr 1
    rw [← B.img_mul, ← B.img_mul, ← B.img_mul, ← B.img_mul, eP1_mul_self_true, p1ArrowElem_left,
      p1ArrowElem_right, p1ArrowElem_right, sub_self]
  let h0 := B.h0
  have hh0_spec : ∀ v : Fin 8, B.h0 v ∈ B.S.grading (-1) ∧ B.e v * B.h0 v = B.h0 v ∧ B.h0 v * B.e v = B.h0 v := fun v ↦
    ⟨B.h0_mem v, B.h0_left v, B.h0_right v⟩
  have hstep : ∀ n : ℕ, ∃ (η : P1DiagIdx → (pmMod B).M) (k : P1DiagIdx → (regPhiMod B).M),
      (∀ v : Fin 8, η (.inl v) = pmSecFun B (B.η v)) ∧
      (∀ s, p1DiagRank s ≤ n → η s ∈ (pmMod B).grading (Qd.deg s)) ∧
      (∀ s, p1DiagRank s ≤ n → ((op (Qd.f s)) • (η s)) = η s) ∧
      (∀ s, p1DiagRank s ≤ n → (pmMod B).d (η s) =
        ∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (η t))) ∧
      (∀ s, p1DiagRank s ≤ n → k s ∈ (regPhiMod B).grading (Qd.deg s - 1)) ∧
      (∀ s, p1DiagRank s ≤ n → q1.toFun (η s) = aug s +
        (∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (k t))) + (regPhiMod B).d (k s)) := by
    intro n; induction n with
    | zero =>
      refine ⟨fun s ↦ match s with | .inl v => pmSecFun B (B.η v) | .inr _ => 0,
        fun s ↦ match s with | .inl v => (regToTensorEquiv B.S).symm (-h0 v) | .inr _ => 0,
        fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rintro (v | α) hr; · exact pmSec_mem B (B.η_mem v)
        · simp [p1DiagRank] at hr
      · rintro (v | α) hr
        · refine ent_ext _ (funext fun p ↦ ?_)
          rcases p with ⟨⟨w | β, g⟩, hg⟩
          · change tpt (eP1 (withPin := true) R w) (TwistCol.ent _ (B.η v) g) *
              (p1EnvPush B.φ).toAlgebraHom ((p1DiagResData R).f (.inl v)) = _
            rw [p1DiagResData_f, p1DiagLeftV, p1DiagRightV, p1EnvPush_pt]
            by_cases hwv : w = v
            · subst hwv
              rw [show (p1PinFD R).idem w = eP1 (withPin := true) R w from rfl,
                show B.φ.toAlgebraHom (eP1 (withPin := true) R w) = B.e w from rfl,
                show tpt (eP1 (withPin := true) R w) (TwistCol.ent B.T (B.η w) g) *
                    tpt (eP1 (withPin := true) R w) (B.e w) =
                    (((0 - B.T.deg g) * 0).negOnePow : ℤ) • tpt (eP1 (withPin := true) R w * eP1 (withPin := true) R w)
                      (TwistCol.ent B.T (B.η w) g * B.e w) from
                  tpt_mul_of_left_zero (eP1_mem R w) (B.η_mem w g) (eP1_mem R w) (B.e_spec w).mem,
                mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, eP1_mul_self_true]
              congr 1; exact (TwistCol.ent_smul _ _ _ g).symm.trans (congrArg (fun a ↦ TwistCol.ent _ a g) (B.η_right w))
            · rw [B.η_left v g (fun heq ↦ hwv (hg.symm.trans heq)), tpt_zero_right, zero_mul]
              change 0 = tpt (eP1 (withPin := true) R w) (TwistCol.ent _ (B.η v) g)
              rw [B.η_left v g (fun heq ↦ hwv (hg.symm.trans heq)), tpt_zero_right]
          · change (0 : (p1AV B.S).A) * _ = 0; exact zero_mul _
        · simp [p1DiagRank] at hr
      · rintro (v | α) hr
        · rw [pmSec_d, B.η_d]
          have hsec0 : pmSecFun B 0 = 0 := ent_ext _ (funext fun p ↦ by
            rcases p with ⟨⟨_ | _, _⟩, _⟩
            · exact tpt_zero_right _
            · rfl)
          rw [hsec0]; symm
          exact Finset.sum_eq_zero fun t _ ↦ by
            change ((op ((p1EnvPush B.φ).toAlgebraHom 0)) • _) = 0
            rw [map_zero, op_zero, zero_smul]
        · simp [p1DiagRank] at hr
      · rintro (v | α) hr
        · exact show (regToTensorEquiv B.S).symm (-h0 v) ∈ (regPhiMod B).grading (0 - 1) by
            rw [zero_sub]; exact neg_mem (hh0_spec v).1
        · simp [p1DiagRank] at hr
      · rintro (v | α) hr
        · have hsum0 : ∑ t : P1DiagIdx, HSMul.hSMul (β := (regPhiMod B).M) (op (Qd.δ t (.inl v))) (match t with | .inl w => (regToTensorEquiv B.S).symm (-h0 w) | .inr _ => (0 : (regPhiMod B).M)) = 0 :=
            Finset.sum_eq_zero fun t _ ↦ by
              rw [show Qd.δ t (.inl v) = 0 by
                change (p1EnvPush B.φ).toAlgebraHom ((p1DiagResData R).δ t (.inl v)) = 0
                rw [show (p1DiagResData R).δ t (.inl v) = 0 from rfl, map_zero], op_zero]
              exact zero_rsmul (regPhiMod B) _
          rw [pmQ1_sec]
          change (regToTensorEquiv B.S).symm _ = (regToTensorEquiv B.S).symm (B.e v) +
            (∑ t : P1DiagIdx, _) + (regToTensorEquiv B.S).symm (B.S.d (-h0 v))
          rw [hsum0, add_zero]
          change (regToTensorEquiv B.S).symm _ = (regToTensorEquiv B.S).symm (B.e v + B.S.d (-h0 v))
          congr 1; rw [map_neg, ← sub_eq_add_neg, ← eq_sub_of_add_eq (B.π_η v)]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          by_cases hg : (B.vert g) = v
          · rw [hg]
          · rw [B.η_left v g hg, mul_zero, mul_zero]
        · simp [p1DiagRank] at hr
    | succ n ih =>
      obtain ⟨η, k, hη0, hηm, hηf, hηd, hkm, hkh⟩ := ih
      have hlift : ∀ s : P1DiagIdx, p1DiagRank s = n + 1 →
          ∃ (u : (pmMod B).M) (ks : (regPhiMod B).M),
            u ∈ (pmMod B).grading (Qd.deg s) ∧
            ((op (Qd.f s)) • u) = u ∧
            (pmMod B).d u = ∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (η t)) ∧
            ks ∈ (regPhiMod B).grading (Qd.deg s - 1) ∧
            q1.toFun u = aug s + (∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (k t))) + (regPhiMod B).d ks := by
        intro s hrs
        have hlt : ∀ t : P1DiagIdx, Qd.δ t s ≠ 0 → p1DiagRank t ≤ n := fun t ht ↦ by
          have := p1DiagRank_lt_of_delta_ne (fun h0 ↦ ht (by change (p1EnvPush B.φ).toAlgebraHom _ = 0; rw [h0, map_zero]))
          omega
        let a : (pmMod B).M := ∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (η t))
        let b : (regPhiMod B).M := ∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (k t))
        have ha_m : a ∈ (pmMod B).grading (Qd.deg s + 1) := Submodule.sum_mem _ fun t _ ↦ by
          by_cases ht : Qd.δ t s = 0
          · rw [ht, op_zero, zero_smul]; exact Submodule.zero_mem _
          · have h := (pmMod B).smul_mem _ _ _ _ (hηm t (hlt t ht)) (Qd.δ_mem t s)
            convert h using 2; ring
        have ha_d : (pmMod B).d a = 0 := by
          dsimp only [a]; rw [map_sum]
          have hterm : ∀ t : P1DiagIdx, (pmMod B).d (((op (Qd.δ t s)) • (η t))) =
              (∑ u : P1DiagIdx, ((op (Qd.δ u t * Qd.δ t s)) • (η u))) +
              sgn Qd t • ((op ((p1AV B.S).d (Qd.δ t s))) • (η t)) := fun t ↦ by
            by_cases ht : Qd.δ t s = 0
            · rw [ht, op_zero, zero_smul, map_zero, map_zero, op_zero,
                zero_smul, smul_zero, add_zero]
              exact (Finset.sum_eq_zero fun u _ ↦ by rw [mul_zero, op_zero, zero_smul]).symm
            · rw [(pmMod B).leibniz _ _ _ _ (hηm t (hlt t ht)) (Qd.δ_mem t s), hηd t (hlt t ht),
                Finset.smul_sum]
              congr 1; exact Finset.sum_congr rfl fun u _ ↦ by rw [← mul_smul, ← op_mul]
          simp_rw [hterm, Finset.sum_add_distrib]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          rw [show (∑ t, ((op (Qd.δ u t * Qd.δ t s)) • (η u))) +
                sgn Qd u • ((op ((p1AV B.S).d (Qd.δ u s))) • (η u)) =
                ((op ((∑ t, Qd.δ u t * Qd.δ t s) + sgn Qd u • (p1AV B.S).d (Qd.δ u s))) • (η u)) by
              rw [op_add, add_smul, op_sum, Finset.sum_smul, op_zsmul, smul_assoc],
            Qd.mc u s, op_zero, zero_smul]
        have hb_m : b ∈ (regPhiMod B).grading (Qd.deg s) := Submodule.sum_mem _ fun t _ ↦ by
          by_cases ht : Qd.δ t s = 0
          · rw [ht, op_zero, zero_smul]; exact Submodule.zero_mem _
          · have h := (regPhiMod B).smul_mem _ _ _ _ (hkm t (hlt t ht)) (Qd.δ_mem t s)
            convert h using 2; ring
        have haug_s : aug s = 0 ∧ ∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (aug t)) = 0 := by
          rcases s with v | α
          · simp [p1DiagRank] at hrs
          · exact ⟨rfl, haug_d α⟩
        have hb_d : (regPhiMod B).d b = q1.toFun a := by
          dsimp only [a, b]; rw [map_sum, map_sum]
          have hl : ∀ t : P1DiagIdx, (regPhiMod B).d (((op (Qd.δ t s)) • (k t))) =
              ((op (Qd.δ t s)) • ((regPhiMod B).d (k t))) +
              (((Qd.deg t - 1).negOnePow : ℤ)) • ((op ((p1AV B.S).d (Qd.δ t s))) • (k t)) := fun t ↦ by
            by_cases ht : Qd.δ t s = 0
            · rw [ht, op_zero, zero_rsmul (regPhiMod B), map_zero, map_zero, op_zero]
              simp only [zero_rsmul (regPhiMod B), map_zero, smul_zero, add_zero]
            · exact (regPhiMod B).leibniz _ _ _ _ (hkm t (hlt t ht)) (Qd.δ_mem t s)
          have hr : ∀ t : P1DiagIdx, q1.toFun (((op (Qd.δ t s)) • (η t))) =
              ((op (Qd.δ t s)) • (aug t)) +
              (∑ u : P1DiagIdx, ((op (Qd.δ u t * Qd.δ t s)) • (k u))) +
              ((op (Qd.δ t s)) • ((regPhiMod B).d (k t))) := fun t ↦ by
            rw [q1.map_smul]; by_cases ht : Qd.δ t s = 0
            · rw [ht, op_zero, zero_rsmul (regPhiMod B), zero_rsmul (regPhiMod B), zero_rsmul (regPhiMod B),
                zero_add, add_zero]
              exact (Finset.sum_eq_zero fun u _ ↦ by rw [mul_zero, op_zero, zero_rsmul (regPhiMod B)]).symm
            · rw [hkh t (hlt t ht), smul_add, smul_add, Finset.smul_sum]
              congr 2; exact Finset.sum_congr rfl fun u _ ↦ by
                rw [← mul_smul, ← op_mul]
          simp_rw [hl, hr, Finset.sum_add_distrib]
          rw [haug_s.2, zero_add, Finset.sum_comm (s := Finset.univ)]
          rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hmc : sgn Qd u • (p1AV B.S).d (Qd.δ u s) = -(∑ t, Qd.δ u t * Qd.δ t s) :=
            eq_neg_of_add_eq_zero_right (Qd.mc u s)
          have hsgn : ((Qd.deg u - 1).negOnePow : ℤ) = -sgn Qd u := by
            rw [sgn, show Qd.deg u - 1 = Qd.deg u + (-1) by ring, Int.negOnePow_add, Int.negOnePow_neg,
              Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
          rw [hsgn, neg_zsmul,
            show (sgn Qd u : ℤ) • ((op ((p1AV B.S).d (Qd.δ u s))) • (k u)) =
              ((sgn Qd u : ℤ) • op ((p1AV B.S).d (Qd.δ u s))) • (k u) from (smul_assoc _ _ _).symm,
            ← op_zsmul, hmc, op_neg, neg_smul, neg_neg, op_sum, Finset.sum_smul]
        obtain ⟨u₀, ks₀, hu₀_m, hks₀_m, hu₀_d, hks₀_d⟩ := dgm_lift_of_qi q1 hsurj hinj ha_m ha_d hb_m hb_d
        refine ⟨((op (Qd.f s)) • u₀),
          ((op (Qd.f s)) • ks₀),
          by have h := (pmMod B).smul_mem _ _ _ _ hu₀_m (Qd.f_mem s); rwa [add_zero] at h,
          by rw [← mul_smul, ← op_mul, Qd.f_idem],
          by rw [(pmMod B).leibniz _ 0 _ _ hu₀_m (Qd.f_mem s), Qd.f_d, op_zero,
                zero_smul, smul_zero, add_zero, hu₀_d]
             dsimp only [a]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by
               rw [← mul_smul, ← op_mul, Qd.δ_right],
          by have h := (regPhiMod B).smul_mem _ _ _ _ hks₀_m (Qd.f_mem s); rwa [add_zero] at h,
          by rw [q1.map_smul, (regPhiMod B).leibniz _ 0 _ _ hks₀_m (Qd.f_mem s), Qd.f_d, op_zero,
                zero_smul, smul_zero, add_zero, haug_s.1, zero_add]
             have hfb : HSMul.hSMul (β := (regPhiMod B).M) (op (Qd.f s)) b = b := by
               change HSMul.hSMul (β := (regPhiMod B).M) (op (Qd.f s)) (∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (k t))) = _
               rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by
                 rw [← mul_smul, ← op_mul, Qd.δ_right]
             rw [show (∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (k t))) = b from rfl, ← hfb, ← smul_add, eq_add_of_sub_eq hks₀_d, add_comm]⟩
      classical
      let η' (s : P1DiagIdx) : (pmMod B).M :=
        if hs : p1DiagRank s = n + 1 then (hlift s hs).choose else η s
      let k' (s : P1DiagIdx) : (regPhiMod B).M :=
        if hs : p1DiagRank s = n + 1 then (hlift s hs).choose_spec.choose else k s
      have hsum_eq : ∀ s, p1DiagRank s ≤ n + 1 →
          (∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (η' t))) =
            ∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (η t)) := fun s hs ↦
        Finset.sum_congr rfl fun t _ ↦ by
          by_cases ht : Qd.δ t s = 0
          · rw [ht, op_zero, zero_rsmul, zero_rsmul]
          · have hlt := p1DiagRank_lt_of_delta_ne (fun h0 ↦ ht (by change (p1EnvPush B.φ).toAlgebraHom _ = 0; rw [h0, map_zero]))
            dsimp only [η']; rw [dite_eq_right (by omega)]
      have hsum_k : ∀ s, p1DiagRank s ≤ n + 1 →
          (∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (k' t))) =
            ∑ t : P1DiagIdx, ((op (Qd.δ t s)) • (k t)) := fun s hs ↦
        Finset.sum_congr rfl fun t _ ↦ by
          by_cases ht : Qd.δ t s = 0
          · rw [ht, op_zero, zero_rsmul, zero_rsmul]
          · have hlt := p1DiagRank_lt_of_delta_ne (fun h0 ↦ ht (by change (p1EnvPush B.φ).toAlgebraHom _ = 0; rw [h0, map_zero]))
            dsimp only [k']; rw [dite_eq_right (by omega)]
      refine ⟨η', k',
        fun v ↦ by dsimp only [η']; rw [dite_eq_right (by simp [p1DiagRank]), hη0 v],
        fun s hs ↦ by dsimp only [η']; split_ifs with h; exacts [(hlift s h).choose_spec.choose_spec.1, hηm s (by omega)],
        fun s hs ↦ by dsimp only [η']; split_ifs with h; exacts [(hlift s h).choose_spec.choose_spec.2.1, hηf s (by omega)],
        fun s hs ↦ by rw [hsum_eq s hs]; dsimp only [η']; split_ifs with h; exacts [(hlift s h).choose_spec.choose_spec.2.2.1, hηd s (by omega)],
        fun s hs ↦ by dsimp only [k']; split_ifs with h; exacts [(hlift s h).choose_spec.choose_spec.2.2.2.1, hkm s (by omega)],
        fun s hs ↦ by rw [hsum_k s hs]; dsimp only [η', k']; split_ifs with h; exacts [(hlift s h).choose_spec.choose_spec.2.2.2.2, hkh s (by omega)]⟩
  obtain ⟨η, _, hη0, hηm, hηf, hηd, _, _⟩ := hstep 4
  let ηLab (l : P1Label) : (TwistCol.module B.T).M := q2.toFun (η (.inr (p1LabelEquivArrow l)))
  have hηv : ∀ v : Fin 8, q2.toFun (η (.inl v)) = B.η v := fun v ↦ by
    rw [hη0 v]; exact pmQ2_sec B _
  have hcut : ∀ l : P1Label,
      p1EnvAct B.φ B.T B.ρ
        (Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R l.tgt) (eP1 (withPin := true) R l.src)) (ηLab l) = ηLab l :=
    fun l ↦ by
      have hf := congrArg q2.toFun (hηf (.inr (p1LabelEquivArrow l)) (p1DiagRank_le_four _))
      rwa [q2.map_smul, show Qd.f (.inr (p1LabelEquivArrow l)) =
        (p1EnvPush B.φ).toAlgebraHom
          (Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R l.tgt) (eP1 (withPin := true) R l.src)) from by
          change (p1EnvPush _).toAlgebraHom ((p1DiagResData R).f _) = _; rw [p1DiagResData_f]; rfl] at hf
  have hcutL : ∀ (l : P1Label) (g : B.γ), (B.vert g) ≠ l.tgt → TwistCol.ent B.T (ηLab l) g = 0 :=
    fun l g hg ↦ by
      have hc := hcut l
      rw [p1EnvAct_pt B.φ B.T B.ρ (eP1_mem R l.tgt) (eP1_mem R l.src)
        (q2.map_grading _ _ (hηm _ (p1DiagRank_le_four _))), zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at hc
      have hcg := congrArg (fun a ↦ TwistCol.ent B.T a g) hc
      change TwistCol.ent B.T (op (B.φ.toAlgebraHom (eP1 (withPin := true) R l.src)) •
        TwistEnd.mulVec B.T (B.ρ.toAlgebraHom (eP1 (withPin := true) R l.tgt)) (ηLab l)) g = _ at hcg
      rw [TwistCol.ent_smul, TwistEnd.ent_mulVec, Finset.sum_eq_zero fun gm _ ↦ by
        rw [B.hρ l.tgt g gm, ite_eq_right (fun h ↦ hg h.2), zero_mul], zero_mul] at hcg
      exact hcg.symm
  have hcutR : ∀ l : P1Label,
      ((op (B.e l.src)) • (ηLab l)) = ηLab l := fun l ↦ by
    have hc := hcut l
    rw [p1EnvAct_pt B.φ B.T B.ρ (eP1_mem R l.tgt) (eP1_mem R l.src)
      (q2.map_grading _ _ (hηm _ (p1DiagRank_le_four _))), zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at hc
    rw [show TwistEnd.mulVec B.T (B.ρ.toAlgebraHom (eP1 (withPin := true) R l.tgt)) (ηLab l) = ηLab l from
      ent_ext _ (funext fun g ↦ by
        rw [TwistEnd.ent_mulVec, Finset.sum_eq_single g (fun gm _ hgm ↦ by
          rw [B.hρ l.tgt g gm, ite_eq_right (fun h ↦ hgm h.1.symm), zero_mul]) (by simp),
          B.hρ l.tgt g g]
        by_cases hg : (B.vert g) = l.tgt
        · rw [ite_eq_left ⟨rfl, hg⟩, TwistCol.f_ent]
        · rw [ite_eq_right (fun h ↦ hg h.2), zero_mul, hcutL l g hg])] at hc
    exact hc
  let BSP := P1IdBimMap.ofLabels B.φ B.T B.ρ B.vert
    (B.η) (B.η_mem) (B.η_left)
    (B.η_right) (B.η_d)
    ηLab (fun l ↦ q2.map_grading _ _ (hηm (.inr (p1LabelEquivArrow l)) (p1DiagRank_le_four _)))
    hcutL hcutR (fun l ↦ by
      have hd := congrArg q2.toFun (hηd (.inr (p1LabelEquivArrow l)) (p1DiagRank_le_four _))
      have hq2d := congrArg (fun f : (pmMod B).M →ₗ[R] (bimMod B).M ↦ f (η (.inr (p1LabelEquivArrow l)))) q2.map_d
      change q2.toFun ((pmMod B).d _) = (bimMod B).d (ηLab l) at hq2d
      rw [hq2d, map_sum, Fintype.sum_sum_type] at hd
      simp_rw [q2.map_smul, hηv] at hd
      change (bimMod B).d (ηLab l) = _
      rw [hd]
      have hV : ∑ v : Fin 8, HSMul.hSMul (β := (bimMod B).M) (op (Qd.δ (.inl v) (.inr (p1LabelEquivArrow l))))
            (B.η v) =
          ((op (B.img (p1ArrowElem R l))) • (B.η l.tgt)) -
          TwistEnd.mulVec B.T (B.ρ.toAlgebraHom (p1ArrowElem R l)) (B.η l.src) := by
        simp_rw [show ∀ v : Fin 8, HSMul.hSMul (β := (bimMod B).M) (op (Qd.δ (.inl v) (.inr (p1LabelEquivArrow l))))
            (B.η v) =
            p1EnvAct B.φ B.T B.ρ
              ((if v = l.tgt then Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R v) (p1ArrowElem R l) else 0) -
               (if v = l.src then Env.pt (p1PinFD R).toDGA (p1ArrowElem R l) (eP1 (withPin := true) R v) else 0))
              (B.η v) from fun _ ↦ rfl,
          p1EnvAct_sub_left, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single l.tgt (fun v _ hv' ↦ by rw [ite_eq_right hv', p1EnvAct_zero_left]) (by simp),
            ite_eq_left rfl, p1EnvAct_pt _ _ _ (eP1_mem R l.tgt) (p1ArrowElem_mem l) (B.η_mem l.tgt),
            zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
          congr 1; exact ent_ext _ (funext fun g ↦ by
            rw [TwistEnd.ent_mulVec, Finset.sum_eq_single g (fun gm _ hgm ↦ by
              rw [B.hρ l.tgt g gm, ite_eq_right (fun h ↦ hgm h.1.symm), zero_mul]) (by simp),
              B.hρ l.tgt g g]
            by_cases hg : (B.vert g) = l.tgt
            · rw [ite_eq_left ⟨rfl, hg⟩, TwistCol.f_ent]
            · rw [ite_eq_right (fun h ↦ hg h.2), zero_mul, B.η_left l.tgt g hg])
        · rw [Finset.sum_eq_single l.src (fun v _ hv' ↦ by rw [ite_eq_right hv', p1EnvAct_zero_left]) (by simp),
            ite_eq_left rfl, p1EnvAct_pt _ _ _ (p1ArrowElem_mem l) (eP1_mem R l.src) (B.η_mem l.src),
            mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
          refine ent_ext _ (funext fun g ↦ ?_)
          change TwistCol.ent B.T (op (B.φ.toAlgebraHom (eP1 (withPin := true) R l.src)) •
            TwistEnd.mulVec B.T (B.ρ.toAlgebraHom (p1ArrowElem R l)) (B.η l.src)) g = _
          rw [TwistCol.ent_smul, TwistEnd.ent_mulVec, Finset.sum_mul]
          refine (Finset.sum_congr rfl fun gm _ ↦ by
            rw [mul_assoc, (TwistCol.ent_smul _ _ _ gm).symm.trans (congrArg (fun a ↦ TwistCol.ent _ a gm) (B.η_right l.src))]).trans ?_
          exact (TwistEnd.ent_mulVec _ _ _ g).symm
      rw [hV]
      refine (show ∀ a b c : (bimMod B).M, b = -c → a + b = a - c from fun _ _ _ h ↦ by rw [h, sub_eq_add_neg]) _ _ _ ?_
      change ∑ x, _ = -(∑ x, _)
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun β _ ↦ by
        change p1EnvAct B.φ B.T B.ρ (-_) _ = _
        rw [p1EnvAct_neg_left]; congr 2; obtain ⟨l', rfl⟩ := p1LabelEquivArrow.surjective β; rw [Equiv.symm_apply_apply])
  exact ⟨BSP, rfl⟩

end Bridge

end IntegralARC.ProjectiveLine.Bridge

