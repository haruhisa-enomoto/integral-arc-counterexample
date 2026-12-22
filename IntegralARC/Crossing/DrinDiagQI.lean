/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.DiagLift
public import IntegralARC.Kernel.MatrixQI

/-! # Drinfeld Base-Change Quasi-Isomorphism for Quiver Diagonal Resolutions

Over an arbitrary commutative ring `(R : Type) [CommRing R]`, proves
`drinQuiverDiag_aug_quasiIso`: for any finite quiver DG presentation `D` and finite family
`T : ι → DrinfeldTest D`, the pushed-forward diagonal resolution
`TwistCol.push (envMap (drinHom T)) (quiverDiagData D)` embeds into
`quiverDiagMod (drinData T)` as a quasi-isomorphism, via the explicit right-sided contracting
homotopy `σ` on the `DrinArrow` coordinates:
`(σ x)_{k, a, b} = (-1)^{deg_k a} • ∑ c, pt 1 (drinGen T k b c) * x_{k, a, c}`.

Composing with `quiverDiagAug_quasiIso (drinData T)` yields `DGMQuasiIso` for
`drinQuiverDiagAug D T`. Also exports Fox-derivative naturality lemmas (`foxDeriv_map_arrow`,
`foxDeriv_map_arrow_eq_zero`) and small `Env` / `TwistBim` helper lemmas used by
`IntegralARC.Crossing.DiagLiftProof`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory TauCeti TauCeti.PathAlgebra MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.Line IntegralARC.Kernel IntegralARC.Kernel.Env
  IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) dlpAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) dlpModModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) dlpModRModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module A.Aᵐᵒᵖ M.M := M.rmodule

/-! ## Section 0: Small reusable `Env` and sign helpers -/

section Helpers

variable {R : Type} [CommRing R]

lemma dlp_negOnePow_eq {a b : ℤ} (h : Even (a - b)) :
    (a.negOnePow : ℤ) = (b.negOnePow : ℤ) :=
  negOnePow_val_eq_of_even_sub h

lemma dlp_negOnePow_sq (n : ℤ) : (n.negOnePow : ℤ) * (n.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

lemma dlp_negOnePow_add (a b : ℤ) :
    ((a + b).negOnePow : ℤ) = (a.negOnePow : ℤ) * (b.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Units.val_mul]

private lemma dlp_neg_negOnePow (n : ℤ) : -((n.negOnePow : ℤ)) = ((n + 1).negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]

private lemma dlp_negOnePow_smul_sq {M : Type*} [AddCommGroup M] (n : ℤ) (x : M) :
    (n.negOnePow : ℤ) • ((n.negOnePow : ℤ) • x) = x := by
  rw [smul_smul, dlp_negOnePow_sq, one_zsmul]

lemma dlp_envMap_pt {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (r s : A.A) : (envMap φ).toAlgebraHom (pt A r s) = pt B (φ.toAlgebraHom r) (φ.toAlgebraHom s) := by
  change Env.liftE A
    ((Env.ptL B).compl₁₂ φ.toAlgebraHom.toLinearMap φ.toAlgebraHom.toLinearMap) (pt A r s) = _
  rw [Env.liftE_pt]; rfl

lemma dlp_envMap_comp {A B C : DifferentialGradedAlgebra.{0, 0} R}
    (ψ : B.Hom C) (φ : A.Hom B) (u : (E A).A) :
    (envMap (ψ.comp φ)).toAlgebraHom u =
      (envMap ψ).toAlgebraHom ((envMap φ).toAlgebraHom u) := by
  induction u using Env.induction_pt A with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt _ _ r s _ _ => simp only [dlp_envMap_pt]; rfl

private lemma dlp_pt_mul_pt_zero {A : DifferentialGradedAlgebra.{0, 0} R}
    (r s : A.A) {e e' : A.A} (he : e ∈ A.grading 0) (he' : e' ∈ A.grading 0) :
    pt A r s * pt A e e' = pt A (e * r) (s * e') := by
  induction r using DirectSum.Decomposition.inductionOn A.grading with
  | zero => rw [pt_zero_left, zero_mul, mul_zero, pt_zero_left]
  | add r₁ r₂ h₁ h₂ => rw [pt_add_left, add_mul, h₁, h₂, mul_add, pt_add_left]
  | @homogeneous p r =>
  induction s using DirectSum.Decomposition.inductionOn A.grading with
  | zero => rw [pt_zero_right, zero_mul, zero_mul, pt_zero_right]
  | add s₁ s₂ h₁ h₂ => rw [pt_add_right, add_mul, h₁, h₂, add_mul, pt_add_right]
  | @homogeneous q s =>
    rw [pt_mul A r.2 s.2 he he']
    simp

private lemma dlp_pt_neg_left {A : DifferentialGradedAlgebra.{0, 0} R} (r s : A.A) :
    pt A (-r) s = -pt A r s := by
  simpa using pt_zsmul_left A (-1) r s

private lemma dlp_pt_neg_right {A : DifferentialGradedAlgebra.{0, 0} R} (r s : A.A) :
    pt A r (-s) = -pt A r s := by
  simpa using pt_zsmul_right A (-1) r s

private lemma dlp_pt_d_one_left {A : DifferentialGradedAlgebra.{0, 0} R} (s : A.A) :
    (E A).d (pt A 1 s) = pt A 1 (A.d s) := by
  rw [pt_d A (SetLike.one_mem_graded A.grading), A.d_one, pt_zero_left, zero_add,
    Int.negOnePow_zero, Units.val_one, one_zsmul]

lemma dlp_envMult_pt {A : DifferentialGradedAlgebra.{0, 0} R} (r s : A.A) :
    envMult A (pt A r s) = r * s := by
  simp [envMult, Env.liftE_pt]

private lemma dlp_envMult_envMap {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (u : (E A).A) :
    envMult B ((envMap φ).toAlgebraHom u) = φ.toAlgebraHom (envMult A u) := by
  induction u using Env.induction_pt A with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt _ _ r s _ _ => simp only [dlp_envMap_pt, dlp_envMult_pt, map_mul]

lemma dlp_regToTensor_left_smul_pt {U : DifferentialGradedAlgebra.{0, 0} R}
    {p q : ℤ} {u a : U.A} (hu : u ∈ U.grading p) (ha : a ∈ U.grading q) :
    regToTensorEquiv U (bimLMul (regΔ U) q u ((regToTensorEquiv U).symm a)) = u * a := by
  rw [bimLMul_of_mem (regΔ U) hu, map_zsmul]
  have hl := regToTensor_left_smul U ⟨u, hu⟩
    ⟨(regToTensorEquiv U).symm a, regToTensorEquiv_symm_mem U ha⟩
  have hl' : op (Env.pt U u 1) • (regToTensorEquiv U).symm a =
      ((p * q).negOnePow : ℤ) • (regToTensorEquiv U).symm (u * a) := by
    simpa [Env.pt_def, Env.lo, GradedTensorProduct.tmul, Units.smul_def] using hl
  rw [hl', map_zsmul, LinearEquiv.apply_symm_apply, mul_comm q p, dlp_negOnePow_smul_sq]

lemma dlp_regToTensor_right_smul_pt {U : DifferentialGradedAlgebra.{0, 0} R}
    (a v : U.A) :
    regToTensorEquiv U (bimRMul (regΔ U) ((regToTensorEquiv U).symm a) v) = a * v := by
  rw [bimRMul]
  have hr := congrArg (regToTensorEquiv U)
    (regToTensor_right_smul U v ((regToTensorEquiv U).symm a))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hr
  simpa [Env.pt_def, Env.lo_one, GradedTensorProduct.tmul] using hr

private lemma dlp_envMult_mul_pt {A : DifferentialGradedAlgebra.{0, 0} R} (u e : (E A).A) :
    (regToTensorEquiv A).symm (envMult A (u * e)) =
      op e • (regToTensorEquiv A).symm (envMult A u) := by
  induction u using Env.induction_pt A generalizing e with
  | h0 => rw [zero_mul, map_zero, map_zero, smul_zero]
  | hadd u₁ u₂ h₁ h₂ =>
    rw [add_mul, map_add, map_add, map_add]
    exact (congrArg₂ (· + ·) (h₁ e) (h₂ e)).trans (smul_add _ _ _).symm
  | hpt p₁ q₁ r₁ s₁ hr₁ hs₁ =>
  induction e using Env.induction_pt A with
  | h0 => rw [mul_zero, map_zero, map_zero, op_zero, zero_smul]
  | hadd e₁ e₂ h₁ h₂ =>
    rw [mul_add, map_add, map_add, h₁, h₂]
    exact (add_smul (op e₁) (op e₂) _).symm
  | hpt p₂ q₂ r₂ s₂ hr₂ hs₂ =>
    apply (regToTensorEquiv A).injective
    rw [LinearEquiv.apply_symm_apply, pt_mul A hr₁ hs₁ hr₂ hs₂, Units.smul_def, map_zsmul,
      dlp_envMult_pt, dlp_envMult_pt,
      show pt A r₂ s₂ = pt A r₂ 1 * pt A 1 s₂ by rw [pt_mul_pt_one, one_mul],
      op_mul, mul_smul]
    have hL : op (pt A r₂ 1) • (regToTensorEquiv A).symm (r₁ * s₁) =
        (regToTensorEquiv A).symm (((p₂ * (p₁ + q₁)).negOnePow : ℤ) • (r₂ * (r₁ * s₁))) := by
      apply (regToTensorEquiv A).injective
      rw [LinearEquiv.apply_symm_apply]
      have hl := dlp_regToTensor_left_smul_pt hr₂ (SetLike.mul_mem_graded hr₁ hs₁)
      rw [bimLMul_of_mem (regΔ A) hr₂, map_zsmul] at hl
      have hl' := congrArg (((p₂ * (p₁ + q₁)).negOnePow : ℤ) • ·) hl
      dsimp only at hl'
      rw [mul_comm (p₁ + q₁) p₂, dlp_negOnePow_smul_sq] at hl'
      exact hl'
    rw [hL, show op (pt A 1 s₂) • _ = bimRMul (regΔ A) _ s₂ from rfl,
      dlp_regToTensor_right_smul_pt, smul_mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    congr 1; exact dlp_negOnePow_eq ⟨0, by ring⟩

private lemma dlp_envMult_mem {A : DifferentialGradedAlgebra.{0, 0} R} {m : ℤ} {u : (E A).A}
    (hu : u ∈ (E A).grading m) : envMult A u ∈ A.grading m := by
  change u ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra A) A m at hu
  refine Submodule.span_induction (p := fun z _ ↦ envMult A z ∈ A.grading m)
    ?_ (by simp)
    (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun c z _ hz ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hz) hu
  rintro _ ⟨p, q, r', s, hr', hs, rfl, rfl⟩
  obtain ⟨r, rfl⟩ := (lo A).surjective r'
  have hr : r ∈ A.grading p := by
    have := ((opposite R A).mem_grading_iff p (lo A r)).mp hr'
    rwa [equiv_lo] at this
  change envMult A (pt A r s) ∈ A.grading (p + q)
  rw [dlp_envMult_pt]
  exact SetLike.mul_mem_graded hr hs

private lemma dlp_envMult_d {A : DifferentialGradedAlgebra.{0, 0} R} (u : (E A).A) :
    envMult A ((E A).d u) = A.d (envMult A u) := by
  induction u using Env.induction_pt A with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt p q r s hr hs =>
    rw [pt_d A hr s, map_add, map_zsmul, dlp_envMult_pt, dlp_envMult_pt, dlp_envMult_pt,
      A.leibniz p q r s hr hs]

private lemma dlp_dgmQuasiIso_of_quasiIso {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (g : M ⟶ N)
    (hg : QuasiIso ((forgetToCochainComplex A).map g)) : DGMQuasiIso g := by
  have hcl := (cone_lift g).mp hg
  constructor
  · intro m y hy hdy
    obtain ⟨a, ha, b, hb, hda, hfa⟩ :=
      hcl m 0 (Submodule.zero_mem _) y hy (map_zero _) (by rw [map_zero, hdy])
    refine ⟨a, b, ha, hda, hb, ?_⟩
    rw [hfa]; abel
  · intro m x hx hdx ⟨y, hy, hdy⟩
    obtain ⟨a, ha, _, _, hda, _⟩ := hcl m x hx y hy hdx hdy.symm
    exact ⟨a, ha, hda⟩

private lemma dlp_dgmQuasiIso_comp {A : DifferentialGradedAlgebra.{0, 0} R}
    {L M N : DifferentialGradedModule.{0, 0, 0} A}
    {f : L ⟶ M} {g : M ⟶ N} (hg : DGMQuasiIso g) (hf : DGMQuasiIso f) :
    DGMQuasiIso (f ≫ g) := by
  constructor
  · intro m z hz hdz
    obtain ⟨y, k, hy, hdy, hk, hdk⟩ := hg.1 m z hz hdz
    obtain ⟨x, h, hx, hdx, hh, hdh⟩ := hf.1 m y hy hdy
    refine ⟨x, k + g.toFun h, hx, hdx, add_mem hk (g.map_grading _ _ hh), ?_⟩
    have hgd : N.d (g.toFun h) = g.toFun (M.d h) := (LinearMap.congr_fun g.map_d h).symm
    rw [map_add, hdk, hgd, hdh, map_sub]
    change g.toFun y - z + (g.toFun (f.toFun x) - g.toFun y) = g.toFun (f.toFun x) - z
    abel
  · intro m x hx hdx ⟨z, hz, hdz⟩
    have hdfd : M.d (f.toFun x) = 0 := by
      have hd := LinearMap.congr_fun f.map_d x
      simp only [LinearMap.comp_apply] at hd
      rw [← hd, hdx, map_zero]
    obtain ⟨y, hy, hdy⟩ := hg.2 m (f.toFun x) (f.map_grading _ _ hx) hdfd ⟨z, hz, hdz⟩
    exact hf.2 m x hx hdx ⟨y, hy, hdy⟩

private lemma dlp_dga_d_mul_left {A : DifferentialGradedAlgebra.{0, 0} R}
    {p : ℤ} {a : A.A} (ha : a ∈ A.grading p) (b : A.A) :
    A.d (a * b) = A.d a * b + (p.negOnePow : ℤ) • (a * A.d b) := by
  induction b using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp [mul_zero, map_zero]
  | add b₁ b₂ h₁ h₂ => simp only [mul_add, map_add, smul_add, h₁, h₂]; abel
  | @homogeneous q b => exact A.leibniz p q a b.1 ha b.2

lemma dlp_twistEnd_val_zsmul {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (c : ℤ) (P : (TwistEnd.dga data).A) (j l : α) :
    TwistEnd.val data (c • P) j l = c • TwistEnd.val data P j l := rfl

lemma dlp_twistEnd_val_mul {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (P Q : (TwistEnd.dga data).A) (j l : α) :
    TwistEnd.val data (P * Q) j l = ∑ i, TwistEnd.val data P j i * TwistEnd.val data Q i l := rfl

lemma dlp_twistEnd_val_d {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    {p : ℤ} {P : TwistEnd.Mat data} (hP : P ∈ (TwistEnd.dga data).grading p) (j l : α) :
    TwistEnd.val data ((TwistEnd.dga data).d P : TwistEnd.Mat data) j l =
      ∑ i, data.δ j i * TwistEnd.val data P i l
      + TwistCol.sgn data j • U.d (TwistEnd.val data P j l)
      - (p.negOnePow : ℤ) • ∑ i, TwistEnd.val data P j i * data.δ i l := by
  change ∑ i, data.δ j i * TwistEnd.val data P i l
      + TwistCol.sgn data j • U.d (TwistEnd.val data P j l)
      - ∑ i, (TwistCol.sgn data j * TwistCol.sgn data i) •
          (signTwist U (TwistEnd.val data P j i) * data.δ i l) = _
  refine congrArg _ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [signTwist_of_mem U (hP j i), smul_mul_assoc, smul_smul, TwistCol.sgn, TwistCol.sgn,
    ← dlp_negOnePow_add, ← dlp_negOnePow_add]
  congr 1
  exact dlp_negOnePow_eq ⟨data.deg i, by ring⟩

lemma dlp_bimLMul_sub_left {U : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} (E U)) (q : ℤ) (u₁ u₂ : U.A) (x : M.M) :
    bimLMul M q (u₁ - u₂) x = bimLMul M q u₁ x - bimLMul M q u₂ x := by
  rw [sub_eq_add_neg, bimLMul_add_left, show -u₂ = (-1 : ℤ) • u₂ by simp, bimLMul_zsmul_left,
    neg_one_zsmul, sub_eq_add_neg]

lemma dlp_bimLMul_sub_right {U : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} (E U)) (q : ℤ) (u : U.A) (x₁ x₂ : M.M) :
    bimLMul M q u (x₁ - x₂) = bimLMul M q u x₁ - bimLMul M q u x₂ := by
  rw [sub_eq_add_neg, bimLMul_add_right, bimLMul_neg_right, sub_eq_add_neg]

lemma dlp_bimRMul_sub_left {U : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} (E U)) (x₁ x₂ : M.M) (v : U.A) :
    bimRMul M (x₁ - x₂) v = bimRMul M x₁ v - bimRMul M x₂ v := by
  rw [sub_eq_add_neg, bimRMul_add_left, bimRMul_neg_left, sub_eq_add_neg]

lemma dlp_bimRMul_sub_right {U : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} (E U)) (x : M.M) (v₁ v₂ : U.A) :
    bimRMul M x (v₁ - v₂) = bimRMul M x v₁ - bimRMul M x v₂ := by
  rw [sub_eq_add_neg, bimRMul_add_right, show -v₂ = (-1 : ℤ) • v₂ by simp, bimRMul_zsmul_right,
    neg_one_zsmul, sub_eq_add_neg]

lemma dlp_gen_mem_eq {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι] (D : TwistCol.Data A ι) (s : ι) {m : ℤ}
    (hm : D.deg s = m) : TwistCol.gen D s ∈ (TwistCol.module D).grading m :=
  hm ▸ (TwistCol.basis D).gen_mem s

end Helpers

/-! ## Section 1: `foxDeriv` naturality and `drinQuiverDiag_aug_quasiIso` -/

section FoxNat

variable {R : Type} [CommRing R] {n : ℕ}
  {Q₁ : Quiver.{0} (Fin n)} {Q₂ : Quiver.{0} (Fin n)}
  (dQ₁ : ∀ i j : Fin n, DecidableEq (@Quiver.Hom (Fin n) Q₁ i j))
  (dQ₂ : ∀ i j : Fin n, DecidableEq (@Quiver.Hom (Fin n) Q₂ i j))
  (D₁ : @QuiverDGData R _ n Q₁) (D₂ : @QuiverDGData R _ n Q₂)

/-- Naturality of `foxDeriv` along a vertex-preserving arrow-injective DG algebra map. -/
lemma foxDeriv_map_arrow
    (ψ : (@QuiverDGData.algebra R _ n Q₁ D₁).Hom (@QuiverDGData.algebra R _ n Q₂ D₂))
    (f : ∀ {i j : Fin n}, @Quiver.Hom (Fin n) Q₁ i j → @Quiver.Hom (Fin n) Q₂ i j)
    (hψ_v : ∀ i : Fin n, ψ.toAlgebraHom (@vertexIdempotent R (Fin n) _ Q₁ i) =
      @vertexIdempotent R (Fin n) _ Q₂ i)
    (hψ_a : ∀ {i j : Fin n} (e : @Quiver.Hom (Fin n) Q₁ i j),
      ψ.toAlgebraHom (@ofArrow R (Fin n) _ Q₁ i j e) = @ofArrow R (Fin n) _ Q₂ i j (f e))
    (hinj : ∀ {i j : Fin n} {e₁ e₂ : @Quiver.Hom (Fin n) Q₁ i j}, f e₁ = f e₂ → e₁ = e₂)
    (β : @QuiverArrow n Q₁) (x : (@QuiverDGData.algebra R _ n Q₁ D₁).A) :
    @foxDeriv R _ n Q₂ D₂ dQ₂ ⟨β.1, β.2.1, f β.2.2⟩ (ψ.toAlgebraHom x) =
      (envMap ψ).toAlgebraHom (@foxDeriv R _ n Q₁ D₁ dQ₁ β x) := by
  let A₁ := @QuiverDGData.algebra R _ n Q₁ D₁
  let A₂ := @QuiverDGData.algebra R _ n Q₂ D₂
  let L₁ : A₁.A →ₗ[R] (E A₂).A :=
    (@foxDeriv R _ n Q₂ D₂ dQ₂ ⟨β.1, β.2.1, f β.2.2⟩).comp ψ.toAlgebraHom.toLinearMap
  let L₂ : A₁.A →ₗ[R] (E A₂).A :=
    (envMap ψ).toAlgebraHom.toLinearMap.comp (@foxDeriv R _ n Q₁ D₁ dQ₁ β)
  suffices h : L₁ = L₂ from LinearMap.congr_fun h x
  let deg₁ := @QuiverDGData.degree R _ n Q₁ D₁
  letI : Quiver.{0} (Fin n) := Q₁
  apply (pathAlgebraBasis R (Fin n)).ext
  rintro ⟨i, j, p⟩
  rw [coe_pathAlgebraBasis]
  change @foxDeriv R _ n Q₂ D₂ dQ₂ ⟨β.1, β.2.1, f β.2.2⟩
      (ψ.toAlgebraHom (ofPath ⟨i, j, p⟩)) =
    (envMap ψ).toAlgebraHom (@foxDeriv R _ n Q₁ D₁ dQ₁ β (ofPath ⟨i, j, p⟩))
  induction p with
  | nil =>
    rw [← @vertexIdempotent_eq_ofPath R (Fin n) _ Q₁ i, hψ_v i,
      @foxDeriv_vertexIdempotent R _ n Q₂ D₂ dQ₂, @foxDeriv_vertexIdempotent R _ n Q₁ D₁ dQ₁, map_zero]
  | @cons k j p e ih =>
    have hsplit : (ofPath (k := R) ⟨i, j, p.cons e⟩ : pathAlgebra R (Fin n)) =
        ofArrow (k := R) e * ofPath (k := R) ⟨i, k, p⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
    have he₁ : (ofArrow e : A₁.A) ∈ A₁.grading (deg₁ e) := ofArrow_mem_gradeBy deg₁ e
    have hp₁ : (ofPath ⟨i, k, p⟩ : A₁.A) ∈ A₁.grading (p.addWeight deg₁) :=
      ofPath_mem_gradeBy deg₁ ⟨i, k, p⟩
    rw [hsplit, map_mul,
      @foxDeriv_mul R _ n Q₂ D₂ dQ₂ _ _ _ _ _ (ψ.map_grading _ _ he₁) (ψ.map_grading _ _ hp₁),
      @foxDeriv_mul R _ n Q₁ D₁ dQ₁ _ _ _ _ _ he₁ hp₁,
      map_add, map_mul, map_zsmul, map_mul, ih, dlp_envMap_pt, dlp_envMap_pt, map_one,
      hψ_a e, @foxDeriv_ofArrow R _ n Q₂ D₂ dQ₂, @foxDeriv_ofArrow R _ n Q₁ D₁ dQ₁]
    have hiff : (⟨β.1, β.2.1, f β.2.2⟩ : @QuiverArrow n Q₂) = ⟨k, j, f e⟩ ↔
        β = ⟨k, j, e⟩ := by
      rcases β with ⟨u, v, e₀⟩
      constructor
      · intro h
        have hu : u = k := congrArg Sigma.fst h
        subst hu
        have hv : v = j := congrArg (fun z ↦ z.2.1) h
        subst hv
        have heq : f e₀ = f e := by simpa using h
        rw [hinj heq]
      · intro h; cases h; rfl
    have hite : (if (⟨β.1, β.2.1, f β.2.2⟩ : @QuiverArrow n Q₂) = ⟨k, j, f e⟩ then
          pt A₂ (@vertexIdempotent R (Fin n) _ Q₂ j) (@vertexIdempotent R (Fin n) _ Q₂ k)
        else 0) =
        (envMap ψ).toAlgebraHom (if β = ⟨k, j, e⟩ then
          pt A₁ (@vertexIdempotent R (Fin n) _ Q₁ j) (@vertexIdempotent R (Fin n) _ Q₁ k)
        else 0) := by
      by_cases hb : β = ⟨k, j, e⟩
      · rw [ite_eq_left (hiff.mpr hb), ite_eq_left hb, dlp_envMap_pt, hψ_v j, hψ_v k]
      · rw [ite_eq_right (fun h ↦ hb (hiff.mp h)), ite_eq_right hb, map_zero]
    rw [hite]

/-- Vanishing of `foxDeriv` on the image of a vertex-preserving arrow map for arrows outside its
range. -/
lemma foxDeriv_map_arrow_eq_zero
    (ψ : (@QuiverDGData.algebra R _ n Q₁ D₁).Hom (@QuiverDGData.algebra R _ n Q₂ D₂))
    (f : ∀ {i j : Fin n}, @Quiver.Hom (Fin n) Q₁ i j → @Quiver.Hom (Fin n) Q₂ i j)
    (hψ_v : ∀ i : Fin n, ψ.toAlgebraHom (@vertexIdempotent R (Fin n) _ Q₁ i) =
      @vertexIdempotent R (Fin n) _ Q₂ i)
    (hψ_a : ∀ {i j : Fin n} (e : @Quiver.Hom (Fin n) Q₁ i j),
      ψ.toAlgebraHom (@ofArrow R (Fin n) _ Q₁ i j e) = @ofArrow R (Fin n) _ Q₂ i j (f e))
    (γ : @QuiverArrow n Q₂)
    (hmiss : ∀ (i j : Fin n) (e : @Quiver.Hom (Fin n) Q₁ i j), γ ≠ ⟨i, j, f e⟩)
    (x : (@QuiverDGData.algebra R _ n Q₁ D₁).A) :
    @foxDeriv R _ n Q₂ D₂ dQ₂ γ (ψ.toAlgebraHom x) = 0 := by
  let A₁ := @QuiverDGData.algebra R _ n Q₁ D₁
  let A₂ := @QuiverDGData.algebra R _ n Q₂ D₂
  let L : A₁.A →ₗ[R] (E A₂).A :=
    (@foxDeriv R _ n Q₂ D₂ dQ₂ γ).comp ψ.toAlgebraHom.toLinearMap
  suffices h : L = 0 from LinearMap.congr_fun h x
  let deg₁ := @QuiverDGData.degree R _ n Q₁ D₁
  letI : Quiver.{0} (Fin n) := Q₁
  apply (pathAlgebraBasis R (Fin n)).ext
  rintro ⟨i, j, p⟩
  rw [coe_pathAlgebraBasis]
  change @foxDeriv R _ n Q₂ D₂ dQ₂ γ (ψ.toAlgebraHom (ofPath ⟨i, j, p⟩)) = 0
  induction p with
  | nil =>
    rw [← @vertexIdempotent_eq_ofPath R (Fin n) _ Q₁ i, hψ_v i, @foxDeriv_vertexIdempotent R _ n Q₂ D₂ dQ₂]
  | @cons k j p e ih =>
    have hsplit : (ofPath (k := R) ⟨i, j, p.cons e⟩ : pathAlgebra R (Fin n)) =
        ofArrow (k := R) e * ofPath (k := R) ⟨i, k, p⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
    have he₁ : (ofArrow e : A₁.A) ∈ A₁.grading (deg₁ e) := ofArrow_mem_gradeBy deg₁ e
    have hp₁ : (ofPath ⟨i, k, p⟩ : A₁.A) ∈ A₁.grading (p.addWeight deg₁) :=
      ofPath_mem_gradeBy deg₁ ⟨i, k, p⟩
    rw [hsplit, map_mul,
      @foxDeriv_mul R _ n Q₂ D₂ dQ₂ _ _ _ _ _ (ψ.map_grading _ _ he₁) (ψ.map_grading _ _ hp₁),
      ih, zero_mul, smul_zero, add_zero, hψ_a e, @foxDeriv_ofArrow R _ n Q₂ D₂ dQ₂,
      ite_eq_right (hmiss k j e), zero_mul]

end FoxNat

section DrinDiagQI

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
  [∀ i j : Fin n, DecidableEq (i ⟶ j)] [Fintype (QuiverArrow n)]
  (D : QuiverDGData R (n := n)) {ι : Type} [Fintype ι] [DecidableEq ι]
  (T : ι → DrinfeldTest D)

/-- Pushforward of `quiverDiagData D` along `envMap (drinHom T)`. -/
def drinQuiverDiagPushData : TwistCol.Data (E (drinAlg T)) (QuiverDiagIdx n) :=
  TwistCol.push (envMap (drinHom T)) (quiverDiagData D)

/-- Augmentation from the pushed-forward diagonal resolution of `D` to `regΔ (drinAlg T)`. -/
def drinQuiverDiagAug :
    TwistCol.module (drinQuiverDiagPushData D T) ⟶ regΔ (drinAlg T) where
  toFun :=
    { toFun := fun x ↦ (regToTensorEquiv (drinAlg T)).symm
        (∑ v : Fin n, envMult (drinAlg T) (TwistCol.ent _ x (.inl v)))
      map_add' := fun _ _ ↦ by
        simp only [TwistCol.ent_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, ← map_smul, Finset.smul_sum]; rfl }
  map_smul x e := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, TwistCol.ent_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ dlp_envMult_mul_pt _ e
  map_grading m x hx := by
    refine regToTensorEquiv_symm_mem (drinAlg T) (Submodule.sum_mem _ fun v _ ↦ ?_)
    have hv := hx (.inl v)
    change TwistCol.ent _ x (.inl v) ∈ (E (drinAlg T)).grading (m - 0) at hv
    rw [sub_zero] at hv
    exact dlp_envMult_mem hv
  map_d := by
    apply LinearMap.ext; intro x
    apply (regToTensorEquiv (drinAlg T)).injective
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.apply_symm_apply, map_sum]
    have hregd : ∀ u : (drinAlg T).A, regToTensorEquiv (drinAlg T)
        ((regΔ (drinAlg T)).d ((regToTensorEquiv (drinAlg T)).symm u)) = (drinAlg T).d u := fun u ↦ by
      rw [regToTensorEquiv_d, LinearEquiv.apply_symm_apply]
    change ∑ v : Fin n, envMult (drinAlg T)
        (TwistCol.ent _ ((TwistCol.module (drinQuiverDiagPushData D T)).d x) (.inl v)) =
      ∑ v : Fin n, regToTensorEquiv (drinAlg T)
        ((regΔ (drinAlg T)).d ((regToTensorEquiv (drinAlg T)).symm
          (envMult (drinAlg T) (TwistCol.ent _ x (.inl v)))))
    simp_rw [hregd]
    have hlhs : ∀ v : Fin n, envMult (drinAlg T)
        (TwistCol.ent _ ((TwistCol.module (drinQuiverDiagPushData D T)).d x) (.inl v)) =
        (∑ s : QuiverDiagIdx n, envMult (drinAlg T) ((drinQuiverDiagPushData D T).δ (.inl v) s *
          TwistCol.ent _ x s)) +
        (drinAlg T).d (envMult (drinAlg T) (TwistCol.ent _ x (.inl v))) := fun v ↦ by
      rw [TwistCol.ent_d, map_add, map_sum, map_zsmul, dlp_envMult_d,
        show TwistCol.sgn (drinQuiverDiagPushData D T) (.inl v) = 1 by
          simp [TwistCol.sgn, drinQuiverDiagPushData, TwistCol.push, quiverDiagData],
        one_zsmul]
    simp_rw [hlhs]
    rw [Finset.sum_add_distrib]
    suffices hz : ∑ v : Fin n, ∑ s : QuiverDiagIdx n,
        envMult (drinAlg T) ((drinQuiverDiagPushData D T).δ (.inl v) s * TwistCol.ent _ x s) = 0 by
      rw [hz, zero_add]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    cases s with
    | inl w =>
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      change envMult (drinAlg T) ((envMap (drinHom T)).toAlgebraHom 0 * _) = 0
      rw [map_zero, zero_mul, map_zero]
    | inr α =>
      have hterm : ∀ v : Fin n,
          envMult (drinAlg T) ((drinQuiverDiagPushData D T).δ (.inl v) (.inr α) *
            TwistCol.ent _ x (.inr α)) =
          regToTensorEquiv (drinAlg T) (op (TwistCol.ent _ x (.inr α)) •
            (regToTensorEquiv (drinAlg T)).symm
              (envMult (drinAlg T) ((drinQuiverDiagPushData D T).δ (.inl v) (.inr α)))) := fun v ↦ by
        rw [← dlp_envMult_mul_pt, LinearEquiv.apply_symm_apply]
      rw [show (∑ v : Fin n, envMult (drinAlg T)
          ((drinQuiverDiagPushData D T).δ (.inl v) (.inr α) * TwistCol.ent _ x (.inr α))) =
          regToTensorEquiv (drinAlg T) (op (TwistCol.ent _ x (.inr α)) •
            (regToTensorEquiv (drinAlg T)).symm (∑ v : Fin n, envMult (drinAlg T)
              ((drinQuiverDiagPushData D T).δ (.inl v) (.inr α)))) by
        rw [map_sum, Finset.smul_sum, map_sum]
        exact Finset.sum_congr rfl fun v _ ↦ hterm v]
      have hs0 : ∑ v : Fin n, envMult (drinAlg T)
          ((drinQuiverDiagPushData D T).δ (.inl v) (.inr α)) = 0 := by
        have hv : ∀ v : Fin n, envMult (drinAlg T)
            ((envMap (drinHom T)).toAlgebraHom (diagVertCoeff D v α)) =
            (drinHom T).toAlgebraHom (envMult D.algebra (diagVertCoeff D v α)) := fun v ↦
          dlp_envMult_envMap (drinHom T) _
        change ∑ v : Fin n, envMult (drinAlg T)
            ((envMap (drinHom T)).toAlgebraHom (diagVertCoeff D v α)) = 0
        rw [Finset.sum_congr rfl fun v _ ↦ hv v, ← map_sum (drinHom T).toAlgebraHom]
        have hsum : ∑ v : Fin n, envMult D.algebra (diagVertCoeff D v α) = 0 := by
          have hterm_v : ∀ v : Fin n, envMult D.algebra (diagVertCoeff D v α) =
              (if v = α.2.1 then vertexIdempotent R v * ofArrow α.2.2 else 0) -
              (if v = α.1 then ofArrow α.2.2 * vertexIdempotent R v else 0) := fun v ↦ by
            unfold diagVertCoeff
            rw [map_sub]
            refine congrArg₂ (· - ·) ?_ ?_
            · by_cases hv : v = α.2.1
              · rw [ite_eq_left hv, ite_eq_left hv, dlp_envMult_pt]
              · rw [ite_eq_right hv, ite_eq_right hv, map_zero]
            · by_cases hv : v = α.1
              · rw [ite_eq_left hv, ite_eq_left hv, dlp_envMult_pt]
              · rw [ite_eq_right hv, ite_eq_right hv, map_zero]
          simp_rw [hterm_v, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          change vertexIdempotent R α.2.1 * ofArrow α.2.2 -
            ofArrow α.2.2 * vertexIdempotent R α.1 = 0
          rw [vertexIdempotent_mul_ofArrow_self, ofArrow_mul_vertexIdempotent_self, sub_self]
        rw [hsum, map_zero]
      rw [hs0, map_zero, smul_zero, map_zero]

private def drinArrowDecEq :
    ∀ i j : Fin n, DecidableEq (@DrinArrow R _ n Q D ι T i j) := fun i j ↦
  fun a b ↦
    if hk : a.k = b.k then by
      rcases a with ⟨k, a₁, a₂, hsa, hta⟩
      rcases b with ⟨k', b₁, b₂, hsb, htb⟩
      dsimp only at hk; subst hk
      by_cases ha : a₁ = b₁
      · subst ha
        by_cases hb : a₂ = b₂
        · subst hb; exact isTrue rfl
        · exact isFalse fun h ↦ hb (by cases h; rfl)
      · exact isFalse fun h ↦ ha (by cases h; rfl)
    else isFalse fun h ↦ hk (congrArg DrinArrow.k h)

private def drinQArrowEquiv :
    QuiverArrow n ⊕ (Σ k : ι, Fin (T k).size × Fin (T k).size) ≃
      @QuiverArrow n (drinQuiver T) where
  toFun
    | .inl α => ⟨α.1, α.2.1, Sum.inl α.2.2⟩
    | .inr p => ⟨(T p.1).v p.2.2, (T p.1).v p.2.1, Sum.inr ⟨p.1, p.2.1, p.2.2, rfl, rfl⟩⟩
  invFun
    | ⟨i, j, Sum.inl α⟩ => .inl ⟨i, j, α⟩
    | ⟨_, _, Sum.inr ⟨k, a, b, _, _⟩⟩ => .inr ⟨k, a, b⟩
  left_inv | .inl _ => rfl | .inr _ => rfl
  right_inv | ⟨_, _, Sum.inl _⟩ => rfl | ⟨_, _, Sum.inr ⟨_, _, _, rfl, rfl⟩⟩ => rfl

private def drinDiagIdx {D : QuiverDGData R (n := n)} (T : ι → DrinfeldTest D)
    (k : ι) (a b : Fin (T k).size) : @QuiverDiagIdx n (drinQuiver T) :=
  .inr ⟨(T k).v b, (T k).v a, drinArrow T k a b⟩

set_option maxHeartbeats 400000 in
/-- **Drinfeld base-change quasi-isomorphism for the small diagonal resolution.** -/
theorem drinQuiverDiag_aug_quasiIso : DGMQuasiIso (drinQuiverDiagAug D T) := by
  letI dQplus : ∀ i j : Fin n, DecidableEq (@Quiver.Hom (Fin n) (drinQuiver T) i j) := fun i j ↦
    letI := drinArrowDecEq D T i j
    inferInstanceAs (DecidableEq ((i ⟶ j) ⊕ @DrinArrow R _ n Q D ι T i j))
  letI : Fintype (@QuiverArrow n (drinQuiver T)) := Fintype.ofEquiv _ (drinQArrowEquiv D T)
  let Dp := drinData T
  let U := drinAlg T
  let QD := @quiverDiagData R _ n (drinQuiver T) Dp dQplus _
  let QP := drinQuiverDiagPushData D T
  -- Naturality and vanishing of `foxDeriv` on `drinHom T`
  have hfox_old : ∀ (β : QuiverArrow n) (x : D.algebra.A),
      @foxDeriv R _ n (drinQuiver T) Dp dQplus ⟨β.1, β.2.1, Sum.inl β.2.2⟩
        ((drinHom T).toAlgebraHom x) =
      (envMap (drinHom T)).toAlgebraHom (foxDeriv D β x) := fun β x ↦
    foxDeriv_map_arrow (fun i j ↦ inferInstance) dQplus D Dp (drinHom T) (fun e ↦ Sum.inl e)
      (drinInclAlg_vertexIdempotent T) (fun e ↦ drinInclAlg_ofArrow T e)
      (fun h ↦ Sum.inl.inj h) β x
  have hfox_new : ∀ (γ : @QuiverArrow n (drinQuiver T)),
      (∀ i j (e : i ⟶ j), γ ≠ ⟨i, j, Sum.inl e⟩) → ∀ x : D.algebra.A,
      @foxDeriv R _ n (drinQuiver T) Dp dQplus γ ((drinHom T).toAlgebraHom x) = 0 := fun γ hmiss x ↦
    foxDeriv_map_arrow_eq_zero dQplus D Dp (drinHom T) (fun e ↦ Sum.inl e)
      (drinInclAlg_vertexIdempotent T) (fun e ↦ drinInclAlg_ofArrow T e) γ hmiss x
  have hfox_drin_old : ∀ (k : ι) (a b : Fin (T k).size) (x : D.algebra.A),
      @foxDeriv R _ n (drinQuiver T) Dp _ ⟨(T k).v b, (T k).v a, drinArrow T k a b⟩
        ((drinHom T).toAlgebraHom x) = 0 := fun k a b x ↦
    hfox_new _ (fun i j e h ↦ by cases h) x
  -- Differential compatibility of old coordinates
  have hδ_old_inl : ∀ v α, QD.δ (.inl v) (.inr ⟨α.1, α.2.1, Sum.inl α.2.2⟩) =
      QP.δ (.inl v) (.inr α) := fun v α ↦ by
    change @diagVertCoeff R _ n (drinQuiver T) Dp v ⟨α.1, α.2.1, Sum.inl α.2.2⟩ =
      (envMap (drinHom T)).toAlgebraHom (diagVertCoeff D v α)
    unfold diagVertCoeff
    rw [map_sub]
    refine congrArg₂ (· - ·) ?_ ?_
    · by_cases hv : v = α.2.1
      · rw [ite_eq_left hv, ite_eq_left hv, dlp_envMap_pt, show (drinHom T).toAlgebraHom = drinInclAlg T from rfl,
          drinInclAlg_vertexIdempotent, drinInclAlg_ofArrow]
      · rw [ite_eq_right hv, ite_eq_right hv, map_zero]
    · by_cases hv : v = α.1
      · rw [ite_eq_left hv, ite_eq_left hv, dlp_envMap_pt, show (drinHom T).toAlgebraHom = drinInclAlg T from rfl,
          drinInclAlg_vertexIdempotent, drinInclAlg_ofArrow]
      · rw [ite_eq_right hv, ite_eq_right hv, map_zero]
  have hδ_old_inr : ∀ (β α : QuiverArrow n),
      QD.δ (.inr ⟨β.1, β.2.1, Sum.inl β.2.2⟩) (.inr ⟨α.1, α.2.1, Sum.inl α.2.2⟩) =
      QP.δ (.inr β) (.inr α) := fun β α ↦ by
    change -@foxDeriv R _ n (drinQuiver T) Dp dQplus ⟨β.1, β.2.1, Sum.inl β.2.2⟩
        (U.d (@ofArrow R (Fin n) _ (drinQuiver T) _ _ (Sum.inl α.2.2))) =
      (envMap (drinHom T)).toAlgebraHom (-foxDeriv D β (D.algebra.d (ofArrow α.2.2)))
    rw [← drinInclAlg_ofArrow T α.2.2, show drinInclAlg T (ofArrow α.2.2) =
      (drinHom T).toAlgebraHom (ofArrow α.2.2) from rfl, ← (drinHom T).map_d, hfox_old, map_neg]
  have hδ_new_old : ∀ (k : ι) (a b : Fin (T k).size) (α : QuiverArrow n),
      QD.δ (drinDiagIdx T k a b) (.inr ⟨α.1, α.2.1, Sum.inl α.2.2⟩) = 0 := fun k a b α ↦ by
    change -@foxDeriv R _ n (drinQuiver T) Dp dQplus ⟨(T k).v b, (T k).v a, drinArrow T k a b⟩
        (U.d (@ofArrow R (Fin n) _ (drinQuiver T) _ _ (Sum.inl α.2.2))) = 0
    rw [← drinInclAlg_ofArrow T α.2.2, show drinInclAlg T (ofArrow α.2.2) =
      (drinHom T).toAlgebraHom (ofArrow α.2.2) from rfl, ← (drinHom T).map_d, hfox_drin_old, neg_zero]
  -- Exact Drinfeld-to-Drinfeld differential coefficient
  let ε : (k : ι) → Fin (T k).size → Fin (T k).size → Fin (T k).size → ℤ := fun k a a' b' ↦
    dSign D (T k) a *
      ((((T k).deg a' - (T k).deg a + 1) * ((T k).deg b' - (T k).deg a' - 1)).negOnePow : ℤ)
  have hδ_dd : ∀ (k' : ι) (a' b' : Fin (T k').size) (k : ι) (a b : Fin (T k).size),
      QD.δ (drinDiagIdx T k' a' b') (drinDiagIdx T k a b) =
        if hk : k' = k then
          let a'' : Fin (T k).size := cast (congrArg (fun j ↦ Fin (T j).size) hk) a'
          let b'' : Fin (T k).size := cast (congrArg (fun j ↦ Fin (T j).size) hk) b'
          (if b'' = b then
            ε k a a'' b'' • pt U (drinDelta T k a a'') (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v b''))
          else 0) +
          (if a'' = a then
            dSign D (T k) a • pt U (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v a)) (drinDelta T k b'' b)
          else 0)
        else 0 := by
    intro k' a' b' k a b
    change -@foxDeriv R _ n (drinQuiver T) Dp dQplus ⟨(T k').v b', (T k').v a', drinArrow T k' a' b'⟩
        (U.d (drinGen T k a b)) = _
    rw [show U.d (drinGen T k a b) = drinGenBoundary T k a b from drin_d_gen T k a b]
    unfold drinGenBoundary
    simp only [map_sub, map_zsmul, map_sum, neg_sub, neg_smul, sub_neg_eq_add]
    have h0 : @foxDeriv R _ n (drinQuiver T) Dp _ ⟨(T k').v b', (T k').v a', drinArrow T k' a' b'⟩
        (if a = b then dSign D (T k) a • @vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v a)
        else 0) = 0 := by
      split_ifs
      · rw [map_zsmul, @foxDeriv_vertexIdempotent R _ n (drinQuiver T) Dp _, smul_zero]
      · exact map_zero _
    rw [h0, zero_sub]
    have hdh : ∀ (c d : Fin (T k).size),
        @foxDeriv R _ n (drinQuiver T) Dp _ ⟨(T k').v b', (T k').v a', drinArrow T k' a' b'⟩
          (drinGen T k c d) =
        if hk : k' = k then
          let a'' : Fin (T k).size := cast (congrArg (fun j ↦ Fin (T j).size) hk) a'
          let b'' : Fin (T k).size := cast (congrArg (fun j ↦ Fin (T j).size) hk) b'
          if a'' = c ∧ b'' = d then
            pt U (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v c))
              (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v d))
          else 0
        else 0 := fun c d ↦ by
      rw [drinGen, @foxDeriv_ofArrow R _ n (drinQuiver T) Dp _]
      by_cases hk : k' = k
      · subst hk; simp only [dite_true, cast_eq]
        have hiff : (⟨(T k').v b', (T k').v a', drinArrow T k' a' b'⟩ : @QuiverArrow n (drinQuiver T)) =
            ⟨(T k').v d, (T k').v c, drinArrow T k' c d⟩ ↔ a' = c ∧ b' = d := by
          constructor
          · intro h
            have hc := congrArg (fun z ↦ (drinQArrowEquiv D T).symm z) h
            simp only [drinQArrowEquiv, drinArrow] at hc
            have hp : (⟨k', (a', b')⟩ : Σ j, Fin (T j).size × Fin (T j).size) = ⟨k', (c, d)⟩ := by
              simpa using hc
            exact Prod.mk.inj (eq_of_heq (Sigma.mk.inj hp).2)
          · rintro ⟨rfl, rfl⟩; rfl
        by_cases h : a' = c ∧ b' = d
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun hh ↦ h (hiff.mp hh)), ite_eq_right h]
      · rw [dite_eq_right hk, ite_eq_right]
        intro h
        have hc := congrArg (fun z ↦ (drinQArrowEquiv D T).symm z) h
        simp only [drinQArrowEquiv, drinArrow] at hc
        exact hk (congrArg Sigma.fst (by simpa using hc : (⟨k', (a', b')⟩ : Σ j, Fin (T j).size × Fin (T j).size) = ⟨k, (c, d)⟩))
    have ht1 : ∀ c : Fin (T k).size,
        @foxDeriv R _ n (drinQuiver T) Dp _ ⟨(T k').v b', (T k').v a', drinArrow T k' a' b'⟩
          (drinDelta T k a c * drinGen T k c b) =
        ((((T k).deg c - (T k).deg a + 1) * ((T k).deg b - (T k).deg c - 1)).negOnePow : ℤ) •
          (@foxDeriv R _ n (drinQuiver T) Dp _ ⟨(T k').v b', (T k').v a', drinArrow T k' a' b'⟩
            (drinGen T k c b) * pt U (drinDelta T k a c) 1) := fun c ↦ by
      rw [@foxDeriv_mul R _ n (drinQuiver T) Dp _ _ _ _ _ _
        (drinDelta_mem T k a c) (drinGen_mem T k c b),
        show drinDelta T k a c = (drinHom T).toAlgebraHom ((T k).δ a c) from rfl,
        hfox_drin_old, zero_mul, zero_add]
    have ht2 : ∀ c : Fin (T k).size,
        @foxDeriv R _ n (drinQuiver T) Dp _ ⟨(T k').v b', (T k').v a', drinArrow T k' a' b'⟩
          (drinGen T k a c * drinDelta T k c b) =
        @foxDeriv R _ n (drinQuiver T) Dp _ ⟨(T k').v b', (T k').v a', drinArrow T k' a' b'⟩
          (drinGen T k a c) * pt U 1 (drinDelta T k c b) := fun c ↦ by
      rw [@foxDeriv_mul R _ n (drinQuiver T) Dp _ _ _ _ _ _
        (drinGen_mem T k a c) (drinDelta_mem T k c b),
        show drinDelta T k c b = (drinHom T).toAlgebraHom ((T k).δ c b) from rfl,
        hfox_drin_old, zero_mul, smul_zero, add_zero]
    simp_rw [ht1, ht2, hdh]
    by_cases hk : k' = k
    · subst hk
      simp only [dite_true, cast_eq, neg_neg, zero_add]
      have hs1 : ∑ c : Fin (T k').size,
          ((((T k').deg c - (T k').deg a + 1) * ((T k').deg b - (T k').deg c - 1)).negOnePow : ℤ) •
            ((if a' = c ∧ b' = b then
                pt U (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k').v c))
                  (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k').v b))
              else 0) * pt U (drinDelta T k' a c) 1) =
          if b' = b then
            ((((T k').deg a' - (T k').deg a + 1) * ((T k').deg b' - (T k').deg a' - 1)).negOnePow : ℤ) •
              pt U (drinDelta T k' a a') (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k').v b'))
          else 0 := by
        rw [Finset.sum_eq_single a' (fun c _ hc ↦ by
          rw [ite_eq_right (fun h ↦ hc h.1.symm), zero_mul, smul_zero]) (by simp)]
        by_cases hb : b' = b
        · subst hb
          rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl,
            pt_mul_of_zero U (@vertexIdempotent_mem_gradeBy_zero R _ (Fin n) (drinQuiver T) ℤ _ (drinDegree T) _)
              (@vertexIdempotent_mem_gradeBy_zero R _ (Fin n) (drinQuiver T) ℤ _ (drinDegree T) _),
            drinDelta_r, mul_one]
        · rw [ite_eq_right (fun h ↦ hb h.2), ite_eq_right hb, zero_mul, smul_zero]
      have hs2 : ∑ c : Fin (T k').size,
          (if a' = a ∧ b' = c then
              pt U (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k').v a))
                (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k').v c))
            else 0) * pt U 1 (drinDelta T k' c b) =
          if a' = a then
            pt U (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k').v a)) (drinDelta T k' b' b)
          else 0 := by
        rw [Finset.sum_eq_single b' (fun c _ hc ↦ by
          rw [ite_eq_right (fun h ↦ hc h.2.symm), zero_mul]) (by simp)]
        by_cases ha : a' = a
        · rw [ite_eq_left ⟨ha, rfl⟩, ite_eq_left ha, pt_mul_pt_one, drinDelta_l]
        · rw [ite_eq_right (fun h ↦ ha h.1), ite_eq_right ha, zero_mul]
      rw [hs1, hs2]
      refine (show ∀ x y : (E U).A, x - -y = y + x from fun _ _ ↦ by abel) _ _ |>.trans (congrArg₂ (· + ·) ?_ ?_)
      · by_cases hb : b' = b
        · rw [ite_eq_left hb, ite_eq_left hb, smul_smul]
        · rw [ite_eq_right hb, ite_eq_right hb, smul_zero]
      · by_cases ha : a' = a
        · rw [ite_eq_left ha, ite_eq_left ha]
        · rw [ite_eq_right ha, ite_eq_right ha, smul_zero]
    · simp [dite_eq_right hk]
  -- Helper to split a sum over `QuiverDiagIdx` of `drinQuiver T`
  have hsum_QD : ∀ (F : @QuiverDiagIdx n (drinQuiver T) → (E U).A),
      ∑ s, F s = (∑ v : Fin n, F (.inl v)) +
        (∑ α : QuiverArrow n, F (.inr ⟨α.1, α.2.1, Sum.inl α.2.2⟩)) +
        (∑ p : Σ k : ι, Fin (T k).size × Fin (T k).size, F (drinDiagIdx T p.1 p.2.1 p.2.2)) := fun F ↦ by
    rw [Fintype.sum_sum_type, ← Equiv.sum_comp (drinQArrowEquiv D T), Fintype.sum_sum_type,
      add_assoc]
    rfl
  -- Helper: `(ent QD x (drinDiagIdx T k a b))` is left-cut by `pt e_{v a} 1` and `pt 1 e_{v b}`
  have hcut_L : ∀ (x : (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).M)
      (k : ι) (a b : Fin (T k).size),
      pt U (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v a)) 1 *
        TwistCol.ent QD x (drinDiagIdx T k a b) = TwistCol.ent QD x (drinDiagIdx T k a b) := by
    intro x k a b
    conv_lhs => rw [← TwistCol.f_ent QD x (drinDiagIdx T k a b), ← mul_assoc]
    change pt U (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v a)) 1 *
        pt U (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v a))
          (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v b)) * _ = _
    rw [pt_mul_of_zero U (@vertexIdempotent_mem_gradeBy_zero R _ (Fin n) (drinQuiver T) ℤ _ (drinDegree T) _)
      (SetLike.one_mem_graded U.grading), @vertexIdempotent_mul_self R (Fin n) _ (drinQuiver T),
      one_mul]
    exact TwistCol.f_ent QD x (drinDiagIdx T k a b)
  have hcut_R : ∀ (x : (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).M)
      (k : ι) (a b : Fin (T k).size),
      pt U 1 (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v b)) *
        TwistCol.ent QD x (drinDiagIdx T k a b) = TwistCol.ent QD x (drinDiagIdx T k a b) := by
    intro x k a b
    conv_lhs => rw [← TwistCol.f_ent QD x (drinDiagIdx T k a b), ← mul_assoc]
    change pt U 1 (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v b)) *
        pt U (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v a))
          (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v b)) * _ = _
    rw [pt_mul_of_zero U (SetLike.one_mem_graded U.grading)
      (@vertexIdempotent_mem_gradeBy_zero R _ (Fin n) (drinQuiver T) ℤ _ (drinDegree T) _),
      mul_one, @vertexIdempotent_mul_self R (Fin n) _ (drinQuiver T)]
    exact TwistCol.f_ent QD x (drinDiagIdx T k a b)
  -- Explicit formula for `(d x)_{k, a', b'}`
  have hent_d_drin : ∀ (x : (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).M)
      (k : ι) (a' b' : Fin (T k).size),
      TwistCol.ent QD ((@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d x) (drinDiagIdx T k a' b') =
        (∑ a : Fin (T k).size, ε k a a' b' •
          (pt U (drinDelta T k a a') 1 * TwistCol.ent QD x (drinDiagIdx T k a b'))) +
        dSign D (T k) a' • (∑ b : Fin (T k).size,
          pt U 1 (drinDelta T k b' b) * TwistCol.ent QD x (drinDiagIdx T k a' b)) +
        (dSign D (T k) a' * dSign D (T k) b') •
          (E U).d (TwistCol.ent QD x (drinDiagIdx T k a' b')) := by
    intro x k a' b'
    rw [TwistCol.ent_d, hsum_QD]
    have hv0 : ∑ v : Fin n, QD.δ (drinDiagIdx T k a' b') (.inl v) * TwistCol.ent QD x (.inl v) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by change 0 * _ = 0; exact zero_mul _
    have ha0 : ∑ α : QuiverArrow n, QD.δ (drinDiagIdx T k a' b') (.inr ⟨α.1, α.2.1, Sum.inl α.2.2⟩) *
        TwistCol.ent QD x (.inr ⟨α.1, α.2.1, Sum.inl α.2.2⟩) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by rw [hδ_new_old, zero_mul]
    rw [hv0, ha0, add_zero, zero_add]
    have hsp : ∀ p : Σ k₀ : ι, Fin (T k₀).size × Fin (T k₀).size,
        QD.δ (drinDiagIdx T k a' b') (drinDiagIdx T p.1 p.2.1 p.2.2) = _ :=
      fun p ↦ hδ_dd k a' b' p.1 p.2.1 p.2.2
    rw [Fintype.sum_sigma, Finset.sum_eq_single k
      (fun k₀ _ hk₀ ↦ Finset.sum_eq_zero fun p _ ↦ by rw [hδ_dd, dite_eq_right hk₀.symm, zero_mul])
      (by simp)]
    simp only [hδ_dd, dite_true, cast_eq, add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type]
    have hs1 : ∑ a : Fin (T k).size, ∑ b : Fin (T k).size,
        (if b' = b then ε k a a' b' •
            pt U (drinDelta T k a a') (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v b'))
          else 0) * TwistCol.ent QD x (drinDiagIdx T k a b) =
        ∑ a : Fin (T k).size, ε k a a' b' •
          (pt U (drinDelta T k a a') 1 * TwistCol.ent QD x (drinDiagIdx T k a b')) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single b' (fun b _ hb ↦ by rw [ite_eq_right hb.symm, zero_mul]) (by simp),
        ite_eq_left rfl, smul_mul_assoc,
        show pt U (drinDelta T k a a') (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v b')) =
          pt U (drinDelta T k a a') 1 * pt U 1 (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v b')) by
            rw [pt_mul_pt_one, one_mul],
        mul_assoc, hcut_R]
    have hs2 : ∑ a : Fin (T k).size, ∑ b : Fin (T k).size,
        (if a' = a then dSign D (T k) a •
            pt U (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v a)) (drinDelta T k b' b)
          else 0) * TwistCol.ent QD x (drinDiagIdx T k a b) =
        dSign D (T k) a' • ∑ b : Fin (T k).size,
          pt U 1 (drinDelta T k b' b) * TwistCol.ent QD x (drinDiagIdx T k a' b) := by
      rw [Finset.sum_eq_single a' (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
          rw [ite_eq_right ha.symm, zero_mul]) (by simp), Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [ite_eq_left rfl, smul_mul_assoc,
        show pt U (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v a')) (drinDelta T k b' b) =
          pt U 1 (drinDelta T k b' b) * pt U (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v a')) 1 by
            rw [dlp_pt_mul_pt_zero _ _ (@vertexIdempotent_mem_gradeBy_zero R _ (Fin n) (drinQuiver T) ℤ _ (drinDegree T) _)
              (SetLike.one_mem_graded U.grading), mul_one, mul_one],
        mul_assoc, hcut_L]
    have hsgn : TwistCol.sgn QD (drinDiagIdx T k a' b') = dSign D (T k) a' * dSign D (T k) b' := by
      change (((T k).deg b' - (T k).deg a' - 1 - 1).negOnePow : ℤ) =
        ((T k).deg a').negOnePow * ((T k).deg b').negOnePow
      rw [← dlp_negOnePow_add]
      exact dlp_negOnePow_eq ⟨-(T k).deg a' - 1, by ring⟩
    rw [hs1, hs2, hsgn]
  -- Define the explicit contracting homotopy `σ` on `DrinArrow` coordinates
  let σ (x : (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).M) :
      (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).M :=
    (⟨fun s ↦ match s with
        | .inl _ => 0
        | .inr ⟨_, _, Sum.inl _⟩ => 0
        | .inr ⟨_, _, Sum.inr ⟨k, a, b, _, _⟩⟩ =>
          dSign D (T k) a • ∑ c : Fin (T k).size,
            pt U 1 (drinGen T k b c) * TwistCol.ent QD x (drinDiagIdx T k a c),
      fun s ↦ by
        rcases s with v | ⟨i, j, α | ⟨k, a, b, rfl, rfl⟩⟩
        · exact mul_zero _
        · exact mul_zero _
        · rw [mul_smul_comm, Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
          rw [← mul_assoc]
          change pt U (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v a))
              (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v b)) *
              pt U 1 (drinGen T k b c) * _ = _
          rw [pt_mul_pt_one, drinGen_l]
          have h : pt U (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v a)) (drinGen T k b c) =
              pt U 1 (drinGen T k b c) * pt U (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v a)) 1 := by
            rw [dlp_pt_mul_pt_zero _ _ (@vertexIdempotent_mem_gradeBy_zero R _ (Fin n) (drinQuiver T) ℤ _ (drinDegree T) _)
              (SetLike.one_mem_graded U.grading), mul_one, mul_one]
          rw [h, mul_assoc, hcut_L]⟩ : TwistCol.sub QD)
  have hσ_mem : ∀ (m : ℤ) (x : (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).M),
      x ∈ (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).grading m →
      σ x ∈ (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).grading (m - 1) := by
    intro m x hx s
    rcases s with v | ⟨i, j, α | ⟨k, a, b, rfl, rfl⟩⟩
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · refine zsmul_mem (Submodule.sum_mem _ fun c _ ↦ ?_) _
      have h1 := pt_mem U (SetLike.one_mem_graded U.grading) (drinGen_mem T k b c)
      have h2 := hx (drinDiagIdx T k a c)
      have hm := SetLike.mul_mem_graded h1 h2
      have hdeg : 0 + ((T k).deg c - (T k).deg b - 1) +
          (m - QD.deg (drinDiagIdx T k a c)) = m - 1 - QD.deg (drinDiagIdx T k a b) := by
        change 0 + ((T k).deg c - (T k).deg b - 1) + (m - ((T k).deg c - (T k).deg a - 1 - 1)) =
          m - 1 - ((T k).deg b - (T k).deg a - 1 - 1); ring
      rw [hdeg] at hm; exact hm
  have hσ_ent : ∀ (x : (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).M)
      (k : ι) (a b : Fin (T k).size),
      TwistCol.ent QD (σ x) (drinDiagIdx T k a b) =
        dSign D (T k) a • ∑ c : Fin (T k).size,
          pt U 1 (drinGen T k b c) * TwistCol.ent QD x (drinDiagIdx T k a c) := fun _ _ _ _ ↦ rfl
  -- Key homotopy identity: `(d (σ x) + σ (d x))_{k, a', b'} = x_{k, a', b'}`
  have hσ_htpy : ∀ (x : (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).M)
      (k : ι) (a' b' : Fin (T k).size),
      TwistCol.ent QD ((@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d (σ x)) (drinDiagIdx T k a' b') +
      TwistCol.ent QD (σ ((@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d x)) (drinDiagIdx T k a' b') =
        TwistCol.ent QD x (drinDiagIdx T k a' b') := by
    intro x k a' b'
    rw [hent_d_drin (σ x) k a' b', hσ_ent _ k a' b']
    simp_rw [hσ_ent, hent_d_drin x k a']
    -- Expand `d(σ x)` (3 sums) and `σ(d x)` (3 sums)
    simp only [mul_smul_comm, smul_smul, Finset.mul_sum, Finset.smul_sum, mul_add,
      Finset.sum_add_distrib, ← mul_assoc, map_zsmul, map_sum]
    -- Piece 1: Left-delta terms cancel
    have hL_cancel :
        (∑ a : Fin (T k).size, ∑ c : Fin (T k).size,
          (ε k a a' b' * dSign D (T k) a) •
            (pt U (drinDelta T k a a') 1 * pt U 1 (drinGen T k b' c) *
              TwistCol.ent QD x (drinDiagIdx T k a c))) +
        (∑ c : Fin (T k).size, ∑ a : Fin (T k).size,
          (dSign D (T k) a' * ε k a a' c) •
            (pt U 1 (drinGen T k b' c) * pt U (drinDelta T k a a') 1 *
              TwistCol.ent QD x (drinDiagIdx T k a c))) = 0 := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun c a ↦ (dSign D (T k) a' * ε k a a' c) •
          (pt U 1 (drinGen T k b' c) * pt U (drinDelta T k a a') 1 *
            TwistCol.ent QD x (drinDiagIdx T k a c))),
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [pt_mul_pt_one, one_mul,
        pt_mul U (SetLike.one_mem_graded U.grading) (drinGen_mem T k b' c)
          (drinDelta_mem T k a a') (SetLike.one_mem_graded U.grading),
        mul_one, mul_one, Units.smul_def, smul_mul_assoc, smul_smul, ← add_zsmul]
      suffices hs : ε k a a' b' * dSign D (T k) a +
          dSign D (T k) a' * ε k a a' c *
            ((((T k).deg c - (T k).deg b' - 1) * ((T k).deg a' - (T k).deg a + 1) +
              0 * ((T k).deg a' - (T k).deg a + 1)).negOnePow : ℤ) = 0 by
        rw [hs, zero_zsmul]
      dsimp only [ε, dSign]
      have h1 : ((T k).deg a).negOnePow *
            ((((T k).deg a' - (T k).deg a + 1) * ((T k).deg b' - (T k).deg a' - 1)).negOnePow : ℤ) *
            ((T k).deg a).negOnePow =
          ((((T k).deg a' - (T k).deg a + 1) * ((T k).deg b' - (T k).deg a' - 1)).negOnePow : ℤ) := by
        rw [mul_right_comm, dlp_negOnePow_sq, one_mul]
      have h2 : ((T k).deg a').negOnePow *
            (((T k).deg a).negOnePow *
              ((((T k).deg a' - (T k).deg a + 1) * ((T k).deg c - (T k).deg a' - 1)).negOnePow : ℤ)) *
            ((((T k).deg c - (T k).deg b' - 1) * ((T k).deg a' - (T k).deg a + 1) +
              0 * ((T k).deg a' - (T k).deg a + 1)).negOnePow : ℤ) =
          -((((T k).deg a' - (T k).deg a + 1) * ((T k).deg b' - (T k).deg a' - 1)).negOnePow : ℤ) := by
        simp only [← dlp_negOnePow_add, ← mul_assoc, dlp_neg_negOnePow]
        exact dlp_negOnePow_eq
          ⟨((T k).deg a' - (T k).deg a + 1) * ((T k).deg c - (T k).deg b' - 1) +
            (T k).deg a', by ring⟩
      rw [h1, h2, add_neg_cancel]
    -- Piece 2: Right-delta + d_E terms collapse to `x_{k, a', b'}`
    have hD_expand : ∀ c : Fin (T k).size,
        ((dSign D (T k) a' * dSign D (T k) b') * dSign D (T k) a') •
          (E U).d (pt U 1 (drinGen T k b' c) * TwistCol.ent QD x (drinDiagIdx T k a' c)) =
        (dSign D (T k) b') • (pt U 1 (U.d (drinGen T k b' c)) * TwistCol.ent QD x (drinDiagIdx T k a' c)) -
        (dSign D (T k) c) • (pt U 1 (drinGen T k b' c) * (E U).d (TwistCol.ent QD x (drinDiagIdx T k a' c))) := fun c ↦ by
      have hmem : pt U 1 (drinGen T k b' c) ∈ (E U).grading ((T k).deg c - (T k).deg b' - 1) := by
        simpa [zero_add] using pt_mem U (SetLike.one_mem_graded U.grading) (drinGen_mem T k b' c)
      rw [dlp_dga_d_mul_left hmem, dlp_pt_d_one_left, smul_add, smul_smul]
      have hs1 : dSign D (T k) a' * dSign D (T k) b' * dSign D (T k) a' = dSign D (T k) b' := by
        rw [mul_right_comm, dlp_negOnePow_sq, one_mul]
      have hs2 : dSign D (T k) b' *
          (((T k).deg c - (T k).deg b' - 1).negOnePow : ℤ) = -dSign D (T k) c := by
        dsimp only [dSign]
        rw [← dlp_negOnePow_add, dlp_neg_negOnePow]
        exact dlp_negOnePow_eq ⟨-1, by ring⟩
      rw [hs1, hs2, neg_smul, sub_eq_add_neg]
    simp_rw [hD_expand]
    have hR1 : (∑ b : Fin (T k).size, ∑ c : Fin (T k).size,
          (pt U 1 (drinDelta T k b' b) * pt U 1 (drinGen T k b c) *
            TwistCol.ent QD x (drinDiagIdx T k a' c))) =
        ∑ c : Fin (T k).size, pt U 1 (∑ b, drinDelta T k b' b * drinGen T k b c) *
          TwistCol.ent QD x (drinDiagIdx T k a' c) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [pt_mul_pt_one, pt_sum_right, Finset.sum_mul]
    have hR2 : (∑ c : Fin (T k).size, ∑ b : Fin (T k).size,
          (pt U 1 (drinGen T k b' c) * pt U 1 (drinDelta T k c b) *
            TwistCol.ent QD x (drinDiagIdx T k a' b))) =
        ∑ c : Fin (T k).size, pt U 1 (∑ b, drinGen T k b' b * drinDelta T k b c) *
          TwistCol.ent QD x (drinDiagIdx T k a' c) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [pt_mul_pt_one, pt_sum_right, Finset.sum_mul]
    simp only [smul_add, Finset.smul_sum, smul_smul, ← mul_assoc, dlp_negOnePow_sq, one_mul, one_zsmul]
    rw [hR1, hR2, Finset.sum_sub_distrib]
    set L1 := ∑ a : Fin (T k).size, ∑ c : Fin (T k).size,
      (ε k a a' b' * dSign D (T k) a) •
        (pt U (drinDelta T k a a') 1 * pt U 1 (drinGen T k b' c) *
          TwistCol.ent QD x (drinDiagIdx T k a c))
    set L2 := ∑ c : Fin (T k).size, ∑ a : Fin (T k).size,
      (dSign D (T k) a' * ε k a a' c) •
        (pt U 1 (drinGen T k b' c) * pt U (drinDelta T k a a') 1 *
          TwistCol.ent QD x (drinDiagIdx T k a c))
    set R1 := ∑ c : Fin (T k).size, pt U 1 (∑ b, drinDelta T k b' b * drinGen T k b c) *
      TwistCol.ent QD x (drinDiagIdx T k a' c)
    set R2 := ∑ c : Fin (T k).size, pt U 1 (∑ b, drinGen T k b' b * drinDelta T k b c) *
      TwistCol.ent QD x (drinDiagIdx T k a' c)
    set D1 := ∑ c : Fin (T k).size, dSign D (T k) b' •
      (pt U 1 (U.d (drinGen T k b' c)) * TwistCol.ent QD x (drinDiagIdx T k a' c))
    set D2 := ∑ c : Fin (T k).size, dSign D (T k) c •
      (pt U 1 (drinGen T k b' c) * (E U).d (TwistCol.ent QD x (drinDiagIdx T k a' c)))
    have hrearr : L1 + R1 + (D1 - D2) + (L2 + R2 + D2) = (L1 + L2) + (D1 + R1 + R2) := by abel
    have hRtot : D1 + R1 + R2 = TwistCol.ent QD x (drinDiagIdx T k a' b') := by
      simp only [D1, R1, R2, ← Finset.sum_add_distrib, ← smul_mul_assoc, ← add_mul,
        ← pt_zsmul_right, ← pt_add_right]
      have hterm : ∀ c : Fin (T k).size,
          dSign D (T k) b' • U.d (drinGen T k b' c) +
            ∑ b, drinDelta T k b' b * drinGen T k b c +
            ∑ b, drinGen T k b' b * drinDelta T k b c =
          if b' = c then @vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v b') else 0 := fun c ↦ by
        rw [show U.d (drinGen T k b' c) = drinGenBoundary T k b' c from drin_d_gen T k b' c,
          drinGenBoundary, smul_sub, smul_sub, dlp_negOnePow_smul_sq, dlp_negOnePow_smul_sq]
        have hite : dSign D (T k) b' • (if b' = c then
            dSign D (T k) b' • @vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v b') else 0) =
            if b' = c then @vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v b') else 0 := by
          split_ifs
          · exact dlp_negOnePow_smul_sq _ _
          · exact smul_zero _
        rw [hite]; abel
      simp_rw [hterm]
      rw [Finset.sum_eq_single b' (fun c _ hc ↦ by rw [ite_eq_right hc.symm, pt_zero_right, zero_mul])
        (by simp), ite_eq_left rfl, hcut_R]
    calc _ = (L1 + L2) + (D1 + R1 + R2) := hrearr
      _ = TwistCol.ent QD x (drinDiagIdx T k a' b') := by rw [hL_cancel, hRtot, zero_add]
  -- Inclusion `incl : TwistCol.module QP ⟶ quiverDiagMod Dp`
  let incl : TwistCol.module QP ⟶ @quiverDiagMod R _ n (drinQuiver T) Dp _ _ :=
    { toFun :=
        { toFun := fun x ↦ (⟨fun s ↦ match s with
            | .inl v => TwistCol.ent QP x (.inl v)
            | .inr ⟨i, j, Sum.inl α⟩ => TwistCol.ent QP x (.inr ⟨i, j, α⟩)
            | .inr ⟨_, _, Sum.inr _⟩ => 0,
            fun s ↦ by
              rcases s with v | ⟨i, j, α | β⟩
              · have hf := TwistCol.f_ent QP x (.inl v)
                simpa [QP, drinQuiverDiagPushData, TwistCol.push, QD, quiverDiagData,
                  dlp_envMap_pt, drinHom, drinInclAlg_vertexIdempotent] using hf
              · have hf := TwistCol.f_ent QP x (.inr ⟨i, j, α⟩)
                simpa [QP, drinQuiverDiagPushData, TwistCol.push, QD, quiverDiagData,
                  dlp_envMap_pt, drinHom, drinInclAlg_vertexIdempotent] using hf
              · exact mul_zero _⟩ : TwistCol.sub QD)
          map_add' := fun x₁ x₂ ↦ TwistCol.ent_ext QD (funext fun s ↦ by
            have hadd := congrFun (TwistCol.ent_add QP x₁ x₂)
            rcases s with v | ⟨i, j, α | β⟩
            · exact hadd (.inl v)
            · exact hadd (.inr ⟨i, j, α⟩)
            · exact (add_zero (0 : (E U).A)).symm)
          map_smul' := fun c _ ↦ TwistCol.ent_ext QD (funext fun s ↦ by
            change _ = c • TwistCol.ent QD _ s
            dsimp only [TwistCol.ent]
            rcases s with _ | ⟨_, _, _ | _⟩
            · rfl
            · rfl
            · exact (smul_zero c : c • (0 : (E U).A) = 0).symm) }
      map_smul := fun x e ↦ TwistCol.ent_ext QD (funext fun s ↦ by
        rcases s with _ | ⟨_, _, _ | _⟩
        · rfl
        · rfl
        · change 0 = 0 * e; exact (zero_mul _).symm)
      map_grading := fun m x hx s ↦ by
        rcases s with v | ⟨i, j, α | β⟩
        · exact hx (.inl v)
        · exact hx (.inr ⟨i, j, α⟩)
        · exact Submodule.zero_mem _
      map_d := LinearMap.ext fun x ↦ TwistCol.ent_ext QD (funext fun s ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [TwistCol.ent_d, hsum_QD]
        have hnew0 : ∑ p : Σ k : ι, Fin (T k).size × Fin (T k).size,
            QD.δ s (drinDiagIdx T p.1 p.2.1 p.2.2) * (0 : (E U).A) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ mul_zero _
        have hadd0 : ∀ (A B C D : (E U).A), C = 0 → A = B + D → A = B + C + D := fun A B C D hC h ↦ by
          rw [hC, add_zero]; exact h
        rcases s with v | ⟨i, j, α | ⟨k, a, b, rfl, rfl⟩⟩
        · change TwistCol.ent QP ((TwistCol.module QP).d x) (.inl v) = _
          rw [TwistCol.ent_d, Fintype.sum_sum_type]
          refine hadd0 _ _ _ _ (Finset.sum_eq_zero fun _ _ ↦ mul_zero _) ?_
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
          · exact Finset.sum_congr rfl fun w _ ↦ rfl
          · refine Finset.sum_congr rfl fun β _ ↦ congrArg (· * _) (hδ_old_inl v β).symm
        · change TwistCol.ent QP ((TwistCol.module QP).d x) (.inr ⟨i, j, α⟩) = _
          rw [TwistCol.ent_d, Fintype.sum_sum_type]
          refine hadd0 _ _ _ _ (Finset.sum_eq_zero fun _ _ ↦ mul_zero _) ?_
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
          · exact Finset.sum_congr rfl fun w _ ↦ rfl
          · refine Finset.sum_congr rfl fun β _ ↦ congrArg (· * _) (hδ_old_inr ⟨i, j, α⟩ β).symm
        · change 0 = _
          refine hadd0 _ _ _ _ (Finset.sum_eq_zero fun _ _ ↦ mul_zero _) ?_
          have h1 : ∑ v : Fin n, QD.δ (drinDiagIdx T k a b) (.inl v) *
              TwistCol.ent QP x (.inl v) = 0 :=
            Finset.sum_eq_zero fun _ _ ↦ zero_mul _
          have h2 : ∑ β : QuiverArrow n, QD.δ (drinDiagIdx T k a b)
              (.inr ⟨β.1, β.2.1, Sum.inl β.2.2⟩) * TwistCol.ent QP x (.inr β) = 0 :=
            Finset.sum_eq_zero fun β _ ↦ by rw [hδ_new_old, zero_mul]
          have h3 : (E U).d (0 : (E U).A) = 0 := map_zero _
          change 0 = (∑ v : Fin n, QD.δ (drinDiagIdx T k a b) (.inl v) *
              TwistCol.ent QP x (.inl v)) +
            (∑ β : QuiverArrow n, QD.δ (drinDiagIdx T k a b)
              (.inr ⟨β.1, β.2.1, Sum.inl β.2.2⟩) * TwistCol.ent QP x (.inr β)) +
            TwistCol.sgn QD (drinDiagIdx T k a b) • (E U).d 0
          rw [h1, h2, h3, smul_zero, add_zero, add_zero]) }
  have hret : ∀ (m : ℤ) (y : (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).M),
      y ∈ (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).grading m →
      (∀ k a b, TwistCol.ent QD y (drinDiagIdx T k a b) = 0) →
      ∃ x : (TwistCol.module QP).M, x ∈ (TwistCol.module QP).grading m ∧ incl.toFun x = y := by
    intro m y hy h0
    have hf_emb : ∀ s : QuiverDiagIdx n,
        QP.f s = QD.f (match s with | .inl v => .inl v | .inr α => .inr ⟨α.1, α.2.1, Sum.inl α.2.2⟩) := fun s ↦ by
      cases s <;>
        change (envMap (drinHom T)).toAlgebraHom (pt D.algebra _ _) = _ <;>
        rw [dlp_envMap_pt] <;>
        exact congrArg₂ (pt U) (drinInclAlg_vertexIdempotent T _) (drinInclAlg_vertexIdempotent T _)
    refine ⟨(⟨fun s ↦ match s with
        | .inl v => TwistCol.ent QD y (.inl v)
        | .inr α => TwistCol.ent QD y (.inr ⟨α.1, α.2.1, Sum.inl α.2.2⟩),
      fun s ↦ by cases s <;> rw [hf_emb] <;> exact TwistCol.f_ent QD y _⟩ : TwistCol.sub QP),
      fun s ↦ by
        cases s with
        | inl v => exact hy (.inl v)
        | inr α => exact hy (.inr ⟨α.1, α.2.1, Sum.inl α.2.2⟩),
      TwistCol.ent_ext QD (funext fun s ↦ by
        rcases s with v | ⟨i, j, α | ⟨k, a, b, rfl, rfl⟩⟩
        · rfl
        · rfl
        · exact (h0 k a b).symm)⟩
  have hincl_inj : Function.Injective incl.toFun := fun x₁ x₂ h ↦
    TwistCol.ent_ext QP (funext fun s ↦ by
      cases s with
      | inl v => exact congrArg (TwistCol.ent QD · (.inl v)) h
      | inr α => exact congrArg (TwistCol.ent QD · (.inr ⟨α.1, α.2.1, Sum.inl α.2.2⟩)) h)
  have hincl_qi : DGMQuasiIso incl := by
    constructor
    · intro m y hy hdy
      have hsub_mem : y - (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d (σ y) ∈
          (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).grading m := by
        refine sub_mem hy ?_
        have hm := (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d_mem _ _ (hσ_mem m y hy)
        rwa [sub_add_cancel] at hm
      have hsub_0 : ∀ k a b, TwistCol.ent QD
          (y - (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d (σ y)) (drinDiagIdx T k a b) = 0 := by
        intro k a b
        have hht := hσ_htpy y k a b
        have hσ0 : TwistCol.ent QD (σ ((@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d y))
            (drinDiagIdx T k a b) = 0 := by
          rw [hdy, hσ_ent]
          exact smul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ ↦ by
            change pt U 1 _ * 0 = 0; exact mul_zero _)
        rw [hσ0, add_zero] at hht
        change TwistCol.ent QD y (drinDiagIdx T k a b) -
          TwistCol.ent QD ((@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d (σ y))
            (drinDiagIdx T k a b) = 0
        rw [hht, sub_self]
      obtain ⟨x, hx, hix⟩ := hret m _ hsub_mem hsub_0
      have hdx : (TwistCol.module QP).d x = 0 := hincl_inj (by
        have hd := LinearMap.congr_fun incl.map_d x
        simp only [LinearMap.comp_apply] at hd
        rw [map_zero]
        change incl.toFun ((TwistCol.module QP).d x) = 0
        rw [show incl.toFun ((TwistCol.module QP).d x) =
          (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d (incl.toFun x) from hd, hix, map_sub, hdy]
        have hdd := LinearMap.congr_fun (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d_comp_d (σ y)
        change 0 - _ = 0
        rw [show (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d
          ((@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d (σ y)) = 0 from hdd, sub_self])
      exact ⟨x, -σ y, hx, hdx, Submodule.neg_mem _ (hσ_mem m y hy), by
        rw [map_neg, hix]; abel⟩
    · intro m x hx _ ⟨y, hy, hdy⟩
      have hsub_mem : y - (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d (σ y) ∈
          (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).grading m := by
        refine sub_mem hy ?_
        have hm := (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d_mem _ _ (hσ_mem m y hy)
        rwa [sub_add_cancel] at hm
      have hsub_0 : ∀ k a b, TwistCol.ent QD
          (y - (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d (σ y)) (drinDiagIdx T k a b) = 0 := by
        intro k a b
        have hht := hσ_htpy y k a b
        have hσ0 : TwistCol.ent QD (σ ((@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d y))
            (drinDiagIdx T k a b) = 0 := by
          rw [hdy, hσ_ent]
          exact smul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ ↦ by
            change pt U 1 _ * 0 = 0; exact mul_zero _)
        rw [hσ0, add_zero] at hht
        change TwistCol.ent QD y (drinDiagIdx T k a b) -
          TwistCol.ent QD ((@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d (σ y))
            (drinDiagIdx T k a b) = 0
        rw [hht, sub_self]
      obtain ⟨u, hu, hiu⟩ := hret m _ hsub_mem hsub_0
      refine ⟨u, hu, hincl_inj ?_⟩
      have hd := (LinearMap.congr_fun incl.map_d u)
      change incl.toFun ((TwistCol.module QP).d u) =
        (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d (incl.toFun u) at hd
      rw [hd, hiu, map_sub, hdy]
      have hdd := LinearMap.congr_fun (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d_comp_d (σ y)
      change _ - _ = _
      rw [show (@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d
        ((@quiverDiagMod R _ n (drinQuiver T) Dp _ _).d (σ y)) = 0 from hdd, sub_zero]
  have hcomp_eq : drinQuiverDiagAug D T =
      incl ≫ @quiverDiagAug R _ n (drinQuiver T) Dp _ _ := by
    apply DifferentialGradedModule.Hom.ext
    apply LinearMap.ext; intro x; rfl
  rw [hcomp_eq]
  exact dlp_dgmQuasiIso_comp
    (dlp_dgmQuasiIso_of_quasiIso _ (@quiverDiagAug_quasiIso R _ n (drinQuiver T) Dp _ _)) hincl_qi

end DrinDiagQI

end IntegralARC.Crossing
