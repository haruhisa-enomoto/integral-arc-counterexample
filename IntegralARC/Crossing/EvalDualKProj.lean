/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.EvalDualExt
public import IntegralARC.Crossing.DiagDualLift
public import IntegralARC.Kernel.FreeTwistedExtProj
public import IntegralARC.Kernel.FreeTwistedExtCompact
public import IntegralARC.Kernel.ProjectiveComposition
public import IntegralARC.Kernel.ProjectiveRestriction
public import IntegralARC.Kernel.TensorQuasiIso
public import IntegralARC.Kernel.OrderedWeights
public import IntegralARC.Kernel.DrinfeldQuotientLoc
public import IntegralARC.Kernel.CounitCriterion
public import IntegralARC.Lift.StabilizedLift
public import IntegralARC.ProjectiveLine.Successor
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedEquivalenceBimodule
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomBimodule
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomShiftFunctor
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorShift
public import StacksFrontier.Algebra.DifferentialGraded.Module.CompactFiniteCellFiltration.CompactObjects

/-! # Quasi-isomorphism of `evalDual` from Morita equivalence and `P1DiagDualLift`

Over an arbitrary commutative ring `R : Type`, this file proves:

1. `extHom_quasiIso_of_compact_kProj`: for compact K-projective modules `X₁` (over `oppAlgebra B`)
   and `X₂` (over `B`), the exterior-product Hom map `extHom B X₁ X₂` is a quasi-isomorphism.
2. `kProj_dgExt`, `dgExtMap_quasiIso`, `kProj_ground_p1LocU`, `kProj_ground_twistEnd`,
   `kProj_ground_homDGM_of_compact`: homotopical projectivity of exterior products, the localized
   projective line algebra `p1LocU R true`, twisted endomorphism DG algebras, and Hom complexes out
   of compact K-projective modules.
3. `alpha_quasiIso_of_morita` and `beta_quasiIso_of_morita` (via `morita_opp_of_morita`):
   when `data : TwistCol.Data U α` is strictly weighted and weakly generates `D(U)`, both
   `alpha0 data ≫ homDGMPrecomp q₂` and `beta0 data ≫ homDGMPrecomp q₁` are quasi-isomorphisms.
4. `singleEvalToHom_quasiIso_of_morita`: combines the 4-term square to show
   `singleEvalToHom data ≫ homDGMPostcomp ι` is a quasi-isomorphism.
5. `p1DiagLiftMap`, `p1EvalDualQI_of_kappaQI`, and `exists_p1DiagDualLift_of_morita`:
   for any `L : P1DiagLift R` whose induced map `p1DiagLiftMap R L` is a quasi-isomorphism and
   assuming `IsIso (adjD (p1SuccBim R true)).counit`, concludes `P1EvalDualQI R L` and hence
   `Nonempty (P1DiagDualLift R)`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite
open IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.Env
open IntegralARC.ProjectiveLine TauCeti
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) edqAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) edqModModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) edqModRModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module A.Aᵐᵒᵖ M.M := M.rmodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

/-! ## Section 1: Generic helpers, `homRegIso`, and `extHom_quasiIso_of_compact_kProj` -/

section ExtHomQI

variable {R : Type} [CommRing R]

private lemma edq_homotopic_refl {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (f : M ⟶ N) : Homotopic f f :=
  ⟨⟨0, fun _ _ _ ↦ Submodule.zero_mem _, fun x ↦ by simp⟩⟩

private lemma edq_homotopic_of_eq {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} {f g : M ⟶ N} (h : f = g) : Homotopic f g :=
  h ▸ edq_homotopic_refl f

private lemma edq_homotopic_symm {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} {f g : M ⟶ N} (h : Homotopic f g) :
    Homotopic g f := by
  obtain ⟨s⟩ := h
  refine ⟨⟨-s.toLinearMap, fun n x hx ↦ neg_mem (s.map_grading n x hx), fun x ↦ ?_⟩⟩
  have hx := s.homotopy_eq x
  simp only [LinearMap.neg_apply, map_neg]
  rw [show g.toFun x - f.toFun x = -(f.toFun x - g.toFun x) by abel, hx]; abel

private lemma edq_homotopic_trans {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} {f g k : M ⟶ N}
    (h1 : Homotopic f g) (h2 : Homotopic g k) : Homotopic f k := by
  obtain ⟨s1⟩ := h1; obtain ⟨s2⟩ := h2
  refine ⟨⟨s1.toLinearMap + s2.toLinearMap,
    fun n x hx ↦ add_mem (s1.map_grading n x hx) (s2.map_grading n x hx), fun x ↦ ?_⟩⟩
  have h1x := s1.homotopy_eq x; have h2x := s2.homotopy_eq x
  simp only [LinearMap.add_apply, map_add]
  rw [show f.toFun x - k.toFun x = (f.toFun x - g.toFun x) + (g.toFun x - k.toFun x) by abel, h1x, h2x]; abel

private lemma edq_zsmul_tmul {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (z : ℤ) (m : M) (n : N) : (z • m) ⊗ₜ[R] n = z • (m ⊗ₜ[R] n) := by
  rw [← Int.cast_smul_eq_zsmul R, TensorProduct.smul_tmul', Int.cast_smul_eq_zsmul R]

private lemma edq_tmul_zsmul {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (z : ℤ) (m : M) (n : N) : m ⊗ₜ[R] (z • n) = z • (m ⊗ₜ[R] n) := by
  rw [← Int.cast_smul_eq_zsmul R, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul R]

private lemma edq_hom_sum_toFun {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → (M ⟶ N)) (x : M.M) :
    (∑ i ∈ s, f i).toFun x = ∑ i ∈ s, (f i).toFun x := by
  induction s using Finset.induction_on with
  | empty => simp [Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

lemma edq_homotopic_of_map_eq {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} {f g : M ⟶ N}
    (h : (toHomotopyCategory A).map f = (toHomotopyCategory A).map g) : Homotopic f g :=
  (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel A) f g).mp h

private lemma edq_map_eq_of_homotopic {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} {f g : M ⟶ N}
    (h : Homotopic f g) : (toHomotopyCategory A).map f = (toHomotopyCategory A).map g :=
  (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel A) f g).mpr h

private lemma kProj_of_homotopyRetract {A : DifferentialGradedAlgebra.{0, 0} R}
    {P Q : DifferentialGradedModule.{0, 0, 0} A}
    (i : P ⟶ Q) (r : Q ⟶ P) (hir : Homotopic (i ≫ r) (𝟙 P)) (hQ : kProj A Q) : kProj A P := by
  intro Y f hY
  have hrf : (toHomotopyCategory A).map r ≫ f = 0 := hQ _ hY
  have hid : (toHomotopyCategory A).map (i ≫ r) = 𝟙 ((toHomotopyCategory A).obj P) := by
    rw [← CategoryTheory.Functor.map_id]
    exact edq_map_eq_of_homotopic hir
  calc f = 𝟙 _ ≫ f := (Category.id_comp f).symm
    _ = (toHomotopyCategory A).map (i ≫ r) ≫ f := by rw [hid]
    _ = (toHomotopyCategory A).map i ≫ (toHomotopyCategory A).map r ≫ f := by rw [Functor.map_comp, Category.assoc]
    _ = 0 := by rw [hrf, Limits.comp_zero]

private lemma dgmQuasiIso_of_toHomotopyCategory_map_eq {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} {f g : M ⟶ N}
    (h : Homotopic f g) (hf : DGMQuasiIso f) : DGMQuasiIso g :=
  dgmQuasiIso_of_retract (𝟙 M) (𝟙 M) (by simp [edq_homotopic_refl])
    (𝟙 N) (𝟙 N) (by simp [edq_homotopic_refl])
    (by simpa using edq_homotopic_symm h) (by simpa using h) hf

private lemma dgExtMap_homotopic {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {M₁ N₁ : DifferentialGradedModule.{0, 0, 0} A₁}
    {M₂ N₂ : DifferentialGradedModule.{0, 0, 0} A₂}
    {f₁ g₁ : M₁ ⟶ N₁} {f₂ g₂ : M₂ ⟶ N₂}
    (h₁ : Homotopic f₁ g₁) (h₂ : Homotopic f₂ g₂) :
    Homotopic (dgExtMap f₁ f₂) (dgExtMap g₁ g₂) := by
  obtain ⟨s₁⟩ := h₁; obtain ⟨s₂⟩ := h₂
  let t₁ : (M₁.M ⊗[R] M₂.M) →ₗ[R] (N₁.M ⊗[R] N₂.M) :=
    TensorProduct.map (s₁.toLinearMap.restrictScalars R) f₂.toFun
  let t₂ : (M₁.M ⊗[R] M₂.M) →ₗ[R] (N₁.M ⊗[R] N₂.M) :=
    TensorProduct.lift
      { toFun := fun m₁ ↦
          { toFun := fun m₂ ↦
              (DirectSum.toModule R ℤ N₁.M fun p ↦
                { toFun := fun x ↦ (p.negOnePow : ℤ) • g₁.toFun x.1
                  map_add' := fun _ _ ↦ by rw [Submodule.coe_add, map_add, smul_add]
                  map_smul' := fun c _ ↦ by rw [RingHom.id_apply, SetLike.val_smul, map_smul, smul_comm] })
                (DirectSum.decomposeLinearEquiv M₁.grading m₁) ⊗ₜ[R] s₂.toLinearMap m₂
            map_add' := fun _ _ ↦ by rw [map_add, TensorProduct.tmul_add]
            map_smul' := fun c m₂ ↦ by
              have hc : s₂.toLinearMap (c • m₂) = c • s₂.toLinearMap m₂ := by
                simpa only [LinearMap.restrictScalars_apply, RingHom.id_apply] using
                  (s₂.toLinearMap.restrictScalars R).map_smul c m₂
              rw [hc, RingHom.id_apply, TensorProduct.tmul_smul] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; rw [map_add, map_add, TensorProduct.add_tmul]
        map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ by dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]; rw [map_smul, map_smul, ← TensorProduct.smul_tmul'] }
  have ht₂_tmul : ∀ {p : ℤ} {m₁ : M₁.M} (hm₁ : m₁ ∈ M₁.grading p) (m₂ : M₂.M),
      t₂ (m₁ ⊗ₜ[R] m₂) = (p.negOnePow : ℤ) • (g₁.toFun m₁ ⊗ₜ[R] s₂.toLinearMap m₂) := fun {p m₁} hm₁ m₂ ↦ by
    dsimp only [t₂]
    rw [TensorProduct.lift.tmul]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem M₁.grading hm₁,
      ← DirectSum.lof_eq_of R (M := fun i ↦ ↥(M₁.grading i)),
      DirectSum.toModule_lof (M := fun i ↦ ↥(M₁.grading i)) R]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; exact edq_zsmul_tmul _ _ _
  let t : (M₁.M ⊗[R] M₂.M) →ₗ[R] (N₁.M ⊗[R] N₂.M) := t₁ + t₂
  let tL : (dgExtModule M₁ M₂).M →ₗ[(tensorProduct A₁ A₂).Aᵐᵒᵖ] (dgExtModule N₁ N₂).M :=
    { toFun := t
      map_add' := t.map_add
      map_smul' := fun e z ↦ by
        induction e using MulOpposite.rec' with | h e0 =>
        induction e0 using dgaTensor_induction A₁ A₂ with
        | hzero =>
          change t ((op (0 : (tensorProduct A₁ A₂).A)) • z) =
            (op (0 : (tensorProduct A₁ A₂).A)) • (show (dgExtModule N₁ N₂).M from t z)
          rw [MulOpposite.op_zero, zero_smul, zero_smul, map_zero]
        | hadd e1 e2 ha hb =>
          change t ((op (e1 + e2)) • z) =
            (op (e1 + e2)) • (show (dgExtModule N₁ N₂).M from t z)
          rw [MulOpposite.op_add, add_smul, add_smul, map_add]; exact congrArg₂ (· + ·) ha hb
        | htmul r s a₁ a₂ =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add _ _ ha hb => simp [smul_add, map_add] at ha hb ⊢; rw [ha, hb]
        | tmul m₁ m₂ =>
        induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
        | zero => simp | add _ _ ha hb => simp [TensorProduct.add_tmul, smul_add, map_add] at ha hb ⊢; rw [ha, hb]
        | @homogeneous p m₁ =>
        induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
        | zero => simp | add _ _ ha hb => simp [TensorProduct.tmul_add, smul_add, map_add] at ha hb ⊢; rw [ha, hb]
        | @homogeneous q m₂ =>
        -- Wait: `s₁` and `s₂` are right-linear! Check sign of `t₁` and `t₂` on `(m₁ ⊗ m₂) ◂ (a₁ ⊗ a₂)`:
        -- `t₁` has degree `-1` on factor 1, so `s₁ (m₁ ◂ a₁) ⊗ f₂ (m₂ ◂ a₂) = (s₁ m₁ ◂ a₁) ⊗ (f₂ m₂ ◂ a₂)`
        -- `t₂` shifts degree of factor 2 by `-1`, so `(-1)^{r(q-1)} (-1)^{p} = (-1)^{rq} (-1)^{p+r}`!
        have h1 : t₁ (dgExtAct M₁ M₂ (GradedTensorProduct.of R A₁.grading A₂.grading (a₁.1 ⊗ₜ[R] a₂.1)) (m₁.1 ⊗ₜ[R] m₂.1)) =
            dgExtAct N₁ N₂ (GradedTensorProduct.of R A₁.grading A₂.grading (a₁.1 ⊗ₜ[R] a₂.1)) (t₁ (m₁.1 ⊗ₜ[R] m₂.1)) := by
          rw [dgExtAct_tmul, map_zsmul]
          dsimp only [t₁]
          rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.restrictScalars_apply,
            s₁.toLinearMap.map_smul, f₂.map_smul,
            dgExtAct_tmul N₁ N₂ a₁ a₂.1 _ ⟨f₂.toFun m₂.1, f₂.map_grading q m₂.1 m₂.2⟩]
          rfl
        have h2 : t₂ (dgExtAct M₁ M₂ (GradedTensorProduct.of R A₁.grading A₂.grading (a₁.1 ⊗ₜ[R] a₂.1)) (m₁.1 ⊗ₜ[R] m₂.1)) =
            dgExtAct N₁ N₂ (GradedTensorProduct.of R A₁.grading A₂.grading (a₁.1 ⊗ₜ[R] a₂.1)) (t₂ (m₁.1 ⊗ₜ[R] m₂.1)) := by
          rw [dgExtAct_tmul, map_zsmul, ht₂_tmul (M₁.smul_mem p r m₁.1 a₁.1 m₁.2 a₁.2),
            ht₂_tmul m₁.2, map_zsmul,
            dgExtAct_tmul N₁ N₂ a₁ a₂.1 _ ⟨s₂.toLinearMap m₂.1, s₂.map_grading q m₂.1 m₂.2⟩,
            g₁.map_smul, s₂.toLinearMap.map_smul, smul_smul, smul_smul,
            ede_negOnePow_mul, ede_negOnePow_mul]
          exact congrArg (· • _) (ede_negOnePow_eq ⟨r, by ring⟩)
        change t₁ (dgExtAct M₁ M₂ (GradedTensorProduct.of R A₁.grading A₂.grading (a₁.1 ⊗ₜ[R] a₂.1)) (m₁.1 ⊗ₜ[R] m₂.1)) +
            t₂ (dgExtAct M₁ M₂ (GradedTensorProduct.of R A₁.grading A₂.grading (a₁.1 ⊗ₜ[R] a₂.1)) (m₁.1 ⊗ₜ[R] m₂.1)) =
          dgExtAct N₁ N₂ (GradedTensorProduct.of R A₁.grading A₂.grading (a₁.1 ⊗ₜ[R] a₂.1)) (t₁ (m₁.1 ⊗ₜ[R] m₂.1) + t₂ (m₁.1 ⊗ₜ[R] m₂.1))
        rw [h1, h2, map_add] }
  refine ⟨⟨tL, fun n z hz ↦ ?_, fun z ↦ ?_⟩⟩
  · refine Submodule.span_induction (p := fun w _ ↦ t w ∈ dgExtGrading N₁ N₂ (n - 1))
      ?_ (by simp [zero_mem]) (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
      (fun c _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz
    rintro _ ⟨p, q, m₁, m₂, hm₁, hm₂, hpq, rfl⟩
    change t₁ (m₁ ⊗ₜ[R] m₂) + t₂ (m₁ ⊗ₜ[R] m₂) ∈ dgExtGrading N₁ N₂ (n - 1)
    refine add_mem ?_ ?_
    · rw [show p - 1 + q = n - 1 by omega |>.symm]
      exact dgExtTmul_mem N₁ N₂ (s₁.map_grading p m₁ hm₁) (f₂.map_grading q m₂ hm₂)
    · rw [ht₂_tmul hm₁]
      exact zsmul_mem (by
        have := dgExtTmul_mem N₁ N₂ (g₁.map_grading p m₁ hm₁) (s₂.map_grading q m₂ hm₂)
        rwa [show p + (q - 1) = n - 1 by omega] at this) _
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add _ _ ha hb => simp only [map_add] at ha hb ⊢; rw [add_sub_add_comm, ha, hb]; abel
    | tmul m₁ m₂ =>
    induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
    | zero => simp | add _ _ ha hb => simp only [TensorProduct.add_tmul, map_add] at ha hb ⊢; rw [add_sub_add_comm, ha, hb]; abel
    | @homogeneous p m₁ =>
    have hs₁ := s₁.homotopy_eq m₁.1
    have hs₂ := s₂.homotopy_eq m₂
    have hdf₁ : f₁.toFun (M₁.d m₁.1) = N₁.d (f₁.toFun m₁.1) := LinearMap.congr_fun f₁.map_d m₁.1
    have hdg₁ : g₁.toFun (M₁.d m₁.1) = N₁.d (g₁.toFun m₁.1) := LinearMap.congr_fun g₁.map_d m₁.1
    have hdf₂ : f₂.toFun (M₂.d m₂) = N₂.d (f₂.toFun m₂) := LinearMap.congr_fun f₂.map_d m₂
    change f₁.toFun m₁.1 ⊗ₜ[R] f₂.toFun m₂ - g₁.toFun m₁.1 ⊗ₜ[R] g₂.toFun m₂ =
      dgExtDifferential N₁ N₂ (s₁.toLinearMap m₁.1 ⊗ₜ[R] f₂.toFun m₂ + t₂ (m₁.1 ⊗ₜ[R] m₂)) +
        t (dgExtDifferential M₁ M₂ (m₁.1 ⊗ₜ[R] m₂))
    rw [ht₂_tmul m₁.2, map_add, map_zsmul, dgExtDifferential_tmul M₁ M₂ p m₁ m₂, map_add, map_zsmul,
      dgExtDifferential_tmul N₁ N₂ (p - 1) ⟨s₁.toLinearMap m₁.1, s₁.map_grading p m₁.1 m₁.2⟩ (f₂.toFun m₂),
      dgExtDifferential_tmul N₁ N₂ p ⟨g₁.toFun m₁.1, g₁.map_grading p m₁.1 m₁.2⟩ (s₂.toLinearMap m₂)]
    change _ = _ + ((s₁.toLinearMap (M₁.d m₁.1) ⊗ₜ[R] f₂.toFun m₂ + t₂ (M₁.d m₁.1 ⊗ₜ[R] m₂)) +
      (p.negOnePow : ℤ) • (s₁.toLinearMap m₁.1 ⊗ₜ[R] f₂.toFun (M₂.d m₂) + t₂ (m₁.1 ⊗ₜ[R] M₂.d m₂)))
    rw [ht₂_tmul (M₁.d_mem p m₁.1 m₁.2), ht₂_tmul m₁.2]
    simp only [smul_add, smul_smul, ede_negOnePow_sq, one_zsmul]
    rw [hdg₁, hdf₂,
      show ((p + 1).negOnePow : ℤ) = -(p.negOnePow : ℤ) from by
        rw [Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one],
      show ((p - 1).negOnePow : ℤ) = -(p.negOnePow : ℤ) from by
        rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]]
    rw [show f₁.toFun m₁.1 ⊗ₜ[R] f₂.toFun m₂ - g₁.toFun m₁.1 ⊗ₜ[R] g₂.toFun m₂ =
        (f₁.toFun m₁.1 - g₁.toFun m₁.1) ⊗ₜ[R] f₂.toFun m₂ +
          g₁.toFun m₁.1 ⊗ₜ[R] (f₂.toFun m₂ - g₂.toFun m₂) by
        rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel,
      hs₁, hs₂, TensorProduct.add_tmul, TensorProduct.tmul_add]
    simp only [neg_smul, ← smul_assoc]; abel

private lemma extGroundMap_homotopic {M₁ N₁ M₂ N₂ : DifferentialGradedModule.{0, 0, 0} (groundDGA R)}
    {f₁ g₁ : M₁ ⟶ N₁} {f₂ g₂ : M₂ ⟶ N₂}
    (h₁ : Homotopic f₁ g₁) (h₂ : Homotopic f₂ g₂) :
    Homotopic (extGroundMap f₁ f₂) (extGroundMap g₁ g₂) := by
  obtain ⟨s⟩ := dgExtMap_homotopic h₁ h₂
  refine ⟨⟨{ toFun := s.toLinearMap.toFun
             map_add' := s.toLinearMap.map_add
             map_smul' := fun r z ↦ by
               induction r using MulOpposite.rec' with | h r0 =>
               have hr : s.toLinearMap ((show R from r0) • z) = (show R from r0) • s.toLinearMap z := by
                 simpa only [LinearMap.restrictScalars_apply, RingHom.id_apply] using
                   (s.toLinearMap.restrictScalars R).map_smul (show R from r0) z
               rw [RingHom.id_apply]
               change s.toLinearMap (op r0 • z) = op r0 • (show (extGround N₁ N₂).M from s.toLinearMap z)
               rw [ede_smul_ground, ede_smul_ground]
               exact hr },
    s.map_grading, s.homotopy_eq⟩⟩

lemma extGroundMap_comp {M₁ N₁ P₁ M₂ N₂ P₂ : DifferentialGradedModule.{0, 0, 0} (groundDGA R)}
    (f₁ : M₁ ⟶ N₁) (g₁ : N₁ ⟶ P₁) (f₂ : M₂ ⟶ N₂) (g₂ : N₂ ⟶ P₂) :
    extGroundMap (f₁ ≫ g₁) (f₂ ≫ g₂) = extGroundMap f₁ f₂ ≫ extGroundMap g₁ g₂ :=
  DifferentialGradedModule.Hom.ext (TensorProduct.ext' fun _ _ ↦ rfl)

private lemma extGroundMap_id (M₁ M₂ : DifferentialGradedModule.{0, 0, 0} (groundDGA R)) :
    extGroundMap (𝟙 M₁) (𝟙 M₂) = 𝟙 (extGround M₁ M₂) :=
  DifferentialGradedModule.Hom.ext (TensorProduct.ext' fun _ _ ↦ rfl)

/-- `homDGM A (regularModule A) M` is strictly isomorphic to `M` (over `groundDGA R`) via `f ↦ f 1`. -/
def homRegIso (A : DifferentialGradedAlgebra.{0, 0} R)
    (M : DifferentialGradedModule.{0, 0, 0} A) :
    homDGM A (regularModule A) M ≅ restrictScalars (baseHom A) M :=
  let F := fun k ↦ ↥(HomogeneousMap A (regularModule A) M k)
  let fwd : (homDGM A (regularModule A) M).M →ₗ[R] M.M :=
    DirectSum.toModule R ℤ M.M fun _ ↦
      { toFun := fun f ↦ f.val 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let bwdDeg (n : ℤ) (m : M.grading n) : HomogeneousMap A (regularModule A) M n :=
    ⟨{ toFun := fun a ↦ op a • m.1
       map_add' := fun _ _ ↦ by rw [MulOpposite.op_add, add_smul]
       map_smul' := fun c _ ↦ by rw [RingHom.id_apply, MulOpposite.op_smul, M.isScalarTower.smul_assoc] },
     fun k a ha ↦ by
       have hm := M.smul_mem n k m.1 a m.2 ha
       rwa [add_comm] at hm,
     fun b a ↦ by change op (a * b) • m.1 = op b • op a • m.1; rw [op_mul, mul_smul]⟩
  let bwd : M.M →ₗ[R] (homDGM A (regularModule A) M).M :=
    (DirectSum.toModule R ℤ (⨁ k, F k) fun n ↦
      (DirectSum.lof R ℤ F n).comp
        ({ toFun := bwdDeg n
           map_add' := fun u v ↦ Subtype.ext (LinearMap.ext fun a ↦ smul_add (op a) u.1 v.1)
           map_smul' := fun c u ↦ Subtype.ext (LinearMap.ext fun a ↦ smul_comm (op a) c u.1) } : M.grading n →ₗ[R] F n)).comp
      (DirectSum.decomposeLinearEquiv M.grading).toLinearMap
  have hfwd_of : ∀ n (f : F n), fwd (DirectSum.of F n f) = f.val 1 := fun n f ↦ by
    rw [← DirectSum.lof_eq_of R]; exact DirectSum.toModule_lof (M := F) R n f
  let homH : homDGM A (regularModule A) M ⟶ restrictScalars (baseHom A) M :=
      { toFun := fwd
        map_smul := fun x r ↦ by
          change fwd ((show R from r) • x) = op (algebraMap R A.A (show R from r)) • fwd x
          rw [map_smul, op_algebraMap_smul]
        map_grading := fun n x hx ↦ by
          obtain ⟨f, rfl⟩ := hx
          change fwd (DirectSum.of F n f) ∈ M.grading n
          rw [hfwd_of]
          have := f.property.1 0 1 (SetLike.one_mem_graded A.grading)
          rwa [zero_add] at this
        map_d := LinearMap.ext fun x ↦ by
          induction x using DirectSum.induction_on with
          | zero => simp | add _ _ h₁ h₂ => simp [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
          | of n f =>
            change fwd ((homDGM A (regularModule A) M).d (DirectSum.of F n f)) = M.d (fwd (DirectSum.of F n f))
            rw [groundDGM_of_d, hfwd_of, hfwd_of]
            change M.d (f.val 1) - DifferentialGraded.gradedSign R n • f.val (A.d 1) = M.d (f.val 1)
            rw [A.d_one, map_zero, smul_zero, sub_zero] }
  let invH : restrictScalars (baseHom A) M ⟶ homDGM A (regularModule A) M :=
      { toFun := bwd
        map_smul := fun x r ↦ by
          rw [ede_smul_ground]; exact bwd.map_smul (show R from r) x
        map_grading := fun n m hm ↦ ⟨bwdDeg n ⟨m, hm⟩, by
          have hm' : (show M.M from m) ∈ M.grading n := hm
          change DirectSum.of F n (bwdDeg n ⟨m, hm'⟩) =
            DirectSum.toModule R ℤ (⨁ k, F k) _ (DirectSum.decompose M.grading (show M.M from m))
          rw [DirectSum.decompose_of_mem M.grading hm', ← DirectSum.lof_eq_of R (M := fun i ↦ ↥(M.grading i)),
            DirectSum.toModule_lof (M := fun i ↦ ↥(M.grading i)) R]; rfl⟩
        map_d := LinearMap.ext fun m ↦ by
          induction m using DirectSum.Decomposition.inductionOn M.grading with
          | zero => simp | add _ _ h₁ h₂ => simp [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
          | @homogeneous n m =>
            have hb : ∀ {k : ℤ} {u : M.M} (hu : u ∈ M.grading k), bwd u = DirectSum.of F k (bwdDeg k ⟨u, hu⟩) :=
              fun {k u} hu ↦ by
                change DirectSum.toModule R ℤ (⨁ r, F r) _ (DirectSum.decompose M.grading u) = _
                rw [DirectSum.decompose_of_mem M.grading hu, ← DirectSum.lof_eq_of R (M := fun i ↦ ↥(M.grading i)),
                  DirectSum.toModule_lof (M := fun i ↦ ↥(M.grading i)) R]; rfl
            change bwd (M.d m.1) = (homDGM A (regularModule A) M).d (bwd m.1)
            rw [hb (M.d_mem n m.1 m.2), hb m.2, groundDGM_of_d]
            refine congrArg (DirectSum.of F (n + 1)) (Subtype.ext (LinearMap.ext fun a ↦ ?_))
            induction a using DirectSum.Decomposition.inductionOn A.grading with
            | zero => simp | add _ _ h₁ h₂ => simp [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
            | @homogeneous k a =>
              change op a.1 • M.d m.1 = M.d (op a.1 • m.1) - DifferentialGraded.gradedSign R n • (op (A.d a.1) • m.1)
              rw [M.leibniz n k m.1 a.1 m.2 a.2, ede_gradedSign_smul, add_sub_cancel_right] }
  have hlr : ∀ (u : (homDGM A (regularModule A) M).M), bwd (fwd u) = u := fun u ↦ by
    induction u using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | of n f =>
      rw [hfwd_of]
      have hf1 : f.val 1 ∈ M.grading n := by
        have := f.property.1 0 1 (SetLike.one_mem_graded A.grading); rwa [zero_add] at this
      change DirectSum.toModule R ℤ (⨁ k, F k) _ (DirectSum.decompose M.grading (f.val 1)) = DirectSum.of F n f
      rw [DirectSum.decompose_of_mem M.grading hf1, ← DirectSum.lof_eq_of R (M := fun i ↦ ↥(M.grading i)),
        DirectSum.toModule_lof (M := fun i ↦ ↥(M.grading i)) R]
      refine congrArg (DirectSum.of F n) (Subtype.ext (LinearMap.ext fun a ↦ ?_))
      change op a • f.val 1 = f.val a
      rw [← f.property.2]; change f.val (1 * a) = f.val a; rw [one_mul]
  have hrl : ∀ (u : M.M), fwd (bwd u) = u := fun u ↦ by
    induction u using DirectSum.Decomposition.inductionOn M.grading with
    | zero => rw [map_zero, map_zero]
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | @homogeneous n u =>
      change fwd (DirectSum.toModule R ℤ (⨁ k, F k) _ (DirectSum.decompose M.grading u.1)) = u.1
      rw [DirectSum.decompose_of_mem M.grading u.2, ← DirectSum.lof_eq_of R (M := fun i ↦ ↥(M.grading i)),
        DirectSum.toModule_lof (M := fun i ↦ ↥(M.grading i)) R]
      change fwd (DirectSum.of F n (bwdDeg n u)) = u.1
      rw [hfwd_of]
      change op (1 : A.A) • u.1 = u.1; simp
  ⟨homH, invH, Hom.ext (LinearMap.ext hlr), Hom.ext (LinearMap.ext hrl)⟩

/-- `dgExtModule (regularModule A₁) (regularModule A₂)` is strictly isomorphic to
`regularModule (tensorProduct A₁ A₂)`. -/
def dgExtRegularIso (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    dgExtModule (regularModule A₁) (regularModule A₂) ≅ regularModule (tensorProduct A₁ A₂) :=
  let T := tensorProduct A₁ A₂
  let fwd : (A₁.A ⊗[R] A₂.A) →ₗ[R] T.A := (GradedTensorProduct.of R A₁.grading A₂.grading).toLinearMap
  Hom.isoOfBijective
    { toFun := fwd
      map_smul := fun z e ↦ by
        induction e using dgaTensor_induction A₁ A₂ with
        | hzero => simp
        | hadd _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add, mul_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | htmul r s a₁ a₂ =>
        induction z using TensorProduct.induction_on with
        | zero => simp | add _ _ h₁ h₂ => simp [smul_add, map_add, add_mul] at h₁ h₂ ⊢; rw [h₁, h₂]
        | tmul b₁ b₂ =>
        induction b₂ using DirectSum.Decomposition.inductionOn A₂.grading with
        | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, smul_add, map_add, add_mul] at h₁ h₂ ⊢; rw [h₁, h₂]
        | @homogeneous q b₂ =>
          change fwd (dgExtAct (regularModule A₁) (regularModule A₂)
            (GradedTensorProduct.of R A₁.grading A₂.grading (a₁.1 ⊗ₜ[R] a₂.1)) (b₁ ⊗ₜ[R] b₂.1)) =
            fwd (b₁ ⊗ₜ[R] b₂.1) * fwd (a₁.1 ⊗ₜ[R] a₂.1)
          rw [dgExtAct_tmul, map_zsmul]
          change ((r * q).negOnePow : ℤ) • GradedTensorProduct.of R A₁.grading A₂.grading ((b₁ * a₁.1) ⊗ₜ[R] (b₂.1 * a₂.1)) = _
          induction b₁ using DirectSum.Decomposition.inductionOn A₁.grading with
          | zero => simp | add _ _ h₁ h₂ => simp [add_mul, TensorProduct.add_tmul, map_add, smul_add] at h₁ h₂ ⊢; rw [h₁, h₂]
          | @homogeneous p b₁ =>
            change ((r * q).negOnePow : ℤ) • GradedTensorProduct.tmul R (b₁.1 * a₁.1) (b₂.1 * a₂.1) =
              GradedTensorProduct.tmul R (b₁ : A₁.A) (b₂ : A₂.A) * GradedTensorProduct.tmul R (a₁ : A₁.A) (a₂ : A₂.A)
            rw [GradedTensorProduct.tmul_coe_mul_coe_tmul, show q * r = r * q by ring]; rfl
      map_grading := fun n z hz ↦ by
        refine Submodule.span_induction (p := fun w _ ↦ fwd w ∈ T.grading n)
          ?_ (by simp [zero_mem]) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
          (fun c _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h₁) hz
        rintro _ ⟨p, q, a₁, a₂, ha₁, ha₂, hpq, rfl⟩
        rw [← hpq]; exact Submodule.subset_span ⟨p, q, a₁, a₂, ha₁, ha₂, rfl, rfl⟩
      map_d := TensorProduct.ext' fun a₁ a₂ ↦ by
        induction a₁ using DirectSum.Decomposition.inductionOn A₁.grading with
        | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
        | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | @homogeneous p a₁ =>
        induction a₂ using DirectSum.Decomposition.inductionOn A₂.grading with
        | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
        | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | @homogeneous q a₂ =>
          change fwd (dgExtDifferential (regularModule A₁) (regularModule A₂) (a₁.1 ⊗ₜ[R] a₂.1)) = T.d (fwd (a₁.1 ⊗ₜ[R] a₂.1))
          rw [dgExtDifferential_tmul, map_add, map_zsmul]
          exact (tensorProductDifferential_tmul_aux A₁ A₂ p a₁ a₂.1).symm }
    (GradedTensorProduct.of R A₁.grading A₂.grading).bijective

/-- `homDGM` turns an isomorphism of DG modules into an isomorphism. -/
def homDGMPrecompIso {B : DifferentialGradedAlgebra.{0, 0} R}
    {N₁ N₂ P : DifferentialGradedModule.{0, 0, 0} B} (e : N₁ ≅ N₂) :
    homDGM B N₂ P ≅ homDGM B N₁ P where
  hom := homDGMPrecomp e.hom
  inv := homDGMPrecomp e.inv
  hom_inv_id := by rw [← homDGMPrecomp_comp, e.inv_hom_id, homDGMPrecomp_id]
  inv_hom_id := by rw [← homDGMPrecomp_comp, e.hom_inv_id, homDGMPrecomp_id]

/-- `extGround` turns isomorphisms into an isomorphism. -/
def extGroundIso {M₁ N₁ M₂ N₂ : DifferentialGradedModule.{0, 0, 0} (groundDGA R)}
    (e₁ : M₁ ≅ N₁) (e₂ : M₂ ≅ N₂) : extGround M₁ M₂ ≅ extGround N₁ N₂ where
  hom := extGroundMap e₁.hom e₂.hom
  inv := extGroundMap e₁.inv e₂.inv
  hom_inv_id := by rw [← extGroundMap_comp, e₁.hom_inv_id, e₂.hom_inv_id, extGroundMap_id]
  inv_hom_id := by rw [← extGroundMap_comp, e₁.inv_hom_id, e₂.inv_hom_id, extGroundMap_id]

lemma dgm_iso_bijective {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (e : M ≅ N) : Function.Bijective e.hom.toFun :=
  Function.bijective_iff_has_inverse.mpr ⟨e.inv.toFun,
    fun x ↦ LinearMap.congr_fun (congrArg Hom.toFun e.hom_inv_id) x,
    fun y ↦ LinearMap.congr_fun (congrArg Hom.toFun e.inv_hom_id) y⟩

/-- `extHom B` is a quasi-isomorphism (in fact, a strict bijection) on `(regularModule Bᵒᵖ, regularModule B)`. -/
lemma extHom_regular_quasiIso (B : DifferentialGradedAlgebra.{0, 0} R) :
    DGMQuasiIso (extHom B (regularModule (oppAlgebra B)) (regularModule B)) := by
  let eL := extGroundIso (homRegIso B (regularModule B))
    (homRegIso (oppAlgebra B) (regularModule (oppAlgebra B)))
  let eR := homDGMPrecompIso (P := regEnv B) (dgExtRegularIso (oppAlgebra B) B).symm ≪≫
    homRegIso (E B) (regEnv B)
  have hbij_comp : Function.Bijective (extHom B (regularModule (oppAlgebra B)) (regularModule B) ≫ eR.hom).toFun := by
    let φ : (B.A ⊗[R] (oppAlgebra B).A) ≃ₗ[R] (E B).A :=
      (TensorProduct.congr (opposite R B).equiv.symm (opposite R B).equiv).trans
        (GradedTensorProduct.of R (oppAlgebra B).grading B.grading)
    have hEq : (extHom B (regularModule (oppAlgebra B)) (regularModule B) ≫ eR.hom).toFun =
        φ.toLinearMap.comp eL.hom.toFun := by
      refine TensorProduct.ext' fun a₁ a₂ ↦ ?_
      induction a₁ using DirectSum.induction_on with
      | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | of n₁ g₁ =>
      induction a₂ using DirectSum.induction_on with
      | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | of n₂ g₂ =>
        change (homRegIso (E B) (regEnv B)).hom.toFun ((homDGMPrecomp (dgExtRegularIso (oppAlgebra B) B).inv).toFun
          ((extHom B (regularModule (oppAlgebra B)) (regularModule B)).toFun
            (DirectSum.of (fun r ↦ ↥(HomogeneousMap B (regularModule B) (regularModule B) r)) n₁ g₁ ⊗ₜ[R]
              DirectSum.of (fun r ↦ ↥(HomogeneousMap (oppAlgebra B) (regularModule (oppAlgebra B)) (regularModule (oppAlgebra B)) r)) n₂ g₂))) =
          φ ((homRegIso B (regularModule B)).hom.toFun
              (DirectSum.of (fun r ↦ ↥(HomogeneousMap B (regularModule B) (regularModule B) r)) n₁ g₁) ⊗ₜ[R]
            (homRegIso (oppAlgebra B) (regularModule (oppAlgebra B))).hom.toFun
              (DirectSum.of (fun r ↦ ↥(HomogeneousMap (oppAlgebra B) (regularModule (oppAlgebra B)) (regularModule (oppAlgebra B)) r)) n₂ g₂))
        rw [extHom_of_tmul, homDGMPrecomp_of]
        have h1 : (dgExtRegularIso (oppAlgebra B) B).inv.toFun 1 = (1 : (oppAlgebra B).A) ⊗ₜ[R] (1 : B.A) := by
          apply (GradedTensorProduct.of R (oppAlgebra B).grading B.grading).injective
          exact (LinearMap.congr_fun (congrArg Hom.toFun (dgExtRegularIso (oppAlgebra B) B).inv_hom_id) 1).trans rfl
        have hr1 : ∀ {A : DifferentialGradedAlgebra.{0, 0} R} {M : DifferentialGradedModule.{0, 0, 0} A}
            (n : ℤ) (g : HomogeneousMap A (regularModule A) M n),
            (homRegIso A M).hom.toFun (DirectSum.of (fun k ↦ ↥(HomogeneousMap A (regularModule A) M k)) n g) = g.val 1 :=
          fun {A M} n g ↦ by
            let F := fun k ↦ ↥(HomogeneousMap A (regularModule A) M k)
            let h (k : ℤ) : F k →ₗ[R] M.M := { toFun := fun f ↦ f.val 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
            change (DirectSum.toModule R ℤ M.M h) (DirectSum.lof R ℤ F n g) = g.val 1
            exact DirectSum.toModule_lof (R := R) (M := F) n g
        rw [hr1, hr1, hr1]
        change (extHomDeg B _ _ n₁ n₂ g₁ g₂).val ((dgExtRegularIso (oppAlgebra B) B).inv.toFun 1) =
          φ (g₁.val 1 ⊗ₜ[R] g₂.val 1)
        rw [h1, extHomDeg_tmul B _ _ g₁ g₂ (SetLike.one_mem_graded _) (SetLike.one_mem_graded _),
          mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
        rfl
    rw [hEq]; exact φ.bijective.comp (dgm_iso_bijective eL)
  exact dgmQuasiIso_of_comp_right (dgmQuasiIso_of_iso eR) (dgmQuasiIso_of_iso (Hom.isoOfBijective _ hbij_comp))

/-- Degreewise splitting from `IsAdmissibleShortExact`. -/
lemma exists_gradedSplit_of_admissible {A : DifferentialGradedAlgebra.{0, 0} R}
    {K L M : DifferentialGradedModule.{0, 0, 0} A} {f : K ⟶ L} {g : L ⟶ M}
    (h : IsAdmissibleShortExact f g) :
    ∃ (r : GradedHom L K) (s : GradedHom M L),
      (∀ k, r.toFun (f.toFun k) = k) ∧ (∀ m, g.toFun (s.toFun m) = m) ∧
      (∀ k, g.toFun (f.toFun k) = 0) ∧ (∀ l, f.toFun (r.toFun l) + s.toFun (g.toFun l) = l) := by
  obtain ⟨π, hπ⟩ := h.admissibleMono
  obtain ⟨s, hs⟩ := h.admissibleEpi
  let r : GradedHom L K :=
    { toFun := π.toFun.comp (LinearMap.id - s.toFun.comp g.toFun)
      map_smul := fun l a ↦ by
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
          g.map_smul, s.map_smul, ← smul_sub, π.map_smul]
      map_grading := fun n l hl ↦ π.map_grading n _ (sub_mem hl (s.map_grading n _ (g.map_grading n l hl))) }
  have hgf : ∀ k, g.toFun (f.toFun k) = 0 := fun k ↦ by
    have hk : f.toFun k ∈ LinearMap.ker g.toFun := h.exact ▸ ⟨k, rfl⟩
    exact hk
  refine ⟨r, s, fun k ↦ by simp [r, hgf, hπ], hs, hgf, fun l ↦ ?_⟩
  have hker : l - s.toFun (g.toFun l) ∈ LinearMap.range f.toFun := by
    rw [h.exact]; show g.toFun (l - s.toFun (g.toFun l)) = 0; rw [map_sub, hs, sub_self]
  obtain ⟨k, hk⟩ := hker
  change f.toFun (π.toFun (l - s.toFun (g.toFun l))) + s.toFun (g.toFun l) = l
  rw [← hk, hπ, hk, sub_add_cancel]

/-- Every module with `HasFiniteCellFiltration` is homotopically projective. -/
lemma kProj_of_hasFiniteCellFiltration {A : DifferentialGradedAlgebra.{0, 0} R}
    {P : DifferentialGradedModule.{0, 0, 0} A} (hP : HasFiniteCellFiltration P) : kProj A P := by
  obtain ⟨n, F, hzero, htop, hquot⟩ := hP
  have key : ∀ i ≤ n + 1, kProj A (F.obj i) := fun i hi ↦ by
    induction i with
    | zero =>
      intro Y f _
      have hz := (toHomotopyCategory A).map_isZero hzero
      exact hz.eq_of_src f 0
    | succ i ih =>
      obtain ⟨J, hJ, k, ⟨e⟩⟩ := hquot ⟨i, by omega⟩
      classical
      haveI : Fintype J := Fintype.ofFinite J
      have hses := isAdmissibleShortExact_cokernelπ (F.diagram.map (homOfLE (Nat.le_succ i))) k e
      obtain ⟨r, s, hrf, hgs, _, htot⟩ := exists_gradedSplit_of_admissible hses
      let rL : (F.obj (i + 1)).M →ₗ[A.Aᵐᵒᵖ] (F.obj i).M :=
        { toFun := r.toFun, map_add' := r.toFun.map_add, map_smul' := fun a x ↦ r.map_smul x a.unop }
      let sL : (cokernel (F.diagram.map (homOfLE (Nat.le_succ i)))).M →ₗ[A.Aᵐᵒᵖ] (F.obj (i + 1)).M :=
        { toFun := s.toFun, map_add' := s.toFun.map_add, map_smul' := fun a x ↦ s.map_smul x a.unop }
      have hcop : kProj A (∐ fun j : J ↦ shift (regularModule A) (k j)) := by
        refine kProj_pi (fun j ↦ shift (regularModule A) (k j))
          (fun j ↦ kProj_shift (leftOrthogonal_acyclic_toHomotopyCategory_regularModule A) (k j))
          (Sigma.ι fun j ↦ shift (regularModule A) (k j))
          (fun j ↦ Sigma.desc fun j' ↦ if hjj : j' = j then eqToHom (by rw [hjj]) else 0)
          fun x ↦ ?_
        -- On finite coproducts of DG modules, `∑ j, Sigma.ι j ∘ proj j = id`
        have hid : ∑ j : J, (Sigma.desc fun j' ↦ if hjj : j' = j then eqToHom (by rw [hjj]) else 0) ≫
            Sigma.ι (fun j ↦ shift (regularModule A) (k j)) j = 𝟙 _ := by
          refine Limits.colimit.hom_ext fun ⟨j₀⟩ ↦ ?_
          rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single j₀ (fun j _ hj ↦ by
            rw [← Category.assoc]; change (Sigma.ι _ j₀ ≫ Sigma.desc _) ≫ _ = 0
            rw [Sigma.ι_desc, dif_neg (Ne.symm hj), Limits.zero_comp]) (by simp), ← Category.assoc]
          change (Sigma.ι _ j₀ ≫ Sigma.desc _) ≫ _ = _
          rw [Sigma.ι_desc, dif_pos rfl, eqToHom_refl, Category.id_comp]
        have := LinearMap.congr_fun (congrArg Hom.toFun hid) x
        rwa [edq_hom_sum_toFun] at this
      exact kProj_of_rightSplitSES _ _ rL sL r.map_grading s.map_grading hrf hgs htot
        (ih (by omega)) (kProj_of_iso e.symm hcop)
  exact kProj_of_iso (asIso (F.ι.app (n + 1))) (key (n + 1) le_rfl)

/-- Strict isomorphism `homDGM B (shift N k) P ≅ shift (homDGM B N P) (-k)` via
`g ∈ deg n ↦ (-1)^{n * k} • g`. -/
def homDGMShiftIso (B : DifferentialGradedAlgebra.{0, 0} R)
    (N P : DifferentialGradedModule.{0, 0, 0} B) (k : ℤ) :
    homDGM B (shift N k) P ≅ shift (homDGM B N P) (-k) :=
  let F1 := fun n ↦ ↥(HomogeneousMap B (shift N k) P n)
  let F2 := fun n ↦ ↥(HomogeneousMap B N P n)
  let fwdDeg (n : ℤ) (g : F1 n) : F2 (n - k) :=
    ⟨((n * k).negOnePow : ℤ) • g.val, fun i x hx ↦ zsmul_mem (by
        have := g.property.1 (i - k) x (by show x ∈ N.grading (i - k + k); rwa [sub_add_cancel])
        rwa [show i - k + n = i + (n - k) by ring] at this) _,
     fun b x ↦ by
       change ((n * k).negOnePow : ℤ) • g.val (op b • x) = op b • (((n * k).negOnePow : ℤ) • g.val x)
       rw [g.property.2, smul_comm]⟩
  let bwdDeg (n : ℤ) (g : F2 n) : F1 (n + k) :=
    ⟨(((n + k) * k).negOnePow : ℤ) • g.val, fun i x hx ↦ zsmul_mem (by
        have := g.property.1 (i + k) x hx
        rwa [show i + k + n = i + (n + k) by ring] at this) _,
     fun b x ↦ by
       change (((n + k) * k).negOnePow : ℤ) • g.val (op b • x) = op b • ((((n + k) * k).negOnePow : ℤ) • g.val x)
       rw [g.property.2, smul_comm]⟩
  let fwd : (⨁ n, F1 n) →ₗ[R] (⨁ n, F2 n) :=
    DirectSum.toModule R ℤ (⨁ n, F2 n) fun n ↦ (DirectSum.lof R ℤ F2 (n - k)).comp
      ({ toFun := fwdDeg n
         map_add' := fun u v ↦ Subtype.ext (LinearMap.ext fun y ↦ smul_add ((n * k).negOnePow : ℤ) (u.val y) (v.val y))
         map_smul' := fun c u ↦ Subtype.ext (LinearMap.ext fun y ↦ smul_comm ((n * k).negOnePow : ℤ) c (u.val y)) } : F1 n →ₗ[R] F2 (n - k))
  let bwd : (⨁ n, F2 n) →ₗ[R] (⨁ n, F1 n) :=
    DirectSum.toModule R ℤ (⨁ n, F1 n) fun n ↦ (DirectSum.lof R ℤ F1 (n + k)).comp
      ({ toFun := bwdDeg n
         map_add' := fun u v ↦ Subtype.ext (LinearMap.ext fun y ↦ smul_add (((n + k) * k).negOnePow : ℤ) (u.val y) (v.val y))
         map_smul' := fun c u ↦ Subtype.ext (LinearMap.ext fun y ↦ smul_comm (((n + k) * k).negOnePow : ℤ) c (u.val y)) } : F2 n →ₗ[R] F1 (n + k))
  have hfwd_of : ∀ n (g : F1 n), fwd (DirectSum.of F1 n g) = DirectSum.of F2 (n - k) (fwdDeg n g) :=
    fun n g ↦ by rw [← DirectSum.lof_eq_of R (M := F1)]; exact DirectSum.toModule_lof (M := F1) R n g
  have hbwd_of : ∀ n (g : F2 n), bwd (DirectSum.of F2 n g) = DirectSum.of F1 (n + k) (bwdDeg n g) :=
    fun n g ↦ by rw [← DirectSum.lof_eq_of R (M := F2)]; exact DirectSum.toModule_lof (M := F2) R n g
  have hof_eq : ∀ {a b : ℤ} (h : a = b) (u : F2 a) (v : F2 b), u.val = v.val →
      DirectSum.of F2 a u = DirectSum.of F2 b v := by rintro a _ rfl u v huv; exact congrArg _ (Subtype.ext huv)
  let homH : homDGM B (shift N k) P ⟶ shift (homDGM B N P) (-k) :=
      { toFun := fwd
        map_smul := fun x r ↦ by
          change fwd ((show R from r) • x) = (show R from r) • fwd x; exact map_smul fwd _ _
        map_grading := fun n x hx ↦ by
          obtain ⟨g, rfl⟩ := hx
          refine ⟨⟨(fwdDeg n g).val, by
            let u := (fwdDeg n g).val
            have hu : u ∈ HomogeneousMap B N P (n - k) := (fwdDeg n g).property
            rwa [sub_eq_add_neg] at hu⟩, ?_⟩
          change DirectSum.of F2 (n + -k) _ = fwd (DirectSum.of F1 n g)
          rw [hfwd_of]
          exact hof_eq (sub_eq_add_neg n k).symm _ _ rfl
        map_d := LinearMap.ext fun x ↦ by
          induction x using DirectSum.induction_on with
          | zero => simp | add _ _ h₁ h₂ => simp [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
          | of n g =>
            change fwd ((homDGM B (shift N k) P).d (DirectSum.of F1 n g)) =
              ((-k).negOnePow : ℤ) • (homDGM B N P).d (fwd (DirectSum.of F1 n g))
            rw [groundDGM_of_d, hfwd_of, hfwd_of, groundDGM_of_d, ← map_zsmul (DirectSum.of F2 (n - k + 1))]
            refine hof_eq (by ring) _ _ (LinearMap.ext fun y ↦ ?_)
            change (((n + 1) * k).negOnePow : ℤ) • (P.d (g.val y) -
                DifferentialGraded.gradedSign R n • g.val ((k.negOnePow : ℤ) • N.d y)) =
              ((-k).negOnePow : ℤ) • (P.d (((n * k).negOnePow : ℤ) • g.val y) -
                DifferentialGraded.gradedSign R (n - k) • (((n * k).negOnePow : ℤ) • g.val (N.d y)))
            simp only [map_zsmul, ede_gradedSign_smul, smul_sub, smul_smul, ede_negOnePow_mul]
            refine congrArg₂ (· - ·)
              (congrArg (· • _) (ede_negOnePow_eq ⟨k, by ring⟩))
              (congrArg (· • _) (ede_negOnePow_eq ⟨2 * k, by ring⟩)) }
  let invH : shift (homDGM B N P) (-k) ⟶ homDGM B (shift N k) P :=
      { toFun := bwd
        map_smul := fun x r ↦ by
          change bwd ((show R from r) • x) = (show R from r) • bwd x; exact map_smul bwd _ _
        map_grading := fun n x hx ↦ by
          obtain ⟨g, rfl⟩ := hx
          have hg : g.val ∈ HomogeneousMap B N P (n - k) := by
            let u := g.val
            have hu : u ∈ HomogeneousMap B N P (n + -k) := g.property
            rwa [← sub_eq_add_neg] at hu
          refine ⟨⟨((n * k).negOnePow : ℤ) • g.val, fun i y hy ↦ zsmul_mem (by
              have := hg.1 (i + k) y hy; rwa [show i + k + (n - k) = i + n by ring] at this) _,
            fun b y ↦ by change ((n * k).negOnePow : ℤ) • g.val (op b • y) = op b • (((n * k).negOnePow : ℤ) • g.val y); rw [hg.2, smul_comm]⟩, ?_⟩
          change DirectSum.of F1 n _ = bwd (DirectSum.of F2 (n + -k) g)
          rw [hbwd_of]
          have haux : ∀ {a b : ℤ} (h : a = b) (u : F1 a) (v : F1 b), u.val = v.val →
              DirectSum.of F1 a u = DirectSum.of F1 b v := by rintro a _ rfl u v huv; exact congrArg _ (Subtype.ext huv)
          exact haux (by ring) _ _ (by dsimp [bwdDeg]; rw [neg_add_cancel_right])
        map_d := LinearMap.ext fun x ↦ by
          induction x using DirectSum.induction_on with
          | zero => simp | add _ _ h₁ h₂ => simp [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
          | of n g =>
            change bwd (((-k).negOnePow : ℤ) • (homDGM B N P).d (DirectSum.of F2 n g)) =
              (homDGM B (shift N k) P).d (bwd (DirectSum.of F2 n g))
            rw [map_zsmul, groundDGM_of_d, hbwd_of, hbwd_of, groundDGM_of_d, ← map_zsmul (DirectSum.of F1 (n + 1 + k))]
            have haux : ∀ {a b : ℤ} (h : a = b) (u : F1 a) (v : F1 b), u.val = v.val →
                DirectSum.of F1 a u = DirectSum.of F1 b v := by rintro a _ rfl u v huv; exact congrArg _ (Subtype.ext huv)
            refine haux (by ring) _ _ (LinearMap.ext fun y ↦ ?_)
            change ((-k).negOnePow : ℤ) • ((((n + 1 + k) * k).negOnePow : ℤ) • (P.d (g.val y) -
                DifferentialGraded.gradedSign R n • g.val (N.d y))) =
              P.d ((((n + k) * k).negOnePow : ℤ) • g.val y) -
                DifferentialGraded.gradedSign R (n + k) • ((((n + k) * k).negOnePow : ℤ) • g.val ((k.negOnePow : ℤ) • N.d y))
            simp only [map_zsmul, ede_gradedSign_smul, smul_sub, smul_smul, ede_negOnePow_mul]
            refine congrArg₂ (· - ·)
              (congrArg (· • _) (ede_negOnePow_eq ⟨0, by ring⟩))
              (congrArg (· • _) (ede_negOnePow_eq ⟨-k, by ring⟩)) }
  have hlr : ∀ (u : ⨁ n, F1 n), bwd (fwd u) = u := fun u ↦ by
    induction u using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | of n g =>
      rw [hfwd_of, hbwd_of]
      have haux : ∀ {a b : ℤ} (h : a = b) (u : F1 a) (v : F1 b), u.val = v.val →
          DirectSum.of F1 a u = DirectSum.of F1 b v := by rintro a _ rfl u v huv; exact congrArg _ (Subtype.ext huv)
      exact haux (by ring) _ _ (by dsimp [bwdDeg, fwdDeg]; rw [sub_add_cancel, smul_smul, ede_negOnePow_sq, one_zsmul])
  have hrl : ∀ (u : ⨁ n, F2 n), fwd (bwd u) = u := fun u ↦ by
    induction u using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | of n g =>
      rw [hbwd_of, hfwd_of]
      exact hof_eq (by ring) _ _ (by dsimp [fwdDeg, bwdDeg]; rw [smul_smul, ede_negOnePow_sq, one_zsmul])
  ⟨homH, invH, Hom.ext (LinearMap.ext hlr), Hom.ext (LinearMap.ext hrl)⟩

lemma homDGMShiftIso_of (B : DifferentialGradedAlgebra.{0, 0} R)
    (N P : DifferentialGradedModule.{0, 0, 0} B) (k n : ℤ)
    (g : HomogeneousMap B (shift N k) P n) :
    (homDGMShiftIso B N P k).hom.toFun
      (DirectSum.of (fun r ↦ ↥(HomogeneousMap B (shift N k) P r)) n g) =
      DirectSum.of (fun r ↦ ↥(HomogeneousMap B N P r)) (n - k)
        ⟨((n * k).negOnePow : ℤ) • g.val, fun i x hx ↦ zsmul_mem (by
            have := g.property.1 (i - k) x (by show x ∈ N.grading (i - k + k); rwa [sub_add_cancel])
            rwa [show i - k + n = i + (n - k) by ring] at this) _,
         fun b x ↦ by
           change ((n * k).negOnePow : ℤ) • g.val (op b • x) = op b • (((n * k).negOnePow : ℤ) • g.val x)
           rw [g.property.2, smul_comm]⟩ := by
  unfold homDGMShiftIso
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [← DirectSum.lof_eq_of R (M := fun r ↦ ↥(HomogeneousMap B (shift N k) P r))]
  exact DirectSum.toModule_lof (R := R) (M := fun r ↦ ↥(HomogeneousMap B (shift N k) P r)) n g

/-- `dgExtModule (shift X₁ k) X₂ ≅ shift (dgExtModule X₁ X₂) k` (identity on underlying module). -/
def dgExtShiftLeftIso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (X₁ : DifferentialGradedModule.{0, 0, 0} A₁) (X₂ : DifferentialGradedModule.{0, 0, 0} A₂) (k : ℤ) :
    dgExtModule (shift X₁ k) X₂ ≅ shift (dgExtModule X₁ X₂) k :=
  Hom.isoOfBijective
    { toFun := LinearMap.id
      map_smul := fun z e ↦ by
        induction e using dgaTensor_induction A₁ A₂ with
        | hzero => simp | hadd _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul] at h₁ h₂ ⊢; rw [h₁, h₂]
        | htmul _ _ a₁ a₂ =>
        induction z using TensorProduct.induction_on with
        | zero => simp | add _ _ h₁ h₂ => simp [smul_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | tmul x₁ x₂ =>
        induction x₂ using DirectSum.Decomposition.inductionOn X₂.grading with
        | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, smul_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | @homogeneous q x₂ =>
          change dgExtAct (shift X₁ k) X₂ (GradedTensorProduct.of R A₁.grading A₂.grading (a₁.1 ⊗ₜ[R] a₂.1)) (x₁ ⊗ₜ[R] x₂.1) =
            dgExtAct X₁ X₂ (GradedTensorProduct.of R A₁.grading A₂.grading (a₁.1 ⊗ₜ[R] a₂.1)) (x₁ ⊗ₜ[R] x₂.1)
          rw [dgExtAct_tmul, dgExtAct_tmul]
      map_grading := fun n z hz ↦ by
        refine Submodule.span_induction (p := fun w _ ↦ w ∈ dgExtGrading X₁ X₂ (n + k))
          ?_ (by simp [zero_mem]) (fun _ _ _ _ h₁ h₂ ↦ add_mem h₁ h₂)
          (fun c _ _ h₁ ↦ Submodule.smul_mem _ c h₁) hz
        rintro _ ⟨p, q, x₁, x₂, hx₁, hx₂, hpq, rfl⟩
        have := dgExtTmul_mem X₁ X₂ hx₁ hx₂
        rwa [show p + k + q = n + k by omega] at this
      map_d := TensorProduct.ext' fun x₁ x₂ ↦ by
        induction x₁ using DirectSum.Decomposition.inductionOn X₁.grading with
        | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | @homogeneous p x₁ =>
          have hx₁' : x₁.1 ∈ (shift X₁ k).grading (p - k) := by
            have := x₁.2; show x₁.1 ∈ X₁.grading (p - k + k); rwa [sub_add_cancel]
          change dgExtDifferential (shift X₁ k) X₂ (x₁.1 ⊗ₜ[R] x₂) = (k.negOnePow : ℤ) • dgExtDifferential X₁ X₂ (x₁.1 ⊗ₜ[R] x₂)
          rw [dgExtDifferential_tmul (shift X₁ k) X₂ (p - k) ⟨x₁.1, hx₁'⟩ x₂,
            dgExtDifferential_tmul X₁ X₂ p x₁ x₂, smul_add, smul_smul, ede_negOnePow_mul]
          change (k.negOnePow : ℤ) • (X₁.d x₁.1 ⊗ₜ[R] x₂) + _ = _
          exact congrArg (_ + ·) (congrArg (· • _) (ede_negOnePow_eq ⟨-k, by ring⟩)) }
    Function.bijective_id

/-- `dgExtModule X₁ (shift X₂ k) ≅ shift (dgExtModule X₁ X₂) k` via
`x₁ ⊗ₜ x₂ ↦ (-1)^{k * |x₁|} (x₁ ⊗ₜ x₂)`. -/
def dgExtShiftRightIso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (X₁ : DifferentialGradedModule.{0, 0, 0} A₁) (X₂ : DifferentialGradedModule.{0, 0, 0} A₂) (k : ℤ) :
    dgExtModule X₁ (shift X₂ k) ≅ shift (dgExtModule X₁ X₂) k :=
  let sgn : X₁.M →ₗ[R] X₁.M :=
    (DirectSum.toModule R ℤ X₁.M fun p ↦
      { toFun := fun x ↦ ((k * p).negOnePow : ℤ) • x.1
        map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun c _ ↦ smul_comm _ c _ }).comp
      (DirectSum.decomposeLinearEquiv X₁.grading).toLinearMap
  have hsgn_of : ∀ {p : ℤ} {x : X₁.M} (hx : x ∈ X₁.grading p), sgn x = ((k * p).negOnePow : ℤ) • x :=
    fun {p x} hx ↦ by
      change DirectSum.toModule R ℤ X₁.M _ (DirectSum.decompose X₁.grading x) = _
      rw [DirectSum.decompose_of_mem X₁.grading hx, ← DirectSum.lof_eq_of R (M := fun i ↦ ↥(X₁.grading i))]
      exact DirectSum.toModule_lof (M := fun i ↦ ↥(X₁.grading i)) R p ⟨x, hx⟩
  let fwd : (X₁.M ⊗[R] X₂.M) →ₗ[R] (X₁.M ⊗[R] X₂.M) := TensorProduct.map sgn LinearMap.id
  have hsq : fwd.comp fwd = LinearMap.id := TensorProduct.ext' fun x₁ x₂ ↦ by
    induction x₁ using DirectSum.Decomposition.inductionOn X₁.grading with
    | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | @homogeneous p x₁ =>
      change sgn (sgn x₁.1) ⊗ₜ[R] x₂ = x₁.1 ⊗ₜ[R] x₂
      rw [hsgn_of x₁.2, map_zsmul, hsgn_of x₁.2, smul_smul, ede_negOnePow_sq, one_zsmul]
  have hsmul : ∀ (z : X₁.M ⊗[R] X₂.M) (e : (tensorProduct A₁ A₂).A),
      fwd (dgExtAct X₁ (shift X₂ k) e z) = dgExtAct X₁ X₂ e (fwd z) := fun z e ↦ by
    induction e using dgaTensor_induction A₁ A₂ with
    | hzero => simp | hadd _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | htmul r _ a₁ a₂ =>
    induction z using TensorProduct.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp [smul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | tmul x₁ x₂ =>
    induction x₁ using DirectSum.Decomposition.inductionOn X₁.grading with
    | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, smul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | @homogeneous p x₁ =>
    induction x₂ using DirectSum.Decomposition.inductionOn X₂.grading with
    | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, smul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | @homogeneous q x₂ =>
      have hx₂' : x₂.1 ∈ (shift X₂ k).grading (q - k) := by
        have := x₂.2; show x₂.1 ∈ X₂.grading (q - k + k); rwa [sub_add_cancel]
      rw [dgExtAct_tmul X₁ (shift X₂ k) a₁ a₂.1 x₁.1 ⟨x₂.1, hx₂'⟩, map_zsmul]
      change ((r * (q - k)).negOnePow : ℤ) • (sgn (op a₁.1 • x₁.1) ⊗ₜ[R] (op a₂.1 • x₂.1)) =
        dgExtAct X₁ X₂ _ (sgn x₁.1 ⊗ₜ[R] x₂.1)
      rw [hsgn_of (X₁.smul_mem p r x₁.1 a₁.1 x₁.2 a₁.2), hsgn_of x₁.2, edq_zsmul_tmul,
        edq_zsmul_tmul, map_zsmul, dgExtAct_tmul X₁ X₂ a₁ a₂.1 x₁.1 x₂, smul_smul, smul_smul,
        ede_negOnePow_mul, ede_negOnePow_mul]
      exact congrArg (· • _) (ede_negOnePow_eq ⟨0, by ring⟩)
  have hd : fwd.comp (dgExtDifferential X₁ (shift X₂ k)) =
      (k.negOnePow : ℤ) • (dgExtDifferential X₁ X₂).comp fwd := TensorProduct.ext' fun x₁ x₂ ↦ by
    induction x₁ using DirectSum.Decomposition.inductionOn X₁.grading with
    | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | @homogeneous p x₁ =>
      change fwd (dgExtDifferential X₁ (shift X₂ k) (x₁.1 ⊗ₜ[R] x₂)) =
        (k.negOnePow : ℤ) • dgExtDifferential X₁ X₂ (sgn x₁.1 ⊗ₜ[R] x₂)
      rw [dgExtDifferential_tmul X₁ (shift X₂ k) p x₁ x₂, map_add, map_zsmul, hsgn_of x₁.2,
        edq_zsmul_tmul, map_zsmul, dgExtDifferential_tmul X₁ X₂ p x₁ x₂]
      change sgn (X₁.d x₁.1) ⊗ₜ[R] (show X₂.M from x₂) + (p.negOnePow : ℤ) • (sgn x₁.1 ⊗ₜ[R] ((k.negOnePow : ℤ) • X₂.d x₂)) = _
      rw [hsgn_of (X₁.d_mem p x₁.1 x₁.2), hsgn_of x₁.2, edq_zsmul_tmul, edq_tmul_zsmul,
        edq_zsmul_tmul]
      simp only [smul_add, smul_smul, ede_negOnePow_mul]
      exact congrArg₂ (· + ·) (congrArg (· • _) (ede_negOnePow_eq ⟨0, by ring⟩))
        (congrArg (· • _) (ede_negOnePow_eq ⟨0, by ring⟩))
  Hom.isoOfBijective
    { toFun := fwd, map_smul := hsmul
      map_grading := fun n z hz ↦ by
        refine Submodule.span_induction (p := fun w _ ↦ fwd w ∈ dgExtGrading X₁ X₂ (n + k))
          ?_ (by simp [zero_mem]) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
          (fun c _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h₁) hz
        rintro _ ⟨p, q, x₁, x₂, hx₁, hx₂, hpq, rfl⟩
        change sgn x₁ ⊗ₜ[R] x₂ ∈ dgExtGrading X₁ X₂ (n + k)
        rw [hsgn_of hx₁, edq_zsmul_tmul]
        exact zsmul_mem (by have := dgExtTmul_mem X₁ X₂ hx₁ hx₂; rwa [show p + (q + k) = n + k by omega] at this) _
      map_d := hd }
    (Function.bijective_iff_has_inverse.mpr ⟨fwd, fun z ↦ LinearMap.congr_fun hsq z, fun z ↦ LinearMap.congr_fun hsq z⟩)

private lemma dgExtShiftRightIso_hom_tmul {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (X₁ : DifferentialGradedModule.{0, 0, 0} A₁) (X₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (k p : ℤ) {x₁ : X₁.M} (hx₁ : x₁ ∈ X₁.grading p) (x₂ : X₂.M) :
    (dgExtShiftRightIso X₁ X₂ k).hom.toFun (x₁ ⊗ₜ[R] x₂) =
      ((k * p).negOnePow : ℤ) • (x₁ ⊗ₜ[R] x₂) := by
  let F := fun i ↦ ↥(X₁.grading i)
  let sgn : X₁.M →ₗ[R] X₁.M :=
    (DirectSum.toModule R ℤ X₁.M fun i ↦
      ({ toFun := fun x ↦ ((k * i).negOnePow : ℤ) • x.1
         map_add' := fun _ _ ↦ smul_add _ _ _
         map_smul' := fun c _ ↦ smul_comm _ c _ } : F i →ₗ[R] X₁.M)).comp
      (DirectSum.decomposeLinearEquiv X₁.grading).toLinearMap
  change sgn x₁ ⊗ₜ[R] x₂ = ((k * p).negOnePow : ℤ) • (x₁ ⊗ₜ[R] x₂)
  dsimp only [sgn]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem X₁.grading hx₁, ← DirectSum.lof_eq_of R (M := F),
    DirectSum.toModule_lof (M := F) R p ⟨x₁, hx₁⟩]
  exact edq_zsmul_tmul _ _ _

private lemma dgExtShiftRightIso_inv_tmul {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (X₁ : DifferentialGradedModule.{0, 0, 0} A₁) (X₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (k p : ℤ) {x₁ : X₁.M} (hx₁ : x₁ ∈ X₁.grading p) (x₂ : X₂.M) :
    (dgExtShiftRightIso X₁ X₂ k).inv.toFun (x₁ ⊗ₜ[R] x₂) =
      ((k * p).negOnePow : ℤ) • (x₁ ⊗ₜ[R] x₂) := by
  apply (dgm_iso_bijective (dgExtShiftRightIso X₁ X₂ k)).1
  have h1 := LinearMap.congr_fun (congrArg Hom.toFun (dgExtShiftRightIso X₁ X₂ k).inv_hom_id) (x₁ ⊗ₜ[R] x₂)
  change (dgExtShiftRightIso X₁ X₂ k).hom.toFun ((dgExtShiftRightIso X₁ X₂ k).inv.toFun (x₁ ⊗ₜ[R] x₂)) = x₁ ⊗ₜ[R] x₂ at h1
  rw [h1, map_zsmul, dgExtShiftRightIso_hom_tmul X₁ X₂ k p hx₁ x₂, smul_smul, ede_negOnePow_sq, one_zsmul]

private lemma edq_dgmQuasiIso_shift {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (f : M ⟶ N) (k : ℤ) (hf : DGMQuasiIso f) :
    DGMQuasiIso ((shiftFunctor (DifferentialGradedModule.{0, 0, 0} A) k).map f) := by
  refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
  · have hdy' : N.d y = 0 := by
      have h1 : (k.negOnePow : ℤ) • N.d y = 0 := hdy
      have h2 := congrArg ((k.negOnePow : ℤ) • ·) h1
      rwa [smul_smul, ede_negOnePow_sq, one_zsmul, smul_zero] at h2
    obtain ⟨x, z, hxm, hdx, hzm, hdz⟩ := hf.1 (m + k) y hy hdy'
    refine ⟨x, (k.negOnePow : ℤ) • z, hxm, ?_,
      zsmul_mem (show z ∈ N.grading (m - 1 + k) by rwa [show m - 1 + k = m + k - 1 by ring]) _, ?_⟩
    · change (k.negOnePow : ℤ) • M.d x = 0; rw [hdx, smul_zero]
    · change (k.negOnePow : ℤ) • N.d ((k.negOnePow : ℤ) • z) = f.toFun x - (show N.M from y)
      rw [map_zsmul, smul_smul, ede_negOnePow_sq, one_zsmul, hdz]
  · have hdx' : M.d x = 0 := by
      have h1 : (k.negOnePow : ℤ) • M.d x = 0 := hdx
      have h2 := congrArg ((k.negOnePow : ℤ) • ·) h1
      rwa [smul_smul, ede_negOnePow_sq, one_zsmul, smul_zero] at h2
    obtain ⟨u, hum, hdu⟩ := hf.2 (m + k) x (show x ∈ M.grading (m + k + 1) by rwa [show m + k + 1 = m + 1 + k by ring])
      hdx' ⟨(k.negOnePow : ℤ) • y, zsmul_mem hy _, by
        rw [map_zsmul]; exact hdy⟩
    exact ⟨(k.negOnePow : ℤ) • u, zsmul_mem hum _, by
      change (k.negOnePow : ℤ) • M.d ((k.negOnePow : ℤ) • u) = x
      rw [map_zsmul, smul_smul, ede_negOnePow_sq, one_zsmul, hdu]⟩

private lemma extHom_quasiIso_of_shift_right {B : DifferentialGradedAlgebra.{0, 0} R}
    (X₁ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra B))
    (X₂ : DifferentialGradedModule.{0, 0, 0} B) (k : ℤ)
    (h : DGMQuasiIso (extHom B X₁ X₂)) : DGMQuasiIso (extHom B X₁ (shift X₂ k)) := by
  let eL : extGround (homDGM B (shift X₂ k) (regularModule B))
        (homDGM (oppAlgebra B) X₁ (regularModule (oppAlgebra B))) ≅
      shift (extGround (homDGM B X₂ (regularModule B))
        (homDGM (oppAlgebra B) X₁ (regularModule (oppAlgebra B)))) (-k) :=
    extGroundIso (homDGMShiftIso B X₂ (regularModule B) k) (Iso.refl _) ≪≫
      (let e := dgExtShiftLeftIso (homDGM B X₂ (regularModule B))
        (homDGM (oppAlgebra B) X₁ (regularModule (oppAlgebra B))) (-k)
       { hom := { toFun := e.hom.toFun, map_smul := fun x r ↦ by
                   rw [ede_smul_ground, ede_smul_ground]; exact e.hom.toFun.map_smul _ _
                  map_grading := e.hom.map_grading, map_d := e.hom.map_d }
         inv := { toFun := e.inv.toFun, map_smul := fun x r ↦ by
                   rw [ede_smul_ground, ede_smul_ground]; exact e.inv.toFun.map_smul _ _
                  map_grading := e.inv.map_grading, map_d := e.inv.map_d }
         hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
           LinearMap.congr_fun (congrArg Hom.toFun e.hom_inv_id) z)
         inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
           LinearMap.congr_fun (congrArg Hom.toFun e.inv_hom_id) z) })
  let eR : homDGM (E B) (dgExtModule X₁ (shift X₂ k)) (regEnv B) ≅
      shift (homDGM (E B) (dgExtModule X₁ X₂) (regEnv B)) (-k) :=
    homDGMPrecompIso (dgExtShiftRightIso X₁ X₂ k).symm ≪≫
      homDGMShiftIso (E B) (dgExtModule X₁ X₂) (regEnv B) k
  let fShift : shift (extGround (homDGM B X₂ (regularModule B))
        (homDGM (oppAlgebra B) X₁ (regularModule (oppAlgebra B)))) (-k) ⟶
      shift (homDGM (E B) (dgExtModule X₁ X₂) (regEnv B)) (-k) :=
    (shiftFunctor (DifferentialGradedModule.{0, 0, 0} (groundDGA R)) (-k)).map (extHom B X₁ X₂)
  have hfShift : DGMQuasiIso fShift := edq_dgmQuasiIso_shift (extHom B X₁ X₂) (-k) h
  have hsq : extHom B X₁ (shift X₂ k) ≫ eR.hom = eL.hom ≫ fShift := by
    refine DifferentialGradedModule.Hom.ext (TensorProduct.ext' fun a₁ a₂ ↦ ?_)
    induction a₁ using DirectSum.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | of n₁ g₁ =>
    induction a₂ using DirectSum.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | of n₂ g₂ =>
      change (homDGMShiftIso (E B) (dgExtModule X₁ X₂) (regEnv B) k).hom.toFun
        ((homDGMPrecomp (dgExtShiftRightIso X₁ X₂ k).inv).toFun
          ((extHom B X₁ (shift X₂ k)).toFun
            (DirectSum.of (fun r ↦ ↥(HomogeneousMap B (shift X₂ k) (regularModule B) r)) n₁ g₁ ⊗ₜ[R]
              DirectSum.of (fun r ↦ ↥(HomogeneousMap (oppAlgebra B) X₁ (regularModule (oppAlgebra B)) r)) n₂ g₂))) =
        (extHom B X₁ X₂).toFun
          ((homDGMShiftIso B X₂ (regularModule B) k).hom.toFun
            (DirectSum.of (fun r ↦ ↥(HomogeneousMap B (shift X₂ k) (regularModule B) r)) n₁ g₁) ⊗ₜ[R]
            DirectSum.of (fun r ↦ ↥(HomogeneousMap (oppAlgebra B) X₁ (regularModule (oppAlgebra B)) r)) n₂ g₂)
      rw [extHom_of_tmul, homDGMPrecomp_of, homDGMShiftIso_of, homDGMShiftIso_of, extHom_of_tmul]
      have haux : ∀ {a b : ℤ} (hab : a = b)
          (u : HomogeneousMap (E B) (dgExtModule X₁ X₂) (regEnv B) a)
          (v : HomogeneousMap (E B) (dgExtModule X₁ X₂) (regEnv B) b), u.val = v.val →
          DirectSum.of (fun r ↦ ↥(HomogeneousMap (E B) (dgExtModule X₁ X₂) (regEnv B) r)) a u =
            DirectSum.of (fun r ↦ ↥(HomogeneousMap (E B) (dgExtModule X₁ X₂) (regEnv B) r)) b v := by
        rintro a _ rfl u v huv; exact congrArg _ (Subtype.ext huv)
      refine haux (by ring) _ _ (TensorProduct.ext' fun x₁ x₂ ↦ ?_)
      induction x₁ using DirectSum.Decomposition.inductionOn X₁.grading with
      | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
      | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add]; rw [h₁, h₂]
      | @homogeneous k₁ x₁ =>
      induction x₂ using DirectSum.Decomposition.inductionOn X₂.grading with
      | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
      | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add]; rw [h₁, h₂]
      | @homogeneous k₂ x₂ =>
        have hx₂' : x₂.1 ∈ (shift X₂ k).grading (k₂ - k) := by
          change x₂.1 ∈ X₂.grading (k₂ - k + k); rw [sub_add_cancel]; exact x₂.2
        have hs := dgExtShiftRightIso_inv_tmul X₁ X₂ k k₁ x₁.2 x₂.1
        change (((n₁ + n₂) * k).negOnePow : ℤ) •
            (extHomDeg B X₁ (shift X₂ k) n₁ n₂ g₁ g₂).val ((dgExtShiftRightIso X₁ X₂ k).inv.toFun (x₁.1 ⊗ₜ[R] x₂.1)) =
          (extHomDeg B X₁ X₂ (n₁ - k) n₂ _ g₂).val (x₁.1 ⊗ₜ[R] x₂.1)
        rw [hs, map_zsmul, extHomDeg_tmul B X₁ (shift X₂ k) g₁ g₂ x₁.2 hx₂',
          extHomDeg_tmul B X₁ X₂ _ g₂ x₁.2 x₂.2]
        change _ = (((n₂ + k₁) * k₂).negOnePow : ℤ) • pt B (((n₁ * k).negOnePow : ℤ) • g₁.val x₂.1) _
        have hpt : pt B (((n₁ * k).negOnePow : ℤ) • g₁.val x₂.1) ((opposite R B).equiv (g₂.val x₁.1)) =
            ((n₁ * k).negOnePow : ℤ) • pt B (g₁.val x₂.1) ((opposite R B).equiv (g₂.val x₁.1)) := by
          rw [pt, map_zsmul]; rfl
        rw [hpt, smul_smul, smul_smul, smul_smul, ede_negOnePow_mul, ede_negOnePow_mul, ede_negOnePow_mul]
        exact congrArg (· • _) (ede_negOnePow_eq ⟨0, by ring⟩)
  exact dgmQuasiIso_of_comp_right (dgmQuasiIso_of_iso eR)
    (hsq.symm ▸ dgmQuasiIso_comp (dgmQuasiIso_of_iso eL) hfShift)

private lemma extHom_quasiIso_of_shift_left {B : DifferentialGradedAlgebra.{0, 0} R}
    (X₁ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra B))
    (X₂ : DifferentialGradedModule.{0, 0, 0} B) (k : ℤ)
    (h : DGMQuasiIso (extHom B X₁ X₂)) : DGMQuasiIso (extHom B (shift X₁ k) X₂) := by
  let eL0 := extGroundIso (Iso.refl (homDGM B X₂ (regularModule B)))
    (homDGMShiftIso (oppAlgebra B) X₁ (regularModule (oppAlgebra B)) k)
  let eSR := dgExtShiftRightIso (homDGM B X₂ (regularModule B))
    (homDGM (oppAlgebra B) X₁ (regularModule (oppAlgebra B))) (-k)
  let eL1 : extGround (homDGM B X₂ (regularModule B))
        (shift (homDGM (oppAlgebra B) X₁ (regularModule (oppAlgebra B))) (-k)) ≅
      shift (extGround (homDGM B X₂ (regularModule B))
        (homDGM (oppAlgebra B) X₁ (regularModule (oppAlgebra B)))) (-k) :=
    { hom := { toFun := eSR.hom.toFun, map_smul := fun x r ↦ by
                rw [ede_smul_ground, ede_smul_ground]; exact eSR.hom.toFun.map_smul _ _
               map_grading := eSR.hom.map_grading, map_d := eSR.hom.map_d }
      inv := { toFun := eSR.inv.toFun, map_smul := fun x r ↦ by
                rw [ede_smul_ground, ede_smul_ground]; exact eSR.inv.toFun.map_smul _ _
               map_grading := eSR.inv.map_grading, map_d := eSR.inv.map_d }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
        LinearMap.congr_fun (congrArg Hom.toFun eSR.hom_inv_id) z)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
        LinearMap.congr_fun (congrArg Hom.toFun eSR.inv_hom_id) z) }
  let eL := eL0 ≪≫ eL1
  let eR := homDGMPrecompIso (dgExtShiftLeftIso X₁ X₂ k).symm ≪≫
    homDGMShiftIso (E B) (dgExtModule X₁ X₂) (regEnv B) k
  let fShift := (shiftFunctor (DifferentialGradedModule.{0, 0, 0} (groundDGA R)) (-k)).map (extHom B X₁ X₂)
  have hfShift : DGMQuasiIso fShift := edq_dgmQuasiIso_shift (extHom B X₁ X₂) (-k) h
  have hsq : extHom B (shift X₁ k) X₂ ≫ eR.hom = eL.hom ≫ fShift := by
    refine DifferentialGradedModule.Hom.ext (TensorProduct.ext' fun a₁ a₂ ↦ ?_)
    induction a₁ using DirectSum.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | of n₁ g₁ =>
    induction a₂ using DirectSum.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | of n₂ g₂ =>
      change (homDGMShiftIso (E B) (dgExtModule X₁ X₂) (regEnv B) k).hom.toFun
        ((homDGMPrecomp (dgExtShiftLeftIso X₁ X₂ k).inv).toFun
          ((extHom B (shift X₁ k) X₂).toFun
            (DirectSum.of (fun r ↦ ↥(HomogeneousMap B X₂ (regularModule B) r)) n₁ g₁ ⊗ₜ[R]
              DirectSum.of (fun r ↦ ↥(HomogeneousMap (oppAlgebra B) (shift X₁ k) (regularModule (oppAlgebra B)) r)) n₂ g₂))) =
        (extHom B X₁ X₂).toFun ((dgExtShiftRightIso (homDGM B X₂ (regularModule B))
          (homDGM (oppAlgebra B) X₁ (regularModule (oppAlgebra B))) (-k)).hom.toFun
            (DirectSum.of (fun r ↦ ↥(HomogeneousMap B X₂ (regularModule B) r)) n₁ g₁ ⊗ₜ[R]
              (homDGMShiftIso (oppAlgebra B) X₁ (regularModule (oppAlgebra B)) k).hom.toFun
                (DirectSum.of (fun r ↦ ↥(HomogeneousMap (oppAlgebra B) (shift X₁ k) (regularModule (oppAlgebra B)) r)) n₂ g₂)))
      let F1 := fun r ↦ ↥(HomogeneousMap B X₂ (regularModule B) r)
      have ha1 : DirectSum.of F1 n₁ g₁ ∈ (homDGM B X₂ (regularModule B)).grading n₁ := ⟨g₁, by rw [DirectSum.lof_eq_of R]⟩
      have hsr := dgExtShiftRightIso_hom_tmul (homDGM B X₂ (regularModule B))
        (homDGM (oppAlgebra B) X₁ (regularModule (oppAlgebra B))) (-k) n₁ ha1
        ((homDGMShiftIso (oppAlgebra B) X₁ (regularModule (oppAlgebra B)) k).hom.toFun
          (DirectSum.of (fun r ↦ ↥(HomogeneousMap (oppAlgebra B) (shift X₁ k) (regularModule (oppAlgebra B)) r)) n₂ g₂))
      rw [hsr, map_zsmul, extHom_of_tmul, homDGMPrecomp_of, homDGMShiftIso_of, homDGMShiftIso_of, extHom_of_tmul,
        ← map_zsmul (DirectSum.of (fun r ↦ ↥(HomogeneousMap (E B) (dgExtModule X₁ X₂) (regEnv B) r)) (n₁ + (n₂ - k)))]
      have haux : ∀ {a b : ℤ} (hab : a = b)
          (u : HomogeneousMap (E B) (dgExtModule X₁ X₂) (regEnv B) a)
          (v : HomogeneousMap (E B) (dgExtModule X₁ X₂) (regEnv B) b), u.val = v.val →
          DirectSum.of (fun r ↦ ↥(HomogeneousMap (E B) (dgExtModule X₁ X₂) (regEnv B) r)) a u =
            DirectSum.of (fun r ↦ ↥(HomogeneousMap (E B) (dgExtModule X₁ X₂) (regEnv B) r)) b v := by
        rintro a _ rfl u v huv; exact congrArg _ (Subtype.ext huv)
      refine haux (by ring) _ _ (TensorProduct.ext' fun x₁ x₂ ↦ ?_)
      induction x₁ using DirectSum.Decomposition.inductionOn X₁.grading with
      | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
      | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add]; rw [h₁, h₂]
      | @homogeneous k₁ x₁ =>
      induction x₂ using DirectSum.Decomposition.inductionOn X₂.grading with
      | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
      | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add]; rw [h₁, h₂]
      | @homogeneous k₂ x₂ =>
        have hx₁' : x₁.1 ∈ (shift X₁ k).grading (k₁ - k) := by
          change x₁.1 ∈ X₁.grading (k₁ - k + k); rw [sub_add_cancel]; exact x₁.2
        have hlinv : (dgExtShiftLeftIso X₁ X₂ k).inv.toFun (x₁.1 ⊗ₜ[R] x₂.1) = x₁.1 ⊗ₜ[R] x₂.1 :=
          LinearMap.congr_fun (congrArg Hom.toFun (dgExtShiftLeftIso X₁ X₂ k).inv_hom_id) (x₁.1 ⊗ₜ[R] x₂.1)
        change (((n₁ + n₂) * k).negOnePow : ℤ) • (extHomDeg B (shift X₁ k) X₂ n₁ n₂ g₁ g₂).val
            ((dgExtShiftLeftIso X₁ X₂ k).inv.toFun (x₁.1 ⊗ₜ[R] x₂.1)) =
          ((-k * n₁).negOnePow : ℤ) • (extHomDeg B X₁ X₂ n₁ (n₂ - k) g₁ _).val (x₁.1 ⊗ₜ[R] x₂.1)
        rw [hlinv, extHomDeg_tmul B (shift X₁ k) X₂ g₁ g₂ hx₁' x₂.2, extHomDeg_tmul B X₁ X₂ g₁ _ x₁.2 x₂.2]
        change _ = ((-k * n₁).negOnePow : ℤ) • (((n₂ - k + k₁) * k₂).negOnePow : ℤ) •
          pt B (g₁.val x₂.1) ((opposite R B).equiv (((n₂ * k).negOnePow : ℤ) • g₂.val x₁.1))
        have hpt : pt B (g₁.val x₂.1) ((opposite R B).equiv (((n₂ * k).negOnePow : ℤ) • g₂.val x₁.1)) =
            ((n₂ * k).negOnePow : ℤ) • pt B (g₁.val x₂.1) ((opposite R B).equiv (g₂.val x₁.1)) := by
          rw [map_zsmul, pt, map_zsmul, pt]
        rw [hpt, smul_smul, smul_smul, smul_smul, ede_negOnePow_mul, ede_negOnePow_mul, ede_negOnePow_mul]
        exact congrArg (· • _) (ede_negOnePow_eq ⟨n₁ * k, by ring⟩)
  exact dgmQuasiIso_of_comp_right (dgmQuasiIso_of_iso eR)
    (hsq.symm ▸ dgmQuasiIso_comp (dgmQuasiIso_of_iso eL) hfShift)

lemma edq_homDGMPrecomp_split {A : DifferentialGradedAlgebra.{0, 0} R}
    {N₁ N₂ P : DifferentialGradedModule.{0, 0, 0} A} (f : GradedHom N₁ N₂) :
    ∃ g : (homDGM A N₂ P).M →ₗ[R] (homDGM A N₁ P).M,
      (∀ n z, z ∈ (homDGM A N₂ P).grading n → g z ∈ (homDGM A N₁ P).grading n) ∧
      (∀ n h, g (DirectSum.of (fun k ↦ ↥(HomogeneousMap A N₂ P k)) n h) =
        DirectSum.of (fun k ↦ ↥(HomogeneousMap A N₁ P k)) n
          ⟨h.val.comp f.toFun, fun i x hx ↦ h.property.1 i _ (f.map_grading i x hx),
           fun a x ↦ by simp only [LinearMap.comp_apply, f.map_smul, h.property.2]⟩) := by
  let F1 := fun k ↦ ↥(HomogeneousMap A N₁ P k)
  let F2 := fun k ↦ ↥(HomogeneousMap A N₂ P k)
  let g : (⨁ k, F2 k) →ₗ[R] (⨁ k, F1 k) :=
    DirectSum.toModule R ℤ (⨁ k, F1 k) fun n ↦ (DirectSum.lof R ℤ F1 n).comp
      ({ toFun := fun h ↦ ⟨h.val.comp f.toFun, fun i x hx ↦ h.property.1 i _ (f.map_grading i x hx),
          fun a x ↦ by simp only [LinearMap.comp_apply, f.map_smul, h.property.2]⟩
         map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
         map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl) } : F2 n →ₗ[R] F1 n)
  have hof : ∀ n (h : F2 n), g (DirectSum.of F2 n h) = DirectSum.of F1 n _ := fun n h ↦ by
    dsimp only [g]; rw [← DirectSum.lof_eq_of R (M := F2)]; exact DirectSum.toModule_lof (M := F2) R n h
  exact ⟨g, fun n z ⟨h, hhz⟩ ↦ ⟨⟨h.val.comp f.toFun, fun i x hx ↦ h.property.1 i _ (f.map_grading i x hx),
    fun a x ↦ by simp only [LinearMap.comp_apply, f.map_smul, h.property.2]⟩, by
      rw [← hhz]; exact (hof n h).symm⟩, hof⟩

private lemma dgExt_gradedMap_grading {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {M₁ N₁ : DifferentialGradedModule.{0, 0, 0} A₁}
    {M₂ N₂ : DifferentialGradedModule.{0, 0, 0} A₂}
    (f₁ : M₁.M →ₗ[R] N₁.M) (f₂ : M₂.M →ₗ[R] N₂.M)
    (h₁ : ∀ n x, x ∈ M₁.grading n → f₁ x ∈ N₁.grading n)
    (h₂ : ∀ n y, y ∈ M₂.grading n → f₂ y ∈ N₂.grading n)
    (n : ℤ) (z : M₁.M ⊗[R] M₂.M) (hz : z ∈ dgExtGrading M₁ M₂ n) :
    TensorProduct.map f₁ f₂ z ∈ dgExtGrading N₁ N₂ n := by
  refine Submodule.span_induction (p := fun w _ ↦ TensorProduct.map f₁ f₂ w ∈ dgExtGrading N₁ N₂ n)
    ?_ (by simp [zero_mem]) (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun c _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz
  rintro _ ⟨p, q, x, y, hx, hy, hpq, rfl⟩
  rw [TensorProduct.map_tmul, ← hpq]; exact dgExtTmul_mem N₁ N₂ (h₁ p x hx) (h₂ q y hy)

private lemma edq_dgmQuasiIso_of_gradedSplit {A : DifferentialGradedAlgebra.{0, 0} R}
    {M₁ M₂ M₃ N₁ N₂ N₃ : DifferentialGradedModule.{0, 0, 0} A}
    (iM : M₁ ⟶ M₂) (pM : M₂ ⟶ M₃) (iN : N₁ ⟶ N₂) (pN : N₂ ⟶ N₃)
    (rM : M₂.M →ₗ[R] M₁.M) (sM : M₃.M →ₗ[R] M₂.M)
    (hrM_g : ∀ n x, x ∈ M₂.grading n → rM x ∈ M₁.grading n)
    (hsM_g : ∀ n x, x ∈ M₃.grading n → sM x ∈ M₂.grading n)
    (hriM : ∀ x, rM (iM.toFun x) = x) (hpsM : ∀ z, pM.toFun (sM z) = z)
    (hpiM : ∀ x, pM.toFun (iM.toFun x) = 0) (htotM : ∀ y, iM.toFun (rM y) + sM (pM.toFun y) = y)
    (rN : N₂.M →ₗ[R] N₁.M) (sN : N₃.M →ₗ[R] N₂.M)
    (hrN_g : ∀ n x, x ∈ N₂.grading n → rN x ∈ N₁.grading n)
    (hsN_g : ∀ n x, x ∈ N₃.grading n → sN x ∈ N₂.grading n)
    (hriN : ∀ x, rN (iN.toFun x) = x) (hpsN : ∀ z, pN.toFun (sN z) = z)
    (hpiN : ∀ x, pN.toFun (iN.toFun x) = 0) (htotN : ∀ y, iN.toFun (rN y) + sN (pN.toFun y) = y)
    (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂) (f₃ : M₃ ⟶ N₃)
    (hsq1 : iM ≫ f₂ = f₁ ≫ iN) (hsq2 : pM ≫ f₃ = f₂ ≫ pN)
    (hf₁ : DGMQuasiIso f₁) (hf₃ : DGMQuasiIso f₃) : DGMQuasiIso f₂ :=
  dgmQuasiIso_of_shortExact iM pM iN pN
    (fun x y h ↦ by simpa [hriM] using congrArg rM h)
    (fun n z hz ↦ ⟨sM z, hsM_g n z hz, hpsM z⟩)
    (fun y ↦ ⟨fun hy ↦ ⟨rM y, by conv_rhs => rw [← htotM y, hy, map_zero, add_zero]⟩, by rintro ⟨x, rfl⟩; exact hpiM x⟩)
    (fun n x hx ↦ by simpa [hriM x] using hrM_g n _ hx)
    (fun x y h ↦ by simpa [hriN] using congrArg rN h)
    (fun n z hz ↦ ⟨sN z, hsN_g n z hz, hpsN z⟩)
    (fun y ↦ ⟨fun hy ↦ ⟨rN y, by conv_rhs => rw [← htotN y, hy, map_zero, add_zero]⟩, by rintro ⟨x, rfl⟩; exact hpiN x⟩)
    (fun n x hx ↦ by simpa [hriN x] using hrN_g n _ hx)
    f₁ f₂ f₃ hsq1 hsq2 hf₁ hf₃

private def dgExt_gradedHom_right {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (X₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    {K L : DifferentialGradedModule.{0, 0, 0} A₂} (f : GradedHom K L) :
    GradedHom (dgExtModule X₁ K) (dgExtModule X₁ L) where
  toFun := TensorProduct.map LinearMap.id f.toFun
  map_smul z e := by
    induction e using dgaTensor_induction A₁ A₂ with
    | hzero => simp | hadd _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | htmul _ _ a₁ a₂ =>
    induction z using TensorProduct.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp [smul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | tmul x₁ y =>
    induction y using DirectSum.Decomposition.inductionOn K.grading with
    | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, smul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | @homogeneous q y =>
      change TensorProduct.map LinearMap.id f.toFun (dgExtAct X₁ K (GradedTensorProduct.of R A₁.grading A₂.grading (a₁.1 ⊗ₜ[R] a₂.1)) (x₁ ⊗ₜ[R] y.1)) =
        dgExtAct X₁ L (GradedTensorProduct.of R A₁.grading A₂.grading (a₁.1 ⊗ₜ[R] a₂.1)) (x₁ ⊗ₜ[R] f.toFun y.1)
      rw [dgExtAct_tmul, map_zsmul, TensorProduct.map_tmul, LinearMap.id_apply, f.map_smul,
        dgExtAct_tmul X₁ L a₁ a₂.1 x₁ ⟨f.toFun y.1, f.map_grading q y.1 y.2⟩]
  map_grading n z hz := dgExt_gradedMap_grading LinearMap.id f.toFun (fun _ _ h ↦ h) f.map_grading n z hz

private def dgExt_gradedHom_left {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {K L : DifferentialGradedModule.{0, 0, 0} A₁} (f : GradedHom K L)
    (X₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    GradedHom (dgExtModule K X₂) (dgExtModule L X₂) where
  toFun := TensorProduct.map f.toFun LinearMap.id
  map_smul z e := by
    induction e using dgaTensor_induction A₁ A₂ with
    | hzero => simp | hadd _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | htmul _ _ a₁ a₂ =>
    induction z using TensorProduct.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp [smul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | tmul x y =>
    induction y using DirectSum.Decomposition.inductionOn X₂.grading with
    | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, smul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | @homogeneous q y =>
      change TensorProduct.map f.toFun LinearMap.id (dgExtAct K X₂ (GradedTensorProduct.of R A₁.grading A₂.grading (a₁.1 ⊗ₜ[R] a₂.1)) (x ⊗ₜ[R] y.1)) =
        dgExtAct L X₂ (GradedTensorProduct.of R A₁.grading A₂.grading (a₁.1 ⊗ₜ[R] a₂.1)) (f.toFun x ⊗ₜ[R] y.1)
      rw [dgExtAct_tmul, map_zsmul, TensorProduct.map_tmul, LinearMap.id_apply, f.map_smul,
        dgExtAct_tmul L X₂ a₁ a₂.1 (f.toFun x) y]
  map_grading n z hz := dgExt_gradedMap_grading f.toFun LinearMap.id f.map_grading (fun _ _ h ↦ h) n z hz

private lemma extHom_quasiIso_of_admissible_right {B : DifferentialGradedAlgebra.{0, 0} R}
    (X₁ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra B))
    {K L M : DifferentialGradedModule.{0, 0, 0} B} (f : K ⟶ L) (g : L ⟶ M)
    (hses : IsAdmissibleShortExact f g)
    (hK : DGMQuasiIso (extHom B X₁ K)) (hM : DGMQuasiIso (extHom B X₁ M)) :
    DGMQuasiIso (extHom B X₁ L) := by
  obtain ⟨r, s, hrf, hgs, hgf, htot⟩ := exists_gradedSplit_of_admissible hses
  obtain ⟨rH, hrH_g, hrH_of⟩ := edq_homDGMPrecomp_split (P := regularModule B) r
  obtain ⟨sH, hsH_g, hsH_of⟩ := edq_homDGMPrecomp_split (P := regularModule B) s
  obtain ⟨rE, hrE_g, hrE_of⟩ := edq_homDGMPrecomp_split (P := regEnv B) (dgExt_gradedHom_right X₁ r)
  obtain ⟨sE, hsE_g, hsE_of⟩ := edq_homDGMPrecomp_split (P := regEnv B) (dgExt_gradedHom_right X₁ s)
  refine edq_dgmQuasiIso_of_gradedSplit
    (extGroundMap (homDGMPrecomp g) (𝟙 _)) (extGroundMap (homDGMPrecomp f) (𝟙 _))
    (homDGMPrecomp (dgExtMap (𝟙 X₁) g)) (homDGMPrecomp (dgExtMap (𝟙 X₁) f))
    (TensorProduct.map sH LinearMap.id) (TensorProduct.map rH LinearMap.id)
    (dgExt_gradedMap_grading sH LinearMap.id hsH_g fun _ _ h ↦ h)
    (dgExt_gradedMap_grading rH LinearMap.id hrH_g fun _ _ h ↦ h)
    ?_ ?_ ?_ ?_ sE rE hsE_g hrE_g ?_ ?_ ?_ ?_
    (extHom B X₁ M) (extHom B X₁ L) (extHom B X₁ K)
    (by rw [← homDGMPrecomp_id (P := regularModule (oppAlgebra B)) (N := X₁)] at *; exact (extHom_natural B (𝟙 X₁) g).symm)
    (by rw [← homDGMPrecomp_id (P := regularModule (oppAlgebra B)) (N := X₁)] at *; exact (extHom_natural B (𝟙 X₁) f).symm) hM hK
  · intro z; induction z using TensorProduct.induction_on with
    | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
    | tmul a b =>
      change sH ((homDGMPrecomp g).toFun a) ⊗ₜ[R] b = a ⊗ₜ[R] b
      congr 1; induction a using DirectSum.induction_on with
      | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
      | of n u => rw [homDGMPrecomp_of, hsH_of]; exact congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ congrArg u.val (hgs x)))
  · intro z; induction z using TensorProduct.induction_on with
    | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
    | tmul a b =>
      change (homDGMPrecomp f).toFun (rH a) ⊗ₜ[R] b = a ⊗ₜ[R] b
      congr 1; induction a using DirectSum.induction_on with
      | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
      | of n u => rw [hrH_of, homDGMPrecomp_of]; exact congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ congrArg u.val (hrf x)))
  · intro z; induction z using TensorProduct.induction_on with
    | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂, add_zero]
    | tmul a b =>
      change (homDGMPrecomp f).toFun ((homDGMPrecomp g).toFun a) ⊗ₜ[R] b = 0
      rw [show (homDGMPrecomp f).toFun ((homDGMPrecomp g).toFun a) = 0 from by
        induction a using DirectSum.induction_on with
        | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂, add_zero]
        | of n u => rw [homDGMPrecomp_of, homDGMPrecomp_of]; exact (congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ by
            change u.val (g.toFun (f.toFun x)) = 0; rw [hgf, map_zero]))).trans (map_zero _), TensorProduct.zero_tmul]
  · intro z; induction z using TensorProduct.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp only [map_add]; rw [add_add_add_comm, h₁, h₂]
    | tmul a b =>
      change (homDGMPrecomp g).toFun (sH a) ⊗ₜ[R] b + rH ((homDGMPrecomp f).toFun a) ⊗ₜ[R] b = a ⊗ₜ[R] b
      rw [← TensorProduct.add_tmul]; congr 1
      induction a using DirectSum.induction_on with
      | zero => simp | add _ _ h₁ h₂ => simp only [map_add]; rw [add_add_add_comm, h₁, h₂]
      | of n u =>
        rw [hsH_of, homDGMPrecomp_of, homDGMPrecomp_of, hrH_of, ← map_add (DirectSum.of _ n)]
        exact congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ by
          change u.val (s.toFun (g.toFun x)) + u.val (f.toFun (r.toFun x)) = u.val x
          rw [← map_add, add_comm, htot]))
  · intro a; induction a using DirectSum.induction_on with
    | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
    | of n u =>
      rw [homDGMPrecomp_of, hsE_of]
      refine congrArg _ (Subtype.ext (TensorProduct.ext' fun x y ↦ ?_))
      change u.val (x ⊗ₜ[R] g.toFun (s.toFun y)) = u.val (x ⊗ₜ[R] y)
      rw [hgs]
  · intro a; induction a using DirectSum.induction_on with
    | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
    | of n u =>
      rw [hrE_of, homDGMPrecomp_of]
      refine congrArg _ (Subtype.ext (TensorProduct.ext' fun x y ↦ ?_))
      change u.val (x ⊗ₜ[R] r.toFun (f.toFun y)) = u.val (x ⊗ₜ[R] y)
      rw [hrf]
  · intro a; induction a using DirectSum.induction_on with
    | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂, add_zero]
    | of n u =>
      rw [homDGMPrecomp_of, homDGMPrecomp_of]
      exact (congrArg _ (Subtype.ext (TensorProduct.ext' fun x y ↦ by
        change u.val (x ⊗ₜ[R] g.toFun (f.toFun y)) = 0; rw [hgf, TensorProduct.tmul_zero, map_zero]))).trans (map_zero _)
  · intro a; induction a using DirectSum.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp only [map_add]; rw [add_add_add_comm, h₁, h₂]
    | of n u =>
      rw [hsE_of, homDGMPrecomp_of, homDGMPrecomp_of, hrE_of, ← map_add (DirectSum.of _ n)]
      refine congrArg _ (Subtype.ext (TensorProduct.ext' fun x y ↦ ?_))
      change u.val (x ⊗ₜ[R] s.toFun (g.toFun y)) + u.val (x ⊗ₜ[R] f.toFun (r.toFun y)) = u.val (x ⊗ₜ[R] y)
      rw [← map_add, ← TensorProduct.tmul_add, add_comm, htot]

private lemma extHom_quasiIso_of_admissible_left {B : DifferentialGradedAlgebra.{0, 0} R}
    {K L M : DifferentialGradedModule.{0, 0, 0} (oppAlgebra B)} (f : K ⟶ L) (g : L ⟶ M)
    (X₂ : DifferentialGradedModule.{0, 0, 0} B)
    (hses : IsAdmissibleShortExact f g)
    (hK : DGMQuasiIso (extHom B K X₂)) (hM : DGMQuasiIso (extHom B M X₂)) :
    DGMQuasiIso (extHom B L X₂) := by
  obtain ⟨r, s, hrf, hgs, hgf, htot⟩ := exists_gradedSplit_of_admissible hses
  obtain ⟨rH, hrH_g, hrH_of⟩ := edq_homDGMPrecomp_split (P := regularModule (oppAlgebra B)) r
  obtain ⟨sH, hsH_g, hsH_of⟩ := edq_homDGMPrecomp_split (P := regularModule (oppAlgebra B)) s
  obtain ⟨rE, hrE_g, hrE_of⟩ := edq_homDGMPrecomp_split (P := regEnv B) (dgExt_gradedHom_left r X₂)
  obtain ⟨sE, hsE_g, hsE_of⟩ := edq_homDGMPrecomp_split (P := regEnv B) (dgExt_gradedHom_left s X₂)
  refine edq_dgmQuasiIso_of_gradedSplit
    (extGroundMap (𝟙 _) (homDGMPrecomp g)) (extGroundMap (𝟙 _) (homDGMPrecomp f))
    (homDGMPrecomp (dgExtMap g (𝟙 X₂))) (homDGMPrecomp (dgExtMap f (𝟙 X₂)))
    (TensorProduct.map LinearMap.id sH) (TensorProduct.map LinearMap.id rH)
    (dgExt_gradedMap_grading LinearMap.id sH (fun _ _ h ↦ h) hsH_g)
    (dgExt_gradedMap_grading LinearMap.id rH (fun _ _ h ↦ h) hrH_g)
    ?_ ?_ ?_ ?_ sE rE hsE_g hrE_g ?_ ?_ ?_ ?_
    (extHom B M X₂) (extHom B L X₂) (extHom B K X₂)
    (by simpa [homDGMPrecomp_id] using (extHom_natural B g (𝟙 X₂)).symm)
    (by simpa [homDGMPrecomp_id] using (extHom_natural B f (𝟙 X₂)).symm) hM hK
  · intro z; induction z using TensorProduct.induction_on with
    | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
    | tmul a b =>
      change a ⊗ₜ[R] sH ((homDGMPrecomp g).toFun b) = a ⊗ₜ[R] b
      congr 1; induction b using DirectSum.induction_on with
      | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
      | of n u => rw [homDGMPrecomp_of, hsH_of]; exact congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ congrArg u.val (hgs x)))
  · intro z; induction z using TensorProduct.induction_on with
    | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
    | tmul a b =>
      change a ⊗ₜ[R] (homDGMPrecomp f).toFun (rH b) = a ⊗ₜ[R] b
      congr 1; induction b using DirectSum.induction_on with
      | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
      | of n u => rw [hrH_of, homDGMPrecomp_of]; exact congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ congrArg u.val (hrf x)))
  · intro z; induction z using TensorProduct.induction_on with
    | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂, add_zero]
    | tmul a b =>
      change a ⊗ₜ[R] (homDGMPrecomp f).toFun ((homDGMPrecomp g).toFun b) = 0
      rw [show (homDGMPrecomp f).toFun ((homDGMPrecomp g).toFun b) = 0 from by
        induction b using DirectSum.induction_on with
        | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂, add_zero]
        | of n u => rw [homDGMPrecomp_of, homDGMPrecomp_of]; exact (congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ by
            change u.val (g.toFun (f.toFun x)) = 0; rw [hgf, map_zero]))).trans (map_zero _), TensorProduct.tmul_zero]
  · intro z; induction z using TensorProduct.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp only [map_add]; rw [add_add_add_comm, h₁, h₂]
    | tmul a b =>
      change a ⊗ₜ[R] (homDGMPrecomp g).toFun (sH b) + a ⊗ₜ[R] rH ((homDGMPrecomp f).toFun b) = a ⊗ₜ[R] b
      rw [← TensorProduct.tmul_add]; congr 1
      induction b using DirectSum.induction_on with
      | zero => simp | add _ _ h₁ h₂ => simp only [map_add]; rw [add_add_add_comm, h₁, h₂]
      | of n u =>
        rw [hsH_of, homDGMPrecomp_of, homDGMPrecomp_of, hrH_of, ← map_add (DirectSum.of _ n)]
        exact congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ by
          change u.val (s.toFun (g.toFun x)) + u.val (f.toFun (r.toFun x)) = u.val x
          rw [← map_add, add_comm, htot]))
  · intro a; induction a using DirectSum.induction_on with
    | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
    | of n u =>
      rw [homDGMPrecomp_of, hsE_of]
      refine congrArg _ (Subtype.ext (TensorProduct.ext' fun x y ↦ ?_))
      change u.val (g.toFun (s.toFun x) ⊗ₜ[R] y) = u.val (x ⊗ₜ[R] y)
      rw [hgs]
  · intro a; induction a using DirectSum.induction_on with
    | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
    | of n u =>
      rw [hrE_of, homDGMPrecomp_of]
      refine congrArg _ (Subtype.ext (TensorProduct.ext' fun x y ↦ ?_))
      change u.val (r.toFun (f.toFun x) ⊗ₜ[R] y) = u.val (x ⊗ₜ[R] y)
      rw [hrf]
  · intro a; induction a using DirectSum.induction_on with
    | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂, add_zero]
    | of n u =>
      rw [homDGMPrecomp_of, homDGMPrecomp_of]
      exact (congrArg _ (Subtype.ext (TensorProduct.ext' fun x y ↦ by
        change u.val (g.toFun (f.toFun x) ⊗ₜ[R] y) = 0; rw [hgf, TensorProduct.zero_tmul, map_zero]))).trans (map_zero _)
  · intro a; induction a using DirectSum.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp only [map_add]; rw [add_add_add_comm, h₁, h₂]
    | of n u =>
      rw [hsE_of, homDGMPrecomp_of, homDGMPrecomp_of, hrE_of, ← map_add (DirectSum.of _ n)]
      refine congrArg _ (Subtype.ext (TensorProduct.ext' fun x y ↦ ?_))
      change u.val (s.toFun (g.toFun x) ⊗ₜ[R] y) + u.val (f.toFun (r.toFun x) ⊗ₜ[R] y) = u.val (x ⊗ₜ[R] y)
      rw [← map_add, ← TensorProduct.add_tmul, add_comm, htot]

/-- A property `P` of DG `A`-modules closed under zero, isomorphisms, and admissible short exact
sequences holds for every module with `HasFiniteCellFiltration` once it holds for all `shift (regularModule A) k`. -/
lemma prop_of_hasFiniteCellFiltration {A : DifferentialGradedAlgebra.{0, 0} R}
    (P : DifferentialGradedModule.{0, 0, 0} A → Prop)
    (h0 : ∀ Z, IsZero Z → P Z)
    (hiso : ∀ {M₁ M₂ : DifferentialGradedModule.{0, 0, 0} A} (_ : M₁ ≅ M₂), P M₁ → P M₂)
    (hshift : ∀ k : ℤ, P (shift (regularModule A) k))
    (hses : ∀ {K L M} (f : K ⟶ L) (g : L ⟶ M), IsAdmissibleShortExact f g → P K → P M → P L)
    {M : DifferentialGradedModule.{0, 0, 0} A} (hM : HasFiniteCellFiltration M) : P M := by
  have hcop : ∀ {J : Type} [Finite J] (k : J → ℤ), P (∐ fun j : J ↦ shift (regularModule A) (k j)) := by
    have hcop_aux : ∀ (n : ℕ) (J : Type) [Fintype J] (k : J → ℤ), Fintype.card J = n →
        P (∐ fun j : J ↦ shift (regularModule A) (k j)) := fun n ↦ by
      induction n with
      | zero =>
        intro J _ k hc
        have : IsEmpty J := Fintype.card_eq_zero_iff.mp hc
        exact h0 _ (IsZero.iff_id_eq_zero _ |>.2 (Limits.colimit.hom_ext fun ⟨j⟩ ↦ isEmptyElim j))
      | succ m ih =>
        intro J _ k hc
        classical
        have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨j₀⟩ := ‹Nonempty J›
        let J' := { j : J // j ≠ j₀ }
        let C := ∐ fun j : J ↦ shift (regularModule A) (k j)
        let f : (∐ fun j : J' ↦ shift (regularModule A) (k j.1)) ⟶ C :=
          Sigma.desc fun j ↦ Sigma.ι (fun i : J ↦ shift (regularModule A) (k i)) j.1
        let g : C ⟶ shift (regularModule A) (k j₀) :=
          Sigma.desc fun j ↦ if hj : j = j₀ then eqToHom (by rw [hj]) else 0
        let r : C ⟶ (∐ fun j : J' ↦ shift (regularModule A) (k j.1)) :=
          Sigma.desc fun j ↦ if hj : j = j₀ then 0 else Sigma.ι (fun i : J' ↦ shift (regularModule A) (k i.1)) ⟨j, hj⟩
        let s : shift (regularModule A) (k j₀) ⟶ C :=
          Sigma.ι (fun i : J ↦ shift (regularModule A) (k i)) j₀
        have hrf : f ≫ r = 𝟙 _ := Limits.colimit.hom_ext fun ⟨j⟩ ↦ by
          rw [← Category.assoc]
          change (Sigma.ι (fun i : J' ↦ shift (regularModule A) (k i.1)) j ≫ f) ≫ r = _
          rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc, dite_eq_right j.2, Category.comp_id]
        have hsg : s ≫ g = 𝟙 _ := by
          change Sigma.ι _ j₀ ≫ g = _; rw [Sigma.ι_comp_desc, dite_eq_left rfl, eqToHom_refl]
        have hgf : f ≫ g = 0 := Limits.colimit.hom_ext fun ⟨j⟩ ↦ by
          rw [← Category.assoc]; change (Sigma.ι _ j ≫ f) ≫ g = 0; rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc, dite_eq_right j.2]
        have htot : r ≫ f + g ≫ s = 𝟙 C := Limits.colimit.hom_ext fun ⟨j⟩ ↦ by
          rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
          change (Sigma.ι _ j ≫ r) ≫ f + (Sigma.ι _ j ≫ g) ≫ s = Sigma.ι _ j ≫ 𝟙 C
          rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc, Category.comp_id]
          by_cases hj : j = j₀
          · subst hj; rw [dite_eq_left rfl, dite_eq_left rfl, Limits.zero_comp, zero_add, eqToHom_refl, Category.id_comp]
          · rw [dite_eq_right hj, dite_eq_right hj, Limits.zero_comp, add_zero]; exact Sigma.ι_comp_desc _ _
        have hex : IsAdmissibleShortExact f g :=
          { injective := fun x y h ↦ by
              have := congrArg r.toFun h
              simpa [← Hom.comp_toFun_apply, hrf] using this
            surjective := fun y ↦ ⟨s.toFun y, by
              rw [← Hom.comp_toFun_apply, hsg]; rfl⟩
            exact := Submodule.ext fun y ↦ ⟨by rintro ⟨x, rfl⟩; show g.toFun (f.toFun x) = 0; rw [← Hom.comp_toFun_apply, hgf]; rfl,
              fun hy ↦ ⟨r.toFun y, by
                have h1 := LinearMap.congr_fun (congrArg Hom.toFun htot) y
                change f.toFun (r.toFun y) + s.toFun (g.toFun y) = y at h1
                have hy0 : g.toFun y = 0 := hy
                rwa [hy0, map_zero, add_zero] at h1⟩⟩
            admissibleMono := ⟨DifferentialGradedModule.Hom.toGradedHom r, fun x ↦ by
              change (f ≫ r).toFun x = x; rw [hrf]; rfl⟩
            admissibleEpi := ⟨DifferentialGradedModule.Hom.toGradedHom s, fun y ↦ by
              change (s ≫ g).toFun y = y; rw [hsg]; rfl⟩ }
        exact hses f g hex (ih J' (fun j : J' ↦ k j.1) (by
          have h1 : Fintype.card J' = Fintype.card J - Fintype.card { j : J // j = j₀ } := by
            convert Fintype.card_subtype_compl (fun j : J ↦ j = j₀)
          rw [show Fintype.card { j : J // j = j₀ } = 1 from Fintype.card_unique] at h1; omega)) (hshift (k j₀))
    intro J _ k; letI := Fintype.ofFinite J; exact hcop_aux (Fintype.card J) J k rfl
  obtain ⟨n, F, hzero, htop, hquot⟩ := hM
  have key : ∀ i ≤ n + 1, P (F.obj i) := fun i hi ↦ by
    induction i with
    | zero => exact h0 _ hzero
    | succ i ih =>
      obtain ⟨J, hJ, k, ⟨e⟩⟩ := hquot ⟨i, by omega⟩
      exact hses _ _ (isAdmissibleShortExact_cokernelπ _ k e) (ih (by omega)) (hiso e.symm (hcop k))
  exact hiso (asIso (F.ι.app (n + 1))) (key (n + 1) le_rfl)

private lemma extHom_quasiIso_of_isZero_right {B : DifferentialGradedAlgebra.{0, 0} R}
    (X₁ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra B))
    {Z : DifferentialGradedModule.{0, 0, 0} B} (hZ : IsZero Z) : DGMQuasiIso (extHom B X₁ Z) := by
  have hz : ∀ x : Z.M, x = 0 := fun x ↦ by
    have := LinearMap.congr_fun (congrArg Hom.toFun (hZ.eq_of_src (𝟙 Z) 0)) x; simpa using this
  have h1 : ∀ z : (extGround (homDGM B Z (regularModule B)) (homDGM (oppAlgebra B) X₁ (regularModule (oppAlgebra B)))).M, z = 0 := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => rfl | add _ _ ha hb => simp [ha, hb]
    | tmul a b =>
      rw [show a = 0 from by induction a using DirectSum.induction_on with
        | zero => rfl | add _ _ ha hb => simp [ha, hb]
        | of n g => rw [show g = 0 from Subtype.ext (LinearMap.ext fun x ↦ by rw [hz x, map_zero]; rfl), map_zero],
        TensorProduct.zero_tmul]
  have h2 : ∀ z : (homDGM (E B) (dgExtModule X₁ Z) (regEnv B)).M, z = 0 := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => rfl | add _ _ ha hb => simp [ha, hb]
    | of n g =>
      rw [show g = 0 from Subtype.ext (TensorProduct.ext' fun x y ↦ by rw [hz y, TensorProduct.tmul_zero, map_zero]; rfl), map_zero]
  exact ⟨fun m y _ _ ↦ ⟨0, 0, zero_mem _, map_zero _, zero_mem _, by rw [h2 y]; simp⟩,
    fun m x _ _ _ ↦ ⟨0, zero_mem _, by rw [h1 x, map_zero]⟩⟩

private lemma extHom_quasiIso_of_isZero_left {B : DifferentialGradedAlgebra.{0, 0} R}
    {Z : DifferentialGradedModule.{0, 0, 0} (oppAlgebra B)}
    (X₂ : DifferentialGradedModule.{0, 0, 0} B) (hZ : IsZero Z) : DGMQuasiIso (extHom B Z X₂) := by
  have hz : ∀ x : Z.M, x = 0 := fun x ↦ by
    have := LinearMap.congr_fun (congrArg Hom.toFun (hZ.eq_of_src (𝟙 Z) 0)) x; simpa using this
  have h1 : ∀ z : (extGround (homDGM B X₂ (regularModule B)) (homDGM (oppAlgebra B) Z (regularModule (oppAlgebra B)))).M, z = 0 := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => rfl | add _ _ ha hb => simp [ha, hb]
    | tmul a b =>
      rw [show b = 0 from by induction b using DirectSum.induction_on with
        | zero => rfl | add _ _ ha hb => simp [ha, hb]
        | of n g => rw [show g = 0 from Subtype.ext (LinearMap.ext fun x ↦ by rw [hz x, map_zero]; rfl), map_zero],
        TensorProduct.tmul_zero]
  have h2 : ∀ z : (homDGM (E B) (dgExtModule Z X₂) (regEnv B)).M, z = 0 := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => rfl | add _ _ ha hb => simp [ha, hb]
    | of n g =>
      rw [show g = 0 from Subtype.ext (TensorProduct.ext' fun x y ↦ by rw [hz x, TensorProduct.zero_tmul, map_zero]; rfl), map_zero]
  exact ⟨fun m y _ _ ↦ ⟨0, 0, zero_mem _, map_zero _, zero_mem _, by rw [h2 y]; simp⟩,
    fun m x _ _ _ ↦ ⟨0, zero_mem _, by rw [h1 x, map_zero]⟩⟩

private lemma extHom_quasiIso_of_iso {B : DifferentialGradedAlgebra.{0, 0} R}
    {X₁ Y₁ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra B)}
    {X₂ Y₂ : DifferentialGradedModule.{0, 0, 0} B}
    (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) (h : DGMQuasiIso (extHom B X₁ X₂)) :
    DGMQuasiIso (extHom B Y₁ Y₂) := by
  have hsq := extHom_natural B e₁.hom e₂.hom
  exact dgmQuasiIso_of_comp_right (dgmQuasiIso_of_iso (homDGMPrecompIso (dgExtModuleIso e₁ e₂)))
    (hsq.symm ▸ dgmQuasiIso_comp (dgmQuasiIso_of_iso (extGroundIso (homDGMPrecompIso e₂) (homDGMPrecompIso e₁))) h)

/-- Lift a derived-category morphism out of a K-projective module to a strict DG-module morphism. -/
lemma exists_lift_of_kProj {A : DifferentialGradedAlgebra.{0, 0} R}
    {P Q : DifferentialGradedModule.{0, 0, 0} A} (hP : kProj A P)
    (f : (toDerivedCategory' A).obj P ⟶ (toDerivedCategory' A).obj Q) :
    ∃ f₀ : P ⟶ Q, (toDerivedCategory' A).map f₀ = f := by
  obtain ⟨fK, hfK⟩ := (bijective_q_map_of_leftOrthogonal hP ((toHomotopyCategory A).obj Q)).2 f
  obtain ⟨f₀, rfl⟩ : ∃ f₀ : P ⟶ Q, (toHomotopyCategory A).map f₀ = fK := Quot.inductionOn fK fun g ↦ ⟨g, rfl⟩
  exact ⟨f₀, hfK⟩

/-- **Exterior Hom quasi-isomorphism for compact K-projective modules.** -/
theorem extHom_quasiIso_of_compact_kProj (B : DifferentialGradedAlgebra.{0, 0} R)
    (X₁ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra B))
    (X₂ : DifferentialGradedModule.{0, 0, 0} B)
    (hX₁_c : IsCompactObject.{0} ((toDerivedCategory' (oppAlgebra B)).obj X₁))
    (hX₁_p : kProj (oppAlgebra B) X₁)
    (hX₂_c : IsCompactObject.{0} ((toDerivedCategory' B).obj X₂))
    (hX₂_p : kProj B X₂) : DGMQuasiIso (extHom B X₁ X₂) := by
  obtain ⟨P₁, hP₁, i₁D, r₁D, hir₁D⟩ :=
    (isCompactObject_iff_exists_retract_hasFiniteCellFiltration (oppAlgebra B) _).1 hX₁_c
  obtain ⟨P₂, hP₂, i₂D, r₂D, hir₂D⟩ :=
    (isCompactObject_iff_exists_retract_hasFiniteCellFiltration B _).1 hX₂_c
  have hP₁_p := kProj_of_hasFiniteCellFiltration hP₁
  have hP₂_p := kProj_of_hasFiniteCellFiltration hP₂
  obtain ⟨i₁, hi₁⟩ := exists_lift_of_kProj hX₁_p i₁D
  obtain ⟨r₁, hr₁⟩ := exists_lift_of_kProj hP₁_p r₁D
  obtain ⟨i₂, hi₂⟩ := exists_lift_of_kProj hX₂_p i₂D
  obtain ⟨r₂, hr₂⟩ := exists_lift_of_kProj hP₂_p r₂D
  have hir₁ : Homotopic (i₁ ≫ r₁) (𝟙 X₁) := edq_homotopic_of_map_eq
    ((bijective_q_map_of_leftOrthogonal hX₁_p ((toHomotopyCategory (oppAlgebra B)).obj X₁)).1 (by
      change (toDerivedCategory' (oppAlgebra B)).map (i₁ ≫ r₁) = (toDerivedCategory' (oppAlgebra B)).map (𝟙 X₁)
      rw [Functor.map_comp, CategoryTheory.Functor.map_id, hi₁, hr₁, hir₁D]))
  have hir₂ : Homotopic (i₂ ≫ r₂) (𝟙 X₂) := edq_homotopic_of_map_eq
    ((bijective_q_map_of_leftOrthogonal hX₂_p ((toHomotopyCategory B).obj X₂)).1 (by
      change (toDerivedCategory' B).map (i₂ ≫ r₂) = (toDerivedCategory' B).map (𝟙 X₂)
      rw [Functor.map_comp, CategoryTheory.Functor.map_id, hi₂, hr₂, hir₂D]))
  have hcell : DGMQuasiIso (extHom B P₁ P₂) :=
    prop_of_hasFiniteCellFiltration (fun Y₁ ↦ DGMQuasiIso (extHom B Y₁ P₂))
      (fun _ hZ ↦ extHom_quasiIso_of_isZero_left P₂ hZ)
      (fun e h ↦ extHom_quasiIso_of_iso e (Iso.refl P₂) h)
      (fun k₁ ↦ extHom_quasiIso_of_shift_left _ P₂ k₁
        (prop_of_hasFiniteCellFiltration (fun Y₂ ↦ DGMQuasiIso (extHom B (regularModule (oppAlgebra B)) Y₂))
          (fun _ hZ ↦ extHom_quasiIso_of_isZero_right _ hZ)
          (fun e h ↦ extHom_quasiIso_of_iso (Iso.refl _) e h)
          (fun k₂ ↦ extHom_quasiIso_of_shift_right _ _ k₂ (extHom_regular_quasiIso B))
          (fun f g hses hK hM ↦ extHom_quasiIso_of_admissible_right _ f g hses hK hM) hP₂))
      (fun f g hses hK hM ↦ extHom_quasiIso_of_admissible_left f g P₂ hses hK hM) hP₁
  refine dgmQuasiIso_of_retract
    (extGroundMap (homDGMPrecomp r₂) (homDGMPrecomp r₁))
    (extGroundMap (homDGMPrecomp i₂) (homDGMPrecomp i₁))
    (by rw [← extGroundMap_comp, ← homDGMPrecomp_comp, ← homDGMPrecomp_comp, ← extGroundMap_id]
        exact extGroundMap_homotopic
          (by simpa [homDGMPrecomp_id] using homDGMPrecomp_homotopic (P := regularModule B) hir₂)
          (by simpa [homDGMPrecomp_id] using homDGMPrecomp_homotopic (P := regularModule (oppAlgebra B)) hir₁))
    (homDGMPrecomp (dgExtMap r₁ r₂))
    (homDGMPrecomp (dgExtMap i₁ i₂))
    (by rw [← homDGMPrecomp_comp, ← dgExtMap_comp]
        simpa [dgExtMap_id, homDGMPrecomp_id] using homDGMPrecomp_homotopic (P := regEnv B) (dgExtMap_homotopic hir₁ hir₂))
    (edq_homotopic_of_eq (extHom_natural B r₁ r₂))
    (edq_homotopic_of_eq (extHom_natural B i₁ i₂)) hcell

end ExtHomQI

/-! ## Section 2: `kProj` for exterior products and `extGroundMap_quasiIso` -/

section ExtKProjAndQI

variable {R : Type} [CommRing R]

/-- `dgExtModule X₁ X₂` is homotopically projective over `tensorProduct A₁ A₂` when `X₁` and `X₂`
are homotopically projective over `A₁` and `A₂`. -/
theorem kProj_dgExt {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {X₁ : DifferentialGradedModule.{0, 0, 0} A₁}
    {X₂ : DifferentialGradedModule.{0, 0, 0} A₂}
    (hX₁ : kProj A₁ X₁) (hX₂ : kProj A₂ X₂) :
    kProj (tensorProduct A₁ A₂) (dgExtModule X₁ X₂) := by
  let J := dgExtLeftBimodule A₁ X₂
  have hJ : kProj (tensorProduct A₁ A₂) J.rightModule :=
    (acyclic' (tensorProduct A₁ A₂)).leftOrthogonal.prop_of_iso
      ((toHomotopyCategory (tensorProduct A₁ A₂)).mapIso
        ((tensorRegularIso J).val.symm ≪≫ tensorObj_dgExtLeftBimodule_iso (regularModule A₁) X₂).symm)
      (leftOrthogonal_dgExt_regular A₁ hX₂)
  exact kProj_of_iso (tensorObj_dgExtLeftBimodule_iso X₁ X₂) (kProj_tensor J hJ hX₁)

private lemma edq_ground_smul (M : DifferentialGradedModule.{0, 0, 0} (groundDGA R)) (r : R) (m : M.M) :
    op (show (groundDGA R).A from r) • m = r • m := by
  have := op_algebraMap_smul M r m
  exact this

/-- View a right DG `groundDGA R`-module as a `(groundDGA R, groundDGA R)`-bimodule via its `R`-action. -/
private def groundBimodule (M : DifferentialGradedModule.{0, 0, 0} (groundDGA R)) :
    Bimodule (groundDGA R) (groundDGA R) :=
  letI : Module (groundDGA R).A M.M := M.module
  letI : IsScalarTower R (groundDGA R).A M.M :=
    { smul_assoc := fun r a m ↦ by
        change (r * (show R from a)) • m = r • ((show R from a) • m)
        exact mul_smul r (show R from a) m }
  @bimoduleOfAction R _ (groundDGA R) (groundDGA R) M _ _
    (fun m n r x hr hx ↦ by
      by_cases hm : m = 0
      · subst hm; rw [zero_add]; exact Submodule.smul_mem _ r hx
      · have hr0 : (show R from r) = 0 := ground_eq_zero hm hr
        show (show R from r) • x ∈ _; rw [hr0, zero_smul]; exact zero_mem _)
    (fun m _ r x hr _ ↦ by
      by_cases hm : m = 0
      · subst hm; rw [Int.negOnePow_zero, Units.val_one, one_zsmul]
        show M.d ((show R from r) • x) = (show R from (groundDGA R).d r) • x + (show R from r) • M.d x
        rw [show (groundDGA R).d r = 0 from rfl, zero_smul, zero_add, map_smul]
      · have hr0 : (show R from r) = 0 := ground_eq_zero hm hr
        show M.d ((show R from r) • x) = (show R from (groundDGA R).d r) • x + _ • ((show R from r) • M.d x)
        simp [hr0])
    (fun r a x ↦ by
      show (show R from r) • (op a • x) = op a • ((show R from r) • x)
      rw [smul_comm])

private lemma groundBimodule_action (M : DifferentialGradedModule.{0, 0, 0} (groundDGA R))
    (m p : ℤ) (a : (groundDGA R).grading m) (x : M.grading p) :
    ((show M.grading (p + m) from
      ((groundBimodule M).leftAction.val.action m a).v p (p + m) (by omega) x) : M.M) =
      (show R from a.1) • x.1 := by
  letI : Module (groundDGA R).A M.M := M.module
  letI : IsScalarTower R (groundDGA R).A M.M :=
    ⟨fun r b u ↦ by change (r * (show R from b)) • u = r • ((show R from b) • u); exact mul_smul r _ u⟩
  exact @bimoduleOfAction_action R _ (groundDGA R) (groundDGA R) M _ _ _ _ _ m p a x

private def groundBimoduleHom {M N : DifferentialGradedModule.{0, 0, 0} (groundDGA R)} (f : M ⟶ N) :
    groundBimodule M ⟶ groundBimodule N where
  rightHom := f
  map_left m p a x := by
    change f.toFun ((show M.grading (p + m) from ((groundBimodule M).leftAction.val.action m a).v p (p + m) (by omega) x) : M.M) =
      ((show N.grading (p + m) from ((groundBimodule N).leftAction.val.action m a).v p (p + m) (by omega) ⟨f.toFun x.1, f.map_grading p x.1 x.2⟩) : N.M)
    rw [groundBimodule_action, groundBimodule_action, f.toFun.map_smul]

private def extGroundSwapIso (M₁ M₂ : DifferentialGradedModule.{0, 0, 0} (groundDGA R)) :
    extGround M₁ M₂ ≅ extGround M₂ M₁ :=
  let e := dgExtModule_swap_iso M₁ M₂
  { hom :=
      { toFun := e.hom.toFun
        map_smul := fun z r ↦ by
          rw [ede_smul_ground, ede_smul_ground]; exact e.hom.toFun.map_smul (show R from r) z
        map_grading := e.hom.map_grading
        map_d := e.hom.map_d }
    inv :=
      { toFun := e.inv.toFun
        map_smul := fun z r ↦ by
          rw [ede_smul_ground, ede_smul_ground]; exact e.inv.toFun.map_smul (show R from r) z
        map_grading := e.inv.map_grading
        map_d := e.inv.map_d }
    hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
      LinearMap.congr_fun (congrArg Hom.toFun e.hom_inv_id) z)
    inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
      LinearMap.congr_fun (congrArg Hom.toFun e.inv_hom_id) z) }

private def extGroundTensorIso (M₁ M₂ : DifferentialGradedModule.{0, 0, 0} (groundDGA R)) :
    extGround M₁ M₂ ≅ tensorObj (groundBimodule M₂) M₁ :=
  let N := groundBimodule M₂
  let fwd : (M₁.M ⊗[R] M₂.M) →ₗ[R] (tensorObj N M₁).M :=
    TensorProduct.lift
      { toFun := fun m₁ ↦
          { toFun := fun m₂ ↦ (tensorPure N M₁).toLinearMap m₁ m₂
            map_add' := fun _ _ ↦ map_add _ _ _
            map_smul' := fun r _ ↦ map_smul _ r _ }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun m₂ ↦ by
          change (tensorPure N M₁).toLinearMap (x₁ + x₂) m₂ =
            (tensorPure N M₁).toLinearMap x₁ m₂ + (tensorPure N M₁).toLinearMap x₂ m₂
          rw [map_add, LinearMap.add_apply]
        map_smul' := fun r _ ↦ LinearMap.ext fun _ ↦ by
          change (tensorPure N M₁).toLinearMap (r • _) _ = r • _
          rw [map_smul]; rfl }
  let bal : BalancedBilinearMap M₁ N (extGround M₁ M₂) :=
    { toLinearMap :=
        { toFun := fun m₁ ↦
            { toFun := fun m₂ ↦ m₁ ⊗ₜ[R] m₂
              map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
              map_smul' := fun r m₂ ↦ by
                change m₁ ⊗ₜ[R] (r • m₂) = r • (m₁ ⊗ₜ[R] m₂)
                exact TensorProduct.tmul_smul r m₁ m₂ }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.add_tmul _ _ _
          map_smul' := fun r _ ↦ LinearMap.ext fun _ ↦ TensorProduct.smul_tmul' r _ _ }
      map_grading := fun p q m₁ m₂ ↦ dgExtTmul_mem M₁ M₂ m₁.2 m₂.2
      map_d := fun p m₁ m₂ ↦ by
        change dgExtDifferential M₁ M₂ (m₁.1 ⊗ₜ[R] m₂) = _
        exact dgExtDifferential_tmul M₁ M₂ p m₁ m₂
      balance := fun p q n m₁ m₂ a ↦ by
        let r : R := a.1
        have ha : ((show M₂.grading (q + n) from
            (N.leftAction.val.action n a).v q (q + n) (by omega) m₂) : M₂.M) = r • m₂.1 :=
          groundBimodule_action M₂ n q a m₂
        change (op a.1 • m₁.1) ⊗ₜ[R] m₂.1 = m₁.1 ⊗ₜ[R] ((show M₂.grading (q + n) from
            (N.leftAction.val.action n a).v q (q + n) (by omega) m₂) : M₂.M)
        rw [ha, edq_ground_smul M₁ r m₁.1]; exact TensorProduct.smul_tmul r m₁.1 m₂.1
      map_right := fun m₁ m₂ r ↦ by
        let r0 : R := r
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [edq_ground_smul M₂ r0 m₂, TensorProduct.tmul_smul]
        exact (edq_ground_smul (extGround M₁ M₂) r0 (m₁ ⊗ₜ[R] m₂)).symm }
  let bwdHom := ((tensorDGFunctor N).universal M₁ (extGround M₁ M₂) bal).choose
  have hbwd_pure := ((tensorDGFunctor N).universal M₁ (extGround M₁ M₂) bal).choose_spec.1
  { hom :=
      { toFun := fwd
        map_smul := fun z r ↦ by
          rw [ede_smul_ground, ede_smul_ground]; exact fwd.map_smul (show R from r) z
        map_grading := fun n z hz ↦ by
          refine Submodule.span_induction (p := fun w _ ↦ fwd w ∈ (tensorObj N M₁).grading n)
            ?_ (by simp [zero_mem]) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
            (fun c _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h₁) hz
          rintro _ ⟨p, q, m₁, m₂, hm₁, hm₂, hpq, rfl⟩
          rw [← hpq]; exact (tensorPure N M₁).map_grading p q ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
        map_d := TensorProduct.ext' fun m₁ m₂ ↦ by
          induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
          | zero => rw [TensorProduct.zero_tmul]; change fwd ((extGround M₁ M₂).d 0) = (tensorObj N M₁).d (fwd 0); rw [map_zero, map_zero, map_zero]
          | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
          | @homogeneous p m₁ =>
            change fwd (dgExtDifferential M₁ M₂ (m₁.1 ⊗ₜ[R] m₂)) = (tensorObj N M₁).d ((tensorPure N M₁).toLinearMap m₁.1 m₂)
            rw [dgExtDifferential_tmul M₁ M₂ p m₁ m₂, map_add, map_zsmul]
            exact ((tensorPure N M₁).map_d p m₁ m₂).symm }
    inv := bwdHom
    hom_inv_id := DifferentialGradedModule.Hom.ext (TensorProduct.ext' fun m₁ m₂ ↦ by
      change bwdHom.toFun ((tensorPure N M₁).toLinearMap m₁ m₂) = m₁ ⊗ₜ[R] m₂
      exact hbwd_pure m₁ m₂)
    inv_hom_id := tensorObj_hom_ext N M₁ _ _ fun m₁ m₂ ↦ by
      change fwd (bwdHom.toFun ((tensorPure N M₁).toLinearMap m₁ m₂)) = (tensorPure N M₁).toLinearMap m₁ m₂
      rw [hbwd_pure m₁ m₂]; rfl }

/-- Tensoring a quasi-isomorphism over `groundDGA R` on the left with a `kProj (groundDGA R)` module
gives a quasi-isomorphism. -/
private lemma edq_quasiIso_tensorHomOfBimoduleHom
    {A B : DifferentialGradedAlgebra.{0, 0} R}
    (X : DifferentialGradedModule.{0, 0, 0} A)
    {N N' : Bimodule A B} (g : N ⟶ N')
    (hg : QuasiIso ((forgetToCochainComplex B).map g.rightHom))
    (hX : kProj A X) :
    QuasiIso ((forgetToCochainComplex B).map (tensorHomOfBimoduleHom g X)) := by
  haveI : IsIso (derivedTensorNatTrans g) := tensor_inverts_quasiIso A B g hg
  have hc (M : Bimodule A B) : IsIso ((derivedTensorFunctorCounit M).app
      ((toHomotopyCategory A).obj X)) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal M _ hX
  haveI := hc N
  haveI := hc N'
  haveI : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj X) ≫
      (ordinaryTensorNatTrans g).app ((toHomotopyCategory A).obj X)) := by
    rw [← derivedTensorNatTrans_app_comp_counit]; infer_instance
  haveI hord : IsIso ((ordinaryTensorNatTrans g).app ((toHomotopyCategory A).obj X)) :=
    IsIso.of_isIso_comp_left ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj X)) _
  rw [← isIso_q_map_toHomotopyCategory_map_iff B (tensorHomOfBimoduleHom g X)]
  rw [ordinaryTensorNatTrans_app, tensorHomotopyNatTrans_app, Functor.map_comp,
    Functor.map_comp] at hord
  haveI : IsIso ((quasiIsomorphisms' B).Q.map
      ((toHomotopyCategory B).map ((tensorModuleNatTrans g).app X)) ≫
      (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N').hom.app X)) :=
    IsIso.of_isIso_comp_left ((quasiIsomorphisms' B).Q.map
      ((tensorCompFunctor_quotient N).inv.app X)) _
  exact IsIso.of_isIso_comp_right
    ((quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map ((tensorModuleNatTrans g).app X)))
    ((quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N').hom.app X))

lemma extGroundMap_quasiIso_right {M₁ M₂ N₂ : DifferentialGradedModule.{0, 0, 0} (groundDGA R)}
    (hM₁ : kProj (groundDGA R) M₁) (f₂ : M₂ ⟶ N₂) (hf₂ : DGMQuasiIso f₂) :
    DGMQuasiIso (extGroundMap (𝟙 M₁) f₂) := by
  have hQI : DGMQuasiIso (tensorHomOfBimoduleHom (groundBimoduleHom f₂) M₁) :=
    dgmQuasiIso_of_quasiIso (edq_quasiIso_tensorHomOfBimoduleHom M₁
      (groundBimoduleHom f₂) (quasiIso_of_dgmQuasiIso hf₂) hM₁)
  have hsq2 : extGroundMap (𝟙 M₁) f₂ ≫ (extGroundTensorIso M₁ N₂).hom =
      (extGroundTensorIso M₁ M₂).hom ≫ tensorHomOfBimoduleHom (groundBimoduleHom f₂) M₁ :=
    DifferentialGradedModule.Hom.ext (TensorProduct.ext' fun m₁ m₂ ↦ by
      exact (tensorHomOfBimoduleHom_pure (groundBimoduleHom f₂) M₁ m₁ m₂).symm)
  exact dgmQuasiIso_of_comp_right (dgmQuasiIso_of_iso (extGroundTensorIso M₁ N₂))
    (hsq2.symm ▸ dgmQuasiIso_comp (dgmQuasiIso_of_iso (extGroundTensorIso M₁ M₂)) hQI)

/-- Tensoring a quasi-isomorphism over `groundDGA R` on the right with a `kProj (groundDGA R)` module
gives a quasi-isomorphism. -/
lemma extGroundMap_quasiIso_left {M₁ N₁ M₂ : DifferentialGradedModule.{0, 0, 0} (groundDGA R)}
    (f₁ : M₁ ⟶ N₁) (hf₁ : DGMQuasiIso f₁) (hM₂ : kProj (groundDGA R) M₂) :
    DGMQuasiIso (extGroundMap f₁ (𝟙 M₂)) := by
  have hsq : (extGroundSwapIso M₂ M₁).hom ≫ extGroundMap f₁ (𝟙 M₂) =
      extGroundMap (𝟙 M₂) f₁ ≫ (extGroundSwapIso M₂ N₁).hom :=
    DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
      LinearMap.congr_fun (congrArg Hom.toFun (dgExtModule_swap_iso_natural_right M₂ f₁)) z)
  exact dgmQuasiIso_of_comp_left (dgmQuasiIso_of_iso (extGroundSwapIso M₂ M₁))
    (hsq.symm ▸ dgmQuasiIso_comp (extGroundMap_quasiIso_right hM₂ f₁ hf₁)
      (dgmQuasiIso_of_iso (extGroundSwapIso M₂ N₁)))

/-- `extGroundMap f₁ f₂` is a quasi-isomorphism when `f₁, f₂` are quasi-isomorphisms and `N₁, M₂`
are homotopically projective over `groundDGA R`. -/
lemma extGroundMap_quasiIso {M₁ N₁ M₂ N₂ : DifferentialGradedModule.{0, 0, 0} (groundDGA R)}
    (f₁ : M₁ ⟶ N₁) (hf₁ : DGMQuasiIso f₁) (f₂ : M₂ ⟶ N₂) (hf₂ : DGMQuasiIso f₂)
    (hN₁ : kProj (groundDGA R) N₁) (hM₂ : kProj (groundDGA R) M₂) :
    DGMQuasiIso (extGroundMap f₁ f₂) := by
  rw [show extGroundMap f₁ f₂ = extGroundMap f₁ (𝟙 M₂) ≫ extGroundMap (𝟙 N₁) f₂ by
    rw [← extGroundMap_comp, Category.comp_id, Category.id_comp]]
  exact dgmQuasiIso_comp (extGroundMap_quasiIso_left f₁ hf₁ hM₂) (extGroundMap_quasiIso_right hN₁ f₂ hf₂)

/-- `dgExtMap f₁ f₂` is a quasi-isomorphism when `f₁, f₂` are quasi-isomorphisms and `N₁, M₂`
are homotopically projective over `groundDGA R` upon restriction. -/
lemma dgExtMap_quasiIso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {M₁ N₁ : DifferentialGradedModule.{0, 0, 0} A₁}
    {M₂ N₂ : DifferentialGradedModule.{0, 0, 0} A₂}
    (f₁ : M₁ ⟶ N₁) (hf₁ : DGMQuasiIso f₁) (f₂ : M₂ ⟶ N₂) (hf₂ : DGMQuasiIso f₂)
    (hN₁ : kProj (groundDGA R) (restrictScalars (baseHom A₁) N₁))
    (hM₂ : kProj (groundDGA R) (restrictScalars (baseHom A₂) M₂)) :
    DGMQuasiIso (dgExtMap f₁ f₂) := by
  rw [← dgmQuasiIso_restrict (baseHom (tensorProduct A₁ A₂))]
  have hsq : (restrictScalarsFunctor (baseHom (tensorProduct A₁ A₂))).map (dgExtMap f₁ f₂) ≫
        (dgExtRestrictBaseIso N₁ N₂).hom =
      (dgExtRestrictBaseIso M₁ M₂).hom ≫
        extGroundMap ((restrictScalarsFunctor (baseHom A₁)).map f₁)
          ((restrictScalarsFunctor (baseHom A₂)).map f₂) :=
    DifferentialGradedModule.Hom.ext (TensorProduct.ext' fun _ _ ↦ rfl)
  exact dgmQuasiIso_of_comp_right (dgmQuasiIso_of_iso (dgExtRestrictBaseIso N₁ N₂))
    (hsq.symm ▸ dgmQuasiIso_comp (dgmQuasiIso_of_iso (dgExtRestrictBaseIso M₁ M₂))
      (extGroundMap_quasiIso _ ((dgmQuasiIso_restrict _).2 hf₁) _ ((dgmQuasiIso_restrict _).2 hf₂) hN₁ hM₂))

end ExtKProjAndQI

/-! ## Section 3: Ground `kProj` for `p1LocU`, `TwistEnd`, `rowMod`, and `homDGM` -/

section GroundKProj

variable {R : Type} [CommRing R]

/-- `p1LocU R true` is homotopically projective over `groundDGA R`. -/
theorem kProj_ground_p1LocU (R : Type) [CommRing R] :
    kProj (groundDGA R) (restrictScalars (baseHom (p1LocU R true)) (regularModule (p1LocU R true))) := by
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
  haveI : ∀ i j : Fin 8, Finite (i ⟶ j) := fun i j ↦ inferInstanceAs (Finite (P1DiagHom true i j))
  obtain ⟨wt, hw⟩ := ordered_weights (p1Data R true)
  choose M hM using exists_drin_weight_bound (p1TestsU R true) wt
  exact kProj_ground_of_kProj_fd (C := p1PinFD R) (p1LocUHom R true)
    (@leftOrthogonal_restrictScalars_of_isWeighted R _ 8 (drinQuiver (p1TestsU R true)) _ _
      (drinCls (p1TestsU R true)) (drinWt (p1TestsU R true) wt M) (drinData (p1TestsU R true))
      (p1QD R true) (p1LocUHom R true) (fun q ↦ drinInclAlg_ofPath (p1TestsU R true) q)
      (fun _ ↦ rfl) (isWeighted_drinData (p1TestsU R true) wt M hw hM))

private def edq_subDecomp {M : Type} [AddCommGroup M] [Module R M]
    (gr : ℤ → Submodule R M) [DirectSum.Decomposition gr]
    (S : Submodule R M) (hS : ∀ n (x : M), x ∈ S → (DirectSum.decompose gr x n : M) ∈ S) :
    DirectSum.Decomposition (fun n ↦ (gr n).comap S.subtype) := by
  classical
  let mk (x : S) : ⨁ k, ↥((gr k).comap S.subtype) :=
    ∑ n ∈ (DirectSum.decompose gr x.1).support,
      DirectSum.of (fun k ↦ ↥((gr k).comap S.subtype)) n
        ⟨⟨(DirectSum.decompose gr x.1 n : M), hS n x.1 x.2⟩, (DirectSum.decompose gr x.1 n).2⟩
  have hmk_apply : ∀ (x : S) (m : ℤ), ((mk x m : S) : M) = (DirectSum.decompose gr x.1 m : M) := fun x m ↦ by
    dsimp only [mk]
    have hsum : (∑ n ∈ (DirectSum.decompose gr x.1).support,
        DirectSum.of (fun k ↦ ↥((gr k).comap S.subtype)) n
          ⟨⟨(DirectSum.decompose gr x.1 n : M), hS n x.1 x.2⟩, (DirectSum.decompose gr x.1 n).2⟩) m =
        ∑ n ∈ (DirectSum.decompose gr x.1).support,
          (DirectSum.of (fun k ↦ ↥((gr k).comap S.subtype)) n
            ⟨⟨(DirectSum.decompose gr x.1 n : M), hS n x.1 x.2⟩, (DirectSum.decompose gr x.1 n).2⟩) m :=
      map_sum (DirectSum.component R ℤ (fun k ↦ ↥((gr k).comap S.subtype)) m) _ _
    rw [hsum, Submodule.coe_sum, Submodule.coe_sum]
    by_cases hm : m ∈ (DirectSum.decompose gr x.1).support
    · rw [Finset.sum_eq_single m (fun k _ hk ↦ by simp [DirectSum.of_eq_of_ne _ _ _ hk.symm]) (by simp [hm]),
        DirectSum.of_eq_same]
    · rw [Finset.sum_eq_zero fun k hk ↦ by
          have hkm : m ≠ k := fun h ↦ hm (h ▸ hk)
          change ((DirectSum.of (fun k ↦ ↥((gr k).comap S.subtype)) k _ m : S) : M) = 0
          rw [DirectSum.of_eq_of_ne _ _ _ hkm]; rfl,
        DFinsupp.notMem_support_iff.mp hm]; rfl
  refine ⟨mk, fun x ↦ Subtype.ext (by
    dsimp only [mk, DirectSum.coeAddMonoidHom]
    rw [map_sum, Submodule.coe_sum]
    simp only [DirectSum.toAddMonoid_of, Submodule.coe_subtype]
    exact DirectSum.sum_support_decompose gr x.1), fun f ↦ ?_⟩
  refine DirectSum.ext fun m ↦ Subtype.ext (Subtype.ext ?_); rw [hmk_apply]
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, Submodule.coe_add, DirectSum.decompose_add, DFinsupp.add_apply, Submodule.coe_add, h₁, h₂]; rfl
  | of n u =>
    have hmem : (DirectSum.coeAddMonoidHom (fun i ↦ (gr i).comap S.subtype)
        (DirectSum.of (fun i ↦ ↥((gr i).comap S.subtype)) n u)).1 = u.1.1 := by
      simp [DirectSum.coeAddMonoidHom_of]
    have hu2 : u.1.1 ∈ gr n := u.2
    rw [hmem, DirectSum.decompose_of_mem gr hu2]
    by_cases hm : m = n
    · subst hm; simp [DirectSum.of_eq_same]
    · simp [DirectSum.of_eq_of_ne _ _ _ hm]

private def edq_piDecomp {ι : Type} [Fintype ι] {M : ι → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (gr : ∀ i, ℤ → Submodule R (M i)) [∀ i, DirectSum.Decomposition (gr i)] :
    DirectSum.Decomposition (fun n ↦
      ({ carrier := { v | ∀ i, v i ∈ gr i n }
         zero_mem' := fun _ ↦ zero_mem _
         add_mem' := fun h1 h2 i ↦ add_mem (h1 i) (h2 i)
         smul_mem' := fun c _ h i ↦ Submodule.smul_mem _ c (h i) } : Submodule R (∀ i, M i))) := by
  classical
  let G (n : ℤ) : Submodule R (∀ i, M i) :=
    { carrier := { v | ∀ i, v i ∈ gr i n }
      zero_mem' := fun _ ↦ zero_mem _
      add_mem' := fun h1 h2 i ↦ add_mem (h1 i) (h2 i)
      smul_mem' := fun c _ h i ↦ Submodule.smul_mem _ c (h i) }
  let mk (v : ∀ i, M i) : ⨁ k, ↥(G k) :=
    ∑ n ∈ Finset.univ.biUnion (fun i ↦ (DirectSum.decompose (gr i) (v i)).support),
      DirectSum.of (fun k ↦ ↥(G k)) n ⟨fun i ↦ (DirectSum.decompose (gr i) (v i) n : M i), fun i ↦ (DirectSum.decompose (gr i) (v i) n).2⟩
  have hmk_apply : ∀ v m i, ((mk v m).1 i) = (DirectSum.decompose (gr i) (v i) m : M i) := fun v m i ↦ by
    dsimp only [mk]
    have hsum := map_sum (DirectSum.component R ℤ (fun k ↦ ↥(G k)) m)
      (fun n ↦ DirectSum.of (fun k ↦ ↥(G k)) n ⟨fun j ↦ (DirectSum.decompose (gr j) (v j) n : M j), fun j ↦ (DirectSum.decompose (gr j) (v j) n).2⟩)
      (Finset.univ.biUnion (fun j ↦ (DirectSum.decompose (gr j) (v j)).support))
    change (DirectSum.component R ℤ (fun k ↦ ↥(G k)) m _).1 i = _
    rw [hsum, Submodule.coe_sum, Finset.sum_apply]
    by_cases hm : m ∈ Finset.univ.biUnion (fun j ↦ (DirectSum.decompose (gr j) (v j)).support)
    · rw [Finset.sum_eq_single m (fun k _ hk ↦ by
          change ((DirectSum.of (fun k ↦ ↥(G k)) k _ m).1 i) = 0
          rw [DirectSum.of_eq_of_ne _ _ _ hk.symm]; rfl) (by simp [hm])]
      change ((DirectSum.of (fun k ↦ ↥(G k)) m _ m).1 i) = _
      rw [DirectSum.of_eq_same]
    · have hmi : m ∉ (DirectSum.decompose (gr i) (v i)).support := fun h ↦ hm (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
      rw [Finset.sum_eq_zero fun k hk ↦ by
          have hmk : m ≠ k := fun h ↦ hm (h ▸ hk)
          change ((DirectSum.of (fun k ↦ ↥(G k)) k _ m).1 i) = 0
          rw [DirectSum.of_eq_of_ne _ _ _ hmk]; rfl,
        DFinsupp.notMem_support_iff.mp hmi]; rfl
  refine ⟨mk, fun v ↦ funext fun i ↦ by
    dsimp only [mk]
    rw [map_sum, Finset.sum_apply]
    refine (Finset.sum_congr rfl fun k _ ↦ by
      change (DirectSum.coeAddMonoidHom G (DirectSum.of (fun r ↦ ↥(G r)) k _)) i = _
      rw [DirectSum.coeAddMonoidHom_of]).trans ?_
    rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)) fun k _ hk ↦ by
      simp [DFinsupp.notMem_support_iff.mp hk]]
    exact DirectSum.sum_support_decompose (gr i) (v i), fun f ↦ ?_⟩
  refine DirectSum.ext fun m ↦ Subtype.ext (funext fun i ↦ ?_); rw [hmk_apply]
  induction f using DirectSum.induction_on with
  | zero => simp; rfl
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, Pi.add_apply, DirectSum.decompose_add, DFinsupp.add_apply, Submodule.coe_add, h₁, h₂]; rfl
  | of n u =>
    have hmem : (DirectSum.coeAddMonoidHom G (DirectSum.of (fun k ↦ ↥(G k)) n u)) i = u.1 i := by
      simp [DirectSum.coeAddMonoidHom_of]
    rw [hmem, DirectSum.decompose_of_mem (gr i) (u.2 i)]
    by_cases hm : m = n
    · subst hm; rw [DirectSum.of_eq_same]; change u.1 i = (DirectSum.of (fun k ↦ ↥(G k)) m u m).1 i; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hm]; change (0 : M i) = (DirectSum.of (fun k ↦ ↥(G k)) n u m).1 i; rw [DirectSum.of_eq_of_ne _ _ _ hm]; rfl

private def twoSidedCorner {U : DifferentialGradedAlgebra.{0, 0} R} (eL eR : U.A)
    (heL_m : eL ∈ U.grading 0) (heL_d : U.d eL = 0)
    (heR_m : eR ∈ U.grading 0) (heR_d : U.d eR = 0) :
    DifferentialGradedModule.{0, 0, 0} (groundDGA R) :=
  let sub : Submodule R U.A :=
    { carrier := { x | eL * x = x ∧ x * eR = x }
      zero_mem' := ⟨mul_zero _, zero_mul _⟩
      add_mem' := fun hx hy ↦ ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
      smul_mem' := fun r _ hx ↦ ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩ }
  let d : sub →ₗ[R] sub :=
    { toFun := fun x ↦ ⟨U.d x.1, by
        have h1 := DGA.leibniz_left U heL_m x.1
        rw [heL_d, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul, x.2.1] at h1
        have h2 : U.d (x.1 * eR) = U.d x.1 * eR := by
          induction x.1 using DirectSum.Decomposition.inductionOn U.grading with
          | zero => simp [zero_mul, map_zero]
          | add _ _ ha hb => simp [add_mul, map_add, ha, hb]
          | @homogeneous p u => rw [U.leibniz p 0 u.1 eR u.2 heR_m, heR_d, mul_zero, smul_zero, add_zero]
        rw [x.2.2] at h2
        exact ⟨h1.symm, h2.symm⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add U.d _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul U.d r _) }
  letI : DirectSum.Decomposition (fun n ↦ (U.grading n).comap sub.subtype) :=
    edq_subDecomp U.grading sub fun n x hx ↦ by
      have hdecomp_mulL : ∀ (y : U.A), (DirectSum.decompose U.grading (eL * y) n : U.A) =
          eL * (DirectSum.decompose U.grading y n : U.A) := fun y ↦ by
        induction y using DirectSum.Decomposition.inductionOn U.grading with
        | zero => simp [mul_zero]
        | add _ _ ha hb =>
          rw [mul_add, DirectSum.decompose_add, DFinsupp.add_apply, Submodule.coe_add,
            DirectSum.decompose_add, DFinsupp.add_apply, Submodule.coe_add, mul_add, ha, hb]
        | @homogeneous p u =>
          have hmem : eL * u.1 ∈ U.grading p := by
            have := SetLike.mul_mem_graded heL_m u.2; rwa [zero_add] at this
          rw [DirectSum.decompose_of_mem U.grading hmem, DirectSum.decompose_of_mem U.grading u.2]
          by_cases hpn : p = n
          · subst hpn; simp [DirectSum.of_eq_same]
          · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hpn), mul_zero]
      have hdecomp_mulR : ∀ (y : U.A), (DirectSum.decompose U.grading (y * eR) n : U.A) =
          (DirectSum.decompose U.grading y n : U.A) * eR := fun y ↦ by
        induction y using DirectSum.Decomposition.inductionOn U.grading with
        | zero => simp [zero_mul]
        | add _ _ ha hb =>
          rw [add_mul, DirectSum.decompose_add, DFinsupp.add_apply, Submodule.coe_add,
            DirectSum.decompose_add, DFinsupp.add_apply, Submodule.coe_add, add_mul, ha, hb]
        | @homogeneous p u =>
          have hmem : u.1 * eR ∈ U.grading p := by
            have := SetLike.mul_mem_graded u.2 heR_m; rwa [add_zero] at this
          rw [DirectSum.decompose_of_mem U.grading hmem, DirectSum.decompose_of_mem U.grading u.2]
          by_cases hpn : p = n
          · subst hpn; simp [DirectSum.of_eq_same]
          · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hpn), zero_mul]
      exact ⟨(hdecomp_mulL x).symm.trans (by rw [hx.1]),
             (hdecomp_mulR x).symm.trans (by rw [hx.2])⟩
  mkGroundDGMod sub (fun n ↦ (U.grading n).comap sub.subtype) d
    (LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun U.d_comp_d x.1))
    (fun n x hx ↦ U.d_mem n x.1 hx)

private lemma kProj_twoSidedCorner {U : DifferentialGradedAlgebra.{0, 0} R} (eL eR : U.A)
    (heL_m : eL ∈ U.grading 0) (heL_d : U.d eL = 0) (heL_id : eL * eL = eL)
    (heR_m : eR ∈ U.grading 0) (heR_d : U.d eR = 0) (heR_id : eR * eR = eR)
    (hU : kProj (groundDGA R) (restrictScalars (baseHom U) (regularModule U))) :
    kProj (groundDGA R) (twoSidedCorner eL eR heL_m heL_d heR_m heR_d) := by
  let i : twoSidedCorner eL eR heL_m heL_d heR_m heR_d ⟶ restrictScalars (baseHom U) (regularModule U) :=
    { toFun := ⟨⟨fun x ↦ x.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      map_smul := fun x r ↦ by
        rw [ede_smul_ground]; exact (op_algebraMap_smul (regularModule U) (show R from r) x.1).symm
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }
  let r : restrictScalars (baseHom U) (regularModule U) ⟶ twoSidedCorner eL eR heL_m heL_d heR_m heR_d :=
    { toFun :=
        { toFun := fun (x : U.A) ↦ ⟨eL * x * eR,
            ⟨by simp only [← mul_assoc, heL_id], by simp only [mul_assoc, heR_id]⟩⟩
          map_add' := fun (x y : U.A) ↦ Subtype.ext (by
            change eL * (x + y) * eR = eL * x * eR + eL * y * eR; rw [mul_add, add_mul])
          map_smul' := fun c (x : U.A) ↦ Subtype.ext (by
            change eL * (c • x) * eR = c • (eL * x * eR); rw [mul_smul_comm, smul_mul_assoc]) }
      map_smul := fun x c ↦ Subtype.ext (by
        change eL * ((op (algebraMap R U.A (show R from c))) • (show (regularModule U).M from x)) * eR = (show R from c) • (eL * (show U.A from x) * eR)
        rw [op_algebraMap_smul, mul_smul_comm, smul_mul_assoc])
      map_grading := fun n (x : U.A) hx ↦ by
        have := SetLike.mul_mem_graded (SetLike.mul_mem_graded heL_m hx) heR_m
        rwa [zero_add, add_zero] at this
      map_d := LinearMap.ext fun (x : U.A) ↦ Subtype.ext (by
        change eL * U.d x * eR = U.d (eL * x * eR)
        induction x using DirectSum.Decomposition.inductionOn U.grading with
        | zero => simp [map_zero, mul_zero, zero_mul]
        | add _ _ ha hb => simp [map_add, mul_add, add_mul, ha, hb]
        | @homogeneous p u =>
          rw [U.leibniz (0 + p) 0 (eL * u.1) eR (SetLike.mul_mem_graded heL_m u.2) heR_m,
            U.leibniz 0 p eL u.1 heL_m u.2, heL_d, heR_d]
          simp [zero_mul, mul_zero, Int.negOnePow_zero]) }
  exact kProj_of_retract i r (DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext (by
    change eL * x.1 * eR = x.1; rw [x.2.1, x.2.2]))) hU

/-- `TwistEnd.dga data` is homotopically projective over `groundDGA R` when `U` is and `data` is
strictly weighted. -/
theorem kProj_ground_twistEnd {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (w : α → ℕ) (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i)
    (hU : kProj (groundDGA R) (restrictScalars (baseHom U) (regularModule U))) :
    kProj (groundDGA R) (restrictScalars (baseHom (TwistEnd.dga data)) (regularModule (TwistEnd.dga data))) := by
  let B := TwistEnd.dga data
  let F (N : ℤ) : Submodule R B.A :=
    { carrier := { M | ∀ j l : α, (w j : ℤ) - (w l : ℤ) > N → TwistEnd.val data M j l = 0 }
      zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun h1 h2 j l h ↦ by change TwistEnd.val data _ j l + TwistEnd.val data _ j l = 0; rw [h1 j l h, h2 j l h, add_zero]
      smul_mem' := fun c _ h1 j l h ↦ by change c • TwistEnd.val data _ j l = 0; rw [h1 j l h, smul_zero] }
  have hFd : ∀ N (M : F N), B.d M.1 ∈ F N := fun N M j l hjl ↦ by
    change TwistEnd.dFun data M.1 j l = 0
    unfold TwistEnd.dFun
    have h1 : ∑ i : α, data.δ j i * TwistEnd.val data M.1 i l = 0 := Finset.sum_eq_zero fun i _ ↦ by
      by_cases hd : data.δ j i = 0
      · rw [hd, zero_mul]
      · have := hw j i hd; rw [M.2 i l (by omega), mul_zero]
    have h2 : TwistCol.sgn data j • U.d (TwistEnd.val data M.1 j l) = 0 := by rw [M.2 j l hjl, map_zero, smul_zero]
    have h3 : ∑ i : α, (TwistCol.sgn data j * TwistCol.sgn data i) • (signTwist U (TwistEnd.val data M.1 j i) * data.δ i l) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hd : data.δ i l = 0
        · rw [hd, mul_zero, smul_zero]
        · have := hw i l hd; rw [M.2 j i (by omega), map_zero, zero_mul, smul_zero]
    rw [h1, h2, h3]; simp
  let FMod (N : ℤ) : DifferentialGradedModule.{0, 0, 0} (groundDGA R) :=
    letI : DirectSum.Decomposition (fun n ↦ (B.grading n).comap (F N).subtype) :=
      edq_subDecomp B.grading (F N) fun n M hM j l hjl ↦ by
        have hval_decomp : ∀ (X : B.A), TwistEnd.val data (DirectSum.decompose B.grading X n : B.A) j l =
            (DirectSum.decompose U.grading (TwistEnd.val data X j l) (n + data.deg l - data.deg j) : U.A) := fun X ↦ by
          induction X using DirectSum.Decomposition.inductionOn B.grading with
          | zero =>
            rw [show TwistEnd.val data (0 : B.A) j l = 0 from rfl, DirectSum.decompose_zero, DirectSum.decompose_zero]; rfl
          | add X₁ X₂ ha hb =>
            rw [DirectSum.decompose_add, DFinsupp.add_apply, Submodule.coe_add,
              show TwistEnd.val data (X₁ + X₂) j l = TwistEnd.val data X₁ j l + TwistEnd.val data X₂ j l from rfl,
              show TwistEnd.val data ((DirectSum.decompose B.grading X₁ n : B.A) + (DirectSum.decompose B.grading X₂ n : B.A)) j l =
                TwistEnd.val data (DirectSum.decompose B.grading X₁ n : B.A) j l +
                TwistEnd.val data (DirectSum.decompose B.grading X₂ n : B.A) j l from rfl,
              DirectSum.decompose_add, DFinsupp.add_apply, Submodule.coe_add, ha, hb]
          | @homogeneous p X =>
            rw [DirectSum.decompose_of_mem B.grading X.2,
              DirectSum.decompose_of_mem U.grading (X.2 j l)]
            by_cases hpn : p = n
            · subst hpn; simp [DirectSum.of_eq_same]
            · simp only [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hpn),
                DirectSum.of_eq_of_ne _ _ _ (show n + data.deg l - data.deg j ≠ p + data.deg l - data.deg j by omega),
                ZeroMemClass.coe_zero]; rfl
        rw [hval_decomp M, hM j l hjl, DirectSum.decompose_zero]; rfl
    mkGroundDGMod (F N) (fun n ↦ (B.grading n).comap (F N).subtype)
      ⟨⟨fun M ↦ ⟨B.d M.1, hFd N M⟩, fun _ _ ↦ Subtype.ext (map_add B.d _ _)⟩, fun c _ ↦ Subtype.ext (map_smul B.d c _)⟩
      (LinearMap.ext fun M ↦ Subtype.ext (LinearMap.congr_fun B.d_comp_d M.1))
      (fun n M hM ↦ B.d_mem n M.1 hM)
  let corner (p : α × α) :=
    twoSidedCorner (data.f p.1) (data.f p.2) (data.f_mem p.1) (data.f_d p.1) (data.f_mem p.2) (data.f_d p.2)
  let GPair (p : α × α) : DifferentialGradedModule.{0, 0, 0} (groundDGA R) :=
    shift (corner p) (data.deg p.2 - data.deg p.1)
  let Gr (N : ℤ) : DifferentialGradedModule.{0, 0, 0} (groundDGA R) :=
    letI := edq_piDecomp (R := R) (ι := { p : α × α // (w p.1 : ℤ) - (w p.2 : ℤ) = N })
      (M := fun p ↦ (GPair p.1).M) (fun p ↦ (GPair p.1).grading)
    mkGroundDGMod (∀ p : { p : α × α // (w p.1 : ℤ) - (w p.2 : ℤ) = N }, (GPair p.1).M)
      (fun n ↦ { carrier := { v | ∀ p, v p ∈ (GPair p.1).grading n }
                 zero_mem' := fun _ ↦ zero_mem _
                 add_mem' := fun h1 h2 p ↦ add_mem (h1 p) (h2 p)
                 smul_mem' := fun c _ h p ↦ Submodule.smul_mem _ c (h p) })
      ⟨⟨fun v p ↦ ((data.deg p.1.1).negOnePow : ℤ) • (corner p.1).d (v p),
        fun v₁ v₂ ↦ funext fun p ↦ Subtype.ext (by
          change ((data.deg p.1.1).negOnePow : ℤ) • U.d ((v₁ p).1 + (v₂ p).1) =
            ((data.deg p.1.1).negOnePow : ℤ) • U.d (v₁ p).1 + ((data.deg p.1.1).negOnePow : ℤ) • U.d (v₂ p).1
          rw [map_add, smul_add])⟩,
       fun c v ↦ funext fun p ↦ Subtype.ext (by
          change ((data.deg p.1.1).negOnePow : ℤ) • U.d (c • (v p).1) =
            c • (((data.deg p.1.1).negOnePow : ℤ) • U.d (v p).1)
          rw [map_smul, smul_comm])⟩
      (LinearMap.ext fun v ↦ funext fun p ↦ Subtype.ext (by
        change ((data.deg p.1.1).negOnePow : ℤ) • U.d (((data.deg p.1.1).negOnePow : ℤ) • U.d (v p).1) = 0
        rw [map_zsmul, show U.d (U.d (v p).1) = 0 from LinearMap.congr_fun U.d_comp_d (v p).1, smul_zero, smul_zero]))
      (fun n v hv p ↦ zsmul_mem (by
        have := U.d_mem (n + (data.deg p.1.2 - data.deg p.1.1)) (v p).1 (hv p)
        rwa [show n + (data.deg p.1.2 - data.deg p.1.1) + 1 = n + 1 + (data.deg p.1.2 - data.deg p.1.1) by ring] at this) _)
  have hGr_kp : ∀ N, kProj (groundDGA R) (Gr N) := fun N ↦ by
    let P1 (p : { p : α × α // (w p.1 : ℤ) - (w p.2 : ℤ) = N }) := GPair p.1
    let k0 (p : { p : α × α // (w p.1 : ℤ) - (w p.2 : ℤ) = N }) := data.deg p.1.2 - data.deg p.1.1 - data.deg p.1.1
    refine kProj_pi P1 (fun p ↦ kProj_shift (kProj_twoSidedCorner _ _ _ _ (data.f_idem _) _ _ (data.f_idem _) hU) _)
      (fun p ↦
        { toFun := (DirectSum.toModule R ℤ (Gr N).M fun n ↦
            { toFun := fun x ↦ Pi.single p (((n * data.deg p.1.2).negOnePow : ℤ) • x.1)
              map_add' := fun _ _ ↦ by rw [Submodule.coe_add, smul_add, Pi.single_add]
              map_smul' := fun c _ ↦ by rw [RingHom.id_apply, SetLike.val_smul, smul_comm, Pi.single_smul] }).comp
            (DirectSum.decomposeLinearEquiv (P1 p).grading).toLinearMap
          map_smul := fun x r ↦ by rw [ede_smul_ground, ede_smul_ground]; exact map_smul _ (show R from r) x
          map_grading := fun n x hx q ↦ by
            rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
              DirectSum.decompose_of_mem _ hx, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
            by_cases hqp : q = p
            · subst q
              change Pi.single (M := fun r : { r : α × α // (w r.1 : ℤ) - (w r.2 : ℤ) = N } ↦ (GPair r.1).M) p (((n * data.deg p.1.2).negOnePow : ℤ) • x) p ∈ (GPair p.1).grading n
              rw [Pi.single_eq_same]; exact zsmul_mem hx _
            · change Pi.single (M := fun r : { r : α × α // (w r.1 : ℤ) - (w r.2 : ℤ) = N } ↦ (GPair r.1).M) p (((n * data.deg p.1.2).negOnePow : ℤ) • x) q ∈ (GPair q.1).grading n
              rw [Pi.single_eq_of_ne hqp]; exact zero_mem _
          map_d := LinearMap.ext fun x ↦ by
            induction x using DirectSum.Decomposition.inductionOn (P1 p).grading with
            | zero => exact (map_zero _).trans (map_zero _).symm
            | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
            | @homogeneous n x =>
              funext q
              simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
                DirectSum.decompose_of_mem _ x.2, DirectSum.decompose_of_mem _ ((P1 p).d_mem n x.1 x.2),
                ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
              by_cases hqp : q = p
              · subst q; refine Subtype.ext ?_
                dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
                rw [Pi.single_eq_same]
                change (((n + 1) * data.deg p.1.2).negOnePow : ℤ) • (((data.deg p.1.2 - data.deg p.1.1).negOnePow : ℤ) • U.d x.1.1) =
                  ((data.deg p.1.1).negOnePow : ℤ) • U.d ((Pi.single (M := fun r : { r : α × α // (w r.1 : ℤ) - (w r.2 : ℤ) = N } ↦ (GPair r.1).M) p (((n * data.deg p.1.2).negOnePow : ℤ) • x.1) p).1)
                rw [Pi.single_eq_same]
                change _ = ((data.deg p.1.1).negOnePow : ℤ) • U.d (((n * data.deg p.1.2).negOnePow : ℤ) • x.1.1)
                rw [map_zsmul, smul_smul, smul_smul, ede_negOnePow_mul, ede_negOnePow_mul]
                exact congrArg (· • _) (ede_negOnePow_eq ⟨data.deg p.1.2 - data.deg p.1.1, by ring⟩)
              · refine Subtype.ext ?_
                dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
                rw [Pi.single_eq_of_ne hqp]
                change 0 = (((data.deg q.1.1).negOnePow : ℤ) • (corner q.1).d
                  (Pi.single (M := fun r : { r : α × α // (w r.1 : ℤ) - (w r.2 : ℤ) = N } ↦ (GPair r.1).M) p (((n * data.deg p.1.2).negOnePow : ℤ) • x.1) q)).1
                rw [Pi.single_eq_of_ne hqp, map_zero, smul_zero]; rfl })
      (fun p ↦
        { toFun := (DirectSum.toModule R ℤ (P1 p).M fun n ↦
            { toFun := fun v ↦ ((n * data.deg p.1.2).negOnePow : ℤ) • v.1 p
              map_add' := fun _ _ ↦ smul_add _ _ _
              map_smul' := fun c _ ↦ smul_comm _ c _ }).comp
            (DirectSum.decomposeLinearEquiv (Gr N).grading).toLinearMap
          map_smul := fun v r ↦ by rw [ede_smul_ground, ede_smul_ground]; exact map_smul _ (show R from r) v
          map_grading := fun n v hv ↦ by
            rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
              DirectSum.decompose_of_mem _ hv, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
            exact zsmul_mem (hv p) _
          map_d := LinearMap.ext fun v ↦ by
            induction v using DirectSum.Decomposition.inductionOn (Gr N).grading with
            | zero => exact (map_zero _).trans (map_zero _).symm
            | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
            | @homogeneous n v =>
              refine Subtype.ext ?_
              simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
                DirectSum.decompose_of_mem _ v.2, DirectSum.decompose_of_mem _ ((Gr N).d_mem n v.1 v.2),
                ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
              change (((n + 1) * data.deg p.1.2).negOnePow : ℤ) • (((data.deg p.1.1).negOnePow : ℤ) • U.d (v.1 p).1) =
                ((data.deg p.1.2 - data.deg p.1.1).negOnePow : ℤ) • U.d (((n * data.deg p.1.2).negOnePow : ℤ) • (v.1 p).1)
              rw [map_zsmul, smul_smul, smul_smul, ede_negOnePow_mul, ede_negOnePow_mul]
              exact congrArg (· • _) (ede_negOnePow_eq ⟨data.deg p.1.1, by ring⟩) })
      fun v ↦ by
        induction v using DirectSum.Decomposition.inductionOn (Gr N).grading with
        | zero => simp [map_zero]
        | add _ _ h₁ h₂ => simp only [map_add, Finset.sum_add_distrib, h₁, h₂]
        | @homogeneous n v =>
          funext q; rw [Finset.sum_apply, Finset.sum_eq_single q (fun p _ hpq ↦ by
            have hvp : ((n * data.deg p.1.2).negOnePow : ℤ) • v.1 p ∈ (P1 p).grading n := zsmul_mem (v.2 p) _
            change (DirectSum.toModule R ℤ (Gr N).M _ (DirectSum.decompose (P1 p).grading
              (DirectSum.toModule R ℤ (P1 p).M _ (DirectSum.decompose (Gr N).grading v.1)))) q = 0
            rw [DirectSum.decompose_of_mem _ v.2, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            rw [DirectSum.decompose_of_mem _ hvp, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; exact Pi.single_eq_of_ne (Ne.symm hpq) _) (by simp)]
          have hvq : ((n * data.deg q.1.2).negOnePow : ℤ) • v.1 q ∈ (P1 q).grading n := zsmul_mem (v.2 q) _
          change (DirectSum.toModule R ℤ (Gr N).M _ (DirectSum.decompose (P1 q).grading
            (DirectSum.toModule R ℤ (P1 q).M _ (DirectSum.decompose (Gr N).grading v.1)))) q = v.1 q
          rw [DirectSum.decompose_of_mem _ v.2, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [DirectSum.decompose_of_mem _ hvq, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [Pi.single_eq_same, smul_smul, ede_negOnePow_sq, one_zsmul]
  have hstep : ∀ N : ℤ, kProj (groundDGA R) (FMod (N - 1)) → kProj (groundDGA R) (FMod N) := fun N hprev ↦ by
    let incl : FMod (N - 1) ⟶ FMod N :=
      { toFun := ⟨⟨fun M ↦ ⟨M.1, fun j l h ↦ M.2 j l (by omega)⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
        map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
    let proj : FMod N ⟶ Gr N :=
      { toFun := ⟨⟨fun M p ↦ ⟨TwistEnd.val data M.1 p.1.1 p.1.2, M.1.cut p.1.1 p.1.2⟩,
          fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
        map_smul := fun _ _ ↦ rfl,
        map_grading := fun n _ h p ↦ by
          have := h p.1.1 p.1.2
          rwa [show n + data.deg p.1.2 - data.deg p.1.1 = n + (data.deg p.1.2 - data.deg p.1.1) by ring] at this
        map_d := LinearMap.ext fun M ↦ funext fun p ↦ Subtype.ext (by
          change TwistEnd.dFun data M.1 p.1.1 p.1.2 = ((data.deg p.1.1).negOnePow : ℤ) • U.d (TwistEnd.val data M.1 p.1.1 p.1.2)
          unfold TwistEnd.dFun
          have h1 : ∑ i : α, data.δ p.1.1 i * TwistEnd.val data M.1 i p.1.2 = 0 := Finset.sum_eq_zero fun i _ ↦ by
            by_cases hd : data.δ p.1.1 i = 0
            · rw [hd, zero_mul]
            · have := hw p.1.1 i hd; have hp := p.2; rw [M.2 i p.1.2 (by omega), mul_zero]
          have h3 : ∑ i : α, (TwistCol.sgn data p.1.1 * TwistCol.sgn data i) •
              (signTwist U (TwistEnd.val data M.1 p.1.1 i) * data.δ i p.1.2) = 0 := Finset.sum_eq_zero fun i _ ↦ by
            by_cases hd : data.δ i p.1.2 = 0
            · rw [hd, mul_zero, smul_zero]
            · have := hw i p.1.2 hd; have hp := p.2; rw [M.2 p.1.1 i (by omega), map_zero, zero_mul, smul_zero]
          rw [h1, h3, zero_add, sub_zero]) }
    have hvs : ∀ (j i : α) (r : U.A) (a b : α),
        TwistEnd.val data (TwistEnd.single data j i r) a b = if a = j ∧ b = i then data.f j * r * data.f i else 0 :=
      fun _ _ _ _ _ ↦ rfl
    let sGr : (Gr N).M →ₗ[(groundDGA R).Aᵐᵒᵖ] (FMod N).M :=
      { toFun := fun v ↦ ⟨∑ p : { p : α × α // (w p.1 : ℤ) - (w p.2 : ℤ) = N }, TwistEnd.single data p.1.1 p.1.2 (v p).1,
          fun j l hjl ↦ by
            rw [TwistEnd.val_sum]; refine Finset.sum_eq_zero fun p _ ↦ ?_
            rw [hvs, if_neg fun h ↦ by rcases h with ⟨rfl, rfl⟩; have := p.2; omega]⟩
        map_add' := fun v₁ v₂ ↦ Subtype.ext (by
          change ∑ p, TwistEnd.single data p.1.1 p.1.2 (v₁ p + v₂ p).1 =
            (∑ p, TwistEnd.single data p.1.1 p.1.2 (v₁ p).1) + ∑ p, TwistEnd.single data p.1.1 p.1.2 (v₂ p).1
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ TwistEnd.ext data fun a b ↦ by
            rw [TwistEnd.val_add, hvs, hvs, hvs]
            split_ifs
            · change data.f p.1.1 * ((v₁ p).1 + (v₂ p).1) * data.f p.1.2 = _
              rw [mul_add, add_mul]
            · rw [add_zero])
        map_smul' := fun c v ↦ Subtype.ext (by
          let r : R := c.unop
          change ∑ p, TwistEnd.single data p.1.1 p.1.2 (r • v p).1 = r • ∑ p, TwistEnd.single data p.1.1 p.1.2 (v p).1
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ TwistEnd.ext data fun a b ↦ by
            rw [TwistEnd.val_smul, hvs, hvs]
            split_ifs
            · change data.f p.1.1 * (r • (v p).1) * data.f p.1.2 = _
              rw [mul_smul_comm, smul_mul_assoc]
            · rw [smul_zero]) }
    let sF : (FMod N).M →ₗ[(groundDGA R).Aᵐᵒᵖ] (FMod (N - 1)).M :=
      { toFun := fun M ↦ ⟨M.1 - (sGr (proj.toFun M)).1, fun j l hjl ↦ by
          change TwistEnd.val data M.1 j l - TwistEnd.val data
            (∑ p : { p : α × α // (w p.1 : ℤ) - (w p.2 : ℤ) = N }, TwistEnd.single data p.1.1 p.1.2 (TwistEnd.val data M.1 p.1.1 p.1.2)) j l = 0
          rw [TwistEnd.val_sum]
          by_cases hgt : (w j : ℤ) - (w l : ℤ) > N
          · rw [M.2 j l hgt, Finset.sum_eq_zero fun p _ ↦ by
              rw [hvs, if_neg fun h ↦ by rcases h with ⟨rfl, rfl⟩; have := p.2; omega], sub_zero]
          · have heq : (w j : ℤ) - (w l : ℤ) = N := by omega
            let p0 : { p : α × α // (w p.1 : ℤ) - (w p.2 : ℤ) = N } := ⟨(j, l), heq⟩
            rw [Finset.sum_eq_single p0 (fun p _ hp ↦ by
              rw [hvs, if_neg fun h ↦ hp (Subtype.ext (Prod.ext h.1.symm h.2.symm))]) (by simp),
              hvs, if_pos ⟨rfl, rfl⟩]
            change TwistEnd.val data M.1 j l - data.f j * TwistEnd.val data M.1 j l * data.f l = 0
            rw [(M.1.cut j l).1, (M.1.cut j l).2, sub_self]⟩
        map_add' := fun a b ↦ Subtype.ext (by
          change (a.1 + b.1) - (sGr (proj.toFun a + proj.toFun b)).1 = (a.1 - (sGr (proj.toFun a)).1) + (b.1 - (sGr (proj.toFun b)).1)
          rw [sGr.map_add, Submodule.coe_add]; abel)
        map_smul' := fun c a ↦ Subtype.ext (by
          let r : R := c.unop
          change r • a.1 - (sGr (proj.toFun (op (show (groundDGA R).A from r) • a))).1 = r • (a.1 - (sGr (proj.toFun a)).1)
          rw [proj.map_smul, sGr.map_smul]; change r • a.1 - r • _ = _; rw [smul_sub]) }
    have hsGr_g : ∀ n v, v ∈ (Gr N).grading n → sGr v ∈ (FMod N).grading n := fun n v hv ↦ by
      change ∑ p : { p : α × α // (w p.1 : ℤ) - (w p.2 : ℤ) = N }, TwistEnd.single data p.1.1 p.1.2 (v p).1 ∈ B.grading n
      refine Submodule.sum_mem _ fun p _ ↦ by
        have := TwistEnd.single_mem data p.1.1 p.1.2 (hv p)
        rwa [show n + (data.deg p.1.2 - data.deg p.1.1) - data.deg p.1.2 + data.deg p.1.1 = n by ring] at this
    refine kProj_of_rightSplitSES incl proj sF sGr
      (fun n M hM ↦ sub_mem hM (hsGr_g n _ (proj.map_grading n M hM))) hsGr_g
      (fun M ↦ Subtype.ext (by
        change M.1 - ((∑ p : { p : α × α // (w p.1 : ℤ) - (w p.2 : ℤ) = N }, TwistEnd.single data p.1.1 p.1.2 (TwistEnd.val data M.1 p.1.1 p.1.2)) : B.A) = M.1
        rw [Finset.sum_eq_zero fun p _ ↦ by
          rw [M.2 p.1.1 p.1.2 (by have := p.2; omega)]
          exact TwistEnd.ext data fun a b ↦ by
            rw [hvs, mul_zero, zero_mul, ite_self]; rfl, sub_zero]))
      (fun v ↦ funext fun p ↦ Subtype.ext (by
        change TwistEnd.val data (∑ q, TwistEnd.single data q.1.1 q.1.2 (v q).1) p.1.1 p.1.2 = (v p).1
        rw [TwistEnd.val_sum, Finset.sum_eq_single p (fun q _ hqp ↦ by
          rw [hvs, if_neg fun h ↦ hqp (Subtype.ext (Prod.ext h.1.symm h.2.symm))]) (by simp),
          hvs, if_pos ⟨rfl, rfl⟩, (v p).2.1, (v p).2.2]))
      (fun M ↦ Subtype.ext (sub_add_cancel M.1 _)) hprev (hGr_kp N)
  let W : ℕ := Finset.univ.sup w
  have hbot : kProj (groundDGA R) (FMod (-(W : ℤ) - 1)) := by
    intro Y f _
    obtain ⟨g, rfl⟩ : ∃ g, (toHomotopyCategory _).map g = f := Quot.inductionOn f fun g ↦ ⟨g, rfl⟩
    rw [show g = 0 from DifferentialGradedModule.Hom.ext (LinearMap.ext fun M ↦ by
      have hM0 : M = 0 := Subtype.ext (TwistEnd.ext data fun j l ↦ M.2 j l (by
        have hj : w j ≤ W := Finset.le_sup (Finset.mem_univ j)
        have hl : w l ≤ W := Finset.le_sup (Finset.mem_univ l); omega))
      rw [hM0, map_zero]; rfl), Functor.map_zero]
  have hind : ∀ k : ℕ, kProj (groundDGA R) (FMod (-(W : ℤ) - 1 + k)) := fun k ↦ by
    induction k with
    | zero => simpa using hbot
    | succ k ih =>
      have := hstep (-(W : ℤ) - 1 + (k + 1 : ℕ)) (by
        rwa [show -(W : ℤ) - 1 + (k + 1 : ℕ) - 1 = -(W : ℤ) - 1 + k by omega])
      exact this
  let top : FMod (-(W : ℤ) - 1 + (2 * W + 1 : ℕ)) ≅ restrictScalars (baseHom B) (regularModule B) :=
    { hom := { toFun := ⟨⟨fun M ↦ M.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
               map_smul := fun M r ↦ by rw [ede_smul_ground]; exact (op_algebraMap_smul (regularModule B) (show R from r) M.1).symm
               map_grading := fun _ _ h ↦ h, map_d := rfl }
      inv := { toFun := ⟨⟨fun (M : B.A) ↦ ⟨M, fun j l h ↦ by
                  have hj : w j ≤ W := Finset.le_sup (Finset.mem_univ j)
                  have hl : w l ≤ W := Finset.le_sup (Finset.mem_univ l); omega⟩,
                fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
               map_smul := fun (M : B.A) r ↦ Subtype.ext (op_algebraMap_smul (regularModule B) (show R from r) M)
               map_grading := fun _ _ h ↦ h, map_d := rfl } }
  exact kProj_of_iso top (hind (2 * W + 1))

private lemma kProj_restrict_base_iso {A : DifferentialGradedAlgebra.{0, 0} R}
    {M : DifferentialGradedModule.{0, 0, 0} A} (hM : kProj A M)
    (hA : kProj (groundDGA R) (restrictScalars (baseHom A) (regularModule A))) :
    kProj (groundDGA R) (restrictScalars (baseHom A) M) :=
  kProj_restrict (baseHom A) hA hM

/-- `rowMod data` is homotopically projective over `groundDGA R` when `U` is and `data` is strictly weighted. -/
theorem kProj_ground_rowMod {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (w : α → ℕ) (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i)
    (hU : kProj (groundDGA R) (restrictScalars (baseHom U) (regularModule U))) :
    kProj (groundDGA R) (restrictScalars (baseHom (TwistEnd.dga data)) (rowMod data)) := by
  let d' := twistColDataOpp data
  let w' : α → ℕ := fun i ↦ Finset.univ.sup w - w i
  have hw' : ∀ j i, d'.δ j i ≠ 0 → w' j < w' i := twistColDataOpp_weight data w hw
  have h1 : kProj (groundDGA R) (restrictScalars (baseHom (oppAlgebra U)) (TwistCol.module d')) :=
    kProj_restrict (baseHom (oppAlgebra U)) (kProj_ground_opp hU) (TwistCol.leftOrthogonal d' w' hw')
  let e : restrictScalars (baseHom (oppAlgebra U)) (TwistCol.module d') ≅
      restrictScalars (baseHom (TwistEnd.dga data)) (rowMod data) :=
    { hom := { toFun := (rowModToOppIso data).inv.toFun
               map_smul := fun x r ↦ by rw [ede_smul_ground, ede_smul_ground]; exact (rowModToOppIso data).inv.toFun.map_smul _ _
               map_grading := (rowModToOppIso data).inv.map_grading
               map_d := (rowModToOppIso data).inv.map_d }
      inv := { toFun := (rowModToOppIso data).hom.toFun
               map_smul := fun y r ↦ by rw [ede_smul_ground, ede_smul_ground]; exact (rowModToOppIso data).hom.toFun.map_smul _ _
               map_grading := (rowModToOppIso data).hom.map_grading
               map_d := (rowModToOppIso data).hom.map_d }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
        LinearMap.congr_fun (congrArg Hom.toFun (rowModToOppIso data).inv_hom_id) z)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
        LinearMap.congr_fun (congrArg Hom.toFun (rowModToOppIso data).hom_inv_id) z) }
  exact kProj_of_iso e h1

/-- `homDGM B Q (regularModule B)` is homotopically projective over `groundDGA R` when `B` is and
`Q` is compact and K-projective over `B`. -/
theorem kProj_ground_homDGM_of_compact {B : DifferentialGradedAlgebra.{0, 0} R}
    (hB : kProj (groundDGA R) (restrictScalars (baseHom B) (regularModule B)))
    (Q : DifferentialGradedModule.{0, 0, 0} B)
    (hQc : IsCompactObject.{0} ((toDerivedCategory' B).obj Q))
    (hQp : kProj B Q) :
    kProj (groundDGA R) (homDGM B Q (regularModule B)) := by
  obtain ⟨P, hP, iD, rD, hirD⟩ := (isCompactObject_iff_exists_retract_hasFiniteCellFiltration B _).1 hQc
  have hPp := kProj_of_hasFiniteCellFiltration hP
  obtain ⟨i, hi⟩ := exists_lift_of_kProj hQp iD
  obtain ⟨r, hr⟩ := exists_lift_of_kProj hPp rD
  have hir : Homotopic (i ≫ r) (𝟙 Q) := edq_homotopic_of_map_eq
    ((bijective_q_map_of_leftOrthogonal hQp ((toHomotopyCategory B).obj Q)).1 (by
      change (toDerivedCategory' B).map (i ≫ r) = (toDerivedCategory' B).map (𝟙 Q)
      rw [Functor.map_comp, CategoryTheory.Functor.map_id, hi, hr, hirD]))
  have hcell : kProj (groundDGA R) (homDGM B P (regularModule B)) :=
    prop_of_hasFiniteCellFiltration (fun Y ↦ kProj (groundDGA R) (homDGM B Y (regularModule B)))
      (fun Z hZ ↦ by
        intro Y f _
        obtain ⟨g, rfl⟩ : ∃ g, (toHomotopyCategory _).map g = f := Quot.inductionOn f fun g ↦ ⟨g, rfl⟩
        have hz : ∀ x : Z.M, x = 0 := fun x ↦ by
          have := LinearMap.congr_fun (congrArg Hom.toFun (hZ.eq_of_src (𝟙 Z) 0)) x; simpa using this
        rw [show g = 0 from DifferentialGradedModule.Hom.ext (LinearMap.ext fun a ↦ by
          rw [show a = 0 from by induction a using DirectSum.induction_on with
            | zero => rfl | add _ _ h₁ h₂ => simp [h₁, h₂]
            | of n u => rw [show u = 0 from Subtype.ext (LinearMap.ext fun x ↦ by rw [hz x, map_zero]; rfl), map_zero],
            map_zero]; rfl), Functor.map_zero])
      (fun e h ↦ kProj_of_iso (homDGMPrecompIso e.symm) h)
      (fun k ↦ kProj_of_iso (homDGMShiftIso B (regularModule B) (regularModule B) k).symm
        (kProj_shift (kProj_of_iso (homRegIso B (regularModule B)).symm hB) (-k)))
      (fun {K L M} f g hses hK hM ↦ by
        obtain ⟨r0, s0, hrf, hgs, _, htot⟩ := exists_gradedSplit_of_admissible hses
        obtain ⟨rH, hrH_g, hrH_of⟩ := edq_homDGMPrecomp_split (P := regularModule B) r0
        obtain ⟨sH, hsH_g, hsH_of⟩ := edq_homDGMPrecomp_split (P := regularModule B) s0
        let sHL : (homDGM B L (regularModule B)).M →ₗ[(groundDGA R).Aᵐᵒᵖ] (homDGM B M (regularModule B)).M :=
          { toFun := sH, map_add' := sH.map_add, map_smul' := fun c x ↦ sH.map_smul (unop c) x }
        let rHL : (homDGM B K (regularModule B)).M →ₗ[(groundDGA R).Aᵐᵒᵖ] (homDGM B L (regularModule B)).M :=
          { toFun := rH, map_add' := rH.map_add, map_smul' := fun c x ↦ rH.map_smul (unop c) x }
        exact kProj_of_rightSplitSES (homDGMPrecomp g) (homDGMPrecomp f) sHL rHL hsH_g hrH_g
          (fun a ↦ by induction a using DirectSum.induction_on with
            | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
            | of n u => change sH ((homDGMPrecomp g).toFun _) = _; rw [homDGMPrecomp_of, hsH_of]; exact congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ congrArg u.val (hgs x))))
          (fun a ↦ by induction a using DirectSum.induction_on with
            | zero => simp | add a₁ a₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
            | of n u => change (homDGMPrecomp f).toFun (rH _) = _; rw [hrH_of, homDGMPrecomp_of]; exact congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ congrArg u.val (hrf x))))
          (fun a ↦ by induction a using DirectSum.induction_on with
            | zero => simp | add _ _ h₁ h₂ => simp only [map_add]; rw [add_add_add_comm, h₁, h₂]
            | of n u =>
              change (homDGMPrecomp g).toFun (sH _) + rH ((homDGMPrecomp f).toFun _) = _
              rw [hsH_of, homDGMPrecomp_of, homDGMPrecomp_of, hrH_of, ← map_add (DirectSum.of _ n)]
              exact congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ by
                change u.val (s0.toFun (g.toFun x)) + u.val (f.toFun (r0.toFun x)) = u.val x
                rw [← map_add, add_comm, htot]))) hM hK) hP
  exact kProj_of_homotopyRetract (homDGMPrecomp r) (homDGMPrecomp i)
    (by rw [← homDGMPrecomp_comp]; simpa [homDGMPrecomp_id] using homDGMPrecomp_homotopic (P := regularModule B) hir) hcell

end GroundKProj

end IntegralARC.Crossing
