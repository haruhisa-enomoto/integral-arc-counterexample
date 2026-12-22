module

public import IntegralARC.Kernel.BimoduleResolution
public import IntegralARC.Kernel.ProjectiveComposition
public import IntegralARC.Kernel.RetractTensor
public import IntegralARC.Kernel.HomologicalEpiComp

/-! # Factoring the left action of a column through a DG map -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

variable {k : Type} [CommRing k] {A B C : DifferentialGradedAlgebra.{0,0} k}
  (φ : A.Hom B) (P : Bimodule A C) (P' : Bimodule B C)

theorem lact_regular {n : ℤ} (a : A.grading n) (x : B.A) :
    lact (regular φ) a x = φ.toAlgebraHom a * x := by
  change leftActionTotal A B (regularModule B) (regularBimoduleStructure φ).val a x = _
  rw [leftActionTotal_apply A B (regularModule B) (regularBimoduleStructure φ).val n a]
  induction x using DirectSum.Decomposition.inductionOn B.grading with
  | zero => rw [map_zero, mul_zero]
  | add x y hx hy => rw [map_add, mul_add, hx, hy]
  | @homogeneous m x =>
    rw [totalizeCochain_apply_of_eq B (regularModule B) n m (m+n) rfl _ x]
    exact regularBimoduleStructure_action φ n m a x

variable (i : P'.rightModule ≅ P.rightModule)
  (hi : ∀ a y, i.hom.toFun (lact P' (φ.toAlgebraHom a) y) = lact P a (i.hom.toFun y))

include hi in
theorem colRestrict_pure {n : ℤ} (a : A.grading n) (x : B.A) (y : P'.rightModule.M) :
    ((tensorRegularIso P').val ≪≫ i).hom.toFun
        (lact (compTensor (regular φ) P') a ((tensorPure P' (regularModule B)).toLinearMap x y)) =
      lact P a (((tensorRegularIso P').val ≪≫ i).hom.toFun
        ((tensorPure P' (regularModule B)).toLinearMap x y)) := by
  unfold lact
  erw [compTensor_leftActionTotal_tensorPure (regular φ) P' a x y]
  change i.hom.toFun ((tensorRegularIso P').val.hom.toFun
      ((tensorPure P' (regularModule B)).toLinearMap (lact (regular φ) a x) y)) =
    lact P a (i.hom.toFun ((tensorRegularIso P').val.hom.toFun _))
  erw [lact_regular, (tensorRegularIso P').property, (tensorRegularIso P').property,
    lact_mul, hi]

include hi in
theorem colRestrict_left (a : A.A) :
    ((tensorRegularIso P').val ≪≫ i).hom.toFun ∘ₗ lact (compTensor (regular φ) P') a =
      lact P a ∘ₗ ((tensorRegularIso P').val ≪≫ i).hom.toFun := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp [lact]; erw [LinearMap.comp_zero]; rfl
  | add a a' ha ha' =>
    simp only [lact, map_add, LinearMap.add_comp] at *
    erw [LinearMap.comp_add, ha, ha']; rfl
  | @homogeneous n a =>
    exact tensorObj_linearMap_ext P' (regularModule B) _ _ (colRestrict_pure φ P P' i hi a)

def colRestrictIso : compTensor (regular φ) P' ≅ P :=
  isoOfRightIso A C ((tensorRegularIso P').val ≪≫ i)
    (fun a y ↦ LinearMap.congr_fun (colRestrict_left φ P P' i hi a) y)

def colTensorRestrictIso :
    derivedTensorFunctor P ≅ derivedTensorFunctor (regular φ) ⋙ derivedTensorFunctor P' :=
  tensorIsoStrict (colRestrictIso φ P P' i hi).symm ≪≫
    projectiveCompIso _ _ (leftOrthogonal_acyclic_toHomotopyCategory_regularModule (A := B))

def colHomRestrictIso : rHomD P ≅ rHomD P' ⋙ derivedRestriction φ :=
  ((adjD P).ofNatIsoLeft (colTensorRestrictIso φ P P' i hi)).rightAdjointUniq
    ((derivedTensorFunctor_adj_derivedRestriction φ).comp (adjD P'))

include hi in
theorem colRestrict_counit (hφ : IsHomologicalEpi φ) [IsIso (adjD P).counit] :
    IsIso (adjD P').counit := by
  have := ((isHomologicalEpi_iff_fullyFaithful φ).mp hφ).2
  let t := (adjD P).fullyFaithfulROfIsIsoCounit.ofIso (colHomRestrictIso φ P P' i hi)
  let t' : (rHomD P').FullyFaithful := Functor.FullyFaithful.ofCompFaithful t
  have := t'.full
  have := t'.faithful
  exact (adjD P').counit_isIso_of_R_fully_faithful

include hi in
theorem colRestrict_density (hφ : IsHomologicalEpi φ) (Y : derivedCategory' B)
    (hY : ∃ X, Nonempty ((derivedRestriction φ).obj Y ≅ (rHomD P).obj X)) :
    ∃ X, Nonempty (Y ≅ (rHomD P').obj X) := by
  obtain ⟨X, ⟨e⟩⟩ := hY
  obtain ⟨h₁, h₂⟩ := (isHomologicalEpi_iff_fullyFaithful φ).mp hφ
  exact ⟨X, ⟨(derivedRestriction φ).preimageIso
    (e ≪≫ (colHomRestrictIso φ P P' i hi).app X)⟩⟩

end IntegralARC.Kernel
