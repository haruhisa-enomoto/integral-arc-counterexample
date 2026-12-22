module

public import IntegralARC.Kernel.GraphBimodule
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorFullyFaithful
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryDevissage
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomCoproducts
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleCompact

/-! # Homological epimorphisms are detected on the regular module

A DG map `φ : B → C` is a homological epimorphism as soon as the counit
`C ⊗ᴸ_B C → C` of extension and restriction is invertible at the regular module `C`. The
objects at which the counit is invertible are closed under direct sums, cones and shifts,
because both functors are exact and preserve direct sums.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

section Counit

variable {C D : Type*} [Category C] [Category D]
  {F : D ⥤ C} {G : C ⥤ D}

/-- The counit at a direct sum is the direct sum of the counits, after the comparison map. -/
theorem sigmaComparison_comp_counit_app (adj : F ⊣ G) {ι : Type*} (K : ι → C)
    [HasCoproductsOfShape ι C] [HasCoproductsOfShape ι D] :
    sigmaComparison (G ⋙ F) K ≫ adj.counit.app (∐ K) =
      Limits.Sigma.map (fun i => adj.counit.app (K i)) := by
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [ι_comp_sigmaComparison_assoc, Limits.Sigma.ι_map]
  exact adj.counit.naturality (Sigma.ι K i)

/-- The counit is invertible at a direct sum of objects at which it is invertible, when the
right adjoint preserves the direct sum. -/
theorem isIso_counit_app_sigma (adj : F ⊣ G) {ι : Type*} (K : ι → C)
    [HasCoproductsOfShape ι C] [HasCoproductsOfShape ι D] [PreservesColimitsOfShape (Discrete ι) G]
    (h : ∀ i, IsIso (adj.counit.app (K i))) : IsIso (adj.counit.app (∐ K)) := by
  have : PreservesColimitsOfShape (Discrete ι) F :=
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape
  have e := sigmaComparison_comp_counit_app adj K
  have : IsIso (sigmaComparison (G ⋙ F) K ≫ adj.counit.app (∐ K)) := by
    rw [e]; infer_instance
  exact IsIso.of_isIso_comp_left (sigmaComparison (G ⋙ F) K) _

variable [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]

/-- The counit, read on a triangle. -/
def counitMapTriangle (adj : F ⊣ G) [F.CommShift ℤ] [G.CommShift ℤ] [adj.CommShift ℤ]
    (Δ : Triangle C) : (G ⋙ F).mapTriangle.obj Δ ⟶ Δ :=
  Triangle.homMk _ _ (adj.counit.app Δ.obj₁) (adj.counit.app Δ.obj₂) (adj.counit.app Δ.obj₃)
    (adj.counit.naturality Δ.mor₁) (adj.counit.naturality Δ.mor₂) (by
      change ((G ⋙ F).map Δ.mor₃ ≫ ((G ⋙ F).commShiftIso (1 : ℤ)).hom.app Δ.obj₁) ≫
          (shiftFunctor C (1 : ℤ)).map (adj.counit.app Δ.obj₁) =
        adj.counit.app Δ.obj₃ ≫ Δ.mor₃
      rw [Category.assoc, Adjunction.commShiftIso_hom_app_counit_app_shift]
      exact adj.counit.naturality Δ.mor₃)

/-- Two out of three for the invertibility of the counit on a distinguished triangle. -/
theorem isIso_counit_app_of_mem_distTriang (adj : F ⊣ G) [F.CommShift ℤ] [G.CommShift ℤ]
    [adj.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated] (Δ : Triangle C)
    (hΔ : Δ ∈ distTriang C) :
    (IsIso (adj.counit.app Δ.obj₁) → IsIso (adj.counit.app Δ.obj₂) →
        IsIso (adj.counit.app Δ.obj₃)) ∧
      (IsIso (adj.counit.app Δ.obj₁) → IsIso (adj.counit.app Δ.obj₃) →
        IsIso (adj.counit.app Δ.obj₂)) ∧
      (IsIso (adj.counit.app Δ.obj₂) → IsIso (adj.counit.app Δ.obj₃) →
        IsIso (adj.counit.app Δ.obj₁)) := by
  have hΔ' : (G ⋙ F).mapTriangle.obj Δ ∈ distTriang C := (G ⋙ F).map_distinguished Δ hΔ
  exact ⟨fun h₁ h₂ => isIso₃_of_isIso₁₂ (counitMapTriangle adj Δ) hΔ' hΔ h₁ h₂,
    fun h₁ h₃ => isIso₂_of_isIso₁₃ (counitMapTriangle adj Δ) hΔ' hΔ h₁ h₃,
    fun h₂ h₃ => isIso₁_of_isIso₂₃ (counitMapTriangle adj Δ) hΔ' hΔ h₂ h₃⟩

omit [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D] in
/-- The counit is invertible at every shift of an object at which it is invertible. -/
theorem isIso_counit_app_shift (adj : F ⊣ G) [F.CommShift ℤ] [G.CommShift ℤ]
    [adj.CommShift ℤ] (Y : C) (h : IsIso (adj.counit.app Y)) (k : ℤ) :
    IsIso (adj.counit.app (Y⟦k⟧)) := by
  rw [← Adjunction.commShiftIso_hom_app_counit_app_shift]
  infer_instance

end Counit

variable {R : Type} [CommRing R] {B C : DifferentialGradedAlgebra.{0, 0} R}

/-- Derived restriction preserves direct sums: it is derived Hom out of the regular bimodule,
whose right module is compact. -/
theorem preservesColimitsOfShape_derivedRestriction (φ : B.Hom C) (I : Type) :
    PreservesColimitsOfShape (Discrete I) (derivedRestriction φ) := by
  have : IsCompactObject.{0} ((derivedTensorFunctor (Bimodule.regular φ)).obj
      ((toHomotopyCategory B ⋙ (quasiIsomorphisms' B).Q).obj (regularModule B))) :=
    isCompactObject_of_iso (derivedTensorRegularIso (Bimodule.regular φ))
      (isCompactObject_q_regularModule C)
  have := preservesColimitsOfShape_discrete_derivedHomFunctor (Bimodule.regular φ) I
  exact preservesColimitsOfShape_of_natIso
    ((derivedTensorFunctor_adj_derivedHomFunctor (Bimodule.regular φ)).rightAdjointUniq
      (derivedTensorFunctor_adj_derivedRestriction φ))

/-- **A homological epimorphism is detected on the regular module.** -/
theorem isHomologicalEpi_of_regular (φ : B.Hom C)
    (h : IsIso ((derivedTensorFunctor_adj_derivedRestriction φ).counit.app
      ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj (regularModule C)))) :
    IsHomologicalEpi φ := by
  let adj := derivedTensorFunctor_adj_derivedRestriction φ
  have key : ∀ X, IsIso (adj.counit.app X) := by
    refine property_of_coproducts_of_two_out_of_three_of_shifts C
      (fun X => IsIso (adj.counit.app X)) (fun {ι} K hK => ?_) (fun Δ hΔ => ?_) (fun k => ?_)
    · have := preservesColimitsOfShape_derivedRestriction φ ι
      exact isIso_counit_app_sigma adj K hK
    · exact isIso_counit_app_of_mem_distTriang adj Δ hΔ
    · exact isIso_counit_app_shift adj _ h k
  exact NatIso.isIso_of_isIso_app _

end IntegralARC.Kernel
