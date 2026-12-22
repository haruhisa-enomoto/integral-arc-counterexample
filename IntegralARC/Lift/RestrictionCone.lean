module

public import StacksFrontier.Algebra.DifferentialGraded.Module.MappingConeTriangle
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestriction

/-! # Restriction of scalars on cones of DG module maps -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule

namespace IntegralARC.Lift

/-- Restricting the cone of a morphism of DG modules gives the cone of the restricted morphism. -/
def restrictScalarsConeIso {R : Type} [CommRing R]
    {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    {K L : DifferentialGradedModule.{0, 0, 0} B} (f : K ⟶ L) :
    restrictScalars φ (coneModule f) ≅ coneModule ((restrictScalarsFunctor φ).map f) where
  hom := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
  inv := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

end IntegralARC.Lift
