module

public import IntegralARC.Kernel.GraphBimodule
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionComposite
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedEquivalenceQuasiIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleRepresents

/-! # Composites of homological epimorphisms

A DG map is a homological epimorphism when derived restriction along it is fully faithful.
Restriction along a composite is the composite of the restrictions, so composites of homological
epimorphisms are homological epimorphisms. A quasi-isomorphism of DG algebras is a homological
epimorphism, since restriction along it is an equivalence. A retraction of a homological
epimorphism is a homological epimorphism.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory
open DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule

variable {R : Type} [CommRing R] {A B C : DifferentialGradedAlgebra.{0, 0} R}

/-- A DG map is a homological epimorphism exactly when derived restriction along it is fully
faithful. -/
theorem isHomologicalEpi_iff_fullyFaithful (φ : A.Hom B) :
    IsHomologicalEpi φ ↔ (derivedRestriction φ).Full ∧ (derivedRestriction φ).Faithful := by
  constructor
  · intro h
    have : IsIso (derivedTensorFunctor_adj_derivedRestriction φ).counit := h
    let e := (derivedTensorFunctor_adj_derivedRestriction φ).fullyFaithfulROfIsIsoCounit
    exact ⟨e.full, e.faithful⟩
  · rintro ⟨h₁, h₂⟩
    exact (derivedTensorFunctor_adj_derivedRestriction φ).counit_isIso_of_R_fully_faithful

/-- **Composites of homological epimorphisms are homological epimorphisms.** -/
theorem IsHomologicalEpi.comp {φ : A.Hom B} {ψ : B.Hom C} (hφ : IsHomologicalEpi φ)
    (hψ : IsHomologicalEpi ψ) : IsHomologicalEpi (ψ.comp φ) := by
  obtain ⟨hφ₁, hφ₂⟩ := (isHomologicalEpi_iff_fullyFaithful φ).mp hφ
  obtain ⟨hψ₁, hψ₂⟩ := (isHomologicalEpi_iff_fullyFaithful ψ).mp hψ
  have e : (derivedRestriction ψ ⋙ derivedRestriction φ).FullyFaithful :=
    (Functor.FullyFaithful.ofFullyFaithful _).comp (Functor.FullyFaithful.ofFullyFaithful _)
  let e' := e.ofIso (derivedRestrictionComp φ ψ)
  exact (isHomologicalEpi_iff_fullyFaithful _).mpr ⟨e'.full, e'.faithful⟩

/-- **A quasi-isomorphism of DG algebras is a homological epimorphism.** -/
theorem isHomologicalEpi_of_bijective_cohomologyMap (φ : A.Hom B)
    (hφ : ∀ k : ℤ, Function.Bijective (φ.cohomologyMap k)) : IsHomologicalEpi φ := by
  let E := derivedExtensionEquivalence φ hφ
  have h : (derivedRestriction φ).FullyFaithful := E.fullyFaithfulInverse
  exact (isHomologicalEpi_iff_fullyFaithful φ).mpr ⟨h.full, h.faithful⟩

/-- **A retraction of a homological epimorphism is a homological epimorphism.** -/
theorem IsHomologicalEpi.of_comp_eq_idHom {ι : A.Hom B} {r : B.Hom A} (hι : IsHomologicalEpi ι)
    (h : r.comp ι = A.idHom) : IsHomologicalEpi r := by
  obtain ⟨hι₁, hι₂⟩ := (isHomologicalEpi_iff_fullyFaithful ι).mp hι
  let e : derivedRestriction r ⋙ derivedRestriction ι ≅ 𝟭 _ :=
    derivedRestrictionComp ι r ≪≫ eqToIso (by rw [h]) ≪≫ derivedRestrictionIdIso A
  have : (derivedRestriction r ⋙ derivedRestriction ι).Full := Functor.Full.of_iso e.symm
  have : (derivedRestriction r ⋙ derivedRestriction ι).Faithful := Functor.Faithful.of_iso e.symm
  have : (derivedRestriction r).Faithful := Functor.Faithful.of_comp _ (derivedRestriction ι)
  have : (derivedRestriction r).Full := Functor.Full.of_comp_faithful _ (derivedRestriction ι)
  exact (isHomologicalEpi_iff_fullyFaithful r).mpr ⟨inferInstance, inferInstance⟩

end IntegralARC.Kernel
