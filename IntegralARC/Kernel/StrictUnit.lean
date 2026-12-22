module

public import IntegralARC.Kernel.UnitDensity
public import StacksFrontier.Algebra.DifferentialGraded.Module.CanonicalDeltaFunctorStacksSign

/-! # A strict unit criterion for a column bimodule

To check a map from the regular module it suffices to identify its adjoint
in the homotopy category. The target should be a nonpositive model of
the internal Hom. This gives the necessary bound on the ordinary cone.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory Pretriangulated DifferentialGraded DifferentialGradedModule
  DifferentialGraded.Bimodule IntegralARC.Line

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

variable {R : Type} [CommRing R] {A B : DifferentialGradedAlgebra.{0,0} R}

set_option quotPrecheck false
local notation "QA" => (quasiIsomorphisms' A).Q
local notation "QB" => (quasiIsomorphisms' B).Q

theorem cone_exact_pos (ha : IsNonpositiveDGA A) {Z : DifferentialGradedModule.{0,0,0} A}
    (hz : ∀ n : ℤ, 0 < n → Z.grading n = ⊥) (u : regularModule A ⟶ Z)
    (n : ℤ) (hn : 0 < n) : ExactAtDeg (coneModule u) n := by
  intro x hx _
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  obtain ⟨h₁, h₂⟩ := ((cone u).grading_iff n x).mp hx
  rw [hz n hn, Submodule.mem_bot] at h₁
  change _ ∈ A.grading (n+1) at h₂
  rw [ha _ (by omega), Submodule.mem_bot] at h₂
  rw [map_zero]
  apply (cone u).coordinates.injective
  rw [map_zero]
  exact Prod.ext h₁.symm h₂.symm

variable (P : Bimodule A B)

theorem derived_unit_fac (X : HomotopyCategory A) :
    (adjD P).unit.app ((QA).obj X) ≫
      (rHomD P).map ((derivedTensorFunctorCounit P).app X) =
    (QA).map ((adjK P).unit.app X) ≫
      (derivedHomData A B P.rightModule P.leftAction).comparison.app
        ((tensorHomotopyFunctor P).obj X) := by
  have hleft := Functor.isLeftDerivedFunctor_comp_of_resolutions (quasiIsomorphisms' A)
    (derivedTensorFunctorCounit P) (rHomD P) (exists_resolution_map_bijective A)
  exact (adjK P).derivedη_fac_app (quasiIsomorphisms' A) (derivedTensorFunctorCounit P)
    (show homK P ⋙ (QA) ⟶ (QB) ⋙ rHomD P from
      (derivedHomData A B P.rightModule P.leftAction).comparison) X

theorem derived_adj_fac (X : HomotopyCategory A) (Y : HomotopyCategory B)
    (s : X ⟶ (homK P).obj Y) :
    (adjD P).unit.app ((QA).obj X) ≫ (rHomD P).map ((derivedTensorFunctorCounit P).app X ≫
      (QB).map (((adjK P).homEquiv X Y).symm s)) =
    (QA).map s ≫ (derivedHomData A B P.rightModule P.leftAction).comparison.app Y := by
  let β : homK P ⋙ (QA) ⟶ (QB) ⋙ rHomD P :=
    (derivedHomData A B P.rightModule P.leftAction).comparison
  have h := β.naturality (((adjK P).homEquiv X Y).symm s)
  rw [Functor.comp_map, Functor.comp_map] at h
  rw [Functor.map_comp, ← Category.assoc, derived_unit_fac]
  change ((QA).map ((adjK P).unit.app X) ≫ β.app _) ≫ _ = (QA).map s ≫ β.app Y
  have he := ((adjK P).homEquiv X Y).apply_symm_apply s
  rw [Adjunction.homEquiv_unit] at he
  rw [Category.assoc, ← h, ← Category.assoc, ← Functor.map_comp, he]

local notation "HA" => toHomotopyCategory A

/-- The unit at the regular module, presented as a strict map whose
adjoint is an isomorphism in the homotopy category. -/
theorem strict_unit_quasiIso [IsIso (adjD P).counit]
    (hp : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj P.rightModule))
    (ha : IsNonpositiveDGA A)
    (hdens : ∀ H : DifferentialGradedModule.{0,0,0} A, (∀ n : ℤ, n ≠ 0 → H.grading n = ⊥) →
      ∃ N : derivedCategory' B, Nonempty ((toDerivedCategory' A).obj H ≅ (rHomD P).obj N))
    {Z : DifferentialGradedModule.{0,0,0} A} (hz : ∀ n : ℤ, 0 < n → Z.grading n = ⊥)
    (u : regularModule A ⟶ Z) {Y : HomotopyCategory B}
    (e : (HA).obj Z ≅ (homK P).obj Y)
    (ht : IsIso (((adjK P).homEquiv (regK A) Y).symm ((HA).map u ≫ e.hom))) :
    QuasiIso ((forgetToCochainComplex A).map u) := by
  let β : homK P ⋙ (QA) ≅ (QB) ⋙ rHomD P :=
    DerivedHomData.comparisonNatIso A B P.rightModule P.leftAction
      (derivedHomData A B P.rightModule P.leftAction)
      (fun X ↦ bijective_q_map_of_leftOrthogonal hp X)
  let t := ((adjK P).homEquiv (regK A) Y).symm ((HA).map u ≫ e.hom)
  have : IsIso t := ht
  have : IsIso ((derivedTensorFunctorCounit P).app (regK A)) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal P _
      (leftOrthogonal_acyclic_toHomotopyCategory_regularModule (A := A))
  let l : (derivedTensorFunctor P).obj ((QA).obj (regK A)) ≅ (QB).obj Y :=
    asIso ((derivedTensorFunctorCounit P).app (regK A)) ≪≫ (QB).mapIso (asIso t)
  let e' : (QA).obj ((HA).obj Z) ≅
      (rHomD P).obj ((derivedTensorFunctor P).obj ((QA).obj (regK A))) :=
    (QA).mapIso e ≪≫ β.app Y ≪≫ (rHomD P).mapIso l.symm
  have hu : (QA).map ((HA).map u) ≫ e'.hom = (adjD P).unit.app ((QA).obj (regK A)) := by
    rw [← cancel_mono ((rHomD P).mapIso l).hom]
    have key := derived_adj_fac P (regK A) Y ((HA).map u ≫ e.hom)
    change (adjD P).unit.app _ ≫ ((rHomD P).mapIso l).hom =
      (QA).map ((HA).map u ≫ e.hom) ≫ (β.app Y).hom at key
    rw [key, Functor.map_comp]
    change ((QA).map ((HA).map u) ≫ (QA).map e.hom ≫ (β.app Y).hom ≫
      ((rHomD P).mapIso l).inv) ≫ ((rHomD P).mapIso l).hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hT := (QA).map_distinguished _ (mappingConeTriangle_mem_distTriang u)
  have hu' := isIso_unit_of_density (adjD P) ha hdens ((QA).obj (regK A)) _ hT
    (Iso.refl _) e' (hu.trans (Category.id_comp _).symm) (coneModule u) (Iso.refl _)
    0 (cone_exact_pos ha hz u)
  apply (isIso_q_map_toHomotopyCategory_map_iff _ _).mp
  have hi : IsIso ((QA).map ((HA).map u) ≫ e'.hom) := hu.symm ▸ hu'
  exact IsIso.of_isIso_comp_right _ e'.hom

end IntegralARC.Kernel
