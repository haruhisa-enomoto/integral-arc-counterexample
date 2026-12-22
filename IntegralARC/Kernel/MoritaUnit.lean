module

public import IntegralARC.Kernel.MatrixQI

/-! # Recovering the derived counit from the matrix comparison

The unit at the regular source suffices when the target regular module
is a summand of the column. The argument works with arbitrary gradings.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

theorem isoAppSummand {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (t : F ⟶ G) {X Y : C} (i : X ⟶ Y) (p : Y ⟶ X) (h : i ≫ p = 𝟙 X)
    (ht : IsIso (t.app Y)) : IsIso (t.app X) := by
  refine ⟨G.map i ≫ inv (t.app Y) ≫ F.map p, ?_, ?_⟩
  · rw [← t.naturality_assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp, h, CategoryTheory.Functor.map_id]
  · rw [Category.assoc, Category.assoc, t.naturality, IsIso.inv_hom_id_assoc,
      ← Functor.map_comp, h, CategoryTheory.Functor.map_id]

variable {k : Type} [CommRing k] {A B : DifferentialGradedAlgebra.{0,0} k}
  (P : Bimodule A B)

set_option quotPrecheck false
local notation "QA" => (quasiIsomorphisms' A).Q
local notation "QB" => (quasiIsomorphisms' B).Q
local notation "HA" => toHomotopyCategory A
local notation "HB" => toHomotopyCategory B

theorem unit_regular_of_strict
    (hp : (acyclic' B).leftOrthogonal ((HB).obj P.rightModule))
    {Z : DifferentialGradedModule.{0,0,0} A}
    (e : Z ≅ (homPresentation P P.rightModule).module)
    (hu : QuasiIso ((forgetToCochainComplex A).map (regularUnit P ≫ e.inv))) :
    IsIso ((adjD P).unit.app ((QA).obj (regK A))) := by
  let X := regK A
  let Y := (HB).obj P.rightModule
  let s : X ⟶ (homK P).obj Y :=
    (HA).map (regularUnit P ≫ e.inv) ≫ (unitDescent P e).hom
  have ht : IsIso (((adjK P).homEquiv X Y).symm s) := by
    dsimp only [s]
    rw [unitDescent_adj]
    exact ((tensorCompFunctor_quotient P).symm.app (regularModule A) ≪≫
      (toHomotopyCategory B).mapIso (tensorRegularIso P).val).isIso_hom
  have hs : IsIso ((QA).map s) := by
    have : IsIso ((QA).map ((HA).map (regularUnit P ≫ e.inv))) :=
      (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr hu
    dsimp only [s]
    rw [Functor.map_comp]
    infer_instance
  have : IsIso (derivedHomData A B P.rightModule P.leftAction).comparison :=
    DerivedHomData.isIso_comparison_of_bijective_q_map A B P.rightModule P.leftAction
      (derivedHomData A B P.rightModule P.leftAction)
      (fun X ↦ bijective_q_map_of_leftOrthogonal hp X)
  have : IsIso ((derivedTensorFunctorCounit P).app X) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal P _
      (leftOrthogonal_acyclic_toHomotopyCategory_regularModule (A := A))
  have h : IsIso ((adjD P).unit.app ((QA).obj X) ≫ (rHomD P).map
      ((derivedTensorFunctorCounit P).app X ≫ (QB).map (((adjK P).homEquiv X Y).symm s))) := by
    rw [derived_adj_fac]
    exact ((asIso ((QA).map s)) ≪≫ (asIso (derivedHomData A B P.rightModule P.leftAction).comparison).app Y).isIso_hom
  exact IsIso.of_isIso_comp_right _ ((rHomD P).map ((derivedTensorFunctorCounit P).app X ≫
    (QB).map (((adjK P).homEquiv X Y).symm s)))

theorem counit_of_unit_regular
    (hc : IsCompactObject.{0} ((toDerivedCategory' B).obj P.rightModule))
    (i : regularModule B ⟶ P.rightModule) (p : P.rightModule ⟶ regularModule B) (hi : i ≫ p = 𝟙 _)
    (hu : IsIso ((adjD P).unit.app ((QA).obj (regK A)))) :
    IsIso (adjD P).counit := by
  let F := derivedTensorFunctor P
  let X := (QA).obj (regK A)
  let e := derivedTensorRegularIso P
  have : IsCompactObject.{0} ((derivedTensorFunctor P).obj
      ((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A))) :=
    isCompactObject_of_iso e hc
  apply isIso_counit_of_regular
  let f := (toDerivedCategory' B).map i ≫ e.inv
  let g := e.hom ≫ (toDerivedCategory' B).map p
  have hf : f ≫ g = 𝟙 _ := by
    dsimp only [f, g]
    erw [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, hi, CategoryTheory.Functor.map_id]
  apply isoAppSummand (adjD P).counit f g hf
  change IsIso ((adjD P).counit.app (F.obj X))
  have h : IsIso (F.map ((adjD P).unit.app X) ≫ (adjD P).counit.app (F.obj X)) := by
    rw [(adjD P).left_triangle_components X]
    exact (Iso.refl _).isIso_hom
  exact IsIso.of_isIso_comp_left (F.map ((adjD P).unit.app X)) _

end IntegralARC.Kernel
