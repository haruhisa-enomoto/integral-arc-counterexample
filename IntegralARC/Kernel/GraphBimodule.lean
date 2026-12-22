module

public import IntegralARC.Line.IntegralCellOrbit
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorAssocIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorBimoduleMap
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorRegularRight
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleRepresents

/-! # The graph bimodule of two homological epimorphisms

For DG maps `φ, ψ : B → C` the graph bimodule `₍φ₎C₍ψ₎` is `C` with the left action through `φ`
and the right action through `ψ`. Tensoring with it is extension along `φ` followed by
restriction along `ψ`. When `φ` and `ψ` are homological epimorphisms (restriction is fully
faithful), tensoring returns `φ^* X` to `ψ^* X` and derived Hom advances `ψ^* X` to `φ^* X`, for
every `C`-module `X`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits
open DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule

variable {R : Type} [CommRing R] {B C : DifferentialGradedAlgebra.{0, 0} R}

/-! ### Restricting the right action of a bimodule

A local copy of the restriction comparison of the Stacks library, built on the local right
unitor of `Lift/FieldFiberConservativity.lean`. -/

section RestrictRight

variable {A S C' : DifferentialGradedAlgebra.{0, 0} R}

/-- Tensoring with an isomorphism of bimodules. -/
def tensorModuleNatIso' {N N' : Bimodule A S} (e : N ≅ N') :
    tensorCompFunctor N ≅ tensorCompFunctor N' where
  hom := tensorModuleNatTrans e.hom
  inv := tensorModuleNatTrans e.inv
  hom_inv_id := by rw [← tensorModuleNatTrans_comp, e.hom_inv_id, tensorModuleNatTrans_id]
  inv_hom_id := by rw [← tensorModuleNatTrans_comp, e.inv_hom_id, tensorModuleNatTrans_id]

/-- `- ⊗_A (N|_ψ) ≅ (- ⊗_A N)|_ψ` on DG modules. -/
def tensorCompFunctorRestrictRightIso' (ψ : C'.Hom S) (N : Bimodule A S) :
    tensorCompFunctor (Bimodule.restrictRight ψ N) ≅
      tensorCompFunctor N ⋙ restrictScalarsFunctor ψ :=
  (tensorModuleNatIso' (Lift.compTensorRegularRightIsoLocal ψ N)).symm ≪≫
    tensorCompFunctorAssocIso N (regularRight ψ) ≪≫
      Functor.isoWhiskerLeft (tensorCompFunctor N) (tensorRegularRightNatIso ψ)

/-- The same comparison on homotopy categories. -/
def tensorHomotopyFunctorRestrictRightIso' (ψ : C'.Hom S) (N : Bimodule A S) :
    tensorHomotopyFunctor (Bimodule.restrictRight ψ N) ≅
      tensorHomotopyFunctor N ⋙ restrictScalarsHomotopyFunctor ψ :=
  CategoryTheory.Quotient.natIsoLift _
    ((tensorCompFunctor_quotient (Bimodule.restrictRight ψ N)).symm ≪≫
      Functor.isoWhiskerRight (tensorCompFunctorRestrictRightIso' ψ N) (toHomotopyCategory C') ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (tensorCompFunctor N)
        (restrictScalarsHomotopyFunctorIso ψ).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (tensorCompFunctor_quotient N)
        (restrictScalarsHomotopyFunctor ψ) ≪≫
      Functor.associator _ _ _)

/-- The two functors being derived agree. -/
def tensorFunctorToDerivedCategoryRestrictRightIso' (ψ : C'.Hom S) (N : Bimodule A S) :
    tensorFunctorToDerivedCategory (Bimodule.restrictRight ψ N) ≅
      tensorFunctorToDerivedCategory N ⋙ derivedRestriction ψ :=
  Functor.isoWhiskerRight (tensorHomotopyFunctorRestrictRightIso' ψ N)
      (quasiIsomorphisms' C').Q ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (tensorHomotopyFunctor N)
      (derivedRestrictionFactorization ψ).symm ≪≫
    (Functor.associator _ _ _).symm

theorem derivedTensorFunctor_comp_derivedRestriction_isLeftDerivedFunctor' (ψ : C'.Hom S)
    (N : Bimodule A S) :
    (derivedTensorFunctor N ⋙ derivedRestriction ψ).IsLeftDerivedFunctor
      ((Functor.associator (quasiIsomorphisms' A).Q (derivedTensorFunctor N)
          (derivedRestriction ψ)).inv ≫
        Functor.whiskerRight (derivedTensorFunctorCounit N) (derivedRestriction ψ))
      (quasiIsomorphisms' A) :=
  LeftDerivedByResolutions.isLeftDerivedFunctor_postcomp_of_resolutions
    (quasiIsomorphisms' A) (acyclic' A).leftOrthogonal
    (exists_quasiIso_leftOrthogonal_acyclic_homotopy A)
    (tensorFunctorToDerivedCategory N)
    (fun s hs hX hY =>
      isIso_tensorFunctorToDerivedCategory_map_of_leftOrthogonal N s hs hX hY)
    (quasiIsomorphisms' A).Q (derivedTensorFunctor N) (derivedTensorFunctorCounit N)
    (derivedRestriction ψ)

/-- `- ⊗ᴸ_A (N|_ψ) ≅ (- ⊗ᴸ_A N)|_ψ`. -/
def derivedTensorFunctorRestrictRightIso' (ψ : C'.Hom S) (N : Bimodule A S) :
    derivedTensorFunctor (Bimodule.restrictRight ψ N) ≅
      derivedTensorFunctor N ⋙ derivedRestriction ψ :=
  have := derivedTensorFunctor_comp_derivedRestriction_isLeftDerivedFunctor' ψ N
  Functor.leftDerivedNatIso (derivedTensorFunctor (Bimodule.restrictRight ψ N))
    (derivedTensorFunctor N ⋙ derivedRestriction ψ)
    (derivedTensorFunctorCounit (Bimodule.restrictRight ψ N))
    ((Functor.associator (quasiIsomorphisms' A).Q (derivedTensorFunctor N)
        (derivedRestriction ψ)).inv ≫
      Functor.whiskerRight (derivedTensorFunctorCounit N) (derivedRestriction ψ))
    (quasiIsomorphisms' A) (tensorFunctorToDerivedCategoryRestrictRightIso' ψ N)

end RestrictRight

/-- A homological epimorphism: derived restriction of scalars is fully faithful, equivalently
the counit of extension and restriction is invertible. -/
def IsHomologicalEpi (φ : B.Hom C) : Prop :=
  IsIso (derivedTensorFunctor_adj_derivedRestriction φ).counit

/-- The graph bimodule `₍φ₎C₍ψ₎`. -/
abbrev graphBimodule (φ ψ : B.Hom C) : Bimodule B B :=
  Bimodule.restrictRight ψ (Bimodule.regular φ)

/-- Tensoring with the graph bimodule is extension along `φ` followed by restriction along
`ψ`. -/
def graphTensorIso (φ ψ : B.Hom C) :
    derivedTensorFunctor (graphBimodule φ ψ) ≅
      derivedTensorFunctor (Bimodule.regular φ) ⋙ derivedRestriction ψ :=
  derivedTensorFunctorRestrictRightIso' ψ (Bimodule.regular φ)

/-- **The returning test.** Tensoring with the graph bimodule sends `φ^* X` to `ψ^* X`. -/
def graphTensorRestrictIso (φ ψ : B.Hom C) (hφ : IsHomologicalEpi φ)
    (X : derivedCategory' C) :
    (derivedTensorFunctor (graphBimodule φ ψ)).obj ((derivedRestriction φ).obj X) ≅
      (derivedRestriction ψ).obj X :=
  haveI : IsIso (derivedTensorFunctor_adj_derivedRestriction φ).counit := hφ
  (graphTensorIso φ ψ).app _ ≪≫
    (derivedRestriction ψ).mapIso
      (asIso ((derivedTensorFunctor_adj_derivedRestriction φ).counit.app X))

/-- Tensoring with the regular bimodule of the identity is the identity functor. -/
def derivedTensorRegularIdIso (C : DifferentialGradedAlgebra.{0, 0} R) :
    derivedTensorFunctor (Bimodule.regular C.idHom) ≅ 𝟭 (derivedCategory' C) :=
  ((derivedTensorFunctor_adj_derivedRestriction C.idHom).ofNatIsoRight
    (derivedRestrictionIdIso (A := C))).leftAdjointUniq Adjunction.id

/-- Restriction along `ψ` as tensoring with the bimodule `₍C₎C₍ψ₎`. -/
abbrev restrictBimodule (ψ : B.Hom C) : Bimodule C B :=
  Bimodule.restrictRight ψ (Bimodule.regular C.idHom)

/-- Restriction along `ψ` is tensoring with `₍C₎C₍ψ₎`. -/
def derivedRestrictionIsoTensor (ψ : B.Hom C) :
    derivedRestriction ψ ≅ derivedTensorFunctor (restrictBimodule ψ) :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (derivedTensorRegularIdIso C).symm (derivedRestriction ψ) ≪≫
    (derivedTensorFunctorRestrictRightIso' ψ (Bimodule.regular C.idHom)).symm

/-- Restriction along `ψ` and its right adjoint, coextension. -/
def restrictionAdjunction (ψ : B.Hom C) :
    derivedRestriction ψ ⊣
      (derivedHomData C B (restrictBimodule ψ).rightModule
        (restrictBimodule ψ).leftAction).functor :=
  (derivedTensorFunctor_adj_derivedHomFunctor (restrictBimodule ψ)).ofNatIsoLeft
    (derivedRestrictionIsoTensor ψ).symm

/-- **The advancing test.** Derived Hom out of the graph bimodule sends `ψ^* X` to `φ^* X`. -/
def graphHomRestrictIso (φ ψ : B.Hom C) (hψ : IsHomologicalEpi ψ)
    (X : derivedCategory' C) :
    (derivedHomData B B (graphBimodule φ ψ).rightModule
        (graphBimodule φ ψ).leftAction).functor.obj ((derivedRestriction ψ).obj X) ≅
      (derivedRestriction φ).obj X := by
  haveI : IsIso (derivedTensorFunctor_adj_derivedRestriction ψ).counit := hψ
  let adjψ := restrictionAdjunction ψ
  let adjComp := (derivedTensorFunctor_adj_derivedRestriction φ).comp adjψ
  let adjGraph := (derivedTensorFunctor_adj_derivedHomFunctor (graphBimodule φ ψ)).ofNatIsoLeft
    (graphTensorIso φ ψ)
  let e := adjGraph.rightAdjointUniq adjComp
  haveI : (derivedRestriction ψ).Full :=
    ((derivedTensorFunctor_adj_derivedRestriction ψ).fullyFaithfulROfIsIsoCounit).full
  haveI : (derivedRestriction ψ).Faithful :=
    ((derivedTensorFunctor_adj_derivedRestriction ψ).fullyFaithfulROfIsIsoCounit).faithful
  exact e.app _ ≪≫ (derivedRestriction φ).mapIso (asIso (adjψ.unit.app X)).symm

end IntegralARC.Kernel
