/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.PuncturedSquare.SquareMoveSES
public import IntegralARC.PuncturedSquare.SquareSucc
public import IntegralARC.Kernel.StrictUnit
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorLeftPropertyP
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionShift
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomCohomology

/-! # General `TwistRow` presentation and `HomModuleData` derived adjunction helpers

Generalizes `TwistRow.module` from `SuccAdvance.lean` to arbitrary target DG modules `N` (with
nonzero differential `N.d`), and establishes the unified derived adjunction formula relating
strict units into `HomModuleData` presentations to `(adjD P).homEquiv`.

## Main definitions
* `homDataDerivedIso`, `homDataDerivedIso_natural`, `homDataAdjEquiv`: canonical derived-category
  comparison for an arbitrary `HomModuleData` presentation of a right-`K`-projective bimodule `P`,
  together with the induced bijection `Hom(Q (X ⊗_A P), Z) ≃ Hom(Q X, (rHomD P) Z)` for left-`K`-flat
  `P` and its strict unit.
* `regularHomData`, `regularStrictUnit`: `restrictScalars φ N` as a `HomModuleData` for `regular φ`.
* `twistRowMod`, `twistRowMap`, `twistRowHomData`, `twistRowDerivedIso`, `twistRowStrictUnit`:
  row-vector model of `Hom^•_S(TwistEnd.bimodule T φ, N)` for arbitrary `N`.
* `twistRowRestrictIso`, `twistRowPushIso`, `twistRowIdemIso`, `twistRowShiftIso`: functorial
  strict isomorphisms under restriction, pushforward, idempotent cutting, and shifting.
-/

@[expose] public noncomputable section

namespace IntegralARC.PuncturedSquare

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MulOpposite TauCeti TauCeti.PathAlgebra
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.Kernel IntegralARC.ProjectiveLine
open scoped TensorProduct GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

local instance (priority := high) smRowAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) smRowModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

/-! ## Section 1: Unified `HomModuleData` derived adjunction helpers -/

section HomDataHelpers

variable {R : Type} [CommRing R]

/-- Derived tensor isomorphism `Q X ⊗ᴸ_A P ≅ Q (X ⊗_A P)` when `P` preserves quasi-isomorphisms. -/
def derivedTensorObjIsoPlain {A B : DifferentialGradedAlgebra.{0, 0} R}
    (P : Bimodule A B) (hP : TensorPreservesQuasiIso P)
    (X : DifferentialGradedModule.{0, 0, 0} A) :
    (derivedTensorFunctor P).obj ((toD' A).obj X) ≅ (toD' B).obj (tensorObj P X) :=
  (derivedTensorIsoOfPreservesQuasiIso P hP).app ((toHomotopyCategory A).obj X) ≪≫
    ((quasiIsomorphisms' B).Q.mapIso ((tensorCompFunctor_quotient P).app X)).symm

/-- Canonical derived isomorphism `Q H.module ≅ (rHomD P) (Q N)` for any `HomModuleData`
presentation `H` of `Hom^•_B(P, N)` when `P.rightModule` is `K`-projective. -/
def homDataDerivedIso {A B : DifferentialGradedAlgebra.{0, 0} R}
    (P : Bimodule A B) (hP : kProj B P.rightModule)
    (N : DifferentialGradedModule.{0, 0, 0} B)
    (H : HomModuleData A B P.rightModule N P.leftAction) :
    (toD' A).obj H.module ≅ (rHomD P).obj ((toD' B).obj N) :=
  let eCmp : H.module ≅ (homPresentation P N).module :=
    HomModuleData.compare H (homPresentation P N)
  (toD' A).mapIso eCmp ≪≫
    (quasiIsomorphisms' A).Q.mapIso ((homHomotopyDescent P.rightModule P.leftAction).symm.app N) ≪≫
    (DerivedHomData.comparisonNatIso A B P.rightModule P.leftAction
      (derivedHomData A B P.rightModule P.leftAction)
      (fun X ↦ bijective_q_map_of_leftOrthogonal hP X)).app ((toHomotopyCategory B).obj N)

/-- Naturality of `homDataDerivedIso` with respect to a strict morphism `f : N ⟶ N'`. -/
theorem homDataDerivedIso_natural {A B : DifferentialGradedAlgebra.{0, 0} R}
    (P : Bimodule A B) (hP : kProj B P.rightModule)
    {N N' : DifferentialGradedModule.{0, 0, 0} B}
    (H : HomModuleData A B P.rightModule N P.leftAction)
    (H' : HomModuleData A B P.rightModule N' P.leftAction)
    (f : N ⟶ N') (fH : H.module ⟶ H'.module)
    (hcompat : ∀ (q : ℤ) (v : H.module.grading q) {p : ℤ} (x : P.rightModule.grading p),
      (H'.homogeneousEquiv q (fH.gradedMap q v)).val x.1 =
        f.toFun ((H.homogeneousEquiv q v).val x.1)) :
    (toD' A).map fH ≫ (homDataDerivedIso P hP N' H').hom =
      (homDataDerivedIso P hP N H).hom ≫ (rHomD P).map ((toD' B).map f) := by
  let eN := HomModuleData.compare H (homPresentation P N)
  let eN' := HomModuleData.compare H' (homPresentation P N')
  have hstrict : fH ≫ eN'.hom = eN.hom ≫ (homModuleFunctor A B P.rightModule P.leftAction).map f := by
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro z
    induction z using DirectSum.Decomposition.inductionOn H.module.grading with
    | zero => simp
    | add a b ha hb =>
      change (fH ≫ eN'.hom).toFun (a + b) = _
      rw [map_add, map_add, ha, hb]
    | @homogeneous q v =>
      let lhs : (homPresentation P N').module.grading q :=
        ⟨(fH ≫ eN'.hom).toFun v.1, (fH ≫ eN'.hom).map_grading q v.1 v.2⟩
      let rhs : (homPresentation P N').module.grading q :=
        ⟨(eN.hom ≫ (homModuleFunctor A B P.rightModule P.leftAction).map f).toFun v.1,
          (eN.hom ≫ (homModuleFunctor A B P.rightModule P.leftAction).map f).map_grading q v.1 v.2⟩
      suffices lhs = rhs from congrArg Subtype.val this
      apply ((homPresentation P N').homogeneousEquiv q).injective
      apply Subtype.ext; apply LinearMap.ext; intro y
      induction y using DirectSum.Decomposition.inductionOn P.rightModule.grading with
      | zero => rw [map_zero, map_zero]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | @homogeneous p x =>
        have hL : ((homPresentation P N').homogeneousEquiv q lhs).val x.1 =
            (H'.homogeneousEquiv q (fH.gradedMap q v)).val x.1 := by
          have := HomModuleData.compare_homogeneousEquiv H' (homPresentation P N') q (fH.gradedMap q v)
          exact congrArg (fun g ↦ g.val x.1) this
        have hR : ((homPresentation P N').homogeneousEquiv q rhs).val x.1 =
            f.toFun ((H.homogeneousEquiv q v).val x.1) := by
          have h1 := homModuleFunctor_map_homogeneousEquiv_apply A B P.rightModule P.leftAction
            f q (eN.hom.gradedMap q v) x
          have h2 := HomModuleData.compare_homogeneousEquiv H (homPresentation P N) q v
          exact h1.trans (congrArg (fun g ↦ f.toFun (g.val x.1)) h2)
        exact hL.trans ((hcompat q v x).trans hR.symm)
  let hD := homHomotopyDescent P.rightModule P.leftAction
  let hC := DerivedHomData.comparisonNatIso A B P.rightModule P.leftAction
    (derivedHomData A B P.rightModule P.leftAction)
    (fun X ↦ bijective_q_map_of_leftOrthogonal hP X)
  have hQstrict : (toD' A).map fH ≫ (toD' A).map eN'.hom =
      (toD' A).map eN.hom ≫ (toD' A).map ((homModuleFunctor A B P.rightModule P.leftAction).map f) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hstrict]
  have hnat1 := congrArg (quasiIsomorphisms' A).Q.map (hD.inv.naturality f)
  simp only [Functor.comp_map, Functor.map_comp] at hnat1
  have hnat2 := hC.hom.naturality ((toHomotopyCategory B).map f)
  simp only [Functor.comp_map] at hnat2
  dsimp only [homDataDerivedIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc ((toD' A).map fH), hQstrict, Category.assoc ((toD' A).map eN.hom),
    Category.assoc ((toD' A).map eN.hom)]
  apply congrArg ((toD' A).map eN.hom ≫ ·)
  rw [← Category.assoc]
  exact ((congrArg (· ≫ hC.hom.app _) hnat1).trans ((Category.assoc _ _ _).trans
    (congrArg ((quasiIsomorphisms' A).Q.map (hD.inv.app N) ≫ ·) hnat2))).trans
    (Category.assoc _ _ _).symm

/-- Compatibility of the derived tensor-Hom unit with a strict unit `u : X ⟶ HTX.module`. -/
theorem homDataDerivedIso_strictUnit {A B : DifferentialGradedAlgebra.{0, 0} R}
    (P : Bimodule A B) (hP : TensorPreservesQuasiIso P) (hPr : kProj B P.rightModule)
    (X : DifferentialGradedModule.{0, 0, 0} A)
    (HTX : HomModuleData A B P.rightModule (tensorObj P X) P.leftAction)
    (u : X ⟶ HTX.module)
    (hu : ∀ (p : ℤ) (x : X.grading p) (y : P.rightModule.M),
      (HTX.homogeneousEquiv p (u.gradedMap p x)).val y =
        (tensorPure P X).toLinearMap x.1 y) :
    (toD' A).map u ≫ (homDataDerivedIso P hPr (tensorObj P X) HTX).hom =
      (adjD P).unit.app ((toD' A).obj X) ≫
        (rHomD P).map (derivedTensorObjIsoPlain P hP X).hom := by
  let eCmp := HomModuleData.compare HTX (homPresentation P (tensorObj P X))
  have hu_eq : u ≫ eCmp.hom = (tensorCompFunctor_adj_homModuleFunctor P).unit.app X := by
    apply (tensorHomEquiv P X (tensorObj P X)).symm.injective
    apply bimTensor_hom_ext; intro x y
    induction x using DirectSum.Decomposition.inductionOn X.grading with
    | zero =>
      rw [map_zero, LinearMap.zero_apply, map_zero, map_zero]
    | add a b ha hb =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, ha, hb]
    | @homogeneous p x =>
      have hL := tensorHomEquiv_symm_pure P X (u ≫ eCmp.hom) p x y
      have hcmp := HomModuleData.compare_homogeneousEquiv HTX (homPresentation P (tensorObj P X)) p (u.gradedMap p x)
      have hL' : ((tensorHomEquiv P X (tensorObj P X)).symm (u ≫ eCmp.hom)).toFun
          ((tensorPure P X).toLinearMap x.1 y) = (tensorPure P X).toLinearMap x.1 y :=
        hL.trans ((congrArg (fun g ↦ g.val y) hcmp).trans (hu p x y))
      have hR : ((tensorHomEquiv P X (tensorObj P X)).symm
          ((tensorCompFunctor_adj_homModuleFunctor P).unit.app X)) = 𝟙 _ := by
        have h1 : (tensorCompFunctor_adj_homModuleFunctor P).unit.app X =
            (tensorHomEquiv P X (tensorObj P X)) (𝟙 _) := by
          change (tensorCompFunctor_adj_homModuleFunctor P).unit.app X =
            (tensorCompFunctor_adj_homModuleFunctor P).homEquiv X (tensorObj P X) (𝟙 _)
          rw [Adjunction.homEquiv_unit]
          have hid := (homModuleFunctor A B P.rightModule P.leftAction).map_id
            ((tensorCompFunctor P).obj X)
          exact (Category.comp_id _).symm.trans
            (congrArg ((tensorCompFunctor_adj_homModuleFunctor P).unit.app X ≫ ·) hid.symm)
        rw [h1, Equiv.symm_apply_apply]
      have hL'' : ((tensorHomEquiv P X (tensorObj P X)).symm (u ≫ eCmp.hom)).toFun
          ((tensorPure P X).toLinearMap x.1 y) = (tensorPure P X).toLinearMap x.1 y := hL'
      change ((tensorHomEquiv P X (tensorObj P X)).symm (u ≫ eCmp.hom)).toFun
          ((tensorPure P X).toLinearMap x.1 y) =
        ((tensorHomEquiv P X (tensorObj P X)).symm
          ((tensorCompFunctor_adj_homModuleFunctor P).unit.app X)).toFun
          ((tensorPure P X).toLinearMap x.1 y)
      rw [hL'', hR]; rfl
  have hKunit : (adjK P).unit.app ((toHomotopyCategory A).obj X) =
      (toHomotopyCategory A).map (u ≫ eCmp.hom) ≫
        (homHomotopyDescent P.rightModule P.leftAction).inv.app (tensorObj P X) ≫
        (homK P).map ((tensorCompFunctor_quotient P).app X).hom := by
    rw [hu_eq]
    dsimp only [adjK, tensorHomotopyFunctor_adj_homHomotopyCategoryFunctor]
    simp [CategoryTheory.Quotient.adjunctionOfSquares, Category.assoc]; rfl
  have hfac := derived_unit_fac P ((toHomotopyCategory A).obj X)
  let eC := DerivedHomData.comparisonNatIso A B P.rightModule P.leftAction
    (derivedHomData A B P.rightModule P.leftAction)
    (fun Z ↦ bijective_q_map_of_leftOrthogonal hPr Z)
  haveI : IsIso (derivedTensorFunctorCounit P) := isIso_derivedTensorFunctorCounit_of_preservesQuasiIso P hP
  dsimp only [derivedTensorObjIsoPlain, derivedTensorIsoOfPreservesQuasiIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom]
  rw [Functor.map_comp, ← Category.assoc]
  have hfac' : (adjD P).unit.app ((toD' A).obj X) ≫
      (rHomD P).map ((asIso (derivedTensorFunctorCounit P)).app ((toHomotopyCategory A).obj X)).hom =
      (quasiIsomorphisms' A).Q.map ((adjK P).unit.app ((toHomotopyCategory A).obj X)) ≫
        (derivedHomData A B P.rightModule P.leftAction).comparison.app
          ((tensorHomotopyFunctor P).obj ((toHomotopyCategory A).obj X)) := hfac
  rw [hfac', Category.assoc]
  have hcomm : eC.hom.app ((tensorHomotopyFunctor P).obj ((toHomotopyCategory A).obj X)) ≫
      (rHomD P).map ((quasiIsomorphisms' B).Q.mapIso ((tensorCompFunctor_quotient P).app X)).inv =
      (quasiIsomorphisms' A).Q.map ((homK P).map ((tensorCompFunctor_quotient P).app X).inv) ≫ eC.hom.app _ :=
    (eC.hom.naturality ((tensorCompFunctor_quotient P).app X).inv).symm
  rw [show ((derivedHomData A B P.rightModule P.leftAction).comparison.app _) = eC.hom.app _ from rfl,
    hcomm, ← Category.assoc, ← Functor.map_comp, hKunit]
  simp only [homDataDerivedIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc]
  congr 1; congr 1
  have hcanc : (quasiIsomorphisms' A).Q.map ((homK P).map ((tensorCompFunctor_quotient P).app X).hom) ≫
      (quasiIsomorphisms' A).Q.map ((homK P).map ((tensorCompFunctor_quotient P).app X).inv) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  rw [← Category.assoc ((quasiIsomorphisms' A).Q.map ((homK P).map _)), hcanc]
  exact congrArg ((quasiIsomorphisms' A).Q.map
    ((homHomotopyDescent P.rightModule P.leftAction).inv.app (tensorObj P X)) ≫ ·)
    (Category.id_comp (eC.hom.app _)).symm

/-- Bijection `Hom_{D(B)}(Q (X ⊗_A P), Z) ≃ Hom_{D(A)}(Q X, (rHomD P) Z)` computed explicitly via
the strict unit `u : X ⟶ HTX.module`. -/
def homDataAdjEquiv {A B : DifferentialGradedAlgebra.{0, 0} R}
    (P : Bimodule A B) (hP : TensorPreservesQuasiIso P) (hPr : kProj B P.rightModule)
    (X : DifferentialGradedModule.{0, 0, 0} A)
    (HTX : HomModuleData A B P.rightModule (tensorObj P X) P.leftAction)
    (u : X ⟶ HTX.module)
    (hu : ∀ (p : ℤ) (x : X.grading p) (y : P.rightModule.M),
      (HTX.homogeneousEquiv p (u.gradedMap p x)).val y =
        (tensorPure P X).toLinearMap x.1 y)
    (Z : derivedCategory' B) :
    ((toD' B).obj (tensorObj P X) ⟶ Z) ≃ ((toD' A).obj X ⟶ (rHomD P).obj Z) :=
  let eT := derivedTensorObjIsoPlain P hP X
  let eH := homDataDerivedIso P hPr (tensorObj P X) HTX
  { toFun := fun f ↦ (toD' A).map u ≫ eH.hom ≫ (rHomD P).map f
    invFun := fun g ↦ eT.inv ≫ ((adjD P).homEquiv ((toD' A).obj X) Z).symm g
    left_inv := fun f ↦ by
      dsimp only [eT, eH]
      rw [← Category.assoc, homDataDerivedIso_strictUnit P hP hPr X HTX u hu,
        Category.assoc, ← Functor.map_comp]
      change eT.inv ≫ ((adjD P).homEquiv _ _).symm ((adjD P).homEquiv _ _ (eT.hom ≫ f)) = f
      rw [Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]
    right_inv := fun g ↦ by
      dsimp only [eT, eH]
      rw [← Category.assoc, homDataDerivedIso_strictUnit P hP hPr X HTX u hu,
        Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc]
      change (adjD P).homEquiv _ _ (((adjD P).homEquiv _ _).symm g) = g
      rw [Equiv.apply_symm_apply] }

lemma homDataAdjEquiv_apply {A B : DifferentialGradedAlgebra.{0, 0} R}
    (P : Bimodule A B) (hP : TensorPreservesQuasiIso P) (hPr : kProj B P.rightModule)
    (X : DifferentialGradedModule.{0, 0, 0} A)
    (HTX : HomModuleData A B P.rightModule (tensorObj P X) P.leftAction)
    (u : X ⟶ HTX.module) (hu) (Z : derivedCategory' B)
    (f : (toD' B).obj (tensorObj P X) ⟶ Z) :
    homDataAdjEquiv P hP hPr X HTX u hu Z f =
      (toD' A).map u ≫ (homDataDerivedIso P hPr (tensorObj P X) HTX).hom ≫ (rHomD P).map f :=
  rfl

/-- `restrictScalars φ N` presents `Hom^•_B(regular φ, N)`. -/
def regularHomData {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (N : DifferentialGradedModule.{0, 0, 0} B) :
    HomModuleData A B (regular φ).rightModule N (regular φ).leftAction :=
  let toB : (regular φ).rightModule.M → B.A := fun b ↦ b
  let toN : (restrictScalars φ N).M → N.M := fun z ↦ z
  letI := N.rmodule
  { module := restrictScalars φ N
    homogeneousEquiv := fun p ↦
      { toFun := fun z ↦
          ⟨{ toFun := fun b ↦ op (toB b) • toN z.1
             map_add' := fun b₁ b₂ ↦ by
               change op (toB b₁ + toB b₂) • toN z.1 = _
               rw [MulOpposite.op_add, add_smul]
             map_smul' := fun r b ↦ by
               change op (r • toB b) • toN z.1 = _
               rw [MulOpposite.op_smul, smul_assoc]; rfl },
           fun q b hb ↦ by
             have hm := N.smul_mem p q (toN z.1) (toB b) z.2 hb
             rwa [add_comm] at hm,
           fun s b ↦ by
             change op (toB b * s) • toN z.1 = op s • (op (toB b) • toN z.1)
             rw [op_mul, mul_smul]⟩
        invFun := fun f ↦
          ⟨f.val (1 : B.A), by
            have hm := f.property.1 0 (1 : B.A) (SetLike.one_mem_graded B.grading)
            rwa [zero_add] at hm⟩
        map_add' := fun z₁ z₂ ↦ Subtype.ext (LinearMap.ext fun b ↦ smul_add _ _ _)
        map_smul' := fun r z ↦ Subtype.ext (LinearMap.ext fun b ↦ rmod_smul_comm_R N _ r _)
        left_inv := fun z ↦ Subtype.ext (by
          change op (1 : B.A) • toN z.1 = toN z.1; rw [op_one, one_smul])
        right_inv := fun f ↦ Subtype.ext (LinearMap.ext fun b ↦ by
          change op (toB b) • f.val (1 : B.A) = f.val b
          rw [← f.property.2 (toB b) (1 : B.A)]
          exact congrArg f.val (one_mul (toB b))) }
    map_d := fun p z ↦ Subtype.ext (LinearMap.ext fun b ↦ by
      rw [homogeneousMapDifferential_val]
      let b' : B.A := toB b
      change op b' • N.d (toN z.1) = N.d (op b' • toN z.1) - gradedSign R p • (op (B.d b') • toN z.1)
      rw [← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul]
      induction b' using DirectSum.Decomposition.inductionOn B.grading with
      | zero => rw [map_zero, MulOpposite.op_zero, zero_smul, zero_smul, map_zero, smul_zero, sub_zero]
      | add u v hu hv =>
        rw [map_add, MulOpposite.op_add, add_smul, add_smul, map_add,
          MulOpposite.op_add, add_smul, smul_add, hu, hv]; abel
      | @homogeneous q b =>
        have hl := N.leibniz p q (toN z.1) b.1 z.2 b.2
        rw [hl, add_sub_cancel_right])
    map_smul := fun p m q z a b ↦ by
      have hact : ((show B.grading (q + m) from ((regular φ).leftAction.val.action m a).v q (q + m) rfl b) : B.A) =
          φ.toAlgebraHom a.1 * toB b.1 :=
        regularBimoduleStructure_action φ m q a b
      change op (toB b.1) • (op (φ.toAlgebraHom a.1) • toN z.1) =
        op ((show B.grading (q + m) from ((regular φ).leftAction.val.action m a).v q (q + m) rfl b) : B.A) • toN z.1
      rw [hact, op_mul, mul_smul] }

/-- Strict unit `X ⟶ restrictScalars φ (tensorObj (regular φ) X)` sending `x ↦ x ⊗ 1`. -/
def regularStrictUnit {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (X : DifferentialGradedModule.{0, 0, 0} A) :
    X ⟶ restrictScalars φ (tensorObj (regular φ) X) where
  toFun := (tensorPure (regular φ) X).toLinearMap.flip (1 : B.A)
  map_smul x a := by
    have h1 := tensorPure_balance_regular φ X x a (1 : B.A)
    rw [mul_one] at h1
    have h2 : (tensorPure (regular φ) X).toLinearMap x (1 * φ.toAlgebraHom a) =
        (tensorObj (regular φ) X).rmodule.smul (op (φ.toAlgebraHom a))
          ((tensorPure (regular φ) X).toLinearMap x (1 : B.A)) :=
      (tensorPure (regular φ) X).map_right x (1 : B.A) (φ.toAlgebraHom a)
    rw [one_mul] at h2
    exact h1.trans h2
  map_grading n x hx := by
    have hm := (tensorPure (regular φ) X).map_grading n 0 ⟨x, hx⟩
      ⟨(1 : B.A), SetLike.one_mem_graded B.grading⟩
    rwa [add_zero] at hm
  map_d := LinearMap.ext fun x ↦ by
    let oneB : (regular φ).rightModule.M := (1 : B.A)
    induction x using DirectSum.Decomposition.inductionOn X.grading with
    | zero => simp [map_zero]
    | add a b ha hb =>
      change (tensorPure (regular φ) X).toLinearMap (X.d (a + b)) oneB =
        (tensorObj (regular φ) X).d ((tensorPure (regular φ) X).toLinearMap (a + b) oneB)
      rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add]
      exact congrArg₂ (· + ·) ha hb
    | @homogeneous p x =>
      have hd := (tensorPure (regular φ) X).map_d p x oneB
      have hd1 : (regular φ).rightModule.d oneB = 0 := DGA.d_one B
      rw [hd1, map_zero, smul_zero, add_zero] at hd
      exact hd.symm

lemma regularStrictUnit_spec {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (X : DifferentialGradedModule.{0, 0, 0} A) (p : ℤ) (x : X.grading p) (y : B.A) :
    ((regularHomData φ (tensorObj (regular φ) X)).homogeneousEquiv p
      ((regularStrictUnit φ X).gradedMap p x :
        (regularHomData φ (tensorObj (regular φ) X)).module.grading p)).val y =
      (tensorPure (regular φ) X).toLinearMap x.1 y := by
  let oneB : B.A := 1
  letI := (tensorObj (regular φ) X).rmodule
  have h := (tensorPure (regular φ) X).map_right x.1 (oneB : (regular φ).rightModule.M) y
  change op y • (tensorPure (regular φ) X).toLinearMap x.1 oneB = _
  rw [← h]; congr 1; exact one_mul y

end HomDataHelpers

/-! ## Section 2: General `TwistRow` module (arbitrary `N.d`) -/

section TwistRowGen

variable {R : Type} [CommRing R] {S : DifferentialGradedAlgebra.{0, 0} R}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (T : TwistCol.Data S ι) (N : DifferentialGradedModule.{0, 0, 0} S)

private lemma sgn_sq_r (n : ℤ) : (n.negOnePow : ℤ) * (n.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- Differential on degree-`p` rows for an arbitrary target `N`:
`(d x) i = N.d (x i) - (-1)^p • ∑ j, op (T.δ j i) • x j`. -/
def twistRowDGr (p : ℤ) : TwistRow.gr T N p →ₗ[R] TwistRow.sub T N where
  toFun x :=
    ⟨fun i ↦ N.d ((x.1 : ι → N.M) i) -
        (p.negOnePow : ℤ) • ∑ j, N.rmodule.smul (op (T.δ j i)) ((x.1 : ι → N.M) j),
     fun i ↦ by
      letI := N.rmodule
      have hf1 : op (T.f i) • N.d ((x.1 : ι → N.M) i) = N.d ((x.1 : ι → N.M) i) := by
        have hl := N.leibniz (p + T.deg i) 0 ((x.1 : ι → N.M) i) (T.f i) (x.2 i) (T.f_mem i)
        rw [T.f_d i, x.1.2 i, MulOpposite.op_zero, zero_smul, smul_zero, add_zero] at hl
        exact hl.symm
      change op (T.f i) • (N.d ((x.1 : ι → N.M) i) -
          (p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • (x.1 : ι → N.M) j) =
        N.d ((x.1 : ι → N.M) i) - (p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • (x.1 : ι → N.M) j
      rw [smul_sub, hf1, smul_comm (op (T.f i)) (p.negOnePow : ℤ), Finset.smul_sum]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_smul, ← op_mul, T.δ_right]⟩
  map_add' x y := Subtype.ext (funext fun i ↦ by
    letI := N.rmodule
    change N.d ((x.1 : ι → N.M) i + (y.1 : ι → N.M) i) -
        (p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • ((x.1 : ι → N.M) j + (y.1 : ι → N.M) j) =
      (N.d ((x.1 : ι → N.M) i) - (p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • (x.1 : ι → N.M) j) +
      (N.d ((y.1 : ι → N.M) i) - (p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • (y.1 : ι → N.M) j)
    simp only [map_add, smul_add, Finset.sum_add_distrib]; abel)
  map_smul' c x := Subtype.ext (funext fun i ↦ by
    letI := N.rmodule
    change N.d (c • (x.1 : ι → N.M) i) -
        (p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • (c • (x.1 : ι → N.M) j) =
      c • (N.d ((x.1 : ι → N.M) i) - (p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • (x.1 : ι → N.M) j)
    rw [map_smul, smul_sub]
    congr 1
    calc (p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • (c • (x.1 : ι → N.M) j)
        = (p.negOnePow : ℤ) • ∑ j, c • (op (T.δ j i) • (x.1 : ι → N.M) j) := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ rmod_smul_comm_R N _ c _
      _ = c • (p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • (x.1 : ι → N.M) j := by
          rw [← Finset.smul_sum, smul_comm])

/-- Total differential on `TwistRow.sub T N`. -/
def twistRowDLin : TwistRow.sub T N →ₗ[R] TwistRow.sub T N :=
  letI := (TwistRow.isInternal_gr T N).chooseDecomposition
  (DirectSum.toModule R ℤ (TwistRow.sub T N) (twistRowDGr T N)).comp
    (DirectSum.decomposeLinearEquiv (TwistRow.gr T N)).toLinearMap

lemma twistRowDLin_of_mem {p : ℤ} {x : TwistRow.sub T N} (hx : x ∈ TwistRow.gr T N p) (i : ι) :
    (twistRowDLin T N x : ι → N.M) i =
      N.d ((x : ι → N.M) i) -
        (p.negOnePow : ℤ) • ∑ j, N.rmodule.smul (op (T.δ j i)) ((x : ι → N.M) j) := by
  letI := (TwistRow.isInternal_gr T N).chooseDecomposition
  have h : twistRowDLin T N x = twistRowDGr T N p ⟨x, hx⟩ := by
    change DirectSum.toModule R ℤ (TwistRow.sub T N) (twistRowDGr T N)
        (DirectSum.decompose (TwistRow.gr T N) x) = _
    rw [DirectSum.decompose_of_mem (TwistRow.gr T N) hx]
    exact DirectSum.toModule_lof R p _
  rw [h]; rfl

lemma twistRowDLin_mem (p : ℤ) (x : TwistRow.sub T N) (hx : x ∈ TwistRow.gr T N p) :
    twistRowDLin T N x ∈ TwistRow.gr T N (p + 1) := fun i ↦ by
  rw [twistRowDLin_of_mem T N hx]
  refine Submodule.sub_mem _ ?_ (zsmul_mem (Submodule.sum_mem _ fun j _ ↦ ?_) _)
  · have hm := N.d_mem _ _ (hx i)
    exact (show p + T.deg i + 1 = p + 1 + T.deg i by ring) ▸ hm
  · have hm := N.smul_mem _ _ _ _ (hx j) (T.δ_mem j i)
    exact (show p + T.deg j + (T.deg i - T.deg j + 1) = p + 1 + T.deg i by ring) ▸ hm

lemma twistRowDLin_dLin_of_mem {p : ℤ} {x : TwistRow.sub T N} (hx : x ∈ TwistRow.gr T N p) :
    twistRowDLin T N (twistRowDLin T N x) = 0 := by
  letI := N.rmodule
  apply Subtype.ext; funext l
  rw [twistRowDLin_of_mem T N (twistRowDLin_mem T N p x hx)]
  simp only [twistRowDLin_of_mem T N hx]
  have hdd : N.d (N.d ((x : ι → N.M) l)) = 0 := LinearMap.congr_fun N.d_comp_d _
  rw [map_sub, hdd, zero_sub, map_zsmul, map_sum, Int.negOnePow_succ, Units.val_neg,
    neg_smul, sub_neg_eq_add]
  have hleib : ∀ j : ι, N.d (op (T.δ j l) • (x : ι → N.M) j) =
      op (T.δ j l) • N.d ((x : ι → N.M) j) +
        ((p + T.deg j).negOnePow : ℤ) • (op (S.d (T.δ j l)) • (x : ι → N.M) j) := fun j ↦
    N.leibniz (p + T.deg j) (T.deg l - T.deg j + 1) ((x : ι → N.M) j) (T.δ j l) (hx j) (T.δ_mem j l)
  change -((p.negOnePow : ℤ) • ∑ j, N.d (op (T.δ j l) • (x : ι → N.M) j)) +
      (p.negOnePow : ℤ) • ∑ i, op (T.δ i l) • (N.d ((x : ι → N.M) i) -
        (p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • (x : ι → N.M) j) = 0
  simp only [hleib, Finset.sum_add_distrib, smul_add, smul_sub, Finset.sum_sub_distrib]
  have hcancel : ∀ (a b c : N.M), -(a + b) + (a - c) = -(b + c) := fun _ _ _ ↦ by abel
  rw [hcancel, neg_eq_zero]
  have hmc_sum : (∑ j, op (TwistCol.sgn T j • S.d (T.δ j l) + ∑ i, T.δ j i * T.δ i l) •
      (x : ι → N.M) j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [add_comm, T.mc j l, MulOpposite.op_zero, zero_smul]
  rw [← hmc_sum]
  simp only [MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, Int.negOnePow_add, Units.val_mul, ← mul_assoc, sgn_sq_r, one_mul,
      MulOpposite.op_smul, smul_assoc]
  · rw [Finset.smul_sum]
    calc ∑ i, (p.negOnePow : ℤ) • op (T.δ i l) • (p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • (x : ι → N.M) j
        = ∑ i, ∑ j, op (T.δ j i * T.δ i l) • (x : ι → N.M) j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_comm (op (T.δ i l)) (p.negOnePow : ℤ), smul_smul, sgn_sq_r, one_zsmul,
            Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_smul, ← op_mul]
      _ = ∑ j, ∑ i, op (T.δ j i * T.δ i l) • (x : ι → N.M) j := Finset.sum_comm
      _ = ∑ j, op (∑ i, T.δ j i * T.δ i l) • (x : ι → N.M) j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Finset.op_sum, Finset.sum_smul]

/-- Right DG `B`-module of twisted rows into an arbitrary right DG `S`-module `N`. -/
def twistRowMod {B : DifferentialGradedAlgebra.{0, 0} R} (φ : B.Hom (TwistEnd.dga T)) :
    DifferentialGradedModule.{0, 0, 0} B :=
  letI := TwistRow.actModule T N φ
  haveI : IsScalarTower R B.Aᵐᵒᵖ (TwistRow.sub T N) := ⟨fun c b x ↦ Subtype.ext (funext fun i ↦ by
      letI := N.rmodule
      change ∑ j, op (TwistEnd.val T (φ.toAlgebraHom (c • b.unop)) j i) • (x : ι → N.M) j =
        c • ∑ j, op (TwistEnd.val T (φ.toAlgebraHom b.unop) j i) • (x : ι → N.M) j
      rw [map_smul, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show TwistEnd.val T (c • φ.toAlgebraHom b.unop) j i =
          c • TwistEnd.val T (φ.toAlgebraHom b.unop) j i from rfl,
        MulOpposite.op_smul, smul_assoc])⟩
  letI := (TwistRow.isInternal_gr T N).chooseDecomposition
  { M := TwistRow.sub T N
    grading := TwistRow.gr T N
    smul_mem := fun p m x b hx hb i ↦ Submodule.sum_mem _ fun j _ ↦ by
      have hm := N.smul_mem (p + T.deg j) (m + T.deg i - T.deg j) ((x : ι → N.M) j)
        (TwistEnd.val T (φ.toAlgebraHom b) j i) (hx j) (φ.map_grading m b hb j i)
      exact (show p + T.deg j + (m + T.deg i - T.deg j) = p + m + T.deg i by ring) ▸ hm
    d := twistRowDLin T N
    d_comp_d := LinearMap.ext fun x ↦ by
      induction x using DirectSum.Decomposition.inductionOn (TwistRow.gr T N) with
      | zero => simp
      | add a b ha hb =>
        change twistRowDLin T N (twistRowDLin T N (a + b)) = 0
        have ha' : twistRowDLin T N (twistRowDLin T N a) = 0 := ha
        have hb' : twistRowDLin T N (twistRowDLin T N b) = 0 := hb
        rw [map_add, map_add, ha', hb', add_zero]
      | homogeneous x => exact twistRowDLin_dLin_of_mem T N x.2
    d_mem := twistRowDLin_mem T N
    leibniz := fun p m x b hx hb ↦ by
      letI := N.rmodule
      apply Subtype.ext; funext l
      have hxb : (TwistRow.actModule T N φ).smul (op b) x ∈ TwistRow.gr T N (p + m) :=
        fun i ↦ Submodule.sum_mem _ fun j _ ↦ by
          have hm := N.smul_mem (p + T.deg j) (m + T.deg i - T.deg j) ((x : ι → N.M) j)
            (TwistEnd.val T (φ.toAlgebraHom b) j i) (hx j) (φ.map_grading m b hb j i)
          exact (show p + T.deg j + (m + T.deg i - T.deg j) = p + m + T.deg i by ring) ▸ hm
      have hxb' : op b • x ∈ TwistRow.gr T N (p + m) := hxb
      rw [twistRowDLin_of_mem T N hxb']
      have hdφ : ∀ j l, TwistEnd.val T (φ.toAlgebraHom (B.d b)) j l =
          ∑ i, T.δ j i * TwistEnd.val T (φ.toAlgebraHom b) i l +
            TwistCol.sgn T j • S.d (TwistEnd.val T (φ.toAlgebraHom b) j l) -
            (m.negOnePow : ℤ) • ∑ i, TwistEnd.val T (φ.toAlgebraHom b) j i * T.δ i l := fun j l ↦ by
        rw [show φ.toAlgebraHom (B.d b) = TwistEnd.dLin T (φ.toAlgebraHom b) from φ.map_d b]
        exact TwistEnd.val_dLin_homog T (φ.map_grading m b hb) j l
      have hleibN : ∀ j, N.d (op (TwistEnd.val T (φ.toAlgebraHom b) j l) • (x : ι → N.M) j) =
          op (TwistEnd.val T (φ.toAlgebraHom b) j l) • N.d ((x : ι → N.M) j) +
            ((p + T.deg j).negOnePow : ℤ) •
              (op (S.d (TwistEnd.val T (φ.toAlgebraHom b) j l)) • (x : ι → N.M) j) := fun j ↦
        N.leibniz (p + T.deg j) (m + T.deg l - T.deg j) ((x : ι → N.M) j)
          (TwistEnd.val T (φ.toAlgebraHom b) j l) (hx j) (φ.map_grading m b hb j l)
      change N.d (∑ j, op (TwistEnd.val T (φ.toAlgebraHom b) j l) • (x : ι → N.M) j) -
          ((p + m).negOnePow : ℤ) • ∑ i, op (T.δ i l) • ∑ j,
            op (TwistEnd.val T (φ.toAlgebraHom b) j i) • (x : ι → N.M) j =
        (∑ i, op (TwistEnd.val T (φ.toAlgebraHom b) i l) • (twistRowDLin T N x : ι → N.M) i) +
        (p.negOnePow : ℤ) • ∑ j, op (TwistEnd.val T (φ.toAlgebraHom (B.d b)) j l) • (x : ι → N.M) j
      simp only [map_sum, hleibN, twistRowDLin_of_mem T N hx, hdφ,
        MulOpposite.op_sub, sub_smul, MulOpposite.op_add, add_smul,
        MulOpposite.op_smul, Finset.op_sum, Finset.sum_smul, MulOpposite.op_mul, mul_smul,
        smul_assoc, Finset.smul_sum, smul_add, smul_sub, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      have h1 : (∑ x_1, ∑ x_2, ((p + m).negOnePow : ℤ) • op (T.δ x_1 l) •
            op (TwistEnd.val T (φ.toAlgebraHom b) x_2 x_1) • (x : ι → N.M) x_2) =
          ∑ x_1, ∑ x_2, (p.negOnePow : ℤ) • (m.negOnePow : ℤ) • op (T.δ x_2 l) •
            op (TwistEnd.val T (φ.toAlgebraHom b) x_1 x_2) • (x : ι → N.M) x_1 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Int.negOnePow_add, Units.val_mul, mul_smul]
      have h2 : (∑ i, ∑ j, op (TwistEnd.val T (φ.toAlgebraHom b) i l) •
            (p.negOnePow : ℤ) • N.rmodule.smul (op (T.δ j i)) ((x : ι → N.M) j)) =
          ∑ j, ∑ i, (p.negOnePow : ℤ) • op (TwistEnd.val T (φ.toAlgebraHom b) i l) •
            op (T.δ j i) • (x : ι → N.M) j := by
        refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          smul_comm (op (TwistEnd.val T (φ.toAlgebraHom b) i l)) (p.negOnePow : ℤ) _).trans
            Finset.sum_comm
      have h3 : (∑ j, ((p + T.deg j).negOnePow : ℤ) •
            op (S.d (TwistEnd.val T (φ.toAlgebraHom b) j l)) • (x : ι → N.M) j) =
          ∑ j, (p.negOnePow : ℤ) • TwistCol.sgn T j •
            op (S.d (TwistEnd.val T (φ.toAlgebraHom b) j l)) • (x : ι → N.M) j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Int.negOnePow_add, Units.val_mul, mul_smul]
      rw [h1, h2, h3]; abel }

/-- Entry accessor for `twistRowMod`. -/
abbrev twistRowEnt {T : TwistCol.Data S ι} {N : DifferentialGradedModule.{0, 0, 0} S}
    {B : DifferentialGradedAlgebra.{0, 0} R} {φ : B.Hom (TwistEnd.dga T)}
    (x : (twistRowMod T N φ).M) : ι → N.M :=
  (show TwistRow.sub T N from x).1

/-- Constructor for `twistRowMod`. -/
abbrev twistRowMk {T : TwistCol.Data S ι} {N : DifferentialGradedModule.{0, 0, 0} S}
    {B : DifferentialGradedAlgebra.{0, 0} R} {φ : B.Hom (TwistEnd.dga T)}
    (v : ι → N.M) (hv : ∀ i, N.rmodule.smul (op (T.f i)) (v i) = v i) :
    (twistRowMod T N φ).M :=
  ⟨v, hv⟩

lemma twistRowExt {T : TwistCol.Data S ι} {N : DifferentialGradedModule.{0, 0, 0} S}
    {B : DifferentialGradedAlgebra.{0, 0} R} {φ : B.Hom (TwistEnd.dga T)}
    {x y : (twistRowMod T N φ).M} (h : ∀ i, twistRowEnt x i = twistRowEnt y i) : x = y :=
  Subtype.ext (funext h)

lemma twistRow_smul_ent {T : TwistCol.Data S ι} {N : DifferentialGradedModule.{0, 0, 0} S}
    {B : DifferentialGradedAlgebra.{0, 0} R} (φ : B.Hom (TwistEnd.dga T))
    (b : B.A) (x : (twistRowMod T N φ).M) (i : ι) :
    twistRowEnt ((twistRowMod T N φ).rmodule.smul (op b) x) i =
      ∑ j, N.rmodule.smul (op (TwistEnd.val T (φ.toAlgebraHom b) j i)) (twistRowEnt x j) :=
  rfl

/-- Functoriality of `twistRowMod` in the target `N`. -/
def twistRowMap {B : DifferentialGradedAlgebra.{0, 0} R} (φ : B.Hom (TwistEnd.dga T))
    {N N' : DifferentialGradedModule.{0, 0, 0} S} (f : N ⟶ N') :
    twistRowMod T N φ ⟶ twistRowMod T N' φ where
  toFun :=
    { toFun := fun x ↦ twistRowMk (fun i ↦ f.toFun (twistRowEnt x i)) fun i ↦
        (f.map_smul (twistRowEnt x i) (T.f i)).symm.trans (congrArg f.toFun ((show TwistRow.sub T N from x).2 i))
      map_add' := fun _ _ ↦ twistRowExt fun _ ↦ map_add f.toFun _ _
      map_smul' := fun r _ ↦ twistRowExt fun _ ↦ map_smul f.toFun r _ }
  map_smul x b := twistRowExt fun i ↦ by
    change f.toFun (∑ j, N.rmodule.smul (op (TwistEnd.val T (φ.toAlgebraHom b) j i)) (twistRowEnt x j)) =
      ∑ j, N'.rmodule.smul (op (TwistEnd.val T (φ.toAlgebraHom b) j i)) (f.toFun (twistRowEnt x j))
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ f.map_smul _ _
  map_grading p x hx i := f.map_grading (p + T.deg i) _ (hx i)
  map_d := LinearMap.ext fun x ↦ by
    induction x using DirectSum.Decomposition.inductionOn (twistRowMod T N φ).grading with
    | zero =>
      simp only [LinearMap.comp_apply, map_zero, LinearMap.coe_mk, AddHom.coe_mk]
    | add a b ha hb =>
      let fm (z : (twistRowMod T N φ).M) : (twistRowMod T N' φ).M :=
        twistRowMk (fun j ↦ f.toFun (twistRowEnt z j)) (fun j ↦
          (f.map_smul (twistRowEnt z j) (T.f j)).symm.trans (congrArg f.toFun ((show TwistRow.sub T N from z).2 j)))
      apply twistRowExt; intro i
      have ha' : f.toFun (twistRowEnt ((twistRowMod T N φ).d a) i) = twistRowEnt ((twistRowMod T N' φ).d (fm a)) i :=
        congrArg (fun z ↦ twistRowEnt z i) ha
      have hb' : f.toFun (twistRowEnt ((twistRowMod T N φ).d b) i) = twistRowEnt ((twistRowMod T N' φ).d (fm b)) i :=
        congrArg (fun z ↦ twistRowEnt z i) hb
      have hfm_add : fm (a + b) = fm a + fm b := twistRowExt fun j ↦ map_add f.toFun _ _
      change f.toFun (twistRowEnt ((twistRowMod T N φ).d (a + b)) i) = twistRowEnt ((twistRowMod T N' φ).d (fm (a + b))) i
      rw [map_add (twistRowMod T N φ).d, hfm_add, map_add (twistRowMod T N' φ).d]
      exact (map_add f.toFun _ _).trans (congrArg₂ (· + ·) ha' hb')
    | @homogeneous p x =>
      have hfx : (⟨fun i ↦ f.toFun (twistRowEnt x.1 i), fun i ↦
          (f.map_smul (twistRowEnt x.1 i) (T.f i)).symm.trans
            (congrArg f.toFun ((show TwistRow.sub T N from x.1).2 i))⟩ : TwistRow.sub T N') ∈ TwistRow.gr T N' p :=
        fun i ↦ f.map_grading _ _ (x.2 i)
      apply twistRowExt; intro i
      change f.toFun ((twistRowDLin T N x.1 : ι → N.M) i) = (twistRowDLin T N' _ : ι → N'.M) i
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [twistRowDLin_of_mem T N x.2 i, twistRowDLin_of_mem T N' hfx i, map_sub,
        show f.toFun (N.d (twistRowEnt x.1 i)) = N'.d (f.toFun (twistRowEnt x.1 i)) from
          LinearMap.congr_fun f.map_d _, map_zsmul, map_sum]
      exact congrArg (fun z ↦ N'.d (f.toFun (twistRowEnt x.1 i)) - (p.negOnePow : ℤ) • z)
        (Finset.sum_congr rfl fun j _ ↦ f.map_smul (twistRowEnt x.1 j) (T.δ j i))

lemma twistRowMap_id {B : DifferentialGradedAlgebra.{0, 0} R} (φ : B.Hom (TwistEnd.dga T)) :
    twistRowMap T φ (𝟙 N) = 𝟙 (twistRowMod T N φ) :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ twistRowExt fun _ ↦ rfl)

lemma twistRowMap_comp {B : DifferentialGradedAlgebra.{0, 0} R} (φ : B.Hom (TwistEnd.dga T))
    {N₁ N₂ N₃ : DifferentialGradedModule.{0, 0, 0} S} (f : N₁ ⟶ N₂) (g : N₂ ⟶ N₃) :
    twistRowMap T φ (f ≫ g) = twistRowMap T φ f ≫ twistRowMap T φ g :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ twistRowExt fun _ ↦ rfl)

/-- `twistRowMap` preserves degreewise exactness of short exact sequences. -/
theorem twistRowMap_exact {B : DifferentialGradedAlgebra.{0, 0} R} (φ : B.Hom (TwistEnd.dga T))
    {K L M : DifferentialGradedModule.{0, 0, 0} S}
    {f : K ⟶ L} {g : L ⟶ M}
    (hf : Function.Injective f.toFun)
    (hg : ∀ (n : ℤ) (m : M.M), m ∈ M.grading n → ∃ l ∈ L.grading n, g.toFun l = m)
    (he : ∀ (n : ℤ) (l : L.M), l ∈ L.grading n → g.toFun l = 0 → ∃ k ∈ K.grading n, f.toFun k = l) :
    Function.Injective (twistRowMap T φ f).toFun ∧
    (∀ (n : ℤ) (m : (twistRowMod T M φ).M), m ∈ (twistRowMod T M φ).grading n →
      ∃ l ∈ (twistRowMod T L φ).grading n, (twistRowMap T φ g).toFun l = m) ∧
    (∀ (n : ℤ) (l : (twistRowMod T L φ).M), l ∈ (twistRowMod T L φ).grading n →
      (twistRowMap T φ g).toFun l = 0 →
      ∃ k ∈ (twistRowMod T K φ).grading n, (twistRowMap T φ f).toFun k = l) := by
  refine ⟨fun x y hxy ↦ twistRowExt fun i ↦ hf (congrArg (fun z ↦ twistRowEnt z i) hxy), ?_, ?_⟩
  · intro n m hm
    choose l hl hgl using fun i ↦ hg (n + T.deg i) (twistRowEnt m i) (hm i)
    refine ⟨twistRowMk (fun i ↦ L.rmodule.smul (op (T.f i)) (l i)) (fun i ↦ by
        letI := L.rmodule; change op (T.f i) • (op (T.f i) • l i) = _
        rw [← mul_smul, ← op_mul, T.f_idem]; rfl),
      fun i ↦ by
        have := L.smul_mem _ 0 (l i) (T.f i) (hl i) (T.f_mem i)
        rwa [add_zero] at this,
      twistRowExt fun i ↦
        (g.map_smul (l i) (T.f i)).trans ((congrArg (M.rmodule.smul (op (T.f i))) (hgl i)).trans
          ((show TwistRow.sub T M from m).2 i))⟩
  · intro n l hl hgl
    choose k hk hfk using fun i ↦ he (n + T.deg i) (twistRowEnt l i) (hl i)
      (congrArg (fun z ↦ twistRowEnt z i) hgl)
    refine ⟨twistRowMk k (fun i ↦ hf (by
        have h := f.map_smul (k i) (T.f i)
        exact h.trans ((congrArg (L.rmodule.smul (op (T.f i))) (hfk i)).trans
          (((show TwistRow.sub T L from l).2 i).trans (hfk i).symm)))),
      hk, twistRowExt fun i ↦ hfk i⟩

/-- `twistRowMod T N φ` presents `Hom^•_S(TwistEnd.bimodule T φ, N)`. -/
def twistRowHomData {B : DifferentialGradedAlgebra.{0, 0} R} (φ : B.Hom (TwistEnd.dga T)) :
    HomModuleData B S (TwistEnd.bimodule T φ).rightModule N (TwistEnd.bimodule T φ).leftAction where
  module := twistRowMod T N φ
  homogeneousEquiv p :=
    { toFun := fun x ↦
        ⟨{ toFun := fun y ↦ ∑ i, N.rmodule.smul (op (TwistCol.ent T y i)) (twistRowEnt x.1 i)
           map_add' := fun a b ↦ by
             letI := N.rmodule
             change ∑ i, op (TwistCol.ent T a i + TwistCol.ent T b i) • twistRowEnt x.1 i = _
             simp only [MulOpposite.op_add, add_smul, Finset.sum_add_distrib]; rfl
           map_smul' := fun c a ↦ by
             letI := N.rmodule
             change ∑ i, op (c • TwistCol.ent T a i) • twistRowEnt x.1 i = _
             simp only [MulOpposite.op_smul, smul_assoc, Finset.smul_sum]; rfl },
         fun q y hy ↦ Submodule.sum_mem _ fun i _ ↦ by
           have hm := N.smul_mem (p + T.deg i) (q - T.deg i) (twistRowEnt x.1 i)
             (TwistCol.ent T y i) (x.2 i) (hy i)
           exact (show p + T.deg i + (q - T.deg i) = q + p by ring) ▸ hm,
         fun s y ↦ by
           letI := N.rmodule
           change ∑ i, op (TwistCol.ent T (op s • y) i) • twistRowEnt x.1 i =
             op s • ∑ i, op (TwistCol.ent T y i) • twistRowEnt x.1 i
           rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
           rw [TwistCol.ent_smul, MulOpposite.op_mul, mul_smul]⟩
      invFun := fun f ↦
        ⟨twistRowMk (fun i ↦ f.val (TwistCol.gen T i)) (fun i ↦ by
          have h := f.property.2 (T.f i) (TwistCol.gen T i)
          exact h.symm.trans (congrArg f.val ((TwistCol.basis T).gen_f i))),
         fun i ↦ by
           have hm := f.property.1 (T.deg i) _ ((TwistCol.basis T).gen_mem i)
           rwa [add_comm] at hm⟩
      map_add' := fun a b ↦ Subtype.ext (LinearMap.ext fun y ↦ by
        letI := N.rmodule
        change ∑ i, op (TwistCol.ent T y i) • (twistRowEnt a.1 i + twistRowEnt b.1 i) = _
        simp only [smul_add, Finset.sum_add_distrib]; rfl)
      map_smul' := fun c a ↦ Subtype.ext (LinearMap.ext fun y ↦ by
        letI := N.rmodule
        change ∑ i : ι, op (TwistCol.ent T y i) • (c • twistRowEnt a.1 i) =
          c • ∑ i : ι, op (TwistCol.ent T y i) • twistRowEnt a.1 i
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ rmod_smul_comm_R N _ c _)
      left_inv := fun x ↦ Subtype.ext (twistRowExt fun i ↦ by
        letI := N.rmodule
        change ∑ j, op (TwistCol.ent T (TwistCol.gen T i) j) • twistRowEnt x.1 j = _
        rw [TwistCol.ent_gen, Finset.sum_eq_single i
          (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, MulOpposite.op_zero, zero_smul]) (by simp),
          Pi.single_eq_same, (show TwistRow.sub T N from x.1).2 i])
      right_inv := fun f ↦ Subtype.ext (LinearMap.ext fun y ↦ by
        conv_rhs => rw [← (TwistCol.basis T).expand y]
        change ∑ i, N.rmodule.smul (op (TwistCol.ent T y i)) (f.val (TwistCol.gen T i)) =
          f.val (∑ i, (TwistCol.module T).rmodule.smul (op (TwistCol.ent T y i)) (TwistCol.gen T i))
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (f.property.2 _ _).symm) }
  map_d p x := by
    letI := N.rmodule
    apply Subtype.ext; apply LinearMap.ext; intro y
    conv_lhs => rw [← (TwistCol.basis T).expand y]
    conv_rhs => rw [← (TwistCol.basis T).expand y]
    let g1 := homogeneousMapDifferential S (M := N) (L := (TwistEnd.bimodule T φ).rightModule) (n := p)
    rw [map_sum, map_sum]
    have hlinL : ∀ i, ∀ r : S.A,
        (∑ j, op (TwistCol.ent T (op r • TwistCol.gen T i) j) • (twistRowDLin T N x.1 : ι → N.M) j) =
          op r • (twistRowDLin T N x.1 : ι → N.M) i := fun i r ↦ by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_of_ne hj, zero_mul, MulOpposite.op_zero, zero_smul]) (by simp),
        TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_same, MulOpposite.op_mul, mul_smul,
        (twistRowDLin T N x.1).2 i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ∑ j, op (TwistCol.ent T (op (TwistCol.ent T y i) • TwistCol.gen T i) j) •
        (twistRowDLin T N x.1 : ι → N.M) j = (g1 _).val (op (TwistCol.ent T y i) • TwistCol.gen T i)
    rw [hlinL, (g1 _).property.2]; congr 1
    rw [twistRowDLin_of_mem T N x.2, homogeneousMapDifferential_val]
    simp only [g1, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul]
    congr 1
    · change N.d (twistRowEnt x.1 i) = N.d (∑ j, op (TwistCol.ent T (TwistCol.gen T i) j) • twistRowEnt x.1 j)
      congr 1
      rw [TwistCol.ent_gen]
      refine Eq.symm ((Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [Pi.single_eq_of_ne hj, MulOpposite.op_zero, zero_smul]) (by simp)).trans ?_)
      rw [Pi.single_eq_same]; exact (show TwistRow.sub T N from x.1).2 i
    · congr 1
      change ∑ j, op (T.δ j i) • twistRowEnt x.1 j =
        ∑ l, op (TwistCol.ent T ((TwistCol.module T).d (TwistCol.gen T i)) l) • twistRowEnt x.1 l
      rw [TwistCol.d_gen, TwistCol.ent_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_apply, Finset.sum_eq_single j
        (fun l _ hl ↦ by rw [TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_of_ne hl.symm, zero_mul]) (by simp),
        TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_same, T.δ_left]
  map_smul p m q x a y := by
    letI := N.rmodule
    have hact : (((TwistEnd.bimodule T φ).leftAction.val.action m a).v q (q + m) (by omega) y :
        (TwistEnd.bimodule T φ).rightModule.grading (q + m)).1 =
        TwistEnd.mulVec T (φ.toAlgebraHom a.1) y.1 := by
      dsimp only [TwistEnd.bimodule]; erw [bimoduleOfAction_action]; rfl
    rw [hact]
    change ∑ i, op (TwistCol.ent T y.1 i) • (∑ j, op (TwistEnd.val T (φ.toAlgebraHom a.1) j i) •
        twistRowEnt x.1 j) =
      ∑ j, op (∑ i, TwistEnd.val T (φ.toAlgebraHom a.1) j i * TwistCol.ent T y.1 i) •
        twistRowEnt x.1 j
    simp only [Finset.smul_sum, Finset.op_sum, Finset.sum_smul, MulOpposite.op_mul, mul_smul]
    exact Finset.sum_comm

/-- Canonical derived isomorphism `Q (twistRowMod T N φ) ≅ (rHomD (TwistEnd.bimodule T φ)) (Q N)`
when `T` is strictly weighted. -/
def twistRowDerivedIso {B : DifferentialGradedAlgebra.{0, 0} R}
    (w : ι → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i) (φ : B.Hom (TwistEnd.dga T)) :
    (toD' B).obj (twistRowMod T N φ) ≅ (rHomD (TwistEnd.bimodule T φ)).obj ((toD' S).obj N) :=
  homDataDerivedIso (TwistEnd.bimodule T φ) (TwistCol.leftOrthogonal T w hw) N (twistRowHomData T N φ)

theorem twistRowDerivedIso_natural {B : DifferentialGradedAlgebra.{0, 0} R}
    (w : ι → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i) (φ : B.Hom (TwistEnd.dga T))
    {N₁ N₂ : DifferentialGradedModule.{0, 0, 0} S} (f : N₁ ⟶ N₂) :
    (toD' B).map (twistRowMap T φ f) ≫ (twistRowDerivedIso T N₂ w hw φ).hom =
      (twistRowDerivedIso T N₁ w hw φ).hom ≫ (rHomD (TwistEnd.bimodule T φ)).map ((toD' S).map f) :=
  homDataDerivedIso_natural (TwistEnd.bimodule T φ) (TwistCol.leftOrthogonal T w hw)
    (twistRowHomData T N₁ φ) (twistRowHomData T N₂ φ) f (twistRowMap T φ f)
    (fun _ v _ x ↦ by
      change ∑ i, N₂.rmodule.smul (op (TwistCol.ent T x.1 i)) (f.toFun (twistRowEnt v.1 i)) =
        f.toFun (∑ i, N₁.rmodule.smul (op (TwistCol.ent T x.1 i)) (twistRowEnt v.1 i))
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (f.map_smul _ _).symm)

/-- Strict unit `X ⟶ twistRowMod T (tensorObj (TwistEnd.bimodule T φ) X) φ` sending
`x ↦ (i ↦ x ⊗ gen i)`. -/
def twistRowStrictUnit {B : DifferentialGradedAlgebra.{0, 0} R} (φ : B.Hom (TwistEnd.dga T))
    (X : DifferentialGradedModule.{0, 0, 0} B) :
    X ⟶ twistRowMod T (tensorObj (TwistEnd.bimodule T φ) X) φ := by
  let P := TwistEnd.bimodule T φ
  let p := (tensorPure P X).toLinearMap
  refine
    { toFun :=
        { toFun := fun x ↦ twistRowMk (fun i ↦ p x (TwistCol.gen T i)) fun i ↦ by
            have h := (tensorPure P X).map_right x (TwistCol.gen T i) (T.f i)
            exact h.symm.trans (congrArg (p x) ((TwistCol.basis T).gen_f i))
          map_add' := fun a b ↦ twistRowExt fun i ↦ by
            change p (a + b) (TwistCol.gen T i) = p a (TwistCol.gen T i) + p b (TwistCol.gen T i)
            rw [map_add, LinearMap.add_apply]
          map_smul' := fun r a ↦ twistRowExt fun i ↦ by
            change p (r • a) (TwistCol.gen T i) = r • p a (TwistCol.gen T i)
            rw [map_smul, LinearMap.smul_apply] }
      map_grading := fun q x hx i ↦ by
        exact (tensorPure P X).map_grading q (T.deg i) ⟨x, hx⟩
          ⟨TwistCol.gen T i, (TwistCol.basis T).gen_mem i⟩
      map_smul := fun x b ↦ by
        induction x using DirectSum.Decomposition.inductionOn X.grading with
        | zero =>
          apply twistRowExt; intro i
          letI := X.rmodule; letI := (tensorObj P X).rmodule
          change p (op b • 0) _ = ∑ j, op _ • p 0 _
          simp [map_zero]
        | add a₁ a₂ h₁ h₂ =>
          apply twistRowExt; intro i
          letI := X.rmodule; letI := (tensorObj P X).rmodule
          change p (op b • (a₁ + a₂)) _ = ∑ j, op _ • p (a₁ + a₂) _
          simp only [smul_add, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) (congrArg (fun z ↦ twistRowEnt z i) h₁)
            (congrArg (fun z ↦ twistRowEnt z i) h₂)
        | @homogeneous q x =>
          induction b using DirectSum.Decomposition.inductionOn B.grading with
          | zero =>
            apply twistRowExt; intro i
            letI := X.rmodule; letI := (tensorObj P X).rmodule
            change p (op (0 : B.A) • x.1) _ = ∑ j, op (TwistEnd.val T (φ.toAlgebraHom 0) j i) • p x.1 _
            rw [MulOpposite.op_zero, zero_smul, map_zero, LinearMap.zero_apply, map_zero]
            exact (Finset.sum_eq_zero fun j _ ↦ by
              rw [show TwistEnd.val T (0 : TwistEnd.Mat T) j i = 0 from rfl, MulOpposite.op_zero, zero_smul]).symm
          | add b₁ b₂ h₁ h₂ =>
            apply twistRowExt; intro i
            letI := X.rmodule; letI := (tensorObj P X).rmodule
            change p (op (b₁ + b₂) • x.1) _ = ∑ j, op (TwistEnd.val T (φ.toAlgebraHom (b₁ + b₂)) j i) • p x.1 _
            have h1' : p (op b₁ • x.1) (TwistCol.gen T i) =
                ∑ j, op (TwistEnd.val T (φ.toAlgebraHom b₁) j i) • p x.1 (TwistCol.gen T j) :=
              congrArg (fun z ↦ twistRowEnt z i) h₁
            have h2' : p (op b₂ • x.1) (TwistCol.gen T i) =
                ∑ j, op (TwistEnd.val T (φ.toAlgebraHom b₂) j i) • p x.1 (TwistCol.gen T j) :=
              congrArg (fun z ↦ twistRowEnt z i) h₂
            rw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, h1', h2']
            change (∑ j, op _ • p x.1 _) + (∑ j, op _ • p x.1 _) = _
            rw [← Finset.sum_add_distrib, map_add]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show TwistEnd.val T (φ.toAlgebraHom b₁ + φ.toAlgebraHom b₂) j i =
                TwistEnd.val T (φ.toAlgebraHom b₁) j i + TwistEnd.val T (φ.toAlgebraHom b₂) j i from rfl,
              MulOpposite.op_add, add_smul]
          | @homogeneous m b =>
            apply twistRowExt; intro i
            have hbal := (tensorPure P X).balance q (T.deg i) m x
              ⟨TwistCol.gen T i, (TwistCol.basis T).gen_mem i⟩ b
            refine hbal.trans ?_
            have hact : ((show P.rightModule.grading (T.deg i + m) from
                (P.leftAction.val.action m b).v (T.deg i) (T.deg i + m) rfl
                  ⟨TwistCol.gen T i, (TwistCol.basis T).gen_mem i⟩) : P.rightModule.M) =
                TwistEnd.mulVec T (φ.toAlgebraHom b.1) (TwistCol.gen T i) := by
              dsimp only [P, TwistEnd.bimodule]; erw [bimoduleOfAction_action]; rfl
            have hexp : TwistEnd.mulVec T (φ.toAlgebraHom b.1) (TwistCol.gen T i) =
                ∑ j, (TwistCol.module T).rmodule.smul
                  (op (TwistEnd.val T (φ.toAlgebraHom b.1) j i)) (TwistCol.gen T j) := by
              refine ((TwistCol.basis T).expand (TwistEnd.mulVec T (φ.toAlgebraHom b.1) (TwistCol.gen T i))).symm.trans ?_
              exact Finset.sum_congr rfl fun j _ ↦
                congrArg (fun s : S.A ↦ (TwistCol.module T).rmodule.smul (op s) (TwistCol.gen T j))
                  (TwistEnd.mulVec_gen T (φ.toAlgebraHom b.1) j i)
            rw [hact, hexp, map_sum]
            exact Finset.sum_congr rfl fun j _ ↦ (tensorPure P X).map_right x.1 (TwistCol.gen T j) _
      map_d := LinearMap.ext fun x ↦ by
        induction x using DirectSum.Decomposition.inductionOn X.grading with
        | zero => simp [map_zero]
        | add a b ha hb =>
          let u (z : X.M) : (twistRowMod T (tensorObj P X) φ).M :=
            twistRowMk (fun j ↦ p z (TwistCol.gen T j)) (fun j ↦
              ((tensorPure P X).map_right z (TwistCol.gen T j) (T.f j)).symm.trans
                (congrArg (p z) ((TwistCol.basis T).gen_f j)))
          apply twistRowExt; intro i
          have ha' : p (X.d a) (TwistCol.gen T i) = twistRowEnt ((twistRowMod T (tensorObj P X) φ).d (u a)) i :=
            congrArg (fun z ↦ twistRowEnt z i) ha
          have hb' : p (X.d b) (TwistCol.gen T i) = twistRowEnt ((twistRowMod T (tensorObj P X) φ).d (u b)) i :=
            congrArg (fun z ↦ twistRowEnt z i) hb
          have hu_add : u (a + b) = u a + u b := twistRowExt fun j ↦ by
            change p (a + b) (TwistCol.gen T j) = p a (TwistCol.gen T j) + p b (TwistCol.gen T j)
            rw [map_add, LinearMap.add_apply]
          change p (X.d (a + b)) (TwistCol.gen T i) =
            twistRowEnt ((twistRowMod T (tensorObj P X) φ).d (u (a + b))) i
          rw [map_add, map_add, LinearMap.add_apply, hu_add, map_add, ha', hb']; rfl
        | @homogeneous q x =>
          have hxm : (⟨fun j ↦ p x.1 (TwistCol.gen T j), fun j ↦
              ((tensorPure P X).map_right x.1 (TwistCol.gen T j) (T.f j)).symm.trans
                (congrArg (p x.1) ((TwistCol.basis T).gen_f j))⟩ : TwistRow.sub T (tensorObj P X)) ∈
              TwistRow.gr T (tensorObj P X) q :=
            fun j ↦ (tensorPure P X).map_grading q (T.deg j) x
              ⟨TwistCol.gen T j, (TwistCol.basis T).gen_mem j⟩
          apply twistRowExt; intro i
          change p (X.d x.1) (TwistCol.gen T i) = (twistRowDLin T (tensorObj P X) _ : ι → (tensorObj P X).M) i
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [twistRowDLin_of_mem T (tensorObj P X) hxm i]
          have hpd := (tensorPure P X).map_d q x (TwistCol.gen T i)
          change p (X.d x.1) (TwistCol.gen T i) =
            (tensorObj P X).d (p x.1 (TwistCol.gen T i)) -
              (q.negOnePow : ℤ) • ∑ j, (tensorObj P X).rmodule.smul (op (T.δ j i)) (p x.1 (TwistCol.gen T j))
          rw [hpd, show P.rightModule.d (TwistCol.gen T i) = (TwistCol.module T).d (TwistCol.gen T i) from rfl,
            TwistCol.d_gen, map_sum]
          have hsum : ∑ j, (tensorObj P X).rmodule.smul (op (T.δ j i)) (p x.1 (TwistCol.gen T j)) =
              ∑ j, p x.1 ((TwistCol.module T).rmodule.smul (op (T.δ j i)) (TwistCol.gen T j)) :=
            Finset.sum_congr rfl fun j _ ↦ ((tensorPure P X).map_right x.1 _ _).symm
          rw [hsum]
          exact (add_sub_cancel_right (p (X.d x.1) (TwistCol.gen T i))
            ((q.negOnePow : ℤ) • ∑ j, p x.1 ((TwistCol.module T).rmodule.smul (op (T.δ j i)) (TwistCol.gen T j)))).symm }

lemma twistRowStrictUnit_spec {B : DifferentialGradedAlgebra.{0, 0} R} (φ : B.Hom (TwistEnd.dga T))
    (X : DifferentialGradedModule.{0, 0, 0} B) (p : ℤ) (x : X.grading p) (y : (TwistCol.module T).M) :
    ((twistRowHomData T (tensorObj (TwistEnd.bimodule T φ) X) φ).homogeneousEquiv p
      ((twistRowStrictUnit T φ X).gradedMap p x)).val y =
      (tensorPure (TwistEnd.bimodule T φ) X).toLinearMap x.1 y := by
  conv_rhs => rw [← (TwistCol.basis T).expand y]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    ((tensorPure (TwistEnd.bimodule T φ) X).map_right x.1 (TwistCol.gen T i) _).symm

/-- Restricting `twistRowMod T N φ` along `ψ : B' → B` is strictly isomorphic to
`twistRowMod T N (φ.comp ψ)`. -/
def twistRowRestrictIso {B B' : DifferentialGradedAlgebra.{0, 0} R}
    (φ : B.Hom (TwistEnd.dga T)) (ψ : B'.Hom B) :
    restrictScalars ψ (twistRowMod T N φ) ≅ twistRowMod T N (φ.comp ψ) where
  hom := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
  inv := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Pushing `T` along `χ : S → S'` makes `twistRowMod (push χ T) N' (pushHom χ T ∘ φ)` strictly
isomorphic to `twistRowMod T (restrictScalars χ N') φ`. -/
def twistRowPushIso {S' B : DifferentialGradedAlgebra.{0, 0} R}
    (χ : S.Hom S') (φ : B.Hom (TwistEnd.dga T))
    (N' : DifferentialGradedModule.{0, 0, 0} S') :
    twistRowMod (TwistCol.push χ T) N' ((TwistEnd.pushHom χ T).comp φ) ≅
      twistRowMod T (restrictScalars χ N') φ where
  hom :=
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ h ↦ h
      map_d := LinearMap.ext fun x ↦ by
        induction x using DirectSum.Decomposition.inductionOn (twistRowMod (TwistCol.push χ T) N' ((TwistEnd.pushHom χ T).comp φ)).grading with
        | zero => simp
        | add a b ha hb =>
          change twistRowDLin (TwistCol.push χ T) N' (a + b) = twistRowDLin T (restrictScalars χ N') (a + b)
          have ha' : twistRowDLin (TwistCol.push χ T) N' a = twistRowDLin T (restrictScalars χ N') a := ha
          have hb' : twistRowDLin (TwistCol.push χ T) N' b = twistRowDLin T (restrictScalars χ N') b := hb
          rw [map_add, map_add, ha', hb']
        | @homogeneous p x =>
          apply twistRowExt; intro i
          exact (twistRowDLin_of_mem (TwistCol.push χ T) N' x.2 i).trans
            (twistRowDLin_of_mem T (restrictScalars χ N') x.2 i).symm }
  inv :=
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ h ↦ h
      map_d := LinearMap.ext fun x ↦ by
        induction x using DirectSum.Decomposition.inductionOn (twistRowMod T (restrictScalars χ N') φ).grading with
        | zero => simp
        | add a b ha hb =>
          change twistRowDLin T (restrictScalars χ N') (a + b) = twistRowDLin (TwistCol.push χ T) N' (a + b)
          have ha' : twistRowDLin T (restrictScalars χ N') a = twistRowDLin (TwistCol.push χ T) N' a := ha
          have hb' : twistRowDLin T (restrictScalars χ N') b = twistRowDLin (TwistCol.push χ T) N' b := hb
          rw [map_add, map_add, ha', hb']
        | @homogeneous p x =>
          apply twistRowExt; intro i
          exact (twistRowDLin_of_mem T (restrictScalars χ N') x.2 i).trans
            (twistRowDLin_of_mem (TwistCol.push χ T) N' x.2 i).symm }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- `twistRowMod` of `idemLeftData e` is strictly isomorphic to `idemRightMod N ψ e`. -/
def twistRowIdemIso {B : DifferentialGradedAlgebra.{0, 0} R}
    (ψ : B.Hom S) (e : S.A) (he : e ∈ S.grading 0) (hid : e * e = e) (hd : S.d e = 0)
    (hcomm : ∀ b : B.A, ψ.toAlgebraHom b * e = e * ψ.toAlgebraHom b) :
    let Te := idemLeftData e he hid hd
    let ρe : B.Hom (TwistEnd.dga Te) := twistEndDiagHom Te ψ (fun b _ ↦ hcomm b)
      (fun _ _ _ _ _ ↦ by change _ * 0 = _ • (0 * _); rw [mul_zero, zero_mul, smul_zero])
    twistRowMod Te N ρe ≅ idemRightMod N ψ e he hid hd hcomm := by
  intro Te ρe
  have hval : ∀ b : B.A, TwistEnd.val Te (ρe.toAlgebraHom b) () () = e * ψ.toAlgebraHom b := by
    intro b
    induction b using DirectSum.Decomposition.inductionOn B.grading with
    | zero => rw [map_zero, map_zero, mul_zero]; rfl
    | add a b ha hb =>
      rw [map_add, map_add, mul_add]
      exact (show TwistEnd.val Te (ρe.toAlgebraHom a + ρe.toAlgebraHom b) () () =
        TwistEnd.val Te (ρe.toAlgebraHom a) () () + TwistEnd.val Te (ρe.toAlgebraHom b) () () from rfl).trans
        (congrArg₂ (· + ·) ha hb)
    | @homogeneous m b =>
      have h := twistEndDiagHom_apply_homog Te ψ (fun b _ ↦ hcomm b)
        (fun _ _ _ _ _ ↦ by change _ * 0 = _ • (0 * _); rw [mul_zero, zero_mul, smul_zero]) b.2 () ()
      rw [h, if_pos rfl, show Te.deg () = 0 from rfl, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]; rfl
  have hd_eq : ∀ x : (twistRowMod Te N ρe).M, twistRowEnt ((twistRowMod Te N ρe).d x) () =
      N.d (twistRowEnt x ()) := fun x ↦ by
    induction x using DirectSum.Decomposition.inductionOn (twistRowMod Te N ρe).grading with
    | zero => simp
    | add a b ha hb =>
      change twistRowEnt (twistRowDLin Te N (a + b)) () = N.d (twistRowEnt a () + twistRowEnt b ())
      rw [map_add, map_add, ← ha, ← hb]; rfl
    | @homogeneous p x =>
      change (twistRowDLin Te N x.1 : PUnit → N.M) () = N.d (twistRowEnt x.1 ())
      rw [twistRowDLin_of_mem Te N x.2 ()]
      change N.d (twistRowEnt x.1 ()) - _ • ∑ _ : PUnit, N.rmodule.smul (op (0 : S.A)) _ = _
      rw [Finset.sum_eq_zero (fun _ _ ↦ by rw [MulOpposite.op_zero]; exact N.rmodule.zero_smul _),
        smul_zero, sub_zero]
  refine
    { hom :=
        { toFun :=
            { toFun := fun x ↦ (⟨twistRowEnt x (), (show TwistRow.sub Te N from x).2 ()⟩ : idemRightSub N e)
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          map_smul := fun x b ↦ Subtype.ext (by
            change twistRowEnt ((twistRowMod Te N ρe).rmodule.smul (op b) x) () =
              N.rmodule.smul (op (ψ.toAlgebraHom b)) (twistRowEnt x ())
            rw [twistRow_smul_ent, Fintype.sum_unique, show (default : PUnit) = () from rfl, hval b]
            letI := N.rmodule; change op (e * ψ.toAlgebraHom b) • twistRowEnt x () = op (ψ.toAlgebraHom b) • twistRowEnt x ()
            rw [op_mul, mul_smul]
            have hx2 : op e • twistRowEnt x () = twistRowEnt x () := (show TwistRow.sub Te N from x).2 ()
            rw [hx2])
          map_grading := fun p x hx ↦ by
            have := hx (); rwa [show Te.deg () = 0 from rfl, add_zero] at this
          map_d := LinearMap.ext fun x ↦ Subtype.ext (hd_eq x) }
      inv :=
        { toFun :=
            { toFun := fun x ↦ twistRowMk (fun _ ↦ idemRightVal x)
                (fun _ ↦ (show idemRightSub N e from x).2)
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          map_smul := fun x b ↦ twistRowExt fun () ↦ by
            change N.rmodule.smul (op (ψ.toAlgebraHom b)) (idemRightVal x) =
              ∑ _ : PUnit, N.rmodule.smul (op (TwistEnd.val Te (ρe.toAlgebraHom b) () ())) (idemRightVal x)
            rw [Fintype.sum_unique, hval b]
            letI := N.rmodule; change op (ψ.toAlgebraHom b) • idemRightVal x = op (e * ψ.toAlgebraHom b) • idemRightVal x
            rw [op_mul, mul_smul]
            have hx2 : op e • idemRightVal x = idemRightVal x := (show idemRightSub N e from x).2
            rw [hx2]
          map_grading := fun p x hx () ↦ by
            rwa [show Te.deg () = 0 from rfl, add_zero]
          map_d := LinearMap.ext fun x ↦ twistRowExt fun () ↦
            (hd_eq (twistRowMk (fun _ ↦ idemRightVal x) (fun _ ↦ (show idemRightSub N e from x).2))).symm }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ twistRowExt fun () ↦ rfl)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl) }

/-- Shifting the target commutes strictly with `twistRowMod`. -/
def twistRowShiftIso {B : DifferentialGradedAlgebra.{0, 0} R} (φ : B.Hom (TwistEnd.dga T)) (k : ℤ) :
    twistRowMod T (DifferentialGradedModule.shift N k) φ ≅
      DifferentialGradedModule.shift (twistRowMod T N φ) k where
  hom :=
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun p x hx i ↦ by
        have h : twistRowEnt x i ∈ N.grading (p + T.deg i + k) := hx i
        change twistRowEnt x i ∈ N.grading (p + k + T.deg i)
        rwa [show p + k + T.deg i = p + T.deg i + k by ring]
      map_d := LinearMap.ext fun x ↦ by
        induction x using DirectSum.Decomposition.inductionOn
            (twistRowMod T (DifferentialGradedModule.shift N k) φ).grading with
        | zero => simp
        | add a b ha hb =>
          change twistRowDLin T (DifferentialGradedModule.shift N k) (a + b) =
            (DifferentialGradedModule.shift (twistRowMod T N φ) k).d (a + b)
          have ha' : twistRowDLin T (DifferentialGradedModule.shift N k) a =
              (DifferentialGradedModule.shift (twistRowMod T N φ) k).d a := ha
          have hb' : twistRowDLin T (DifferentialGradedModule.shift N k) b =
              (DifferentialGradedModule.shift (twistRowMod T N φ) k).d b := hb
          rw [map_add, map_add, ha', hb']
        | @homogeneous p x =>
          have hx' : (x.1 : TwistRow.sub T N) ∈ TwistRow.gr T N (p + k) := fun i ↦ by
            have h : (x.1 : TwistRow.sub T (DifferentialGradedModule.shift N k)).1 i ∈ N.grading (p + T.deg i + k) := x.2 i
            change (x.1 : TwistRow.sub T N).1 i ∈ N.grading (p + k + T.deg i)
            rwa [show p + k + T.deg i = p + T.deg i + k by ring]
          apply Subtype.ext; funext i
          change (twistRowDLin T (DifferentialGradedModule.shift N k) x.1).1 i =
            (k.negOnePow : ℤ) • (twistRowDLin T N x.1).1 i
          rw [twistRowDLin_of_mem T (DifferentialGradedModule.shift N k) x.2 i,
            twistRowDLin_of_mem T N hx' i, smul_sub, smul_smul,
            show ((k.negOnePow : ℤ) * ((p + k).negOnePow : ℤ)) = (p.negOnePow : ℤ) by
              rw [Int.negOnePow_add, Units.val_mul, mul_comm (p.negOnePow : ℤ), ← mul_assoc, sgn_sq_r, one_mul]]
          rfl }
  inv :=
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun p x hx i ↦ by
        have h : (x : TwistRow.sub T N).1 i ∈ N.grading (p + k + T.deg i) := hx i
        change (x : TwistRow.sub T N).1 i ∈ N.grading (p + T.deg i + k)
        rwa [show p + T.deg i + k = p + k + T.deg i by ring]
      map_d := LinearMap.ext fun x ↦ by
        induction x using DirectSum.Decomposition.inductionOn
            (DifferentialGradedModule.shift (twistRowMod T N φ) k).grading with
        | zero => simp
        | add a b ha hb =>
          change (DifferentialGradedModule.shift (twistRowMod T N φ) k).d (a + b) =
            twistRowDLin T (DifferentialGradedModule.shift N k) (a + b)
          have ha' : (DifferentialGradedModule.shift (twistRowMod T N φ) k).d a =
              twistRowDLin T (DifferentialGradedModule.shift N k) a := ha
          have hb' : (DifferentialGradedModule.shift (twistRowMod T N φ) k).d b =
              twistRowDLin T (DifferentialGradedModule.shift N k) b := hb
          rw [map_add, map_add, ha', hb']
        | @homogeneous p x =>
          have hx' : (x.1 : TwistRow.sub T (DifferentialGradedModule.shift N k)) ∈
              TwistRow.gr T (DifferentialGradedModule.shift N k) p := fun i ↦ by
            have h : (x.1 : TwistRow.sub T N).1 i ∈ N.grading (p + k + T.deg i) := x.2 i
            change (x.1 : TwistRow.sub T N).1 i ∈ N.grading (p + T.deg i + k)
            rwa [show p + T.deg i + k = p + k + T.deg i by ring]
          apply twistRowExt; intro i
          change (k.negOnePow : ℤ) • (twistRowDLin T N x.1).1 i =
            (twistRowDLin T (DifferentialGradedModule.shift N k) x.1).1 i
          rw [twistRowDLin_of_mem T (DifferentialGradedModule.shift N k) hx' i,
            twistRowDLin_of_mem T N x.2 i, smul_sub, smul_smul,
            show ((k.negOnePow : ℤ) * ((p + k).negOnePow : ℤ)) = (p.negOnePow : ℤ) by
              rw [Int.negOnePow_add, Units.val_mul, mul_comm (p.negOnePow : ℤ), ← mul_assoc, sgn_sq_r, one_mul]]
          rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

end TwistRowGen

end IntegralARC.PuncturedSquare
