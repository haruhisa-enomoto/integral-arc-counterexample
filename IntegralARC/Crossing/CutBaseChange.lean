/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.PuncturedSquare.SquareMoveRow
public import IntegralARC.PuncturedSquare.SquareMoveStep

/-! # Quasi-isomorphisms detected by their adjuncts

Let `P` be a bimodule whose derived tensor and Hom functors are inverse equivalences. A strict map
`t : N ⊗_A P ⟶ M` out of a homotopically projective `N` is a quasi-isomorphism as soon as its
adjunct `u : N ⟶ Hom^•_B(P, M)` is one. The adjunct may be computed in any presentation of the
internal Hom.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule IntegralARC.Kernel IntegralARC.Lift IntegralARC.PuncturedSquare
  IntegralARC.ProjectiveLine IntegralARC.Line

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

variable {R : Type} [CommRing R] {A B : DifferentialGradedAlgebra.{0, 0} R}

/-- A strict map is a quasi-isomorphism when its adjunct is one and `P` is a derived Morita
bimodule. -/
theorem quasiIso_of_adjunct (P : Bimodule A B) (hP : kProj B P.rightModule)
    (hc : IsIso (adjD P).counit) (hun : IsIso (adjD P).unit)
    {N : DifferentialGradedModule.{0, 0, 0} A} (hN : kProj A N)
    {M : DifferentialGradedModule.{0, 0, 0} B}
    (H : HomModuleData A B P.rightModule M P.leftAction)
    (t : tensorObj P N ⟶ M) (u : N ⟶ H.module)
    (hu : ∀ (p : ℤ) (x : N.grading p) (y : P.rightModule.M),
      (H.homogeneousEquiv p (u.gradedMap p x)).val y =
        t.toFun ((tensorPure P N).toLinearMap x.1 y))
    (hq : QuasiIso ((forgetToCochainComplex A).map u)) :
    QuasiIso ((forgetToCochainComplex B).map t) := by
  let eCmp := HomModuleData.compare H (homPresentation P M)
  let X := (toHomotopyCategory A).obj N
  let Y := (toHomotopyCategory B).obj M
  let r : N ⟶ (homModuleFunctor A B P.rightModule P.leftAction).obj M := u ≫ eCmp.hom
  have ht : ((tensorCompFunctor_adj_homModuleFunctor P).homEquiv N M).symm r = t := by
    change (tensorHomEquiv P N M).symm (u ≫ eCmp.hom) = t
    apply bimTensor_hom_ext; intro x y
    induction x using DirectSum.Decomposition.inductionOn N.grading with
    | zero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero]
    | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, map_add, ha, hb]
    | @homogeneous p x =>
      have hcmp := HomModuleData.compare_homogeneousEquiv H (homPresentation P M) p
        (u.gradedMap p x)
      exact (tensorHomEquiv_symm_pure P N (u ≫ eCmp.hom) p x y).trans
        ((congrArg (fun g ↦ g.val y) hcmp).trans (hu p x y))
  let s : X ⟶ (homK P).obj Y :=
    (toHomotopyCategory A).map r ≫ (homHomotopyDescent P.rightModule P.leftAction).inv.app M
  have hadj : ((adjK P).homEquiv X Y).symm s =
      (tensorCompFunctor_quotient P).inv.app N ≫ (toHomotopyCategory B).map t := by
    have hh := Quotient.adjunctionOfSquares_homEquiv_symm (homotopyRel A) (homotopyRel B)
      (tensorCompFunctor_adj_homModuleFunctor P) (tensorCompFunctor_quotient P)
      (homHomotopyDescent P.rightModule P.leftAction).symm r
    rw [ht] at hh
    exact hh
  have hs : IsIso ((quasiIsomorphisms' A).Q.map s) := by
    have h1 : IsIso ((quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map u)) :=
      (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr hq
    have h2 : IsIso ((quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map eCmp.hom)) :=
      ((quasiIsomorphisms' A).Q.mapIso ((toHomotopyCategory A).mapIso
        (show H.module ≅ (homPresentation P M).module from eCmp))).isIso_hom
    dsimp only [s, r]
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
    infer_instance
  have : IsIso (derivedHomData A B P.rightModule P.leftAction).comparison :=
    DerivedHomData.isIso_comparison_of_bijective_q_map A B P.rightModule P.leftAction
      (derivedHomData A B P.rightModule P.leftAction)
      (fun Z ↦ bijective_q_map_of_leftOrthogonal hP Z)
  have : IsIso ((derivedTensorFunctorCounit P).app X) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal P _ hN
  have hfac := derived_adj_fac P X Y s
  have h3 : IsIso ((rHomD P).map ((derivedTensorFunctorCounit P).app X ≫
      (quasiIsomorphisms' B).Q.map (((adjK P).homEquiv X Y).symm s))) := by
    have h4 : IsIso ((adjD P).unit.app ((quasiIsomorphisms' A).Q.obj X) ≫ (rHomD P).map
        ((derivedTensorFunctorCounit P).app X ≫
          (quasiIsomorphisms' B).Q.map (((adjK P).homEquiv X Y).symm s))) := by
      rw [hfac]; exact IsIso.comp_isIso
    exact IsIso.of_isIso_comp_left ((adjD P).unit.app ((quasiIsomorphisms' A).Q.obj X)) _
  have : (rHomD P).Full := (adjD P).fullyFaithfulROfIsIsoCounit.full
  have : (rHomD P).Faithful := (adjD P).fullyFaithfulROfIsIsoCounit.faithful
  have h5 := isIso_of_reflects_iso ((derivedTensorFunctorCounit P).app X ≫
    (quasiIsomorphisms' B).Q.map (((adjK P).homEquiv X Y).symm s)) (rHomD P)
  have h6 : IsIso ((quasiIsomorphisms' B).Q.map (((adjK P).homEquiv X Y).symm s)) :=
    IsIso.of_isIso_comp_left ((derivedTensorFunctorCounit P).app X) _
  rw [hadj, Functor.map_comp] at h6
  apply (isIso_q_map_toHomotopyCategory_map_iff _ _).mp
  exact IsIso.of_isIso_comp_left
    ((quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient P).inv.app N)) _

/-! ## Extending a Morita bimodule along a pair of algebra maps -/

section PushEval

open MulOpposite

local instance (priority := high) cbcAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) cbcModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

variable {A' B' : DifferentialGradedAlgebra.{0, 0} R} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Apply an algebra map to every entry of a twisted column. -/
def twistPush (f : B.Hom B') (T : TwistCol.Data B ι) :
    TwistCol.module T ⟶ restrictScalars f (TwistCol.module (TwistCol.push f T)) where
  toFun :=
    { toFun := fun y ↦ ⟨fun j ↦ f.toAlgebraHom (TwistCol.ent T y j), fun j ↦ by
        change f.toAlgebraHom (T.f j) * _ = _
        rw [← map_mul, TwistCol.f_ent]⟩
      map_add' := fun _ _ ↦ TwistCol.ent_ext (TwistCol.push f T) (funext fun _ ↦ map_add _ _ _)
      map_smul' := fun _ _ ↦ TwistCol.ent_ext (TwistCol.push f T) (funext fun _ ↦ map_smul _ _ _) }
  map_smul y s := TwistCol.ent_ext (TwistCol.push f T) (funext fun _ ↦ map_mul _ _ _)
  map_grading m y hy j := f.map_grading _ _ (hy j)
  map_d := LinearMap.ext fun y ↦ TwistCol.ent_ext (TwistCol.push f T) (funext fun j ↦ by
    change f.toAlgebraHom (∑ i, T.δ j i * TwistCol.ent T y i +
        TwistCol.sgn T j • B.d (TwistCol.ent T y j)) =
      ∑ i, f.toAlgebraHom (T.δ j i) * f.toAlgebraHom (TwistCol.ent T y i) +
        TwistCol.sgn T j • B'.d (f.toAlgebraHom (TwistCol.ent T y j))
    rw [map_add, map_sum, map_zsmul, f.map_d]
    simp only [map_mul])

/-- `twistPush`, with values in the column module over the larger algebra. -/
def twistPushLin (f : B.Hom B') (T : TwistCol.Data B ι) :
    (TwistCol.module T).M →ₗ[R] (TwistCol.module (TwistCol.push f T)).M where
  toFun y := (twistPush f T).toFun y
  map_add' _ _ := map_add (twistPush f T).toFun _ _
  map_smul' _ _ := map_smul (twistPush f T).toFun _ _

lemma ent_twistPushLin (f : B.Hom B') (T : TwistCol.Data B ι) (y : (TwistCol.module T).M) (j : ι) :
    TwistCol.ent (TwistCol.push f T) (twistPushLin f T y) j = f.toAlgebraHom (TwistCol.ent T y j) :=
  rfl

lemma twistPushLin_d (f : B.Hom B') (T : TwistCol.Data B ι) (y : (TwistCol.module T).M) :
    twistPushLin f T ((TwistCol.module T).d y) =
      (TwistCol.module (TwistCol.push f T)).d (twistPushLin f T y) :=
  LinearMap.congr_fun (twistPush f T).map_d y

lemma twistPushLin_mulVec (f : B.Hom B') (T : TwistCol.Data B ι) (M : TwistEnd.Mat T)
    (M' : TwistEnd.Mat (TwistCol.push f T))
    (hM : ∀ j i, TwistEnd.val (TwistCol.push f T) M' j i = f.toAlgebraHom (TwistEnd.val T M j i))
    (y : (TwistCol.module T).M) :
    twistPushLin f T (TwistEnd.mulVec T M y) =
      TwistEnd.mulVec (TwistCol.push f T) M' (twistPushLin f T y) :=
  TwistCol.ent_ext (TwistCol.push f T) (funext fun j ↦ by
    change f.toAlgebraHom (∑ i, TwistEnd.val T M j i * TwistCol.ent T y i) =
      ∑ i, TwistEnd.val (TwistCol.push f T) M' j i * f.toAlgebraHom (TwistCol.ent T y i)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hM])

variable (T : TwistCol.Data B ι) (φ : A.Hom (TwistEnd.dga T)) (a : A.Hom A') (b : B.Hom B')
  (ρ : A'.Hom (TwistEnd.dga (TwistCol.push b T)))
  (hρ : ∀ x j i, TwistEnd.val (TwistCol.push b T) (ρ.toAlgebraHom (a.toAlgebraHom x)) j i =
    b.toAlgebraHom (TwistEnd.val T (φ.toAlgebraHom x) j i))

/-- Multiplication by matrices, as a bilinear map in the matrix and the vector. -/
def mulVecPushBil (f : B.Hom B') (T : TwistCol.Data B ι) :
    (TwistEnd.dga (TwistCol.push f T)).A →ₗ[R] (TwistCol.module T).M →ₗ[R]
      (TwistCol.module (TwistCol.push f T)).M :=
  let Tp := TwistCol.push f T
  { toFun := fun M ↦
      { toFun := fun y ↦ TwistEnd.mulVec Tp M (twistPushLin f T y)
        map_add' := fun u v ↦ TwistCol.ent_ext Tp (funext fun j ↦ by
          change ∑ i, TwistEnd.val Tp M j i * f.toAlgebraHom (TwistCol.ent T u i + TwistCol.ent T v i) =
            (∑ i, TwistEnd.val Tp M j i * f.toAlgebraHom (TwistCol.ent T u i)) +
              ∑ i, TwistEnd.val Tp M j i * f.toAlgebraHom (TwistCol.ent T v i)
          simp only [map_add, mul_add, Finset.sum_add_distrib])
        map_smul' := fun c u ↦ TwistCol.ent_ext Tp (funext fun j ↦ by
          change ∑ i, TwistEnd.val Tp M j i * f.toAlgebraHom (c • TwistCol.ent T u i) =
            c • ∑ i, TwistEnd.val Tp M j i * f.toAlgebraHom (TwistCol.ent T u i)
          simp only [map_smul, mul_smul_comm, Finset.smul_sum]) }
    map_add' := fun M N ↦ LinearMap.ext fun y ↦ TwistEnd.mulVec_add Tp M N _
    map_smul' := fun c M ↦ LinearMap.ext fun y ↦ TwistCol.ent_ext Tp (funext fun j ↦ by
      change ∑ i, (c • TwistEnd.val Tp M j i) * f.toAlgebraHom (TwistCol.ent T y i) =
        c • ∑ i, TwistEnd.val Tp M j i * f.toAlgebraHom (TwistCol.ent T y i)
      simp only [smul_mul_assoc, Finset.smul_sum]) }

lemma mulVecPushBil_apply (f : B.Hom B') (T : TwistCol.Data B ι)
    (M : (TwistEnd.dga (TwistCol.push f T)).A) (y : (TwistCol.module T).M) :
    mulVecPushBil f T M y = TwistEnd.mulVec (TwistCol.push f T) M (twistPushLin f T y) := rfl

/-- The matrices over the larger algebra present the maps from the small column to the large
column. -/
def pushEvalHomData :
    HomModuleData A B (TwistEnd.bimodule T φ).rightModule
      (restrictScalars b (TwistCol.module (TwistCol.push b T)))
      (TwistEnd.bimodule T φ).leftAction where
  module := restrictScalars a (restrictScalars ρ (regularModule (TwistEnd.dga (TwistCol.push b T))))
  homogeneousEquiv p :=
    let Tp := TwistCol.push b T
    { toFun := fun M ↦
        ⟨mulVecPushBil b T M.1,
         fun q y hy j ↦ Submodule.sum_mem _ fun i _ ↦ by
           have hm := SetLike.mul_mem_graded (M.2 j i) (b.map_grading _ _ (hy i))
           have hd : p + T.deg i - T.deg j + (q - T.deg i) = q + p - T.deg j := by ring
           exact hd ▸ hm,
         fun s y ↦ TwistCol.ent_ext Tp (funext fun j ↦ by
           change ∑ i, TwistEnd.val Tp M.1 j i * b.toAlgebraHom (TwistCol.ent T y i * s) =
             (∑ i, TwistEnd.val Tp M.1 j i * b.toAlgebraHom (TwistCol.ent T y i)) * b.toAlgebraHom s
           rw [Finset.sum_mul]
           exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_assoc])⟩
      invFun := fun f ↦
        ⟨⟨fun j i ↦ TwistCol.ent Tp (f.val (TwistCol.gen T i)) j, fun j i ↦
            ⟨TwistCol.f_ent Tp _ j, by
              have hg : (TwistCol.module T).rmodule.smul (op (T.f i)) (TwistCol.gen T i) =
                  TwistCol.gen T i := (TwistCol.basis T).gen_f i
              have hf : (restrictScalars b (TwistCol.module Tp)).rmodule.smul (op (T.f i))
                  (f.val (TwistCol.gen T i)) =
                  f.val ((TwistCol.module T).rmodule.smul (op (T.f i)) (TwistCol.gen T i)) :=
                (f.property.2 (T.f i) (TwistCol.gen T i)).symm
              change TwistCol.ent Tp ((restrictScalars b (TwistCol.module Tp)).rmodule.smul
                (op (T.f i)) (f.val (TwistCol.gen T i))) j = _
              rw [hf, hg]⟩⟩,
         fun j i ↦ by
           have hg : TwistCol.gen T i ∈ (TwistCol.module T).grading (T.deg i) :=
             (TwistCol.basis T).gen_mem i
           have h := f.property.1 (T.deg i) (TwistCol.gen T i) hg j
           have hd : T.deg i + p - T.deg j = p + T.deg i - T.deg j := by ring
           exact hd ▸ h⟩
      left_inv := fun M ↦ Subtype.ext (TwistEnd.ext Tp fun j i ↦ by
        change ∑ l, TwistEnd.val Tp M.1 j l * b.toAlgebraHom (TwistCol.ent T (TwistCol.gen T i) l) =
          TwistEnd.val Tp M.1 j i
        rw [TwistCol.ent_gen, Finset.sum_eq_single i (fun l _ hl ↦ by
          rw [Pi.single_eq_of_ne hl, map_zero, mul_zero]) (by simp), Pi.single_eq_same]
        exact (M.1.cut j i).2)
      right_inv := fun f ↦ Subtype.ext (LinearMap.ext fun y ↦ by
        conv_rhs => rw [← (TwistCol.basis T).expand y]
        rw [map_sum]
        refine TwistCol.ent_ext Tp (funext fun j ↦ ?_)
        refine Eq.trans ?_ (congrFun (TwistCol.ent_sum Tp _ _).symm j)
        rw [Finset.sum_apply]
        change ∑ i, TwistCol.ent Tp (f.val (TwistCol.gen T i)) j *
            b.toAlgebraHom (TwistCol.ent T y i) =
          ∑ i, TwistCol.ent Tp (f.val ((TwistCol.module T).rmodule.smul
            (op (TwistCol.ent T y i)) (TwistCol.gen T i))) j
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        erw [f.property.2]; rfl)
      map_add' := fun M N ↦ Subtype.ext (map_add (mulVecPushBil b T) M.1 N.1)
      map_smul' := fun c M ↦ Subtype.ext (map_smul (mulVecPushBil b T) c M.1) }
  map_d p M := Subtype.ext (LinearMap.ext fun y ↦ by
    change TwistEnd.mulVec (TwistCol.push b T) (TwistEnd.dLin (TwistCol.push b T) M.1)
        (twistPushLin b T y) =
      (TwistCol.module (TwistCol.push b T)).d
          (TwistEnd.mulVec (TwistCol.push b T) M.1 (twistPushLin b T y)) -
        gradedSign R p • TwistEnd.mulVec (TwistCol.push b T) M.1
          (twistPushLin b T ((TwistCol.module T).d y))
    rw [← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul, twistPushLin_d,
      TwistEnd.mulVec_d (TwistCol.push b T) M.2])
  map_smul p m q M x y := by
    have hact : (((TwistEnd.bimodule T φ).leftAction.val.action m x).v q (q + m) (by omega) y :
        (TwistEnd.bimodule T φ).rightModule.grading (q + m)).1 =
        TwistEnd.mulVec T (φ.toAlgebraHom x.1) y.1 := by
      dsimp only [TwistEnd.bimodule]; erw [bimoduleOfAction_action]; rfl
    refine (TwistEnd.mulVec_mul (TwistCol.push b T) M.1 (ρ.toAlgebraHom (a.toAlgebraHom x.1))
      (twistPushLin b T y.1)).trans ?_
    refine Eq.trans ?_ (congrArg (fun z ↦ TwistEnd.mulVec (TwistCol.push b T) M.1
      (twistPushLin b T z)) hact.symm)
    exact congrArg _ (twistPushLin_mulVec b T _ _ (hρ x.1) y.1).symm

/-- The evaluation map from the extended source algebra, tensored with the small column, to the
large column. -/
def pushEvalBil :
    BalancedBilinearMap (restrictScalars a (regularModule A')) (TwistEnd.bimodule T φ)
      (restrictScalars b (TwistCol.module (TwistCol.push b T))) :=
  let toA : (restrictScalars a (regularModule A')).M →ₗ[R] A'.A :=
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := (mulVecPushBil b T).comp (ρ.toAlgebraHom.toLinearMap.comp toA)
    map_grading := fun p q x y j ↦ Submodule.sum_mem _ fun i _ ↦ by
      have hm := SetLike.mul_mem_graded (ρ.map_grading p _ x.2 j i) (b.map_grading _ _ (y.2 i))
      have hd : p + T.deg i - T.deg j + (q - T.deg i) = p + q - T.deg j := by ring
      exact hd ▸ hm
    map_d := fun p x y ↦ by
      have h := TwistEnd.mulVec_d (TwistCol.push b T) (ρ.map_grading p _ x.2) (twistPushLin b T y)
      change (TwistCol.module (TwistCol.push b T)).d
          (TwistEnd.mulVec (TwistCol.push b T) (ρ.toAlgebraHom x.1) (twistPushLin b T y)) =
        TwistEnd.mulVec (TwistCol.push b T) (ρ.toAlgebraHom (A'.d x.1)) (twistPushLin b T y) +
          (p.negOnePow : ℤ) • TwistEnd.mulVec (TwistCol.push b T) (ρ.toAlgebraHom x.1)
            (twistPushLin b T ((TwistCol.module T).d y))
      rw [twistPushLin_d, ρ.map_d]
      exact (eq_add_of_sub_eq h.symm)
    balance := fun p q m x y r ↦ by
      have hact : (((TwistEnd.bimodule T φ).leftAction.val.action m r).v q (q + m) (by omega) y :
          (TwistEnd.bimodule T φ).rightModule.grading (q + m)).1 =
          TwistEnd.mulVec T (φ.toAlgebraHom r.1) y.1 := by
        dsimp only [TwistEnd.bimodule]; erw [bimoduleOfAction_action]; rfl
      change TwistEnd.mulVec (TwistCol.push b T) (ρ.toAlgebraHom (toA x.1 * a.toAlgebraHom r.1))
        (twistPushLin b T y.1) = _
      rw [map_mul]
      refine (TwistEnd.mulVec_mul (TwistCol.push b T) _ _ _).trans ?_
      refine Eq.trans ?_ (congrArg (fun z ↦ TwistEnd.mulVec (TwistCol.push b T)
        (ρ.toAlgebraHom (toA x.1)) (twistPushLin b T z)) hact.symm)
      exact congrArg _ (twistPushLin_mulVec b T _ _ (hρ r.1) y.1).symm
    map_right := fun x y s ↦ TwistCol.ent_ext (TwistCol.push b T) (funext fun j ↦ by
      change ∑ i, TwistEnd.val (TwistCol.push b T) (ρ.toAlgebraHom (toA x)) j i *
          b.toAlgebraHom (TwistCol.ent T y i * s) =
        (∑ i, TwistEnd.val (TwistCol.push b T) (ρ.toAlgebraHom (toA x)) j i *
          b.toAlgebraHom (TwistCol.ent T y i)) * b.toAlgebraHom s
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_assoc]) }

/-- The strict evaluation morphism. -/
def pushEval :
    tensorObj (TwistEnd.bimodule T φ) (restrictScalars a (regularModule A')) ⟶
      restrictScalars b (TwistCol.module (TwistCol.push b T)) :=
  bimTensorLift _ _ _ (pushEvalBil T φ a b ρ hρ)

lemma pushEval_pure (x : A'.A) (y : (TwistCol.module T).M) :
    (pushEval T φ a b ρ hρ).toFun ((tensorPure (TwistEnd.bimodule T φ)
      (restrictScalars a (regularModule A'))).toLinearMap x y) =
      TwistEnd.mulVec (TwistCol.push b T) (ρ.toAlgebraHom x) (twistPushLin b T y) :=
  bimTensorLift_pure _ _ _ (pushEvalBil T φ a b ρ hρ) x y

/-- The evaluation morphism is a quasi-isomorphism when the small bimodule is a derived Morita
bimodule, the large algebra is homotopically projective over the small one and the large structure
map is a quasi-isomorphism. -/
theorem pushEval_quasiIso (w : ι → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i)
    (hc : IsIso (adjD (TwistEnd.bimodule T φ)).counit)
    (hun : IsIso (adjD (TwistEnd.bimodule T φ)).unit)
    (hA' : kProj A (restrictScalars a (regularModule A')))
    (hq : QuasiIso ((forgetToCochainComplex A').map (dgaHomToModHom ρ))) :
    QuasiIso ((forgetToCochainComplex B).map (pushEval T φ a b ρ hρ)) := by
  refine quasiIso_of_adjunct (TwistEnd.bimodule T φ) (TwistCol.leftOrthogonal T w hw) hc hun hA'
    (pushEvalHomData T φ a b ρ hρ) (pushEval T φ a b ρ hρ)
    (restrictScalarsHom a (dgaHomToModHom ρ)) (fun p x y ↦ ?_) ?_
  · exact (pushEval_pure T φ a b ρ hρ x.1 y).symm
  · exact hq

end PushEval

end IntegralARC.Crossing
