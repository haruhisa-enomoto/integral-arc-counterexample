/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.ExtendLeftCorner

/-! # Helper foundations for `ExtendHull`

1. `crossingKLiftOfDiag_isLen1`: the generator lift `crossingKLiftOfP1 (crossingP1LiftOfDiag R L_d L_v)`
   is supported on `ExtIdx`s of word length `≤ 1` (in fact `= 1`).
2. Opposite bimodules, derived tensor transfer and shuffle cut modules used for the left corners of
   the punctured-square successor.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Kernel IntegralARC.Kernel.Env
  IntegralARC.Lift IntegralARC.Line IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
  IntegralARC.WindowLift
open TauCeti TauCeti.PathAlgebra
open scoped BigOperators TensorProduct DirectSum GradedTensorProduct

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

local instance (priority := high) eg1AlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) eg1ModModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) eg1ModRModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module A.Aᵐᵒᵖ M.M := M.rmodule

/-! ## Section 1: `crossingKLiftOfDiag_isLen1` -/

section IsLen1Sec

variable {R : Type} [CommRing R]

private lemma support_freeExtGen_eq_one {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ}
    {β ι : Type} [Fintype ι] [DecidableEq ι]
    (BS : GradedVertexBasis S n β) (F : FreeExtData S BS.idem ι) (i : ι) :
    ∀ w ∈ (freeExtGen BS F i : ExtCarrier BS F).support, extIdxLen w = 1 := by
  refine support_freeExtConsS_weight (wt := fun _ ↦ 0) (P := (· = 1)) i (BS.idem (F.vL i)) ?_
  intro w hw
  have h0 := support_freeExtOfS_weight (BS := BS) (F := F) (fun _ ↦ 0) (BS.idem (F.vR i)) w hw
  simp only [h0]

private lemma support_envAct_freeExtIncl_len {S A : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ}
    {β ι : Type} [Fintype ι] [DecidableEq ι]
    (BS : GradedVertexBasis S n β) (F : FreeExtData S BS.idem ι)
    (φ : A.Hom S) (d : ℤ) {x : ExtCarrier BS F} (hx : ∀ w ∈ x.support, extIdxLen w = 1)
    (u : (E A).A) :
    ∀ w ∈ (envAct (freeExtDGA BS F) d x ((envMap ((freeExtIncl BS F).comp φ)).toAlgebraHom u) :
        ExtCarrier BS F).support, extIdxLen w = 1 := by
  classical
  have hmulL : ∀ (a : S.A) {y : (freeExtDGA BS F).A},
      (∀ w ∈ (y : ExtCarrier BS F).support, extIdxLen w = 1) →
      ∀ w ∈ (((freeExtIncl BS F).toAlgebraHom a * y : (freeExtDGA BS F).A) :
          ExtCarrier BS F).support, extIdxLen w = 1 := fun a y hy ↦ by
    change ∀ w ∈ (freeExtMulLin BS F (freeExtOfS BS F a) y).support, extIdxLen w = 1
    rw [freeExtMulLin_ofS]
    exact support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) (P := (· = 1)) a hy
  have hmulR : ∀ (y : (freeExtDGA BS F).A) (b : S.A),
      (∀ w ∈ (y : ExtCarrier BS F).support, extIdxLen w = 1) →
      ∀ w ∈ ((y * (freeExtIncl BS F).toAlgebraHom b : (freeExtDGA BS F).A) :
          ExtCarrier BS F).support, extIdxLen w = 1 := fun y b hy ↦ by
    change ∀ w ∈ (freeExtMulLin BS F y (freeExtOfS BS F b)).support, extIdxLen w = 1
    exact support_freeExtMulLin_ofS_right (wt := fun _ ↦ 0) (P := (· = 1)) hy b
  refine Env.induction_pt (R := A) (P := fun u ↦
      ∀ w ∈ (envAct (freeExtDGA BS F) d x ((envMap ((freeExtIncl BS F).comp φ)).toAlgebraHom u) :
          ExtCarrier BS F).support, extIdxLen w = 1)
    (by simp)
    (fun a b ha hb w hw ↦ by
      rw [map_add, map_add] at hw
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
      · exact ha w h
      · exact hb w h)
    (fun m _ a b ha _ ↦ by
      rw [envMap_pt, envAct_pt]
      have hcomp_a : ((freeExtIncl BS F).comp φ).toAlgebraHom a =
          (freeExtIncl BS F).toAlgebraHom (φ.toAlgebraHom a) := rfl
      have htw : Env.tw (freeExtDGA BS F) d ((freeExtIncl BS F).toAlgebraHom (φ.toAlgebraHom a)) =
          (freeExtIncl BS F).toAlgebraHom (Env.tw S d (φ.toAlgebraHom a)) := by
        rw [Env.tw_of_mem (freeExtDGA BS F) d ((freeExtIncl BS F).map_grading m _ (φ.map_grading m _ ha)),
          Env.tw_of_mem S d (φ.map_grading m _ ha), map_zsmul]
      rw [hcomp_a, htw]
      exact hmulR _ (φ.toAlgebraHom b) (hmulL (Env.tw S d (φ.toAlgebraHom a)) (y := x) hx)) u

private lemma support_evalP1Emb_eq_one (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ)
    (x : (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)).M) :
    ∀ w ∈ (evalP1Emb R T emb shift x).support, extIdxLen w = 1 := by
  refine support_weight_of_sum (wt := fun _ ↦ 0) (P := (· = 1)) Finset.univ _ fun t _ ↦ ?_
  have hcomp : crossingSuccInclUL R = (crossingShuffleUInclC R).comp (psShuffleUInclL R) := rfl
  rw [hcomp]
  exact support_envAct_freeExtIncl_len (psShuffleUBasis R) (crossingFreeExtDataU R)
    (psShuffleUInclL R) (T.deg t - shift)
    (support_freeExtGen_eq_one (psShuffleUBasis R) (crossingFreeExtDataU R) (emb t)) _

private lemma support_crossingSuccGenMat_eq_one (a b : SuccIdx) (y : CrossingKIdx)
    (j l : SuccIdx) :
    ∀ w ∈ (TwistEnd.val (p1SuccDataCU R) (crossingSuccGenMat R a b (crossingGenU R y)) j l).support,
      extIdxLen w = 1 := by
  change ∀ w ∈ (if j = a ∧ l = b then
      (p1SuccDataCU R).f a * crossingGenU R y * (p1SuccDataCU R).f b else 0 :
      (crossingShuffleU R).A).support, extIdxLen w = 1
  split_ifs
  · have hg := support_freeExtGen_eq_one (psShuffleUBasis R) (crossingFreeExtDataU R) y
    have hL : ∀ w ∈ (((p1SuccDataCU R).f a * crossingGenU R y : (crossingShuffleU R).A) :
        ExtCarrier (psShuffleUBasis R) (crossingFreeExtDataU R)).support, extIdxLen w = 1 := by
      change ∀ w ∈ (freeExtMulLin (psShuffleUBasis R) (crossingFreeExtDataU R)
        (freeExtOfS (psShuffleUBasis R) (crossingFreeExtDataU R) ((psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f a)))
        (crossingGenU R y)).support, extIdxLen w = 1
      rw [freeExtMulLin_ofS]
      exact support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) (P := (· = 1)) _ hg
    exact support_freeExtMulLin_ofS_right (wt := fun _ ↦ 0) (P := (· = 1)) hL _
  · intro w hw; simp at hw

lemma crossingKLiftOfDiag_support_eq_one (L_d : P1DiagLift R) (L_v : P1DiagDualLift R)
    (i : CrossingKIdx) (j l : SuccIdx × SuccIdx)
    (w : ExtIdx (psShuffleUBasis R) (crossingFreeExtDataU R))
    (hw : w ∈ (TwistEnd.val (crossingSuccDataU R)
      ((crossingKLiftOfP1 (crossingP1LiftOfDiag R L_d L_v)).κ i) j l).support) :
    extIdxLen w = 1 := by
  change w ∈ (if j.2 = .e ∧ l.2 = .h then
      TwistEnd.val (p1SuccDataCU R) (crossingP1LiftN R L_d L_v i) j.1 l.1 else 0 :
      (crossingShuffleU R).A).support at hw
  split_ifs at hw with h2
  · cases i with
    | xy => exact support_crossingSuccGenMat_eq_one .e .h .xy j.1 l.1 w hw
    | yy => exact support_crossingSuccGenMat_eq_one .h .h .yy j.1 l.1 w hw
    | b5 => exact support_crossingSuccGenMat_eq_one .h .e .b5 j.1 l.1 w hw
    | b0 s | b2 s | b4 s | b1 s | b3 s =>
      exact support_weight_of_zsmul (wt := fun _ ↦ 0) (P := (· = 1)) _
        (support_evalP1Emb_eq_one _ _ _ _) w hw
  · simp at hw

/-- The generator lift produced by `crossingKLiftOfP1 (crossingP1LiftOfDiag R L_d L_v)` is
length-`≤ 1`. -/
theorem crossingKLiftOfDiag_isLen1 (L_d : P1DiagLift R) (L_v : P1DiagDualLift R) :
    IsLen1Lift (crossingKLiftOfP1 (crossingP1LiftOfDiag R L_d L_v)) :=
  fun i j l w hw ↦ le_of_eq (crossingKLiftOfDiag_support_eq_one L_d L_v i j l w hw)

end IsLen1Sec

/-! ## Section 2: Graded induction and signs -/

section SignLemmas

variable {R : Type} [CommRing R]

lemma twistBim_negOnePow_sq (a : ℤ) :
    (a.negOnePow : ℤ) * (a.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

lemma twistBim_negOnePow_eq_of_even {a b : ℤ} (h : Even (a - b)) :
    (a.negOnePow : ℤ) = (b.negOnePow : ℤ) := by
  rcases h with ⟨k, hk⟩
  have ha : a = b + (k + k) := by omega
  rw [ha, Int.negOnePow_add, Int.negOnePow_even (k + k) ⟨k, rfl⟩, mul_one]

end SignLemmas

/-! ## Section 3: Opposite bimodules, derived tensor transfer, and `psSucc_leftIdemCut_inHull_of_p1` -/

section OppBimSec

variable {R : Type} [CommRing R]

private lemma elc_negOnePowR_sq (a : ℤ) :
    ((a.negOnePow : ℤ) : R) * ((a.negOnePow : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, twistBim_negOnePow_sq, Int.cast_one]

/-- Opposite bimodule `Mᵒᵖ : Bimodule Sᵒᵖ Tᵒᵖ` associated to a DG `(T, S)`-bimodule `M`,
carrying the right `Tᵒᵖ`-action of `M` restricted along `tensorInclLeft Tᵒᵖ S` and the left
`Sᵒᵖ`-action `oppLeftActionRingHom M.rightModule`. -/
def oppBim {T S : DifferentialGradedAlgebra.{0, 0} R} (M : Bimodule T S) :
    Bimodule (oppAlgebra S) (oppAlgebra T) :=
  let MT := restrictScalars (tensorInclLeft (oppAlgebra T) S) (toTensorModule T S M)
  letI lmod : Module (oppAlgebra S).A M.rightModule.M :=
    Module.compHom M.rightModule.M (oppLeftActionRingHom M.rightModule)
  letI lmod' : Module (oppAlgebra S).A MT.M := lmod
  haveI htower : IsScalarTower R (oppAlgebra S).A MT.M := ⟨fun r a x ↦ by
    change oppLeftActionRingHom M.rightModule (r • a) x = r • oppLeftActionRingHom M.rightModule a x
    induction a using DirectSum.Decomposition.inductionOn (oppAlgebra S).grading with
    | zero => simp
    | add u v hu hv =>
      simp only [smul_add, map_add, LinearMap.add_apply, hu, hv]
    | @homogeneous m a =>
      induction x using DirectSum.Decomposition.inductionOn M.rightModule.grading with
      | zero => simp
      | add u v hu hv => simp only [map_add, smul_add, hu, hv]
      | @homogeneous n x =>
        rw [oppLeftActionRingHom_apply_mem M.rightModule (Submodule.smul_mem _ r a.2) x.2,
          oppLeftActionRingHom_apply_mem M.rightModule a.2 x.2, map_smul, op_smul, smul_assoc,
          smul_comm (((m * n).negOnePow : ℤ) : R) r]⟩
  bimoduleOfAction MT
    (fun m n a x ha hx ↦ by
      change oppLeftActionRingHom M.rightModule a x ∈ M.rightModule.grading (m + n)
      rw [oppLeftActionRingHom_apply_mem M.rightModule ha hx, add_comm]
      exact Submodule.smul_mem _ _ (M.rightModule.smul_mem n m x _ hx
        (((opposite R S).mem_grading_iff m a).1 ha)))
    (fun m n a x ha hx ↦ by
      change M.rightModule.d (oppLeftActionRingHom M.rightModule a x) =
        oppLeftActionRingHom M.rightModule ((oppAlgebra S).d a) x +
          (m.negOnePow : ℤ) • oppLeftActionRingHom M.rightModule a (M.rightModule.d x)
      have haS : (opposite R S).equiv a ∈ S.grading m := ((opposite R S).mem_grading_iff m a).1 ha
      have hda : (oppAlgebra S).d a ∈ (oppAlgebra S).grading (m + 1) := (oppAlgebra S).d_mem m a ha
      have hdaS : (opposite R S).equiv ((oppAlgebra S).d a) = S.d ((opposite R S).equiv a) := by
        apply (rev S).injective
        change (rev S) ((rev S).symm ((oppAlgebra S).d a)) = rev S (S.d ((rev S).symm a))
        rw [LinearEquiv.apply_symm_apply, rev_d S, LinearEquiv.apply_symm_apply]
      rw [oppLeftActionRingHom_apply_mem M.rightModule ha hx,
        oppLeftActionRingHom_apply_mem M.rightModule hda hx,
        oppLeftActionRingHom_apply_mem M.rightModule ha (M.rightModule.d_mem n x hx),
        map_smul, M.rightModule.leibniz n m x _ hx haS, smul_add, hdaS]
      simp only [Int.cast_smul_eq_zsmul, smul_smul]
      rw [add_comm]
      refine congrArg₂ (· + ·) (congrArg (· • _) ?_) (congrArg (· • _) ?_)
      · simp only [← Units.val_mul, ← Int.negOnePow_add]
        exact twistBim_negOnePow_eq_of_even ⟨0, by ring⟩
      · simp only [← Units.val_mul, ← Int.negOnePow_add]
        exact twistBim_negOnePow_eq_of_even ⟨-m, by ring⟩)
    (fun a b x ↦ by
      change oppLeftActionRingHom M.rightModule a
          (tensorActionApply T S M (GradedTensorProduct.includeLeft (oppAlgebra T).grading S.grading b) x) =
        tensorActionApply T S M (GradedTensorProduct.includeLeft (oppAlgebra T).grading S.grading b)
          (oppLeftActionRingHom M.rightModule a x)
      induction a using DirectSum.Decomposition.inductionOn (oppAlgebra S).grading with
      | zero => simp [map_zero, tensorActionApply_zero_right]
      | add a₁ a₂ h₁ h₂ =>
        simp only [map_add, LinearMap.add_apply, tensorActionApply_add_right, h₁, h₂]
      | @homogeneous m a =>
        induction b using DirectSum.Decomposition.inductionOn (oppAlgebra T).grading with
        | zero => simp [map_zero, tensorActionApply_zero]
        | add b₁ b₂ h₁ h₂ =>
          rw [map_add, tensorActionApply_add, tensorActionApply_add, map_add, h₁, h₂]
        | @homogeneous q b =>
          induction x using DirectSum.Decomposition.inductionOn M.rightModule.grading with
          | zero => simp [map_zero, tensorActionApply_zero_right]
          | add x₁ x₂ h₁ h₂ =>
            simp only [tensorActionApply_add_right, map_add, h₁, h₂]
          | @homogeneous p x =>
            have haS : (opposite R S).equiv a.1 ∈ S.grading m :=
              ((opposite R S).mem_grading_iff m a.1).1 a.2
            have hxa : op ((opposite R S).equiv a.1) • x.1 ∈ M.rightModule.grading (p + m) :=
              M.rightModule.smul_mem p m x.1 _ x.2 haS
            have hbx : tensorActionApply T S M
                (GradedTensorProduct.includeLeft (oppAlgebra T).grading S.grading b.1) x.1 ∈
                M.rightModule.grading (p + q) := by
              have h := MT.smul_mem p q x.1 b.1 x.2 b.2
              exact h
            have hsmul_r : ∀ (c : ℤ) (y : M.rightModule.M),
                tensorActionApply T S M
                  (GradedTensorProduct.includeLeft (oppAlgebra T).grading S.grading b.1) (c • y) =
                c • tensorActionApply T S M
                  (GradedTensorProduct.includeLeft (oppAlgebra T).grading S.grading b.1) y :=
              fun c y ↦ map_zsmul
                (AddMonoidHom.mk' (tensorActionApply T S M
                  (GradedTensorProduct.includeLeft (oppAlgebra T).grading S.grading b.1))
                  (fun u v ↦ tensorActionApply_add_right T S M _ u v)) c y
            rw [oppLeftActionRingHom_apply_mem M.rightModule a.2 hbx,
              oppLeftActionRingHom_apply_mem M.rightModule a.2 x.2,
              Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, hsmul_r,
              tensorActionApply_includeLeft T S M b x,
              tensorActionApply_includeLeft T S M b ⟨_, hxa⟩,
              Units.smul_def, Units.smul_def, smul_comm (op _), smul_smul, smul_smul]
            have hcomm := DifferentialGraded.leftActionTotal_commutes T S M.rightModule
              M.leftAction.val M.leftAction.property
              ⟨(rev T).symm b.1, ((opposite R T).mem_grading_iff q b.1).1 b.2⟩
              ⟨(opposite R S).equiv a.1, haS⟩ x.1
            exact congrArg₂ (· • ·) (by
              simp only [← Units.val_mul, ← Int.negOnePow_add]
              exact twistBim_negOnePow_eq_of_even ⟨0, by ring⟩) hcomm.symm)

private lemma oppBim_leftAction_eq {T S : DifferentialGradedAlgebra.{0, 0} R} (M : Bimodule T S)
    {m p : ℤ} (a : (oppAlgebra S).grading m) (x : (oppBim M).rightModule.grading p) :
    leftActionTotal (oppAlgebra S) (oppAlgebra T) (oppBim M).rightModule (oppBim M).leftAction.val a.1 x.1 =
      oppLeftActionRingHom M.rightModule a.1 x.1 := by
  rw [leftActionTotal_apply (oppAlgebra S) (oppAlgebra T) (oppBim M).rightModule (oppBim M).leftAction.val m a,
    totalizeCochain_apply_of_eq (oppAlgebra T) (oppBim M).rightModule m p (p + m) (by omega) _ x]
  letI lmod : Module (oppAlgebra S).A (restrictScalars (tensorInclLeft (oppAlgebra T) S) (toTensorModule T S M)).M :=
    Module.compHom M.rightModule.M (oppLeftActionRingHom M.rightModule)
  haveI htower : IsScalarTower R (oppAlgebra S).A
      (restrictScalars (tensorInclLeft (oppAlgebra T) S) (toTensorModule T S M)).M := ⟨fun r a y ↦ by
    change oppLeftActionRingHom M.rightModule (r • a) y = r • oppLeftActionRingHom M.rightModule a y
    induction a using DirectSum.Decomposition.inductionOn (oppAlgebra S).grading with
    | zero => simp
    | add u v hu hv => simp only [smul_add, map_add, LinearMap.add_apply, hu, hv]
    | @homogeneous q a =>
      induction y using DirectSum.Decomposition.inductionOn M.rightModule.grading with
      | zero => simp
      | add u v hu hv => simp only [map_add, smul_add, hu, hv]
      | @homogeneous n y =>
        rw [oppLeftActionRingHom_apply_mem M.rightModule (Submodule.smul_mem _ r a.2) y.2,
          oppLeftActionRingHom_apply_mem M.rightModule a.2 y.2, map_smul, MulOpposite.op_smul,
          smul_assoc, smul_comm (((q * n).negOnePow : ℤ) : R) r]⟩
  exact congrArg Subtype.val (LeftModule.leftAction_apply (oppAlgebra S)
    (leftModuleOfAction (restrictScalars (tensorInclLeft (oppAlgebra T) S) (toTensorModule T S M)) _ _)
    (oppBim M).rightModule.toCochainComplex (Iso.refl _) m p a x)

/-- Copying `derivedTensorRegularOppIso` for an arbitrary bimodule `N : Bimodule A B` whose
plain tensor product preserves quasi-isomorphisms. -/
def derivedTensorIsoOfPreservesQI {A B : DifferentialGradedAlgebra.{0, 0} R} (N : Bimodule A B)
    (hN : ∀ {X X' : DifferentialGradedModule.{0, 0, 0} A} (f : X ⟶ X'),
      QuasiIso ((forgetToCochainComplex A).map f) →
      QuasiIso ((forgetToCochainComplex B).map ((tensorCompFunctor N).map f)))
    (Y : DifferentialGradedModule.{0, 0, 0} A) :
    (derivedTensorFunctor N).obj ((toDerivedCategory' A).obj Y) ≅
      (toDerivedCategory' B).obj (tensorObj N Y) := by
  haveI : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj Y)) := by
    obtain ⟨P, q, hq, ⟨hP_filt⟩⟩ := exists_propertyP_resolution A Y
    haveI : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj P)) :=
      isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal _ _
        (leftOrthogonal_acyclic_of_propertyP hP_filt)
    haveI : IsIso ((toDerivedCategory' A).map q) :=
      (isIso_q_map_toHomotopyCategory_map_iff A q).mpr hq
    haveI : IsIso ((quasiIsomorphisms' B).Q.map
        ((toHomotopyCategory B).map ((tensorCompFunctor N).map q))) :=
      (isIso_q_map_toHomotopyCategory_map_iff B _).mpr (hN q hq)
    have hnat := (derivedTensorFunctorCounit N).naturality ((toHomotopyCategory A).map q)
    haveI : IsIso (((quasiIsomorphisms' A).Q ⋙ derivedTensorFunctor N).map
          ((toHomotopyCategory A).map q) ≫
        (derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj Y)) := by
      rw [hnat]
      have hsq : (tensorHomotopyFunctor N).map ((toHomotopyCategory A).map q) ≫
            (tensorCompFunctor_quotient N).inv.app Y =
          (tensorCompFunctor_quotient N).inv.app P ≫
          (toHomotopyCategory B).map ((tensorCompFunctor N).map q) := by
        simpa [Functor.comp_map] using (tensorCompFunctor_quotient N).inv.naturality q
      rw [Functor.comp_map]
      haveI : IsIso ((quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).inv.app P)) :=
        Functor.map_isIso _ _
      haveI : IsIso ((quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).inv.app Y)) :=
        Functor.map_isIso _ _
      haveI : IsIso ((quasiIsomorphisms' B).Q.map
          ((tensorHomotopyFunctor N).map ((toHomotopyCategory A).map q))) := by
        have hq2 := congrArg (quasiIsomorphisms' B).Q.map hsq
        simp only [Functor.map_comp] at hq2
        haveI : IsIso ((quasiIsomorphisms' B).Q.map
              ((tensorHomotopyFunctor N).map ((toHomotopyCategory A).map q)) ≫
            (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).inv.app Y)) := by
          rw [hq2]; exact IsIso.comp_isIso
        exact IsIso.of_isIso_comp_right _
          ((quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).inv.app Y))
      exact IsIso.comp_isIso
    haveI : IsIso (((quasiIsomorphisms' A).Q ⋙ derivedTensorFunctor N).map
        ((toHomotopyCategory A).map q)) := by
      have hq' : IsIso ((toDerivedCategory' A).map q) := (isIso_q_map_toHomotopyCategory_map_iff A q).mpr hq
      exact Functor.map_isIso (derivedTensorFunctor N) ((toDerivedCategory' A).map q)
    exact IsIso.of_isIso_comp_left
      (((quasiIsomorphisms' A).Q ⋙ derivedTensorFunctor N).map ((toHomotopyCategory A).map q)) _
  exact asIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj Y)) ≪≫
    (quasiIsomorphisms' B).Q.mapIso ((tensorCompFunctor_quotient N).symm.app Y)

/-- When `M.rightModule` is K-projective over `S`, `tensorCompFunctor (oppBim M)` preserves
quasi-isomorphisms. -/
lemma oppBim_tensorPreservesQI {T S : DifferentialGradedAlgebra.{0, 0} R} (M : Bimodule T S)
    (hM : (acyclic' S).leftOrthogonal ((toHomotopyCategory S).obj M.rightModule))
    {Y Y' : DifferentialGradedModule.{0, 0, 0} (oppAlgebra S)} (f : Y ⟶ Y')
    (hf : QuasiIso ((forgetToCochainComplex (oppAlgebra S)).map f)) :
    QuasiIso ((forgetToCochainComplex (oppAlgebra T)).map ((tensorCompFunctor (oppBim M)).map f)) := by
  let ψ := baseHom (oppAlgebra T)
  let N := compTensor (oppBim M) (regularRight ψ)
  let eB : N ≅ flip M.rightModule :=
    let eR : N.rightModule ≅ (flip M.rightModule).rightModule :=
      let M₁ := (restrictScalarsFunctor ψ).obj (oppBim M).rightModule
      let M₂ := (flip M.rightModule).rightModule
      let idM : M₁ ≅ M₂ :=
        { hom :=
            { toFun := (LinearMap.id : M.rightModule.M →ₗ[R] M.rightModule.M)
              map_smul := fun b r ↦ by
                let r0 : R := r
                have hr : r = r0 • (1 : (degreeZero R R).A) := ((smul_eq_mul r0 1).trans (mul_one r0)).symm
                let b1 : M₁.M := b; let b2 : M₂.M := b
                letI : Module (degreeZero R R).Aᵐᵒᵖ M₁.M := M₁.rmodule
                letI : Module (degreeZero R R).Aᵐᵒᵖ M₂.M := M₂.rmodule
                change MulOpposite.op r • b1 = MulOpposite.op r • b2
                rw [hr, MulOpposite.op_smul, M₁.isScalarTower.smul_assoc, M₂.isScalarTower.smul_assoc,
                  MulOpposite.op_one, one_smul, one_smul]
              map_grading := fun _ _ h ↦ h
              map_d := LinearMap.ext fun _ ↦ rfl }
          inv :=
            { toFun := (LinearMap.id : M.rightModule.M →ₗ[R] M.rightModule.M)
              map_smul := fun b r ↦ by
                let r0 : R := r
                have hr : r = r0 • (1 : (degreeZero R R).A) := ((smul_eq_mul r0 1).trans (mul_one r0)).symm
                let b1 : M₁.M := b; let b2 : M₂.M := b
                letI : Module (degreeZero R R).Aᵐᵒᵖ M₁.M := M₁.rmodule
                letI : Module (degreeZero R R).Aᵐᵒᵖ M₂.M := M₂.rmodule
                change MulOpposite.op r • b2 = MulOpposite.op r • b1
                rw [hr, MulOpposite.op_smul, M₁.isScalarTower.smul_assoc, M₂.isScalarTower.smul_assoc,
                  MulOpposite.op_one, one_smul, one_smul]
              map_grading := fun _ _ h ↦ h
              map_d := LinearMap.ext fun _ ↦ rfl }
          hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)
          inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl) }
      tensorRegularRightIso ψ (oppBim M).rightModule ≪≫ idM
    have hact_eq : ∀ (m : ℤ) (a : (oppAlgebra S).grading m) (x : N.rightModule.M),
        eR.hom.toFun (leftActionTotal (oppAlgebra S) (degreeZero R R) N.rightModule N.leftAction.val a.1 x) =
          leftActionTotal (oppAlgebra S) (degreeZero R R) (flip M.rightModule).rightModule
            (flip M.rightModule).leftAction.val a.1 (eR.hom.toFun x) := fun m a x ↦
      LinearMap.congr_fun (tensorObj_linearMap_ext (regularRight ψ) (oppBim M).rightModule
        (eR.hom.toFun.comp (leftActionTotal (oppAlgebra S) (degreeZero R R) N.rightModule N.leftAction.val a.1))
        ((leftActionTotal (oppAlgebra S) (degreeZero R R) (flip M.rightModule).rightModule
          (flip M.rightModule).leftAction.val a.1).comp eR.hom.toFun) fun b s ↦ by
          change (tensorRegularRightIso ψ (oppBim M).rightModule).hom.toFun
            (leftActionTotal (oppAlgebra S) (degreeZero R R) N.rightModule N.leftAction.val a.1
              (pureT (J := regularRight ψ) (oppBim M).rightModule b s)) =
            leftActionTotal (oppAlgebra S) (degreeZero R R) (flip M.rightModule).rightModule
              (flip M.rightModule).leftAction.val a.1
              ((tensorRegularRightIso ψ (oppBim M).rightModule).hom.toFun
                (pureT (J := regularRight ψ) (oppBim M).rightModule b s))
          rw [compTensor_leftActionTotal_tensorPure, tensorRegularRightIso_hom_pure,
            tensorRegularRightIso_hom_pure]
          have hL_eq : ∀ y : (oppBim M).rightModule.M,
              leftActionTotal (oppAlgebra S) (oppAlgebra T) (oppBim M).rightModule (oppBim M).leftAction.val a.1 y =
              leftActionTotal (oppAlgebra S) (degreeZero R R) (flip M.rightModule).rightModule
                (flip M.rightModule).leftAction.val a.1 y := fun y ↦ by
            induction y using DirectSum.Decomposition.inductionOn M.rightModule.grading with
            | zero => simp
            | add u v hu hv => simp only [map_add, hu, hv]
            | @homogeneous q y =>
              rw [oppBim_leftAction_eq M a y,
                leftActionTotal_eq_action_v (flip M.rightModule) a y,
                flip_leftAction M.rightModule a y]
          let sT : (oppAlgebra T).A := s
          change op sT • leftActionTotal (oppAlgebra S) (oppAlgebra T) (oppBim M).rightModule
              (oppBim M).leftAction.val a.1 b =
            leftActionTotal (oppAlgebra S) (degreeZero R R) (flip M.rightModule).rightModule
              (flip M.rightModule).leftAction.val a.1 (op sT • b)
          rw [← hL_eq (op sT • b)]
          induction sT using DirectSum.Decomposition.inductionOn (oppAlgebra T).grading with
          | zero => simp [MulOpposite.op_zero, zero_smul, map_zero]
          | add s₁ s₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
          | @homogeneous q sT =>
            exact (DifferentialGraded.leftActionTotal_commutes (oppAlgebra S) (oppAlgebra T)
              (oppBim M).rightModule (oppBim M).leftAction.val (oppBim M).leftAction.property a sT b).symm) x
    { hom :=
        { rightHom := eR.hom
          map_left := fun m p a x ↦ by
            rw [← leftActionTotal_eq_action_v N a x,
              ← leftActionTotal_eq_action_v (flip M.rightModule) a (eR.hom.gradedMap p x)]
            exact hact_eq m a x.1 }
      inv :=
        { rightHom := eR.inv
          map_left := fun m p a y ↦ by
            have hinv : ∀ w, eR.hom.toFun (eR.inv.toFun w) = w := fun w ↦
              LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun eR.inv_hom_id) w
            have hinj : ∀ {u v : N.rightModule.M}, eR.hom.toFun u = eR.hom.toFun v → u = v := fun huv ↦ by
              have h := congrArg eR.inv.toFun huv
              have hc : ∀ w, eR.inv.toFun (eR.hom.toFun w) = w := fun w ↦
                LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun eR.hom_inv_id) w
              rwa [hc, hc] at h
            apply hinj
            rw [← leftActionTotal_eq_action_v N a (eR.inv.gradedMap p y),
              ← leftActionTotal_eq_action_v (flip M.rightModule) a y, hact_eq m a]
            change eR.hom.toFun (eR.inv.toFun _) = _
            rw [hinv, show eR.hom.toFun (eR.inv.gradedMap p y).1 = y.1 from hinv y.1] }
      hom_inv_id := Bimodule.Hom.ext eR.hom_inv_id
      inv_hom_id := Bimodule.Hom.ext eR.inv_hom_id }
  let uMod (Z : DifferentialGradedModule.{0, 0, 0} (oppAlgebra S)) : Bimodule S (degreeZero R R) :=
    restrictLeft (AntiHom.doubleRev S) (flip Z)
  have huf_smul : ∀ (Z : DifferentialGradedModule.{0, 0, 0} (oppAlgebra S))
      (a : (oppAlgebra S).A) (x : (flipModule (uMod Z)).M),
      (flipUnderlying (uMod Z) (op a • x) : Z.M) =
        @HSMul.hSMul _ Z.M Z.M (@instHSMul _ _ Z.rmodule.toSMul) (op a) (flipUnderlying (uMod Z) x) := fun Z a x ↦ by
    induction a using DirectSum.Decomposition.inductionOn (oppAlgebra S).grading with
    | zero => simp only [MulOpposite.op_zero, zero_smul, map_zero]
    | add a₁ a₂ h₁ h₂ => rw [MulOpposite.op_add, add_smul, map_add, h₁, h₂, add_smul]
    | @homogeneous m a =>
      induction x using DirectSum.Decomposition.inductionOn (flipModule (uMod Z)).grading with
      | zero => simp only [smul_zero, map_zero]
      | add x₁ x₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
      | @homogeneous n x =>
        have hx' : flipUnderlying (uMod Z) x.1 ∈ Z.grading n :=
          (flipUnderlying_grading (uMod Z) n x.1).1 x.2
        have haS : (opposite R S).equiv a.1 ∈ S.grading m :=
          ((opposite R S).mem_grading_iff m a.1).1 a.2
        have h := flipUnderlying_action' (uMod Z) a.2 x.2
        have hlu : leftActionTotal S (degreeZero R R) (uMod Z).rightModule (uMod Z).leftAction.val
            ((opposite R S).equiv a.1) (flipUnderlying (uMod Z) x.1) =
            oppLeftActionRingHom Z ((AntiHom.doubleRev S).toAlgebraHom ((opposite R S).equiv a.1))
              (flipUnderlying (uMod Z) x.1) := by
          rw [leftActionTotal_eq_action_v (uMod Z) (⟨_, haS⟩ : S.grading m)
            (⟨_, hx'⟩ : (uMod Z).rightModule.grading n), Bimodule.restrictLeft_action]
          exact flip_leftAction Z ((AntiHom.doubleRev S).gradingMap m ⟨_, haS⟩)
            (⟨_, hx'⟩ : (flip Z).rightModule.grading n)
        rw [hlu] at h
        refine h.trans ?_
        have hdr : (opposite R (oppAlgebra S)).equiv
            ((AntiHom.doubleRev S).toAlgebraHom ((opposite R S).equiv a.1)) = a.1 := by
          change (rev (oppAlgebra S)).symm (rev (oppAlgebra S) (rev S ((rev S).symm a.1))) = a.1
          simp
        rw [oppLeftActionRingHom_apply_mem Z ((AntiHom.doubleRev S).map_grading m _ haS) hx',
          hdr, smul_smul, elc_negOnePowR_sq, one_smul]
  let ufIso (Z : DifferentialGradedModule.{0, 0, 0} (oppAlgebra S)) : flipModule (uMod Z) ≅ Z :=
    { hom :=
        { toFun := (flipUnderlying (uMod Z)).toLinearMap
          map_smul := fun x a ↦ huf_smul Z a x
          map_grading := fun n x hx ↦ (flipUnderlying_grading (uMod Z) n x).1 hx
          map_d := LinearMap.ext fun x ↦ flipUnderlying_d (uMod Z) x }
      inv :=
        { toFun := (flipUnderlying (uMod Z)).symm.toLinearMap
          map_smul := fun y a ↦ by
            let e : (flipModule (uMod Z)).M ≃ₗ[R] Z.M := flipUnderlying (uMod Z)
            apply e.injective
            change e (e.symm (op a • y)) = e (op a • e.symm y)
            rw [e.apply_symm_apply]
            exact ((huf_smul Z a (e.symm y)).trans
              (congrArg (@HSMul.hSMul _ Z.M Z.M (@instHSMul _ _ Z.rmodule.toSMul) (op a))
                (e.apply_symm_apply y))).symm
          map_grading := fun n y hy ↦ flipUnderlying_symm_grading (uMod Z) hy
          map_d := LinearMap.ext fun y ↦ (flipUnderlying_symm_d (uMod Z) y).symm }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ (flipUnderlying (uMod Z)).symm_apply_apply x)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ (flipUnderlying (uMod Z)).apply_symm_apply y) }
  let uMap : uMod Y ⟶ uMod Y' :=
    { rightHom := (flipMap f).rightHom
      map_left := fun n p a x ↦ (flipMap f).map_left n p ((AntiHom.doubleRev S).gradingMap n a) x }
  have huMap_qi : QuasiIso ((forgetToCochainComplex (degreeZero R R)).map uMap.rightHom) := by
    have h := restrictScalarsHom_toCochainMap (baseHom (oppAlgebra S)) f
    change QuasiIso (restrictScalarsHom (baseHom (oppAlgebra S)) f).toCochainMap
    rwa [h]
  have hplain : QuasiIso ((forgetToCochainComplex (degreeZero R R)).map
      (tensorHomOfBimoduleHom uMap M.rightModule)) := by
    haveI : IsIso (derivedTensorNatTrans uMap) := tensor_inverts_quasiIso S (degreeZero R R) uMap huMap_qi
    have hc (K : Bimodule S (degreeZero R R)) : IsIso ((derivedTensorFunctorCounit K).app
        ((toHomotopyCategory S).obj M.rightModule)) :=
      isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal K _ hM
    haveI := hc (uMod Y); haveI := hc (uMod Y')
    haveI : IsIso ((derivedTensorFunctorCounit (uMod Y)).app ((toHomotopyCategory S).obj M.rightModule) ≫
        (ordinaryTensorNatTrans uMap).app ((toHomotopyCategory S).obj M.rightModule)) := by
      rw [← derivedTensorNatTrans_app_comp_counit]; infer_instance
    haveI hord : IsIso ((ordinaryTensorNatTrans uMap).app ((toHomotopyCategory S).obj M.rightModule)) :=
      IsIso.of_isIso_comp_left ((derivedTensorFunctorCounit (uMod Y)).app ((toHomotopyCategory S).obj M.rightModule)) _
    rw [← isIso_q_map_toHomotopyCategory_map_iff (degreeZero R R) (tensorHomOfBimoduleHom uMap M.rightModule)]
    rw [ordinaryTensorNatTrans_app, tensorHomotopyNatTrans_app, Functor.map_comp, Functor.map_comp] at hord
    haveI : IsIso ((quasiIsomorphisms' (degreeZero R R)).Q.map
        ((toHomotopyCategory (degreeZero R R)).map ((tensorModuleNatTrans uMap).app M.rightModule)) ≫
        (quasiIsomorphisms' (degreeZero R R)).Q.map ((tensorCompFunctor_quotient (uMod Y')).hom.app M.rightModule)) :=
      IsIso.of_isIso_comp_left ((quasiIsomorphisms' (degreeZero R R)).Q.map
        ((tensorCompFunctor_quotient (uMod Y)).inv.app M.rightModule)) _
    exact IsIso.of_isIso_comp_right
      ((quasiIsomorphisms' (degreeZero R R)).Q.map
        ((toHomotopyCategory (degreeZero R R)).map ((tensorModuleNatTrans uMap).app M.rightModule)))
      ((quasiIsomorphisms' (degreeZero R R)).Q.map ((tensorCompFunctor_quotient (uMod Y')).hom.app M.rightModule))
  let eBT (Z : DifferentialGradedModule.{0, 0, 0} (oppAlgebra S)) :
      tensorObj N Z ≅ tensorObj (flip M.rightModule) Z :=
    { hom := (tensorModuleNatTrans eB.hom).app Z
      inv := (tensorModuleNatTrans eB.inv).app Z
      hom_inv_id := DifferentialGradedModule.Hom.ext (tensorObj_linearMap_ext N Z _ _ fun z x ↦ by
        change (tensorHomOfBimoduleHom eB.inv Z).toFun ((tensorHomOfBimoduleHom eB.hom Z).toFun
          (pureT (J := N) Z z x)) = pureT (J := N) Z z x
        rw [tensorHomOfBimoduleHom_pure, tensorHomOfBimoduleHom_pure]
        exact congrArg (pureT (J := N) Z z)
          (LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun
            (congrArg Bimodule.Hom.rightHom eB.hom_inv_id)) x))
      inv_hom_id := DifferentialGradedModule.Hom.ext (tensorObj_linearMap_ext (flip M.rightModule) Z _ _ fun z x ↦ by
        change (tensorHomOfBimoduleHom eB.hom Z).toFun ((tensorHomOfBimoduleHom eB.inv Z).toFun
          (pureT (J := flip M.rightModule) Z z x)) = pureT (J := flip M.rightModule) Z z x
        rw [tensorHomOfBimoduleHom_pure, tensorHomOfBimoduleHom_pure]
        exact congrArg (pureT (J := flip M.rightModule) Z z)
          (LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun
            (congrArg Bimodule.Hom.rightHom eB.inv_hom_id)) x)) }
  let iso (Z : DifferentialGradedModule.{0, 0, 0} (oppAlgebra S)) :
      restrictScalars ψ (tensorObj (oppBim M) Z) ≅ tensorObj (uMod Z) M.rightModule :=
    (tensorRegularRightIso ψ (tensorObj (oppBim M) Z)).symm ≪≫
      (assocIso (oppBim M) (regularRight ψ) Z).symm ≪≫
      eBT Z ≪≫
      (tensorCompFunctor (flip M.rightModule)).mapIso (ufIso Z).symm ≪≫
      (tensorFlipIso (uMod Z) M.rightModule).symm
  have hnat : restrictScalarsHom ψ ((tensorCompFunctor (oppBim M)).map f) ≫ (iso Y').hom =
      (iso Y).hom ≫ tensorHomOfBimoduleHom uMap M.rightModule := by
    have h1 := (tensorRegularRightNatIso ψ).inv.naturality ((tensorCompFunctor (oppBim M)).map f)
    have h2 := (tensorCompFunctorAssocIso (oppBim M) (regularRight ψ)).inv.naturality f
    have h3 := (tensorModuleNatTrans eB.hom).naturality f
    have h4 : (tensorCompFunctor (flip M.rightModule)).map f ≫
          ((tensorCompFunctor (flip M.rightModule)).mapIso (ufIso Y').symm).hom ≫
          (tensorFlipIso (uMod Y') M.rightModule).inv =
        ((tensorCompFunctor (flip M.rightModule)).mapIso (ufIso Y).symm).hom ≫
          (tensorFlipIso (uMod Y) M.rightModule).inv ≫
          tensorHomOfBimoduleHom uMap M.rightModule := by
      refine tensorObj_hom_ext' (flip M.rightModule) Y _ _ fun y x ↦ ?_
      change (phi (uMod Y') M.rightModule).toFun (((tensorCompFunctor (flip M.rightModule)).map (ufIso Y').inv).toFun
          (((tensorCompFunctor (flip M.rightModule)).map f).toFun (pureT (J := flip M.rightModule) Y y x))) =
        (tensorHomOfBimoduleHom uMap M.rightModule).toFun ((phi (uMod Y) M.rightModule).toFun
          (((tensorCompFunctor (flip M.rightModule)).map (ufIso Y).inv).toFun
            (pureT (J := flip M.rightModule) Y y x)))
      rw [tensorCompFunctor_map_pure', tensorCompFunctor_map_pure', tensorCompFunctor_map_pure']
      induction y using DirectSum.Decomposition.inductionOn Y.grading with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | @homogeneous q y =>
        induction x using DirectSum.Decomposition.inductionOn M.rightModule.grading with
        | zero => simp
        | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | @homogeneous p x =>
          rw [phi_pure, phi_pure]
          change phiLinear (uMod Y') M.rightModule ((flipUnderlying (uMod Y')).symm (f.toFun y.1)) x.1 =
            (tensorHomOfBimoduleHom uMap M.rightModule).toFun
              (phiLinear (uMod Y) M.rightModule ((flipUnderlying (uMod Y)).symm y.1) x.1)
          rw [phiLinear_apply_mem (uMod Y') M.rightModule (flipUnderlying_symm_grading _ (f.map_grading q _ y.2)) x.2,
            phiLinear_apply_mem (uMod Y) M.rightModule (flipUnderlying_symm_grading _ y.2) x.2,
            tensorPureFlip_apply, tensorPureFlip_apply, LinearEquiv.apply_symm_apply,
            LinearEquiv.apply_symm_apply, map_smul]
          exact congrArg _ (tensorHomOfBimoduleHom_pure uMap M.rightModule x.1 y.1).symm
    dsimp only [iso, eBT, Iso.trans_hom, Iso.symm_hom]
    simp only [Category.assoc] at h1 h2 h3 h4 ⊢
    have h1' : restrictScalarsHom ψ ((tensorCompFunctor (oppBim M)).map f) ≫
          (tensorRegularRightIso ψ (tensorObj (oppBim M) Y')).inv =
        (tensorRegularRightIso ψ (tensorObj (oppBim M) Y)).inv ≫
          (tensorCompFunctor (regularRight ψ)).map ((tensorCompFunctor (oppBim M)).map f) := h1
    have h2' : (tensorCompFunctor (regularRight ψ)).map ((tensorCompFunctor (oppBim M)).map f) ≫
          (assocIso (oppBim M) (regularRight ψ) Y').inv =
        (assocIso (oppBim M) (regularRight ψ) Y).inv ≫ (tensorCompFunctor N).map f := h2
    rw [← Category.assoc (restrictScalarsHom ψ _), h1', Category.assoc,
      ← Category.assoc ((tensorCompFunctor (regularRight ψ)).map _), h2', Category.assoc,
      ← Category.assoc ((tensorCompFunctor N).map _), h3, Category.assoc, h4]
  have harr : Arrow.mk (restrictScalarsHom ψ ((tensorCompFunctor (oppBim M)).map f)) ≅
      Arrow.mk (tensorHomOfBimoduleHom uMap M.rightModule) :=
    Arrow.isoMk (iso Y) (iso Y') hnat.symm
  have hqr := (quasiIso_iff_of_arrow_mk_iso _ _
    ((forgetToCochainComplex (degreeZero R R)).mapArrow.mapIso harr)).2 hplain
  have hcoch := restrictScalarsHom_toCochainMap ψ ((tensorCompFunctor (oppBim M)).map f)
  change QuasiIso ((tensorCompFunctor (oppBim M)).map f).toCochainMap
  rwa [← hcoch]

/-- A retract of a K-projective right DG `A`-module is K-projective. -/
lemma kProj_of_retract {A : DifferentialGradedAlgebra.{0, 0} R}
    {P Q : DifferentialGradedModule.{0, 0, 0} A}
    (i : P ⟶ Q) (r : Q ⟶ P) (hir : i ≫ r = 𝟙 P)
    (hQ : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj Q)) :
    (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P) := by
  intro X f hX
  have h0 : (toHomotopyCategory A).map r ≫ f = 0 := hQ ((toHomotopyCategory A).map r ≫ f) hX
  calc f = (toHomotopyCategory A).map (𝟙 P) ≫ f := by rw [CategoryTheory.Functor.map_id, Category.id_comp]
    _ = (toHomotopyCategory A).map i ≫ ((toHomotopyCategory A).map r ≫ f) := by
        rw [← hir, CategoryTheory.Functor.map_comp, Category.assoc]
    _ = 0 := by rw [h0, comp_zero]

/-- Strict isomorphism `idemProj Sᵒᵖ (rev S e) ⊗_{Sᵒᵖ} oppBim M ≅ leftIdemCut M e`. -/
def oppBim_tensor_idemProj_iso {T S : DifferentialGradedAlgebra.{0, 0} R} (M : Bimodule T S)
    (e : S.A) (he0 : e ∈ S.grading 0) (hei : e * e = e) (hed : S.d e = 0)
    (hrei : rev S e * rev S e = rev S e) :
    tensorObj (oppBim M)
        (idemProj (oppAlgebra S) (rev S e) ((rev_mem S 0 e).mpr he0) hrei
          (by rw [← rev_d S, hed, map_zero])) ≅
      leftIdemCut M e he0 hei hed := by
  let re := rev S e
  have hre0 : re ∈ (oppAlgebra S).grading 0 := (rev_mem S 0 e).mpr he0
  have hred : (oppAlgebra S).d re = 0 := by rw [← rev_d S, hed, map_zero]
  let P := idemProj (oppAlgebra S) re hre0 hrei hred
  let Q := leftIdemCut M e he0 hei hed
  let N := oppBim M
  let pure := ((tensorDGFunctor N).pure P).toLinearMap
  let genE : P.M := ⟨fun _ ↦ re, fun _ ↦ hrei⟩
  have hgenE0 : genE ∈ P.grading 0 := fun _ ↦ hre0
  have hact_eq : ∀ (a : (oppAlgebra S).A) (x : N.rightModule.M),
      leftActionTotal (oppAlgebra S) (oppAlgebra T) N.rightModule N.leftAction.val a x =
        oppLeftActionRingHom M.rightModule a x := fun a x ↦ by
    induction a using DirectSum.Decomposition.inductionOn (oppAlgebra S).grading with
    | zero => simp
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | @homogeneous m a =>
      induction x using DirectSum.Decomposition.inductionOn N.rightModule.grading with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | @homogeneous p x => exact oppBim_leftAction_eq M a x
  have hact_re : ∀ x : M.rightModule.M, oppLeftActionRingHom M.rightModule re x = op e • x := fun x ↦ by
    induction x using DirectSum.Decomposition.inductionOn M.rightModule.grading with
    | zero => simp
    | add u v hu hv => rw [map_add, smul_add, hu, hv]
    | @homogeneous p x =>
      rw [oppLeftActionRingHom_apply_mem M.rightModule hre0 x.2]
      change (((0 * p).negOnePow : ℤ) : R) • op ((rev S).symm (rev S e)) • x.1 = op e • x.1
      simp
  let β : BalancedBilinearMap P N Q :=
    { toLinearMap :=
        { toFun := fun a ↦
            { toFun := fun x ↦ ⟨oppLeftActionRingHom M.rightModule (a.1 PUnit.unit) x, by
                change op e • oppLeftActionRingHom M.rightModule (a.1 PUnit.unit) x = _
                rw [← hact_re]
                change (oppLeftActionRingHom M.rightModule re *
                  oppLeftActionRingHom M.rightModule (a.1 PUnit.unit)) x = _
                rw [← map_mul, a.2 PUnit.unit]⟩
              map_add' := fun u v ↦ Subtype.ext (map_add _ u v)
              map_smul' := fun r u ↦ Subtype.ext (map_smul _ r u) }
          map_add' := fun a₁ a₂ ↦ LinearMap.ext fun x ↦ Subtype.ext (by
            change oppLeftActionRingHom M.rightModule (a₁.1 PUnit.unit + a₂.1 PUnit.unit) x = _
            rw [map_add, LinearMap.add_apply]; rfl)
          map_smul' := fun r a ↦ LinearMap.ext fun x ↦ Subtype.ext (by
            change oppLeftActionRingHom M.rightModule (r • a.1 PUnit.unit) x =
              r • oppLeftActionRingHom M.rightModule (a.1 PUnit.unit) x
            rw [← hact_eq, ← hact_eq, map_smul, LinearMap.smul_apply]) }
      map_grading := fun p q a x ↦ by
        change oppLeftActionRingHom M.rightModule (a.1.1 PUnit.unit) x.1 ∈ N.rightModule.grading (p + q)
        rw [← hact_eq, add_comm p q]
        exact leftActionTotal_apply_mem (oppAlgebra S) (oppAlgebra T) N.rightModule N.leftAction.val
          ⟨a.1.1 PUnit.unit, a.2 PUnit.unit⟩ x
      map_d := fun p a x ↦ Subtype.ext (by
        change M.rightModule.d (oppLeftActionRingHom M.rightModule (a.1.1 PUnit.unit) x) =
          oppLeftActionRingHom M.rightModule ((oppAlgebra S).d (a.1.1 PUnit.unit)) x +
            (p.negOnePow : ℤ) • oppLeftActionRingHom M.rightModule (a.1.1 PUnit.unit) (M.rightModule.d x)
        rw [← hact_eq, ← hact_eq, ← hact_eq]
        exact leftActionTotal_leibniz (oppAlgebra S) (oppAlgebra T) N.rightModule N.leftAction.val
          ⟨a.1.1 PUnit.unit, a.2 PUnit.unit⟩ x)
      balance := fun p q n a x s ↦ Subtype.ext (by
        change oppLeftActionRingHom M.rightModule (a.1.1 PUnit.unit * s.1) x.1 =
          oppLeftActionRingHom M.rightModule (a.1.1 PUnit.unit) _
        rw [← hact_eq, ← hact_eq]
        have hcoe : leftActionTotal (oppAlgebra S) (oppAlgebra T) N.rightModule N.leftAction.val s.1 x.1 =
            ((show N.rightModule.grading (q + n) from (N.leftAction.val.action n s).v q (q + n) (by omega) x) : N.rightModule.M) := by
          rw [leftActionTotal_apply, totalizeCochain_apply_of_eq _ _ n q (q + n) (by omega) _ x]; rfl
        rw [← hcoe, leftActionTotal_mul (oppAlgebra S) (oppAlgebra T) N.rightModule N.leftAction.val
            ⟨a.1.1 PUnit.unit, a.2 PUnit.unit⟩ s]
        rw [Module.End.mul_apply, ← leftActionTotal_apply, ← leftActionTotal_apply])
      map_right := fun a x b ↦ Subtype.ext (by
        let ax : N.rightModule.M := oppLeftActionRingHom M.rightModule (a.1 PUnit.unit) x
        change oppLeftActionRingHom M.rightModule (a.1 PUnit.unit) (op b • x) = op b • ax
        dsimp only [ax]
        rw [← hact_eq, ← hact_eq]
        induction a using DirectSum.Decomposition.inductionOn P.grading with
        | zero =>
          change leftActionTotal (oppAlgebra S) (oppAlgebra T) N.rightModule N.leftAction.val
              ((0 : P.M).1 PUnit.unit) _ = _
          rw [show (0 : P.M).1 PUnit.unit = 0 from rfl, map_zero, LinearMap.zero_apply]
          exact (smul_zero (op b : (oppAlgebra T).Aᵐᵒᵖ)).symm
        | add u v hu hv =>
          change leftActionTotal _ _ _ _ (u.1 PUnit.unit + v.1 PUnit.unit) _ =
            op b • leftActionTotal _ _ _ _ (u.1 PUnit.unit + v.1 PUnit.unit) _
          simp only [map_add, LinearMap.add_apply, hu, hv, smul_add]
        | @homogeneous p a =>
          induction b using DirectSum.Decomposition.inductionOn (oppAlgebra T).grading with
          | zero => simp [MulOpposite.op_zero, zero_smul, map_zero]
          | add u v hu hv => simp only [MulOpposite.op_add, add_smul, map_add, hu, hv]
          | @homogeneous q b =>
            exact leftActionTotal_commutes (oppAlgebra S) (oppAlgebra T) N.rightModule
              N.leftAction.val N.leftAction.property ⟨a.1.1 PUnit.unit, a.2 PUnit.unit⟩ b x) }
  let hom := ((tensorDGFunctor N).universal P Q β).choose
  have hhom_pure : ∀ a x, hom.toFun (pure a x) = β.toLinearMap a x :=
    ((tensorDGFunctor N).universal P Q β).choose_spec.1
  let inv : Q ⟶ tensorObj N P :=
    { toFun := pure genE |>.comp (leftIdemCutCarrier M e).subtype
      map_smul := fun y b ↦ ((tensorDGFunctor N).pure P).map_right genE y.1 b
      map_grading := fun n y hy ↦ by
        have h := ((tensorDGFunctor N).pure P).map_grading 0 n ⟨genE, hgenE0⟩ ⟨y.1, hy⟩
        rwa [zero_add] at h
      map_d := LinearMap.ext fun y ↦ by
        have h := ((tensorDGFunctor N).pure P).map_d 0 ⟨genE, hgenE0⟩ y.1
        change (tensorObj N P).d (pure genE y.1) = _ at h
        rw [show P.d genE = 0 from Subtype.ext (funext fun _ ↦ hred),
          map_zero, LinearMap.zero_apply, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
        exact h.symm }
  refine
    { hom := hom
      inv := inv
      hom_inv_id := DifferentialGradedModule.Hom.ext (tensorObj_linearMap_ext N P _ _ fun a x ↦ by
        change pure genE (hom.toFun (pure a x)).1 = pure a x
        rw [hhom_pure a x]
        change pure genE (oppLeftActionRingHom M.rightModule (a.1 PUnit.unit) x) = pure a x
        induction a using DirectSum.Decomposition.inductionOn P.grading with
        | zero =>
          rw [show (0 : P.M).1 PUnit.unit = 0 from rfl, map_zero, LinearMap.zero_apply, map_zero,
            map_zero, LinearMap.zero_apply]
        | add u v hu hv =>
          change pure genE (oppLeftActionRingHom M.rightModule (u.1 PUnit.unit + v.1 PUnit.unit) x) = _
          simp only [map_add, LinearMap.add_apply, hu, hv]
        | @homogeneous p a =>
          induction x using DirectSum.Decomposition.inductionOn N.rightModule.grading with
          | zero => simp
          | add u v hu hv => simp only [map_add, hu, hv]
          | @homogeneous q x =>
            rw [← hact_eq]
            have hcoe : leftActionTotal (oppAlgebra S) (oppAlgebra T) N.rightModule N.leftAction.val
                (a.1.1 PUnit.unit) x.1 =
                ((show N.rightModule.grading (q + p) from
                  (N.leftAction.val.action p ⟨a.1.1 PUnit.unit, a.2 PUnit.unit⟩).v q (q + p) (by omega) x) : N.rightModule.M) := by
              let an : (oppAlgebra S).grading p := ⟨a.1.1 PUnit.unit, a.2 PUnit.unit⟩
              exact (LinearMap.congr_fun (leftActionTotal_apply (oppAlgebra S) (oppAlgebra T)
                N.rightModule N.leftAction.val p an) x.1).trans
                (totalizeCochain_apply_of_eq (oppAlgebra T) N.rightModule p q (q + p) (by omega) _ x)
            rw [hcoe]
            have hb := ((tensorDGFunctor N).pure P).balance 0 q p ⟨genE, hgenE0⟩ x
              ⟨a.1.1 PUnit.unit, a.2 PUnit.unit⟩
            rw [show op (a.1.1 PUnit.unit) • genE = a.1 from Subtype.ext (funext fun u ↦ by
              cases u; exact a.1.2 PUnit.unit)] at hb
            exact hb.symm)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ Subtype.ext (by
        change (hom.toFun (pure genE y.1)).1 = y.1
        rw [hhom_pure genE y.1]
        change oppLeftActionRingHom M.rightModule re y.1 = y.1
        rw [hact_re, y.2])) }

/-- Cut the `(B, A)`-bimodule `regularRight φ` by a closed degree-zero idempotent `eR ∈ B.A` that
commutes with the image of `φ : A → B`. -/
def rightCutRegBim {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (eR : B.A) (he0 : eR ∈ B.grading 0) (hei : eR * eR = eR) (hed : B.d eR = 0)
    (hcomm : ∀ a : A.A, φ.toAlgebraHom a * eR = eR * φ.toAlgebraHom a) : Bimodule B A :=
  let sub : Submodule R B.A :=
    { carrier := { b | b * eR = b }
      zero_mem' := zero_mul eR
      add_mem' := fun hx hy ↦ by change (_ + _) * eR = _; rw [add_mul, hx, hy]
      smul_mem' := fun r _ hx ↦ by change (r • _) * eR = _; rw [smul_mul_assoc, hx] }
  let gr (n : ℤ) : Submodule R sub := (B.grading n).comap sub.subtype
  let piece (n : ℤ) : B.grading n →+ gr n :=
    { toFun := fun b ↦ ⟨⟨b.1 * eR, by change b.1 * eR * eR = b.1 * eR; rw [mul_assoc, hei]⟩, by
        change b.1 * eR ∈ B.grading n
        have h := SetLike.mul_mem_graded b.2 he0; rwa [add_zero] at h⟩
      map_zero' := Subtype.ext (Subtype.ext (zero_mul eR))
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (add_mul _ _ eR)) }
  have hpiece : ∀ d : DirectSum ℤ (fun n ↦ B.grading n),
      (DirectSum.coeAddMonoidHom gr (DirectSum.map piece d) : sub).1 =
        DirectSum.coeAddMonoidHom B.grading d * eR := fun d ↦ by
    induction d using DirectSum.induction_on with
    | zero => simp [zero_mul]
    | of n b => simp [piece]
    | add d₁ d₂ h₁ h₂ => simp only [map_add, Submodule.coe_add, h₁, h₂, add_mul]
  let decomp : DirectSum.Decomposition gr :=
    { decompose' := fun x ↦ DirectSum.map piece (DirectSum.decompose B.grading x.1)
      left_inv := fun x ↦ Subtype.ext (by
        rw [hpiece]
        exact (congrArg (· * eR) ((inferInstance : DirectSum.Decomposition B.grading).left_inv x.1)).trans x.2)
      right_inv := fun d ↦ by
        induction d using DirectSum.induction_on with
        | zero =>
          change DirectSum.map piece (DirectSum.decompose B.grading (0 : B.A)) = 0
          rw [DirectSum.decompose_zero, map_zero]
        | of n x =>
          ext m
          rw [DirectSum.coeAddMonoidHom_of]
          change ((DirectSum.map piece (DirectSum.decompose B.grading x.1.1) m).1 : B.A) = _
          rw [DirectSum.decompose_of_mem B.grading (show x.1.1 ∈ B.grading n from x.2),
            DirectSum.map_of]
          have hx : piece n ⟨x.1.1, x.2⟩ = x := Subtype.ext (Subtype.ext x.1.2)
          rw [hx]
        | add d₁ d₂ h₁ h₂ =>
          change DirectSum.map piece (DirectSum.decompose B.grading
              ((DirectSum.coeAddMonoidHom gr (d₁ + d₂) : sub).1)) = d₁ + d₂
          rw [map_add, Submodule.coe_add, DirectSum.decompose_add, map_add]
          exact congrArg₂ (· + ·) h₁ h₂ }
  let rmod : Module A.Aᵐᵒᵖ sub :=
    { smul := fun a x ↦ ⟨x.1 * φ.toAlgebraHom a.unop, by
        change x.1 * φ.toAlgebraHom a.unop * eR = x.1 * φ.toAlgebraHom a.unop
        rw [mul_assoc, hcomm, ← mul_assoc, x.2]⟩
      one_smul := fun x ↦ Subtype.ext (by change x.1 * φ.toAlgebraHom 1 = x.1; rw [map_one, mul_one])
      mul_smul := fun a b x ↦ Subtype.ext (by
        change x.1 * φ.toAlgebraHom (b.unop * a.unop) = x.1 * φ.toAlgebraHom b.unop * φ.toAlgebraHom a.unop
        rw [map_mul, mul_assoc])
      smul_zero := fun a ↦ Subtype.ext (zero_mul _)
      smul_add := fun a x y ↦ Subtype.ext (add_mul x.1 y.1 _)
      add_smul := fun a b x ↦ Subtype.ext (by
        change x.1 * φ.toAlgebraHom (a.unop + b.unop) = x.1 * φ.toAlgebraHom a.unop + x.1 * φ.toAlgebraHom b.unop
        rw [map_add, mul_add])
      zero_smul := fun x ↦ Subtype.ext (by
        change x.1 * φ.toAlgebraHom 0 = 0; rw [map_zero, mul_zero]) }
  letI : Module A.Aᵐᵒᵖ sub := rmod
  letI : DirectSum.Decomposition gr := decomp
  let RMod : DifferentialGradedModule.{0, 0, 0} A :=
    { M := sub
      rmodule := rmod
      isScalarTower := ⟨fun r a x ↦ Subtype.ext (by
        change x.1 * φ.toAlgebraHom (r • a.unop) = r • (x.1 * φ.toAlgebraHom a.unop)
        rw [map_smul, mul_smul_comm])⟩
      grading := gr
      decomposition := decomp
      smul_mem := fun m n x a hx ha ↦ SetLike.mul_mem_graded hx (φ.map_grading n a ha)
      d :=
        { toFun := fun x ↦ ⟨B.d x.1, by
            change B.d x.1 * eR = B.d x.1
            rw [← dga_d_mul_right_deg0 he0 hed x.1, x.2]⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add B.d _ _)
          map_smul' := fun r _ ↦ Subtype.ext (map_smul B.d r _) }
      d_mem := fun m x hx ↦ B.d_mem m x.1 hx
      d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun B.d_comp_d x.1)
      leibniz := fun m n x a hx ha ↦ Subtype.ext (by
        change B.d (x.1 * φ.toAlgebraHom a) =
          B.d x.1 * φ.toAlgebraHom a + (m.negOnePow : ℤ) • (x.1 * φ.toAlgebraHom (A.d a))
        rw [B.leibniz m n x.1 _ hx (φ.map_grading n a ha), φ.map_d]) }
  letI lmod : Module B.A RMod.M :=
    { smul := fun b x ↦ ⟨b * x.1, by change b * x.1 * eR = b * x.1; rw [mul_assoc, x.2]⟩
      one_smul := fun x ↦ Subtype.ext (one_mul x.1)
      mul_smul := fun a b x ↦ Subtype.ext (mul_assoc a b x.1)
      smul_zero := fun a ↦ Subtype.ext (mul_zero a)
      smul_add := fun a x y ↦ Subtype.ext (mul_add a x.1 y.1)
      add_smul := fun a b x ↦ Subtype.ext (add_mul a b x.1)
      zero_smul := fun x ↦ Subtype.ext (zero_mul x.1) }
  haveI : IsScalarTower R B.A RMod.M := ⟨fun r a x ↦ Subtype.ext (smul_mul_assoc r a x.1)⟩
  bimoduleOfAction RMod
    (fun m n b x hb hx ↦ SetLike.mul_mem_graded hb hx)
    (fun m n b x hb hx ↦ Subtype.ext (B.leibniz m n b x.1 hb hx))
    (fun b a x ↦ Subtype.ext (mul_assoc b x.1 (φ.toAlgebraHom a)).symm)

lemma rightCutRegBim_kProj {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (eR : B.A) (he0 : eR ∈ B.grading 0) (hei : eR * eR = eR) (hed : B.d eR = 0)
    (hcomm : ∀ a : A.A, φ.toAlgebraHom a * eR = eR * φ.toAlgebraHom a)
    (hB : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj (restrictScalars φ (regularModule B)))) :
    (acyclic' A).leftOrthogonal
      ((toHomotopyCategory A).obj (rightCutRegBim φ eR he0 hei hed hcomm).rightModule) := by
  let P := (rightCutRegBim φ eR he0 hei hed hcomm).rightModule
  let Q := restrictScalars φ (regularModule B)
  let i : P ⟶ Q :=
    { toFun := Submodule.subtype _
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ h ↦ h
      map_d := LinearMap.ext fun _ ↦ rfl }
  let r : Q ⟶ P :=
    { toFun :=
        { toFun := fun b ↦
            let b' : B.A := b
            ⟨b' * eR, by change b' * eR * eR = b' * eR; rw [mul_assoc, hei]⟩
          map_add' := fun u v ↦ Subtype.ext (by
            let u' : B.A := u; let v' : B.A := v; exact add_mul u' v' eR)
          map_smul' := fun c u ↦ Subtype.ext (by
            let u' : B.A := u; exact smul_mul_assoc c u' eR) }
      map_smul := fun b a ↦ Subtype.ext (by
        let b' : B.A := b
        change b' * φ.toAlgebraHom a * eR = b' * eR * φ.toAlgebraHom a
        rw [mul_assoc, hcomm, ← mul_assoc])
      map_grading := fun m b hb ↦ by
        let b' : B.A := b
        change b' * eR ∈ B.grading m
        have h := SetLike.mul_mem_graded (show b' ∈ B.grading m from hb) he0; rwa [add_zero] at h
      map_d := LinearMap.ext fun b ↦ Subtype.ext (by
        let b' : B.A := b
        change B.d b' * eR = B.d (b' * eR)
        exact (dga_d_mul_right_deg0 he0 hed b').symm) }
  exact kProj_of_retract i r (DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext (by
    change x.1 * eR = x.1; exact x.2))) hB

/-- Diagonal DG algebra homomorphism `A → TwistEnd.dga T` sending a degree-`m` element `a`
that graded-commutes with all `T.f j` and `T.δ j l` (and preserves grading/differential) via `φ : A → E`
to `diag(j ↦ (-1)^{T.deg j * m} φ(a) * T.f j)`. -/
def twistEndDiagHom {A E : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data E α) (φ : A.Hom E)
    (hcf : ∀ (a : A.A) (j : α), T.f j * φ.toAlgebraHom a = φ.toAlgebraHom a * T.f j)
    (hcδ : ∀ (m : ℤ) (a : A.A), a ∈ A.grading m → ∀ j l : α,
      T.δ j l * φ.toAlgebraHom a =
        (((T.deg l - T.deg j + 1) * m).negOnePow : ℤ) • (φ.toAlgebraHom a * T.δ j l)) :
    A.Hom (TwistEnd.dga T) := by
  let diagM (m : ℤ) (a : A.A) : (TwistEnd.dga T).A :=
    ⟨Matrix.of fun j l ↦ if j = l then ((T.deg j * m).negOnePow : ℤ) • (T.f j * φ.toAlgebraHom a) else 0,
     fun j l ↦ by
      dsimp only [Matrix.of_apply]
      split_ifs with h
      · subst h
        exact ⟨by rw [mul_smul_comm, ← mul_assoc, T.f_idem],
          by rw [smul_mul_assoc, mul_assoc, ← hcf, ← mul_assoc, T.f_idem]⟩
      · exact ⟨mul_zero _, zero_mul _⟩⟩
  let toLin : A.A →ₗ[R] (TwistEnd.dga T).A :=
    (DirectSum.toModule R ℤ (TwistEnd.dga T).A fun m ↦
      { toFun := fun a ↦ diagM m a.1
        map_add' := fun x y ↦ TwistEnd.ext T fun j l ↦ by
          change (if j = l then ((T.deg j * m).negOnePow : ℤ) • (T.f j * φ.toAlgebraHom (x.1 + y.1)) else 0) =
            (if j = l then ((T.deg j * m).negOnePow : ℤ) • (T.f j * φ.toAlgebraHom x.1) else 0) +
            (if j = l then ((T.deg j * m).negOnePow : ℤ) • (T.f j * φ.toAlgebraHom y.1) else 0)
          split_ifs <;> simp [map_add, mul_add, smul_add]
        map_smul' := fun c x ↦ TwistEnd.ext T fun j l ↦ by
          change (if j = l then ((T.deg j * m).negOnePow : ℤ) • (T.f j * φ.toAlgebraHom (c • x.1)) else 0) =
            c • (if j = l then ((T.deg j * m).negOnePow : ℤ) • (T.f j * φ.toAlgebraHom x.1) else 0)
          split_ifs <;> simp [map_smul, mul_smul_comm, smul_comm] }).comp
      (DirectSum.decomposeLinearEquiv A.grading).toLinearMap
  have hmem : ∀ (m : ℤ) (a : A.A), a ∈ A.grading m → toLin a = diagM m a := fun m a ha ↦ by
    dsimp only [toLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem A.grading ha]
    exact DirectSum.toModule_lof R m _
  exact
    { toAlgebraHom :=
        { toFun := toLin
          map_one' := by
            rw [hmem 0 1 (SetLike.one_mem_graded A.grading)]
            exact TwistEnd.ext T fun j l ↦ by
              change (if j = l then _ else 0) = Matrix.diagonal T.f j l
              by_cases h : j = l
              · subst h; simp [Matrix.diagonal_apply_eq]
              · simp [Matrix.diagonal_apply_ne _ h, h]
          map_mul' := fun a b ↦ by
            induction a using DirectSum.Decomposition.inductionOn A.grading with
            | zero => simp [zero_mul, map_zero]
            | add a₁ a₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
            | @homogeneous m a =>
              induction b using DirectSum.Decomposition.inductionOn A.grading with
              | zero => simp [mul_zero, map_zero]
              | add b₁ b₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
              | @homogeneous n b =>
                rw [hmem (m + n) _ (SetLike.mul_mem_graded a.2 b.2), hmem m _ a.2, hmem n _ b.2]
                refine TwistEnd.ext T fun j l ↦ ?_
                change (if j = l then _ else 0) = ∑ k, (if j = k then _ else 0) * (if k = l then _ else 0)
                rw [Finset.sum_eq_single j (fun k _ hk ↦ by rw [ite_eq_right hk.symm, zero_mul]) (by simp),
                  ite_eq_left rfl]
                split_ifs with h
                · subst h
                  rw [smul_mul_smul_comm, map_mul, mul_assoc (T.f j), ← mul_assoc (φ.toAlgebraHom a.1),
                    ← hcf, ← mul_assoc (T.f j) (T.f j * φ.toAlgebraHom a.1),
                    ← mul_assoc (T.f j) (T.f j), T.f_idem, mul_assoc (T.f j),
                    ← Units.val_mul, ← Int.negOnePow_add, mul_add]
                · exact (mul_zero _).symm
          map_zero' := map_zero _
          map_add' := map_add _
          commutes' := fun r ↦ by
            rw [Algebra.algebraMap_eq_smul_one, map_smul, hmem 0 1 (SetLike.one_mem_graded A.grading),
              Algebra.algebraMap_eq_smul_one]
            congr 1; exact TwistEnd.ext T fun j l ↦ by
              change (if j = l then _ else 0) = Matrix.diagonal T.f j l
              by_cases h : j = l
              · subst h; simp [Matrix.diagonal_apply_eq]
              · simp [Matrix.diagonal_apply_ne _ h, h] }
      map_grading := fun m a ha j l ↦ by
        change TwistEnd.val T (toLin a) j l ∈ _
        rw [hmem m a ha]; dsimp only [diagM, TwistEnd.val, Matrix.of_apply]
        split_ifs with h
        · subst h
          have hm := SetLike.mul_mem_graded (T.f_mem j) (φ.map_grading m a ha)
          exact zsmul_mem (by convert hm using 2; ring) _
        · exact Submodule.zero_mem _
      map_d := fun a ↦ show toLin (A.d a) = (TwistEnd.dga T).d (toLin a) from by
        induction a using DirectSum.Decomposition.inductionOn A.grading with
        | zero => simp [map_zero]
        | add a₁ a₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | @homogeneous m a =>
          rw [hmem (m + 1) _ (A.d_mem m a.1 a.2), hmem m _ a.2]
          refine TwistEnd.ext T fun j l ↦ ?_
          change (if j = l then _ else 0) = TwistEnd.dFun T (diagM m a.1) j l
          unfold TwistEnd.dFun
          dsimp only [diagM, TwistEnd.val, Matrix.of_apply]
          rw [Finset.sum_eq_single l (fun i _ hi ↦ by rw [ite_eq_right hi, mul_zero]) (by simp),
            Finset.sum_eq_single j (fun i _ hi ↦ by rw [ite_eq_right hi.symm, map_zero, zero_mul, smul_zero]) (by simp),
            ite_eq_left rfl, ite_eq_left rfl, mul_smul_comm, ← mul_assoc, T.δ_right,
            hcδ m a.1 a.2 j l, smul_smul, map_zsmul,
            signTwist_of_mem E (by
              have hm := SetLike.mul_mem_graded (T.f_mem j) (φ.map_grading m a.1 a.2)
              rwa [zero_add] at hm),
            smul_smul, smul_mul_assoc, smul_smul, hcf a.1 j, mul_assoc (φ.toAlgebraHom a.1),
            T.δ_left]
          have hterm_eq : (((T.deg l * m).negOnePow : ℤ) * (((T.deg l - T.deg j + 1) * m).negOnePow : ℤ)) •
                (φ.toAlgebraHom a.1 * T.δ j l) =
              ((TwistCol.sgn T j * TwistCol.sgn T j) * (((T.deg j * m).negOnePow : ℤ) * (m.negOnePow : ℤ))) •
                (φ.toAlgebraHom a.1 * T.δ j l) := by
            refine congrArg (· • _) ?_
            simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add]
            exact twistBim_negOnePow_eq_of_even ⟨T.deg l * m - T.deg j * m - T.deg j, by ring⟩
          split_ifs with h
          · subst h
            rw [map_zsmul, ← hcf a.1 j, E.leibniz 0 m (T.f j) _ (T.f_mem j) (φ.map_grading m a.1 a.2),
              T.f_d, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul,
              φ.map_d, smul_smul, hterm_eq, add_sub_cancel_left]
            refine congrArg (· • _) ?_
            simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add]
            exact twistBim_negOnePow_eq_of_even ⟨0, by ring⟩
          · rw [map_zero, smul_zero, add_zero, hterm_eq, sub_self] }

lemma twistEndDiagHom_val {A E : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data E α) (φ : A.Hom E) (hcf) (hcδ)
    {m : ℤ} {a : A.A} (ha : a ∈ A.grading m) (j l : α) :
    TwistEnd.val T ((twistEndDiagHom T φ hcf hcδ).toAlgebraHom a) j l =
      if j = l then ((T.deg j * m).negOnePow : ℤ) • (T.f j * φ.toAlgebraHom a) else 0 := by
  change TwistEnd.val T ((DirectSum.toModule R ℤ (TwistEnd.dga T).A _)
    (DirectSum.decomposeLinearEquiv A.grading a)) j l = _
  rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem A.grading ha,
    ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  rfl

/-- Left-coordinate `TwistCol.Data` pushed forward along `shuffleInclL2 (p1DrinUData R) D₂`. -/
def shuffleLeftData {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e)) :
    TwistCol.Data (@shuffleDGA2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂) SuccIdx :=
  TwistCol.push (@shuffleInclL2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
    (p1DrinU_pinFree R) hpf₂) (p1SuccDataU R true)

/-- Left-coordinate successor homomorphism `shuffleDGA2 V₁ D₂ → TwistEnd.dga (shuffleLeftData D₂)`. -/
def shuffleLeftHom {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e)) :
    (@shuffleDGA2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
      (p1DrinV_pinFree R) hpf₂).Hom (TwistEnd.dga (shuffleLeftData D₂ isPin₂ hpf₂)) := by
  let ιU := @shuffleInclL2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
    (p1DrinU_pinFree R) hpf₂
  let ιR := @shuffleInclR2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
    (p1DrinU_pinFree R) hpf₂
  let fL : (p1LocV R true).Hom (TwistEnd.dga (shuffleLeftData D₂ isPin₂ hpf₂)) :=
    (TwistEnd.pushHom ιU (p1SuccDataU R true)).comp (p1SuccHom R true)
  let fR : D₂.algebra.Hom (TwistEnd.dga (shuffleLeftData D₂ isPin₂ hpf₂)) :=
    twistEndDiagHom (shuffleLeftData D₂ isPin₂ hpf₂) ιR
      (fun a j ↦ by
        induction a using DirectSum.Decomposition.inductionOn D₂.algebra.grading with
        | zero => simp [map_zero, mul_zero, zero_mul]
        | add u v hu hv => simp only [map_add, mul_add, add_mul, hu, hv]
        | @homogeneous m a =>
          have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
            (p1DrinU_pinFree R) hpf₂ 0 m ((p1SuccDataU R true).f j) a.1
            ((p1SuccDataU R true).f_mem j) a.2 (Or.inl ((p1SuccDataU_pinFree R).1 j))
          rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
          exact h.symm)
      (fun m a ha j l ↦ by
        have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
          (p1DrinU_pinFree R) hpf₂ (l.deg - j.deg + 1) m ((p1SuccDataU R true).δ j l) a
          ((p1SuccDataU R true).δ_mem j l) ha (Or.inl ((p1SuccDataU_pinFree R).2 j l))
        have h2 := congrArg ((((l.deg - j.deg + 1) * m).negOnePow : ℤ) • ·) h
        rw [smul_smul, twistBim_negOnePow_sq, one_zsmul] at h2
        exact h2.symm)
  refine @shuffleLiftPair2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
    (p1DrinV_pinFree R) hpf₂ _ fL fR fun p q hpq ↦ ?_
  let dp : ℤ := by
    letI : Quiver.{0} (Fin 8) := p1QV R
    exact p.2.2.addWeight (p1DrinVData R).degree
  let dq : ℤ := q.2.2.addWeight D₂.degree
  let op_p : (p1LocV R true).A := @ofPath R (Fin 8) _ (p1QV R) p
  let op_q : D₂.algebra.A := @ofPath R (Fin 8) _ Q₂ q
  have hp_mem : op_p ∈ (p1LocV R true).grading dp := by
    letI : Quiver.{0} (Fin 8) := p1QV R
    exact ofPath_mem_gradeBy (p1DrinVData R).degree p
  have hq_mem : op_q ∈ D₂.algebra.grading dq :=
    ofPath_mem_gradeBy D₂.degree q
  refine TwistEnd.ext (shuffleLeftData D₂ isPin₂ hpf₂) fun j l ↦ ?_
  change (∑ k, TwistEnd.val _ (fR.toAlgebraHom op_q) j k * TwistEnd.val _ (fL.toAlgebraHom op_p) k l) =
    ((dp * dq).negOnePow : ℤ) •
      ∑ k, TwistEnd.val _ (fL.toAlgebraHom op_p) j k * TwistEnd.val _ (fR.toAlgebraHom op_q) k l
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by
      rw [twistEndDiagHom_val _ _ _ _ hq_mem, ite_eq_right hk.symm, zero_mul]) (by simp),
    Finset.sum_eq_single l (fun k _ hk ↦ by
      rw [twistEndDiagHom_val _ _ _ _ hq_mem, ite_eq_right hk, mul_zero]) (by simp),
    twistEndDiagHom_val _ _ _ _ hq_mem, twistEndDiagHom_val _ _ _ _ hq_mem,
    ite_eq_left rfl, ite_eq_left rfl, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  have hpf_entry : @IsPinFree 8 (p1QU R) R _ (p1DrinUIsPin R)
      (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom op_p) j l) ∨
      IsPinFree (R := R) isPin₂ op_q := by
    rcases hpq with hp0 | hq0
    · left
      exact p1SuccHom_hasPinCount R (@HasPinCount.ofPath 8 (p1QV R) R _ (p1DrinVIsPin R) 0 p hp0) j l
    · right
      exact HasPinCount.ofPath (R := R) q hq0
  have hcomm := @shuffleInclL2_comm_R2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
    (p1DrinU_pinFree R) hpf₂ (dp + l.deg - j.deg) dq
    (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom op_p) j l) op_q
    ((p1SuccHom R true).map_grading _ _ hp_mem j l) hq_mem hpf_entry
  have hfL_val : TwistEnd.val (shuffleLeftData D₂ isPin₂ hpf₂) (fL.toAlgebraHom op_p) j l =
      ιU.toAlgebraHom (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom op_p) j l) := rfl
  rw [hfL_val, hcomm, mul_smul_comm, smul_smul]
  dsimp only [shuffleLeftData, TwistCol.push]
  let M : TwistEnd.Mat (p1SuccDataU R true) := (p1SuccHom R true).toAlgebraHom op_p
  change _ • ((ιU.toAlgebraHom ((p1SuccDataU R true).f j) * (ιU.toAlgebraHom (TwistEnd.val _ M j l) * ιR.toAlgebraHom op_q))) =
    _ • (ιU.toAlgebraHom (TwistEnd.val _ M j l) * (ιU.toAlgebraHom ((p1SuccDataU R true).f l) * ιR.toAlgebraHom op_q))
  rw [← mul_assoc (ιU.toAlgebraHom ((p1SuccDataU R true).f j)), ← map_mul ιU.toAlgebraHom, (M.cut j l).1,
    ← mul_assoc (ιU.toAlgebraHom (TwistEnd.val _ M j l)), ← map_mul ιU.toAlgebraHom, (M.cut j l).2]
  refine congrArg (· • _) ?_
  simp only [← Units.val_mul, ← Int.negOnePow_add]
  exact twistBim_negOnePow_eq_of_even ⟨0, by dsimp only [p1SuccDataU, p1SuccData, twistColMap]; ring⟩

/-- Left-coordinate successor bimodule `shuffleDGA2 V₁ D₂ → shuffleDGA2 U₁ D₂`. -/
abbrev shuffleLeftBim {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e)) :=
  TwistEnd.bimodule (shuffleLeftData D₂ isPin₂ hpf₂) (shuffleLeftHom D₂ isPin₂ hpf₂)

/-- Opposite bimodule cutting `shuffleDGA2 V₁ D₂` on the right by `inclR2 (e_{v₂})`. -/
def cutRegBim {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e)) (v₂ : Fin 8) :
    Bimodule (oppAlgebra (p1LocV R true))
      (oppAlgebra (@shuffleDGA2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
        (p1DrinV_pinFree R) hpf₂)) :=
  let ιL := @shuffleInclL2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
    (p1DrinV_pinFree R) hpf₂
  let ιR := @shuffleInclR2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
    (p1DrinV_pinFree R) hpf₂
  let e₂ : @pathAlgebra R (Fin 8) _ Q₂ := @vertexIdempotent R (Fin 8) _ Q₂ v₂
  oppBim (rightCutRegBim ιL (ιR.toAlgebraHom e₂)
    (ιR.map_grading 0 _ (@vertexIdempotent_mem_gradeBy_zero R _ (Fin 8) Q₂ ℤ _ _ v₂))
    (by rw [← map_mul, @vertexIdempotent_mul_self R (Fin 8) _ Q₂ v₂])
    (by
      rw [← ιR.map_d]
      have hd0 : D₂.algebra.d e₂ = 0 :=
        (dKeep_eq_d_of_isPinFree D₂ isPin₂ (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂)).symm.trans
          (dKeep_vertexIdempotent (R := R) D₂ isPin₂ v₂)
      rw [hd0, map_zero])
    (fun a ↦ by
      induction a using DirectSum.Decomposition.inductionOn (p1LocV R true).grading with
      | zero => simp [map_zero, mul_zero, zero_mul]
      | add u v hu hv => simp only [map_add, mul_add, add_mul, hu, hv]
      | @homogeneous m a =>
        have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
          (p1DrinV_pinFree R) hpf₂ m 0 a.1 e₂ a.2
          (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂)
          (Or.inr (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂))
        rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
        exact h.symm))

/-- Helper for `shuffleLeftCutHom` with explicit pure-tensor formula. -/
lemma shuffleLeftCut_exists {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (v₁ v₂ : Fin 8)
    (eU1 : (p1LocU R true).A) (he10 : eU1 ∈ (p1LocU R true).grading 0) (he1i : eU1 * eU1 = eU1)
    (he1d : (p1LocU R true).d eU1 = 0)
    (eU2 : (@shuffleDGA2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂).A)
    (he20 : eU2 ∈ (@shuffleDGA2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂).grading 0)
    (he2i : eU2 * eU2 = eU2)
    (he2d : (@shuffleDGA2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂).d eU2 = 0)
    (he2_eq : eU2 = (@shuffleInclL2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂).toAlgebraHom eU1 *
      (@shuffleInclR2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
        (p1DrinU_pinFree R) hpf₂).toAlgebraHom (@vertexIdempotent R (Fin 8) _ Q₂ v₂)) :
    ∃ f : tensorObj (cutRegBim D₂ isPin₂ hpf₂ v₂)
        (leftIdemCut (p1SuccBim R true) eU1 he10 he1i he1d) ⟶
      leftIdemCut (shuffleLeftBim D₂ isPin₂ hpf₂) eU2 he20 he2i he2d,
      ∀ (y : (leftIdemCut (p1SuccBim R true) eU1 he10 he1i he1d).M)
        (s : (cutRegBim D₂ isPin₂ hpf₂ v₂).rightModule.M) (j : SuccIdx),
        TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂)
          (f.toFun (pureT (J := cutRegBim D₂ isPin₂ hpf₂ v₂)
            (leftIdemCut (p1SuccBim R true) eU1 he10 he1i he1d) y s)).1 j =
        TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂)
          (by
            let MT := (oppBim (shuffleLeftBim D₂ isPin₂ hpf₂)).rightModule
            let incY : MT.M := ⟨fun l ↦ (@shuffleInclL2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂
                (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom
                (TwistCol.ent (p1SuccDataU R true) y.1 l), fun l ↦
              ((map_mul (@shuffleInclL2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂
                (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom
                ((p1SuccDataU R true).f l) (TwistCol.ent (p1SuccDataU R true) y.1 l)).symm).trans
                (congrArg _ (TwistCol.f_ent (p1SuccDataU R true) y.1 l))⟩
            exact (op (rev _ s.1) • incY : MT.M)) j := by
  let S_V := @shuffleDGA2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
    (p1DrinV_pinFree R) hpf₂
  let S_U := @shuffleDGA2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
    (p1DrinU_pinFree R) hpf₂
  let ιU := @shuffleInclL2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
    (p1DrinU_pinFree R) hpf₂
  let ιUR := @shuffleInclR2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
    (p1DrinU_pinFree R) hpf₂
  let ιV := @shuffleInclL2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
    (p1DrinV_pinFree R) hpf₂
  let ιVR := @shuffleInclR2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
    (p1DrinV_pinFree R) hpf₂
  let eR_U : S_U.A := ιUR.toAlgebraHom (@vertexIdempotent R (Fin 8) _ Q₂ v₂)
  let eR_V : S_V.A := ιVR.toAlgebraHom (@vertexIdempotent R (Fin 8) _ Q₂ v₂)
  let Y := leftIdemCut (p1SuccBim R true) eU1 he10 he1i he1d
  let C := cutRegBim D₂ isPin₂ hpf₂ v₂
  let Z := leftIdemCut (shuffleLeftBim D₂ isPin₂ hpf₂) eU2 he20 he2i he2d
  let eU_comm : ∀ x : (p1LocU R true).A, ιU.toAlgebraHom x * eR_U = eR_U * ιU.toAlgebraHom x := fun x ↦ by
    induction x using DirectSum.Decomposition.inductionOn (p1LocU R true).grading with
    | zero => simp [map_zero, mul_zero, zero_mul]
    | add u v hu hv => simp only [map_add, mul_add, add_mul, hu, hv]
    | @homogeneous m x =>
      have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
        (p1DrinU_pinFree R) hpf₂ m 0 x.1 (vertexIdempotent R v₂) x.2
        (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂)
        (Or.inr (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂))
      rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
      exact h.symm
  let incY : Y.M →ₗ[R] (shuffleLeftBim D₂ isPin₂ hpf₂).rightModule.M :=
    { toFun := fun y ↦ ⟨fun j ↦ ιU.toAlgebraHom (TwistCol.ent (p1SuccDataU R true) y.1 j), fun j ↦ by
        change ιU.toAlgebraHom ((p1SuccDataU R true).f j) * ιU.toAlgebraHom _ = _
        rw [← map_mul, TwistCol.f_ent]⟩
      map_add' := fun a b ↦ TwistCol.ent_ext _ (funext fun j ↦ map_add ιU.toAlgebraHom _ _)
      map_smul' := fun r a ↦ TwistCol.ent_ext _ (funext fun j ↦ by
        change ιU.toAlgebraHom (r • TwistCol.ent _ a.1 j) = _; rw [map_smul]; rfl) }
  let MT := (oppBim (shuffleLeftBim D₂ isPin₂ hpf₂)).rightModule
  let incY' (y : Y.M) : MT.M := incY y
  have hincY_mem : ∀ (p : ℤ) (y : Y.M), y ∈ Y.grading p →
      incY y ∈ MT.grading p :=
    fun p y hy j ↦ ιU.map_grading _ _ (hy j)
  have hincY_d : ∀ y : Y.M, incY (Y.d y) = (shuffleLeftBim D₂ isPin₂ hpf₂).rightModule.d (incY y) :=
    fun y ↦ TwistCol.ent_ext _ (funext fun j ↦ by
      change ιU.toAlgebraHom (TwistCol.ent (p1SuccDataU R true) ((TwistCol.module _).d y.1) j) =
        TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂) ((TwistCol.module _).d (incY y)) j
      rw [TwistCol.ent_d, TwistCol.ent_d, map_add, map_sum, map_zsmul, ιU.map_d]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ map_mul _ _ _) rfl)
  have hincY_smulV : ∀ (p q : ℤ) (y : Y.grading p) (a : (oppAlgebra (p1LocV R true)).grading q),
      incY' (op a.1 • y.1) = (op ((oppHom ιV).toAlgebraHom a.1) : (oppAlgebra S_V).Aᵐᵒᵖ) • incY' y.1 := fun p q y a ↦ by
    have haV : (rev (p1LocV R true)).symm a.1 ∈ (p1LocV R true).grading q :=
      ((opposite R (p1LocV R true)).mem_grading_iff q a.1).1 a.2
    have hcomp : (shuffleLeftHom D₂ isPin₂ hpf₂).comp ιV =
        (TwistEnd.pushHom ιU (p1SuccDataU R true)).comp (p1SuccHom R true) := by
      unfold shuffleLeftHom
      exact @shuffleLiftPair2_comp_inclL2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
        (p1DrinV_pinFree R) hpf₂ _ _ _ _
    refine TwistCol.ent_ext (shuffleLeftData D₂ isPin₂ hpf₂) (funext fun j ↦ ?_)
    have hL1 := tensorActionApply_includeLeft (p1LocV R true) (p1LocU R true) (p1SuccBim R true) a ⟨y.1.1, y.2⟩
    have hL2 := tensorActionApply_includeLeft S_V S_U (shuffleLeftBim D₂ isPin₂ hpf₂)
      ⟨(oppHom ιV).toAlgebraHom a.1, (oppHom ιV).map_grading q _ a.2⟩ ⟨incY y.1, hincY_mem p y.1 y.2⟩
    change ιU.toAlgebraHom (TwistCol.ent (p1SuccDataU R true)
        (tensorActionApply (p1LocV R true) (p1LocU R true) (p1SuccBim R true)
          (GradedTensorProduct.includeLeft (oppAlgebra (p1LocV R true)).grading (p1LocU R true).grading a.1) y.1.1) j) =
      TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂)
        (tensorActionApply S_V S_U (shuffleLeftBim D₂ isPin₂ hpf₂)
          (GradedTensorProduct.includeLeft (oppAlgebra S_V).grading S_U.grading ((oppHom ιV).toAlgebraHom a.1)) (incY y.1)) j
    rw [hL1, hL2]
    have hrev_eq : (rev S_V).symm ((oppHom ιV).toAlgebraHom a.1) = ιV.toAlgebraHom ((rev (p1LocV R true)).symm a.1) := by
      change (rev S_V).symm (rev S_V (ιV.toAlgebraHom ((rev (p1LocV R true)).symm a.1))) = _
      exact (rev S_V).symm_apply_apply _
    have hla1 : leftActionTotal (p1LocV R true) (p1LocU R true) (p1SuccBim R true).rightModule
        (p1SuccBim R true).leftAction.val ((rev (p1LocV R true)).symm a.1) y.1.1 =
        TwistEnd.mulVec (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom ((rev (p1LocV R true)).symm a.1)) y.1.1 := by
      rw [leftActionTotal_apply _ _ _ _ q ⟨_, haV⟩,
        totalizeCochain_apply_of_eq _ _ q p (p + q) (by omega) _ ⟨y.1.1, y.2⟩]; rfl
    have hla2 : leftActionTotal S_V S_U (shuffleLeftBim D₂ isPin₂ hpf₂).rightModule
        (shuffleLeftBim D₂ isPin₂ hpf₂).leftAction.val ((opposite R S_V).equiv ((oppHom ιV).toAlgebraHom a.1)) (incY y.1) =
        TwistEnd.mulVec (shuffleLeftData D₂ isPin₂ hpf₂)
          ((shuffleLeftHom D₂ isPin₂ hpf₂).toAlgebraHom ((rev S_V).symm ((oppHom ιV).toAlgebraHom a.1))) (incY y.1) := by
      let aS : S_V.grading q := ⟨(opposite R S_V).equiv ((oppHom ιV).toAlgebraHom a.1),
        ((opposite R S_V).mem_grading_iff q _).1 ((oppHom ιV).map_grading q _ a.2)⟩
      rw [LinearMap.congr_fun (leftActionTotal_apply S_V S_U (shuffleLeftBim D₂ isPin₂ hpf₂).rightModule
            (shuffleLeftBim D₂ isPin₂ hpf₂).leftAction.val q aS) (incY y.1),
        totalizeCochain_apply_of_eq _ _ q p (p + q) (by omega) _ ⟨incY y.1, hincY_mem p y.1 y.2⟩]; rfl
    have hla1' : leftActionTotal (p1LocV R true) (p1LocU R true) (p1SuccBim R true).rightModule
        (p1SuccBim R true).leftAction.val ((opposite R (p1LocV R true)).equiv a.1) y.1.1 =
        TwistEnd.mulVec (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom ((rev (p1LocV R true)).symm a.1)) y.1.1 := hla1
    rw [Units.smul_def, Units.smul_def, hla1', hla2]
    change ιU.toAlgebraHom (((q * p).negOnePow : ℤ) • ∑ l, _ * _) = ((q * p).negOnePow : ℤ) • ∑ l, _ * _
    rw [map_zsmul, map_sum]
    refine congrArg (((q * p).negOnePow : ℤ) • ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [map_mul, hrev_eq]
    refine congrArg (· * _) ?_
    let av : (p1LocV R true).A := (rev (p1LocV R true)).symm a.1
    exact (congrArg (fun g : (p1LocV R true).Hom (TwistEnd.dga (shuffleLeftData D₂ isPin₂ hpf₂)) ↦
      TwistEnd.val (shuffleLeftData D₂ isPin₂ hpf₂) (g.toAlgebraHom av) j l) hcomp).symm
  have hrev_mul : ∀ {p q : ℤ} {a b : S_V.A}, a ∈ S_V.grading p → b ∈ S_V.grading q →
      rev S_V (a * b) = ((p * q).negOnePow : ℤ) • (rev S_V b * rev S_V a) := fun {p q a b} ha hb ↦ by
    apply (rev S_V).symm.injective
    have h := (opposite R S_V).map_mul_of_mem q p (rev S_V b) (rev S_V a)
      ((rev_mem S_V q b).mpr hb) ((rev_mem S_V p a).mpr ha)
    change (rev S_V).symm (rev S_V (a * b)) = _
    change (rev S_V).symm (rev S_V b * rev S_V a) =
      (q * p).negOnePow • ((rev S_V).symm (rev S_V a) * (rev S_V).symm (rev S_V b)) at h
    rw [map_zsmul, h, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, Units.smul_def, smul_smul, mul_comm q p,
      twistBim_negOnePow_sq, one_zsmul]
  have hrev_eR0 : eR_V ∈ S_V.grading 0 :=
    ιVR.map_grading 0 _ (@vertexIdempotent_mem_gradeBy_zero R _ (Fin 8) Q₂ ℤ _ _ v₂)
  let MU := (shuffleLeftBim D₂ isPin₂ hpf₂).rightModule
  let actU (t : S_V.A) (y : Y.M) : MU.M := op (rev S_V t) • incY' y
  have hincY_eR : ∀ (s : S_V.A) (y : Y.M), s * eR_V = s →
      op eU2 • actU s y = actU s y := fun s y hs ↦ by
    have he2_incY : op eU2 • actU eR_V y = actU eR_V y := by
      have hact_eR : actU eR_V y = op eR_U • incY y := by
        obtain ⟨hcf, hcδ, hcompR⟩ : ∃ hcf hcδ, (shuffleLeftHom D₂ isPin₂ hpf₂).comp ιVR =
            twistEndDiagHom (shuffleLeftData D₂ isPin₂ hpf₂) ιUR hcf hcδ := by
          unfold shuffleLeftHom
          exact ⟨_, _, @shuffleLiftPair2_comp_inclR2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
            (p1DrinV_pinFree R) hpf₂ _ _ _ _⟩
        have hval_eR : ∀ j l, TwistEnd.val (shuffleLeftData D₂ isPin₂ hpf₂)
            ((shuffleLeftHom D₂ isPin₂ hpf₂).toAlgebraHom eR_V) j l =
            if j = l then (shuffleLeftData D₂ isPin₂ hpf₂).f j * eR_U else 0 := fun j l ↦ by
          have h1 := congrArg (fun g ↦ TwistEnd.val (shuffleLeftData D₂ isPin₂ hpf₂)
            (g.toAlgebraHom (@vertexIdempotent R (Fin 8) _ Q₂ v₂)) j l) hcompR
          refine h1.trans ?_
          rw [twistEndDiagHom_val _ _ hcf hcδ (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂)]
          simp [eR_U]
        induction y using DirectSum.Decomposition.inductionOn Y.grading with
        | zero =>
          have h0 : incY' 0 = 0 := map_zero incY
          change op (rev S_V eR_V) • incY' 0 = op eR_U • incY 0
          rw [h0, smul_zero, map_zero, smul_zero]
        | add u v hu hv =>
          have h1 : incY' (u + v) = incY' u + incY' v := map_add incY u v
          change op (rev S_V eR_V) • incY' (u + v) = op eR_U • incY (u + v)
          rw [h1, smul_add, map_add, smul_add]
          exact congrArg₂ (· + ·) hu hv
        | @homogeneous p y =>
          let y0 : (shuffleLeftBim D₂ isPin₂ hpf₂).rightModule.grading p := ⟨incY y.1, hincY_mem p y.1 y.2⟩
          have hL := tensorActionApply_includeLeft S_V S_U (shuffleLeftBim D₂ isPin₂ hpf₂)
            ⟨rev S_V eR_V, (rev_mem S_V 0 _).mpr hrev_eR0⟩ y0
          change tensorActionApply S_V S_U (shuffleLeftBim D₂ isPin₂ hpf₂)
            (GradedTensorProduct.includeLeft (oppAlgebra S_V).grading S_U.grading (rev S_V eR_V)) y0.1 =
            op eR_U • incY y.1
          rw [hL, zero_mul, Int.negOnePow_zero, one_smul]
          have hcoe : leftActionTotal S_V S_U (shuffleLeftBim D₂ isPin₂ hpf₂).rightModule
              (shuffleLeftBim D₂ isPin₂ hpf₂).leftAction.val ((opposite R S_V).equiv (rev S_V eR_V)) y0.1 =
              TwistEnd.mulVec (shuffleLeftData D₂ isPin₂ hpf₂)
                ((shuffleLeftHom D₂ isPin₂ hpf₂).toAlgebraHom eR_V) y0.1 := by
            let a0 : S_V.grading 0 := ⟨(opposite R S_V).equiv (rev S_V eR_V), by
              change (rev S_V).symm (rev S_V eR_V) ∈ S_V.grading 0; simpa using hrev_eR0⟩
            have h1 := LinearMap.congr_fun (leftActionTotal_apply S_V S_U (shuffleLeftBim D₂ isPin₂ hpf₂).rightModule
                  (shuffleLeftBim D₂ isPin₂ hpf₂).leftAction.val 0 a0) y0.1
            have h2 := totalizeCochain_apply_of_eq S_U (shuffleLeftBim D₂ isPin₂ hpf₂).rightModule 0 p (p + 0)
              (by omega) ((shuffleLeftBim D₂ isPin₂ hpf₂).leftAction.val.action 0 a0) y0
            exact h1.trans (h2.trans (congrArg (fun a ↦ TwistEnd.mulVec (shuffleLeftData D₂ isPin₂ hpf₂)
              ((shuffleLeftHom D₂ isPin₂ hpf₂).toAlgebraHom a) y0.1) ((rev S_V).symm_apply_apply eR_V)))
          rw [hcoe]
          refine TwistCol.ent_ext (shuffleLeftData D₂ isPin₂ hpf₂) (funext fun j ↦ ?_)
          change ∑ l, TwistEnd.val _ ((shuffleLeftHom D₂ isPin₂ hpf₂).toAlgebraHom eR_V) j l *
              TwistCol.ent _ (incY y.1) l = TwistCol.ent _ (incY y.1) j * eR_U
          simp_rw [hval_eR]
          rw [Finset.sum_eq_single j (fun l _ hl ↦ by rw [ite_eq_right hl.symm, zero_mul]) (by simp),
            ite_eq_left rfl, mul_assoc]
          change ιU.toAlgebraHom ((p1SuccDataU R true).f j) * (eR_U * ιU.toAlgebraHom _) = _
          rw [← eU_comm, ← mul_assoc, ← map_mul, TwistCol.f_ent]
          rfl
      rw [hact_eR, ← mul_smul, ← MulOpposite.op_mul, he2_eq]
      refine TwistCol.ent_ext (shuffleLeftData D₂ isPin₂ hpf₂) (funext fun j ↦ ?_)
      change ιU.toAlgebraHom (TwistCol.ent _ y.1 j) * (eR_U * (ιU.toAlgebraHom eU1 * eR_U)) =
        ιU.toAlgebraHom (TwistCol.ent _ y.1 j) * eR_U
      rw [← mul_assoc eR_U, ← eU_comm, mul_assoc (ιU.toAlgebraHom eU1),
        show eR_U * eR_U = eR_U by rw [← map_mul, @vertexIdempotent_mul_self R (Fin 8) _ Q₂ v₂],
        ← mul_assoc, ← map_mul,
        show TwistCol.ent _ y.1 j * eU1 = TwistCol.ent _ y.1 j from congrArg (fun u ↦ TwistCol.ent _ u j) y.2]
    have hse_all : ∀ t : S_V.A, rev S_V (t * eR_V) = rev S_V eR_V * rev S_V t := fun t ↦ by
      induction t using DirectSum.Decomposition.inductionOn S_V.grading with
      | zero => simp [zero_mul, map_zero, mul_zero]
      | add u v hu hv => simp only [add_mul, map_add, mul_add, hu, hv]
      | @homogeneous q s => rw [hrev_mul s.2 hrev_eR0, mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
    have hse : rev S_V s = rev S_V eR_V * rev S_V s := (congrArg (rev S_V) hs).symm.trans (hse_all s)
    dsimp only [actU]
    rw [hse, MulOpposite.op_mul, mul_smul]
    exact (leftIdemCut_smul_e_comm (shuffleLeftBim D₂ isPin₂ hpf₂) eU2 he20 (rev S_V s) _).trans
      (congrArg (fun u : MT.M ↦ (op (rev S_V s) • u : MT.M)) he2_incY)
  let heR_i : eR_V * eR_V = eR_V := by rw [← map_mul, vertexIdempotent_mul_self]
  let heR_d : S_V.d eR_V = 0 := by
    rw [← ιVR.map_d,
      (dKeep_eq_d_of_isPinFree D₂ isPin₂ (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂)).symm.trans
        (dKeep_vertexIdempotent (R := R) D₂ isPin₂ v₂), map_zero]
  let heR_comm : ∀ a : (p1LocV R true).A, ιV.toAlgebraHom a * eR_V = eR_V * ιV.toAlgebraHom a := fun a ↦ by
    induction a using DirectSum.Decomposition.inductionOn (p1LocV R true).grading with
    | zero => simp [map_zero, mul_zero, zero_mul]
    | add u v hu hv => simp only [map_add, mul_add, add_mul, hu, hv]
    | @homogeneous m a =>
      have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
        (p1DrinV_pinFree R) hpf₂ m 0 a.1 (vertexIdempotent R v₂) a.2
        (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂)
        (Or.inr (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂))
      rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
      exact h.symm
  let RCB := rightCutRegBim ιV eR_V hrev_eR0 heR_i heR_d heR_comm
  have hrev_smul_C : ∀ {p q : ℤ} (s : C.rightModule.grading p) (b : (oppAlgebra S_V).grading q),
      rev S_V (op b.1 • s.1).1 = rev S_V s.1.1 * b.1 := fun {p q} s b ↦ by
    have hbV : (rev S_V).symm b.1 ∈ S_V.grading q := ((opposite R S_V).mem_grading_iff q b.1).1 b.2
    have hL := tensorActionApply_includeLeft S_V (p1LocV R true) RCB b s
    change rev S_V (tensorActionApply S_V (p1LocV R true) RCB
        (GradedTensorProduct.includeLeft (oppAlgebra S_V).grading (p1LocV R true).grading b.1) s.1).1 = _
    rw [hL, Units.smul_def, Submodule.coe_smul_of_tower, map_zsmul]
    have hcoe : (leftActionTotal S_V (p1LocV R true) RCB.rightModule RCB.leftAction.val
        ((opposite R S_V).equiv b.1) s.1).1 = (rev S_V).symm b.1 * s.1.1 := by
      let b0 : S_V.grading q := ⟨(opposite R S_V).equiv b.1, hbV⟩
      let s0 : RCB.rightModule.grading p := s
      rw [LinearMap.congr_fun (leftActionTotal_apply S_V (p1LocV R true) RCB.rightModule
            RCB.leftAction.val q b0) s0.1,
        totalizeCochain_apply_of_eq (p1LocV R true) RCB.rightModule q p (p + q) (by omega) _ s0]
      rfl
    rw [hcoe, hrev_mul hbV (show s.1.1 ∈ S_V.grading p from s.2), smul_smul, mul_comm q p,
      twistBim_negOnePow_sq, one_zsmul, LinearEquiv.apply_symm_apply]
  have hrev_lact_C : ∀ {m p : ℤ} (a : (oppAlgebra (p1LocV R true)).grading m) (s : C.rightModule.grading p),
      rev S_V (oppLeftActionRingHom _ a.1 s.1).1 = (oppHom ιV).toAlgebraHom a.1 * rev S_V s.1.1 := fun {m p} a s ↦ by
    have haV : (rev (p1LocV R true)).symm a.1 ∈ (p1LocV R true).grading m :=
      ((opposite R (p1LocV R true)).mem_grading_iff m a.1).1 a.2
    rw [oppLeftActionRingHom_apply_mem _ a.2 s.2, Submodule.coe_smul_of_tower, map_smul,
      Int.cast_smul_eq_zsmul]
    change ((m * p).negOnePow : ℤ) • rev S_V (s.1.1 * ιV.toAlgebraHom ((rev (p1LocV R true)).symm a.1)) = _
    rw [hrev_mul (show s.1.1 ∈ S_V.grading p from s.2) (ιV.map_grading m _ haV),
      smul_smul, mul_comm p m, twistBim_negOnePow_sq, one_zsmul]
    rfl
  let β : BalancedBilinearMap Y C Z :=
    { toLinearMap :=
        { toFun := fun y ↦
            { toFun := fun s ↦ ⟨op (rev S_V s.1) • incY' y, hincY_eR s.1 y s.2⟩
              map_add' := fun u v ↦ Subtype.ext (by
                change op (rev S_V (u.1 + v.1)) • incY' y = _
                rw [map_add, MulOpposite.op_add, add_smul]; rfl)
              map_smul' := fun r u ↦ Subtype.ext (by
                change op (rev S_V (r • u.1)) • incY' y = _
                rw [map_smul, MulOpposite.op_smul, smul_assoc]; rfl) }
          map_add' := fun y₁ y₂ ↦ LinearMap.ext fun s ↦ Subtype.ext (by
            change op (rev S_V s.1) • incY' (y₁ + y₂) = _
            have h : incY' (y₁ + y₂) = incY' y₁ + incY' y₂ := map_add incY y₁ y₂
            rw [h, smul_add]; rfl)
          map_smul' := fun r y ↦ LinearMap.ext fun s ↦ Subtype.ext (by
            change op (rev S_V s.1) • incY' (r • y) = _
            have h : incY' (r • y) = r • incY' y := map_smul incY r y
            rw [h, smul_comm]; rfl) }
      map_grading := fun p q y s ↦
        (oppBim (shuffleLeftBim D₂ isPin₂ hpf₂)).rightModule.smul_mem p q
          (incY y.1) (rev S_V s.1.1) (hincY_mem p y.1 y.2) ((rev_mem S_V q _).mpr s.2)
      map_d := fun p y s ↦ Subtype.ext (by
        induction s using DirectSum.Decomposition.inductionOn C.rightModule.grading with
        | zero => simp [map_zero, MulOpposite.op_zero, zero_smul]
        | add u v hu hv =>
          let fv (t : C.rightModule.M) : MT.M := op (rev S_V t.1) • incY' y.1
          let fdy (t : C.rightModule.M) : MT.M := op (rev S_V t.1) • incY' (Y.d y.1)
          have hfv_add : ∀ a b, fv (a + b) = fv a + fv b := fun a b ↦ by
            dsimp only [fv]; change op (rev S_V (a.1 + b.1)) • _ = _; rw [map_add, MulOpposite.op_add, add_smul]
          have hfdy_add : ∀ a b, fdy (a + b) = fdy a + fdy b := fun a b ↦ by
            dsimp only [fdy]; change op (rev S_V (a.1 + b.1)) • _ = _; rw [map_add, MulOpposite.op_add, add_smul]
          have h1 : MT.d (fv u) = fdy u + ((p.negOnePow : ℤ) • fv (C.rightModule.d u)) := hu
          have h2 : MT.d (fv v) = fdy v + ((p.negOnePow : ℤ) • fv (C.rightModule.d v)) := hv
          change MT.d (fv (u + v)) = fdy (u + v) + ((p.negOnePow : ℤ) • fv (C.rightModule.d (u + v)))
          rw [hfv_add, map_add, h1, h2, hfdy_add, map_add, hfv_add, smul_add]
          abel
        | @homogeneous q s =>
          have hl : MT.d (op (rev S_V s.1.1) • incY' y.1) =
              op (rev S_V s.1.1) • MT.d (incY' y.1) +
                (p.negOnePow : ℤ) • (op ((oppAlgebra S_V).d (rev S_V s.1.1)) • incY' y.1) :=
            MT.leibniz p q (incY' y.1) (rev S_V s.1.1) (hincY_mem p y.1 y.2) ((rev_mem S_V q _).mpr s.2)
          change MT.d (op (rev S_V s.1.1) • incY' y.1) = _
          rw [hl, show MT.d (incY' y.1) = incY' (Y.d y.1) from (hincY_d y.1).symm, ← rev_d S_V s.1.1]; rfl)
      balance := fun p q n y s a ↦ Subtype.ext (by
        change op (rev S_V s.1.1) • incY' (op a.1 • y.1) =
          op (rev S_V ((show C.rightModule.grading (q + n) from
            (C.leftAction.val.action n a).v q (q + n) (by omega) s) : C.rightModule.M).1) • incY' y.1
        have hcoe : ((show C.rightModule.grading (q + n) from
              (C.leftAction.val.action n a).v q (q + n) (by omega) s) : C.rightModule.M) =
            oppLeftActionRingHom _ a.1 s.1 := by
          let s0 : (oppBim RCB).rightModule.grading q := s
          let a0 : (oppAlgebra (p1LocV R true)).grading n := a
          have heq := oppBim_leftAction_eq (S := p1LocV R true) RCB a0 s0
          rw [LinearMap.congr_fun (leftActionTotal_apply (oppAlgebra (p1LocV R true)) (oppAlgebra S_V)
                (oppBim RCB).rightModule (oppBim RCB).leftAction.val n a0) s0.1] at heq
          exact (totalizeCochain_apply_of_eq (oppAlgebra S_V) (oppBim RCB).rightModule n q (q + n)
            (by omega) _ s0).symm.trans heq
        rw [hcoe, hrev_lact_C a s, hincY_smulV p n y a, MulOpposite.op_mul, mul_smul])
      map_right := fun y s b ↦ Subtype.ext (by
        induction s using DirectSum.Decomposition.inductionOn C.rightModule.grading with
        | zero => simp [smul_zero, map_zero, MulOpposite.op_zero, zero_smul]
        | add u v hu hv =>
          simp only [smul_add, Submodule.coe_add, map_add, MulOpposite.op_add, add_smul] at hu hv ⊢
          exact congrArg₂ (· + ·) hu hv
        | @homogeneous p s =>
          induction b using DirectSum.Decomposition.inductionOn (oppAlgebra S_V).grading with
          | zero => simp [MulOpposite.op_zero, zero_smul, map_zero]
          | add u v hu hv =>
            simp only [MulOpposite.op_add, add_smul, Submodule.coe_add, map_add] at hu hv ⊢
            exact congrArg₂ (· + ·) hu hv
          | @homogeneous q b =>
            change op (rev S_V (op b.1 • s.1).1) • incY' y =
              op b.1 • (op (rev S_V s.1.1) • incY' y)
            rw [hrev_smul_C s b, MulOpposite.op_mul, mul_smul]) }
  exact ⟨((tensorDGFunctor C).universal Y Z β).choose, fun y s j ↦
    congrArg (fun u : Z.M ↦ TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂) u.1 j)
      (((tensorDGFunctor C).universal Y Z β).choose_spec.1 y s)⟩

/-- Strict right DG `(shuffleDGA2 V₁ D₂)ᵒᵖ`-module comparison map
`leftIdemCut (p1SuccBim R true) e_{v₁} ⊗_{V₁ᵒᵖ} cutRegBim D₂ v₂ ⟶ leftIdemCut (shuffleLeftBim D₂) (e_{v₁} ⊗ e_{v₂})`. -/
def shuffleLeftCutHom {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (v₁ v₂ : Fin 8)
    (eU1 : (p1LocU R true).A) (he10 : eU1 ∈ (p1LocU R true).grading 0) (he1i : eU1 * eU1 = eU1)
    (he1d : (p1LocU R true).d eU1 = 0)
    (eU2 : (@shuffleDGA2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂).A)
    (he20 : eU2 ∈ (@shuffleDGA2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂).grading 0)
    (he2i : eU2 * eU2 = eU2)
    (he2d : (@shuffleDGA2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂).d eU2 = 0)
    (he2_eq : eU2 = (@shuffleInclL2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂).toAlgebraHom eU1 *
      (@shuffleInclR2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
        (p1DrinU_pinFree R) hpf₂).toAlgebraHom (@vertexIdempotent R (Fin 8) _ Q₂ v₂)) :=
  (shuffleLeftCut_exists D₂ isPin₂ hpf₂ v₁ v₂ eU1 he10 he1i he1d eU2 he20 he2i he2d he2_eq).choose

lemma shuffleLeftCutHom_pure {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (v₁ v₂ : Fin 8)
    (eU1 : (p1LocU R true).A) (he10 he1i he1d) (eU2 he20 he2i he2d he2_eq)
    (y : (leftIdemCut (p1SuccBim R true) eU1 he10 he1i he1d).M)
    (s : (cutRegBim D₂ isPin₂ hpf₂ v₂).rightModule.M) (j : SuccIdx) :
    TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂)
      ((shuffleLeftCutHom D₂ isPin₂ hpf₂ v₁ v₂ eU1 he10 he1i he1d eU2 he20 he2i he2d he2_eq).toFun
        (pureT (J := cutRegBim D₂ isPin₂ hpf₂ v₂)
          (leftIdemCut (p1SuccBim R true) eU1 he10 he1i he1d) y s)).1 j =
    TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂)
      (by
        let MT := (oppBim (shuffleLeftBim D₂ isPin₂ hpf₂)).rightModule
        let incY : MT.M := ⟨fun l ↦ (@shuffleInclL2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂
            (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom
            (TwistCol.ent (p1SuccDataU R true) y.1 l), fun l ↦
          ((map_mul (@shuffleInclL2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂
            (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom
            ((p1SuccDataU R true).f l) (TwistCol.ent (p1SuccDataU R true) y.1 l)).symm).trans
            (congrArg _ (TwistCol.f_ent (p1SuccDataU R true) y.1 l))⟩
        exact (op (rev _ s.1) • incY : MT.M)) j :=
  (shuffleLeftCut_exists D₂ isPin₂ hpf₂ v₁ v₂ eU1 he10 he1i he1d eU2 he20 he2i he2d he2_eq).choose_spec y s j

/-- `cutRegBim D₂ v₂` preserves quasi-isomorphisms under tensoring when `D₂` is weighted. -/
lemma cutRegBim_tensorPreservesQI {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    {wt₂ : ∀ {a b : Fin 8}, Q₂.Hom a b → ℕ} (hw₂ : IsWeighted R wt₂ D₂) (v₂ : Fin 8)
    {Y Y' : DifferentialGradedModule.{0, 0, 0} (oppAlgebra (p1LocV R true))}
    (f : Y ⟶ Y') (hf : QuasiIso ((forgetToCochainComplex _).map f)) :
    QuasiIso ((forgetToCochainComplex _).map ((tensorCompFunctor (cutRegBim D₂ isPin₂ hpf₂ v₂)).map f)) := by
  obtain ⟨wt₁, hw₁⟩ := p1Drin_exists_weighted (R := R) true (p1TestsV R true)
  exact oppBim_tensorPreservesQI _ (rightCutRegBim_kProj _ _ _ _ _ _
    (@shuffleInclL2_leftOrthogonal R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
      (p1DrinV_pinFree R) hpf₂ wt₁ wt₂ hw₁ hw₂)) f hf

/-- Unflipping a right DG `Sᵒᵖ`-module to a `(S, degreeZero R R)`-bimodule. -/
abbrev oppBim_unflip {S : DifferentialGradedAlgebra.{0, 0} R}
    (Z : DifferentialGradedModule.{0, 0, 0} (oppAlgebra S)) :
    Bimodule S (degreeZero R R) :=
  restrictLeft (AntiHom.doubleRev S) (flip Z)

/-- Underlying bimodule isomorphism `compTensor (oppBim M) (regularRight (baseHom Tᵒᵖ)) ≅ flip M.rightModule`. -/
def oppBim_eB {T S : DifferentialGradedAlgebra.{0, 0} R} (M : Bimodule T S) :
    compTensor (oppBim M) (regularRight (baseHom (oppAlgebra T))) ≅ flip M.rightModule :=
  let ψ := baseHom (oppAlgebra T)
  let N := compTensor (oppBim M) (regularRight ψ)
  let M₁ := (restrictScalarsFunctor ψ).obj (oppBim M).rightModule
  let M₂ := (flip M.rightModule).rightModule
  let idM : M₁ ≅ M₂ :=
    { hom :=
        { toFun := (LinearMap.id : M.rightModule.M →ₗ[R] M.rightModule.M)
          map_smul := fun b r ↦ by
            let r0 : R := r
            have hr : r = r0 • (1 : (degreeZero R R).A) := ((smul_eq_mul r0 1).trans (mul_one r0)).symm
            let b1 : M₁.M := b; let b2 : M₂.M := b
            let _ : Module (degreeZero R R).Aᵐᵒᵖ M₁.M := M₁.rmodule
            let _ : Module (degreeZero R R).Aᵐᵒᵖ M₂.M := M₂.rmodule
            change MulOpposite.op r • b1 = MulOpposite.op r • b2
            rw [hr, MulOpposite.op_smul, M₁.isScalarTower.smul_assoc, M₂.isScalarTower.smul_assoc,
              MulOpposite.op_one, one_smul, one_smul]
          map_grading := fun _ _ h ↦ h
          map_d := LinearMap.ext fun _ ↦ rfl }
      inv :=
        { toFun := (LinearMap.id : M.rightModule.M →ₗ[R] M.rightModule.M)
          map_smul := fun b r ↦ by
            let r0 : R := r
            have hr : r = r0 • (1 : (degreeZero R R).A) := ((smul_eq_mul r0 1).trans (mul_one r0)).symm
            let b1 : M₁.M := b; let b2 : M₂.M := b
            let _ : Module (degreeZero R R).Aᵐᵒᵖ M₁.M := M₁.rmodule
            let _ : Module (degreeZero R R).Aᵐᵒᵖ M₂.M := M₂.rmodule
            change MulOpposite.op r • b2 = MulOpposite.op r • b1
            rw [hr, MulOpposite.op_smul, M₁.isScalarTower.smul_assoc, M₂.isScalarTower.smul_assoc,
              MulOpposite.op_one, one_smul, one_smul]
          map_grading := fun _ _ h ↦ h
          map_d := LinearMap.ext fun _ ↦ rfl }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl) }
  let eR : N.rightModule ≅ (flip M.rightModule).rightModule :=
    tensorRegularRightIso ψ (oppBim M).rightModule ≪≫ idM
  have hact_eq : ∀ (m : ℤ) (a : (oppAlgebra S).grading m) (x : N.rightModule.M),
      eR.hom.toFun (leftActionTotal (oppAlgebra S) (degreeZero R R) N.rightModule N.leftAction.val a.1 x) =
        leftActionTotal (oppAlgebra S) (degreeZero R R) (flip M.rightModule).rightModule
          (flip M.rightModule).leftAction.val a.1 (eR.hom.toFun x) := fun m a x ↦
    LinearMap.congr_fun (tensorObj_linearMap_ext (regularRight ψ) (oppBim M).rightModule
      (eR.hom.toFun.comp (leftActionTotal (oppAlgebra S) (degreeZero R R) N.rightModule N.leftAction.val a.1))
      ((leftActionTotal (oppAlgebra S) (degreeZero R R) (flip M.rightModule).rightModule
        (flip M.rightModule).leftAction.val a.1).comp eR.hom.toFun) fun b s ↦ by
        change (tensorRegularRightIso ψ (oppBim M).rightModule).hom.toFun
          (leftActionTotal (oppAlgebra S) (degreeZero R R) N.rightModule N.leftAction.val a.1
            (pureT (J := regularRight ψ) (oppBim M).rightModule b s)) =
          leftActionTotal (oppAlgebra S) (degreeZero R R) (flip M.rightModule).rightModule
            (flip M.rightModule).leftAction.val a.1
            ((tensorRegularRightIso ψ (oppBim M).rightModule).hom.toFun
              (pureT (J := regularRight ψ) (oppBim M).rightModule b s))
        rw [compTensor_leftActionTotal_tensorPure, tensorRegularRightIso_hom_pure,
          tensorRegularRightIso_hom_pure]
        have hL_eq : ∀ y : (oppBim M).rightModule.M,
            leftActionTotal (oppAlgebra S) (oppAlgebra T) (oppBim M).rightModule (oppBim M).leftAction.val a.1 y =
            leftActionTotal (oppAlgebra S) (degreeZero R R) (flip M.rightModule).rightModule
              (flip M.rightModule).leftAction.val a.1 y := fun y ↦ by
          induction y using DirectSum.Decomposition.inductionOn M.rightModule.grading with
          | zero => simp
          | add u v hu hv => simp only [map_add, hu, hv]
          | @homogeneous q y =>
            rw [oppBim_leftAction_eq M a y,
              leftActionTotal_eq_action_v (flip M.rightModule) a y,
              flip_leftAction M.rightModule a y]
        let sT : (oppAlgebra T).A := s
        change op sT • leftActionTotal (oppAlgebra S) (oppAlgebra T) (oppBim M).rightModule
            (oppBim M).leftAction.val a.1 b =
          leftActionTotal (oppAlgebra S) (degreeZero R R) (flip M.rightModule).rightModule
            (flip M.rightModule).leftAction.val a.1 (op sT • b)
        rw [← hL_eq (op sT • b)]
        induction sT using DirectSum.Decomposition.inductionOn (oppAlgebra T).grading with
        | zero => simp [MulOpposite.op_zero, zero_smul, map_zero]
        | add s₁ s₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
        | @homogeneous q sT =>
          exact (DifferentialGraded.leftActionTotal_commutes (oppAlgebra S) (oppAlgebra T)
            (oppBim M).rightModule (oppBim M).leftAction.val (oppBim M).leftAction.property a sT b).symm) x
  { hom :=
      { rightHom := eR.hom
        map_left := fun m p a x ↦ by
          rw [← leftActionTotal_eq_action_v N a x,
            ← leftActionTotal_eq_action_v (flip M.rightModule) a (eR.hom.gradedMap p x)]
          exact hact_eq m a x.1 }
    inv :=
      { rightHom := eR.inv
        map_left := fun m p a y ↦ by
          have hinv : ∀ w, eR.hom.toFun (eR.inv.toFun w) = w := fun w ↦
            LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun eR.inv_hom_id) w
          have hinj : ∀ {u v : N.rightModule.M}, eR.hom.toFun u = eR.hom.toFun v → u = v := fun huv ↦ by
            have h := congrArg eR.inv.toFun huv
            have hc : ∀ w, eR.inv.toFun (eR.hom.toFun w) = w := fun w ↦
              LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun eR.hom_inv_id) w
            rwa [hc, hc] at h
          apply hinj
          rw [← leftActionTotal_eq_action_v N a (eR.inv.gradedMap p y),
            ← leftActionTotal_eq_action_v (flip M.rightModule) a y, hact_eq m a]
          rw [hinv, show eR.hom.toFun (eR.inv.gradedMap p y).1 = y.1 from hinv y.1] }
    hom_inv_id := Bimodule.Hom.ext eR.hom_inv_id
    inv_hom_id := Bimodule.Hom.ext eR.inv_hom_id }

/-- Double-flip isomorphism `flipModule (oppBim_unflip Z) ≅ Z`. -/
def oppBim_ufIso {S : DifferentialGradedAlgebra.{0, 0} R}
    (Z : DifferentialGradedModule.{0, 0, 0} (oppAlgebra S)) :
    flipModule (oppBim_unflip Z) ≅ Z :=
  let uZ := oppBim_unflip Z
  have huf_smul : ∀ (a : (oppAlgebra S).A) (x : (flipModule uZ).M),
      (flipUnderlying uZ (op a • x) : Z.M) =
        @HSMul.hSMul _ Z.M Z.M (@instHSMul _ _ Z.rmodule.toSMul) (op a) (flipUnderlying uZ x) := fun a x ↦ by
    induction a using DirectSum.Decomposition.inductionOn (oppAlgebra S).grading with
    | zero => simp only [MulOpposite.op_zero, zero_smul, map_zero]
    | add a₁ a₂ h₁ h₂ => rw [MulOpposite.op_add, add_smul, map_add, h₁, h₂, add_smul]
    | @homogeneous m a =>
      induction x using DirectSum.Decomposition.inductionOn (flipModule uZ).grading with
      | zero => simp only [smul_zero, map_zero]
      | add x₁ x₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
      | @homogeneous n x =>
        have hx' : flipUnderlying uZ x.1 ∈ Z.grading n := (flipUnderlying_grading uZ n x.1).1 x.2
        have haS : (opposite R S).equiv a.1 ∈ S.grading m := ((opposite R S).mem_grading_iff m a.1).1 a.2
        have h := flipUnderlying_action' uZ a.2 x.2
        have hlu : leftActionTotal S (degreeZero R R) uZ.rightModule uZ.leftAction.val
            ((opposite R S).equiv a.1) (flipUnderlying uZ x.1) =
            oppLeftActionRingHom Z ((AntiHom.doubleRev S).toAlgebraHom ((opposite R S).equiv a.1))
              (flipUnderlying uZ x.1) := by
          rw [leftActionTotal_eq_action_v uZ (⟨_, haS⟩ : S.grading m)
            (⟨_, hx'⟩ : uZ.rightModule.grading n), Bimodule.restrictLeft_action]
          exact flip_leftAction Z ((AntiHom.doubleRev S).gradingMap m ⟨_, haS⟩)
            (⟨_, hx'⟩ : (flip Z).rightModule.grading n)
        rw [hlu] at h
        refine h.trans ?_
        have hdr : (opposite R (oppAlgebra S)).equiv
            ((AntiHom.doubleRev S).toAlgebraHom ((opposite R S).equiv a.1)) = a.1 := by
          change (rev (oppAlgebra S)).symm (rev (oppAlgebra S) (rev S ((rev S).symm a.1))) = a.1
          simp
        rw [oppLeftActionRingHom_apply_mem Z ((AntiHom.doubleRev S).map_grading m _ haS) hx',
          hdr, smul_smul, elc_negOnePowR_sq, one_smul]
  { hom :=
      { toFun := (flipUnderlying uZ).toLinearMap
        map_smul := fun x a ↦ huf_smul a x
        map_grading := fun n x hx ↦ (flipUnderlying_grading uZ n x).1 hx
        map_d := LinearMap.ext fun x ↦ flipUnderlying_d uZ x }
    inv :=
      { toFun := (flipUnderlying uZ).symm.toLinearMap
        map_smul := fun y a ↦ by
          let e : (flipModule uZ).M ≃ₗ[R] Z.M := flipUnderlying uZ
          apply e.injective
          change e (e.symm (op a • y)) = e (op a • e.symm y)
          rw [e.apply_symm_apply]
          exact ((huf_smul a (e.symm y)).trans
            (congrArg (@HSMul.hSMul _ Z.M Z.M (@instHSMul _ _ Z.rmodule.toSMul) (op a))
              (e.apply_symm_apply y))).symm
        map_grading := fun n y hy ↦ flipUnderlying_symm_grading uZ hy
        map_d := LinearMap.ext fun y ↦ (flipUnderlying_symm_d uZ y).symm }
    hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ (flipUnderlying uZ).symm_apply_apply x)
    inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ (flipUnderlying uZ).apply_symm_apply y) }

/-- Underlying `degreeZero R R`-module isomorphism `tensorObj (oppBim M) Z ≅ tensorObj (oppBim_unflip Z) M.rightModule`. -/
def oppBim_tensorUnflipIso {T S : DifferentialGradedAlgebra.{0, 0} R} (M : Bimodule T S)
    (Z : DifferentialGradedModule.{0, 0, 0} (oppAlgebra S)) :
    restrictScalars (baseHom (oppAlgebra T)) (tensorObj (oppBim M) Z) ≅
      tensorObj (oppBim_unflip Z) M.rightModule :=
  let ψ := baseHom (oppAlgebra T)
  let N := compTensor (oppBim M) (regularRight ψ)
  let eB := oppBim_eB M
  let eBT : tensorObj N Z ≅ tensorObj (flip M.rightModule) Z :=
    { hom := (tensorModuleNatTrans eB.hom).app Z
      inv := (tensorModuleNatTrans eB.inv).app Z
      hom_inv_id := DifferentialGradedModule.Hom.ext (tensorObj_linearMap_ext N Z _ _ fun z x ↦ by
        change (tensorHomOfBimoduleHom eB.inv Z).toFun ((tensorHomOfBimoduleHom eB.hom Z).toFun
          (pureT (J := N) Z z x)) = pureT (J := N) Z z x
        rw [tensorHomOfBimoduleHom_pure, tensorHomOfBimoduleHom_pure]
        exact congrArg (pureT (J := N) Z z)
          (LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun
            (congrArg Bimodule.Hom.rightHom eB.hom_inv_id)) x))
      inv_hom_id := DifferentialGradedModule.Hom.ext (tensorObj_linearMap_ext (flip M.rightModule) Z _ _ fun z x ↦ by
        change (tensorHomOfBimoduleHom eB.hom Z).toFun ((tensorHomOfBimoduleHom eB.inv Z).toFun
          (pureT (J := flip M.rightModule) Z z x)) = pureT (J := flip M.rightModule) Z z x
        rw [tensorHomOfBimoduleHom_pure, tensorHomOfBimoduleHom_pure]
        exact congrArg (pureT (J := flip M.rightModule) Z z)
          (LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun
            (congrArg Bimodule.Hom.rightHom eB.inv_hom_id)) x)) }
  (tensorRegularRightIso ψ (tensorObj (oppBim M) Z)).symm ≪≫
    (assocIso (oppBim M) (regularRight ψ) Z).symm ≪≫
    eBT ≪≫
    (tensorCompFunctor (flip M.rightModule)).mapIso (oppBim_ufIso Z).symm ≪≫
    (tensorFlipIso (oppBim_unflip Z) M.rightModule).symm

lemma oppBim_tensorUnflipIso_inv_pure {T S : DifferentialGradedAlgebra.{0, 0} R}
    (M : Bimodule T S) (Z : DifferentialGradedModule.{0, 0, 0} (oppAlgebra S))
    {p q : ℤ} {x : M.rightModule.M} {z : Z.M}
    (hx : x ∈ M.rightModule.grading p) (hz : z ∈ Z.grading q) :
    ((oppBim_tensorUnflipIso M Z).inv.toFun
      (pureT (J := oppBim_unflip Z) M.rightModule x z) : (tensorObj (oppBim M) Z).M) =
      ((p * q).negOnePow : ℤ) • pureT (J := oppBim M) Z z x := by
  let ψ := baseHom (oppAlgebra T)
  let uZ := oppBim_unflip Z
  let N := compTensor (oppBim M) (regularRight ψ)
  have h1 : (psi uZ M.rightModule).toFun (pureT (J := uZ) M.rightModule x z) =
      ((p * q).negOnePow : ℤ) • pureT (J := flip M.rightModule) (flipModule uZ)
        ((flipUnderlying uZ).symm z) x := by
    rw [show pureT (J := uZ) M.rightModule x z = ((tensorDGFunctor uZ).pure M.rightModule).toLinearMap x z from rfl,
      psi_pure, psiLinear_apply_mem uZ M.rightModule hx hz, flipTensorPure_apply, Int.cast_smul_eq_zsmul]
  change (tensorRegularRightIso ψ (tensorObj (oppBim M) Z)).hom.toFun
    ((assocForward (oppBim M) (regularRight ψ) Z).toFun
      ((tensorHomOfBimoduleHom (oppBim_eB M).inv Z).toFun
        (((tensorCompFunctor (flip M.rightModule)).map (oppBim_ufIso Z).hom).toFun
          ((psi uZ M.rightModule).toFun (pureT (J := uZ) M.rightModule x z))))) = _
  rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
  refine congrArg (((p * q).negOnePow : ℤ) • ·) ?_
  rw [tensorCompFunctor_map_pure' (flip M.rightModule) (oppBim_ufIso Z).hom ((flipUnderlying uZ).symm z) x]
  have hz' : (oppBim_ufIso Z).hom.toFun ((flipUnderlying uZ).symm z) = z := (flipUnderlying uZ).apply_symm_apply z
  rw [hz', tensorHomOfBimoduleHom_pure (oppBim_eB M).inv Z z x]
  have hx' : (oppBim_eB M).inv.rightHom.toFun x =
      (tensorRegularRightIso ψ (oppBim M).rightModule).inv.toFun x := rfl
  have htr : (tensorRegularRightIso ψ (oppBim M).rightModule).inv.toFun x =
      ((tensorDGFunctor (regularRight ψ)).pure (oppBim M).rightModule).toLinearMap x (1 : (oppAlgebra T).A) := by
    have h := tensorRegularRightIso_hom_pure ψ (oppBim M).rightModule x (1 : (oppAlgebra T).A)
    rw [MulOpposite.op_one, one_smul] at h
    exact (congrArg (tensorRegularRightIso ψ (oppBim M).rightModule).inv.toFun h.symm).trans
      (LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun
        (tensorRegularRightIso ψ (oppBim M).rightModule).hom_inv_id) _)
  rw [hx', htr]
  change (tensorRegularRightIso ψ (tensorObj (oppBim M) Z)).hom.toFun
    ((assocForward (oppBim M) (regularRight ψ) Z).toFun
      ((tensorPure (compTensor (oppBim M) (regularRight ψ)) Z).toLinearMap z
        ((tensorPure (regularRight ψ) (oppBim M).rightModule).toLinearMap x (1 : (oppAlgebra T).A)))) = _
  rw [assocForward_pure, tensorRegularRightIso_hom_pure, MulOpposite.op_one, one_smul]

/-- Flipped `GrCpx.Hom` comparing `X ⊗_{V₁} (oppBim_unflip Y)` to `leftIdemCut (shuffleLeftBim D₂) eU2`. -/
def shuffleLeftCutFlippedHom {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (v₁ v₂ : Fin 8)
    (eU1 : (p1LocU R true).A) (he10 : eU1 ∈ (p1LocU R true).grading 0) (he1i : eU1 * eU1 = eU1)
    (he1d : (p1LocU R true).d eU1 = 0)
    (eU2 : (@shuffleDGA2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂).A)
    (he20 : eU2 ∈ (@shuffleDGA2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂).grading 0)
    (he2i : eU2 * eU2 = eU2)
    (he2d : (@shuffleDGA2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂).d eU2 = 0)
    (he2_eq : eU2 = (@shuffleInclL2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂).toAlgebraHom eU1 *
      (@shuffleInclR2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
        (p1DrinU_pinFree R) hpf₂).toAlgebraHom (@vertexIdempotent R (Fin 8) _ Q₂ v₂)) :
    GrCpx.Hom
      (GrCpx.ofDGM (tensorObj (oppBim_unflip (leftIdemCut (p1SuccBim R true) eU1 he10 he1i he1d))
        (rightCutRegBim
          (@shuffleInclL2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
            (p1DrinV_pinFree R) hpf₂)
          ((@shuffleInclR2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
            (p1DrinV_pinFree R) hpf₂).toAlgebraHom (vertexIdempotent R v₂))
          ((@shuffleInclR2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
            (p1DrinV_pinFree R) hpf₂).map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂))
          (by rw [← map_mul, vertexIdempotent_mul_self])
          (by
            rw [← (@shuffleInclR2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
              (p1DrinV_pinFree R) hpf₂).map_d,
              (dKeep_eq_d_of_isPinFree D₂ isPin₂ (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂)).symm.trans
                (dKeep_vertexIdempotent (R := R) D₂ isPin₂ v₂), map_zero])
          (fun a ↦ by
            induction a using DirectSum.Decomposition.inductionOn (p1LocV R true).grading with
            | zero => simp [map_zero, mul_zero, zero_mul]
            | add u v hu hv => simp only [map_add, mul_add, add_mul, hu, hv]
            | @homogeneous m a =>
              have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
                (p1DrinV_pinFree R) hpf₂ m 0 a.1 (vertexIdempotent R v₂) a.2
                (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂)
                (Or.inr (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂))
              rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
              exact h.symm)).rightModule))
      (GrCpx.ofDGM (leftIdemCut (shuffleLeftBim D₂ isPin₂ hpf₂) eU2 he20 he2i he2d)) :=
  let Y := leftIdemCut (p1SuccBim R true) eU1 he10 he1i he1d
  let f := shuffleLeftCutHom D₂ isPin₂ hpf₂ v₁ v₂ eU1 he10 he1i he1d eU2 he20 he2i he2d he2_eq
  let e := oppBim_tensorUnflipIso _ Y
  { toFun := f.toFun.comp e.inv.toFun
    map_gr := fun m x hx ↦ f.map_grading m _ (e.inv.map_grading m x hx)
    map_d := fun x ↦ by
      simp only [LinearMap.comp_apply]
      have h1 := LinearMap.congr_fun e.inv.map_d x
      have h2 := LinearMap.congr_fun f.map_d (e.inv.toFun x)
      exact (congrArg f.toFun h1).trans h2 }

/-- Zero-sign formula for `shuffleLeftCutFlippedHom` on a pure tensor `pureT s y`. -/
lemma shuffleLeftCutFlippedHom_pure {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (v₁ v₂ : Fin 8)
    (eU1 : (p1LocU R true).A) (he10 he1i he1d) (eU2 he20 he2i he2d he2_eq)
    (s : (@cutRegBim R _ Q₂ D₂ isPin₂ hpf₂ v₂).rightModule.M)
    (y : (oppBim_unflip (leftIdemCut (p1SuccBim R true) eU1 he10 he1i he1d)).rightModule.M)
    (j : SuccIdx) :
    TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂)
      ((shuffleLeftCutFlippedHom D₂ isPin₂ hpf₂ v₁ v₂ eU1 he10 he1i he1d eU2 he20 he2i he2d he2_eq).toFun
        (pureT (J := oppBim_unflip (leftIdemCut (p1SuccBim R true) eU1 he10 he1i he1d)) _ s y)).1 j =
    ∑ l : SuccIdx,
      TwistEnd.val (shuffleLeftData D₂ isPin₂ hpf₂)
        ((shuffleLeftHom D₂ isPin₂ hpf₂).toAlgebraHom s.1) j l *
      (@shuffleInclL2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
        (p1DrinU_pinFree R) hpf₂).toAlgebraHom (TwistCol.ent (p1SuccDataU R true) y.1 l) := by
  let S_V := @shuffleDGA2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
    (p1DrinV_pinFree R) hpf₂
  let ιU := @shuffleInclL2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
    (p1DrinU_pinFree R) hpf₂
  let Y := leftIdemCut (p1SuccBim R true) eU1 he10 he1i he1d
  let uY := oppBim_unflip Y
  let ιV := @shuffleInclL2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
    (p1DrinV_pinFree R) hpf₂
  let eR_V : S_V.A := (@shuffleInclR2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
    (p1DrinV_pinFree R) hpf₂).toAlgebraHom (vertexIdempotent R v₂)
  let Φ := shuffleLeftCutFlippedHom D₂ isPin₂ hpf₂ v₁ v₂ eU1 he10 he1i he1d eU2 he20 he2i he2d he2_eq
  let M_L := shuffleLeftBim D₂ isPin₂ hpf₂
  let MT := (oppBim M_L).rightModule
  let X_M : DifferentialGraded.Bimodule S_V (p1LocV R true) := rightCutRegBim ιV eR_V
    ((@shuffleInclR2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
      (p1DrinV_pinFree R) hpf₂).map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂))
    (by rw [← map_mul, vertexIdempotent_mul_self])
    (by
      rw [← (@shuffleInclR2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
        (p1DrinV_pinFree R) hpf₂).map_d,
        (dKeep_eq_d_of_isPinFree D₂ isPin₂ (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂)).symm.trans
          (dKeep_vertexIdempotent (R := R) D₂ isPin₂ v₂), map_zero])
    (fun a ↦ by
      induction a using DirectSum.Decomposition.inductionOn (p1LocV R true).grading with
      | zero => simp [map_zero, mul_zero, zero_mul]
      | add u v hu hv => simp only [map_add, mul_add, add_mul, hu, hv]
      | @homogeneous m a =>
        have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
          (p1DrinV_pinFree R) hpf₂ m 0 a.1 (vertexIdempotent R v₂) a.2
          (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂)
          (Or.inr (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂))
        rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
        exact h.symm)
  have hmain : ∀ (s0 : X_M.rightModule.M) (y0 : uY.rightModule.M),
      TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂) (Φ.toFun (pureT (J := uY) X_M.rightModule s0 y0)).1 j =
      ∑ l : SuccIdx, TwistEnd.val (shuffleLeftData D₂ isPin₂ hpf₂)
        ((shuffleLeftHom D₂ isPin₂ hpf₂).toAlgebraHom s0.1) j l *
        ιU.toAlgebraHom (TwistCol.ent (p1SuccDataU R true) y0.1 l) := by
    intro s0 y0
    induction s0 using DirectSum.Decomposition.inductionOn X_M.rightModule.grading with
    | zero =>
      simp only [map_zero, LinearMap.zero_apply]
      change TwistCol.ent _ (0 : MT.M) j = _
      exact (show TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂) 0 j = 0 from rfl).trans (by
        rw [show (0 : X_M.rightModule.M).1 = 0 from rfl, map_zero]
        simp only [show ∀ l, TwistEnd.val (shuffleLeftData D₂ isPin₂ hpf₂) 0 j l = 0 from fun _ ↦ rfl, zero_mul, Finset.sum_const_zero])
    | add s₁ s₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply]
      change TwistCol.ent _ (Φ.toFun (pureT (J := uY) X_M.rightModule s₁ y0)).1 j +
        TwistCol.ent _ (Φ.toFun (pureT (J := uY) X_M.rightModule s₂ y0)).1 j = _
      rw [h₁, h₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show (s₁ + s₂).1 = s₁.1 + s₂.1 from rfl, map_add, TwistEnd.val_add, add_mul]
    | @homogeneous p s0 =>
      induction y0 using DirectSum.Decomposition.inductionOn uY.rightModule.grading with
      | zero =>
        simp only [map_zero]
        change TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂) (0 : MT.M) j = _
        rw [show TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂) (0 : MT.M) j = 0 from rfl]
        symm; exact Finset.sum_eq_zero fun l _ ↦ by
          rw [show TwistCol.ent (p1SuccDataU R true) (0 : Y.M).1 l = 0 from rfl, map_zero, mul_zero]
      | add y₁ y₂ h₁ h₂ =>
        simp only [map_add]
        change TwistCol.ent _ (Φ.toFun (pureT (J := uY) X_M.rightModule s0.1 y₁)).1 j +
          TwistCol.ent _ (Φ.toFun (pureT (J := uY) X_M.rightModule s0.1 y₂)).1 j = _
        rw [h₁, h₂, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [show TwistCol.ent (p1SuccDataU R true) (y₁ + y₂).1 l =
          TwistCol.ent (p1SuccDataU R true) y₁.1 l + TwistCol.ent (p1SuccDataU R true) y₂.1 l from rfl,
          map_add, mul_add]
      | @homogeneous q y0 =>
        have hstep1 := oppBim_tensorUnflipIso_inv_pure X_M Y s0.2 y0.2
        have hcoe_f : (Φ.toFun (pureT (J := uY) X_M.rightModule s0.1 y0.1)).1 =
            ((p * q).negOnePow : ℤ) •
              ((shuffleLeftCutHom D₂ isPin₂ hpf₂ v₁ v₂ eU1 he10 he1i he1d eU2 he20 he2i he2d he2_eq).toFun
                (pureT (J := cutRegBim D₂ isPin₂ hpf₂ v₂) Y y0.1 s0.1)).1 := by
          change ((shuffleLeftCutHom D₂ isPin₂ hpf₂ v₁ v₂ eU1 he10 he1i he1d eU2 he20 he2i he2d he2_eq).toFun
            ((oppBim_tensorUnflipIso X_M Y).inv.toFun (pureT (J := uY) X_M.rightModule s0.1 y0.1))).1 = _
          rw [hstep1, map_zsmul]; rfl
        rw [hcoe_f, show ∀ (c : ℤ) (v : MT.M), TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂) (c • v) j =
          c • TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂) v j from fun _ _ ↦ rfl]
        rw [shuffleLeftCutHom_pure]
        let incY : MT.M := ⟨fun l ↦ ιU.toAlgebraHom (TwistCol.ent (p1SuccDataU R true) y0.1.1 l), fun l ↦
          ((map_mul ιU.toAlgebraHom ((p1SuccDataU R true).f l)
            (TwistCol.ent (p1SuccDataU R true) y0.1.1 l)).symm).trans
            (congrArg _ (TwistCol.f_ent (p1SuccDataU R true) y0.1.1 l))⟩
        have hincY_mem : incY ∈ M_L.rightModule.grading q := fun l ↦
          ιU.map_grading _ _ (y0.2 l)
        have hs_mem : rev S_V s0.1.1 ∈ (oppAlgebra S_V).grading p := by
          rw [(opposite R S_V).mem_grading_iff]
          change (rev S_V).symm (rev S_V s0.1.1) ∈ S_V.grading p
          rw [LinearEquiv.symm_apply_apply]; exact s0.2
        let S_U := @shuffleDGA2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
          (p1DrinU_pinFree R) hpf₂
        have hact : (op (rev S_V s0.1.1) • incY : MT.M) =
            ((p * q).negOnePow : ℤ) •
              leftActionTotal S_V S_U M_L.rightModule M_L.leftAction.val s0.1.1 incY := by
          have h := tensorActionApply_includeLeft S_V S_U M_L ⟨rev S_V s0.1.1, hs_mem⟩ ⟨incY, hincY_mem⟩
          change tensorActionApply S_V S_U M_L
            (GradedTensorProduct.includeLeft (oppAlgebra S_V).grading S_U.grading (rev S_V s0.1.1)) incY = _
          rw [h, Units.smul_def]
          congr 1
          exact congrArg (fun a ↦ leftActionTotal S_V S_U M_L.rightModule M_L.leftAction.val a incY)
            ((opposite R S_V).equiv.apply_symm_apply s0.1.1)
        rw [hact, show ∀ (c : ℤ) (v : MT.M), TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂) (c • v) j =
          c • TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂) v j from fun _ _ ↦ rfl,
          smul_smul, twistBim_negOnePow_sq, one_zsmul]
        let s0' : S_V.grading p := ⟨s0.1.1, s0.2⟩
        let incY' : M_L.rightModule.grading q := ⟨incY, hincY_mem⟩
        have hla := (LinearMap.congr_fun (leftActionTotal_apply S_V S_U M_L.rightModule M_L.leftAction.val p s0') incY).trans
          (totalizeCochain_apply_of_eq S_U M_L.rightModule p q (q + p) rfl (M_L.leftAction.val.action p s0') incY')
        exact congrArg (fun v ↦ TwistCol.ent (shuffleLeftData D₂ isPin₂ hpf₂) v j) hla
  exact hmain s y

/-- Promote a strict DG module map with a two-sided `R`-linear inverse that preserves grading to a
strict DG module isomorphism. -/
def dgmIsoOfInv {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A}
    (f : M ⟶ N) (g : N.M →ₗ[R] M.M)
    (hgf : ∀ x, g (f.toFun x) = x) (hfg : ∀ y, f.toFun (g y) = y)
    (hg_gr : ∀ m y, y ∈ N.grading m → g y ∈ M.grading m) : M ≅ N :=
  let finv : N ⟶ M :=
    { toFun := g
      map_smul := fun y a ↦ by
        have hinj : ∀ u v : M.M, f.toFun u = f.toFun v → u = v := fun u v h ↦ by rw [← hgf u, ← hgf v, h]
        exact hinj _ _ (by rw [hfg, f.map_smul, hfg])
      map_grading := hg_gr
      map_d := LinearMap.ext fun y ↦ by
        have h := LinearMap.congr_fun f.map_d (g y)
        change f.toFun (M.d (g y)) = N.d (f.toFun (g y)) at h
        rw [hfg y] at h
        exact (congrArg g h.symm).trans (hgf (M.d (g y))) }
  { hom := f
    inv := finv
    hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hgf)
    inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hfg) }

lemma succIdx_vert_eq_4 {j : SuccIdx} (h : j.vert = 4) : j = .e := by
  cases j <;> simp [SuccIdx.vert] at h ⊢

lemma succIdx_vert_eq_5 {j : SuccIdx} (h : j.vert = 5) : j = .h := by
  cases j <;> simp [SuccIdx.vert] at h ⊢

abbrev p1UDeg (R : Type) [CommRing R] {a b : Fin 8} (e : (p1QU R).Hom a b) : ℤ :=
  @QuiverDGData.degree R _ 8 (p1QU R) (p1DrinUData R) a b e

abbrev p1VDeg (R : Type) [CommRing R] {a b : Fin 8} (e : (p1QV R).Hom a b) : ℤ :=
  @QuiverDGData.degree R _ 8 (p1QV R) (p1DrinVData R) a b e

lemma p1Ve_d_V (v : Fin 8) : (p1LocV R true).d (p1Ve R v) = 0 :=
  (@dKeep_eq_d_of_isPinFree R _ 8 (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) _
    (HasPinCount.vertexIdempotent (R := R) (Q := p1QV R) (p1DrinVIsPin R) v)).symm.trans (p1Ve_d R v)

def dgmHomToGrCpx {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (g : M ⟶ N) :
    GrCpx.Hom (GrCpx.ofDGM M) (GrCpx.ofDGM N) :=
  ⟨g.toFun, g.map_grading, fun x ↦ LinearMap.congr_fun g.map_d x⟩

def dgmIsoToGrCpx {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (e : M ≅ N) :
    GrCpx.Iso (GrCpx.ofDGM M) (GrCpx.ofDGM N) :=
  ⟨dgmHomToGrCpx e.hom, dgmHomToGrCpx e.inv,
    fun x ↦ LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun e.hom_inv_id) x,
    fun y ↦ LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun e.inv_hom_id) y⟩

end OppBimSec

end IntegralARC.Crossing
