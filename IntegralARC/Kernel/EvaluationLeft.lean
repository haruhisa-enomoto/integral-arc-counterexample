module

public import IntegralARC.Kernel.InducedLeft
public import IntegralARC.Kernel.SelfCorner
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleRestrictLeft

/-! # Evaluation on a restricted module factors through extension on the left -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits IntegralARC.Lift DifferentialGraded
  DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule MulOpposite
open scoped TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type} [CommRing k] {A B S : DifferentialGradedAlgebra.{0,0} k}

theorem lact_restrict (φ : A.Hom S) (P : Bimodule S B) (a : A.A) :
    lact (Bimodule.restrictLeft φ P) a = lact P (φ.toAlgebraHom a) := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => exact (map_zero _).trans ((congrArg (lact P) (map_zero φ.toAlgebraHom)).trans (map_zero _)).symm
  | add a b ha hb => simp only [lact, map_add] at *; rw [ha, hb]
  | @homogeneous n a =>
    unfold lact
    rw [leftActionTotal_apply A B _ _ n a]
    exact (leftActionTotal_apply S B P.rightModule P.leftAction.val n (φ.gradingMap n a)).symm

variable (B S)

abbrev evalLeftHom : (tensorAlgebra (oppAlgebra S) B).Hom (tensorProduct S (tensorAlgebra B B)) :=
  tensorHomPair (oppOppInv S) (tensorInclRight (oppAlgebra B) B)

variable {S} (Y : DifferentialGradedModule.{0,0,0} S)

abbrev evalLeftK :=
  restrictScalars (evalLeftHom B S) (dgExtModule Y (regΔ B))

abbrev evalLeft := ofTensorModule (oppAlgebra S) B (evalLeftK B Y)

theorem evalLeft_right (b : B.A) (z : Y.M ⊗[k] (regΔ B).M) :
    rightMulLin (evalLeft B Y).rightModule b z =
      dgExtAct Y (regΔ B) (GradedTensorProduct.of k S.grading (tensorAlgebra B B).grading
        ((1 : S.A) ⊗ₜ[k] (tensorInclRight (oppAlgebra B) B).toAlgebraHom b)) z := by
  refine (ofTensorRightModule_restrictScalars_smul (evalLeftHom B S)
    (dgExtModule Y (regΔ B)) b z).trans ?_
  rw [evalLeftHom, tensorHomPair_tmul, map_one]
  rfl

theorem evalLeft_act {n p q : ℤ} (a : S.grading n) (y : Y.grading p) (x : (regΔ B).grading q) :
    lact (evalLeft B Y) (rev S a.val) (y.val ⊗ₜ[k] x.val) =
      ((n * p).negOnePow : ℤ) • ((op a.val • y.val) ⊗ₜ[k] x.val : Y.M ⊗[k] (regΔ B).M) := by
  have hz : (y.val ⊗ₜ[k] x.val : Y.M ⊗[k] (regΔ B).M) ∈
      (ofTensorRightModule (oppAlgebra S) B (evalLeftK B Y)).grading (p+q) :=
    dgExtTmul_mem Y (regΔ B) y.property x.property
  refine (ofTensorModule_leftAction_apply (oppAlgebra S) B (evalLeftK B Y)
    ⟨_, (rev_mem _ _ _).mpr a.property⟩ ⟨_, hz⟩).trans ?_
  rw [GradedTensorProduct.includeLeft_apply]
  change (n * (p+q)).negOnePow • dgExtAct Y (regΔ B)
    ((evalLeftHom B S).toAlgebraHom (GradedTensorProduct.of k _ _ (_ ⊗ₜ[k] (1 : B.A))))
    (y.val ⊗ₜ[k] x.val) = _
  rw [evalLeftHom, tensorHomPair_tmul, oppOppInv_apply, map_one,
    dgExtAct_tmul Y (regΔ B) a _ y.val x, op_one, one_smul, Units.smul_def, smul_smul,
    ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  rw [Int.negOnePow_eq_iff]
  exact ⟨n*q, by ring⟩

variable {B} (φ : B.Hom S)
local notation "U" => restrictScalars φ Y
local notation "P" => Bimodule.restrictLeft (tensorInclLeft (oppAlgebra B) B) (evalBimodule (U))

theorem eval_right_incl (X : DifferentialGradedModule.{0,0,0} B)
    (b : B.A) (z : X.M ⊗[k] (regΔ B).M) :
    rightE X b z = dgExtAct X (regΔ B) (GradedTensorProduct.of k B.grading (tensorAlgebra B B).grading
      ((1 : B.A) ⊗ₜ[k] (tensorInclRight (oppAlgebra B) B).toAlgebraHom b)) z := by
  refine (ofTensorRightModule_restrictScalars_smul (evalHom B)
    (dgExtModule X (regΔ B)) b z).trans ?_
  have h1 : (1 : (oppAlgebra (tensorAlgebra B B)).A) =
      (opposite k (tensorAlgebra B B)).equiv.symm
        (GradedTensorProduct.of k (oppAlgebra B).grading B.grading
          ((opposite k B).equiv.symm 1 ⊗ₜ[k] 1)) := by
    rw [opp_symm_one]; exact (opp_symm_one _).symm
  rw [h1, evalHom_tmul, opp_symm_one]
  rfl

def evalLeftRightIso : (evalLeft B Y).rightModule ≅ (P).rightModule :=
  DifferentialGradedModule.Hom.isoOfBijective
    { toFun := LinearMap.id
      map_smul := fun z b ↦ by
        change rightMulLin (evalLeft B Y).rightModule b z = rightE (U) b z
        rw [evalLeft_right, eval_right_incl]
        exact (restrictExtIso φ Y (regΔ B)).hom.map_smul z
          ((tensorInclRight (oppAlgebra B) B).toAlgebraHom b)
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }
    Function.bijective_id

theorem evalLeft_compat (a : (oppAlgebra B).A) (z : (evalLeft B Y).rightModule.M) :
    (evalLeftRightIso Y φ).hom.toFun
      (lact (evalLeft B Y) ((DifferentialGradedAlgebra.oppHom φ).toAlgebraHom a) z) =
    lact (P) a ((evalLeftRightIso Y φ).hom.toFun z) := by
  rw [lact_restrict]
  obtain ⟨b, rfl⟩ := (rev B).surjective a
  rw [DifferentialGradedAlgebra.oppHom_apply]
  change lact (evalLeft B Y) (rev S (φ.toAlgebraHom ((rev B).symm (rev B b)))) z =
    leftE (U) ((tensorInclLeft (oppAlgebra B) B).toAlgebraHom (rev B b)) z
  rw [LinearEquiv.symm_apply_apply]
  induction b using DirectSum.Decomposition.inductionOn B.grading with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, leftE_zero]; exact congrFun (congrArg DFunLike.coe (map_zero _)) z
  | add b c hb hc =>
    rw [map_add, map_add, map_add, map_add, leftE_add, LinearMap.add_apply, ← hb, ← hc]
    exact LinearMap.congr_fun (map_add _ _ _) z
  | @homogeneous n b =>
    change _ = leftE (U) _ (show Y.M ⊗[k] (regΔ B).M from z)
    induction (show Y.M ⊗[k] (regΔ B).M from z) using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul y x =>
      induction y using DirectSum.Decomposition.inductionOn Y.grading with
      | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
      | add y y' h h' => rw [TensorProduct.add_tmul, map_add, map_add, h, h']
      | @homogeneous p y =>
        induction x using DirectSum.Decomposition.inductionOn (regΔ B).grading with
        | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
        | add x x' h h' => rw [TensorProduct.tmul_add, map_add, map_add, h, h']
        | @homogeneous q x =>
          have h := evalBimodule_leftAction (U) b (⟨1, SetLike.one_mem_graded _⟩ : B.grading 0) y x
          simp only [add_zero, one_mul, LinearEquiv.symm_apply_apply] at h
          exact (evalLeft_act B Y (φ.gradingMap n b) y x).trans h.symm

def evalLeftDerivedIso :
    derivedTensorFunctor (regular (tensorInclLeft (oppAlgebra B) B)) ⋙
        derivedTensorFunctor (evalBimodule (U)) ≅
      derivedTensorFunctor (regular (DifferentialGradedAlgebra.oppHom φ)) ⋙
        derivedTensorFunctor (evalLeft B Y) :=
  (colTensorRestrictIso _ (P) (evalBimodule (U)) (Iso.refl _)
    (fun a z ↦ LinearMap.congr_fun (lact_restrict _ _ a).symm z)).symm ≪≫
    colTensorRestrictIso _ (P) (evalLeft B Y) (evalLeftRightIso Y φ) (evalLeft_compat Y φ)

end IntegralARC.Kernel
