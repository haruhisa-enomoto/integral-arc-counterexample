module

public import IntegralARC.Lift.KroneckerTwoArrow
public import IntegralARC.Kernel.EvaluationBimodule

/-! # The Kronecker diagonal is the regular bimodule

The diagonal `(W_R)ᵉ`-module `Δ_W` of `KroneckerTwoArrow.lean` is the regular `W_R`-bimodule
read as a right `(W_R)ᵉ`-module (`kroneckerDiagIso`). All degrees of `W_R` are even, so no
Koszul sign appears. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open scoped TensorProduct DirectSum GradedTensorProduct

variable (R : Type) [CommRing R]

/-- The action on `Δ_W` is the action of the regular bimodule. -/
theorem kroneckerDiagAct_eq (t : (tensorAlgebra (kroneckerDGA R).toDGA (kroneckerDGA R).toDGA).A)
    (x : KroneckerCarrier R) :
    kroneckerDiagAct R t x = tensorActionApply (kroneckerDGA R).toDGA (kroneckerDGA R).toDGA
      (Bimodule.regular (kroneckerDGA R).toDGA.idHom) t x := by
  let W := kroneckerDGA R
  let M := Bimodule.regular W.toDGA.idHom
  let eOf := GradedTensorProduct.of R (oppAlgebra W.toDGA).grading W.toDGA.grading
  induction x using DirectSum.Decomposition.inductionOn W.toDGA.grading with
  | zero => exact (map_zero _).trans (tensorActionApply_zero_right _ _ M t).symm
  | add x₁ x₂ h₁ h₂ =>
    exact (map_add _ _ _).trans (by rw [h₁, h₂]; exact (tensorActionApply_add_right _ _ M t x₁ x₂).symm)
  | @homogeneous p x =>
  let act : (tensorAlgebra W.toDGA W.toDGA).A →ₗ[R] Module.End R W.toDGA.A :=
    (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ (tensorActionAlgHom W.toDGA W.toDGA M).toLinearMap
  let G₁ : (tensorAlgebra W.toDGA W.toDGA).A →ₗ[R] KroneckerCarrier R :=
    (LinearMap.applyₗ x.1) ∘ₗ (kroneckerDiagAct R)
  let G₂ : (tensorAlgebra W.toDGA W.toDGA).A →ₗ[R] KroneckerCarrier R :=
    (LinearMap.applyₗ x.1) ∘ₗ act
  suffices h : G₁ ∘ₗ eOf.toLinearMap = G₂ ∘ₗ eOf.toLinearMap by
    have hG : G₁ = G₂ := (LinearMap.cancel_right eOf.surjective).mp h
    have e1 : (kroneckerDiagAct R t x.1 : KroneckerCarrier R) = G₁ t := rfl
    have e2 : (G₂ t : KroneckerCarrier R) = tensorActionApply _ _ M t x.1 := rfl
    exact e1.trans ((LinearMap.congr_fun hG t).trans e2)
  refine TensorProduct.ext' fun u v ↦ ?_
  induction u using DirectSum.Decomposition.inductionOn (oppAlgebra W.toDGA).grading with
  | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
  | add u₁ u₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
  | @homogeneous m u =>
  induction v using DirectSum.Decomposition.inductionOn W.toDGA.grading with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
  | add v₁ v₂ h₁ h₂ => rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
  | @homogeneous n v =>
  have hl : (G₁ ∘ₗ eOf.toLinearMap) (u.1 ⊗ₜ[R] v.1) = (kroneckerOppEquiv R) u.1 * x.1 * v.1 := by
    change kroneckerDiagAct R (eOf (u.1 ⊗ₜ[R] v.1)) x.1 = _
    have := kroneckerDiagAct_tmul R ((kroneckerOppEquiv R) u.1) v.1 x.1
    convert this using 3
    exact congrArg (kroneckerDiagAct R)
      (congrArg (fun a ↦ eOf (a ⊗ₜ[R] v.1)) ((kroneckerOppEquiv R).symm_apply_apply u.1).symm)
  rw [hl]
  change _ = tensorActionApply W.toDGA W.toDGA M
    ((u.1 ᵍ⊗ₜ[R] v.1 : (oppAlgebra W.toDGA).grading ᵍ⊗[R] W.toDGA.grading)) x.1
  rw [tensorActionApply_tmul W.toDGA W.toDGA M u v (⟨x.1, x.2⟩ : M.rightModule.grading p)]
  have hu : (opposite R W.toDGA).equiv u.1 ∈ W.toDGA.grading m :=
    ((opposite R W.toDGA).mem_grading_iff m u.1).mp u.2
  have hxv : x.1 * v.1 ∈ W.toDGA.grading (p + n) := SetLike.mul_mem_graded x.2 v.2
  have hL := leftAction_val W.toDGA W.toDGA M m (p + n) ⟨_, hu⟩ ⟨x.1 * v.1, hxv⟩
  have hL' : leftActionTotal W.toDGA W.toDGA M.rightModule M.leftAction.val
      ((opposite R W.toDGA).equiv u.1) (x.1 * v.1) =
      (opposite R W.toDGA).equiv u.1 * (x.1 * v.1) := hL.symm
  change _ = (m * p).negOnePow • leftActionTotal W.toDGA W.toDGA M.rightModule M.leftAction.val
      ((opposite R W.toDGA).equiv u.1) (x.1 * v.1)
  rw [hL', ← mul_assoc]
  change (opposite R W.toDGA).equiv u.1 * x.1 * v.1 = _
  by_cases hu0 : (opposite R W.toDGA).equiv u.1 = 0
  · rw [hu0, zero_mul, zero_mul]
    exact (smul_zero _).symm
  · have hm : Even m := kroneckerDGA_even R m _ hu hu0
    rw [Int.negOnePow_even _ (hm.mul_right p)]
    exact (one_smul _ _).symm

/-- **`Δ_W` is the regular bimodule.** -/
def kroneckerDiagIso : kroneckerDiag R ≅ regΔ (kroneckerDGA R).toDGA where
  hom :=
    { toFun := (KroneckerDiagCarrier.valEquiv R).toLinearMap
      map_smul := fun x a ↦ kroneckerDiagAct_eq R a x.val
      map_grading := fun _ _ hx ↦ hx
      map_d := LinearMap.ext fun _ ↦ rfl }
  inv :=
    { toFun := (KroneckerDiagCarrier.valEquiv R).symm.toLinearMap
      map_smul := fun x a ↦ KroneckerDiagCarrier.ext (kroneckerDiagAct_eq R a x).symm
      map_grading := fun _ _ hx ↦ hx
      map_d := LinearMap.ext fun _ ↦ rfl }
  hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)
  inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)

end IntegralARC.Kernel
