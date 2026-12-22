module

public import IntegralARC.Kernel.CounitCriterion
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorCounitDevissage
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorNatTransCommShift
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleComposition

/-! # Tensoring with a quasi-isomorphism of bimodules

This is the second assertion of Stacks 09S3. We use the direct-sum and triangle lemmas
from the counit dévissage, and check only the unshifted regular module. Commutation
with shifts gives all its translates.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
open StacksDraft.NatTransDevissage

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

variable {R : Type} [CommRing R] {A B : DifferentialGradedAlgebra.{0, 0} R}
  {N N' : Bimodule A B}

theorem tensorRegular_natural (f : N ⟶ N') :
    (tensorModuleNatTrans f).app (regularModule A) ≫ (tensorRegularIso N').val.hom =
      (tensorRegularIso N).val.hom ≫ f.rightHom := by
  refine tensorObj_hom_ext' N (regularModule A) _ _ fun x y ↦ ?_
  change (tensorRegularIso N').val.hom.toFun
      ((tensorHomOfBimoduleHom f (regularModule A)).toFun _) =
    f.rightHom.toFun ((tensorRegularIso N).val.hom.toFun _)
  rw [tensorHomOfBimoduleHom_pure, (tensorRegularIso N').property, (tensorRegularIso N).property]
  induction (show A.A from x) using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | @homogeneous m a => exact (Bimodule.Hom.map_leftActionTotal A B f m a a.property y).symm

theorem isIso_tensor_regular (f : N ⟶ N')
    (hf : QuasiIso ((forgetToCochainComplex B).map f.rightHom)) :
    IsIso ((derivedTensorNatTrans f).app ((toDerivedCategory' A).obj (regularModule A))) := by
  let X := (toHomotopyCategory A).obj (regularModule A)
  have hq : IsIso ((toDerivedCategory' B).map
      ((tensorModuleNatTrans f).app (regularModule A))) := by
    have : IsIso ((toDerivedCategory' B).map f.rightHom) :=
      isIso_q_map_toHomotopyCategory_map _ hf
    let e (P : Bimodule A B) : (tensorCompFunctor P).obj (regularModule A) ≅ P.rightModule :=
      (tensorRegularIso P).val
    have h : (tensorModuleNatTrans f).app (regularModule A) ≫ (e N').hom =
        (e N).hom ≫ f.rightHom := tensorRegular_natural f
    have : IsIso ((toDerivedCategory' B).map ((tensorModuleNatTrans f).app (regularModule A)) ≫
        (toDerivedCategory' B).map (e N').hom) := by
      rw [← Functor.map_comp, h, Functor.map_comp]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((toDerivedCategory' B).map (e N').hom)
  have hord : IsIso ((ordinaryTensorNatTrans f).app X) := by
    rw [ordinaryTensorNatTrans_app, tensorHomotopyNatTrans_app, Functor.map_comp, Functor.map_comp]
    change IsIso ((quasiIsomorphisms' B).Q.map _ ≫ (toDerivedCategory' B).map
      ((tensorModuleNatTrans f).app (regularModule A)) ≫ (quasiIsomorphisms' B).Q.map _)
    infer_instance
  have hc : ∀ P : Bimodule A B, IsIso ((derivedTensorFunctorCounit P).app X) := fun P ↦
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal P X
      (leftOrthogonal_acyclic_toHomotopyCategory_regularModule A)
  have := hc N
  have := hc N'
  have : IsIso ((derivedTensorNatTrans f).app ((quasiIsomorphisms' A).Q.obj X) ≫
      (derivedTensorFunctorCounit N').app X) := by
    rw [derivedTensorNatTrans_app_comp_counit]
    infer_instance
  exact IsIso.of_isIso_comp_right ((derivedTensorNatTrans f).app ((quasiIsomorphisms' A).Q.obj X))
    ((derivedTensorFunctorCounit N').app X)

/-- A quasi-isomorphism on the right induces an isomorphism of derived tensor functors. -/
theorem tensor_inverts_quasiIso (A B : DifferentialGradedAlgebra.{0, 0} R) :
    QuasiIsoInvertsDerivedTensor A B := by
  intro N N' f hf
  let τ := derivedTensorNatTrans f
  have happ : ∀ Y, IsIso (τ.app Y) := by
    refine property_of_coproducts_of_two_out_of_three_of_shifts A (fun Y ↦ IsIso (τ.app Y))
      (fun {ι} K hK ↦ ?_) (fun Δ hΔ ↦ ?_) (fun k ↦ ?_)
    · have := (adjD N).leftAdjoint_preservesColimits
      have := (adjD N').leftAdjoint_preservesColimits
      exact isIso_app_of_isColimit τ (Discrete.functor K) (colimit.isColimit _) fun j ↦ hK j.as
    · have h₁ := (derivedTensorFunctor N).map_distinguished Δ hΔ
      have h₂ := (derivedTensorFunctor N').map_distinguished Δ hΔ
      let φ := mapTriangleHom τ Δ
      exact ⟨isIso₃_of_isIso₁₂ φ h₁ h₂, isIso₂_of_isIso₁₃ φ h₁ h₂, isIso₁_of_isIso₂₃ φ h₁ h₂⟩
    · exact isIso_app_shift τ (isIso_tensor_regular f hf) k
  exact NatIso.isIso_of_isIso_app τ

end IntegralARC.Kernel
