module

public import IntegralARC.Kernel.KunnethTensor
public import IntegralARC.Lift.TensorCellProjective
public import StacksFrontier.Algebra.DifferentialGraded.Module.BaseChangeLeftOrthogonal
public import StacksFrontier.Algebra.DifferentialGraded.Module.BaseChangePlainComparison

/-! # Homotopically projective exterior products

If `M` is homotopically projective over `A₁` and `Δ` is a finite vertex cell module over `A₂`,
then `M ⊠ Δ` is homotopically projective. Extension of scalars along `A₂ → A₁ ⊗ A₂` gives the
case `A₁ ⊠ M`, the tensor with a finite cell gives `Δ ⊠ M`, and restriction along the swap
isomorphism gives `M ⊠ Δ`. Restriction along an isomorphism of DG algebras is extension of
scalars along its inverse; the argument follows `StacksFrontier`'s `BaseChangeSquare`. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGraded.Bimodule
open scoped TensorProduct DirectSum

variable {R : Type} [CommRing R]

section RestrictIso

variable {B D : DifferentialGradedAlgebra.{0, 0} R} (ψ : B.Hom D) (ψ' : D.Hom B)
  (h₁ : ∀ b, ψ'.toAlgebraHom (ψ.toAlgebraHom b) = b)
  (h₂ : ∀ d, ψ.toAlgebraHom (ψ'.toAlgebraHom d) = d) (X : DifferentialGradedModule.{0, 0, 0} B)

include h₁ in
/-- The module `X`, read over `B` through `ψ' ∘ ψ = id`. -/
def restrictInvHom : X ⟶ (restrictScalarsFunctor ψ).obj ((restrictScalarsFunctor ψ').obj X) where
  toFun := LinearMap.id
  map_smul x b := congrArg (fun c => (MulOpposite.op c • x : X.M)) (h₁ b).symm
  map_grading _ _ hx := hx
  map_d := rfl

/-- Extension of scalars along an isomorphism, to restriction along its inverse. -/
abbrev tensorInvHom : (tensorCompFunctor (regular ψ)).obj X ⟶ (restrictScalarsFunctor ψ').obj X :=
  plainTranspose ψ (restrictInvHom ψ ψ' h₁ X)

theorem unitHom_comp_plainTranspose' {Y : DifferentialGradedModule.{0, 0, 0} D}
    (k : X ⟶ (restrictScalarsFunctor ψ).obj Y) :
    unitHom ψ X ≫ (restrictScalarsFunctor ψ).map (plainTranspose ψ k) = k := by
  have h := ((tensorRegularAdjRestrictScalars ψ).homEquiv X Y).apply_symm_apply k
  rwa [Adjunction.homEquiv_unit] at h

include h₂ in
theorem unitHom_tensorInvHom (z : ((tensorCompFunctor (regular ψ)).obj X).M) :
    (unitHom ψ X).toFun ((tensorInvHom ψ ψ' h₁ X).toFun z) = z := by
  have key : ((unitHom ψ X).toFun.restrictScalars R).comp
      ((tensorInvHom ψ ψ' h₁ X).toFun.restrictScalars R) = LinearMap.id := by
    refine tensorObj_ext_bihom (regular ψ) X _ _ fun p q x d => ?_
    change (unitHom ψ X).toFun ((tensorInvHom ψ ψ' h₁ X).toFun
      ((tensorPure (regular ψ) X).toLinearMap (x : X.M) (d : (regular ψ).rightModule.M))) =
        (tensorPure (regular ψ) X).toLinearMap (x : X.M) (d : (regular ψ).rightModule.M)
    let d' : D.A := (d : (regular ψ).rightModule.M)
    refine (congrArg (unitHom ψ X).toFun (plainTranspose_pure ψ _ p x d')).trans ?_
    refine (unitHom_apply ψ X _).trans ?_
    let a : B.grading q := ⟨ψ'.toAlgebraHom d', ψ'.map_grading q _ d.property⟩
    let one : (regular ψ).rightModule.grading 0 := ⟨(1 : D.A), SetLike.one_mem_graded D.grading⟩
    refine ((tensorPure (regular ψ) X).balance p 0 q x one a).trans ?_
    refine congrArg ((tensorPure (regular ψ) X).toLinearMap (x : X.M))
      ((regularBimoduleStructure_action ψ q 0 a one).trans ?_)
    change ψ.toAlgebraHom (ψ'.toAlgebraHom d') * 1 = d'
    rw [mul_one, h₂]
  exact LinearMap.congr_fun key z

theorem tensorInvHom_unitHom (x : X.M) :
    (tensorInvHom ψ ψ' h₁ X).toFun ((unitHom ψ X).toFun x) = x :=
  congrArg (fun f => f.toFun x) (unitHom_comp_plainTranspose' ψ X (restrictInvHom ψ ψ' h₁ X))

include h₁ h₂ in
/-- **Extension of scalars along an isomorphism is restriction along its inverse.** -/
def tensorInvIso : (tensorCompFunctor (regular ψ)).obj X ≅ (restrictScalarsFunctor ψ').obj X :=
  Hom.isoOfBijective (tensorInvHom ψ ψ' h₁ X)
    (Function.bijective_iff_has_inverse.2 ⟨(unitHom ψ X).toFun,
      unitHom_tensorInvHom ψ ψ' h₁ h₂ X, tensorInvHom_unitHom ψ ψ' h₁ X⟩)

include h₁ h₂ in
/-- **Restriction of scalars along an isomorphism preserves homotopic projectivity.** -/
theorem leftOrthogonal_restrictScalars_of_inverse'
    (hX : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj X)) :
    (acyclic' D).leftOrthogonal ((toHomotopyCategory D).obj ((restrictScalarsFunctor ψ').obj X)) :=
  ObjectProperty.prop_of_iso _ ((toHomotopyCategory D).mapIso (tensorInvIso ψ ψ' h₁ h₂ X))
    (leftOrthogonal_tensorCompFunctor_obj ψ hX)

end RestrictIso

section ExtProj

/-- Tensoring with an isomorphism of bimodules. -/
def tensorIsoOfBimoduleIso {A B : DifferentialGradedAlgebra.{0, 0} R} {N N' : Bimodule A B}
    (e : N ≅ N') (M : DifferentialGradedModule.{0, 0, 0} A) : tensorObj N M ≅ tensorObj N' M where
  hom := tensorHomOfBimoduleHom e.hom M
  inv := tensorHomOfBimoduleHom e.inv M
  hom_inv_id := by
    change DifferentialGradedModule.Hom.comp _ _ = _
    rw [← tensorHomOfBimoduleHom_comp, e.hom_inv_id, tensorHomOfBimoduleHom_id]; rfl
  inv_hom_id := by
    change DifferentialGradedModule.Hom.comp _ _ = _
    rw [← tensorHomOfBimoduleHom_comp, e.inv_hom_id, tensorHomOfBimoduleHom_id]; rfl

/-- `A₁ ⊠ N` is homotopically projective when `N` is. -/
theorem leftOrthogonal_dgExt_regular (A₁ : DifferentialGradedAlgebra.{0, 0} R)
    {A₂ : DifferentialGradedAlgebra.{0, 0} R} {N : DifferentialGradedModule.{0, 0, 0} A₂}
    (hN : (acyclic' A₂).leftOrthogonal ((toHomotopyCategory A₂).obj N)) :
    (acyclic' (tensorProduct A₁ A₂)).leftOrthogonal
      ((toHomotopyCategory (tensorProduct A₁ A₂)).obj (dgExtModule (regularModule A₁) N)) :=
  ObjectProperty.prop_of_iso _ ((toHomotopyCategory (tensorProduct A₁ A₂)).mapIso
      (tensorIsoOfBimoduleIso (dgExtRightBimodule_regular_iso A₁ A₂).symm N ≪≫
        tensorObj_dgExtRightBimodule_iso (regularModule A₁) N))
    (leftOrthogonal_tensorCompFunctor_obj (inclRightDGA A₁ A₂) hN)

/-- `Δ ⊠ M` is homotopically projective for a finite cell `Δ` and homotopically projective `M`. -/
theorem leftOrthogonal_dgExt_cell_left (E : FiniteDirectedDGA R) {Δ : DifferentialGradedModule.{0, 0, 0} E.toDGA}
    (hΔ : E.HasFiniteVertexCell Δ) {C : DifferentialGradedAlgebra.{0, 0} R}
    {M : DifferentialGradedModule.{0, 0, 0} C}
    (hM : (acyclic' C).leftOrthogonal ((toHomotopyCategory C).obj M)) :
    (acyclic' (tensorProduct E.toDGA C)).leftOrthogonal
      ((toHomotopyCategory (tensorProduct E.toDGA C)).obj (dgExtModule Δ M)) := by
  let J := dgExtLeftBimodule E.toDGA M
  have hJ : (acyclic' (tensorProduct E.toDGA C)).leftOrthogonal
      ((toHomotopyCategory (tensorProduct E.toDGA C)).obj J.rightModule) :=
    ObjectProperty.prop_of_iso _ ((toHomotopyCategory (tensorProduct E.toDGA C)).mapIso
        ((tensorRegularIso J).val.symm ≪≫ tensorObj_dgExtLeftBimodule_iso (regularModule E.toDGA) M).symm)
      (leftOrthogonal_dgExt_regular E.toDGA hM)
  exact ObjectProperty.prop_of_iso _ ((toHomotopyCategory (tensorProduct E.toDGA C)).mapIso
      (tensorObj_dgExtLeftBimodule_iso Δ M)) (leftOrthogonal_tensorObj_of_cell E J hJ hΔ)

/-- `M ⊠ Δ` is homotopically projective for homotopically projective `M` and a finite cell `Δ`. -/
theorem leftOrthogonal_dgExt_cell_right {C : DifferentialGradedAlgebra.{0, 0} R}
    {M : DifferentialGradedModule.{0, 0, 0} C}
    (hM : (acyclic' C).leftOrthogonal ((toHomotopyCategory C).obj M))
    (E : FiniteDirectedDGA R) {Δ : DifferentialGradedModule.{0, 0, 0} E.toDGA}
    (hΔ : E.HasFiniteVertexCell Δ) :
    (acyclic' (tensorProduct C E.toDGA)).leftOrthogonal
      ((toHomotopyCategory (tensorProduct C E.toDGA)).obj (dgExtModule M Δ)) :=
  ObjectProperty.prop_of_iso _ ((toHomotopyCategory (tensorProduct C E.toDGA)).mapIso
      (dgExtModule_swap_iso M Δ).symm)
    (leftOrthogonal_restrictScalars_of_inverse' (tensorSwap E.toDGA C) (tensorSwap C E.toDGA)
      (fun b ↦ congrArg (fun φ : (tensorProduct E.toDGA C).Hom _ ↦ φ.toAlgebraHom b)
        (tensorSwap_comp_self E.toDGA C))
      (fun d ↦ congrArg (fun φ : (tensorProduct C E.toDGA).Hom _ ↦ φ.toAlgebraHom d)
        (tensorSwap_comp_self C E.toDGA))
      (dgExtModule Δ M) (leftOrthogonal_dgExt_cell_left E hΔ hM))

/-- The exterior product bimodule is homotopically projective when the exterior product is. -/
theorem leftOrthogonal_extK {A₁ A₂ C₁ C₂ : DifferentialGradedAlgebra.{0, 0} R}
    (K₁ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₁ C₁))
    (K₂ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₂ C₂))
    (h : (acyclic' (tensorProduct (tensorAlgebra A₁ C₁) (tensorAlgebra A₂ C₂))).leftOrthogonal
      ((toHomotopyCategory (tensorProduct (tensorAlgebra A₁ C₁) (tensorAlgebra A₂ C₂))).obj
        (dgExtModule K₁ K₂))) :
    (acyclic' (tensorAlgebra (tensorProduct A₁ A₂) (tensorProduct C₁ C₂))).leftOrthogonal
      ((toHomotopyCategory (tensorAlgebra (tensorProduct A₁ A₂) (tensorProduct C₁ C₂))).obj
        (extK K₁ K₂)) := by
  have h₁ : ∀ b, (envelopingTensorToProdHom A₁ A₂ C₁ C₂).toAlgebraHom
      ((envelopingTensorToProdInv A₁ A₂ C₁ C₂).toAlgebraHom b) = b := fun b ↦ by
    have := congrArg (fun φ ↦ DifferentialGradedAlgebra.Hom.toAlgebraHom φ b)
      (envelopingTensorToProdHom_comp_inv A₁ A₂ C₁ C₂)
    simpa only [DifferentialGradedAlgebra.Hom.comp_toAlgebraHom, AlgHom.comp_apply,
      DifferentialGradedAlgebra.idHom_toAlgebraHom, AlgHom.id_apply] using this
  have h₂ : ∀ d, (envelopingTensorToProdInv A₁ A₂ C₁ C₂).toAlgebraHom
      ((envelopingTensorToProdHom A₁ A₂ C₁ C₂).toAlgebraHom d) = d := fun d ↦ by
    have := congrArg (fun φ ↦ DifferentialGradedAlgebra.Hom.toAlgebraHom φ d)
      (envelopingTensorToProdInv_comp_hom A₁ A₂ C₁ C₂)
    simpa only [DifferentialGradedAlgebra.Hom.comp_toAlgebraHom, AlgHom.comp_apply,
      DifferentialGradedAlgebra.idHom_toAlgebraHom, AlgHom.id_apply] using this
  exact leftOrthogonal_restrictScalars_of_inverse' (envelopingTensorToProdInv A₁ A₂ C₁ C₂)
    (envelopingTensorToProdHom A₁ A₂ C₁ C₂) h₁ h₂ (dgExtModule K₁ K₂) h

end ExtProj

end IntegralARC.Kernel
