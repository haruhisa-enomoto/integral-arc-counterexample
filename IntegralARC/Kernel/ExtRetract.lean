module

public import IntegralARC.Kernel.RetractTensor
public import IntegralARC.Lift.StabilizedLift

/-! # Exterior products of vertex projectives as retracts

`P_i[k] ⊠ A₂` is a retract of `(A₁ ⊗ A₂)[k]` whose idempotent is left multiplication by
`e_i ⊗ 1` (`extVertexRetract`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open scoped TensorProduct GradedTensorProduct

variable {R : Type} [CommRing R]

/-- `M ⟶ M[0]`. -/
def toShiftZero {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    M ⟶ shift M 0 where
  toFun := LinearMap.id
  map_smul _ _ := rfl
  map_grading n x hx := by change x ∈ M.grading (n + 0); rwa [add_zero]
  map_d := by ext x; change M.d x = (0 : ℤ).negOnePow • M.d x; simp

/-- `M[0] ⟶ M`. -/
def ofShiftZero {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    shift M 0 ⟶ M where
  toFun := LinearMap.id
  map_smul _ _ := rfl
  map_grading n x hx := by
    have hx' : x ∈ M.grading (n + 0) := hx
    rwa [add_zero] at hx'
  map_d := by ext x; change (0 : ℤ).negOnePow • M.d x = M.d x; simp

/-- `M ≅ M[0]`. -/
def dgShiftZeroIso {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    M ≅ shift M 0 where
  hom := toShiftZero M
  inv := ofShiftZero M
  hom_inv_id := rfl
  inv_hom_id := rfl

namespace ShiftRetract

variable {C : DifferentialGradedAlgebra.{0, 0} R} {M M' : DifferentialGradedModule.{0, 0, 0} C}

/-- Transport a retract along an isomorphism. -/
def ofIso (e : M ≅ M') (S : ShiftRetract M') : ShiftRetract M where
  k := S.k
  ι := e.hom ≫ S.ι
  π := S.π ≫ e.inv
  ι_π := by rw [Category.assoc, ← Category.assoc S.ι, S.ι_π, Category.id_comp, e.hom_inv_id]
  ε := S.ε
  π_ι a := by
    have h : e.hom.toFun (e.inv.toFun (S.π.toFun a)) = S.π.toFun a :=
      congrArg (fun φ ↦ φ.toFun (S.π.toFun a)) e.inv_hom_id
    change (show C.A from S.ι.toFun (e.hom.toFun (e.inv.toFun (S.π.toFun a)))) = _
    rw [h]
    exact S.π_ι a

theorem ofIso_ι (e : M ≅ M') (S : ShiftRetract M') (x : M.M) :
    (ofIso e S).ι.toFun x = S.ι.toFun (e.hom.toFun x) := rfl

end ShiftRetract

section ExtVertex

variable (F : FiniteDirectedDGA R) (A₂ : DifferentialGradedAlgebra.{0, 0} R)

/-- The graded tensor of the two algebras. -/
abbrev eTens : F.toDGA.A ⊗[R] A₂.A ≃ₗ[R] (tensorProduct F.toDGA A₂).A :=
  GradedTensorProduct.of R F.toDGA.grading A₂.grading

theorem idem_tmul_mul (i : Fin F.numVertices) (x : F.toDGA.A) (w : A₂.A) :
    (eTens F A₂ (F.idem i ⊗ₜ[R] 1)) * eTens F A₂ (x ⊗ₜ[R] w) = eTens F A₂ ((F.idem i * x) ⊗ₜ[R] w) := by
  induction x using DirectSum.Decomposition.inductionOn F.toDGA.grading with
  | zero => simp
  | add u v hu hv => simp only [mul_add, TensorProduct.add_tmul, map_add, hu, hv]
  | @homogeneous p x =>
    exact GradedTensorProduct.tmul_one_mul_coe_tmul F.toDGA.grading A₂.grading (F.idem i) x w

/-- Left multiplication by `s ⊗ 1` for homogeneous `s`. -/
theorem tmul_one_mul (s : F.toDGA.A) (x : F.toDGA.A) (w : A₂.A) :
    (eTens F A₂ (s ⊗ₜ[R] 1)) * eTens F A₂ (x ⊗ₜ[R] w) = eTens F A₂ ((s * x) ⊗ₜ[R] w) := by
  induction x using DirectSum.Decomposition.inductionOn F.toDGA.grading with
  | zero => simp
  | add u v hu hv => simp only [mul_add, TensorProduct.add_tmul, map_add, hu, hv]
  | @homogeneous p x =>
    exact GradedTensorProduct.tmul_one_mul_coe_tmul F.toDGA.grading A₂.grading s x w

variable (i : Fin F.numVertices) (k : ℤ)

/-- **`P_i[k] ⊠ A₂` is a retract of `(A₁ ⊗ A₂)[k]`.** -/
def extVertexRetract :
    ShiftRetract (dgExtModule (shift (F.vertexProj i) k) (regularModule A₂)) where
  k := k
  ι := dgExtMap (shiftMap (F.vertexProjIncl i) k) (𝟙 _) ≫
    (dgExtModule_shift_left_iso _ _ k).hom ≫ shiftMap (dgExtModule_regular_iso F.toDGA A₂).hom k
  π := shiftMap (dgExtModule_regular_iso F.toDGA A₂).inv k ≫
    (dgExtModule_shift_left_iso _ _ k).inv ≫ dgExtMap (shiftMap (F.vertexProjProj i) k) (𝟙 _)
  ι_π := by
    apply DifferentialGradedModule.Hom.ext
    refine TensorProduct.ext' fun x w ↦ ?_
    change TensorProduct.map (F.vertexProjProj i).toFun LinearMap.id
      ((eTens F A₂).symm (eTens F A₂
        (TensorProduct.map (F.vertexProjIncl i).toFun LinearMap.id (x ⊗ₜ[R] w)))) = x ⊗ₜ[R] w
    rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]
    congr 1
    apply Subtype.ext
    exact (show F.vertexProj i |>.M from x).2
  ε := eTens F A₂ (F.idem i ⊗ₜ[R] 1)
  π_ι a := by
    change eTens F A₂ (TensorProduct.map (F.vertexProjIncl i).toFun LinearMap.id
      (TensorProduct.map (F.vertexProjProj i).toFun LinearMap.id ((eTens F A₂).symm a))) = _
    rw [← (eTens F A₂).apply_symm_apply a]
    generalize (eTens F A₂).symm a = t
    rw [LinearEquiv.symm_apply_apply]
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, mul_add, hu, hv]
    | tmul x w =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, idem_tmul_mul]
      rfl

theorem extVertexRetract_ι_tmul (x : F.toDGA.A) (hx : x ∈ F.vertexProjSubmodule i) (w : A₂.A) :
    (show (tensorProduct F.toDGA A₂).A from
      (extVertexRetract F A₂ i k).ι.toFun ((⟨x, hx⟩ : F.vertexProjSubmodule i) ⊗ₜ[R] w)) =
      eTens F A₂ (x ⊗ₜ[R] w) := rfl

end ExtVertex

end IntegralARC.Kernel
