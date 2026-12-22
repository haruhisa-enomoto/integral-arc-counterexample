module

public import IntegralARC.Lift.QuiverDiagonalGenerators

/-! # The small cone differential on the generator tensors -/

@[expose] public noncomputable section

namespace IntegralARC.Lift.QuiverDGData

open TauCeti TauCeti.PathAlgebra CategoryTheory MulOpposite DifferentialGradedModule
open DGBimoduleCat BalancedTensorProduct QuiverDiagonalTerms
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {n : ℕ} [Quiver (Fin n)]
  (D : QuiverDGData R (n := n))

local notation "A" => pathAlgebra R (Fin n)
local notation "E" => A ⊗[R] Aᵐᵒᵖ

variable {S : Type} [Ring S] [Algebra R S] {g : ℤ → Submodule R S} [GradedAlgebra g]
  {d : S →ₗ[R] S} {hS : IsDGAlgebra g d}
  (X : DGBimoduleCat.{0,0,0,0} hS D.pathIsDG)

abbrev tensorVertexGenerator (x : X) : tensorObj X D.diagonalVertex :=
  tmul R A x (spanSingletonGenerator (vertexTensorIdempotent R (Fin n)))

variable [∀ i j : Fin n, DecidableEq (i ⟶ j)]

abbrev tensorArrowGenerator (x : X) (a : A) : tensorObj X D.diagonalArrow :=
  tmul R A x (arrowTensorDerivation R (Fin n) a)

theorem tensorArrowGenerator_mul (x : X) (a b : A) :
    D.tensorArrowGenerator X x (a * b) =
      D.tensorArrowGenerator X (op a • x) b +
        D.tensorRightAction X D.diagonalArrow (op b) (D.tensorArrowGenerator X x a) := by
  unfold tensorArrowGenerator
  have h : (arrowTensorDerivation R (Fin n) (a * b) : D.diagonalArrow) =
      D.diagonalArrow.moduleLeft.smul a (arrowTensorDerivation R (Fin n) b) +
        D.diagonalArrow.moduleOp.smul (op b) (arrowTensorDerivation R (Fin n) a) :=
    arrowTensorDerivation_mul R (Fin n) a b
  rw [h, tmul_add]
  let u : D.diagonalArrow := arrowTensorDerivation R (Fin n) a
  let v : D.diagonalArrow := arrowTensorDerivation R (Fin n) b
  exact congrArg₂ (fun u v : tensorObj X D.diagonalArrow ↦ u + v)
    (balance R A a x v).symm (smul_tmul_right Aᵐᵒᵖ (op b) x u).symm

private theorem diagonalBoundary_generator (a : A) :
    D.diagonalBoundary (arrowTensorDerivation R (Fin n) a) =
      D.diagonalVertex.moduleLeft.smul a (spanSingletonGenerator (vertexTensorIdempotent R (Fin n))) -
        D.diagonalVertex.moduleOp.smul (op a) (spanSingletonGenerator (vertexTensorIdempotent R (Fin n))) := by
  change (arrowTensorDGBimoduleBoundary D.pathIsDG D.pathVertex_closed)
    (arrowTensorDerivation R (Fin n) a) = _
  rw [arrowTensorDGBimoduleBoundary_apply]
  apply Subtype.ext
  rw [coe_arrowTensorDifferential_arrowTensorDerivation, sub_mul]
  symm
  change (((a ⊗ₜ[R] 1 : E) • spanSingletonGenerator (vertexTensorIdempotent R (Fin n)) -
    ((1 : A) ⊗ₜ[R] op a) • spanSingletonGenerator (vertexTensorIdempotent R (Fin n)) :
    vertexTensorBimodule R (Fin n)) : E) = _
  rw [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul, coe_spanSingletonGenerator]
  rfl

theorem tensorDiagonalBoundary_generator (x : X) (a : A) :
    D.tensorDiagonalBoundary X (D.tensorArrowGenerator X x a) =
      D.tensorVertexGenerator X (op a • x) -
        D.tensorRightAction X D.diagonalVertex (op a) (D.tensorVertexGenerator X x) := by
  unfold tensorArrowGenerator tensorVertexGenerator
  rw [tensorDiagonalBoundary, tensorMap_tmul, DGBimoduleCat.id_apply, D.diagonalBoundary_generator,
    tmul_sub]
  let u : D.diagonalVertex := spanSingletonGenerator (vertexTensorIdempotent R (Fin n))
  exact congrArg₂ (fun u v : tensorObj X D.diagonalVertex ↦ u - v)
    (balance R A a x u).symm (smul_tmul_right Aᵐᵒᵖ (op a) x u).symm

theorem tensorDiagonalResolution_d_vertex (x : X) (hx : x ∈ X.grading 0)
    (hclosed : X.differential x = 0) :
    (D.tensorDiagonalResolution X).d (D.tensorVertexGenerator X x, 0) = 0 := by
  change coneD (D.tensorDiagonalSequence X).f (D.tensorVertexGenerator X x, 0) = 0
  rw [coneD_apply, map_zero, add_zero, map_zero, neg_zero]
  change ((tensorObj X D.diagonalVertex).differential (D.tensorVertexGenerator X x), 0) = 0
  unfold tensorVertexGenerator
  rw [tensorObj_differential_tmul hx, hclosed, zero_tmul, zero_add,
      vertexTensorDGBimodule_differential_apply,
      vertexTensorBimoduleDifferential_spanSingletonGenerator D.pathVertex_closed, tmul_zero, smul_zero]
  rfl

theorem tensorDiagonalResolution_d_arrow (x : X) (hx : x ∈ X.grading 0)
    (hclosed : X.differential x = 0) (a : A) :
    (D.tensorDiagonalResolution X).d (0, D.tensorArrowGenerator X x a) =
      (D.tensorDiagonalBoundary X (D.tensorArrowGenerator X x a),
        -D.tensorArrowGenerator X x (D.algebra.d a)) := by
  change coneD (D.tensorDiagonalSequence X).f (0, D.tensorArrowGenerator X x a) = _
  rw [coneD_apply, map_zero, zero_add]
  apply Prod.ext
  · rfl
  · change -(tensorObj X D.diagonalArrow).differential (D.tensorArrowGenerator X x a) = _
    unfold tensorArrowGenerator
    rw [tensorObj_differential_tmul hx, hclosed, zero_tmul, zero_add, Int.negOnePow_zero,
      one_smul, arrowTensorDGBimodule_differential_apply,
      arrowTensorBimoduleDifferential_arrowTensorDerivation D.pathIsDG D.pathVertex_closed]

end IntegralARC.Lift.QuiverDGData
