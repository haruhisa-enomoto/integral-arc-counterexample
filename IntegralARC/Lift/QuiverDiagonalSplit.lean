module

public import IntegralARC.Lift.OrderedQuiver
public import IntegralARC.Lift.QuiverDiagonalTerms

/-! # Left DG splitting of the small quiver diagonal

The section and retraction are the left-sided versions of the right splitting
in the pre-reset `QuiverResolution/DiagonalContraction.lean` and its imports.
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift.QuiverDGData

open TauCeti TauCeti.PathAlgebra CategoryTheory QuiverDiagonalTerms

variable {R : Type} [CommRing R] {n : ℕ} [Quiver (Fin n)]
  (D : QuiverDGData R (n := n))

local notation "A" => pathAlgebra R (Fin n)

/-- The path-algebra differential in the DG bimodule conventions. -/
theorem pathIsDG : IsDGAlgebra (gradeBy R D.degree) D.algebra.d :=
  isDGAlgebra_liftDerivation R D.degree D.boundary
    D.boundary_left D.boundary_right D.boundary_degree D.boundary_closed

theorem pathVertex_closed (i : Fin n) : D.algebra.d (vertexIdempotent R i) = 0 :=
  liftDerivation_vertexIdempotent R D.degree D.boundary i

abbrev diagonalVertex := vertexTensorDGBimodule D.pathIsDG D.pathVertex_closed

abbrev diagonalUnit := DGBimoduleCat.tensorUnit.{0} D.pathIsDG

abbrev diagonalMultiply := vertexTensorDGBimoduleMul D.pathIsDG D.pathVertex_closed

private abbrev diagonalGenerator : D.diagonalVertex :=
  spanSingletonGenerator (vertexTensorIdempotent R (Fin n))

private theorem multiply_generator : (D.diagonalMultiply D.diagonalGenerator).down = 1 := by
  rw [diagonalMultiply, vertexTensorDGBimoduleMul_down]
  apply (Bimodule.of (AlgHom.id R A)).injective
  rw [LinearEquiv.apply_symm_apply, vertexTensorMul_apply]
  rw [diagonalGenerator, coe_spanSingletonGenerator, vertexTensorIdempotent_def, Finset.sum_smul]
  simp [← map_sum, ← one_def]

private theorem generator_grade : D.diagonalGenerator ∈ D.diagonalVertex.grading 0 :=
  (mem_vertexTensorDGBimodule_grading_iff _ _).mpr
    (spanSingletonGenerator_mem_vertexTensorGrading_zero R (Fin n) D.degree)

private theorem generator_closed : D.diagonalVertex.differential D.diagonalGenerator = 0 :=
  (vertexTensorDGBimodule_differential_apply _ _ _).trans
    (vertexTensorBimoduleDifferential_spanSingletonGenerator D.pathVertex_closed)

/-- The left-linear section of the vertex term sends one to the sum of the vertex tensors. -/
@[no_expose] def diagonalLeftSection : A →ₗ[A] D.diagonalVertex where
  toFun a := a • D.diagonalGenerator
  map_add' a b := add_smul a b _
  map_smul' a b := mul_smul a b _

theorem diagonalLeftSection_grade {p : ℤ} {a : A} (ha : a ∈ gradeBy R D.degree p) :
    D.diagonalLeftSection a ∈ D.diagonalVertex.grading p := by
  have h := SetLike.GradedSMul.smul_mem ha D.generator_grade
  simpa only [diagonalLeftSection, LinearMap.coe_mk, AddHom.coe_mk, vadd_eq_add, add_zero] using h

theorem diagonalLeftSection_differential (a : A) :
    D.diagonalVertex.differential (D.diagonalLeftSection a) = D.diagonalLeftSection (D.algebra.d a) := by
  change D.diagonalVertex.differential (a • D.diagonalGenerator) = D.algebra.d a • D.diagonalGenerator
  induction a using DirectSum.Decomposition.inductionOn (gradeBy R D.degree) with
  | zero => rw [map_zero, zero_smul, map_zero]
  | homogeneous a =>
    rw [D.diagonalVertex.isDGLeftModule.leibniz a.property, D.generator_closed,
      smul_zero, smul_zero, add_zero]
  | add a b ha hb =>
    rw [add_smul, map_add, ha, hb, map_add, add_smul]

theorem diagonalMultiply_leftSection (a : A) :
    (D.diagonalMultiply (D.diagonalLeftSection a)).down = a := by
  change (D.diagonalMultiply (a • D.diagonalGenerator)).down = a
  rw [DGBimoduleCat.map_smul_left, DGBimoduleCat.tensorUnit_smul_down, multiply_generator, mul_one]

/-- Multiplication projected to the path algebra. -/
def diagonalLeftMultiply : D.diagonalVertex →ₗ[A] A where
  toFun z := (D.diagonalMultiply z).down
  map_add' x y := congrArg ULift.down (map_add D.diagonalMultiply x y)
  map_smul' a z := by
    rw [DGBimoduleCat.map_smul_left, DGBimoduleCat.tensorUnit_smul_down]
    rfl

theorem diagonalLeftMultiply_differential (z : D.diagonalVertex) :
    D.diagonalLeftMultiply (D.diagonalVertex.differential z) =
      D.algebra.d (D.diagonalLeftMultiply z) :=
  (congrArg ULift.down (D.diagonalMultiply.map_d z)).symm

variable [∀ i j : Fin n, DecidableEq (i ⟶ j)]

abbrev diagonalArrow := arrowTensorDGBimodule D.pathIsDG D.pathVertex_closed

abbrev diagonalBoundary := arrowTensorDGBimoduleBoundary D.pathIsDG D.pathVertex_closed

private theorem boundary_injective : Function.Injective D.diagonalBoundary := by
  intro a b h
  apply arrowTensorDifferential_injective (k := R) (Q := Fin n)
  simpa only [diagonalBoundary, arrowTensorDGBimoduleBoundary_apply] using h

private theorem multiply_boundary (t : D.diagonalArrow) :
    D.diagonalLeftMultiply (D.diagonalBoundary t) = 0 := by
  change (D.diagonalMultiply (D.diagonalBoundary t)).down = _
  rw [diagonalMultiply, vertexTensorDGBimoduleMul_down, diagonalBoundary,
    arrowTensorDGBimoduleBoundary_apply, vertexTensorMul_arrowTensorDifferential, map_zero]

private def diagonalComplement : D.diagonalVertex →ₗ[A] D.diagonalVertex :=
  LinearMap.id - D.diagonalLeftSection.comp D.diagonalLeftMultiply

private theorem complement_in_image (z : D.diagonalVertex) :
    ∃ t : D.diagonalArrow, D.diagonalBoundary t = D.diagonalComplement z := by
  simp only [diagonalBoundary, arrowTensorDGBimoduleBoundary_apply]
  apply (exact_arrowTensorDifferential_vertexTensorMul (k := R) (Q := Fin n) _).mp
  apply (Bimodule.of (AlgHom.id R A)).symm.injective
  rw [map_zero]
  change (Bimodule.of (AlgHom.id R A)).symm (vertexTensorMul R (Fin n) (D.diagonalComplement z)) = 0
  rw [← vertexTensorDGBimoduleMul_down D.pathIsDG D.pathVertex_closed]
  change D.diagonalLeftMultiply (z - D.diagonalLeftSection (D.diagonalLeftMultiply z)) = 0
  rw [map_sub, show D.diagonalLeftMultiply
    (D.diagonalLeftSection (D.diagonalLeftMultiply z)) = D.diagonalLeftMultiply z from
    D.diagonalMultiply_leftSection _, sub_self]

/-- The inverse of the boundary on the complement of the section. -/
@[no_expose] def diagonalLeftRetract : D.diagonalVertex →ₗ[A] D.diagonalArrow where
  toFun z := (D.complement_in_image z).choose
  map_add' x y := D.boundary_injective (by
    rw [(D.complement_in_image _).choose_spec, map_add, map_add,
      (D.complement_in_image x).choose_spec, (D.complement_in_image y).choose_spec])
  map_smul' a z := D.boundary_injective (by
    rw [(D.complement_in_image _).choose_spec, DGBimoduleCat.map_smul_left, map_smul,
      (D.complement_in_image z).choose_spec]
    rfl)

theorem diagonalBoundary_leftRetract (z : D.diagonalVertex) :
    D.diagonalBoundary (D.diagonalLeftRetract z) =
      z - D.diagonalLeftSection (D.diagonalLeftMultiply z) :=
  (D.complement_in_image z).choose_spec

theorem diagonalLeftRetract_boundary (t : D.diagonalArrow) :
    D.diagonalLeftRetract (D.diagonalBoundary t) = t := by
  apply D.boundary_injective
  rw [D.diagonalBoundary_leftRetract, D.multiply_boundary, map_zero, sub_zero]

theorem diagonalLeftRetract_differential (z : D.diagonalVertex) :
    D.diagonalLeftRetract (D.diagonalVertex.differential z) =
    D.diagonalArrow.differential (D.diagonalLeftRetract z) := by
  apply D.boundary_injective
  rw [D.diagonalBoundary_leftRetract, ← DGBimoduleCat.map_d, D.diagonalBoundary_leftRetract,
    map_sub, D.diagonalLeftMultiply_differential, D.diagonalLeftSection_differential]

theorem diagonalLeftRetract_grade {p : ℤ} {z : D.diagonalVertex}
    (hz : z ∈ D.diagonalVertex.grading p) :
    D.diagonalLeftRetract z ∈ D.diagonalArrow.grading p := by
  have hm : D.diagonalLeftMultiply z ∈ gradeBy R D.degree p :=
    (DGBimoduleCat.mem_tensorUnit_grading_iff _ _ _).mp (D.diagonalMultiply.val.map_mem' hz)
  have hb : D.diagonalBoundary (D.diagonalLeftRetract z) ∈ D.diagonalVertex.grading p :=
    (D.diagonalBoundary_leftRetract z).symm ▸
      (D.diagonalVertex.grading p).sub_mem hz (D.diagonalLeftSection_grade hm)
  apply (mem_arrowTensorDGBimodule_grading_iff _ _).mpr
  apply (isHomogeneous_arrowTensorDifferential R (Fin n) D.degree).mem_of_injective
    arrowTensorDifferential_injective
  simpa only [add_zero, diagonalBoundary, arrowTensorDGBimoduleBoundary_apply] using
    (mem_vertexTensorDGBimodule_grading_iff _ _).mp hb

end IntegralARC.Lift.QuiverDGData
