module

public import IntegralARC.Lift.PathLift
public import IntegralARC.Lift.OrderedQuiver
public import StacksFrontier.Algebra.DifferentialGraded.Module.DegreeZeroAlgebra

/-! # Evaluating a DG quiver in an ordinary algebra -/

@[expose] public noncomputable section

namespace IntegralARC.Lift

open TauCeti TauCeti.PathAlgebra

variable {R : Type} [CommRing R] {n : ℕ} [Quiver (Fin n)]
variable {S : Type} [Ring S] [Algebra R S]

/-- An assignment of vertex idempotents and parallel values for the arrows. -/
structure QuiverEvaluation (R : Type) [CommRing R] (n : ℕ) [Quiver (Fin n)]
    (S : Type) [Ring S] [Algebra R S] where
  idem : Fin n → S
  orthogonal : CompleteOrthogonalIdempotents idem
  arrow : ∀ {i j : Fin n}, (i ⟶ j) → S
  arrow_left : ∀ {i j : Fin n} (a : i ⟶ j), idem j * arrow a = arrow a
  arrow_right : ∀ {i j : Fin n} (a : i ⟶ j), arrow a * idem i = arrow a

namespace QuiverEvaluation

variable (E : QuiverEvaluation R n S)

def path {i j : Fin n} : Quiver.Path i j → S
  | .nil => E.idem i
  | .cons p a => E.arrow a * path p

lemma path_left {i j : Fin n} (p : Quiver.Path i j) : E.idem j * E.path p = E.path p := by
  cases p with
  | nil => exact E.orthogonal.idem i
  | cons p a => rw [path, ← mul_assoc, E.arrow_left]

lemma path_right {i j : Fin n} (p : Quiver.Path i j) : E.path p * E.idem i = E.path p := by
  induction p with
  | nil => exact E.orthogonal.idem i
  | cons p a ih => rw [path, mul_assoc, ih]

lemma path_comp {i j k : Fin n} (p : Quiver.Path i j) (q : Quiver.Path j k) :
    E.path (p.comp q) = E.path q * E.path p := by
  induction q with
  | nil => exact (E.path_left p).symm
  | cons q a ih => rw [Quiver.Path.comp_cons, path, ih, ← mul_assoc, path]

private lemma path_mul_eq_zero {x y : TauCeti.Quiver.TotalPath (Fin n)} (h : y.2.1 ≠ x.1) :
    E.path x.2.2 * E.path y.2.2 = 0 := by
  rw [← E.path_right x.2.2, ← E.path_left y.2.2, mul_assoc,
    ← mul_assoc (E.idem x.1), E.orthogonal.ortho (Ne.symm h), zero_mul, mul_zero]

private lemma path_idem_sum :
    letI := Fintype.ofFinite (Fin n)
    ∑ v : Fin n, E.path (Quiver.Path.nil : Quiver.Path v v) = 1 := by
  change @Finset.sum _ _ _ (@Finset.univ (Fin n) (Fintype.ofFinite _)) E.idem = 1
  rw [show Fintype.ofFinite (Fin n) = inferInstanceAs (Fintype (Fin n)) from Subsingleton.elim _ _]
  exact E.orthogonal.complete

/-- The map `algHom` together with its values on paths. -/
opaque algHomAux : {g : pathAlgebra R (Fin n) →ₐ[R] S // ∀ p, g (ofPath p) = E.path p.2.2} :=
  ⟨pathLift R (fun p ↦ E.path p.2.2) (fun p q ↦ (E.path_comp q p).symm)
    (E.path_mul_eq_zero) E.path_idem_sum,
    pathLift_ofPath R (fun p ↦ E.path p.2.2) (fun p q ↦ (E.path_comp q p).symm)
      (E.path_mul_eq_zero) E.path_idem_sum⟩

/-- The representation of the ordinary path algebra, before testing the differential. Its body is sealed:
a checker that sees all bodies would unfold it in comparisons of modules, at a high cost. -/
def algHom : pathAlgebra R (Fin n) →ₐ[R] S := E.algHomAux.1

@[simp] lemma algHom_ofPath (p : TauCeti.Quiver.TotalPath (Fin n)) :
    E.algHom (ofPath p) = E.path p.2.2 := E.algHomAux.2 p

@[simp] lemma algHom_idem (i : Fin n) : E.algHom (vertexIdempotent R i) = E.idem i :=
  by rw [vertexIdempotent_eq_ofPath, algHom_ofPath, path]

@[simp] lemma algHom_arrow {i j : Fin n} (a : i ⟶ j) : E.algHom (ofArrow a) = E.arrow a := by
  rw [ofArrow_eq_ofPath, algHom_ofPath]
  exact E.arrow_right a

variable (D : OrderedQuiverDGData R (n := n))

lemma algHom_d_eq_zero
    (h : ∀ {i j : Fin n} (a : i ⟶ j), E.algHom (D.boundary a) = 0)
    (x : pathAlgebra R (Fin n)) : E.algHom (D.algebra.d x) = 0 := by
  have basisCase {i j : Fin n} (p : Quiver.Path i j) :
      E.algHom (D.algebra.d (ofPath ⟨i, j, p⟩)) = 0 := by
    induction p with
    | nil =>
      rw [← vertexIdempotent_eq_ofPath]
      change E.algHom (liftDerivation R D.degree D.boundary (vertexIdempotent R _)) = 0
      rw [liftDerivation_vertexIdempotent, map_zero]
    | cons p a ih =>
      change E.algHom (liftDerivation R D.degree D.boundary (ofPath ⟨_, _, p.cons a⟩)) = 0
      rw [← ofArrow_mul_ofPath, liftDerivation_ofArrow_mul R D.degree D.boundary
        D.boundary_left D.boundary_right, map_add, map_mul, h, zero_mul, zero_add,
        Units.smul_def, map_zsmul, map_mul, ih, mul_zero, smul_zero]
  induction x using PathAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single x c =>
    rw [single_eq_smul_ofPath, map_smul, map_smul, basisCase x.2.2, smul_zero]

lemma algHom_eq_zero_of_grade_ne_zero
    (h : ∀ {i j : Fin n} (a : i ⟶ j), D.degree a ≠ 0 → E.arrow a = 0)
    {p : ℤ} (hp : p ≠ 0) {x : pathAlgebra R (Fin n)} (hx : x ∈ gradeBy R D.degree p) :
    E.algHom x = 0 := by
  have hpath {i j : Fin n} (q : Quiver.Path i j) :
      q.addWeight D.degree ≠ 0 → E.path q = 0 := by
    induction q with
    | nil => simp [Quiver.Path.addWeight_nil]
    | cons q a ih =>
      rw [Quiver.Path.addWeight_cons, path]
      intro hsum
      by_cases ha : D.degree a = 0
      · rw [ih (by simpa [ha] using hsum), mul_zero]
      · rw [h a ha, zero_mul]
  suffices gradeBy R D.degree p ≤ LinearMap.ker E.algHom.toLinearMap from this hx
  rw [gradeBy_eq_span_image_basis]
  apply Submodule.span_le.mpr
  rintro _ ⟨q, hq, rfl⟩
  change q.2.2.addWeight D.degree = p at hq
  change E.algHom ((pathAlgebraBasis R (Fin n)) q) = 0
  rw [coe_pathAlgebraBasis, algHom_ofPath]
  exact hpath q.2.2 (hq.symm ▸ hp)

/-- A path representation with zero action of the differential and of nonzero-degree arrows
is a DG algebra map into an algebra concentrated in degree zero. -/
def dgHom
    (hDiff : ∀ {i j : Fin n} (a : i ⟶ j), E.algHom (D.boundary a) = 0)
    (hDegree : ∀ {i j : Fin n} (a : i ⟶ j), D.degree a ≠ 0 → E.arrow a = 0) :
    D.algebra.Hom (DifferentialGradedAlgebra.degreeZero R S) where
  toAlgebraHom := E.algHom
  map_grading p x hx := by
    by_cases hp : p = 0
    · subst p
      simp [DifferentialGradedAlgebra.degreeZeroGrading]
    · have he := E.algHom_eq_zero_of_grade_ne_zero D hDegree hp hx
      change E.algHom x ∈ DifferentialGradedAlgebra.degreeZeroGrading R S p
      rw [he]
      exact Submodule.zero_mem _
  map_d x := E.algHom_d_eq_zero D hDiff x

end QuiverEvaluation

end IntegralARC.Lift
