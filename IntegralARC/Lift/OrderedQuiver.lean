module

public import IntegralARC.Lift.FiniteDirected
public import TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Derivation

/-! # Finite directed DG algebras from ordered quiver presentations -/

@[expose] public noncomputable section

namespace IntegralARC.Lift

open TauCeti TauCeti.PathAlgebra

variable (R : Type) [CommRing R] {n : ℕ} [Quiver (Fin n)]

/-- A presentation of a free DG path algebra on finitely many vertices.
The differential is specified on arrows and extended as a graded derivation. -/
structure QuiverDGData where
  degree : ∀ {i j : Fin n}, (i ⟶ j) → ℤ
  boundary : ∀ {i j : Fin n}, (i ⟶ j) → pathAlgebra R (Fin n)
  boundary_left : ∀ {i j : Fin n} (a : i ⟶ j), vertexIdempotent R j * boundary a = boundary a
  boundary_right : ∀ {i j : Fin n} (a : i ⟶ j), boundary a * vertexIdempotent R i = boundary a
  boundary_degree : ∀ {i j : Fin n} (a : i ⟶ j), boundary a ∈ gradeBy R degree (degree a + 1)
  boundary_closed : ∀ {i j : Fin n} (a : i ⟶ j), liftDerivation R degree boundary (boundary a) = 0

/-- A presentation of a free DG path algebra on finitely many ordered vertices. -/
structure OrderedQuiverDGData extends QuiverDGData R (n := n) where
  decreases : ∀ {i j : Fin n}, (i ⟶ j) → j < i

namespace QuiverDGData

variable {R} (D : QuiverDGData R (n := n))

/-- The algebra with the given arrow differential in the Stacks DG conventions. -/
abbrev algebra : DifferentialGradedAlgebra R :=
  let h := isDGAlgebra_liftDerivation R D.degree D.boundary
    D.boundary_left D.boundary_right D.boundary_degree D.boundary_closed
  { A := pathAlgebra R (Fin n)
    grading := gradeBy R D.degree
    d := liftDerivation R D.degree D.boundary
    d_comp_d := LinearMap.ext h.sq_zero
    d_mem _ _ ha := h.map_mem ha
    leibniz _ _ _ b ha _ := h.leibniz ha b }

end QuiverDGData

namespace OrderedQuiverDGData

/-- For arrows in degrees zero and minus one, the endpoint and degree tests
already imply that the path differential squares to zero. -/
def ofTwoDegrees
    (decreases : ∀ {i j : Fin n}, (i ⟶ j) → j < i)
    (degree : ∀ {i j : Fin n}, (i ⟶ j) → ℤ)
    (degree_bound : ∀ {i j : Fin n} (a : i ⟶ j), -1 ≤ degree a ∧ degree a ≤ 0)
    (boundary : ∀ {i j : Fin n}, (i ⟶ j) → pathAlgebra R (Fin n))
    (left : ∀ {i j : Fin n} (a : i ⟶ j), vertexIdempotent R j * boundary a = boundary a)
    (right : ∀ {i j : Fin n} (a : i ⟶ j), boundary a * vertexIdempotent R i = boundary a)
    (homogeneous : ∀ {i j : Fin n} (a : i ⟶ j), boundary a ∈ gradeBy R degree (degree a + 1)) :
    OrderedQuiverDGData R (n := n) where
  decreases := decreases
  degree := degree
  boundary := boundary
  boundary_left := left
  boundary_right := right
  boundary_degree := homogeneous
  boundary_closed := by
    intro i j a
    have path_nonpos {x y : Fin n} (p : Quiver.Path x y) : p.addWeight degree ≤ 0 := by
      induction p with
      | nil => simp only [Quiver.Path.addWeight_nil, le_refl]
      | cons p e ih =>
        rw [Quiver.Path.addWeight_cons]
        exact add_nonpos ih (degree_bound e).2
    have hzero : gradeBy R degree (degree a + 1 + 1) = ⊥ := by
      apply le_antisymm _ bot_le
      rw [gradeBy_eq_span_image_basis]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨p, hp, rfl⟩
      have h := path_nonpos p.2.2
      change p.2.2.addWeight degree = degree a + 1 + 1 at hp
      have hb := (degree_bound a).1
      omega
    have hd := liftDerivation_mem_gradeBy R degree boundary degree 1 homogeneous (homogeneous a)
    rw [hzero] at hd
    exact (Submodule.mem_bot R).mp hd

variable {R} (D : OrderedQuiverDGData R (n := n))

include D in
lemma path_le {i j : Fin n} (p : Quiver.Path i j) : j ≤ i := by
  induction p with
  | nil => exact le_rfl
  | cons _ a ih => exact (D.decreases a).le.trans ih

include D in
lemma acyclic : TauCeti.Quiver.IsAcyclic (Fin n) := by
  apply TauCeti.Quiver.isAcyclic_iff_forall_length_eq_zero.mpr
  intro i p
  cases p with
  | nil => rfl
  | cons q a => exact False.elim ((not_lt_of_ge (D.path_le q)) (D.decreases a))

/-- Path coordinates give the finite homogeneous basis and the directed corners. -/
def finiteDirectedDGA [∀ i j : Fin n, Finite (i ⟶ j)] : FiniteDirectedDGA R := by
  classical
  letI : Finite (TauCeti.Quiver.TotalPath (Fin n)) := finite_paths_of_isAcyclic D.acyclic
  letI := Fintype.ofFinite (TauCeti.Quiver.TotalPath (Fin n))
  let e := Fintype.equivFin (TauCeti.Quiver.TotalPath (Fin n))
  let E (i : Fin n) := vertexIdempotent R i
  refine {
    toDGA := D.algebra
    numVertices := n
    idem := E
    idem_mul := fun i j ↦ ?_
    sum_idem := one_def.symm
    idem_deg0 := vertexIdempotent_mem_gradeBy_zero D.degree
    idem_d := liftDerivation_vertexIdempotent R D.degree D.boundary
    directed := ?_
    diag_eq := fun i a ↦ ⟨_, vertexIdempotent_mul_mul_vertexIdempotent i D.acyclic.eq_nil a⟩
    diag_inj := ?_
    dim := Fintype.card (TauCeti.Quiver.TotalPath (Fin n))
    basis := (pathAlgebraBasis R (Fin n)).reindex e
    basisDeg := fun a ↦ (e.symm a).2.2.addWeight D.degree
    basis_mem := ?_
    basisSrc := fun a ↦ (e.symm a).2.1
    basisTgt := fun a ↦ (e.symm a).1
    basis_idem := ?_ }
  · split_ifs with h
    · subst j
      exact vertexIdempotent_mul_self i
    · exact vertexIdempotent_mul_vertexIdempotent_of_ne h
  · intro i j h a
    apply (pathAlgebraBasis R (Fin n)).repr.injective
    ext x
    change ((pathAlgebraBasis R (Fin n)).repr (E i * a * E j)) x = _
    rw [pathAlgebraBasis_repr_mul_vertexIdempotent, pathAlgebraBasis_repr_vertexIdempotent_mul]
    split_ifs with hs ht
    · exact False.elim
        (not_lt_of_ge (ht.symm.le.trans ((D.path_le x.2.2).trans hs.le)) h)
    · simp
    · simp
  · intro i c hc
    have hh := congrArg (fun a : pathAlgebra R (Fin n) ↦
      (pathAlgebraBasis R (Fin n)).repr a ⟨i, i, Quiver.Path.nil⟩) hc
    simpa [E, vertexIdempotent_eq_single] using hh
  · intro a
    change ((pathAlgebraBasis R (Fin n)).reindex e) a ∈ _
    rw [Module.Basis.reindex_apply, coe_pathAlgebraBasis]
    exact ofPath_mem_gradeBy D.degree _
  · intro a
    change E (e.symm a).2.1 * ((pathAlgebraBasis R (Fin n)).reindex e) a * E (e.symm a).1 = _
    rw [Module.Basis.reindex_apply, coe_pathAlgebraBasis]
    rcases e.symm a with ⟨i, j, p⟩
    rw [show E j * (ofPath ⟨i, j, p⟩ : pathAlgebra R (Fin n)) = _ from vertexIdempotent_mul_ofPath p]
    exact ofPath_mul_vertexIdempotent p

end OrderedQuiverDGData

end IntegralARC.Lift
