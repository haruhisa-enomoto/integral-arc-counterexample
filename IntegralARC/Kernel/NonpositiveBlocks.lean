module

public import IntegralARC.Kernel.MatrixBlocksEpi
public import IntegralARC.Line.LineTrunc

/-! # Inverting closed matrices in a nonpositive presentation

The negative of the degree is a nonnegative weight. It drops by one
under every nonzero term of the differential. In particular, adjoining
an inverse for any family of degree-zero matrices is homologically epic.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Line

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
  (D : QuiverDGData R (n := n))

def NonposLetters := ∀ {i j : Fin n} (a : i ⟶ j), D.degree a ≤ 0

def negWt {i j : Fin n} (a : i ⟶ j) := (-D.degree a).toNat

variable {D} (h : NonposLetters D)

include h

theorem negWt_path {i j : Fin n} (p : Quiver.Path i j) :
    ((p.addWeight (R := ℕ) (negWt D) : ℕ) : ℤ) = -p.addWeight D.degree := by
  induction p with
  | nil => simp
  | cons p a ih =>
    have he := h a
    rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_cons, Nat.cast_add, ih, negWt]
    omega

theorem mem_negWt {m : ℤ} {l : ℕ} (hl : -m < (l : ℤ))
    {x : pathAlgebra R (Fin n)} (hx : x ∈ gradeBy R D.degree m) : x ∈ ltSpan R (negWt D) l := by
  suffices gradeBy R D.degree m ≤ ltSpan R (negWt D) l from this hx
  rw [gradeBy_eq_span_image_basis, Submodule.span_le]
  rintro _ ⟨q, hq, rfl⟩
  change q.2.2.addWeight D.degree = m at hq
  rw [coe_pathAlgebraBasis]
  apply ofPath_mem_ltSpan
  have := negWt_path h q.2.2
  exact Int.ofNat_lt.mp (this.trans_lt (by rw [hq]; exact hl))

theorem nonpos_weighted : IsWeighted R (negWt D) D := by
  intro i j a
  exact mem_negWt h (by change -(D.degree a + 1) < ((-D.degree a).toNat : ℤ); omega) (D.boundary_degree a)

theorem nonpos_of_letters : IsNonpositiveDGA D.algebra := by
  intro m hm
  rw [eq_bot_iff]
  change gradeBy R D.degree m ≤ ⊥
  rw [gradeBy_eq_span_image_basis, Submodule.span_le]
  rintro _ ⟨q, hq, rfl⟩
  change q.2.2.addWeight D.degree = m at hq
  have := negWt_path h q.2.2
  omega

variable {ι : Type} {A B : ι → Type} [∀ k, Fintype (A k)] [∀ k, Fintype (B k)]
  [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (B k)]
  (xs : ∀ k, A k → Fin n) (ys : ∀ k, B k → Fin n)
  (σ : ∀ k, B k → A k → pathAlgebra R (Fin n))
  (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
  (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
  (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
  (hc : ∀ k b a, D.algebra.d (σ k b a) = 0)

theorem nonpos_mat : IsNonpositiveDGA (matAlgebra xs ys D σ hl hr hdeg hc) := by
  refine @nonpos_of_letters R _ n (matQuiver xs ys) (matData xs ys D σ hl hr hdeg hc) ?_
  rintro i j (a | ⟨k, l, _, _⟩)
  · exact h a
  · change matDegree l ≤ 0
    cases l <;> simp [matDegree]

theorem epi_mat_nonpos : IsHomologicalEpi (matHom xs ys D σ hl hr hdeg hc) :=
  isHomologicalEpi_matHom xs ys (negWt D) (fun _ ↦ 0) D σ hl hr hdeg hc
    (nonpos_weighted h) (fun k b a ↦ mem_negWt h (by decide) (hdeg k b a))

end IntegralARC.Kernel
