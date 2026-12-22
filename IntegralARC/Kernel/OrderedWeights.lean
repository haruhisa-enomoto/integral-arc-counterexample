module

public import IntegralARC.Kernel.MatrixBlocksEpi
public import IntegralARC.Kernel.LocalRestrict

/-! # Decreasing weights for arbitrary ordered quiver presentations

Subtract the cochain degree from a sufficiently large multiple of the
drop in vertex number. This works even for positive-degree letters.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory TauCeti TauCeti.PathAlgebra IntegralARC.Lift

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]

def HasWeights (D : QuiverDGData R (n := n)) :=
  ∃ wt : ∀ {i j : Fin n}, (i ⟶ j) → ℕ, IsWeighted R wt D

theorem exists_weight_bound (wt : ∀ {i j : Fin n}, (i ⟶ j) → ℕ)
    (x : pathAlgebra R (Fin n)) : ∃ m : ℕ, x ∈ ltSpan R wt (m+1) := by
  induction x using PathAlgebra.induction_linear with
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add x y hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p+q, Submodule.add_mem _ (ltSpan_mono wt (by omega) hp) (ltSpan_mono wt (by omega) hq)⟩
  | single x c =>
    rw [single_eq_smul_ofPath]
    exact ⟨x.2.2.addWeight wt, Submodule.smul_mem _ _ (ofPath_mem_ltSpan wt x.2.2 (by omega))⟩

theorem exists_matrix_weight_bound (wt : ∀ {i j : Fin n}, (i ⟶ j) → ℕ)
    {ι : Type} {A B : ι → Type} [∀ k, Fintype (A k)] [∀ k, Fintype (B k)]
    (σ : ∀ k, B k → A k → pathAlgebra R (Fin n)) :
    ∃ M : ι → ℕ, ∀ k b a, σ k b a ∈ ltSpan R wt (M k + 1) := by
  choose m h using fun k (z : B k × A k) ↦ exists_weight_bound wt (σ k z.1 z.2)
  refine ⟨fun k ↦ Finset.univ.sup (m k), fun k b a ↦ ?_⟩
  exact ltSpan_mono wt (Nat.add_le_add_right (Finset.le_sup (f := m k)
    (Finset.mem_univ (b, a))) 1) (h k (b,a))

theorem ordered_weights [∀ i j : Fin n, Finite (i ⟶ j)]
    (D : OrderedQuiverDGData R (n := n)) : HasWeights D.toQuiverDGData := by
  obtain ⟨top, ht⟩ := exists_pathWt_le D
  let c := max top 0
  let wt := fun {i j : Fin n} (a : i ⟶ j) ↦ (c*((i.val : ℤ)-j.val) - D.degree a).toNat
  have hw {i j : Fin n} (a : i ⟶ j) : (wt a : ℤ) = c*((i.val : ℤ)-j.val) - D.degree a := by
    have h := ht ⟨i, j, a.toPath⟩
    change a.toPath.addWeight D.degree ≤ top at h
    rw [Quiver.Hom.toPath, Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add] at h
    have h' := D.decreases a
    have e : c * 1 ≤ c * ((i.val : ℤ) - j.val) :=
      mul_le_mul_of_nonneg_left (by omega) (le_max_right _ _)
    rw [mul_one] at e
    exact Int.toNat_of_nonneg (by unfold c at *; omega)
  have hp {i j : Fin n} (p : Quiver.Path i j) :
      (p.addWeight (R := ℕ) wt : ℤ) = c*((i.val : ℤ)-j.val) - p.addWeight D.degree := by
    induction p with
    | nil => simp
    | cons p a ih =>
      rw [Quiver.Path.addWeight_cons, Nat.cast_add, ih, hw, Quiver.Path.addWeight_cons]
      ring
  refine ⟨wt, ?_⟩
  intro i j a
  suffices ∀ x ∈ gradeBy R D.degree (D.degree a + 1),
      vertexIdempotent R j * x * vertexIdempotent R i ∈ ltSpan R wt (wt a) by
    simpa only [D.boundary_left, D.boundary_right] using this _ (D.boundary_degree a)
  intro x hx
  rw [gradeBy_eq_span_image_basis] at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨⟨u,v,p⟩, hv, rfl⟩ := hx
    change p.addWeight D.degree = D.degree a + 1 at hv
    rw [coe_pathAlgebraBasis]
    by_cases hj : j = v
    · subst v
      rw [vertexIdempotent_mul_ofPath]
      by_cases hi : i = u
      · subst u
        rw [ofPath_mul_vertexIdempotent]
        apply ofPath_mem_ltSpan
        exact Int.ofNat_lt.mp (by rw [hw, hp, hv]; omega)
      rw [ofPath_mul_vertexIdempotent_of_ne _ hi]
      exact Submodule.zero_mem _
    rw [vertexIdempotent_mul_ofPath_of_ne _ hj, zero_mul]
    exact Submodule.zero_mem _

end IntegralARC.Kernel
