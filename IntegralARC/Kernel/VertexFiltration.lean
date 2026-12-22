module

public import IntegralARC.Kernel.IdempotentCorner

/-! # The filtration of a DG module by a directed family of idempotents

A directed family of closed degree-zero idempotents `ε₀, …, εₙ₋₁` with `εᵢ A εⱼ = 0` for `j < i`
filters every DG module `M` by the corners `M p_k`, `p_k = ∑_{v ≥ k} ε_v`. The steps are corner
pairs, with quotients the corners `M ε_k` (`DirectedIdems.pair`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}

/-- A complete directed family of orthogonal closed idempotents of degree zero. -/
structure DirectedIdems (A : DifferentialGradedAlgebra.{0, 0} R) (n : ℕ) where
  ε : Fin n → A.A
  mul : ∀ i j, ε i * ε j = if i = j then ε i else 0
  sum : ∑ i, ε i = 1
  mem : ∀ i, ε i ∈ A.grading 0
  d_eq : ∀ i, A.d (ε i) = 0
  directed : ∀ i j, j < i → ∀ a : A.A, ε i * a * ε j = 0

namespace DirectedIdems

variable {n : ℕ} (E : DirectedIdems A n)

/-- The sum of the idempotents over a set of vertices. -/
def σ (S : Finset (Fin n)) : A.A := ∑ v ∈ S, E.ε v

theorem σ_mul_σ (S T : Finset (Fin n)) : E.σ S * E.σ T = E.σ (S ∩ T) := by
  classical
  rw [σ, σ, σ, Finset.sum_mul]
  simp_rw [Finset.mul_sum, E.mul]
  rw [← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_ite_eq]

theorem σ_univ : E.σ Finset.univ = 1 := E.sum

theorem σ_mem (S : Finset (Fin n)) : E.σ S ∈ A.grading 0 :=
  Submodule.sum_mem _ fun v _ ↦ E.mem v

theorem σ_d (S : Finset (Fin n)) : A.d (E.σ S) = 0 := by
  simp only [σ, map_sum, E.d_eq, Finset.sum_const_zero]

theorem σ_mul_mul_σ (S T : Finset (Fin n)) (a : A.A) :
    E.σ S * a * E.σ T = ∑ u ∈ S, ∑ v ∈ T, E.ε u * a * E.ε v := by
  rw [σ, σ, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

theorem σ_mul_mul_ε (S : Finset (Fin n)) (v : Fin n) (h : ∀ u ∈ S, v < u) (a : A.A) :
    E.σ S * a * E.ε v = 0 := by
  rw [σ, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_eq_zero fun u hu ↦ E.directed u v (h u hu) a

theorem ε_mul_mul_σ (v : Fin n) (T : Finset (Fin n)) (h : ∀ w ∈ T, w < v) (a : A.A) :
    E.ε v * a * E.σ T = 0 := by
  rw [σ, Finset.mul_sum]
  exact Finset.sum_eq_zero fun w hw ↦ E.directed v w (h w hw) a

theorem σ_mul_mul_σ_eq_zero (S T : Finset (Fin n)) (h : ∀ u ∈ S, ∀ v ∈ T, v < u) (a : A.A) :
    E.σ S * a * E.σ T = 0 := by
  rw [σ_mul_mul_σ]
  exact Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ E.directed u v (h u hu v hv) a

theorem one_sub_σ (S : Finset (Fin n)) : 1 - E.σ S = E.σ Sᶜ := by
  classical
  rw [← E.σ_univ, σ, σ, σ, ← Finset.sum_compl_add_sum S, add_sub_cancel_right]

/-- The vertices at least `k`. -/
def upper (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun v ↦ k ≤ v.val

/-- A corner idempotent from a set of vertices that is convex for the order. -/
def cornerOf (S : Finset (Fin n))
    (hS : ∀ u ∈ S, ∀ w ∈ S, ∀ v, u ≤ v → v ≤ w → v ∈ S) : CornerIdem A where
  f := E.σ S
  idem := by rw [E.σ_mul_σ, Finset.inter_self]
  mem := E.σ_mem S
  d_eq := E.σ_d S
  cond a b := by
    rw [E.one_sub_σ, show E.σ Sᶜ = ∑ v ∈ Sᶜ, E.ε v from rfl, Finset.sum_mul, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [Finset.mem_compl] at hv
    by_cases h : ∀ u ∈ S, v < u
    · rw [show E.σ S * a * (E.ε v * b * E.σ S) = (E.σ S * a * E.ε v) * (b * E.σ S) by
        noncomm_ring, E.σ_mul_mul_ε S v h, zero_mul]
    · push Not at h
      obtain ⟨u, hu, huv⟩ := h
      have h' : ∀ w ∈ S, w < v := by
        intro w hw
        by_contra hwv
        push Not at hwv
        exact hv (hS u hu w hw v huv hwv)
      rw [E.ε_mul_mul_σ v S h' b, mul_zero]

theorem upper_convex (k : ℕ) :
    ∀ u ∈ upper n k, ∀ w ∈ upper n k, ∀ v, u ≤ v → v ≤ w → v ∈ upper n k := by
  intro u hu w _ v huv _
  simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact hu.trans (Fin.le_iff_val_le_val.mp huv)

theorem single_convex (k : Fin n) :
    ∀ u ∈ ({k} : Finset (Fin n)), ∀ w ∈ ({k} : Finset (Fin n)), ∀ v, u ≤ v → v ≤ w →
      v ∈ ({k} : Finset (Fin n)) := by
  intro u hu w hw v huv hvw
  rw [Finset.mem_singleton] at hu hw ⊢
  subst hu hw
  exact le_antisymm hvw huv

/-- The corner idempotent of the vertices at least `k`. -/
def upperIdem (k : ℕ) : CornerIdem A := E.cornerOf (upper n k) (upper_convex (n := n) k)

/-- The corner idempotent of one vertex. -/
def vertexIdem (k : Fin n) : CornerIdem A := E.cornerOf {k} (single_convex k)

theorem upperIdem_f (k : ℕ) : (E.upperIdem k).f = E.σ (upper n k) := rfl

theorem vertexIdem_f (k : Fin n) : (E.vertexIdem k).f = E.ε k := by
  change E.σ {k} = E.ε k
  rw [σ, Finset.sum_singleton]

theorem upper_succ (k : Fin n) : upper n k.val = insert k (upper n (k.val + 1)) := by
  ext v
  simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inr h
    · exact Or.inl (Fin.ext h.symm)
  · rintro (rfl | h)
    · exact le_rfl
    · omega

theorem not_mem_upper_succ (k : Fin n) : k ∉ upper n (k.val + 1) := by
  simp [upper]

/-- **The step of the vertex filtration at `k`**: `M p_{k+1} ⊆ M p_k` with quotient `M ε_k`. -/
def pair (k : Fin n) : CornerPair A where
  p := E.upperIdem k.val
  q := E.upperIdem (k.val + 1)
  r := E.vertexIdem k
  qp := by
    rw [upperIdem_f, upperIdem_f, E.σ_mul_σ, upper_succ k, Finset.inter_eq_left.mpr (Finset.subset_insert _ _)]
  pq := by
    rw [upperIdem_f, upperIdem_f, E.σ_mul_σ, upper_succ k, Finset.inter_eq_right.mpr (Finset.subset_insert _ _)]
  r_eq := by
    rw [vertexIdem_f, upperIdem_f, upperIdem_f, upper_succ k, σ,
      Finset.sum_insert (not_mem_upper_succ k), σ, add_sub_cancel_right]
  qr a := by
    change E.σ (upper n (k.val + 1)) * a * E.σ {k} = 0
    refine E.σ_mul_mul_σ_eq_zero _ _ (fun u hu v hv ↦ ?_) a
    rw [Finset.mem_singleton] at hv
    subst hv
    simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Fin.lt_def.mpr hu

theorem upper_zero : upper n 0 = (Finset.univ : Finset (Fin n)) := by
  ext v; simp [upper]

theorem upper_n : upper n n = ∅ := by
  ext v; simp [upper, v.isLt]

theorem upperIdem_zero_f : (E.upperIdem 0).f = 1 := by
  rw [upperIdem_f, upper_zero, E.σ_univ]

theorem upperIdem_n_f : (E.upperIdem n).f = 0 := by
  rw [upperIdem_f, upper_n, σ, Finset.sum_empty]

end DirectedIdems

end IntegralARC.Kernel
