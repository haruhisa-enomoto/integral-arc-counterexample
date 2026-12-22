module

public import IntegralARC.Lift.RegradeDerived

/-! # Approximate contractions with nilpotent error

Let `d` be a differential on a module and `h` a map with `1 - (d h + h d) = E` nilpotent. Then
`H = h (1 + E + ⋯ + E^{K-1})` is a contraction: `d H + H d = 1`. In particular every cycle is a
boundary. For a DG module and a degree `-1` map `h` this gives acyclicity.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGradedModule

section Linear

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- The error of an approximate contraction. -/
def contrError (d h : Module.End R V) : Module.End R V := 1 - (d * h + h * d)

/-- The corrected contraction `h (1 + E + ⋯ + E^{K-1})`. -/
def contrSum (d h : Module.End R V) (K : ℕ) : Module.End R V :=
  h * ∑ k ∈ Finset.range K, contrError d h ^ k

theorem contrError_comm (d h : Module.End R V) (hd : d * d = 0) :
    Commute d (contrError d h) := by
  unfold contrError Commute SemiconjBy
  have h1 : d * (d * h) = 0 := by rw [← mul_assoc, hd, zero_mul]
  have h2 : h * d * d = 0 := by rw [mul_assoc, hd, mul_zero]
  rw [mul_sub, sub_mul, mul_add, add_mul, h1, h2, mul_one, one_mul, zero_add, add_zero,
    mul_assoc]

/-- With nilpotent error, the corrected map is a contraction. -/
theorem contrSum_spec (d h : Module.End R V) (hd : d * d = 0) {K : ℕ}
    (hK : contrError d h ^ K = 0) : d * contrSum d h K + contrSum d h K * d = 1 := by
  unfold contrSum
  have hcomm : Commute d (∑ k ∈ Finset.range K, contrError d h ^ k) :=
    Commute.sum_right _ _ _ fun k _ ↦ (contrError_comm d h hd).pow_right k
  rw [mul_assoc, ← hcomm.eq, ← mul_assoc, ← mul_assoc, ← add_mul]
  have hE : d * h + h * d = 1 - contrError d h := by unfold contrError; abel
  rw [hE, mul_neg_geom_sum, hK, sub_zero]

end Linear

section DG

variable {R : Type} [CommRing R] {B : DifferentialGradedAlgebra.{0, 0} R}

/-- A DG module with a degree `-1` map whose contraction error is nilpotent is acyclic. -/
theorem acyclic_of_nilpotent_contrError (N : DifferentialGradedModule.{0, 0, 0} B)
    (h : N.M →ₗ[R] N.M) (hh : ∀ (m : ℤ) (x : N.M), x ∈ N.grading (m + 1) → h x ∈ N.grading m)
    {K : ℕ} (hK : contrError N.d h ^ K = 0) : N.toCochainComplex.Acyclic := by
  apply IntegralARC.Lift.FiniteDirectedDGA.acyclic_of_exists_d_eq
  intro m x hx hdx
  have hdd : (N.d : Module.End R N.M) * N.d = 0 := N.d_comp_d
  have hE : ∀ k (n : ℤ) (y : N.M), y ∈ N.grading n → (contrError N.d h ^ k) y ∈ N.grading n := by
    intro k
    induction k with
    | zero => intro n y hy; simpa using hy
    | succ k ih =>
      intro n y hy
      rw [pow_succ, mul_apply_eq_comp]
      apply ih
      unfold contrError
      simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.add_apply,
        mul_apply_eq_comp]
      refine Submodule.sub_mem _ hy (Submodule.add_mem _ ?_ ?_)
      · have := hh (n - 1) y (by rwa [sub_add_cancel])
        have := N.d_mem (n - 1) _ this
        rwa [sub_add_cancel] at this
      · exact hh n _ (N.d_mem n y hy)
  refine ⟨contrSum N.d h K x, ?_, ?_⟩
  · unfold contrSum
    rw [mul_apply_eq_comp]
    apply hh
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun k _ ↦ hE k _ x hx
  · have := LinearMap.congr_fun (contrSum_spec N.d h hdd hK) x
    simp only [LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self, hdx,
      map_zero, add_zero] at this
    exact this

end DG

end IntegralARC.Kernel
