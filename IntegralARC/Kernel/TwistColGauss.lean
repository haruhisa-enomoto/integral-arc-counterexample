/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TwistColOps

/-! # Elimination in finite twisted complexes

* `isAcyclic_of_batchGauss`: eliminates a family of pairs joined by `±1` in one step.
* `isAcyclic_of_sinkShift`: changes the column of a sink by a homotopy.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.TwistCol

open IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
open scoped BigOperators

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}

/-- Batch Gaussian elimination of `α ⊕ α` whose `L→R` block is diagonal with entries `±1`. No
condition on the other three blocks is needed. -/
theorem isAcyclic_of_batchGauss {S α : Type} [Fintype S] [DecidableEq S]
    [Fintype α] [DecidableEq α]
    (T : Data A (S ⊕ (α ⊕ α))) (T' : Data A S) (s : α → ℤˣ)
    (hdeg_s : ∀ j, T'.deg j = T.deg (.inl j))
    (hf_s : ∀ j, T'.f j = T.f (.inl j))
    (hdeg_p : ∀ c, T.deg (.inr (.inl c)) = T.deg (.inr (.inr c)) + 1)
    (hf_p : ∀ c, T.f (.inr (.inl c)) = T.f (.inr (.inr c)))
    (hLR : ∀ c₁ c₂, T.δ (.inr (.inl c₁)) (.inr (.inr c₂)) =
      if c₁ = c₂ then (s c₁ : ℤ) • T.f (.inr (.inl c₁)) else 0)
    (hδ : ∀ j i, T'.δ j i = T.δ (.inl j) (.inl i) -
      ∑ c : α, (s c : ℤ) • (T.δ (.inl j) (.inr (.inr c)) * T.δ (.inr (.inl c)) (.inl i)))
    (hT' : IsAcyclic T') : IsAcyclic T := by
  have hsq : ∀ c, (s c : ℤ) * (s c : ℤ) = 1 := fun c ↦ by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  -- Helper: expand `(module T).d w` at `.inr (.inl c)` when `L` vanishes.
  have hLR_sum : ∀ (w : (module T).M) (c : α),
      ∑ c' : α, T.δ (.inr (.inl c)) (.inr (.inr c')) * ent T w (.inr (.inr c')) =
        (s c : ℤ) • ent T w (.inr (.inr c)) := fun w c ↦ by
    rw [Finset.sum_eq_single c (fun c' _ hc ↦ by rw [hLR c c', ite_eq_right hc.symm, zero_mul]) (by simp),
      hLR c c, ite_eq_left rfl, smul_mul_assoc, hf_p c, f_ent]
  have hR_of_closed : ∀ (w : (module T).M), (module T).d w = 0 →
      (∀ c, ent T w (.inr (.inl c)) = 0) →
      ∀ c, ent T w (.inr (.inr c)) =
        -((s c : ℤ) • ∑ i : S, T.δ (.inr (.inl c)) (.inl i) * ent T w (.inl i)) := by
    intro w hdw hwL c
    have h := congrArg (fun z ↦ (s c : ℤ) • ent T z (.inr (.inl c))) hdw
    rw [ent_d, Fintype.sum_sum_type, Fintype.sum_sum_type, hLR_sum, hwL c, map_zero, smul_zero,
      add_zero] at h
    simp only [hwL, mul_zero, Finset.sum_const_zero, zero_add] at h
    have h0 : ent T 0 (.inr (.inl c)) = 0 := rfl
    rw [h0, smul_zero] at h
    change (s c : ℤ) • (∑ i : S, T.δ (.inr (.inl c)) (.inl i) * ent T w (.inl i) +
      (s c : ℤ) • ent T w (.inr (.inr c))) = 0 at h
    rw [smul_add, smul_smul, hsq c, one_smul] at h
    exact eq_neg_of_add_eq_zero_right h
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  -- Step 1: subtract `d y₀` to kill the `L` entries of `x`.
  let y₀ : (module T).M := (⟨fun p ↦ match p with
    | .inl _ => 0
    | .inr (.inl _) => 0
    | .inr (.inr c) => (s c : ℤ) • ent T x (.inr (.inl c)), fun p ↦ by
    rcases p with _ | c | c
    · exact mul_zero _
    · exact mul_zero _
    · dsimp only; rw [← hf_p c, mul_smul_comm, f_ent]⟩ : sub T)
  have hy₀ : y₀ ∈ (module T).grading m := fun p ↦ by
    rcases p with _ | c | c
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · have hm := zsmul_mem ((mem_grading_iff T).mp hx (.inr (.inl c))) (s c : ℤ)
      change (s c : ℤ) • ent T x (.inr (.inl c)) ∈ A.grading (m - T.deg (.inr (.inr c)))
      rwa [show m - T.deg (.inr (.inr c)) = m + 1 - T.deg (.inr (.inl c)) by have := hdeg_p c; omega]
  let x' : (module T).M := x - (module T).d y₀
  have hx' : x' ∈ (module T).grading (m + 1) := Submodule.sub_mem _ hx ((module T).d_mem m y₀ hy₀)
  have hdx' : (module T).d x' = 0 := by
    change (module T).d (x - (module T).d y₀) = 0
    rw [map_sub, hdx, show (module T).d ((module T).d y₀) = 0 from dLin_dLin T y₀, sub_self]
  have hx'L : ∀ c, ent T x' (.inr (.inl c)) = 0 := fun c ↦ by
    change ent T x (.inr (.inl c)) - ent T ((module T).d y₀) (.inr (.inl c)) = 0
    rw [ent_d, Fintype.sum_sum_type, Fintype.sum_sum_type, hLR_sum]
    have h0S : ∀ i : S, ent T y₀ (.inl i) = 0 := fun _ ↦ rfl
    have h0L : ∀ c' : α, ent T y₀ (.inr (.inl c')) = 0 := fun _ ↦ rfl
    simp only [h0S, h0L, mul_zero, Finset.sum_const_zero, zero_add, map_zero, smul_zero, add_zero]
    change ent T x (.inr (.inl c)) - (s c : ℤ) • ((s c : ℤ) • ent T x (.inr (.inl c))) = 0
    rw [smul_smul, hsq c, one_smul, sub_self]
  have hx'R := hR_of_closed x' hdx' hx'L
  -- Step 2: solve `d_{T'} z_S = x'_S`.
  let xS : (module T').M := (⟨fun j ↦ ent T x' (.inl j), fun j ↦ by rw [hf_s j]; exact f_ent T x' (.inl j)⟩ : sub T')
  have hxS : xS ∈ (module T').grading (m + 1) := fun j ↦ by
    change ent T x' (.inl j) ∈ A.grading (m + 1 - T'.deg j)
    rw [hdeg_s j]; exact (mem_grading_iff T).mp hx' (.inl j)
  have hdxS : (module T').d xS = 0 := ent_ext T' (funext fun j ↦ by
    rw [ent_d]
    have h := congrArg (fun z ↦ ent T z (.inl j)) hdx'
    rw [ent_d, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    change _ = 0 at h
    simp only [hx'L, mul_zero, Finset.sum_const_zero, zero_add] at h
    simp only [hδ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, smul_mul_assoc]
    have hcomm : ∑ i : S, ∑ c : α, (s c : ℤ) •
        (T.δ (.inl j) (.inr (.inr c)) * T.δ (.inr (.inl c)) (.inl i) * ent T' xS i) =
        -(∑ c : α, T.δ (.inl j) (.inr (.inr c)) * ent T x' (.inr (.inr c))) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hx'R c, mul_neg, mul_smul_comm, Finset.mul_sum, Finset.smul_sum, neg_neg]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc]; rfl
    change ∑ i : S, T.δ (.inl j) (.inl i) * ent T' xS i -
      ∑ i : S, ∑ c : α, (s c : ℤ) • (T.δ (.inl j) (.inr (.inr c)) * T.δ (.inr (.inl c)) (.inl i) * ent T' xS i) +
      sgn T' j • A.d (ent T' xS j) = 0
    rw [hcomm, show sgn T' j = sgn T (.inl j) by change ((T'.deg j).negOnePow : ℤ) = _; rw [hdeg_s j]]
    change ∑ i, T.δ (.inl j) (.inl i) * ent T x' (.inl i) - _ + sgn T (.inl j) • A.d (ent T x' (.inl j)) = 0
    rw [sub_neg_eq_add]; exact h)
  obtain ⟨zS, hzS, hdzS⟩ := DifferentialGradedModule.exists_d_eq_of_acyclic hT' m xS hxS hdxS
  -- Step 3: lift `zS` to `y₁` with `d y₁ = x'`.
  let y₁ : (module T).M := (⟨fun p ↦ match p with
    | .inl j => ent T' zS j
    | .inr (.inl _) => 0
    | .inr (.inr c) => -((s c : ℤ) • ∑ i : S, T.δ (.inr (.inl c)) (.inl i) * ent T' zS i), fun p ↦ by
    rcases p with j | c | c
    · rw [← hf_s j]; exact f_ent T' zS j
    · exact mul_zero _
    · dsimp only; rw [← hf_p c, mul_neg, mul_smul_comm, Finset.mul_sum]
      congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, T.δ_left]⟩ : sub T)
  have hy₁ : y₁ ∈ (module T).grading m := fun p ↦ by
    rcases p with j | c | c
    · change ent T' zS j ∈ A.grading (m - T.deg (.inl j))
      rw [← hdeg_s j]; exact (mem_grading_iff T').mp hzS j
    · exact Submodule.zero_mem _
    · refine Submodule.neg_mem _ (zsmul_mem (Submodule.sum_mem _ fun i _ ↦ ?_) _)
      have hzi : ent T' zS i ∈ A.grading (m - T.deg (.inl i)) := by
        have := (mem_grading_iff T').mp hzS i; rwa [hdeg_s i] at this
      have hm := SetLike.mul_mem_graded (T.δ_mem (.inr (.inl c)) (.inl i)) hzi
      rwa [show T.deg (.inl i) - T.deg (.inr (.inl c)) + 1 + (m - T.deg (.inl i)) =
        m - T.deg (.inr (.inr c)) by have := hdeg_p c; omega] at hm
  have hdy₁_S : ∀ j : S, ent T ((module T).d y₁) (.inl j) = ent T x' (.inl j) := fun j ↦ by
    rw [ent_d, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h0L : ∀ c : α, ent T y₁ (.inr (.inl c)) = 0 := fun _ ↦ rfl
    simp only [h0L, mul_zero, Finset.sum_const_zero, zero_add]
    have h := congrArg (fun z ↦ ent T' z j) hdzS
    rw [ent_d] at h
    simp only [hδ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, smul_mul_assoc] at h
    have hcomm : ∑ c : α, T.δ (.inl j) (.inr (.inr c)) * ent T y₁ (.inr (.inr c)) =
        -(∑ i : S, ∑ c : α, (s c : ℤ) •
          (T.δ (.inl j) (.inr (.inr c)) * T.δ (.inr (.inl c)) (.inl i) * ent T' zS i)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change T.δ (.inl j) (.inr (.inr c)) * -((s c : ℤ) • ∑ i : S, T.δ (.inr (.inl c)) (.inl i) * ent T' zS i) = _
      rw [mul_neg, mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc]
    rw [hcomm, show sgn T (.inl j) = sgn T' j by rw [sgn, sgn, hdeg_s j]]
    change ∑ i, T.δ (.inl j) (.inl i) * ent T' zS i + -_ + sgn T' j • A.d (ent T' zS j) = ent T' xS j
    rw [← sub_eq_add_neg]; exact h
  have hdy₁_L : ∀ c : α, ent T ((module T).d y₁) (.inr (.inl c)) = 0 := fun c ↦ by
    rw [ent_d, Fintype.sum_sum_type, Fintype.sum_sum_type, hLR_sum]
    have h0L : ∀ c' : α, ent T y₁ (.inr (.inl c')) = 0 := fun _ ↦ rfl
    simp only [h0L, mul_zero, Finset.sum_const_zero, zero_add, map_zero, smul_zero, add_zero]
    change ∑ i : S, T.δ (.inr (.inl c)) (.inl i) * ent T' zS i +
      (s c : ℤ) • -((s c : ℤ) • ∑ i : S, T.δ (.inr (.inl c)) (.inl i) * ent T' zS i) = 0
    rw [smul_neg, smul_smul, hsq c, one_smul, add_neg_cancel]
  have hdy₁_R : ∀ c : α, ent T ((module T).d y₁) (.inr (.inr c)) = ent T x' (.inr (.inr c)) := fun c ↦ by
    rw [hR_of_closed ((module T).d y₁) (dLin_dLin T y₁) hdy₁_L c, hx'R c]
    simp_rw [hdy₁_S]
  refine ⟨y₀ + y₁, Submodule.add_mem _ hy₀ hy₁, ent_ext T (funext fun p ↦ ?_)⟩
  rw [map_add]
  change ent T ((module T).d y₀) p + ent T ((module T).d y₁) p = ent T x p
  have hp : ent T ((module T).d y₁) p = ent T x' p := by
    rcases p with j | c | c
    · exact hdy₁_S j
    · rw [hdy₁_L c, hx'L c]
    · exact hdy₁_R c
  rw [hp]
  change ent T ((module T).d y₀) p + (ent T x p - ent T ((module T).d y₀) p) = ent T x p
  abel

/-- Changing the column of a sink `b` by the boundary of `μ` does not change acyclicity. -/
theorem isAcyclic_of_sinkShift {ι : Type} [Fintype ι] [DecidableEq ι]
    (T T' : Data A ι) (b : ι) (μ : ι → A.A)
    (hdeg : ∀ j, T'.deg j = T.deg j) (hf : ∀ j, T'.f j = T.f j)
    (hb : ∀ i, T.δ b i = 0) (hμb : μ b = 0)
    (hμ_mem : ∀ j, μ j ∈ A.grading (T.deg b - T.deg j)) (hμ_l : ∀ j, T.f j * μ j = μ j)
    (hδ : ∀ j i, i ≠ b → T'.δ j i = T.δ j i)
    (hδb : ∀ j, T'.δ j b = T.δ j b - (∑ l, T.δ j l * μ l + sgn T j • A.d (μ j)))
    (h : IsAcyclic T') : IsAcyclic T := by
  have hsgn : ∀ j, sgn T' j = sgn T j := fun j ↦ by rw [sgn, sgn, hdeg j]
  have key : ∀ (w : (module T).M) (w' : (module T').M),
      (∀ j, ent T' w' j = ent T w j + μ j * ent T w b) →
      ∀ j, ent T' ((module T').d w') j =
        ent T ((module T).d w) j + μ j * ent T ((module T).d w) b := by
    intro w w' hw j
    have hdb : ent T ((module T).d w) b = sgn T b • A.d (ent T w b) := by
      rw [ent_d, Finset.sum_eq_zero (fun i _ ↦ by rw [hb i, zero_mul]), zero_add]
    have hsum : ∑ i, T'.δ j i * ent T' w' i = ∑ i, T.δ j i * ent T w i +
        (∑ i, T.δ j i * μ i) * ent T w b -
        (∑ l, T.δ j l * μ l + sgn T j • A.d (μ j)) * ent T w b := by
      have h1 : ∀ i, T'.δ j i * ent T' w' i = T.δ j i * ent T w i + T.δ j i * μ i * ent T w b -
          (if i = b then (∑ l, T.δ j l * μ l + sgn T j • A.d (μ j)) * ent T w b else 0) := fun i ↦ by
        by_cases hi : i = b
        · subst hi
          rw [if_pos rfl, hδb j, hw, hμb, zero_mul, add_zero, mul_zero, zero_mul, add_zero, sub_mul]
        · rw [if_neg hi, hδ j i hi, hw, mul_add, sub_zero, mul_assoc]
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_ite_eq' Finset.univ b, if_pos (Finset.mem_univ b)]
    have hsg : sgn T j * ((T.deg b - T.deg j).negOnePow : ℤ) = sgn T b := by
      rw [sgn, sgn, ← Units.val_mul, ← Int.negOnePow_add]
      congr 2; ring
    rw [ent_d, hsum, hsgn j, hw j, map_add, DGA.leibniz_left A (hμ_mem j), ent_d T w j, hdb,
      smul_add, smul_add, smul_smul, hsg, add_mul, smul_mul_assoc, mul_smul_comm]
    abel
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let x' : (module T').M := (⟨fun j ↦ ent T x j + μ j * ent T x b, fun j ↦ by
    rw [hf j, mul_add, f_ent, ← mul_assoc, hμ_l]⟩ : sub T')
  have hx' : x' ∈ (module T').grading (m + 1) := fun j ↦ by
    change ent T x j + μ j * ent T x b ∈ A.grading (m + 1 - T'.deg j)
    rw [hdeg j]
    refine Submodule.add_mem _ ((mem_grading_iff T).mp hx j) ?_
    have hm := SetLike.mul_mem_graded (hμ_mem j) ((mem_grading_iff T).mp hx b)
    rwa [show T.deg b - T.deg j + (m + 1 - T.deg b) = m + 1 - T.deg j by ring] at hm
  have hdx' : (module T').d x' = 0 := ent_ext T' (funext fun j ↦ by
    rw [key x x' (fun _ ↦ rfl) j, hdx]
    change (0 : A.A) + μ j * 0 = 0
    rw [mul_zero, add_zero])
  obtain ⟨y', hy', hdy'⟩ := DifferentialGradedModule.exists_d_eq_of_acyclic h m x' hx' hdx'
  let y : (module T).M := (⟨fun j ↦ ent T' y' j - μ j * ent T' y' b, fun j ↦ by
    rw [mul_sub, ← mul_assoc, hμ_l, ← hf j, f_ent]⟩ : sub T)
  have hy : y ∈ (module T).grading m := fun j ↦ by
    change ent T' y' j - μ j * ent T' y' b ∈ A.grading (m - T.deg j)
    have h1 := (mem_grading_iff T').mp hy' j
    have h2 := (mem_grading_iff T').mp hy' b
    rw [hdeg] at h1 h2
    refine Submodule.sub_mem _ h1 ?_
    have hm := SetLike.mul_mem_graded (hμ_mem j) h2
    rwa [show T.deg b - T.deg j + (m - T.deg b) = m - T.deg j by ring] at hm
  have hyb : ent T y b = ent T' y' b := by
    change ent T' y' b - μ b * ent T' y' b = _
    rw [hμb, zero_mul, sub_zero]
  have hk := key y y' (fun j ↦ by
    rw [hyb]; change _ = ent T' y' j - μ j * ent T' y' b + _; rw [sub_add_cancel])
  have hkb : ent T ((module T).d y) b = ent T x b := by
    have h1 := hk b
    rw [hdy', hμb, zero_mul, add_zero] at h1
    rw [← h1]
    change ent T x b + μ b * ent T x b = _
    rw [hμb, zero_mul, add_zero]
  refine ⟨y, hy, ent_ext T (funext fun j ↦ ?_)⟩
  have h1 := hk j
  rw [hdy', hkb] at h1
  exact (add_right_cancel (b := μ j * ent T x b) h1).symm

/-- Differential of a column `μ` of a twisted complex. -/
def colD {ι : Type} [Fintype ι] (T : Data A ι) (μ : ι → A.A) (j : ι) : A.A :=
  ∑ l, T.δ j l * μ l + sgn T j • A.d (μ j)

lemma colD_colD {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι) (μ : ι → A.A)
    (hμ_l : ∀ j, T.f j * μ j = μ j) (j : ι) : colD T (colD T μ) j = 0 := by
  let x : (module T).M := (⟨μ, hμ_l⟩ : sub T)
  have hx : ∀ i, ent T ((module T).d x) i = colD T μ i := fun i ↦ ent_d T x i
  have h := congrArg (fun z ↦ ent T z j) (dLin_dLin T x)
  have h2 := ent_d T ((module T).d x) j
  simp only [hx] at h2
  exact h2.symm.trans h

/-- Change the column of a sink `b` by the boundary of `μ`. -/
def sinkShift {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι) (b : ι) (μ : ι → A.A)
    (hb : ∀ i, T.δ b i = 0) (hμb : μ b = 0)
    (hμ_mem : ∀ j, μ j ∈ A.grading (T.deg b - T.deg j)) (hμ_l : ∀ j, T.f j * μ j = μ j)
    (hμ_r : ∀ j, μ j * T.f b = μ j) : Data A ι where
  deg := T.deg
  f := T.f
  f_mem := T.f_mem
  f_idem := T.f_idem
  f_d := T.f_d
  δ j i := if i = b then T.δ j b - colD T μ j else T.δ j i
  δ_mem j i := by
    split_ifs with h
    · subst h
      refine Submodule.sub_mem _ (T.δ_mem j i) (Submodule.add_mem _ (Submodule.sum_mem _ fun l _ ↦ ?_)
        (zsmul_mem ?_ _))
      · have := SetLike.mul_mem_graded (T.δ_mem j l) (hμ_mem l)
        rwa [show T.deg l - T.deg j + 1 + (T.deg i - T.deg l) = T.deg i - T.deg j + 1 by ring] at this
      · exact A.d_mem _ _ (hμ_mem j)
    · exact T.δ_mem j i
  δ_left j i := by
    split_ifs with h
    · rw [mul_sub, T.δ_left, colD, mul_add, Finset.mul_sum, mul_smul_comm]
      congr 2
      · exact Finset.sum_congr rfl fun l _ ↦ by rw [← mul_assoc, T.δ_left]
      · congr 1
        have := DGA.leibniz_left A (T.f_mem j) (μ j)
        rw [hμ_l, T.f_d, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul] at this
        exact this.symm
    · exact T.δ_left j i
  δ_right j i := by
    split_ifs with h
    · subst h
      rw [sub_mul, T.δ_right, colD, add_mul, Finset.sum_mul, smul_mul_assoc]
      congr 2
      · exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_assoc, hμ_r]
      · congr 1
        have := DGA.leibniz_left A (hμ_mem j) (T.f i)
        rw [hμ_r, T.f_d, mul_zero, smul_zero, add_zero] at this
        exact this.symm
    · exact T.δ_right j i
  mc j l := by
    have h1 : ∀ i, (if i = b then T.δ j b - colD T μ j else T.δ j i) *
        (if l = b then T.δ i b - colD T μ i else T.δ i l) =
        T.δ j i * (if l = b then T.δ i b - colD T μ i else T.δ i l) := fun i ↦ by
      by_cases hi : i = b
      · subst hi
        have h0 : (if l = i then T.δ i i - colD T μ i else T.δ i l) = 0 := by
          split_ifs
          · rw [hb, colD, Finset.sum_eq_zero (fun l _ ↦ by rw [hb, zero_mul]), hμb, map_zero,
              smul_zero, add_zero, sub_zero]
          · exact hb l
        rw [h0, mul_zero, mul_zero]
      · rw [if_neg hi]
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
    by_cases hl : l = b
    · subst hl
      simp only [if_pos]
      have hc := colD_colD T μ hμ_l j
      rw [colD] at hc
      have hm := T.mc j l
      simp only [mul_sub, Finset.sum_sub_distrib, map_sub, smul_sub]
      change _ - _ + (sgn T j • _ - _) = 0
      rw [sub_add_sub_comm]
      exact (congrArg₂ (· - ·) hm hc).trans (sub_zero 0)
    · simp only [if_neg hl]; exact T.mc j l


theorem isAcyclic_of_sinkShift' {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι) (b : ι)
    (μ : ι → A.A) (hb : ∀ i, T.δ b i = 0) (hμb : μ b = 0)
    (hμ_mem : ∀ j, μ j ∈ A.grading (T.deg b - T.deg j)) (hμ_l : ∀ j, T.f j * μ j = μ j)
    (hμ_r : ∀ j, μ j * T.f b = μ j)
    (h : IsAcyclic (sinkShift T b μ hb hμb hμ_mem hμ_l hμ_r)) : IsAcyclic T :=
  isAcyclic_of_sinkShift T (sinkShift T b μ hb hμb hμ_mem hμ_l hμ_r) b μ (fun _ ↦ rfl)
    (fun _ ↦ rfl) hb hμb hμ_mem hμ_l (fun _ _ hi ↦ ite_eq_right hi) (fun _ ↦ ite_eq_left rfl) h

end IntegralARC.Kernel.TwistCol
