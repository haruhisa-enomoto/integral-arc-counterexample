/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TableBuild

/-! # Continuing a letter table

Finite checks used to pass from a table to a longer one. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded WordPoly

namespace LetterSys

variable {k : Type} [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} k} {ρ : ℕ → B.A} {n : ℕ}

/-- The records of the first `n` letters agree. -/
def agree (S S' : LetterSys) (n : ℕ) : Bool := (List.range n).all fun a ↦
  decide (S.deg a = S'.deg a) && decide (S.l a = S'.l a) && decide (S.r a = S'.r a) &&
    decide (S.D a = S'.D a)

theorem Good.congr {deg deg' : ℕ → ℤ} {l r l' r' : ℕ → ℕ} {D D' : ℕ → Poly}
    (h : (free deg l r D).Good ρ n) (hc : agree (free deg l r D) (free deg' l' r' D') n = true) :
    (free deg' l' r' D').Good ρ n := by
  simp only [agree, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_, fun _ _ _ _ _ h ↦ by cases h⟩
  · rw [← (hc a ha).1.1.1]; exact h.mem a ha
  · rw [← (hc a ha).1.1.2]; exact h.left a ha
  · rw [← (hc a ha).1.2]; exact h.right a ha
  · rw [← (hc a ha).2]; exact h.d a ha

/-- The letters `m ≤ a < n` have cuts and differentials below `n`. -/
def closedB (S : LetterSys) (m n : ℕ) : Bool := (List.range (n - m)).all fun i ↦
  decide (S.l (m + i) < n) && decide (S.r (m + i) < n) && below n (S.D (m + i))

lemma closed_zero (S : LetterSys) : S.Closed 0 := fun _ h ↦ absurd h (Nat.not_lt_zero _)

lemma Closed.step {S : LetterSys} {m : ℕ} (h : S.Closed m) (hmn : decide (m ≤ n) = true)
    (hc : closedB S m n = true) : S.Closed n := fun a ha ↦ by
  have hmn := of_decide_eq_true hmn
  rcases lt_or_ge a m with h1 | h1
  · obtain ⟨h2, h3, h4⟩ := h a h1
    exact ⟨by omega, by omega, below_mono hmn h4⟩
  · simp only [closedB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hc
    have := hc (a - m) (by omega)
    rw [Nat.add_sub_cancel' h1] at this
    exact ⟨this.1.1, this.1.2, this.2⟩

lemma free_relBound (deg : ℕ → ℤ) (l r : ℕ → ℕ) (D : ℕ → Poly) : (free deg l r D).RelBound 0 :=
  fun _ _ _ h ↦ by cases h

/-- Two terms with the same normal form, one of them a differential. -/
theorem Good.d_eq {S : LetterSys} (h : S.Good ρ n) {p q : Poly} (hp : below n p = true)
    (hc : isZero (reduce (S.relB n) 64 (dP S.D S.odd p ++ scale (-1) q)) = true) :
    B.d (eval ρ p) = eval ρ q := by
  have h0 := h.eval_zero 64 _ hc
  rw [eval_append, eval_scale, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero] at h0
  rw [h.eval_d hp, h0]

end LetterSys

end IntegralARC.Kernel
