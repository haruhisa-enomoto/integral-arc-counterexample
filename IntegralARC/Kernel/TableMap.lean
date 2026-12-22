/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TableSteps

/-! # Transport of letter tables

A table in a DG algebra gives, along a map that respects products, degrees and differentials (but not
necessarily the unit), records for the images of its letters. Tables with two-letter relations are
assembled from such ranges. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded WordPoly

namespace LetterSys

variable {k : Type} [CommRing k] {B C : DifferentialGradedAlgebra.{0, 0} k}

/-- A multiplicative map compatible with degrees and differentials. -/
structure NUHom (g : B.A →ₙ+* C.A) : Prop where
  mem : ∀ {m : ℤ} {x : B.A}, x ∈ B.grading m → g x ∈ C.grading m
  d : ∀ x, C.d (g x) = g (B.d x)

/-- No word of `p` is empty. -/
def noNil (p : Poly) : Bool := p.all fun t ↦ !t.2.isEmpty

/-- Replace letters. -/
def rename (ψ : ℕ → ℕ) (p : Poly) : Poly := p.map fun t ↦ (t.1, t.2.map ψ)

lemma evalW_rename (g : B.A →ₙ+* C.A) {ρ : ℕ → C.A} {ρ' : ℕ → B.A} {ψ : ℕ → ℕ} {Q : ℕ → Prop}
    (h : ∀ a, Q a → ρ a = g (ρ' (ψ a))) : ∀ w : Word, w ≠ [] → (∀ a ∈ w, Q a) →
      evalW ρ w = g (evalW ρ' (w.map ψ))
  | [], hw, _ => absurd rfl hw
  | [a], _, hQ => by
    simp only [List.map_cons, List.map_nil, evalW_cons, evalW_nil, mul_one]; exact h a (hQ a (by simp))
  | a :: b :: w, _, hQ => by
    rw [evalW_cons, evalW_rename g h (b :: w) (by simp) fun c hc ↦ hQ c (by simp [List.mem_cons.mp hc]),
      h a (hQ a (by simp)), ← map_mul]
    rfl

lemma eval_rename (g : B.A →ₙ+* C.A) {ρ : ℕ → C.A} {ρ' : ℕ → B.A} {ψ : ℕ → ℕ} {Q : ℕ → Prop}
    (h : ∀ a, Q a → ρ a = g (ρ' (ψ a))) : ∀ p : Poly, noNil p = true → (∀ t ∈ p, ∀ a ∈ t.2, Q a) →
      eval ρ p = g (eval ρ' (rename ψ p))
  | [], _, _ => (map_zero g).symm
  | (c, w) :: p, hp, hQ => by
    simp only [noNil, List.all_cons, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hp
    rw [eval_cons, eval_rename g h p hp.2 fun t ht ↦ hQ t (List.mem_cons_of_mem _ ht),
      evalW_rename g h w hp.1 (hQ _ List.mem_cons_self), ← map_zsmul, ← map_add]
    rfl

/-- Degree, cuts and differential of one letter. -/
structure OK (S : LetterSys) (ρ : ℕ → C.A) (a : ℕ) : Prop where
  mem : ρ a ∈ C.grading (S.deg a)
  left : ρ (S.l a) * ρ a = ρ a
  right : ρ a * ρ (S.r a) = ρ a
  d : C.d (ρ a) = eval ρ (S.D a)

theorem Good.of_ok {S : LetterSys} {ρ : ℕ → C.A} {n : ℕ} (h : ∀ a < n, S.OK ρ a)
    (hT : ∀ a < n, ∀ b < n, ∀ q, S.T a b = some q → ρ a * ρ b = eval ρ q) : S.Good ρ n :=
  ⟨fun a ha ↦ (h a ha).mem, fun a ha ↦ (h a ha).left, fun a ha ↦ (h a ha).right,
    fun a ha ↦ (h a ha).d, hT⟩

theorem Good.ok {S : LetterSys} {ρ : ℕ → C.A} {n : ℕ} (h : S.Good ρ n) (a : ℕ) (ha : a < n) : S.OK ρ a :=
  ⟨h.mem a ha, h.left a ha, h.right a ha, h.d a ha⟩

/-- The records of the letters `lo ≤ a < hi` of `S` are those of the letters `ψ a` of `S'`. -/
def pushB (S S' : LetterSys) (ψ : ℕ → ℕ) (lo hi n' : ℕ) : Bool := (List.range (hi - lo)).all fun i ↦
  let a := lo + i
  let inR (b : ℕ) : Bool := decide (lo ≤ b) && decide (b < hi)
  decide (ψ a < n') && decide (S.deg a = S'.deg (ψ a)) && inR (S.l a) && decide (ψ (S.l a) = S'.l (ψ a)) &&
    inR (S.r a) && decide (ψ (S.r a) = S'.r (ψ a)) && noNil (S.D a) && (S.D a).all (fun t ↦ t.2.all inR) &&
    decide (rename ψ (S.D a) = S'.D (ψ a))

/-- Transport of the records along `g`. -/
theorem Good.push {S S' : LetterSys} {ρ : ℕ → C.A} {ρ' : ℕ → B.A} {n' : ℕ} (h : S'.Good ρ' n')
    {g : B.A →ₙ+* C.A} (hg : NUHom g) (ψ : ℕ → ℕ) (lo hi : ℕ)
    (hρ : ∀ a, lo ≤ a → a < hi → ρ a = g (ρ' (ψ a))) (hc : pushB S S' ψ lo hi n' = true)
    (a : ℕ) (h1 : lo ≤ a) (h2 : a < hi) : S.OK ρ a := by
  simp only [pushB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hc := hc (a - lo) (by omega)
  rw [Nat.add_sub_cancel' h1] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hρ a h1 h2, c2]; exact hg.mem (h.mem _ c1)
  · rw [hρ a h1 h2, hρ _ c3.1 c3.2, ← map_mul, c4, h.left _ c1]
  · rw [hρ a h1 h2, hρ _ c5.1 c5.2, ← map_mul, c6, h.right _ c1]
  · rw [hρ a h1 h2, hg.d, h.d _ c1, ← c9]
    exact (eval_rename g (Q := fun b ↦ lo ≤ b ∧ b < hi) (fun b hb ↦ hρ b hb.1 hb.2) _ c7 c8).symm

/-- Value of a reified term, using only the cuts of the letters. -/
theorem cut_eq_eval {deg : ℕ → ℤ} {l r : ℕ → ℕ} {D : ℕ → Poly} {ρ : ℕ → C.A} {N : ℕ}
    (hC : ∀ x < N, Cut (free deg l r D) ρ x) {x : C.A} {w : WE} {p : Poly} (hx : x = w.den ρ)
    (hc : isZero (reduce (relB (free deg l r D) N) 64 (w.poly ++ scale (-1) p)) = true) : x = eval ρ p := by
  have hT : ∀ p q w, relB (free deg l r D) N p q = some w → ρ p * ρ q = eval ρ w := fun p q w hw ↦ by
    unfold relB at hw
    split_ifs at hw with hpq
    unfold LetterSys.rel at hw
    split_ifs at hw with h1 h2
    · obtain rfl := Option.some.inj hw
      simp only [eval_cons, evalW_cons, evalW_nil, eval_nil, one_smul, mul_one, add_zero]
      rw [← h1]; exact (hC q hpq.2).left
    · obtain rfl := Option.some.inj hw
      simp only [eval_cons, evalW_cons, evalW_nil, eval_nil, one_smul, mul_one, add_zero]
      rw [← h2]; exact (hC p hpq.1).right
    · cases hw
  have h0 := eval_eq_zero_of_isZero ρ _ hc
  rw [eval_reduce _ _ hT, eval_append, eval_scale, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero,
    ← WE.den_eq] at h0
  rw [hx, h0]

end LetterSys

end IntegralARC.Kernel
