/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.LetterTable
public import IntegralARC.Kernel.WordExpr

/-! # Assembling letter tables

Lemmas used by `Meta/Table.lean` to prove `LetterSys.Good` for a table without two-letter
relations: the cuts of every letter are given first, and the differentials are then read off from
equations that contain the differential of the letter linearly. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded WordPoly

namespace LetterSys

/-- A table without two-letter relations. -/
def free (deg : ℕ → ℤ) (l r : ℕ → ℕ) (D : ℕ → Poly) : LetterSys := ⟨deg, l, r, D, fun _ _ ↦ none⟩

variable {k : Type} [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} k}

/-- Degree and cuts of one letter. -/
structure Cut (S : LetterSys) (ρ : ℕ → B.A) (a : ℕ) : Prop where
  mem : ρ a ∈ B.grading (S.deg a)
  left : ρ (S.l a) * ρ a = ρ a
  right : ρ a * ρ (S.r a) = ρ a

/-- The letters below `N`, followed by their differentials. -/
def dExt (B : DifferentialGradedAlgebra.{0, 0} k) (ρ : ℕ → B.A) (N : ℕ) (a : ℕ) : B.A :=
  if a < N then ρ a else B.d (ρ (a - N))

lemma all_one {P : ℕ → Prop} {a : ℕ} (h : P a) : ∀ x, a ≤ x → x < a + 1 → P x := fun x h1 h2 ↦ by
  obtain rfl : x = a := by omega
  exact h

lemma all_two {P : ℕ → Prop} {a b c : ℕ} (h1 : ∀ x, a ≤ x → x < b → P x)
    (h2 : ∀ x, b ≤ x → x < c → P x) : ∀ x, a ≤ x → x < c → P x := fun x h3 h4 ↦
  if h : x < b then h1 x h3 h else h2 x (not_lt.mp h) h4

variable {deg : ℕ → ℤ} {l r : ℕ → ℕ} {D : ℕ → Poly} {ρ : ℕ → B.A} {N : ℕ}

/-- Read off the differential of the letter `a` from an equation `u = v` in which it occurs with
coefficient `-c`. -/
theorem d_of_eq (hC : ∀ x, 0 ≤ x → x < N → Cut (free deg l r D) ρ x) (a : ℕ) (ha : a < N) {u v : B.A}
    {x y : WE} (huv : u = v) (hu : u = x.den (dExt B ρ N)) (hv : v = y.den (dExt B ρ N)) (c : ℤ)
    (hc : decide (c * c = 1) = true) (hb : below N (D a) = true)
    (h : isZero (reduce (relB (free deg l r D) N) 64
      (x.poly ++ scale (-1) y.poly ++ scale c ((1, [N + a]) :: scale (-1) (D a)))) = true) :
    B.d (ρ a) = eval ρ (D a) := by
  have hlt : ∀ z < N, dExt B ρ N z = ρ z := fun z hz ↦ ite_eq_left hz
  have hT : ∀ p q w, relB (free deg l r D) N p q = some w →
      dExt B ρ N p * dExt B ρ N q = eval (dExt B ρ N) w := fun p q w hw ↦ by
    unfold relB at hw
    split_ifs at hw with hpq
    unfold LetterSys.rel at hw
    split_ifs at hw with h1 h2
    · obtain rfl := Option.some.inj hw
      simp only [eval_cons, evalW_cons, evalW_nil, eval_nil, one_smul, mul_one, add_zero]
      rw [hlt p hpq.1, hlt q hpq.2, ← h1]; exact (hC q (Nat.zero_le _) hpq.2).left
    · obtain rfl := Option.some.inj hw
      simp only [eval_cons, evalW_cons, evalW_nil, eval_nil, one_smul, mul_one, add_zero]
      rw [hlt p hpq.1, hlt q hpq.2, ← h2]; exact (hC p (Nat.zero_le _) hpq.1).right
    · cases hw
  have h0 := eval_eq_zero_of_isZero (dExt B ρ N) _ h
  rw [eval_reduce _ _ hT, eval_append, eval_append, eval_scale, eval_scale, ← WE.den_eq, ← WE.den_eq,
    ← hu, ← hv, huv, neg_one_zsmul, add_neg_cancel, zero_add, eval_cons, eval_scale,
    eval_congr hlt _ hb, neg_one_zsmul, one_smul, evalW_cons, evalW_nil, mul_one,
    show dExt B ρ N (N + a) = B.d (ρ a) by
      unfold dExt; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]] at h0
  have h1 := congrArg (c • ·) h0
  simp only [smul_zero, smul_smul, of_decide_eq_true hc, one_smul] at h1
  rwa [← sub_eq_add_neg, sub_eq_zero] at h1

theorem good_free (hC : ∀ x, 0 ≤ x → x < N → Cut (free deg l r D) ρ x)
    (hd : ∀ x, 0 ≤ x → x < N → B.d (ρ x) = eval ρ (D x)) : (free deg l r D).Good ρ N where
  mem a ha := (hC a (Nat.zero_le _) ha).mem
  left a ha := (hC a (Nat.zero_le _) ha).left
  right a ha := (hC a (Nat.zero_le _) ha).right
  d a ha := hd a (Nat.zero_le _) ha
  rel _ _ _ _ _ h := by cases h

/-- Value of a reified term as a polynomial in normal form. -/
theorem Good.eq_eval {S : LetterSys} {n : ℕ} (h : S.Good ρ n) {x : B.A} {w : WE} {p : Poly}
    (hx : x = w.den ρ) (hc : isZero (reduce (S.relB n) 64 (w.poly ++ scale (-1) p)) = true) :
    x = eval ρ p := by
  have h0 := h.eval_zero 64 _ hc
  rw [eval_append, eval_scale, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero, ← WE.den_eq] at h0
  rw [hx, h0]

/-- Differential of an element given by a polynomial. -/
theorem Good.d_den {S : LetterSys} {n : ℕ} (h : S.Good ρ n) {x : B.A} {p q : Poly}
    (hx : x = eval ρ p) (hp : below n p = true)
    (hc : isZero (reduce (S.relB n) 64 (dP S.D S.odd p ++ scale (-1) q)) = true) :
    B.d x = (WE.ofPoly q).den ρ := by
  have h0 := h.eval_zero 64 _ hc
  rw [eval_append, eval_scale, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero] at h0
  rw [hx, h.eval_d hp, h0, WE.den_ofPoly]

/-- Degree and cuts of an element given by a polynomial. -/
theorem Good.spec_of {S : LetterSys} {n : ℕ} (h : S.Good ρ n) {x : B.A} {p : Poly} {m : ℤ} {lv rv : ℕ}
    (hx : x = eval ρ p) (hp : S.homog n m lv rv p = true) :
    x ∈ B.grading m ∧ ρ lv * x = x ∧ x * ρ rv = x := hx ▸ h.of_homog hp

lemma fin_all {s : ℕ} {Q : Fin s → Prop} (h : ∀ x, 0 ≤ x → x < s → ∀ hx : x < s, Q ⟨x, hx⟩)
    (i : Fin s) : Q i := h i.1 (Nat.zero_le _) i.2 i.2

end LetterSys

end IntegralARC.Kernel
