/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.Ladder

/-! # Splitting large checks

A zero test of a long polynomial is replaced by tests of consecutive pieces. The piece `c` is compared
with a given polynomial `q c`, and the sum of the `q c` is tested separately. The shape of a column step
is tested one row at a time.
-/

@[expose] public section

namespace IntegralARC.Kernel.LetterSys

open DifferentialGraded IntegralARC.WordPoly IntegralARC.Kernel.TwistCol
open scoped BigOperators

/-- The terms `c * s, …, c * s + s - 1`. -/
def piece (s c : ℕ) (p : Poly) : Poly := (p.drop (c * s)).take s

/-- The test that the piece `c` of `p` is equal to `q`. -/
def zeroPiece (S : LetterSys) (n : ℕ) (E : Vals) (us : List ℕ) (s : ℕ) (p q : Poly) (c : ℕ) : Bool :=
  zeroX S n E us (piece s c p ++ scale (-1) q)

section

variable {k : Type} [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} k} {ρ : ℕ → B.A} {S : LetterSys}
  {n : ℕ} {E : Vals}

lemma eval_pieces (s : ℕ) : ∀ (m : ℕ) (p : Poly),
    eval ρ p = ∑ c ∈ Finset.range m, eval ρ (piece s c p) + eval ρ (p.drop (m * s))
  | 0, p => by rw [Finset.range_zero, Finset.sum_empty, zero_add, Nat.zero_mul, List.drop_zero]
  | m + 1, p => by
    have h2 : ∀ c, piece s (c + 1) p = piece s c (p.drop s) := fun c ↦ by
      rw [piece, piece, List.drop_drop, Nat.succ_mul, Nat.add_comm]
    have h3 : p.drop ((m + 1) * s) = (p.drop s).drop (m * s) := by
      rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
    rw [Finset.sum_range_succ', Finset.sum_congr rfl fun c _ ↦ congrArg (eval ρ) (h2 c), h3, add_right_comm,
      ← eval_pieces s m (p.drop s), show piece s 0 p = p.take s from by rw [piece, Nat.zero_mul, List.drop_zero],
      add_comm, ← eval_append, List.take_append_drop]

/-- The value of `p` is zero if every piece of `p` has the value `q c` and the sum of the `q c` is zero. -/
theorem eval_zero_of_pieces (hg : S.Good ρ n) (h : ValOK ρ n E) {us : List ℕ} {s m : ℕ} {p : Poly} {q : ℕ → Poly}
    (hl : (p.drop (m * s)).isEmpty = true) (hp : ∀ c, 0 ≤ c → c < m → zeroPiece S n E us s p (q c) c = true)
    (hq : isZero (sumP m q) = true) : eval ρ p = 0 := by
  rw [eval_pieces (ρ := ρ) s m p, List.isEmpty_iff.mp hl, eval_nil, add_zero, ← eval_eq_zero_of_isZero ρ _ hq, eval_sumP,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h1 := eval_zeroX hg h (hp c (Nat.zero_le _) c.2)
  rwa [eval_append, eval_scale, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero] at h1

end

/-- The conditions on the row `j` of a block with one column. -/
def Block.rowShape (K : Block) (S : LetterSys) (n j : ℕ) : Bool := K.shapeAt S n j 0 && (decide (K.lc j < n) &&
  (List.range K.p).all fun i ↦ below n (K.L j i))

lemma Block.shape_of_rows {K : Block} {S : LetterSys} {n : ℕ} (hq : K.q = 1)
    (h : ∀ j < K.p, K.rowShape S n j = true)
    (hR : (decide (K.rc 0 < n) && below n (K.R 0 0)) = true) : K.shape S n = true := by
  simp only [Block.rowShape, Bool.and_eq_true] at h hR
  simp only [Block.shape, hq, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨fun j hj l hl ↦ ?_, fun j hj ↦ ⟨(h j hj).2.1, fun i hi ↦ ?_⟩⟩, fun j hj ↦ ?_⟩
  · rw [Nat.lt_one_iff.mp hl]; exact (h j hj).1
  · exact List.all_eq_true.mp (h j hj).2.2 i (List.mem_range.mpr hi)
  · rw [Nat.lt_one_iff.mp hj]
    exact ⟨hR.1, fun i hi ↦ by rw [Nat.lt_one_iff.mp hi]; exact hR.2⟩

/-- The letters replaced in the equations of a step. -/
def Step.us : Step → ℕ → List ℕ
  | .val _ us, _ => us
  | .row _ _ _ _ us, i => us i
  | .col _ _ _ _ us, i => us i

/-- A column step whose equations are known by any argument. -/
theorem Ladder.step_col {k : Type} [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} k} {S : LetterSys} {E : Vals}
    {ρ0 ρ : ℕ → B.A} {n0 n : ℕ} {T : ℕ → TestData} (h : Ladder S E ρ0 n0 ρ n) {b : ℕ} (hb : b ≤ n0)
    (hT : S.RelBound b) {t : ℕ} (hC : (T t).Contr ρ0 ∧ (T t).ok n0 = true) (m : ℤ) (v : ℕ) (X : ℕ → Poly)
    (us : ℕ → List ℕ) (h1 : ((Step.col t m v X us).block T).shape S n = true)
    (h2 : S.closedB n (n + (T t).q) = true)
    (h3 : ∀ j < (T t).q, eval ρ (((Step.col t m v X us).block T).closedP S j 0) = 0)
    (h4 : ∀ l < (T t).q, (E (n + l)).isNone = true) :
    ∃ ρ' : ℕ → B.A, Ladder S E ρ0 n0 ρ' (n + (T t).q) := by
  obtain ⟨C, c1, c2, c3⟩ := h.contr hC.1 hC.2
  obtain ⟨ρ', e, g⟩ := h.good.extend_col₀ (hb.trans h.le) hT h.closed ((Step.col t m v X us).block T) h1
    (fun j l ↦ by
      have : l.1 = 0 := Nat.lt_one_iff.mp l.2
      rw [this]; exact h3 j j.2) C c1 c2 c3
  have hsz : n + (T t).q * 1 = n + (T t).q := by rw [mul_one]
  exact ⟨ρ', h.mono e (hsz ▸ g) h2 h4⟩

lemma Step.okPart_row_zero {S : LetterSys} {E : Vals} {T : ℕ → TestData} {nt n n' t : ℕ} {m : ℤ} {v : ℕ} {X : ℕ → Poly}
    {us : ℕ → List ℕ} (h : Step.okPart S E T nt n n' (.row t m v X us) 0 = true) :
    ((Step.row t m v X us).block T).shape S n = true ∧ S.closedB n (n + (T t).q) = true := by
  simp only [Step.okPart, Bool.and_eq_true] at h
  exact h.1.1

lemma Step.okPart_row_succ {S : LetterSys} {E : Vals} {T : ℕ → TestData} {nt n n' t l : ℕ} {m : ℤ} {v : ℕ}
    {X : ℕ → Poly} {us : ℕ → List ℕ} (h : Step.okPart S E T nt n n' (.row t m v X us) (l + 1) = true) :
    zeroX S n E (us l) (((Step.row t m v X us).block T).closedP S 0 l) = true ∧ (E (n + l)).isNone = true := by
  simpa only [Step.okPart, Bool.and_eq_true] using h

/-- A row step whose equations are known by any argument. -/
theorem Ladder.step_row {k : Type} [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} k} {S : LetterSys} {E : Vals}
    {ρ0 ρ : ℕ → B.A} {n0 n : ℕ} {T : ℕ → TestData} (h : Ladder S E ρ0 n0 ρ n) {b : ℕ} (hb : b ≤ n0)
    (hT : S.RelBound b) {t : ℕ} (hC : (T t).Contr ρ0 ∧ (T t).ok n0 = true) (m : ℤ) (v : ℕ) (X : ℕ → Poly)
    (us : ℕ → List ℕ) (h1 : ((Step.row t m v X us).block T).shape S n = true)
    (h2 : S.closedB n (n + (T t).q) = true)
    (h3 : ∀ l < (T t).q, eval ρ (((Step.row t m v X us).block T).closedP S 0 l) = 0)
    (h4 : ∀ l < (T t).q, (E (n + l)).isNone = true) :
    ∃ ρ' : ℕ → B.A, Ladder S E ρ0 n0 ρ' (n + (T t).q) := by
  obtain ⟨C, c1, c2, c3⟩ := h.contr hC.1 hC.2
  obtain ⟨ρ', e, g⟩ := h.good.extend_row₀ (hb.trans h.le) hT h.closed ((Step.row t m v X us).block T) h1
    (fun j l ↦ by
      have : j.1 = 0 := Nat.lt_one_iff.mp j.2
      rw [this]; exact h3 l l.2) C c1 c2 c3
  have hsz : n + 1 * (T t).q = n + (T t).q := by rw [one_mul]
  exact ⟨ρ', h.mono e (hsz ▸ g) h2 h4⟩

end IntegralARC.Kernel.LetterSys
