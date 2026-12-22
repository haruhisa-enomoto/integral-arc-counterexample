/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TableSteps

/-! # Ladders of extension steps

A ladder is a finite list of steps, each of which adds letters to a table: letters with an explicit
value, and solutions of a linear system whose rows or columns carry a given contraction. The
identities needed at a step may use the values of earlier explicit letters; the letters to be
replaced are listed in the step. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded WordPoly
open scoped BigOperators

namespace LetterSys

/-! ### Replacing letters by their values -/

/-- Replace the letter `a` by `q` in a word. -/
def substW (a : ℕ) (q : Poly) : Word → Poly
  | [] => [(1, [])]
  | b :: w => if b = a then mul q (substW a q w) else wrap [b] [] (substW a q w)

/-- Replace the letter `a` by `q`. -/
def subst1 (a : ℕ) (q p : Poly) : Poly :=
  p.flatMap fun t ↦ if t.2.any (fun b ↦ decide (b = a)) then scale t.1 (substW a q t.2) else [t]

/-- Values of explicit letters; an absent letter keeps its name. -/
abbrev Vals := ℕ → Option Poly

/-- Drop the keys and the terms with coefficient zero. -/
def unkey : List KTerm → Poly
  | [] => []
  | (_, c, w) :: p => bif c == 0 then unkey p else (c, w) :: unkey p

/-- Collect equal terms. -/
def collect (p : Poly) : Poly := unkey (sortN 16 p).1 ++ (sortN 16 p).2

/-- Normal form after replacing the listed letters one after the other. -/
def xred (S : LetterSys) (n : ℕ) (E : Vals) : List ℕ → Poly → Poly
  | [], p => reduce (S.relB n) 64 p
  | a :: us, p => xred S n E us (subst1 a ((E a).getD [(1, [a])]) (collect (reduce (S.relB n) 64 p)))

section

variable {k : Type} [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} k} {ρ : ℕ → B.A}

lemma evalW_substW {a : ℕ} {q : Poly} (h : ρ a = eval ρ q) : ∀ w : Word, eval ρ (substW a q w) = evalW ρ w
  | [] => by simp [substW]
  | b :: w => by
    rw [substW]
    split_ifs with hb
    · rw [eval_mul, evalW_substW h w, ← h, hb, evalW_cons]
    · rw [eval_wrap, evalW_substW h w]; simp [evalW_cons]

lemma eval_subst1 {a : ℕ} {q : Poly} (h : ρ a = eval ρ q) : ∀ p : Poly, eval ρ (subst1 a q p) = eval ρ p
  | [] => rfl
  | (c, w) :: p => by
    change eval ρ ((if w.any _ = true then _ else _) ++ subst1 a q p) = _
    rw [eval_append, eval_subst1 h p, eval_cons]
    congr 1
    split_ifs
    · rw [eval_scale, evalW_substW h]
    · simp

lemma eval_unkey : ∀ p : List KTerm, eval ρ (unkey p) = WordPoly.evalK ρ p
  | [] => rfl
  | (x, c, w) :: p => by
    rw [unkey, WordPoly.evalK]
    cases h : c == 0 with
    | true => rw [Bool.cond_true, eval_unkey p, eq_of_beq h, zero_smul, zero_add]
    | false => rw [Bool.cond_false, eval_cons, eval_unkey p]

lemma eval_collect (p : Poly) : eval ρ (collect p) = eval ρ p := by
  rw [collect, eval_append, eval_unkey, evalK_sortN]

/-- The listed values are correct below `n`. -/
def ValOK (ρ : ℕ → B.A) (n : ℕ) (E : Vals) : Prop :=
  ∀ a < n, ∀ q, E a = some q → below n q = true ∧ ρ a = eval ρ q

lemma ValOK.getD {n : ℕ} {E : Vals} (h : ValOK ρ n E) {a : ℕ} (ha : a < n) :
    ρ a = eval ρ ((E a).getD [(1, [a])]) := by
  rcases hq : E a with _ | q
  · simp
  · exact (h a ha q hq).2

lemma eval_xred {S : LetterSys} {n : ℕ} {E : Vals} (hg : S.Good ρ n) (h : ValOK ρ n E) :
    ∀ (us : List ℕ) (p : Poly), (us.all fun a ↦ decide (a < n)) = true → eval ρ (xred S n E us p) = eval ρ p
  | [], p, _ => eval_reduce ρ (S.relB n) hg.relB_spec 64 p
  | a :: us, p, hu => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hu
    rw [xred, eval_xred hg h us _ hu.2, eval_subst1 (h.getD hu.1), eval_collect, eval_reduce ρ (S.relB n) hg.relB_spec 64 p]

end

/-- Test that the value is zero, after replacing the letters `us`. -/
def zeroX (S : LetterSys) (n : ℕ) (E : Vals) (us : List ℕ) (p : Poly) : Bool :=
  (us.all fun a ↦ decide (a < n)) && isZero (xred S n E us p)

lemma eval_zeroX {k : Type} [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} k} {ρ : ℕ → B.A} {S : LetterSys}
    {n : ℕ} {E : Vals} (hg : S.Good ρ n) (h : ValOK ρ n E) {us : List ℕ} {p : Poly}
    (hz : zeroX S n E us p = true) : eval ρ p = 0 := by
  simp only [zeroX, Bool.and_eq_true] at hz
  rw [← eval_xred hg h us p hz.1]
  exact eval_eq_zero_of_isZero ρ _ hz.2

/-! ### Steps -/

/-- The finite data of a contractible twisted complex in the first letters. -/
structure TestData where
  q : ℕ
  deg : ℕ → ℤ
  f : ℕ → ℕ
  δ : ℕ → ℕ → Poly

/-- A contraction with these data. -/
def TestData.Contr {k : Type} [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} k} (t : TestData)
    (ρ : ℕ → B.A) : Prop :=
  ∃ C : TwistCol.Contr B (Fin t.q), (∀ i, C.deg i = t.deg i) ∧ (∀ i, C.f i = ρ (t.f i)) ∧
    ∀ j i, C.δ j i = eval ρ (t.δ j i)

/-- The data only use letters below `n`. -/
def TestData.ok (t : TestData) (n : ℕ) : Bool := (List.range t.q).all fun j ↦
  decide (t.f j < n) && (List.range t.q).all fun i ↦ below n (t.δ j i)

/-- One step. In `row` and `col` the system has one free index; `t` is the test, `m` and `v` the
degree and the vertex, `X` the right side, and `us` the letters replaced in each identity. -/
inductive Step where
  | val (p : Poly) (us : List ℕ)
  | row (t : ℕ) (m : ℤ) (v : ℕ) (X : ℕ → Poly) (us : ℕ → List ℕ)
  | col (t : ℕ) (m : ℤ) (v : ℕ) (X : ℕ → Poly) (us : ℕ → List ℕ)

namespace Step

variable (S : LetterSys) (E : Vals) (T : ℕ → TestData)

/-- Number of new letters. -/
def size : Step → ℕ
  | val _ _ => 1
  | row t _ _ _ _ => (T t).q
  | col t _ _ _ _ => (T t).q

/-- The linear system of a step. -/
def block : Step → Block
  | val _ _ => ⟨0, 0, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ [], fun _ _ ↦ [], fun _ _ ↦ [], fun _ _ ↦ 1⟩
  | row t m v X _ => ⟨1, (T t).q, m, fun _ ↦ 0, (T t).deg, fun _ ↦ v, (T t).f, fun _ _ ↦ [], (T t).δ, fun _ l ↦ X l, fun _ _ ↦ 1⟩
  | col t m v X _ => ⟨(T t).q, 1, m, (T t).deg, fun _ ↦ 0, (T t).f, fun _ ↦ v, (T t).δ, fun _ _ ↦ [], fun j _ ↦ X j, fun _ _ ↦ 1⟩

/-- All finite conditions of a step that starts at the letter `n`. -/
def ok (n : ℕ) (s : Step) : Bool := match s with
  | val p us => S.homog n (S.deg n) (S.l n) (S.r n) p && S.closedB n (n + 1) && decide (S.l n < n) &&
      decide (S.r n < n) && below n (S.D n) && zeroX S n E us (dP S.D S.odd p ++ scale (-1) (S.D n)) &&
      (match E n with | none => true | some q => decide (q = p))
  | row t m v X us => (row t m v X us |>.block T).shape S n && S.closedB n (n + (T t).q) &&
      (List.range (T t).q).all fun l ↦ zeroX S n E (us l) ((row t m v X us |>.block T).closedP S 0 l) &&
        (E (n + l)).isNone
  | col t m v X us => (col t m v X us |>.block T).shape S n && S.closedB n (n + (T t).q) &&
      (List.range (T t).q).all fun j ↦ zeroX S n E (us j) ((col t m v X us |>.block T).closedP S j 0) &&
        (E (n + j)).isNone

/-- The conditions of the step `s` from the letter `n` to the letter `n'`, when `nt` tests are given. -/
def okAt (nt n n' : ℕ) (s : Step) : Bool := s.ok S E T n && decide (n' = n + s.size T) &&
  (match s with | val _ _ => true | row t _ _ _ _ => decide (t < nt) | col t _ _ _ _ => decide (t < nt))

/-- The parts of `okAt`: the part `0` is the head, the part `l + 1` is the condition on the entry `l`. -/
def okPart (nt n n' : ℕ) : Step → ℕ → Bool
  | val p us, 0 => okAt S E T nt n n' (val p us)
  | val _ _, _ + 1 => true
  | row t m v X us, 0 => (row t m v X us |>.block T).shape S n && S.closedB n (n + (T t).q) &&
      decide (n' = n + (T t).q) && decide (t < nt)
  | row t m v X us, l + 1 => zeroX S n E (us l) ((row t m v X us |>.block T).closedP S 0 l) && (E (n + l)).isNone
  | col t m v X us, 0 => (col t m v X us |>.block T).shape S n && S.closedB n (n + (T t).q) &&
      decide (n' = n + (T t).q) && decide (t < nt)
  | col t m v X us, j + 1 => zeroX S n E (us j) ((col t m v X us |>.block T).closedP S j 0) && (E (n + j)).isNone

lemma okAt_of_parts {nt n n' : ℕ} (s : Step) {N : ℕ} (hN : Nat.ble (s.size T + 1) N = true)
    (h : ∀ j, 0 ≤ j → j < N → okPart S E T nt n n' s j = true) : s.okAt S E T nt n n' = true := by
  have hN := Nat.le_of_ble_eq_true hN
  have h0 := h 0 le_rfl (by omega)
  cases s with
  | val p us => exact h0
  | row t m v X us =>
    simp only [okPart, Bool.and_eq_true] at h0
    simp only [okAt, ok, size, Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨h0.1.1, fun l hl ↦ ?_⟩, h0.1.2⟩, h0.2⟩
    have h1 := h (l + 1) (Nat.zero_le _) (lt_of_lt_of_le (Nat.succ_lt_succ hl) hN)
    simpa only [okPart, Bool.and_eq_true] using h1
  | col t m v X us =>
    simp only [okPart, Bool.and_eq_true] at h0
    simp only [okAt, ok, size, Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨h0.1.1, fun l hl ↦ ?_⟩, h0.1.2⟩, h0.2⟩
    have h1 := h (l + 1) (Nat.zero_le _) (lt_of_lt_of_le (Nat.succ_lt_succ hl) hN)
    simpa only [okPart, Bool.and_eq_true] using h1

end Step

/-- The state after some steps: a good table extending `ρ0`, with correct values. -/
structure Ladder {k : Type} [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} k} (S : LetterSys) (E : Vals)
    (ρ0 : ℕ → B.A) (n0 : ℕ) (ρ : ℕ → B.A) (n : ℕ) : Prop where
  good : S.Good ρ n
  old : ∀ a < n0, ρ a = ρ0 a
  le : n0 ≤ n
  closed : S.Closed n
  val : ValOK ρ n E

namespace Ladder

variable {k : Type} [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} k} {S : LetterSys} {E : Vals}
  {ρ0 ρ : ℕ → B.A} {n0 n : ℕ} {T : ℕ → TestData}

/-- A contraction in the first letters, read in the longer table. -/
lemma contr (h : Ladder S E ρ0 n0 ρ n) {t : TestData} (hC : t.Contr ρ0) (ht : t.ok n0 = true) :
    t.Contr ρ := by
  obtain ⟨C, h1, h2, h3⟩ := hC
  simp only [TestData.ok, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ⟨C, h1, fun i ↦ (h2 i).trans (h.old _ (ht i i.2).1).symm,
    fun j i ↦ (h3 j i).trans (eval_congr h.old _ ((ht j j.2).2 i i.2)).symm⟩

/-- Pass to more letters without values. -/
lemma mono (h : Ladder S E ρ0 n0 ρ n) {ρ' : ℕ → B.A} {q : ℕ} (e : ∀ a < n, ρ' a = ρ a) (g : S.Good ρ' (n + q))
    (hc : S.closedB n (n + q) = true) (hE : ∀ l < q, (E (n + l)).isNone = true) :
    Ladder S E ρ0 n0 ρ' (n + q) where
  good := g
  old a ha := (e a (lt_of_lt_of_le ha h.le)).trans (h.old a ha)
  le := le_trans h.le (Nat.le_add_right _ _)
  closed := h.closed.step (by simp) hc
  val a ha p hp := by
    rcases lt_or_ge a n with h1 | h1
    · obtain ⟨h2, h3⟩ := h.val a h1 p hp
      exact ⟨below_mono (Nat.le_add_right _ _) h2, by rw [e a h1, h3, eval_congr e _ h2]⟩
    · have := hE (a - n) (by omega)
      rw [Nat.add_sub_cancel' h1, hp] at this
      cases this

theorem step (h : Ladder S E ρ0 n0 ρ n) {b : ℕ} (hb : b ≤ n0) (hT : S.RelBound b)
    (s : Step) (hC : ∀ t, (∃ m v X us, s = .row t m v X us ∨ s = .col t m v X us) → (T t).Contr ρ0 ∧ (T t).ok n0 = true)
    (hs : s.ok S E T n = true) : ∃ ρ' : ℕ → B.A, Ladder S E ρ0 n0 ρ' (n + s.size T) := by
  cases s with
  | val p us =>
    simp only [Step.ok, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hs
    have hp : below n p = true := by simp only [homog, Bool.and_eq_true] at h1; exact h1.1
    have hd := eval_zeroX h.good h.val h6
    rw [eval_append, eval_scale, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero, ← h.good.eval_d hp] at hd
    obtain ⟨ρ', e, v, g⟩ := h.good.extend_val (hb.trans h.le) hT h.closed p h1 h3 h4 h5 hd
    refine ⟨ρ', g, fun a ha ↦ (e a (lt_of_lt_of_le ha h.le)).trans (h.old a ha), le_trans h.le (Nat.le_succ _),
      h.closed.step (by simp) h2, fun a ha q hq ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h8 | rfl
    · obtain ⟨h9, h10⟩ := h.val a h8 q hq
      exact ⟨below_mono (Nat.le_succ _) h9, by rw [e a h8, h10, eval_congr e _ h9]⟩
    · rw [hq] at h7
      obtain rfl := of_decide_eq_true h7
      exact ⟨below_mono (Nat.le_succ _) hp, by rw [v, eval_congr e _ hp]⟩
  | row t m v X us =>
    obtain ⟨hC1, hC2⟩ := hC t ⟨m, v, X, us, .inl rfl⟩
    obtain ⟨C, c1, c2, c3⟩ := h.contr hC1 hC2
    simp only [Step.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    obtain ⟨ρ', e, g⟩ := h.good.extend_row₀ (hb.trans h.le) hT h.closed ((Step.row t m v X us).block T) h1
      (fun j l ↦ by
        have : j.1 = 0 := Nat.lt_one_iff.mp j.2
        rw [this]; exact eval_zeroX h.good h.val (h3 l l.2).1) C c1 c2 c3
    have hsz : n + 1 * (T t).q = n + (T t).q := by rw [one_mul]
    exact ⟨ρ', h.mono e (hsz ▸ g) h2 fun l hl ↦ (h3 l hl).2⟩
  | col t m v X us =>
    obtain ⟨hC1, hC2⟩ := hC t ⟨m, v, X, us, .inr rfl⟩
    obtain ⟨C, c1, c2, c3⟩ := h.contr hC1 hC2
    simp only [Step.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    obtain ⟨ρ', e, g⟩ := h.good.extend_col₀ (hb.trans h.le) hT h.closed ((Step.col t m v X us).block T) h1
      (fun j l ↦ by
        have : l.1 = 0 := Nat.lt_one_iff.mp l.2
        rw [this]; exact eval_zeroX h.good h.val (h3 j j.2).1) C c1 c2 c3
    have hsz : n + (T t).q * 1 = n + (T t).q := by rw [mul_one]
    exact ⟨ρ', h.mono e (hsz ▸ g) h2 fun l hl ↦ (h3 l hl).2⟩

/-- Climb a ladder. `st i` is the number of letters before the step `i`. -/
theorem climb (h : Ladder S E ρ0 n0 ρ n) {b : ℕ} (hb : b ≤ n0) (hT : S.RelBound b) {nt : ℕ}
    (hC : ∀ t < nt, (T t).Contr ρ0 ∧ (T t).ok n0 = true) (s : ℕ → Step) (st : ℕ → ℕ) (h0 : st 0 = n) :
    ∀ N : ℕ, (∀ i < N, (s i).okAt S E T nt (st i) (st (i + 1)) = true) →
      ∃ ρ' : ℕ → B.A, Ladder S E ρ0 n0 ρ' (st N)
  | 0, _ => ⟨ρ, h0 ▸ h⟩
  | N + 1, hs => by
    obtain ⟨ρ', h'⟩ := climb h hb hT hC s st h0 N fun i hi ↦ hs i (Nat.lt_succ_of_lt hi)
    have h1 := hs N (Nat.lt_succ_self N)
    simp only [Step.okAt, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨h1, h2⟩, h3⟩ := h1
    rw [h2]
    refine h'.step hb hT (s N) (fun t ht ↦ hC t ?_) h1
    obtain ⟨m, v, X, us, e | e⟩ := ht <;> rw [e] at h3 <;> exact of_decide_eq_true h3

end Ladder

end LetterSys

end IntegralARC.Kernel
