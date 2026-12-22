module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Tactic.Abel

/-!
# Word polynomials

Integer polynomials in non-commuting coded letters, evaluated in a ring, with a verified zero
test and a verified twisted differential. Large identities between products of witnesses are
checked by computing with these codes.
-/

@[expose] public section

namespace IntegralARC.WordPoly

/-- A word in coded letters. -/
abbrev Word := List ℕ

/-- An integer combination of words. -/
abbrev Poly := List (ℤ × Word)

variable {A : Type*} [Ring A]

/-- Value of a word. -/
def evalW (ρ : ℕ → A) : Word → A
  | [] => 1
  | a :: w => ρ a * evalW ρ w

/-- Value of a polynomial. -/
def eval (ρ : ℕ → A) : Poly → A
  | [] => 0
  | (c, w) :: p => c • evalW ρ w + eval ρ p

@[simp] lemma evalW_nil (ρ : ℕ → A) : evalW ρ [] = 1 := rfl
@[simp] lemma evalW_cons (ρ : ℕ → A) (a : ℕ) (w : Word) :
    evalW ρ (a :: w) = ρ a * evalW ρ w := rfl
@[simp] lemma eval_nil (ρ : ℕ → A) : eval ρ [] = 0 := rfl
@[simp] lemma eval_cons (ρ : ℕ → A) (c : ℤ) (w : Word) (p : Poly) :
    eval ρ ((c, w) :: p) = c • evalW ρ w + eval ρ p := rfl

lemma evalW_append (ρ : ℕ → A) (u v : Word) : evalW ρ (u ++ v) = evalW ρ u * evalW ρ v := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, mul_assoc]

lemma eval_append (ρ : ℕ → A) (p q : Poly) : eval ρ (p ++ q) = eval ρ p + eval ρ q := by
  induction p with
  | nil => simp
  | cons t p ih => obtain ⟨c, w⟩ := t; simp [ih, add_assoc]

/-- Multiply every term by an integer. -/
def scale (n : ℤ) (p : Poly) : Poly := p.map fun t ↦ (n * t.1, t.2)

lemma eval_scale (ρ : ℕ → A) (n : ℤ) (p : Poly) : eval ρ (scale n p) = n • eval ρ p := by
  induction p with
  | nil => simp [scale]
  | cons t p ih =>
    obtain ⟨c, w⟩ := t
    simp only [scale, List.map_cons, eval_cons] at ih ⊢
    rw [ih, smul_add, mul_smul]

/-- Multiply every word on both sides. -/
def wrap (u v : Word) (p : Poly) : Poly := p.map fun t ↦ (t.1, u ++ (t.2 ++ v))

lemma eval_wrap (ρ : ℕ → A) (u v : Word) (p : Poly) :
    eval ρ (wrap u v p) = evalW ρ u * eval ρ p * evalW ρ v := by
  induction p with
  | nil => simp [wrap]
  | cons t p ih =>
    obtain ⟨c, w⟩ := t
    simp only [wrap, List.map_cons, eval_cons] at ih ⊢
    rw [ih, evalW_append, evalW_append, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    simp only [mul_assoc]

/-- Product of polynomials. -/
def mul (p q : Poly) : Poly := p.flatMap fun t ↦ scale t.1 (wrap t.2 [] q)

lemma eval_mul (ρ : ℕ → A) (p q : Poly) : eval ρ (mul p q) = eval ρ p * eval ρ q := by
  induction p with
  | nil => simp [mul]
  | cons t p ih =>
    obtain ⟨c, w⟩ := t
    simp only [mul, List.flatMap_cons, eval_append, eval_cons] at ih ⊢
    rw [ih, eval_scale, eval_wrap, add_mul, evalW_nil, mul_one, smul_mul_assoc]

/-! ### The zero test -/

/-- A term with a numerical key. The key is used for speed only. -/
abbrev KTerm := ℕ × ℤ × Word

/-- Value of a list of terms with keys. -/
def evalK (ρ : ℕ → A) : List KTerm → A
  | [] => 0
  | (_, c, w) :: p => c • evalW ρ w + evalK ρ p

/-- Merge one term and a continuation into a list. Equal keys are combined only when the words
agree. -/
def mergeOne (x : KTerm) (f : List KTerm → List KTerm) : List KTerm → List KTerm
  | [] => x :: f []
  | y :: b =>
    bif Nat.blt x.1 y.1 then x :: f (y :: b)
    else bif Nat.blt y.1 x.1 then y :: mergeOne x f b
    else if x.2.2 = y.2.2 then (x.1, x.2.1 + y.2.1, x.2.2) :: f b
    else x :: f (y :: b)

/-- Merge two lists of terms. -/
def merge : List KTerm → List KTerm → List KTerm
  | [], b => b
  | x :: a, b => mergeOne x (merge a) b

lemma evalK_mergeOne (ρ : ℕ → A) (x : KTerm) (f : List KTerm → List KTerm) (r : A)
    (hf : ∀ b, evalK ρ (f b) = r + evalK ρ b) (b : List KTerm) :
    evalK ρ (mergeOne x f b) = x.2.1 • evalW ρ x.2.2 + r + evalK ρ b := by
  obtain ⟨k, c, w⟩ := x
  induction b with
  | nil => simp [mergeOne, evalK, hf]
  | cons y b ih =>
    obtain ⟨k', c', w'⟩ := y
    unfold mergeOne
    cases Nat.blt k k' with
    | true => simp only [Bool.cond_true, evalK, hf]; abel
    | false =>
      cases Nat.blt k' k with
      | true => simp only [Bool.cond_true, Bool.cond_false, evalK, ih]; abel
      | false =>
        simp only [Bool.cond_false]
        split
        · next h => subst h; simp only [evalK, hf, add_smul]; abel
        · simp only [evalK, hf]; abel

lemma evalK_merge (ρ : ℕ → A) (a b : List KTerm) :
    evalK ρ (merge a b) = evalK ρ a + evalK ρ b := by
  induction a generalizing b with
  | nil => simp [merge, evalK]
  | cons x a ih => rw [merge, evalK_mergeOne ρ x (merge a) (evalK ρ a) ih]; rfl

/-- Numerical key of a word. -/
def key (w : Word) : ℕ := w.foldl (fun n a ↦ n * 4096 + (a + 1)) 0

/-- Sort the first `2 ^ n` terms and return the remaining ones. -/
def sortN : ℕ → Poly → List KTerm × Poly
  | 0, [] => ([], [])
  | 0, (c, w) :: p => ([(key w, c, w)], p)
  | _ + 1, [] => ([], [])
  | n + 1, t :: p =>
    (merge (sortN n (t :: p)).1 (sortN n (sortN n (t :: p)).2).1, (sortN n (sortN n (t :: p)).2).2)

lemma evalK_sortN (ρ : ℕ → A) (n : ℕ) (p : Poly) :
    evalK ρ (sortN n p).1 + eval ρ (sortN n p).2 = eval ρ p := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp [sortN, evalK]
    | cons t p => obtain ⟨c, w⟩ := t; simp [sortN, evalK]
  | succ n ih =>
    cases p with
    | nil => simp [sortN, evalK]
    | cons t p => rw [sortN, evalK_merge, add_assoc, ih, ih]

/-- Every coefficient vanishes. -/
def allZero : List KTerm → Bool
  | [] => true
  | (_, c, _) :: p => bif c == 0 then allZero p else false

lemma evalK_of_allZero (ρ : ℕ → A) (p : List KTerm) (h : allZero p = true) : evalK ρ p = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨k, c, w⟩ := t
    unfold allZero at h
    cases hc : c == 0 with
    | true =>
      rw [hc, Bool.cond_true] at h
      rw [evalK, ih h, eq_of_beq hc, zero_smul, add_zero]
    | false => rw [hc, Bool.cond_false] at h; exact absurd h (by simp)

/-- Decides that a polynomial with at most `2 ^ 16` terms vanishes after collecting terms. -/
def isZero (p : Poly) : Bool := (sortN 16 p).2.isEmpty && allZero (sortN 16 p).1

theorem eval_eq_zero_of_isZero (ρ : ℕ → A) (p : Poly) (h : isZero p = true) : eval ρ p = 0 := by
  rw [isZero, Bool.and_eq_true, List.isEmpty_iff] at h
  rw [← evalK_sortN ρ 16 p, h.1, evalK_of_allZero ρ _ h.2, eval_nil, add_zero]

theorem eval_eq_of_isZero (ρ : ℕ → A) (p q : Poly) (h : isZero (p ++ scale (-1) q) = true) :
    eval ρ p = eval ρ q := by
  have := eval_eq_zero_of_isZero ρ _ h
  rwa [eval_append, eval_scale, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero] at this

/-! ### The differential -/

/-- Sign of a letter, given its parity. -/
def sg (odd : Bool) : ℤ := bif odd then -1 else 1

/-- Differential of a word, from the table `D` of letter differentials and the table of
parities. -/
def dW (D : ℕ → Poly) (odd : ℕ → Bool) : Word → Poly
  | [] => []
  | a :: w => wrap [] w (D a) ++ scale (sg (odd a)) (wrap [a] [] (dW D odd w))

/-- Differential of a polynomial. -/
def dP (D : ℕ → Poly) (odd : ℕ → Bool) (p : Poly) : Poly :=
  p.flatMap fun t ↦ scale t.1 (dW D odd t.2)

/-- The letters of `w` all satisfy `P`. -/
def lettersIn (P : ℕ → Prop) (p : Poly) : Prop := ∀ t ∈ p, ∀ a ∈ t.2, P a

/-- An additive map `d` follows the tables on the letters satisfying `P`. -/
structure IsDiff (d : A →+ A) (ρ : ℕ → A) (D : ℕ → Poly) (odd : ℕ → Bool) (P : ℕ → Prop) :
    Prop where
  one : d 1 = 0
  letter : ∀ a, P a → d (ρ a) = eval ρ (D a)
  leibniz : ∀ a, P a → ∀ y, d (ρ a * y) = d (ρ a) * y + sg (odd a) • (ρ a * d y)

lemma IsDiff.evalW {d : A →+ A} {ρ : ℕ → A} {D : ℕ → Poly} {odd : ℕ → Bool} {P : ℕ → Prop}
    (h : IsDiff d ρ D odd P) (w : Word) (hw : ∀ a ∈ w, P a) :
    d (evalW ρ w) = eval ρ (dW D odd w) := by
  induction w with
  | nil => simpa [dW] using h.one
  | cons a w ih =>
    rw [evalW_cons, h.leibniz a (hw a (by simp)), h.letter a (hw a (by simp)),
      ih fun b hb ↦ hw b (by simp [hb]), dW, eval_append, eval_wrap, eval_scale, eval_wrap]
    simp

theorem IsDiff.eval {d : A →+ A} {ρ : ℕ → A} {D : ℕ → Poly} {odd : ℕ → Bool} {P : ℕ → Prop}
    (h : IsDiff d ρ D odd P) (p : Poly) (hp : lettersIn P p) :
    d (eval ρ p) = eval ρ (dP D odd p) := by
  induction p with
  | nil => simp [dP]
  | cons t p ih =>
    obtain ⟨c, w⟩ := t
    have h1 := h.evalW w (hp (c, w) (by simp))
    have h2 := ih fun t ht ↦ hp t (by simp [ht])
    simp only [dP, List.flatMap_cons, eval_append, eval_cons] at h2 ⊢
    rw [map_add, map_zsmul, h1, h2, eval_scale]

/-! ### Rewriting by two-letter relations -/

/-- Rewrite a word from the left with the relations `T a b = some q`, meaning `a * b = q`.
The first argument bounds the number of steps; leftover words are kept unchanged. -/
def reduceW (T : ℕ → ℕ → Option Poly) : ℕ → Word → Poly
  | 0, w => [(1, w)]
  | _ + 1, [] => [(1, [])]
  | _ + 1, [a] => [(1, [a])]
  | n + 1, a :: b :: w =>
    match T a b with
    | some q => q.flatMap fun t ↦ scale t.1 (reduceW T n (t.2 ++ w))
    | none => wrap [a] [] (reduceW T n (b :: w))

/-- Rewrite every word of a polynomial. -/
def reduce (T : ℕ → ℕ → Option Poly) (n : ℕ) (p : Poly) : Poly :=
  p.flatMap fun t ↦ scale t.1 (reduceW T n t.2)

lemma eval_flatMap (ρ : ℕ → A) (f : Word → Poly) (r : Word → A)
    (hf : ∀ w, eval ρ (f w) = r w) (p : Poly) (y : A) (hr : ∀ w, r w = evalW ρ w * y) :
    eval ρ (p.flatMap fun t ↦ scale t.1 (f t.2)) = eval ρ p * y := by
  induction p with
  | nil => simp
  | cons t p ih =>
    obtain ⟨c, w⟩ := t
    rw [List.flatMap_cons, eval_append, ih, eval_scale, hf, hr, eval_cons, add_mul, smul_mul_assoc]

theorem eval_reduceW (ρ : ℕ → A) (T : ℕ → ℕ → Option Poly)
    (hT : ∀ a b q, T a b = some q → ρ a * ρ b = eval ρ q) (n : ℕ) (w : Word) :
    eval ρ (reduceW T n w) = evalW ρ w := by
  induction n generalizing w with
  | zero => simp [reduceW]
  | succ n ih =>
    match w with
    | [] => simp [reduceW]
    | [a] => simp [reduceW]
    | a :: b :: w =>
      unfold reduceW
      split
      · next q h =>
        rw [eval_flatMap ρ (fun u ↦ reduceW T n (u ++ w)) (fun u ↦ evalW ρ (u ++ w))
          (fun u ↦ ih _) q (evalW ρ w) fun u ↦ evalW_append ρ u w,
          ← hT a b q h, evalW_cons, evalW_cons, mul_assoc]
      · rw [eval_wrap, ih]; simp

theorem eval_reduce (ρ : ℕ → A) (T : ℕ → ℕ → Option Poly)
    (hT : ∀ a b q, T a b = some q → ρ a * ρ b = eval ρ q) (n : ℕ) (p : Poly) :
    eval ρ (reduce T n p) = eval ρ p := by
  rw [reduce, eval_flatMap ρ (reduceW T n) (evalW ρ) (eval_reduceW ρ T hT n) p 1
    fun w ↦ (mul_one _).symm, mul_one]

/-- **Checked differential identity.** If the letters of `p` follow the tables, then
`d p = q` as soon as the rewritten difference collects to zero. -/
theorem IsDiff.eval_eq {d : A →+ A} {ρ : ℕ → A} {D : ℕ → Poly} {odd : ℕ → Bool} {P : ℕ → Prop}
    (h : IsDiff d ρ D odd P) (T : ℕ → ℕ → Option Poly)
    (hT : ∀ a b r, T a b = some r → ρ a * ρ b = WordPoly.eval ρ r) (n : ℕ) (p q : Poly)
    (hp : lettersIn P p) (hz : isZero (reduce T n (dP D odd p ++ scale (-1) q)) = true) :
    d (WordPoly.eval ρ p) = WordPoly.eval ρ q := by
  have := eval_eq_zero_of_isZero ρ _ hz
  rw [eval_reduce ρ T hT, eval_append, eval_scale, neg_one_zsmul, ← sub_eq_add_neg,
    sub_eq_zero] at this
  rw [h.eval p hp, this]

end IntegralARC.WordPoly
