/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TwistSolve
public import IntegralARC.ProjectiveLine.WordRow

/-!
# Tables of homogeneous elements in a DG algebra

A `LetterSys` records degrees, cuts, differentials and two-letter relations of finitely many
elements of a DG algebra as finite data. `LetterSys.Good S ρ n` says that the first `n` values of
`ρ` satisfy these records. `Good.extend_row` and `Good.extend_col` add the solution of one linear
system against a contraction; all hypotheses besides the contraction are finite checks on the data.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded WordPoly
open scoped BigOperators

/-- Finite records for a list of homogeneous elements. `l a`, `r a` are the letters of the
idempotents cutting `a`; `T` lists relations `a * b = q` among the letters below `base`. -/
structure LetterSys where
  deg : ℕ → ℤ
  l : ℕ → ℕ
  r : ℕ → ℕ
  D : ℕ → Poly
  T : ℕ → ℕ → Option Poly

namespace LetterSys

variable (S : LetterSys)

/-- Parity of a letter. -/
def odd (a : ℕ) : Bool := S.deg a % 2 != 0

/-- Degree of a word. -/
def wdeg (w : Word) : ℤ := (w.map S.deg).sum

/-- All letters of `p` are below `n`. -/
def below (n : ℕ) (p : Poly) : Bool := p.all fun t ↦ t.2.all fun a ↦ decide (a < n)

/-- `p` is homogeneous of degree `m` with cuts `lv`, `rv`, and has letters below `n`. -/
def homog (n : ℕ) (m : ℤ) (lv rv : ℕ) (p : Poly) : Bool :=
  below n p && p.all fun t ↦ decide (S.wdeg t.2 = m) &&
    (t.2.head?.map S.l == some lv) && (t.2.getLast?.map S.r == some rv)

/-- Relations used for rewriting: the cuts and the recorded relations. -/
def rel (a b : ℕ) : Option Poly :=
  if S.l b = a then some [(1, [b])] else if S.r a = b then some [(1, [a])] else S.T a b

variable {k : Type} [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} k}

/-- The first `n` values of `ρ` satisfy the records of `S`. -/
structure Good (ρ : ℕ → B.A) (n : ℕ) : Prop where
  mem : ∀ a < n, ρ a ∈ B.grading (S.deg a)
  left : ∀ a < n, ρ (S.l a) * ρ a = ρ a
  right : ∀ a < n, ρ a * ρ (S.r a) = ρ a
  d : ∀ a < n, B.d (ρ a) = eval ρ (S.D a)
  rel : ∀ a < n, ∀ b < n, ∀ q, S.T a b = some q → ρ a * ρ b = eval ρ q

lemma evalW_congr {ρ ρ' : ℕ → B.A} {n : ℕ} (h : ∀ a < n, ρ' a = ρ a) (w : Word)
    (hw : ∀ a ∈ w, a < n) : evalW ρ' w = evalW ρ w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [evalW_cons, evalW_cons, h a (hw a (by simp)), ih fun b hb ↦ hw b (by simp [hb])]

lemma eval_congr {ρ ρ' : ℕ → B.A} {n : ℕ} (h : ∀ a < n, ρ' a = ρ a) (p : Poly)
    (hp : below n p = true) : eval ρ' p = eval ρ p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨c, w⟩ := t
    simp only [below, List.all_cons, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp
    rw [eval_cons, eval_cons, evalW_congr h w hp.1, ih (by simpa [below] using hp.2)]

variable {S} {ρ : ℕ → B.A} {n : ℕ}

lemma lettersIn_of_below {p : Poly} (hp : below n p = true) : lettersIn (· < n) p := by
  simpa [below, lettersIn] using hp

lemma sg_odd (a : ℕ) : sg (S.odd a) = ((S.deg a).negOnePow : ℤ) := by
  unfold odd sg
  rcases Int.emod_two_eq_zero_or_one (S.deg a) with h | h
  · rw [h, Int.negOnePow_even _ (Int.even_iff.mpr h)]; rfl
  · rw [h, Int.negOnePow_odd _ (Int.odd_iff.mpr h)]; rfl

lemma Good.isDiff (h : S.Good ρ n) : IsDiff B.d.toAddMonoidHom ρ S.D S.odd (· < n) :=
  isDiff_of_dga B ρ S.D S.odd S.deg _ h.mem (fun a _ ↦ sg_odd a) h.d

lemma Good.evalW_mem (h : S.Good ρ n) (w : Word) (hw : ∀ a ∈ w, a < n) :
    evalW ρ w ∈ B.grading (S.wdeg w) := by
  induction w with
  | nil => exact SetLike.one_mem_graded B.grading
  | cons a w ih =>
    rw [evalW_cons]
    exact SetLike.mul_mem_graded (h.mem a (hw a (by simp))) (ih fun b hb ↦ hw b (by simp [hb]))

lemma Good.evalW_right (h : S.Good ρ n) (w : Word) (hw : ∀ a ∈ w, a < n) {rv : ℕ}
    (hr : w.getLast?.map S.r = some rv) : evalW ρ w * ρ rv = evalW ρ w := by
  induction w with
  | nil => simp at hr
  | cons a w ih =>
    cases w with
    | nil =>
      have : S.r a = rv := by simpa using hr
      subst this
      rw [evalW_cons, show evalW ρ [] = 1 from rfl, mul_one, h.right a (hw a (by simp))]
    | cons b w =>
      rw [evalW_cons, mul_assoc, ih (fun c hc ↦ hw c (by simp [hc])) (by simpa using hr)]

/-- What the homogeneity check provides. -/
lemma Good.of_homog (h : S.Good ρ n) {m : ℤ} {lv rv : ℕ} {p : Poly}
    (hp : S.homog n m lv rv p = true) :
    eval ρ p ∈ B.grading m ∧ ρ lv * eval ρ p = eval ρ p ∧ eval ρ p * ρ rv = eval ρ p := by
  induction p with
  | nil => exact ⟨Submodule.zero_mem _, mul_zero _, zero_mul _⟩
  | cons t p ih =>
    obtain ⟨c, w⟩ := t
    simp only [homog, below, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true] at hp ih
    obtain ⟨⟨hb, hb'⟩, ⟨⟨hm, hl⟩, hr⟩, hp'⟩ := hp
    obtain ⟨i1, i2, i3⟩ := ih ⟨hb', hp'⟩
    have h1 := h.evalW_mem w hb
    rw [hm] at h1
    have h2 : ρ lv * evalW ρ w = evalW ρ w := by
      cases w with
      | nil => simp at hl
      | cons a w =>
        have : S.l a = lv := by simpa using hl
        subst this
        rw [evalW_cons, ← mul_assoc, h.left a (hb a (by simp))]
    have h3 := h.evalW_right w hb hr
    rw [eval_cons]
    exact ⟨Submodule.add_mem _ (zsmul_mem h1 _) i1, by rw [mul_add, mul_smul_comm, h2, i2],
      by rw [add_mul, smul_mul_assoc, h3, i3]⟩

lemma Good.rel_spec (h : S.Good ρ n) (a b : ℕ) (ha : a < n) (hb : b < n) (q : Poly)
    (hq : S.rel a b = some q) : ρ a * ρ b = eval ρ q := by
  unfold LetterSys.rel at hq
  split_ifs at hq with h1 h2
  · obtain rfl := Option.some.inj hq
    subst h1; simpa using h.left b hb
  · obtain rfl := Option.some.inj hq
    subst h2; simpa using h.right a ha
  · exact h.rel a ha b hb q hq

/-! ### Rewriting below a bound -/

/-- The relations restricted to letters below `n`. -/
def relB (S : LetterSys) (n : ℕ) (a b : ℕ) : Option Poly :=
  if a < n ∧ b < n then S.rel a b else none

lemma Good.relB_spec (h : S.Good ρ n) (a b : ℕ) (q : Poly) (hq : S.relB n a b = some q) :
    ρ a * ρ b = eval ρ q := by
  unfold relB at hq
  split_ifs at hq with hab
  exact h.rel_spec a b hab.1 hab.2 q hq

/-- A polynomial whose normal form vanishes has value zero. -/
lemma Good.eval_zero (h : S.Good ρ n) (N : ℕ) (p : Poly)
    (hp : isZero (reduce (S.relB n) N p) = true) : eval ρ p = 0 := by
  rw [← eval_reduce ρ (S.relB n) h.relB_spec N p]
  exact eval_eq_zero_of_isZero ρ _ hp

lemma Good.eval_d (h : S.Good ρ n) {p : Poly} (hp : below n p = true) :
    B.d (eval ρ p) = eval ρ (dP S.D S.odd p) :=
  h.isDiff.eval p (lettersIn_of_below hp)

/-! ### Blocks -/

/-- Finite sum of polynomials. -/
def sumP (q : ℕ) (f : ℕ → Poly) : Poly := (List.range q).flatMap f

lemma eval_sumP (ρ : ℕ → B.A) (q : ℕ) (f : ℕ → Poly) :
    eval ρ (sumP q f) = ∑ i : Fin q, eval ρ (f i) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [sumP, List.range_succ, List.flatMap_append, eval_append, Fin.sum_univ_castSucc]
    exact congrArg₂ _ ih (by simp)

/-- Sign of an integer degree. -/
def sgz (m : ℤ) : ℤ := if m % 2 = 0 then 1 else -1

lemma sgz_eq (m : ℤ) : sgz m = (m.negOnePow : ℤ) := by
  unfold sgz
  rcases Int.emod_two_eq_zero_or_one m with h | h
  · rw [h, Int.negOnePow_even _ (Int.even_iff.mpr h)]; rfl
  · rw [h, Int.negOnePow_odd _ (Int.odd_iff.mpr h)]; rfl

/-- A linear system for `p * q` unknown elements `y j i` of degree `m - 1 + rd i - ld j`:
`∑ L j i * y i l ± d (y j l) ± ∑ y j i * R i l = X j l`. The letter of position `(j, i)` is
`c j i • y j i`. -/
structure Block where
  p : ℕ
  q : ℕ
  m : ℤ
  ld : ℕ → ℤ
  rd : ℕ → ℤ
  lc : ℕ → ℕ
  rc : ℕ → ℕ
  L : ℕ → ℕ → Poly
  R : ℕ → ℕ → Poly
  X : ℕ → ℕ → Poly
  c : ℕ → ℕ → ℤ

namespace Block

variable (K : Block) (S : LetterSys) (n : ℕ)

/-- Number of the new letter at position `(j, i)`. -/
def idx (j i : ℕ) : ℕ := n + (j * K.q + i)

/-- Left side minus right side of the closedness condition on `X`. -/
def closedP (j l : ℕ) : Poly :=
  sumP K.p (fun i ↦ mul (K.L j i) (K.X i l)) ++ scale (sgz (K.ld j)) (dP S.D S.odd (K.X j l)) ++
    scale (-sgz K.m) (sumP K.q fun i ↦ mul (K.X j i) (K.R i l))

/-- The differential of the new letter at `(j, l)`. -/
def newD (j l : ℕ) : Poly :=
  scale (K.c j l * sgz (K.ld j)) (K.X j l ++
    scale (-1) (sumP K.p fun i ↦ scale (K.c i l) (mul (K.L j i) [(1, [K.idx n i l])])) ++
    scale (-sgz K.m) (sumP K.q fun i ↦ scale (K.c j i) (mul [(1, [K.idx n j i])] (K.R i l))))

/-- Degrees, cuts and differentials at one position. -/
def shapeAt (j l : ℕ) : Bool :=
  S.homog n (K.m + K.rd l - K.ld j) (K.lc j) (K.rc l) (K.X j l) &&
  decide (K.c j l * K.c j l = 1) &&
  decide (S.deg (K.idx n j l) = K.m - 1 + K.rd l - K.ld j) &&
  decide (S.l (K.idx n j l) = K.lc j) && decide (S.r (K.idx n j l) = K.rc l) &&
  isZero (S.D (K.idx n j l) ++ scale (-1) (K.newD n j l))

/-- All finite conditions of a block except the closedness of `X`. -/
def shape : Bool :=
  ((List.range K.p).all fun j ↦ (List.range K.q).all fun l ↦ K.shapeAt S n j l) &&
  ((List.range K.p).all fun j ↦ decide (K.lc j < n) &&
    (List.range K.p).all fun i ↦ below n (K.L j i)) &&
  ((List.range K.q).all fun j ↦ decide (K.rc j < n) &&
    (List.range K.q).all fun i ↦ below n (K.R j i))

/-- All finite conditions of a block. -/
def check : Bool := K.shape S n && (List.range K.p).all fun j ↦ (List.range K.q).all fun l ↦
  isZero (reduce (S.relB n) 64 (K.closedP S j l))

end Block

/-- The recorded relations only involve letters below `b`. -/
def RelBound (S : LetterSys) (b : ℕ) : Prop :=
  ∀ x y q, S.T x y = some q → x < b ∧ y < b ∧ below b q = true

/-- The cuts and differentials of the first `n` letters only involve the first `n` letters. -/
def Closed (S : LetterSys) (n : ℕ) : Prop :=
  ∀ a < n, S.l a < n ∧ S.r a < n ∧ below n (S.D a) = true

lemma below_mono {n n' : ℕ} (h : n ≤ n') {p : Poly} (hp : below n p = true) : below n' p = true := by
  simp only [below, List.all_eq_true, decide_eq_true_eq] at hp ⊢
  exact fun t ht a ha ↦ lt_of_lt_of_le (hp t ht a ha) h

/-- **Extension by one block.** A solution of the system gives a good table with `p * q` more
letters. The new letters are the entries of the solution up to sign. -/
theorem Good.extend₀' (h : S.Good ρ n) {b : ℕ} (hb : b ≤ n) (hT : S.RelBound b) (hcl : S.Closed n)
    (K : Block) (hc : K.shape S n = true) (y : Fin K.p → Fin K.q → B.A)
    (ym : ∀ (j : Fin K.p) (i : Fin K.q), y j i ∈ B.grading (K.m - 1 + K.rd i - K.ld j))
    (yl : ∀ (j : Fin K.p) (i : Fin K.q), ρ (K.lc j) * y j i = y j i)
    (yr : ∀ (j : Fin K.p) (i : Fin K.q), y j i * ρ (K.rc i) = y j i)
    (yd : ∀ (j : Fin K.p) (l : Fin K.q), (∑ i : Fin K.p, eval ρ (K.L j i) * y i l) +
      ((K.ld j).negOnePow : ℤ) • B.d (y j l) +
      (K.m.negOnePow : ℤ) • ∑ i : Fin K.q, y j i * eval ρ (K.R i l) = eval ρ (K.X j l)) :
    ∃ ρ' : ℕ → B.A, (∀ a < n, ρ' a = ρ a) ∧ S.Good ρ' (n + K.p * K.q) ∧
      ∀ (A : Subalgebra k B.A), (∀ a < n, ρ a ∈ A) → (∀ j i, y j i ∈ A) →
        ∀ a < n + K.p * K.q, ρ' a ∈ A := by
  let Y : ℕ → ℕ → B.A := fun j i ↦
    if hj : j < K.p then if hi : i < K.q then K.c j i • y ⟨j, hj⟩ ⟨i, hi⟩ else 0 else 0
  let ρ' : ℕ → B.A := fun a ↦ if a < n then ρ a else Y ((a - n) / K.q) ((a - n) % K.q)
  have hold : ∀ a < n, ρ' a = ρ a := fun a ha ↦ ite_eq_left ha
  have hnew : ∀ (j : Fin K.p) (i : Fin K.q), ρ' (K.idx n j i) = K.c j i • y j i := fun j i ↦ by
    have hq : 0 < K.q := lt_of_le_of_lt (Nat.zero_le _) i.2
    have h1 : ¬ K.idx n j i < n := by unfold Block.idx; omega
    have h2 : K.idx n j i - n = i + K.q * j := by unfold Block.idx; rw [Nat.mul_comm]; omega
    have h3 : (i.1 + K.q * j.1) / K.q = j := by
      rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt i.2, Nat.zero_add]
    have h4 : (i.1 + K.q * j.1) % K.q = i := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
    change (if _ then _ else Y _ _) = _
    rw [ite_eq_right h1, h2, h3, h4]
    change (if hj : j.1 < K.p then if hi : i.1 < K.q then _ else 0 else 0) = _
    rw [dite_eq_left j.2, dite_eq_left i.2]
  simp only [Block.shape, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨hc1, hcL⟩, hcR⟩ := hc
  have hcase : ∀ a, n ≤ a → a < n + K.p * K.q → ∃ (j : Fin K.p) (i : Fin K.q), a = K.idx n j i :=
    fun a h1 h2 ↦ by
      have hlt : a - n < K.p * K.q := by omega
      have hq : 0 < K.q := by
        rcases Nat.eq_zero_or_pos K.q with h0 | h0
        · rw [h0, Nat.mul_zero] at hlt; omega
        · exact h0
      refine ⟨⟨(a - n) / K.q, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩,
        ⟨(a - n) % K.q, Nat.mod_lt _ hq⟩, ?_⟩
      have := Nat.div_add_mod (a - n) K.q
      unfold Block.idx
      dsimp only
      rw [Nat.mul_comm]; omega
  have hev : ∀ p : Poly, below n p = true → eval ρ' p = eval ρ p := fun p hp ↦ eval_congr hold p hp
  have hat := fun (j : Fin K.p) (l : Fin K.q) ↦ by
    have := hc1 j j.2 l l.2
    simp only [Block.shapeAt, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  refine ⟨ρ', hold, ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_, fun x hx z hz q hq ↦ ?_⟩,
    fun A h1 h2 a ha ↦ ?_⟩
  rotate_right
  · rcases lt_or_ge a n with h3 | h3
    · rw [hold a h3]; exact h1 a h3
    · obtain ⟨j, i, rfl⟩ := hcase a h3 ha
      rw [hnew]; exact zsmul_mem (h2 j i) _
  · rcases lt_or_ge a n with h1 | h1
    · rw [hold a h1]; exact h.mem a h1
    · obtain ⟨j, i, rfl⟩ := hcase a h1 ha
      obtain ⟨⟨⟨⟨⟨_, _⟩, h4⟩, _⟩, _⟩, _⟩ := hat j i
      rw [hnew, h4]; exact zsmul_mem (ym j i) _
  · rcases lt_or_ge a n with h1 | h1
    · rw [hold a h1, hold _ (hcl a h1).1]; exact h.left a h1
    · obtain ⟨j, i, rfl⟩ := hcase a h1 ha
      obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, h5⟩, _⟩, _⟩ := hat j i
      rw [hnew, h5, hold _ (hcL j j.2).1, mul_smul_comm, yl]
  · rcases lt_or_ge a n with h1 | h1
    · rw [hold a h1, hold _ (hcl a h1).2.1]; exact h.right a h1
    · obtain ⟨j, i, rfl⟩ := hcase a h1 ha
      obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h6⟩, _⟩ := hat j i
      rw [hnew, h6, hold _ (hcR i i.2).1, smul_mul_assoc, yr]
  · rcases lt_or_ge a n with h1 | h1
    · rw [hold a h1, hev _ (hcl a h1).2.2]; exact h.d a h1
    · obtain ⟨j, l, rfl⟩ := hcase a h1 ha
      obtain ⟨⟨⟨⟨⟨h0, h3⟩, _⟩, _⟩, _⟩, h7⟩ := hat j l
      have hD := eval_eq_zero_of_isZero ρ' _ h7
      rw [eval_append, eval_scale, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero] at hD
      have hX : below n (K.X j l) = true := by
        simp only [homog, Bool.and_eq_true] at h0; exact h0.1
      have hcc : ∀ (j : Fin K.p) (i : Fin K.q), K.c j i • (K.c j i • y j i) = y j i := fun j i ↦ by
        obtain ⟨⟨⟨⟨⟨_, h3⟩, _⟩, _⟩, _⟩, _⟩ := hat j i
        rw [smul_smul, h3, one_zsmul]
      have hL : eval ρ' (sumP K.p fun i ↦ scale (K.c i l) (mul (K.L j i) [(1, [K.idx n i l])])) =
          ∑ i : Fin K.p, eval ρ (K.L j i) * y i l := by
        rw [eval_sumP]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [eval_scale, eval_mul, hev _ ((hcL j j.2).2 i i.2)]
        simp only [eval_cons, evalW_cons, evalW_nil, eval_nil, one_smul, mul_one, add_zero]
        rw [hnew, ← mul_smul_comm, hcc]
      have hR : eval ρ' (sumP K.q fun i ↦ scale (K.c j i) (mul [(1, [K.idx n j i])] (K.R i l))) =
          ∑ i : Fin K.q, y j i * eval ρ (K.R i l) := by
        rw [eval_sumP]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [eval_scale, eval_mul, hev _ ((hcR i i.2).2 l l.2)]
        simp only [eval_cons, evalW_cons, evalW_nil, eval_nil, one_smul, mul_one, add_zero]
        rw [hnew, ← smul_mul_assoc, hcc]
      rw [hnew, hD, Block.newD, eval_scale, eval_append, eval_append, eval_scale, eval_scale, hL, hR,
        hev _ hX, ← yd j l, sgz_eq, sgz_eq, map_zsmul, mul_smul]
      congr 1
      have hz : ∀ u v w : B.A, u + v + w + (-1 : ℤ) • u + -(1 : ℤ) • w = v := fun u v w ↦ by
        rw [neg_smul, neg_smul, one_smul, one_smul]; abel
      rw [show (-(K.m.negOnePow : ℤ)) • (∑ i : Fin K.q, y j i * eval ρ (K.R i l)) =
        -(1 : ℤ) • ((K.m.negOnePow : ℤ) • ∑ i : Fin K.q, y j i * eval ρ (K.R i l)) by rw [smul_smul, neg_one_mul],
        hz, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]
  · obtain ⟨h1, h2, h3⟩ := hT x z q hq
    rw [hold x (by omega), hold z (by omega), hev q (below_mono hb h3)]
    exact h.rel x (by omega) z (by omega) q hq

theorem Good.extend₀ (h : S.Good ρ n) {b : ℕ} (hb : b ≤ n) (hT : S.RelBound b) (hcl : S.Closed n)
    (K : Block) (hc : K.shape S n = true) (y : Fin K.p → Fin K.q → B.A)
    (ym : ∀ (j : Fin K.p) (i : Fin K.q), y j i ∈ B.grading (K.m - 1 + K.rd i - K.ld j))
    (yl : ∀ (j : Fin K.p) (i : Fin K.q), ρ (K.lc j) * y j i = y j i)
    (yr : ∀ (j : Fin K.p) (i : Fin K.q), y j i * ρ (K.rc i) = y j i)
    (yd : ∀ (j : Fin K.p) (l : Fin K.q), (∑ i : Fin K.p, eval ρ (K.L j i) * y i l) +
      ((K.ld j).negOnePow : ℤ) • B.d (y j l) +
      (K.m.negOnePow : ℤ) • ∑ i : Fin K.q, y j i * eval ρ (K.R i l) = eval ρ (K.X j l)) :
    ∃ ρ' : ℕ → B.A, (∀ a < n, ρ' a = ρ a) ∧ S.Good ρ' (n + K.p * K.q) :=
  let ⟨ρ', h1, h2, _⟩ := h.extend₀' hb hT hcl K hc y ym yl yr yd
  ⟨ρ', h1, h2⟩

/-- A value of the closedness condition gives the equation for `X`. -/
lemma Good.closedP_eq₀ (h : S.Good ρ n) (K : Block) (hc : K.shape S n = true) (j : Fin K.p)
    (l : Fin K.q) (hz : eval ρ (K.closedP S j l) = 0) :
    (∑ i : Fin K.p, eval ρ (K.L j i) * eval ρ (K.X i l)) +
      ((K.ld j).negOnePow : ℤ) • B.d (eval ρ (K.X j l)) =
        (K.m.negOnePow : ℤ) • ∑ i : Fin K.q, eval ρ (K.X j i) * eval ρ (K.R i l) := by
  simp only [Block.shape, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have h0 := hc.1.1 j j.2 l l.2
  simp only [Block.shapeAt, Bool.and_eq_true] at h0
  obtain ⟨⟨⟨⟨⟨h0, _⟩, _⟩, _⟩, _⟩, _⟩ := h0
  have hX : below n (K.X j l) = true := by
    simp only [homog, Bool.and_eq_true] at h0; exact h0.1
  rw [Block.closedP, eval_append, eval_append, eval_sumP, eval_scale, eval_scale, eval_sumP,
    ← h.eval_d hX, sgz_eq, sgz_eq, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hz
  simpa only [eval_mul] using hz

/-- The two parts of `Block.check`. -/
lemma Good.of_check (h : S.Good ρ n) (K : Block) (hc : K.check S n = true) : K.shape S n = true ∧
    ∀ (j : Fin K.p) (l : Fin K.q), eval ρ (K.closedP S j l) = 0 := by
  simp only [Block.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  exact ⟨hc.1, fun j l ↦ h.eval_zero 64 _ (hc.2 j j.2 l l.2)⟩

/-- Solve a block whose right index set carries a contraction. -/
theorem Good.extend_row₀ (h : S.Good ρ n) {b : ℕ} (hb : b ≤ n) (hT : S.RelBound b) (hcl : S.Closed n)
    (K : Block) (hc : K.shape S n = true)
    (hz : ∀ (j : Fin K.p) (l : Fin K.q), eval ρ (K.closedP S j l) = 0) (C : TwistCol.Contr B (Fin K.q))
    (hCd : ∀ i, C.deg i = K.rd i) (hCf : ∀ i, C.f i = ρ (K.rc i))
    (hCδ : ∀ j i, C.δ j i = eval ρ (K.R j i)) :
    ∃ ρ' : ℕ → B.A, (∀ a < n, ρ' a = ρ a) ∧ S.Good ρ' (n + K.p * K.q) := by
  have hc' := hc
  simp only [Block.shape, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc'
  have hX := fun (j : Fin K.p) (l : Fin K.q) ↦ by
    have h0 := hc'.1.1 j j.2 l l.2
    simp only [Block.shapeAt, Bool.and_eq_true] at h0
    exact h.of_homog h0.1.1.1.1.1
  obtain ⟨y, hm, hr, hl, hd⟩ := C.exists_row_primitive (κ := Fin K.p) (fun j ↦ K.ld j)
    (fun j i ↦ eval ρ (K.L j i)) (n := K.m) (fun j i ↦ eval ρ (K.X j i))
    (fun j i ↦ by rw [hCd]; exact (hX j i).1) (fun j i ↦ by rw [hCf]; exact (hX j i).2.2)
    (fun j l ↦ by simp only [hCδ]; exact h.closedP_eq₀ K hc j l (hz j l))
  refine h.extend₀ hb hT hcl K hc y (fun j i ↦ by rw [← hCd]; exact hm j i)
    (fun j i ↦ hl j _ (fun i ↦ (hX j i).2.1) i) (fun j i ↦ by rw [← hCf]; exact hr j i)
    (fun j l ↦ by simpa only [hCδ] using hd j l)

lemma Good.eval_mem_subalgebra (A : Subalgebra k B.A) {p : Poly} (hp : below n p = true)
    (h : ∀ a < n, ρ a ∈ A) : eval ρ p ∈ A := by
  simp only [below, List.all_eq_true, decide_eq_true_eq] at hp
  have hw : ∀ w : Word, (∀ a ∈ w, a < n) → evalW ρ w ∈ A := fun w ↦ by
    induction w with
    | nil => intro; exact A.one_mem
    | cons a w ih =>
      intro hw
      rw [evalW_cons]
      exact A.mul_mem (h a (hw a (by simp))) (ih fun b hb ↦ hw b (by simp [hb]))
  induction p with
  | nil => exact A.zero_mem
  | cons t p ih =>
    obtain ⟨c, w⟩ := t
    rw [eval_cons]
    exact A.add_mem (zsmul_mem (hw w (hp (c, w) (by simp))) _) (ih fun t ht ↦ hp t (by simp [ht]))

/-- Solve a block whose left index set carries a contraction. -/
theorem Good.extend_col₀' (h : S.Good ρ n) {b : ℕ} (hb : b ≤ n) (hT : S.RelBound b) (hcl : S.Closed n)
    (K : Block) (hc : K.shape S n = true)
    (hz : ∀ (j : Fin K.p) (l : Fin K.q), eval ρ (K.closedP S j l) = 0) (C : TwistCol.Contr B (Fin K.p))
    (hCd : ∀ i, C.deg i = K.ld i) (hCf : ∀ i, C.f i = ρ (K.lc i))
    (hCδ : ∀ j i, C.δ j i = eval ρ (K.L j i)) :
    ∃ ρ' : ℕ → B.A, (∀ a < n, ρ' a = ρ a) ∧ S.Good ρ' (n + K.p * K.q) ∧
      ∀ (A : Subalgebra k B.A), (∀ a < n, ρ a ∈ A) → (∀ a b, C.H a b ∈ A) →
        ∀ a < n + K.p * K.q, ρ' a ∈ A := by
  have hc' := hc
  simp only [Block.shape, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc'
  have hX := fun (j : Fin K.p) (l : Fin K.q) ↦ by
    have h0 := hc'.1.1 j j.2 l l.2
    simp only [Block.shapeAt, Bool.and_eq_true] at h0
    exact h.of_homog h0.1.1.1.1.1
  obtain ⟨hm, hl, hr, hd⟩ := C.colPrim_spec (κ := Fin K.q) (fun j ↦ K.rd j)
    (fun j i ↦ eval ρ (K.R j i)) (n := K.m) (fun j i ↦ eval ρ (K.X j i))
    (fun j i ↦ by rw [hCd]; exact (hX j i).1) (fun j i ↦ by rw [hCf]; exact (hX j i).2.1)
    (fun j l ↦ by simp only [hCδ, hCd]; exact h.closedP_eq₀ K hc j l (hz j l))
  obtain ⟨ρ', h1, h2, h3⟩ := h.extend₀' hb hT hcl K hc _ (fun j i ↦ by rw [← hCd]; exact hm j i)
    (fun j i ↦ by rw [← hCf]; exact hl j i) (fun j i ↦ hr i _ (fun j ↦ (hX j i).2.2) j)
    (fun j l ↦ by simpa only [hCδ, hCd] using hd j l)
  refine ⟨ρ', h1, h2, fun A h4 h5 ↦ h3 A h4 fun j i ↦ C.colPrim_mem_subalgebra _ A h5 (fun a b ↦ ?_) j i⟩
  have h0 := hc'.1.1 a a.2 b b.2
  simp only [Block.shapeAt, homog, Bool.and_eq_true] at h0
  exact Good.eval_mem_subalgebra A h0.1.1.1.1.1.1 h4

theorem Good.extend_col₀ (h : S.Good ρ n) {b : ℕ} (hb : b ≤ n) (hT : S.RelBound b) (hcl : S.Closed n)
    (K : Block) (hc : K.shape S n = true)
    (hz : ∀ (j : Fin K.p) (l : Fin K.q), eval ρ (K.closedP S j l) = 0) (C : TwistCol.Contr B (Fin K.p))
    (hCd : ∀ i, C.deg i = K.ld i) (hCf : ∀ i, C.f i = ρ (K.lc i))
    (hCδ : ∀ j i, C.δ j i = eval ρ (K.L j i)) :
    ∃ ρ' : ℕ → B.A, (∀ a < n, ρ' a = ρ a) ∧ S.Good ρ' (n + K.p * K.q) :=
  let ⟨ρ', h1, h2, _⟩ := h.extend_col₀' hb hT hcl K hc hz C hCd hCf hCδ
  ⟨ρ', h1, h2⟩

/-- `Good.extend_col₀'` with the closedness test by rewriting. -/
theorem Good.extend_col' (h : S.Good ρ n) {b : ℕ} (hb : b ≤ n) (hT : S.RelBound b) (hcl : S.Closed n)
    (K : Block) (hc : K.check S n = true) (C : TwistCol.Contr B (Fin K.p))
    (hCd : ∀ i, C.deg i = K.ld i) (hCf : ∀ i, C.f i = ρ (K.lc i))
    (hCδ : ∀ j i, C.δ j i = eval ρ (K.L j i)) :
    ∃ ρ' : ℕ → B.A, (∀ a < n, ρ' a = ρ a) ∧ S.Good ρ' (n + K.p * K.q) ∧
      ∀ (A : Subalgebra k B.A), (∀ a < n, ρ a ∈ A) → (∀ a b, C.H a b ∈ A) →
        ∀ a < n + K.p * K.q, ρ' a ∈ A :=
  h.extend_col₀' hb hT hcl K (h.of_check K hc).1 (h.of_check K hc).2 C hCd hCf hCδ

/-- All finite conditions for a new letter `n` with the explicit value `p`. -/
def checkDef (S : LetterSys) (n N : ℕ) (p : Poly) : Bool :=
  S.homog n (S.deg n) (S.l n) (S.r n) p && decide (S.l n < n) && decide (S.r n < n) &&
    below n (S.D n) && isZero (reduce (S.relB n) N (dP S.D S.odd p ++ scale (-1) (S.D n)))

/-- Add one letter whose value is an explicit polynomial in the earlier letters. -/
theorem Good.extend_val (h : S.Good ρ n) {b : ℕ} (hb : b ≤ n) (hT : S.RelBound b)
    (hcl : S.Closed n) (p : Poly) (h1 : S.homog n (S.deg n) (S.l n) (S.r n) p = true) (h2 : S.l n < n)
    (h3 : S.r n < n) (h4 : below n (S.D n) = true) (hd : B.d (eval ρ p) = eval ρ (S.D n)) :
    ∃ ρ' : ℕ → B.A, (∀ a < n, ρ' a = ρ a) ∧ ρ' n = eval ρ p ∧ S.Good ρ' (n + 1) := by
  obtain ⟨hm, hl, hr⟩ := h.of_homog h1
  let ρ' : ℕ → B.A := fun a ↦ if a = n then eval ρ p else ρ a
  have hold : ∀ a < n, ρ' a = ρ a := fun a ha ↦ ite_eq_right (Nat.ne_of_lt ha)
  have hnew : ρ' n = eval ρ p := ite_eq_left rfl
  have hcase : ∀ a < n + 1, a < n ∨ a = n := fun a ha ↦ by omega
  refine ⟨ρ', hold, hnew, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_,
    fun x hx z hz q hq ↦ ?_⟩
  · rcases hcase a ha with h0 | rfl
    · rw [hold a h0]; exact h.mem a h0
    · rw [hnew]; exact hm
  · rcases hcase a ha with h0 | rfl
    · rw [hold a h0, hold _ (hcl a h0).1]; exact h.left a h0
    · rw [hnew, hold _ h2]; exact hl
  · rcases hcase a ha with h0 | rfl
    · rw [hold a h0, hold _ (hcl a h0).2.1]; exact h.right a h0
    · rw [hnew, hold _ h3]; exact hr
  · rcases hcase a ha with h0 | rfl
    · rw [hold a h0, eval_congr hold _ (hcl a h0).2.2]; exact h.d a h0
    · rw [hnew, eval_congr hold _ h4]; exact hd
  · obtain ⟨g1, g2, g3⟩ := hT x z q hq
    rw [hold x (by omega), hold z (by omega), eval_congr hold q (below_mono hb g3)]
    exact h.rel x (by omega) z (by omega) q hq

/-- `Good.extend_val` with the test of the differential by rewriting. -/
theorem Good.extend_def (h : S.Good ρ n) {b : ℕ} (hb : b ≤ n) (hT : S.RelBound b)
    (hcl : S.Closed n) (N : ℕ) (p : Poly) (hc : S.checkDef n N p = true) :
    ∃ ρ' : ℕ → B.A, (∀ a < n, ρ' a = ρ a) ∧ ρ' n = eval ρ p ∧ S.Good ρ' (n + 1) := by
  simp only [checkDef, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  have hp : below n p = true := by
    simp only [homog, Bool.and_eq_true] at h1; exact h1.1
  have hd := h.eval_zero N _ h5
  rw [eval_append, eval_scale, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero, ← h.eval_d hp] at hd
  exact h.extend_val hb hT hcl p h1 h2 h3 h4 hd

end LetterSys

end IntegralARC.Kernel
