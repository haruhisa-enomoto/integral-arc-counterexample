/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.UnionTable
public import IntegralARC.Kernel.Ladder

/-! # Ladders over a union table

Contractions over the two algebras, and explicit values of letters, are moved to the union table. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded WordPoly
open scoped BigOperators

namespace LetterSys

variable {k : Type} [CommRing k]

/-! ### Changing the records -/

section

variable {B : DifferentialGradedAlgebra.{0, 0} k} {ρ : ℕ → B.A} {n : ℕ}

/-- The records of the first `n` letters agree, up to the order of the terms. -/
def agreeZ (S S' : LetterSys) (n : ℕ) : Bool := (List.range n).all fun a ↦
  decide (S.deg a = S'.deg a) && decide (S.l a = S'.l a) && decide (S.r a = S'.r a) &&
    isZero (S'.D a ++ scale (-1) (S.D a))

/-- The test of `agreeZ` for the letters `100 * c, …, 100 * c + 99` below `n`. -/
def agreePart (S S' : LetterSys) (n c : ℕ) : Bool := (List.range 100).all fun i ↦ Nat.ble n (100 * c + i) ||
  (decide (S.deg (100 * c + i) = S'.deg (100 * c + i)) && decide (S.l (100 * c + i) = S'.l (100 * c + i)) &&
    decide (S.r (100 * c + i) = S'.r (100 * c + i)) &&
    isZero (S'.D (100 * c + i) ++ scale (-1) (S.D (100 * c + i))))

lemma agreeZ_of_parts {S S' : LetterSys} {n m : ℕ} (hm : Nat.ble n (100 * m) = true)
    (h : ∀ c, 0 ≤ c → c < m → agreePart S S' n c = true) : agreeZ S S' n = true := by
  have hm := Nat.le_of_ble_eq_true hm
  simp only [agreeZ, List.all_eq_true, List.mem_range]
  intro a ha
  have h1 := h (a / 100) (Nat.zero_le _) (by omega)
  simp only [agreePart, List.all_eq_true, List.mem_range] at h1
  have h2 := h1 (a % 100) (by omega)
  rw [Nat.div_add_mod, Bool.or_eq_true] at h2
  refine h2.resolve_left fun h3 ↦ ?_
  have := Nat.le_of_ble_eq_true h3
  omega

theorem Good.congrZ {S S' : LetterSys} (h : S.Good ρ n) (hc : agreeZ S S' n = true) (hT : S'.T = S.T) :
    S'.Good ρ n := by
  simp only [agreeZ, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha b hb q hq ↦ ?_⟩
  · rw [← (hc a ha).1.1.1]; exact h.mem a ha
  · rw [← (hc a ha).1.1.2]; exact h.left a ha
  · rw [← (hc a ha).1.2]; exact h.right a ha
  · have h1 := eval_eq_zero_of_isZero ρ _ (hc a ha).2
    rw [eval_append, eval_scale, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero] at h1
    rw [h1]; exact h.d a ha
  · rw [hT] at hq; exact h.rel a ha b hb q hq

/-- One more letter, with the records `d, l, r, p`. -/
def snoc (S : LetterSys) (n : ℕ) (d : ℤ) (l r : ℕ) (p : Poly) : LetterSys where
  deg a := if a = n then d else S.deg a
  l a := if a = n then l else S.l a
  r a := if a = n then r else S.r a
  D a := if a = n then p else S.D a
  T := S.T

/-- The letters `ρ` with the value `x` at `n`. -/
def snocV (ρ : ℕ → B.A) (n : ℕ) (x : B.A) (a : ℕ) : B.A := if a = n then x else ρ a

lemma snocV_lt {x : B.A} {a : ℕ} (h : a < n) : snocV ρ n x a = ρ a := ite_eq_right (Nat.ne_of_lt h)
lemma snocV_self {x : B.A} : snocV ρ n x n = x := ite_eq_left rfl

theorem Good.snoc {S : LetterSys} (h : S.Good ρ n) (hcl : S.Closed n) (hT : S.RelBound 0) {d : ℤ} {l r : ℕ}
    {p : Poly} (hl : l < n) (hr : r < n) (hp : below n p = true) {x : B.A} (h1 : x ∈ B.grading d)
    (h2 : ρ l * x = x) (h3 : x * ρ r = x) (h4 : B.d x = eval ρ p) :
    (S.snoc n d l r p).Good (snocV ρ n x) (n + 1) := by
  have e : ∀ a < n, snocV ρ n x a = ρ a := fun a ha ↦ snocV_lt ha
  have hcase : ∀ a < n + 1, a < n ∨ a = n := fun a ha ↦ by omega
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a _ b _ q hq ↦ ?_⟩
  · rcases hcase a ha with h0 | rfl
    · rw [e a h0, show (S.snoc n d l r p).deg a = S.deg a from ite_eq_right (Nat.ne_of_lt h0)]; exact h.mem a h0
    · rw [snocV_self, show (S.snoc a d l r p).deg a = d from ite_eq_left rfl]; exact h1
  · rcases hcase a ha with h0 | rfl
    · rw [e a h0, show (S.snoc n d l r p).l a = S.l a from ite_eq_right (Nat.ne_of_lt h0), e _ (hcl a h0).1]
      exact h.left a h0
    · rw [snocV_self, show (S.snoc a d l r p).l a = l from ite_eq_left rfl, e l hl]; exact h2
  · rcases hcase a ha with h0 | rfl
    · rw [e a h0, show (S.snoc n d l r p).r a = S.r a from ite_eq_right (Nat.ne_of_lt h0), e _ (hcl a h0).2.1]
      exact h.right a h0
    · rw [snocV_self, show (S.snoc a d l r p).r a = r from ite_eq_left rfl, e r hr]; exact h3
  · rcases hcase a ha with h0 | rfl
    · rw [e a h0, show (S.snoc n d l r p).D a = S.D a from ite_eq_right (Nat.ne_of_lt h0),
        eval_congr e _ (hcl a h0).2.2]
      exact h.d a h0
    · rw [snocV_self, show (S.snoc a d l r p).D a = p from ite_eq_left rfl, eval_congr e _ hp]; exact h4
  · exact absurd (hT a b q hq).1 (Nat.not_lt_zero _)

lemma evalW_map (ψ : ℕ → ℕ) : ∀ w : Word, evalW ρ (w.map ψ) = evalW (fun a ↦ ρ (ψ a)) w
  | [] => rfl
  | a :: w => by rw [List.map_cons, evalW_cons, evalW_cons, evalW_map ψ w]

lemma eval_map (ψ : ℕ → ℕ) : ∀ p : Poly, eval ρ (rename ψ p) = eval (fun a ↦ ρ (ψ a)) p
  | [] => rfl
  | (c, w) :: p => by
    change eval ρ ((c, w.map ψ) :: rename ψ p) = _
    rw [eval_cons, eval_cons, evalW_map, eval_map ψ p]

/-- Rename the letters of the data of a test. -/
def TestData.ren (t : TestData) (ψ : ℕ → ℕ) : TestData :=
  ⟨t.q, t.deg, fun i ↦ ψ (t.f i), fun j i ↦ rename ψ (t.δ j i)⟩

lemma TestData.Contr.ren {t : TestData} {ρ' : ℕ → B.A} (h : t.Contr ρ') {ψ : ℕ → ℕ} {n : ℕ}
    (hρ : ∀ a < n, ρ (ψ a) = ρ' a) (ht : t.ok n = true) : (t.ren ψ).Contr ρ := by
  obtain ⟨C, h1, h2, h3⟩ := h
  simp only [TestData.ok, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ⟨C, h1, fun i ↦ (h2 i).trans (hρ _ (ht i i.2).1).symm, fun j i ↦ (h3 j i).trans
    ((eval_map ψ _).trans (eval_congr hρ _ ((ht j j.2).2 i i.2))).symm⟩

/-- Values for the letters from `n` on. -/
def glue (n : ℕ) (E E' : Vals) : Vals := fun a ↦ if a < n then E a else E' (a - n)

lemma ValOK.glue {E E' : Vals} (h : ValOK ρ n E) : ValOK ρ n (glue n E E') := fun a ha q hq ↦
  h a ha q ((ite_eq_left ha).symm.trans hq)

end

/-! ### Over a union -/

namespace UData

variable {A C : DifferentialGradedAlgebra.{0, 0} k}
  {ι : Type} [Fintype ι] [DecidableEq ι] {T : TwistCol.Data A ι} {σ : C.Hom (TwistEnd.dga T)}
  {u : UData} {SA SC : LetterSys} {ρA : ℕ → A.A} {ρC : ℕ → C.A} {E : Fin u.nc ≃ ι}

lemma below_cells {r : SRow} (h : u.rowOK r = true) : below u.n0 (SRow.cells u.n1 r) = true := by
  simp only [rowOK, SRow.bd, below, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  simp only [below, SRow.cells, mul, scale, wrap, List.all_eq_true, List.mem_flatMap, List.mem_map,
    decide_eq_true_eq]
  rintro x ⟨t, ht, y, hy, z, ⟨w, hw, rfl⟩, rfl⟩ a ha
  simp only [List.mem_singleton] at hw
  subst hw
  simp only [List.mem_append, List.mem_singleton, List.append_nil] at ha
  rcases ha with ha | ha
  · have := (h.2 t ht).1 y hy a ha
    unfold n0; omega
  · subst ha
    have := h.1 t ht
    unfold n0 n1; omega

lemma relBound {m : ℕ} (hc : u.ok SA SC m = true) : (u.sys SA SC).RelBound u.n0 := fun a b q hq ↦ by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, cM⟩, cact⟩ := hc
  change (if _ then _ else _) = _ at hq
  split_ifs at hq with hab
  obtain ⟨h1, h2, h3, h4⟩ := hab
  refine ⟨h2, by unfold n0; unfold n1 at h4; omega, ?_⟩
  have h5 := cact (b - u.nA) (by unfold n1 at h4; omega)
  cases hk : u.act (b - u.nA) with
  | zero => rw [hk] at hq; cases hq
  | succ k =>
    rw [hk] at hq h5
    obtain rfl := Option.some.inj hq
    exact below_cells (cM k (by omega) _ (by unfold n0 n1 at *; omega))

/-- Explicit values in the union. -/
def vals (u : UData) (EA EC : Vals) : Vals := fun a ↦
  if a < u.nA then EA a else if a < u.n1 then (EC (a - u.nA)).map u.toC else none

/-- No value has an empty word. -/
def valsB (n : ℕ) (E : Vals) : Bool := (List.range n).all fun a ↦ match E a with
  | none => true
  | some q => noNil q

lemma valOK {EA EC : Vals} (hA : ValOK ρA u.nA EA) (hC : ValOK ρC u.nC EC) (cA : valsB u.nA EA = true)
    (cC : valsB u.nC EC = true) : ValOK (u.rho T σ ρA ρC E) u.n0 (u.vals EA EC) := fun a ha q hq ↦ by
  unfold vals at hq
  have nn : ∀ {n : ℕ} {E' : Vals}, valsB n E' = true → ∀ a < n, ∀ q, E' a = some q → noNil q = true :=
    fun h a ha q hq ↦ by
      have := List.all_eq_true.mp h a (List.mem_range.mpr ha)
      rw [hq] at this; exact this
  split_ifs at hq with h1 h2
  · obtain ⟨b1, b2⟩ := hA a h1 q hq
    exact ⟨below_mono (by unfold n0; omega) b1, by rw [rho_A h1, b2, eval_A q b1 (nn cA a h1 q hq)]⟩
  · have h3 : a - u.nA < u.nC := by unfold n1 at h2; omega
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨b1, b2⟩ := hC _ h3 p hp
    refine ⟨?_, ?_⟩
    · simp only [below, toC, rename, List.all_eq_true, List.mem_map, decide_eq_true_eq] at b1 ⊢
      rintro x ⟨t, ht, rfl⟩ c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      have := b1 t ht d hd
      unfold n0; omega
    · rw [rho_C (not_lt.mp h1) h2, b2]
      exact (eval_C p b1 (nn cC _ h3 p hp)).symm

/-- Test data without empty words. -/
def testB (t : TestData) : Bool := (List.range t.q).all fun j ↦ (List.range t.q).all fun i ↦ noNil (t.δ j i)

lemma contrA {t : TestData} (h : t.Contr ρA) (h1 : t.ok u.nA = true) (h2 : testB t = true) :
    t.Contr (u.rho T σ ρA ρC E) := by
  obtain ⟨C, c1, c2, c3⟩ := h
  simp only [TestData.ok, testB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  refine ⟨C.map (PointAlg.pt T).toAddMonoidHom (fun x y ↦ map_mul (PointAlg.pt T) x y) (fun _ ↦ (nuPt T).d _)
    (fun h ↦ (nuPt T).mem h), c1, fun i ↦ ?_, fun j i ↦ ?_⟩
  · exact (congrArg (PointAlg.pt T) (c2 i)).trans (rho_A (h1 i i.2).1).symm
  · exact (congrArg (PointAlg.pt T) (c3 j i)).trans (eval_A _ ((h1 j j.2).2 i i.2) (h2 j j.2 i i.2)).symm

lemma contrC {t : TestData} (h : t.Contr ρC) (h1 : t.ok u.nC = true) (h2 : testB t = true) :
    (t.ren (u.nA + ·)).Contr (u.rho T σ ρA ρC E) := by
  obtain ⟨C', c1, c2, c3⟩ := h
  simp only [TestData.ok, testB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  refine ⟨C'.map (blkσ T σ).toAddMonoidHom (fun x y ↦ map_mul (blkσ T σ) x y) (fun _ ↦ (nuBlk T σ).d _)
    (fun h ↦ (nuBlk T σ).mem h), c1, fun i ↦ ?_, fun j i ↦ ?_⟩
  · exact (congrArg (blkσ T σ) (c2 i)).trans (rho_C' (h1 i i.2).1).symm
  · exact (congrArg (blkσ T σ) (c3 j i)).trans (eval_C _ ((h1 j j.2).2 i i.2) (h2 j j.2 i i.2)).symm

end UData

end LetterSys

end IntegralARC.Kernel
