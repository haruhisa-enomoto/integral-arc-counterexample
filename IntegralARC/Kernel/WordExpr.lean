/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.WordPoly
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-! # Ring expressions in coded letters

`WE` is the syntax of ring expressions in coded letters. The lemmas `WE.r_*` build, along the shape
of a term `x`, a proof that the value of `x` under a ring map is the value of such an expression.
They are applied by `Meta/Reify.lean`. -/

@[expose] public section

namespace IntegralARC.WordPoly

/-- Ring expressions in coded letters. -/
inductive WE : Type
  | zero | one
  | at (n : ℕ)
  | add (a b : WE) | sub (a b : WE) | neg (a : WE) | mul (a b : WE)
  | zs (z : ℤ) (a : WE)

namespace WE

variable {A : Type*} [Ring A]

/-- Value of an expression. -/
def den (ρ : ℕ → A) : WE → A
  | zero => 0
  | one => 1
  | .at n => ρ n
  | add a b => a.den ρ + b.den ρ
  | sub a b => a.den ρ - b.den ρ
  | neg a => -a.den ρ
  | mul a b => a.den ρ * b.den ρ
  | zs z a => z • a.den ρ

/-- The polynomial of an expression. -/
def poly : WE → Poly
  | zero => []
  | one => [(1, [])]
  | .at n => [(1, [n])]
  | add a b => a.poly ++ b.poly
  | sub a b => a.poly ++ scale (-1) b.poly
  | neg a => scale (-1) a.poly
  | mul a b => WordPoly.mul a.poly b.poly
  | zs z a => scale z a.poly

theorem den_eq (ρ : ℕ → A) (w : WE) : w.den ρ = eval ρ w.poly := by
  induction w with
  | zero => rfl
  | one => simp [den, poly]
  | «at» n => simp [den, poly]
  | add a b ha hb => rw [den, poly, eval_append, ha, hb]
  | sub a b ha hb => rw [den, poly, eval_append, eval_scale, ha, hb, neg_one_zsmul, sub_eq_add_neg]
  | neg a ha => rw [den, poly, eval_scale, ha, neg_one_zsmul]
  | mul a b ha hb => rw [den, poly, eval_mul, ha, hb]
  | zs z a ha => rw [den, poly, eval_scale, ha]

/-- The expression of a word. -/
def ofWord : Word → WE
  | [] => one
  | a :: w => mul (.at a) (ofWord w)

/-- The expression of a polynomial. -/
def ofPoly : Poly → WE
  | [] => zero
  | (c, w) :: p => add (zs c (ofWord w)) (ofPoly p)

theorem den_ofPoly (ρ : ℕ → A) (p : Poly) : (ofPoly p).den ρ = eval ρ p := by
  have hw : ∀ w, (ofWord w).den ρ = evalW ρ w := fun w ↦ by
    induction w with
    | nil => rfl
    | cons a w ih => rw [ofWord, den, ih]; rfl
  induction p with
  | nil => rfl
  | cons t p ih => obtain ⟨c, w⟩ := t; rw [ofPoly, den, den, hw, ih]; rfl

/-- What is used of a ring map. -/
structure RH {A' : Type*} [Ring A'] (φ : A' → A) : Prop where
  zero : φ 0 = 0
  add : ∀ x y, φ (x + y) = φ x + φ y
  mul : ∀ x y, φ (x * y) = φ x * φ y

namespace RH

variable {A' : Type*} [Ring A'] {φ : A' → A} (h : RH φ)

include h in
lemma neg (x : A') : φ (-x) = -φ x := by
  rw [eq_neg_iff_add_eq_zero, ← h.add, neg_add_cancel, h.zero]

include h in
lemma sub (x y : A') : φ (x - y) = φ x - φ y := by rw [sub_eq_add_neg, h.add, h.neg, sub_eq_add_neg]

include h in
lemma zsmul (z : ℤ) (x : A') : φ (z • x) = z • φ x :=
  map_zsmul (⟨⟨φ, h.zero⟩, h.add⟩ : A' →+ A) z x

lemma id : RH (fun x : A ↦ x) := ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

lemma of_map {k A' : Type*} [CommRing k] [Ring A'] [Algebra k A'] [Algebra k A] (f : A' →ₐ[k] A) :
    RH (fun x ↦ f x) := ⟨f.map_zero, f.map_add, f.map_mul⟩

end RH

variable {A' : Type*} [Ring A'] {φ : A' → A} {ρ : ℕ → A} {x y : A'} {a b : WE}

lemma r_zero (h : RH φ) : φ 0 = zero.den ρ := h.zero
lemma r_add (h : RH φ) (hx : φ x = a.den ρ) (hy : φ y = b.den ρ) : φ (x + y) = (add a b).den ρ := by
  rw [h.add, hx, hy]; rfl
lemma r_addz (h : RH φ) (hx : φ x = a.den ρ) (hy : φ y = zero.den ρ) : φ (x + y) = a.den ρ := by
  rw [h.add, hx, hy]; exact add_zero _
lemma r_zadd (h : RH φ) (hx : φ x = zero.den ρ) (hy : φ y = b.den ρ) : φ (x + y) = b.den ρ := by
  rw [h.add, hx, hy]; exact zero_add _
lemma r_sub (h : RH φ) (hx : φ x = a.den ρ) (hy : φ y = b.den ρ) : φ (x - y) = (sub a b).den ρ := by
  rw [h.sub, hx, hy]; rfl
lemma r_subz (h : RH φ) (hx : φ x = a.den ρ) (hy : φ y = zero.den ρ) : φ (x - y) = a.den ρ := by
  rw [h.sub, hx, hy]; exact sub_zero _
lemma r_zsub (h : RH φ) (hx : φ x = zero.den ρ) (hy : φ y = b.den ρ) : φ (x - y) = (neg b).den ρ := by
  rw [h.sub, hx, hy]; exact zero_sub _
lemma r_neg (h : RH φ) (hx : φ x = a.den ρ) : φ (-x) = (neg a).den ρ := by rw [h.neg, hx]; rfl
lemma r_negz (h : RH φ) (hx : φ x = zero.den ρ) : φ (-x) = zero.den ρ := by
  rw [h.neg, hx]; exact neg_zero
lemma r_mul (h : RH φ) (hx : φ x = a.den ρ) (hy : φ y = b.den ρ) : φ (x * y) = (mul a b).den ρ := by
  rw [h.mul, hx, hy]; rfl
lemma r_zmul (h : RH φ) (y : A') (hx : φ x = zero.den ρ) : φ (x * y) = zero.den ρ := by
  rw [h.mul, hx]; exact zero_mul _
lemma r_mulz (h : RH φ) (x : A') (hy : φ y = zero.den ρ) : φ (x * y) = zero.den ρ := by
  rw [h.mul, hy]; exact mul_zero _
lemma r_zs (h : RH φ) {c : ℤ} (z : ℤ) (hc : c = z) (hx : φ x = a.den ρ) : φ (c • x) = (zs z a).den ρ := by
  rw [h.zsmul, hx, hc]; rfl
lemma r_zsz (h : RH φ) (c : ℤ) (hx : φ x = zero.den ρ) : φ (c • x) = zero.den ρ := by
  rw [h.zsmul, hx]; exact smul_zero _

/-- Sum over an explicit list. -/
def lsum {ι : Type*} (f : ι → A') : List ι → A'
  | [] => 0
  | i :: l => f i + lsum f l

lemma r_sum {ι : Type*} [Fintype ι] (L : List ι) (hL : L.Nodup ∧ ∀ i, i ∈ L) (f : ι → A')
    (h : φ (lsum f L) = a.den ρ) : φ (∑ i, f i) = a.den ρ := by
  classical
  have hs : ∀ l : List ι, l.Nodup → lsum f l = ∑ i ∈ l.toFinset, f i := fun l ↦ by
    induction l with
    | nil => intro; rfl
    | cons i l ih =>
      intro hn
      rw [List.nodup_cons] at hn
      rw [lsum, ih hn.2, List.toFinset_cons, Finset.sum_insert (by simpa using hn.1)]
  rw [← h, hs L hL.1, show L.toFinset = Finset.univ from Finset.eq_univ_of_forall (by simpa using hL.2)]

omit [Ring A'] in
/-- A rewritten atom. -/
lemma r_def {y : A'} (e : x = y) (h : φ y = a.den ρ) : φ x = a.den ρ := e ▸ h

/-- The final check: two reified terms agree. -/
theorem eq_of_check {u v : A} (T : ℕ → ℕ → Option Poly)
    (hT : ∀ a b q, T a b = some q → ρ a * ρ b = eval ρ q) (n : ℕ)
    (hu : u = a.den ρ) (hv : v = b.den ρ)
    (hc : isZero (reduce T n (a.poly ++ scale (-1) b.poly)) = true) : u = v := by
  have h := eval_eq_zero_of_isZero ρ _ hc
  rw [eval_reduce ρ T hT, eval_append, eval_scale, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero] at h
  rw [hu, hv, den_eq, den_eq, h]

end WE

end IntegralARC.WordPoly
