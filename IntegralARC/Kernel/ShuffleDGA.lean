/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Lift.PathLift
public import IntegralARC.Lift.OrderedQuiver
public import StacksFrontier.Algebra.DifferentialGraded.TensorProductLift

/-! # Quotient-free shuffle DG algebra `(D ⊗ D₀) *_{D₀ ⊗ D₀} (D₀ ⊗ D)`

Given a quiver DG presentation `D : QuiverDGData R (n := n)` and a boolean predicate `isPin` on
arrows of the quiver such that every arrow boundary `D.boundary e` is pin-free, this file constructs
the amalgamated free-product DG algebra `(D ⊗ D₀) *_{D₀ ⊗ D₀} (D₀ ⊗ D)` directly on the free
`R`-module indexed by triples `(w, p, q)` where `w : List Bool` is a shuffle word, `p` is a path
with `w.count false` pin arrows, and `q` is a path with `w.count true` pin arrows.

Following Tau Ceti's later-factor-first multiplication convention `ofPath (p.cons e) = ofArrow e *
ofPath p`, index `0` of `w` corresponds to the outermost (leftmost) pin arrow, so multiplication
concatenates shuffle words as `w₁ ++ w₂` without reversals.

## Main definitions and results

* `pinCount`, `HasPinCount`, `IsPinFree`: pin-arrow counting and support predicates on path algebras.
* `ShuffleIdx`, `shuffleDGA`: basis index and the `DifferentialGradedAlgebra.{0, 0} R`.
* `shuffleInclL`, `shuffleInclR`: canonical DG algebra inclusions `D.algebra → shuffleDGA`.
* `shuffleInclL_comm_R`: graded commutativity whenever either factor is pin-free.
* `shuffleLiftPair`, `shuffleLiftPair_comp_inclL`, `shuffleLiftPair_comp_inclR`: universal property.
* `shuffleHom_ext`: uniqueness of DG algebra homomorphisms out of `shuffleDGA`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift
open scoped BigOperators DirectSum

set_option backward.isDefEq.respectTransparency false

/-! ## Section 1: Sign, list, and sum helpers -/

section Aux

private lemma sgn_sq (a : ℤ) : (a.negOnePow : ℤ) * (a.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

private lemma sgn_add (a b : ℤ) :
    ((a + b).negOnePow : ℤ) = (a.negOnePow : ℤ) * (b.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Units.val_mul]

private lemma sgn_add_one (a : ℤ) : ((a + 1).negOnePow : ℤ) = -(a.negOnePow : ℤ) := by
  rw [sgn_add, Int.negOnePow_one, Units.val_neg, Units.val_one, mul_neg_one]

private lemma sgn_eq_of_even_sub {a b : ℤ} (h : Even (a - b)) :
    (a.negOnePow : ℤ) = (b.negOnePow : ℤ) := by
  rcases h with ⟨k, hk⟩
  rw [show a = b + (k + k) by omega, Int.negOnePow_add, Int.negOnePow_even _ ⟨k, rfl⟩, mul_one]

private lemma sgn_smul_add_cancel {M : Type*} [AddCommGroup M] (a : ℤ) (x : M) :
    ((a + 1).negOnePow : ℤ) • x + (a.negOnePow : ℤ) • x = 0 := by
  rw [sgn_add_one, neg_smul, neg_add_cancel]

private lemma sgn_smul_add_cancel' {M : Type*} [AddCommGroup M] (a : ℤ) (x : M) :
    (a.negOnePow : ℤ) • x + ((a + 1).negOnePow : ℤ) • x = 0 := by
  rw [add_comm]; exact sgn_smul_add_cancel a x

private lemma sgn_smul_smul {M : Type*} [AddCommGroup M] (a : ℤ) (x : M) :
    (a.negOnePow : ℤ) • ((a.negOnePow : ℤ) • x) = x := by
  rw [smul_smul, sgn_sq, one_zsmul]

/-- Remove the `k`-th occurrence (0-indexed from the left) of `b` from `w`. -/
def eraseNth (b : Bool) : List Bool → ℕ → List Bool
  | [], _ => []
  | x :: xs, k =>
    if x = b then
      match k with
      | 0 => xs
      | k + 1 => x :: eraseNth b xs k
    else x :: eraseNth b xs k

@[simp] lemma eraseNth_nil (b : Bool) (k : ℕ) : eraseNth b [] k = [] := rfl

@[simp] lemma eraseNth_cons_self_zero (b : Bool) (xs : List Bool) :
    eraseNth b (b :: xs) 0 = xs := by simp [eraseNth]

@[simp] lemma eraseNth_cons_self_succ (b : Bool) (xs : List Bool) (k : ℕ) :
    eraseNth b (b :: xs) (k + 1) = b :: eraseNth b xs k := by simp [eraseNth]

lemma eraseNth_cons_ne {b x : Bool} (h : x ≠ b) (xs : List Bool) (k : ℕ) :
    eraseNth b (x :: xs) k = x :: eraseNth b xs k := by simp [eraseNth, h]

lemma count_eraseNth_self (b : Bool) : ∀ (w : List Bool) (k : ℕ),
    k < w.count b → (eraseNth b w k).count b = w.count b - 1
  | [], k, hk => by simp at hk
  | x :: xs, k, hk => by
    by_cases hxb : x = b
    · subst hxb
      cases k with
      | zero => simp [eraseNth]
      | succ k =>
        simp only [eraseNth_cons_self_succ, List.count_cons_self] at hk ⊢
        have ih := count_eraseNth_self x xs k (by omega)
        omega
    · simp only [eraseNth_cons_ne hxb, List.count_cons_of_ne hxb] at hk ⊢
      exact count_eraseNth_self b xs k hk

lemma count_eraseNth_ne {b c : Bool} (hbc : c ≠ b) : ∀ (w : List Bool) (k : ℕ),
    (eraseNth b w k).count c = w.count c
  | [], _ => rfl
  | x :: xs, k => by
    by_cases hxb : x = b
    · subst hxb
      cases k with
      | zero => simp [eraseNth, List.count_cons_of_ne hbc.symm]
      | succ k =>
        simp [eraseNth, List.count_cons_of_ne hbc.symm, count_eraseNth_ne hbc xs k]
    · simp [eraseNth_cons_ne hxb, List.count_cons, count_eraseNth_ne hbc xs k]

lemma eraseNth_append_left (b : Bool) : ∀ (w₁ w₂ : List Bool) (k : ℕ),
    k < w₁.count b → eraseNth b (w₁ ++ w₂) k = eraseNth b w₁ k ++ w₂
  | [], _, k, hk => by simp at hk
  | x :: xs, w₂, k, hk => by
    by_cases hxb : x = b
    · subst hxb
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.count_cons_self] at hk
        simp [eraseNth_append_left x xs w₂ k (by omega)]
    · simp only [List.count_cons_of_ne hxb] at hk
      simp [eraseNth_cons_ne hxb, eraseNth_append_left b xs w₂ k hk]

lemma eraseNth_append_right (b : Bool) : ∀ (w₁ w₂ : List Bool) (k : ℕ),
    eraseNth b (w₁ ++ w₂) (w₁.count b + k) = w₁ ++ eraseNth b w₂ k
  | [], _, _ => by simp
  | x :: xs, w₂, k => by
    by_cases hxb : x = b
    · subst hxb
      rw [List.cons_append, List.count_cons_self, Nat.add_right_comm,
        eraseNth_cons_self_succ, eraseNth_append_right x xs w₂ k, List.cons_append]
    · rw [List.cons_append, List.count_cons_of_ne hxb,
        eraseNth_cons_ne hxb, eraseNth_append_right b xs w₂ k, List.cons_append]

lemma eraseNth_comm_ne {b₁ b₂ : Bool} (h : b₁ ≠ b₂) : ∀ (w : List Bool) (k₁ k₂ : ℕ),
    eraseNth b₁ (eraseNth b₂ w k₂) k₁ = eraseNth b₂ (eraseNth b₁ w k₁) k₂
  | [], _, _ => rfl
  | x :: xs, k₁, k₂ => by
    by_cases h1 : x = b₁
    · subst h1
      cases k₁ with
      | zero => simp [eraseNth_cons_ne h]
      | succ k₁ => simp [eraseNth_cons_ne h, eraseNth_comm_ne h xs k₁ k₂]
    · by_cases h2 : x = b₂
      · subst h2
        cases k₂ with
        | zero => simp [eraseNth_cons_ne h1]
        | succ k₂ => simp [eraseNth_cons_ne h1, eraseNth_comm_ne h xs k₁ k₂]
      · simp [eraseNth_cons_ne h1, eraseNth_cons_ne h2, eraseNth_comm_ne h xs k₁ k₂]

lemma eraseNth_comm_same (b : Bool) : ∀ (w : List Bool) (k₁ k₂ : ℕ),
    k₁ ≤ k₂ → eraseNth b (eraseNth b w k₁) k₂ = eraseNth b (eraseNth b w (k₂ + 1)) k₁
  | [], _, _, _ => rfl
  | x :: xs, k₁, k₂, h => by
    by_cases hxb : x = b
    · subst hxb
      cases k₁ with
      | zero => simp
      | succ k₁ =>
        cases k₂ with
        | zero => omega
        | succ k₂ => simp [eraseNth_comm_same x xs k₁ k₂ (by omega)]
    · simp [eraseNth_cons_ne hxb, eraseNth_comm_same b xs k₁ k₂ h]

lemma eraseNth_replicate (b : Bool) : ∀ (m k : ℕ),
    k < m → eraseNth b (List.replicate m b) k = List.replicate (m - 1) b
  | 0, k, hk => by omega
  | m + 1, 0, _ => by rw [List.replicate_succ, eraseNth_cons_self_zero, Nat.add_sub_cancel]
  | m + 1, k + 1, hk => by
    cases m with
    | zero => omega
    | succ m =>
      simp only [List.replicate_succ, eraseNth_cons_self_succ, Nat.add_sub_cancel]
      congr 1
      exact eraseNth_replicate b (m + 1) k (by omega)

/-- Double sum of an antisymmetric lower/upper-triangular family over `range m × range (m - 1)`
vanishes. -/
private lemma sum_range_pair_zero {M : Type*} [AddCommGroup M] :
    ∀ (m : ℕ) (f : ℕ → ℕ → M),
      (∀ a b, a ≤ b → b < m - 1 → f a b + f (b + 1) a = 0) →
      ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range (m - 1), f a b = 0
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | m + 2, f, hf => by
    rw [Finset.sum_range_succ' (f := fun a ↦ ∑ b ∈ Finset.range (m + 2 - 1), f a b) (m + 1)]
    have h1 : ∑ b ∈ Finset.range (m + 2 - 1), f 0 b =
        ∑ b ∈ Finset.range (m + 1), f 0 b := rfl
    have h2 : ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 2 - 1), f (a + 1) b =
        ∑ a ∈ Finset.range (m + 1),
          ((∑ b ∈ Finset.range m, f (a + 1) (b + 1)) + f (a + 1) 0) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact Finset.sum_range_succ' (f := fun b ↦ f (a + 1) b) m
    rw [h1, h2, Finset.sum_add_distrib]
    have hih : ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - 1), f (a + 1) (b + 1) = 0 :=
      sum_range_pair_zero (m + 1) (fun a b ↦ f (a + 1) (b + 1)) fun a b hab hb ↦
        hf (a + 1) (b + 1) (by omega) (by omega)
    have hpair : ∑ a ∈ Finset.range (m + 1), f (a + 1) 0 + ∑ b ∈ Finset.range (m + 1), f 0 b = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun b hb ↦ by
        rw [add_comm]
        exact hf 0 b (Nat.zero_le _) (by simpa using hb)
    simp only [Nat.add_sub_cancel] at hih
    rw [hih, zero_add, hpair]

end Aux

/-! ## Section 2: Pin counts and support predicates -/

section PinCount

variable {n : ℕ} [Q : Quiver.{0} (Fin n)]

/-- Number of pin arrows occurring in a quiver path. -/
def pinCount (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) {i : Fin n} :
    ∀ {j : Fin n}, Quiver.Path i j → ℕ
  | _, .nil => 0
  | _, .cons p e => (if isPin e then 1 else 0) + pinCount isPin p

@[simp] lemma pinCount_nil (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (i : Fin n) :
    pinCount isPin (Quiver.Path.nil (a := i)) = 0 := rfl

@[simp] lemma pinCount_cons (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    {i j k : Fin n} (p : Quiver.Path i j) (e : Q.Hom j k) :
    pinCount isPin (p.cons e) = (if isPin e then 1 else 0) + pinCount isPin p := rfl

@[simp] lemma pinCount_toPath (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    {i j : Fin n} (e : Q.Hom i j) :
    pinCount isPin e.toPath = if isPin e then 1 else 0 := by
  simp [Quiver.Hom.toPath]

lemma pinCount_comp (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    {i j k : Fin n} (p : Quiver.Path i j) (q : Quiver.Path j k) :
    pinCount isPin (p.comp q) = pinCount isPin q + pinCount isPin p := by
  induction q with
  | nil => simp
  | cons q e ih => simp [Quiver.Path.comp_cons, ih, Nat.add_assoc]

variable {R : Type} [CommRing R]

/-- An element of `pathAlgebra R (Fin n)` is supported on paths with exactly `m` pin arrows. -/
def HasPinCount (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (m : ℕ)
    (x : pathAlgebra R (Fin n)) : Prop :=
  ∀ p ∈ ((pathAlgebraBasis R (Fin n)).repr x).support, pinCount isPin p.2.2 = m

/-- An element of `pathAlgebra R (Fin n)` is supported on pin-free paths. -/
abbrev IsPinFree (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (x : pathAlgebra R (Fin n)) : Prop :=
  HasPinCount isPin 0 x

lemma HasPinCount.zero (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (m : ℕ) :
    HasPinCount (R := R) isPin m 0 := by
  intro p hp; simp at hp

lemma HasPinCount.add {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {m : ℕ}
    {x y : pathAlgebra R (Fin n)} (hx : HasPinCount isPin m x) (hy : HasPinCount isPin m y) :
    HasPinCount isPin m (x + y) := by
  classical
  intro p hp
  rw [map_add] at hp
  rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
  · exact hx p h
  · exact hy p h

lemma HasPinCount.neg {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {m : ℕ}
    {x : pathAlgebra R (Fin n)} (hx : HasPinCount isPin m x) :
    HasPinCount isPin m (-x) := by
  intro p hp
  rw [map_neg, Finsupp.support_neg] at hp
  exact hx p hp

lemma HasPinCount.sub {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {m : ℕ}
    {x y : pathAlgebra R (Fin n)} (hx : HasPinCount isPin m x) (hy : HasPinCount isPin m y) :
    HasPinCount isPin m (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma HasPinCount.smul {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {m : ℕ}
    {x : pathAlgebra R (Fin n)} (r : R) (hx : HasPinCount isPin m x) :
    HasPinCount isPin m (r • x) := by
  intro p hp
  rw [map_smul] at hp
  exact hx p (Finsupp.support_smul hp)

lemma HasPinCount.zsmul {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {m : ℕ}
    {x : pathAlgebra R (Fin n)} (z : ℤ) (hx : HasPinCount isPin m x) :
    HasPinCount isPin m (z • x) := by
  rw [show z • x = (z : R) • x from (Int.cast_smul_eq_zsmul R z x).symm]
  exact hx.smul _

lemma HasPinCount.sum {ι : Type*} {s : Finset ι} {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool}
    {m : ℕ} {f : ι → pathAlgebra R (Fin n)} (hf : ∀ i ∈ s, HasPinCount isPin m (f i)) :
    HasPinCount isPin m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasPinCount.zero isPin m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma HasPinCount.ofPath {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {m : ℕ}
    (p : TauCeti.Quiver.TotalPath (Fin n)) (hp : pinCount isPin p.2.2 = m) :
    HasPinCount (R := R) isPin m (ofPath p) := by
  intro q hq
  have hrep : (pathAlgebraBasis R (Fin n)).repr (TauCeti.PathAlgebra.ofPath p) =
      Finsupp.single p 1 := by
    rw [← congrFun (coe_pathAlgebraBasis R (Fin n)) p]
    exact (pathAlgebraBasis R (Fin n)).repr_self p
  rw [hrep] at hq
  have := Finset.mem_singleton.mp (Finsupp.support_single_subset hq)
  rwa [this]

lemma HasPinCount.vertexIdempotent (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (i : Fin n) :
    IsPinFree (R := R) isPin (vertexIdempotent R i) := by
  rw [vertexIdempotent_eq_ofPath]
  exact HasPinCount.ofPath _ rfl

lemma HasPinCount.one (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) :
    IsPinFree (R := R) isPin (1 : pathAlgebra R (Fin n)) := by
  rw [one_def]
  exact HasPinCount.sum fun i _ ↦ HasPinCount.vertexIdempotent isPin i

lemma HasPinCount.ofArrow (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    {i j : Fin n} (e : Q.Hom i j) :
    HasPinCount (R := R) isPin (if isPin e then 1 else 0) (ofArrow e) := by
  rw [ofArrow_eq_ofPath]
  exact HasPinCount.ofPath _ (by simp)

lemma HasPinCount.ofArrow_false {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool}
    {i j : Fin n} (e : Q.Hom i j) (he : isPin e = false) :
    IsPinFree (R := R) isPin (TauCeti.PathAlgebra.ofArrow e) := by
  have h := HasPinCount.ofArrow (R := R) isPin e
  simpa [he] using h

lemma pathAlgebra_eq_sum (x : pathAlgebra R (Fin n)) :
    x = ∑ p ∈ ((pathAlgebraBasis R (Fin n)).repr x).support,
      (pathAlgebraBasis R (Fin n)).repr x p • (ofPath p : pathAlgebra R (Fin n)) := by
  conv_lhs => rw [← (pathAlgebraBasis R (Fin n)).linearCombination_repr x]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, coe_pathAlgebraBasis]

lemma HasPinCount.mul {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {m₁ m₂ : ℕ}
    {x y : pathAlgebra R (Fin n)} (hx : HasPinCount isPin m₁ x) (hy : HasPinCount isPin m₂ y) :
    HasPinCount isPin (m₁ + m₂) (x * y) := by
  rw [pathAlgebra_eq_sum x, pathAlgebra_eq_sum y, Finset.sum_mul]
  refine HasPinCount.sum fun p hp ↦ ?_
  rw [Finset.mul_sum]
  refine HasPinCount.sum fun q hq ↦ ?_
  rw [smul_mul_smul_comm]
  refine HasPinCount.smul _ ?_
  rcases p with ⟨i₁, j₁, p⟩
  rcases q with ⟨i₂, j₂, q⟩
  by_cases h : j₂ = i₁
  · subst h
    rw [ofPath_mul_ofPath_of_comp]
    exact HasPinCount.ofPath _ (by rw [pinCount_comp, hx _ hp, hy _ hq])
  · rw [ofPath_mul_ofPath_of_not_composable h]
    exact HasPinCount.zero _ _

/-- `HasPinCount` induction over the path basis. -/
private lemma hasPinCount_induction {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {m : ℕ}
    (P : pathAlgebra R (Fin n) → Prop) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (r : R) x, P x → P (r • x))
    (hpath : ∀ p : TauCeti.Quiver.TotalPath (Fin n), pinCount isPin p.2.2 = m → P (ofPath p))
    {x : pathAlgebra R (Fin n)} (hx : HasPinCount isPin m x) : P x := by
  rw [pathAlgebra_eq_sum x]
  exact Finset.sum_induction _ _ hadd h0 fun p hp ↦ hsmul _ _ (hpath p (hx p hp))

/-- Induction for elements that both have a fixed pin count and lie in a single graded piece. -/
private lemma hasPinCount_gradeBy_induction {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {m : ℕ}
    {wt : ∀ {i j : Fin n}, Q.Hom i j → ℤ} {d : ℤ}
    (P : pathAlgebra R (Fin n) → Prop) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (r : R) x, P x → P (r • x))
    (hpath : ∀ p : TauCeti.Quiver.TotalPath (Fin n),
      pinCount isPin p.2.2 = m → p.2.2.addWeight wt = d → P (ofPath p))
    {x : pathAlgebra R (Fin n)} (hx : HasPinCount isPin m x) (hd : x ∈ gradeBy R wt d) : P x := by
  rw [mem_gradeBy_iff] at hd
  rw [pathAlgebra_eq_sum x]
  exact Finset.sum_induction _ _ hadd h0 fun p hp ↦ hsmul _ _ (hpath p (hx p hp) (hd p hp))

/-- Induction preserving a left vertex endpoint `e_i * x = x` as well as pin count. -/
private lemma hasPinCount_left_idem_induction {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {m : ℕ}
    {j₀ : Fin n} (P : pathAlgebra R (Fin n) → Prop) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (r : R) x, P x → P (r • x))
    (hpath : ∀ (i : Fin n) (p : Quiver.Path i j₀), pinCount isPin p = m → P (ofPath ⟨i, j₀, p⟩))
    {x : pathAlgebra R (Fin n)} (hx : HasPinCount isPin m x)
    (hid : vertexIdempotent R j₀ * x = x) : P x := by
  rw [← hid, pathAlgebra_eq_sum x, Finset.mul_sum]
  refine Finset.sum_induction _ _ hadd h0 fun p hp ↦ ?_
  rw [mul_smul_comm]
  refine hsmul _ _ ?_
  rcases p with ⟨i, j, p⟩
  by_cases h : j₀ = j
  · subst h
    rw [vertexIdempotent_mul_ofPath]
    exact hpath i p (hx _ hp)
  · rw [vertexIdempotent_mul_ofPath_of_ne ⟨i, j, p⟩ h]
    exact h0

end PinCount

/-! ## Section 3: Splitting the path-algebra differential into `dKeep` and `dDrop` -/

section DiffSplit

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
  (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)

/-- Boundary map keeping only non-pin arrow boundaries. -/
def keepBoundary {i j : Fin n} (e : Q.Hom i j) : pathAlgebra R (Fin n) :=
  if isPin e then 0 else D.boundary e

/-- Pin-count-preserving part of `liftDerivation R D.degree D.boundary`. -/
def dKeep : pathAlgebra R (Fin n) →ₗ[R] pathAlgebra R (Fin n) :=
  liftDerivation R D.degree (keepBoundary D isPin)

/-- Drop-the-`k`-th-pin part of `liftDerivation` on a basis path. -/
def dDropPath {i : Fin n} : ∀ {j : Fin n}, Quiver.Path i j → ℕ → pathAlgebra R (Fin n)
  | _, .nil, _ => 0
  | _, .cons p e, k =>
    if isPin e then
      match k with
      | 0 => D.boundary e * ofPath ⟨_, _, p⟩
      | k + 1 => ((D.degree e).negOnePow : ℤ) • (ofArrow e * dDropPath p k)
    else
      ((D.degree e).negOnePow : ℤ) • (ofArrow e * dDropPath p k)

/-- `R`-linear map dropping the `k`-th pin arrow via `D.boundary`. -/
def dDrop (k : ℕ) : pathAlgebra R (Fin n) →ₗ[R] pathAlgebra R (Fin n) :=
  liftLinear R fun p ↦ dDropPath D isPin p.2.2 k

lemma keepBoundary_left {i j : Fin n} (e : Q.Hom i j) :
    vertexIdempotent R j * keepBoundary D isPin e = keepBoundary D isPin e := by
  dsimp only [keepBoundary]; split_ifs
  · exact mul_zero _
  · exact D.boundary_left e

lemma keepBoundary_right {i j : Fin n} (e : Q.Hom i j) :
    keepBoundary D isPin e * vertexIdempotent R i = keepBoundary D isPin e := by
  dsimp only [keepBoundary]; split_ifs
  · exact zero_mul _
  · exact D.boundary_right e

lemma keepBoundary_degree {i j : Fin n} (e : Q.Hom i j) :
    keepBoundary D isPin e ∈ gradeBy R D.degree (D.degree e + 1) := by
  dsimp only [keepBoundary]; split_ifs
  · exact zero_mem _
  · exact D.boundary_degree e

@[simp] lemma dDrop_ofPath (k : ℕ) (p : TauCeti.Quiver.TotalPath (Fin n)) :
    dDrop D isPin k (ofPath p) = dDropPath D isPin p.2.2 k :=
  liftLinear_ofPath R _ p

@[simp] lemma dDrop_vertexIdempotent (k : ℕ) (i : Fin n) :
    dDrop D isPin k (vertexIdempotent R i) = 0 := by
  rw [vertexIdempotent_eq_ofPath, dDrop_ofPath]; rfl

@[simp] lemma dDrop_one (k : ℕ) : dDrop D isPin k 1 = 0 := by
  rw [one_def, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ dDrop_vertexIdempotent D isPin k i

@[simp] lemma dKeep_vertexIdempotent (i : Fin n) :
    dKeep D isPin (vertexIdempotent R i) = 0 :=
  liftDerivation_vertexIdempotent R D.degree (keepBoundary D isPin) i

@[simp] lemma dKeep_one : dKeep D isPin 1 = 0 := by
  rw [one_def, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ dKeep_vertexIdempotent D isPin i

lemma dKeep_ofArrow {i j : Fin n} (e : Q.Hom i j) :
    dKeep D isPin (ofArrow e) = keepBoundary D isPin e :=
  liftDerivation_ofArrow R D.degree (keepBoundary D isPin) (keepBoundary_right D isPin) e

lemma dKeep_mul {m : ℤ} {x : pathAlgebra R (Fin n)} (hx : x ∈ gradeBy R D.degree m)
    (y : pathAlgebra R (Fin n)) :
    dKeep D isPin (x * y) = dKeep D isPin x * y + (m.negOnePow : ℤ) • (x * dKeep D isPin y) :=
  liftDerivation_mul R D.degree (keepBoundary D isPin) (keepBoundary_left D isPin)
    (keepBoundary_right D isPin) hx y

lemma dKeep_mem_gradeBy {m : ℤ} {x : pathAlgebra R (Fin n)} (hx : x ∈ gradeBy R D.degree m) :
    dKeep D isPin x ∈ gradeBy R D.degree (m + 1) :=
  liftDerivation_mem_gradeBy R D.degree (keepBoundary D isPin) D.degree 1
    (keepBoundary_degree D isPin) hx

private lemma ofPath_cons_eq {i j k : Fin n} (p : Quiver.Path i j) (e : Q.Hom j k) :
    (ofPath ⟨i, k, p.cons e⟩ : pathAlgebra R (Fin n)) = ofArrow e * ofPath ⟨i, j, p⟩ := by
  rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl

lemma dKeep_eq_d_of_isPinFree {x : pathAlgebra R (Fin n)} (hx : IsPinFree isPin x) :
    dKeep D isPin x = liftDerivation R D.degree D.boundary x := by
  refine hasPinCount_induction
    (fun u ↦ dKeep D isPin u = liftDerivation R D.degree D.boundary u)
    (by simp) (fun a b ha hb ↦ by simp [ha, hb])
    (fun r a ha ↦ by simp [ha]) ?_ hx
  rintro ⟨i, j, p⟩ hp
  change pinCount isPin p = 0 at hp
  induction p with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, dKeep_vertexIdempotent, liftDerivation_vertexIdempotent]
  | @cons j k p e ih =>
    have he : isPin e = false := by
      by_cases h : isPin e = true
      · simp [h] at hp
      · exact Bool.eq_false_iff.mpr h
    have hp' : pinCount isPin p = 0 := by simp [he] at hp; exact hp
    rw [ofPath_cons_eq, dKeep_mul D isPin (ofArrow_mem_gradeBy D.degree e),
      liftDerivation_mul R D.degree D.boundary D.boundary_left D.boundary_right
        (ofArrow_mem_gradeBy D.degree e),
      dKeep_ofArrow, liftDerivation_ofArrow R D.degree D.boundary D.boundary_right,
      ih hp', keepBoundary, if_neg (by simp [he]), Units.smul_def]

lemma dKeep_left_idem {i j : Fin n} (p : Quiver.Path i j) :
    vertexIdempotent R j * dKeep D isPin (ofPath ⟨i, j, p⟩) = dKeep D isPin (ofPath ⟨i, j, p⟩) := by
  have h := dKeep_mul D isPin (vertexIdempotent_mem_gradeBy_zero D.degree j) (ofPath ⟨i, j, p⟩)
  rw [vertexIdempotent_mul_ofPath, dKeep_vertexIdempotent, zero_mul, zero_add] at h
  simpa using h.symm

lemma dKeep_right_idem {i j : Fin n} (p : Quiver.Path i j) :
    dKeep D isPin (ofPath ⟨i, j, p⟩) * vertexIdempotent R i = dKeep D isPin (ofPath ⟨i, j, p⟩) := by
  have h := dKeep_mul D isPin (ofPath_mem_gradeBy D.degree ⟨i, j, p⟩) (vertexIdempotent R i)
  rw [ofPath_mul_vertexIdempotent, dKeep_vertexIdempotent, mul_zero, smul_zero, add_zero] at h
  exact h.symm

lemma dDropPath_left_idem : ∀ {i j : Fin n} (p : Quiver.Path i j) (k : ℕ),
    vertexIdempotent R j * dDropPath D isPin p k = dDropPath D isPin p k
  | _, _, .nil, _ => mul_zero _
  | _, _, .cons p e, m => by
    dsimp only [dDropPath]
    split_ifs
    · cases m with
      | zero => dsimp only; rw [← mul_assoc, D.boundary_left]
      | succ m => dsimp only; rw [mul_smul_comm, ← mul_assoc, vertexIdempotent_mul_ofArrow_self]
    · rw [mul_smul_comm, ← mul_assoc, vertexIdempotent_mul_ofArrow_self]

lemma dDropPath_right_idem : ∀ {i j : Fin n} (p : Quiver.Path i j) (k : ℕ),
    dDropPath D isPin p k * vertexIdempotent R i = dDropPath D isPin p k
  | _, _, .nil, _ => zero_mul _
  | _, _, .cons p e, m => by
    dsimp only [dDropPath]
    split_ifs
    · cases m with
      | zero => dsimp only; rw [mul_assoc, ofPath_mul_vertexIdempotent]
      | succ m => dsimp only; rw [smul_mul_assoc, mul_assoc, dDropPath_right_idem p m]
    · rw [smul_mul_assoc, mul_assoc, dDropPath_right_idem p m]

lemma dDropPath_mem_gradeBy : ∀ {i j : Fin n} (p : Quiver.Path i j) (k : ℕ),
    dDropPath D isPin p k ∈ gradeBy R D.degree (p.addWeight D.degree + 1)
  | _, _, .nil, _ => zero_mem _
  | _, _, .cons p e, k => by
    dsimp only [dDropPath]
    rw [Quiver.Path.addWeight_cons]
    split_ifs
    · cases k with
      | zero =>
        rw [show p.addWeight D.degree + D.degree e + 1 = (D.degree e + 1) + p.addWeight D.degree by ring]
        exact SetLike.mul_mem_graded (D.boundary_degree e) (ofPath_mem_gradeBy D.degree ⟨_, _, p⟩)
      | succ k =>
        rw [show p.addWeight D.degree + D.degree e + 1 = D.degree e + (p.addWeight D.degree + 1) by ring]
        exact zsmul_mem (SetLike.mul_mem_graded (ofArrow_mem_gradeBy D.degree e)
          (dDropPath_mem_gradeBy p k)) _
    · rw [show p.addWeight D.degree + D.degree e + 1 = D.degree e + (p.addWeight D.degree + 1) by ring]
      exact zsmul_mem (SetLike.mul_mem_graded (ofArrow_mem_gradeBy D.degree e)
        (dDropPath_mem_gradeBy p k)) _

lemma dDrop_mem_gradeBy {m : ℤ} {x : pathAlgebra R (Fin n)} (hx : x ∈ gradeBy R D.degree m)
    (k : ℕ) : dDrop D isPin k x ∈ gradeBy R D.degree (m + 1) := by
  rw [gradeBy_eq_span_image_basis] at hx
  refine Submodule.span_induction
    (p := fun u _ ↦ dDrop D isPin k u ∈ gradeBy R D.degree (m + 1))
    ?_ (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
  rintro _ ⟨⟨i, j, p⟩, hp, rfl⟩
  rw [coe_pathAlgebraBasis, dDrop_ofPath]
  change p.addWeight D.degree = m at hp
  rw [← hp]
  exact dDropPath_mem_gradeBy D isPin p k

lemma dDropPath_eq_zero_of_le : ∀ {i j : Fin n} (p : Quiver.Path i j) (k : ℕ),
    pinCount isPin p ≤ k → dDropPath D isPin p k = 0
  | _, _, .nil, _, _ => rfl
  | _, _, .cons p e, k, hk => by
    simp only [pinCount_cons] at hk
    dsimp only [dDropPath]
    split_ifs with he
    · cases k with
      | zero => simp [he] at hk
      | succ k =>
        dsimp only
        rw [if_pos he] at hk
        rw [dDropPath_eq_zero_of_le p k (by omega), mul_zero, smul_zero]
    · rw [if_neg he, Nat.zero_add] at hk
      rw [dDropPath_eq_zero_of_le p k hk, mul_zero, smul_zero]

lemma dDropPath_comp_left : ∀ {i₁ j₁ i₂ : Fin n} (p₁ : Quiver.Path i₁ j₁) (p₂ : Quiver.Path i₂ i₁)
    (k : ℕ), k < pinCount isPin p₁ →
    dDropPath D isPin (p₂.comp p₁) k = dDropPath D isPin p₁ k * ofPath ⟨i₂, i₁, p₂⟩
  | _, _, _, .nil, _, k, hk => by simp at hk
  | _, _, _, .cons p₁ e, p₂, k, hk => by
    rw [Quiver.Path.comp_cons]
    simp only [pinCount_cons] at hk
    dsimp only [dDropPath]
    split_ifs with he
    · cases k with
      | zero => rw [mul_assoc, ofPath_mul_ofPath_of_comp]
      | succ k =>
        dsimp only
        rw [if_pos he] at hk
        rw [dDropPath_comp_left p₁ p₂ k (by omega), smul_mul_assoc, mul_assoc]
    · rw [if_neg he, Nat.zero_add] at hk
      rw [dDropPath_comp_left p₁ p₂ k hk, smul_mul_assoc, mul_assoc]

lemma dDropPath_comp_right : ∀ {i₁ j₁ i₂ : Fin n} (p₁ : Quiver.Path i₁ j₁) (p₂ : Quiver.Path i₂ i₁)
    (k : ℕ), dDropPath D isPin (p₂.comp p₁) (pinCount isPin p₁ + k) =
      ((p₁.addWeight D.degree).negOnePow : ℤ) • (ofPath ⟨i₁, j₁, p₁⟩ * dDropPath D isPin p₂ k)
  | _, _, _, .nil, p₂, k => by
    simp only [Quiver.Path.comp_nil, pinCount_nil, Nat.zero_add, Quiver.Path.addWeight_nil,
      Int.negOnePow_zero, Units.val_one, one_zsmul, ← vertexIdempotent_eq_ofPath,
      dDropPath_left_idem]
  | _, _, _, .cons p₁ e, p₂, k => by
    rw [Quiver.Path.comp_cons, Quiver.Path.addWeight_cons, pinCount_cons, ofPath_cons_eq,
      mul_assoc, sgn_add, mul_comm ((p₁.addWeight D.degree).negOnePow : ℤ), mul_smul]
    dsimp only [dDropPath]
    split_ifs with he
    · rw [show 1 + pinCount isPin p₁ + k = (pinCount isPin p₁ + k) + 1 by omega]
      dsimp only
      rw [dDropPath_comp_right p₁ p₂ k, mul_smul_comm]
    · rw [Nat.zero_add, dDropPath_comp_right p₁ p₂ k, mul_smul_comm]

lemma dDrop_mul_of_hasPinCount_left {m₁ : ℕ} {x y : pathAlgebra R (Fin n)}
    (hx : HasPinCount isPin m₁ x) (k : ℕ) (hk : k < m₁) :
    dDrop D isPin k (x * y) = dDrop D isPin k x * y := by
  have hspan (u : pathAlgebra R (Fin n)) :
      dDrop D isPin k (x * u) = dDrop D isPin k x * u := by
    refine hasPinCount_induction (fun v ↦ dDrop D isPin k (v * u) = dDrop D isPin k v * u) (by simp)
      (fun a b ha hb ↦ by simp only [add_mul, map_add, ha, hb])
      (fun r a ha ↦ by simp only [smul_mul_assoc, map_smul, ha]) ?_ hx
    rintro ⟨i₁, j₁, p₁⟩ hp₁
    rw [pathAlgebra_eq_sum u, Finset.mul_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun ⟨i₂, j₂, p₂⟩ _ ↦ ?_
    rw [mul_smul_comm, mul_smul_comm, map_smul]
    congr 1
    by_cases h : j₂ = i₁
    · subst h
      rw [ofPath_mul_ofPath_of_comp, dDrop_ofPath, dDrop_ofPath]
      exact dDropPath_comp_left D isPin p₁ p₂ k (hp₁.symm ▸ hk)
    · rw [ofPath_mul_ofPath_of_not_composable h, map_zero, dDrop_ofPath,
        ← dDropPath_right_idem D isPin p₁ k, ← vertexIdempotent_mul_ofPath p₂, mul_assoc,
        ← mul_assoc (vertexIdempotent R i₁), vertexIdempotent_mul_vertexIdempotent_of_ne (Ne.symm h),
        zero_mul, mul_zero]
  exact hspan y

lemma dDrop_mul_of_hasPinCount_right {m₁ : ℕ} {d₁ : ℤ} {x y : pathAlgebra R (Fin n)}
    (hx : HasPinCount isPin m₁ x) (hd : x ∈ gradeBy R D.degree d₁) (k : ℕ) :
    dDrop D isPin (m₁ + k) (x * y) = (d₁.negOnePow : ℤ) • (x * dDrop D isPin k y) := by
  refine hasPinCount_gradeBy_induction
    (fun u ↦ dDrop D isPin (m₁ + k) (u * y) = (d₁.negOnePow : ℤ) • (u * dDrop D isPin k y))
    (by simp)
    (fun a b ha hb ↦ by simp only [add_mul, map_add, smul_add, ha, hb])
    (fun r a ha ↦ by simp only [smul_mul_assoc, map_smul, smul_comm (d₁.negOnePow : ℤ) r, ha])
    ?_ hx hd
  rintro ⟨i₁, j₁, p₁⟩ hp₁ hd₁
  conv_lhs => rw [pathAlgebra_eq_sum y, Finset.mul_sum, map_sum]
  conv_rhs => rw [pathAlgebra_eq_sum y, map_sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ⟨i₂, j₂, p₂⟩ _ ↦ ?_
  rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, smul_comm (d₁.negOnePow : ℤ)]
  congr 1
  by_cases h : j₂ = i₁
  · subst h
    rw [ofPath_mul_ofPath_of_comp, dDrop_ofPath, dDrop_ofPath, ← hp₁, ← hd₁]
    exact dDropPath_comp_right D isPin p₁ p₂ k
  · rw [ofPath_mul_ofPath_of_not_composable h, map_zero, dDrop_ofPath,
      ← ofPath_mul_vertexIdempotent p₁, ← dDropPath_left_idem D isPin p₂ k, mul_assoc,
      ← mul_assoc (vertexIdempotent R i₁), vertexIdempotent_mul_vertexIdempotent_of_ne (Ne.symm h),
      zero_mul, mul_zero, smul_zero]

lemma dDrop_mul_left_of_isPinFree {d₁ : ℤ} {x y : pathAlgebra R (Fin n)}
    (hx : IsPinFree isPin x) (hd : x ∈ gradeBy R D.degree d₁) (k : ℕ) :
    dDrop D isPin k (x * y) = (d₁.negOnePow : ℤ) • (x * dDrop D isPin k y) := by
  simpa using dDrop_mul_of_hasPinCount_right D isPin hx hd k

lemma dDrop_of_isPinFree {x : pathAlgebra R (Fin n)} (hx : IsPinFree isPin x) (k : ℕ) :
    dDrop D isPin k x = 0 := by
  refine hasPinCount_induction (fun u ↦ dDrop D isPin k u = 0) (by simp) (fun a b ha hb ↦ by simp [ha, hb])
    (fun r a ha ↦ by simp [ha]) ?_ hx
  rintro ⟨i, j, p⟩ hp
  rw [dDrop_ofPath]
  exact dDropPath_eq_zero_of_le D isPin p k (hp ▸ Nat.zero_le k)

lemma dDrop_ofArrow_mul_pin_zero {i j : Fin n} (e : Q.Hom i j) (he : isPin e = true)
    (y : pathAlgebra R (Fin n)) :
    dDrop D isPin 0 (ofArrow e * y) = D.boundary e * y := by
  have he_pin : HasPinCount (R := R) isPin 1 (ofArrow e) := by
    have h := HasPinCount.ofArrow (R := R) isPin e; simpa [he] using h
  rw [dDrop_mul_of_hasPinCount_left D isPin he_pin 0 Nat.zero_lt_one, ofArrow_eq_ofPath,
    dDrop_ofPath]
  change dDropPath D isPin (Quiver.Path.nil.cons e) 0 * y = _
  dsimp only [dDropPath]
  rw [if_pos he, ← vertexIdempotent_eq_ofPath, D.boundary_right e]

lemma dDrop_ofArrow_mul_pin_succ {i j : Fin n} (e : Q.Hom i j) (he : isPin e = true)
    (k : ℕ) (y : pathAlgebra R (Fin n)) :
    dDrop D isPin (k + 1) (ofArrow e * y) = ((D.degree e).negOnePow : ℤ) • (ofArrow e * dDrop D isPin k y) := by
  have he_pin : HasPinCount (R := R) isPin 1 (ofArrow e) := by
    simpa [he] using HasPinCount.ofArrow (R := R) isPin e
  simpa [Nat.add_comm] using
    dDrop_mul_of_hasPinCount_right D isPin he_pin (ofArrow_mem_gradeBy D.degree e) k (y := y)

lemma dKeep_add_sum_dDrop : ∀ {i j : Fin n} (p : Quiver.Path i j),
    dKeep D isPin (ofPath ⟨i, j, p⟩) +
      ∑ k ∈ Finset.range (pinCount isPin p), dDrop D isPin k (ofPath ⟨i, j, p⟩) =
      liftDerivation R D.degree D.boundary (ofPath ⟨i, j, p⟩)
  | i, _, .nil => by
    simp [← vertexIdempotent_eq_ofPath]
  | i, k, .cons p e => by
    rw [ofPath_cons_eq, dKeep_mul D isPin (ofArrow_mem_gradeBy D.degree e),
      liftDerivation_mul R D.degree D.boundary D.boundary_left D.boundary_right
        (ofArrow_mem_gradeBy D.degree e),
      dKeep_ofArrow, liftDerivation_ofArrow R D.degree D.boundary D.boundary_right,
      pinCount_cons, ← dKeep_add_sum_dDrop p, mul_add, smul_add, Finset.mul_sum, Finset.smul_sum]
    by_cases he : isPin e = true
    · simp only [he, ↓reduceIte, keepBoundary, zero_mul, zero_add,
        Nat.add_comm 1 (pinCount isPin p), Finset.sum_range_succ']
      rw [dDrop_ofArrow_mul_pin_zero D isPin e he]
      have hs : ∑ m ∈ Finset.range (pinCount isPin p),
            dDrop D isPin (m + 1) (ofArrow e * ofPath ⟨i, _, p⟩) =
          ∑ m ∈ Finset.range (pinCount isPin p),
            ((D.degree e).negOnePow : ℤ) • (ofArrow e * dDrop D isPin m (ofPath ⟨i, _, p⟩)) :=
        Finset.sum_congr rfl fun m _ ↦ dDrop_ofArrow_mul_pin_succ D isPin e he m _
      rw [hs, Units.smul_def]; simp only [Units.smul_def]; abel
    · have hef : isPin e = false := Bool.eq_false_iff.mpr he
      simp only [hef, Bool.false_eq_true, ↓reduceIte, keepBoundary, Nat.zero_add]
      have hs : ∑ m ∈ Finset.range (pinCount isPin p), dDrop D isPin m (ofArrow e * ofPath ⟨i, _, p⟩) =
          ∑ m ∈ Finset.range (pinCount isPin p),
            ((D.degree e).negOnePow : ℤ) • (ofArrow e * dDrop D isPin m (ofPath ⟨i, _, p⟩)) :=
        Finset.sum_congr rfl fun m _ ↦
          dDrop_mul_left_of_isPinFree D isPin (HasPinCount.ofArrow_false e hef)
            (ofArrow_mem_gradeBy D.degree e) m
      rw [hs, add_assoc]; simp only [Units.smul_def]

variable (hpin_free : ∀ {i j : Fin n} (e : Q.Hom i j), IsPinFree isPin (D.boundary e))

include hpin_free in
lemma dKeep_hasPinCount {m : ℕ} {x : pathAlgebra R (Fin n)} (hx : HasPinCount isPin m x) :
    HasPinCount isPin m (dKeep D isPin x) := by
  refine hasPinCount_induction (fun u ↦ HasPinCount isPin m (dKeep D isPin u))
    (by simpa using HasPinCount.zero isPin m)
    (fun a b ha hb ↦ by rw [map_add]; exact ha.add hb)
    (fun r a ha ↦ by rw [map_smul]; exact ha.smul r) ?_ hx
  rintro ⟨i, j, p⟩ hp
  clear hx x
  revert m
  induction p with
  | nil =>
    intro m _
    rw [← vertexIdempotent_eq_ofPath, dKeep_vertexIdempotent]
    exact HasPinCount.zero (R := R) isPin m
  | @cons j k p e ih =>
    intro m hm
    rw [ofPath_cons_eq, dKeep_mul D isPin (ofArrow_mem_gradeBy D.degree e), dKeep_ofArrow]
    change pinCount isPin (p.cons e) = m at hm
    rw [pinCount_cons] at hm
    by_cases he : isPin e = true
    · rw [if_pos he] at hm
      simp only [keepBoundary, if_pos he, zero_mul, zero_add]
      have ha : HasPinCount (R := R) isPin 1 (ofArrow e) := by
        simpa [he] using HasPinCount.ofArrow (R := R) isPin e
      have h2 := ha.mul (ih rfl)
      rw [hm] at h2
      exact h2.zsmul _
    · have hef : isPin e = false := Bool.eq_false_iff.mpr he
      rw [if_neg he, Nat.zero_add] at hm
      simp only [keepBoundary, if_neg he]
      have h1 : HasPinCount (R := R) isPin (0 + m) (D.boundary e * ofPath ⟨i, j, p⟩) :=
        (hpin_free e).mul (HasPinCount.ofPath (R := R) ⟨i, j, p⟩ hm)
      have h2 : HasPinCount (R := R) isPin (0 + m) (ofArrow e * dKeep D isPin (ofPath ⟨i, j, p⟩)) :=
        (HasPinCount.ofArrow_false e hef).mul (ih hm)
      rw [Nat.zero_add] at h1 h2
      exact h1.add (h2.zsmul _)

include hpin_free in
lemma dDropPath_hasPinCount : ∀ {i j : Fin n} (p : Quiver.Path i j) (k : ℕ),
    HasPinCount isPin (pinCount isPin p - 1) (dDropPath D isPin p k)
  | _, _, .nil, _ => HasPinCount.zero _ _
  | _, _, .cons p e, k => by
    dsimp only [dDropPath]
    simp only [pinCount_cons]
    by_cases he : isPin e = true
    · simp only [he, ↓reduceIte, Nat.add_sub_cancel_left]
      cases k with
      | zero => simpa using (hpin_free e).mul (HasPinCount.ofPath (R := R) _ rfl)
      | succ k =>
        dsimp only
        by_cases hp : pinCount isPin p = 0
        · rw [dDropPath_eq_zero_of_le D isPin p k (by omega), mul_zero, smul_zero]
          exact HasPinCount.zero _ _
        · have ha : HasPinCount (R := R) isPin 1 (ofArrow e) := by
            simpa [he] using HasPinCount.ofArrow (R := R) isPin e
          have hm' : HasPinCount (R := R) isPin (1 + (pinCount isPin p - 1))
              (ofArrow e * dDropPath D isPin p k) := ha.mul (dDropPath_hasPinCount p k)
          rw [show 1 + (pinCount isPin p - 1) = pinCount isPin p by omega] at hm'
          exact hm'.zsmul _
    · have hef : isPin e = false := Bool.eq_false_iff.mpr he
      simp only [hef, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact HasPinCount.zsmul _ (by
        simpa using (HasPinCount.ofArrow_false e hef).mul (dDropPath_hasPinCount p k))

include hpin_free in
lemma dDrop_hasPinCount {m : ℕ} {x : pathAlgebra R (Fin n)} (hx : HasPinCount isPin m x)
    (k : ℕ) : HasPinCount isPin (m - 1) (dDrop D isPin k x) := by
  refine hasPinCount_induction (fun u ↦ HasPinCount isPin (m - 1) (dDrop D isPin k u))
    (by simpa using HasPinCount.zero isPin (m - 1))
    (fun a b ha hb ↦ by rw [map_add]; exact ha.add hb)
    (fun r a ha ↦ by rw [map_smul]; exact ha.smul r) ?_ hx
  rintro ⟨i, j, p⟩ hp
  rw [dDrop_ofPath, ← hp]
  exact dDropPath_hasPinCount D isPin hpin_free p k

include hpin_free in
lemma dKeep_dKeep (x : pathAlgebra R (Fin n)) : dKeep D isPin (dKeep D isPin x) = 0 :=
  liftDerivation_sq_zero R D.degree (keepBoundary D isPin) (keepBoundary_left D isPin)
    (keepBoundary_right D isPin) (keepBoundary_degree D isPin) (fun {i j} e ↦ by
      dsimp only [keepBoundary]
      split_ifs
      · exact map_zero _
      · change dKeep D isPin (D.boundary e) = 0
        rw [dKeep_eq_d_of_isPinFree D isPin (hpin_free e), D.boundary_closed e]) x

include hpin_free in
lemma dDrop_dKeep_add_dKeep_dDrop (k : ℕ) (x : pathAlgebra R (Fin n)) :
    dDrop D isPin k (dKeep D isPin x) + dKeep D isPin (dDrop D isPin k x) = 0 := by
  have hpath : ∀ {i j : Fin n} (p : Quiver.Path i j) (k : ℕ),
      dDrop D isPin k (dKeep D isPin (ofPath ⟨i, j, p⟩)) +
        dKeep D isPin (dDrop D isPin k (ofPath ⟨i, j, p⟩)) = 0 := by
    intro i j p
    induction p with
    | nil => intro k; simp [← vertexIdempotent_eq_ofPath]
    | @cons j k p e ih =>
      intro m
      rw [ofPath_cons_eq, dKeep_mul D isPin (ofArrow_mem_gradeBy D.degree e), dKeep_ofArrow]
      cases he : isPin e
      · simp only [keepBoundary, he, Bool.false_eq_true, ↓reduceIte]
        rw [map_add, map_zsmul,
          dDrop_mul_left_of_isPinFree D isPin (hpin_free e) (D.boundary_degree e),
          dDrop_mul_left_of_isPinFree D isPin (HasPinCount.ofArrow_false e he)
            (ofArrow_mem_gradeBy D.degree e),
          dDrop_mul_left_of_isPinFree D isPin (HasPinCount.ofArrow_false e he)
            (ofArrow_mem_gradeBy D.degree e),
          map_zsmul, dKeep_mul D isPin (ofArrow_mem_gradeBy D.degree e),
          dKeep_ofArrow, keepBoundary, if_neg (by simp [he]),
          smul_add, sgn_smul_smul, sgn_smul_smul]
        calc _ = (((D.degree e + 1).negOnePow : ℤ) • (D.boundary e * dDrop D isPin m (ofPath ⟨i, j, p⟩)) +
                    ((D.degree e).negOnePow : ℤ) • (D.boundary e * dDrop D isPin m (ofPath ⟨i, j, p⟩))) +
                  ofArrow e * (dDrop D isPin m (dKeep D isPin (ofPath ⟨i, j, p⟩)) +
                    dKeep D isPin (dDrop D isPin m (ofPath ⟨i, j, p⟩))) := by
              rw [mul_add]; abel
          _ = 0 := by rw [sgn_smul_add_cancel, ih m, mul_zero, add_zero]
      · simp only [keepBoundary, he, ↓reduceIte, zero_mul, zero_add]
        cases m with
        | zero =>
          rw [map_zsmul, dDrop_ofArrow_mul_pin_zero D isPin e he,
            dDrop_ofArrow_mul_pin_zero D isPin e he,
            dKeep_mul D isPin (D.boundary_degree e),
            dKeep_eq_d_of_isPinFree D isPin (hpin_free e), D.boundary_closed e,
            zero_mul, zero_add]
          exact sgn_smul_add_cancel' (D.degree e) _
        | succ m =>
          rw [map_zsmul, dDrop_ofArrow_mul_pin_succ D isPin e he, sgn_smul_smul,
            dDrop_ofArrow_mul_pin_succ D isPin e he, map_zsmul,
            dKeep_mul D isPin (ofArrow_mem_gradeBy D.degree e), dKeep_ofArrow,
            keepBoundary, if_pos he, zero_mul, zero_add, sgn_smul_smul, ← mul_add, ih m, mul_zero]
  rw [pathAlgebra_eq_sum x]
  simp only [map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
  exact Finset.sum_eq_zero fun ⟨i, j, p⟩ _ ↦ by rw [hpath p k, smul_zero]

include hpin_free in
lemma dDrop_dDrop_anti {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : pathAlgebra R (Fin n)) :
    dDrop D isPin k₂ (dDrop D isPin k₁ x) + dDrop D isPin k₁ (dDrop D isPin (k₂ + 1) x) = 0 := by
  have hpath : ∀ {i j : Fin n} (p : Quiver.Path i j) (k₁ k₂ : ℕ), k₁ ≤ k₂ →
      dDrop D isPin k₂ (dDrop D isPin k₁ (ofPath ⟨i, j, p⟩)) +
        dDrop D isPin k₁ (dDrop D isPin (k₂ + 1) (ofPath ⟨i, j, p⟩)) = 0 := by
    intro i j p
    induction p with
    | nil => intro k₁ k₂ _; simp [← vertexIdempotent_eq_ofPath]
    | @cons j k p e ih =>
      intro k₁ k₂ h
      rw [ofPath_cons_eq]
      cases he : isPin e
      · rw [dDrop_mul_left_of_isPinFree D isPin (HasPinCount.ofArrow_false e he)
              (ofArrow_mem_gradeBy D.degree e) k₁,
            dDrop_mul_left_of_isPinFree D isPin (HasPinCount.ofArrow_false e he)
              (ofArrow_mem_gradeBy D.degree e) (k₂ + 1),
            map_zsmul, map_zsmul,
            dDrop_mul_left_of_isPinFree D isPin (HasPinCount.ofArrow_false e he)
              (ofArrow_mem_gradeBy D.degree e) k₂,
            dDrop_mul_left_of_isPinFree D isPin (HasPinCount.ofArrow_false e he)
              (ofArrow_mem_gradeBy D.degree e) k₁,
            sgn_smul_smul, sgn_smul_smul, ← mul_add, ih k₁ k₂ h, mul_zero]
      · cases k₁ with
        | zero =>
          rw [dDrop_ofArrow_mul_pin_zero D isPin e he,
            dDrop_mul_left_of_isPinFree D isPin (hpin_free e) (D.boundary_degree e) k₂,
            dDrop_ofArrow_mul_pin_succ D isPin e he k₂, map_zsmul,
            dDrop_ofArrow_mul_pin_zero D isPin e he]
          exact sgn_smul_add_cancel (D.degree e) _
        | succ k₁ =>
          cases k₂ with
          | zero => omega
          | succ k₂ =>
            rw [dDrop_ofArrow_mul_pin_succ D isPin e he k₁, map_zsmul,
              dDrop_ofArrow_mul_pin_succ D isPin e he k₂, sgn_smul_smul,
              dDrop_ofArrow_mul_pin_succ D isPin e he (k₂ + 1), map_zsmul,
              dDrop_ofArrow_mul_pin_succ D isPin e he k₁, sgn_smul_smul,
              ← mul_add, ih k₁ k₂ (by omega), mul_zero]
  rw [pathAlgebra_eq_sum x]
  simp only [map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
  exact Finset.sum_eq_zero fun ⟨i, j, p⟩ _ ↦ by rw [hpath p k₁ k₂ hk, smul_zero]

end DiffSplit

/-! ## Section 4: The shuffle DG algebra `shuffleDGA` -/

section ShuffleDGA

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]

/-- Basis index of the shuffle DG algebra: a word `w : List Bool` and two paths `(p, q)` whose pin
counts match `w.count false` and `w.count true`. -/
def ShuffleIdx (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) : Type :=
  { t : List Bool × TauCeti.Quiver.TotalPath (Fin n) × TauCeti.Quiver.TotalPath (Fin n) //
    pinCount isPin t.2.1.2.2 = t.1.count false ∧ pinCount isPin t.2.2.2.2 = t.1.count true }

/-- Trivial (vertex-idempotent) shuffle basis index `([], nil i, nil j)`. -/
def shuffleNil (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (i j : Fin n) : ShuffleIdx isPin :=
  ⟨([], ⟨i, i, .nil⟩, ⟨j, j, .nil⟩), rfl, rfl⟩

/-- Cohomological degree of a shuffle basis index. -/
def shuffleDeg (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (s : ShuffleIdx isPin) : ℤ :=
  s.1.2.1.2.2.addWeight D.degree + s.1.2.2.2.2.addWeight D.degree

/-- Basis element `single s 1` in `ShuffleIdx isPin →₀ R`, embedded bilinearly from pairs of
path-algebra elements at a fixed shuffle word `w`. -/
def embedShuffle (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (w : List Bool) :
    pathAlgebra R (Fin n) →ₗ[R] pathAlgebra R (Fin n) →ₗ[R] (ShuffleIdx isPin →₀ R) :=
  liftLinear R fun p ↦
    liftLinear R fun q ↦
      if h : pinCount isPin p.2.2 = w.count false ∧ pinCount isPin q.2.2 = w.count true then
        Finsupp.single ⟨(w, p, q), h⟩ 1
      else 0

lemma embedShuffle_ofPath {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (w : List Bool)
    (p q : TauCeti.Quiver.TotalPath (Fin n))
    (h : pinCount isPin p.2.2 = w.count false ∧ pinCount isPin q.2.2 = w.count true) :
    embedShuffle (R := R) isPin w (ofPath p) (ofPath q) = Finsupp.single ⟨(w, p, q), h⟩ 1 := by
  simp [embedShuffle, liftLinear_ofPath, h]

lemma embedShuffle_single {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (s : ShuffleIdx isPin) :
    embedShuffle (R := R) isPin s.1.1 (ofPath s.1.2.1) (ofPath s.1.2.2) = Finsupp.single s 1 := by
  rcases s with ⟨⟨w, p, q⟩, h⟩
  exact embedShuffle_ofPath w p q h

lemma embedShuffle_ofPath_of_not {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (w : List Bool)
    (p q : TauCeti.Quiver.TotalPath (Fin n))
    (h : ¬ (pinCount isPin p.2.2 = w.count false ∧ pinCount isPin q.2.2 = w.count true)) :
    embedShuffle (R := R) isPin w (ofPath p) (ofPath q) = 0 := by
  simp [embedShuffle, liftLinear_ofPath, h]

variable (R) in
/-- Multiplicative identity `∑ i j, single ([], nil i, nil j) 1`. -/
def shuffleOne (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) : ShuffleIdx isPin →₀ R :=
  ∑ i : Fin n, ∑ j : Fin n, Finsupp.single (shuffleNil isPin i j) 1

lemma shuffleOne_eq_embed (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) :
    shuffleOne R isPin = embedShuffle isPin [] 1 1 := by
  simp only [shuffleOne, one_def, map_sum, LinearMap.sum_apply, vertexIdempotent_eq_ofPath]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [embedShuffle_ofPath [] _ _ ⟨rfl, rfl⟩]; rfl

/-- Product of two shuffle basis elements. -/
def shuffleMulIdx (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (s₁ s₂ : ShuffleIdx isPin) : ShuffleIdx isPin →₀ R :=
  ((s₁.1.2.2.2.2.addWeight D.degree * s₂.1.2.1.2.2.addWeight D.degree).negOnePow : ℤ) •
    embedShuffle isPin (s₁.1.1 ++ s₂.1.1)
      (ofPath s₁.1.2.1 * ofPath s₂.1.2.1) (ofPath s₁.1.2.2 * ofPath s₂.1.2.2)

/-- Bilinear multiplication on `ShuffleIdx isPin →₀ R`. -/
def shuffleMulBil (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) :
    (ShuffleIdx isPin →₀ R) →ₗ[R] (ShuffleIdx isPin →₀ R) →ₗ[R] (ShuffleIdx isPin →₀ R) :=
  (Finsupp.basisSingleOne : Module.Basis (ShuffleIdx isPin) R _).constr R fun s₁ ↦
    (Finsupp.basisSingleOne : Module.Basis (ShuffleIdx isPin) R _).constr R fun s₂ ↦
      shuffleMulIdx D isPin s₁ s₂

lemma shuffleMulBil_single (D : QuiverDGData R (n := n))
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (s₁ s₂ : ShuffleIdx isPin) :
    shuffleMulBil D isPin (Finsupp.single s₁ 1) (Finsupp.single s₂ 1) =
      shuffleMulIdx D isPin s₁ s₂ := by
  dsimp only [shuffleMulBil]
  rw [show Finsupp.single s₁ (1 : R) = Finsupp.basisSingleOne s₁ from rfl,
      show Finsupp.single s₂ (1 : R) = Finsupp.basisSingleOne s₂ from rfl,
      Module.Basis.constr_basis, Module.Basis.constr_basis]

lemma shuffleMulBil_single_r (D : QuiverDGData R (n := n))
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (s₁ s₂ : ShuffleIdx isPin) (r₁ r₂ : R) :
    shuffleMulBil D isPin (Finsupp.single s₁ r₁) (Finsupp.single s₂ r₂) =
      (r₁ * r₂) • shuffleMulIdx D isPin s₁ s₂ := by
  rw [show Finsupp.single s₁ r₁ = r₁ • Finsupp.single s₁ 1 by simp,
      show Finsupp.single s₂ r₂ = r₂ • Finsupp.single s₂ 1 by simp,
      map_smul, map_smul, LinearMap.smul_apply, shuffleMulBil_single D isPin, smul_smul, mul_comm]

lemma shuffleMulBil_embed (D : QuiverDGData R (n := n))
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    {w₁ w₂ : List Bool} {x₁ y₁ x₂ y₂ : pathAlgebra R (Fin n)} {dq₁ dp₂ : ℤ}
    (hx₁ : HasPinCount isPin (w₁.count false) x₁)
    (hy₁ : HasPinCount isPin (w₁.count true) y₁)
    (hx₂ : HasPinCount isPin (w₂.count false) x₂)
    (hy₂ : HasPinCount isPin (w₂.count true) y₂)
    (hdy₁ : y₁ ∈ gradeBy R D.degree dq₁)
    (hdp₂ : x₂ ∈ gradeBy R D.degree dp₂) :
    shuffleMulBil D isPin (embedShuffle isPin w₁ x₁ y₁) (embedShuffle isPin w₂ x₂ y₂) =
      ((dq₁ * dp₂).negOnePow : ℤ) • embedShuffle isPin (w₁ ++ w₂) (x₁ * x₂) (y₁ * y₂) := by
  refine hasPinCount_induction (fun u ↦
      shuffleMulBil D isPin (embedShuffle isPin w₁ u y₁) (embedShuffle isPin w₂ x₂ y₂) =
        ((dq₁ * dp₂).negOnePow : ℤ) • embedShuffle isPin (w₁ ++ w₂) (u * x₂) (y₁ * y₂)) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, add_mul, smul_add, ha, hb])
    (fun r a ha ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_comm _ r, ha]) ?_ hx₁
  intro p₁ hp₁
  refine hasPinCount_gradeBy_induction (fun u ↦
      shuffleMulBil D isPin (embedShuffle isPin w₁ (ofPath p₁) u) (embedShuffle isPin w₂ x₂ y₂) =
        ((dq₁ * dp₂).negOnePow : ℤ) • embedShuffle isPin (w₁ ++ w₂) (ofPath p₁ * x₂) (u * y₂))
    (by simp)
    (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, add_mul, smul_add, ha, hb])
    (fun r a ha ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_comm _ r, ha]) ?_ hy₁ hdy₁
  intro q₁ hq₁ hdq₁
  refine hasPinCount_gradeBy_induction (fun u ↦
      shuffleMulBil D isPin (embedShuffle isPin w₁ (ofPath p₁) (ofPath q₁))
        (embedShuffle isPin w₂ u y₂) =
        ((dq₁ * dp₂).negOnePow : ℤ) •
          embedShuffle isPin (w₁ ++ w₂) (ofPath p₁ * u) (ofPath q₁ * y₂)) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, mul_add, smul_add, ha, hb])
    (fun r a ha ↦ by
      simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_comm _ r, ha]) ?_ hx₂ hdp₂
  intro p₂ hp₂ hdp₂'
  refine hasPinCount_induction (fun u ↦
      shuffleMulBil D isPin (embedShuffle isPin w₁ (ofPath p₁) (ofPath q₁))
        (embedShuffle isPin w₂ (ofPath p₂) u) =
        ((dq₁ * dp₂).negOnePow : ℤ) •
          embedShuffle isPin (w₁ ++ w₂) (ofPath p₁ * ofPath p₂) (ofPath q₁ * u)) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, mul_add, smul_add, ha, hb])
    (fun r a ha ↦ by
      simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_comm _ r, ha]) ?_ hy₂
  intro q₂ hq₂
  rw [embedShuffle_ofPath w₁ p₁ q₁ ⟨hp₁, hq₁⟩, embedShuffle_ofPath w₂ p₂ q₂ ⟨hp₂, hq₂⟩,
    shuffleMulBil_single D isPin, shuffleMulIdx, hdq₁, hdp₂']

lemma shuffleMulBil_embed_single (D : QuiverDGData R (n := n))
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (w₁ w₂ : List Bool) (p₁ q₁ p₂ q₂ : TauCeti.Quiver.TotalPath (Fin n))
    (h₁ : pinCount isPin p₁.2.2 = w₁.count false ∧ pinCount isPin q₁.2.2 = w₁.count true)
    (h₂ : pinCount isPin p₂.2.2 = w₂.count false ∧ pinCount isPin q₂.2.2 = w₂.count true) :
    shuffleMulBil D isPin
        (Finsupp.single ⟨(w₁, p₁, q₁), h₁⟩ 1) (Finsupp.single ⟨(w₂, p₂, q₂), h₂⟩ 1) =
      ((q₁.2.2.addWeight D.degree * p₂.2.2.addWeight D.degree).negOnePow : ℤ) •
        embedShuffle isPin (w₁ ++ w₂) (ofPath p₁ * ofPath p₂) (ofPath q₁ * ofPath q₂) :=
  shuffleMulBil_single D isPin _ _

lemma shuffleMulBil_embed_uncond (D : QuiverDGData R (n := n))
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (w₁ w₂ : List Bool) {p₁ q₁ p₂ q₂ : TauCeti.Quiver.TotalPath (Fin n)} :
    pinCount isPin p₁.2.2 = w₁.count false → pinCount isPin q₁.2.2 = w₁.count true →
    pinCount isPin p₂.2.2 = w₂.count false → pinCount isPin q₂.2.2 = w₂.count true →
    shuffleMulBil D isPin
        (embedShuffle isPin w₁ (ofPath p₁) (ofPath q₁))
        (embedShuffle isPin w₂ (ofPath p₂) (ofPath q₂)) =
      ((q₁.2.2.addWeight D.degree * p₂.2.2.addWeight D.degree).negOnePow : ℤ) •
        embedShuffle isPin (w₁ ++ w₂) (ofPath p₁ * ofPath p₂) (ofPath q₁ * ofPath q₂) :=
  fun hp₁ hq₁ hp₂ hq₂ ↦
    shuffleMulBil_embed D isPin (HasPinCount.ofPath _ hp₁) (HasPinCount.ofPath _ hq₁)
      (HasPinCount.ofPath _ hp₂) (HasPinCount.ofPath _ hq₂)
      (ofPath_mem_gradeBy D.degree q₁) (ofPath_mem_gradeBy D.degree p₂)

lemma shuffleRing_proofs (D : QuiverDGData R (n := n))
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) :
    let m := shuffleMulBil D isPin
    let u := shuffleOne R isPin
    (∀ a b c, m (m a b) c = m a (m b c)) ∧
    (∀ a, m u a = a) ∧ (∀ a, m a u = a) ∧
    (∀ (r : R) a b, m (r • a) b = r • m a b) ∧
    (∀ (r : R) a b, m a (r • b) = r • m a b) := by
  refine ⟨?_, ?_, ?_, fun r a b ↦ by simp, fun r a b ↦ by simp⟩
  · intro a b c
    refine Finsupp.induction_linear a (by simp)
      (fun x y hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy]) (fun s₁ r₁ ↦ ?_)
    refine Finsupp.induction_linear b (by simp)
      (fun x y hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy]) (fun s₂ r₂ ↦ ?_)
    refine Finsupp.induction_linear c (by simp)
      (fun x y hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy]) (fun s₃ r₃ ↦ ?_)
    rw [show Finsupp.single s₁ r₁ = r₁ • Finsupp.single s₁ 1 by simp,
        show Finsupp.single s₂ r₂ = r₂ • Finsupp.single s₂ 1 by simp,
        show Finsupp.single s₃ r₃ = r₃ • Finsupp.single s₃ 1 by simp]
    simp only [map_smul, LinearMap.smul_apply]
    congr 1; congr 1; congr 1
    rcases s₁ with ⟨⟨w₁, p₁, q₁⟩, hp₁, hq₁⟩
    rcases s₂ with ⟨⟨w₂, p₂, q₂⟩, hp₂, hq₂⟩
    rcases s₃ with ⟨⟨w₃, p₃, q₃⟩, hp₃, hq₃⟩
    rw [shuffleMulBil_single D isPin, shuffleMulBil_single D isPin]
    dsimp only [shuffleMulIdx]
    rw [map_zsmul, LinearMap.smul_apply, map_zsmul,
      ← embedShuffle_ofPath w₁ p₁ q₁ ⟨hp₁, hq₁⟩,
      ← embedShuffle_ofPath w₃ p₃ q₃ ⟨hp₃, hq₃⟩,
      shuffleMulBil_embed D isPin
        (by rw [List.count_append]; exact (HasPinCount.ofPath _ hp₁).mul (HasPinCount.ofPath _ hp₂))
        (by rw [List.count_append]; exact (HasPinCount.ofPath _ hq₁).mul (HasPinCount.ofPath _ hq₂))
        (HasPinCount.ofPath _ hp₃) (HasPinCount.ofPath _ hq₃)
        (ofPath_mul_ofPath_mem_gradeBy q₁ q₂) (ofPath_mem_gradeBy D.degree p₃),
      shuffleMulBil_embed D isPin
        (HasPinCount.ofPath _ hp₁) (HasPinCount.ofPath _ hq₁)
        (by rw [List.count_append]; exact (HasPinCount.ofPath _ hp₂).mul (HasPinCount.ofPath _ hp₃))
        (by rw [List.count_append]; exact (HasPinCount.ofPath _ hq₂).mul (HasPinCount.ofPath _ hq₃))
        (ofPath_mem_gradeBy D.degree q₁) (ofPath_mul_ofPath_mem_gradeBy p₂ p₃)]
    rw [List.append_assoc, mul_assoc, mul_assoc, smul_smul, smul_smul]
    congr 1
    rw [← sgn_add, ← sgn_add]
    exact congrArg (fun z : ℤ ↦ (z.negOnePow : ℤ)) (by ring)
  · intro a
    refine Finsupp.induction_linear a (by simp)
      (fun x y hx hy ↦ by simp only [map_add, hx, hy]) (fun s r ↦ ?_)
    rw [show Finsupp.single s r = r • Finsupp.single s 1 by simp, map_smul]
    congr 1
    rw [shuffleOne_eq_embed, ← embedShuffle_single s,
      shuffleMulBil_embed D isPin (w₁ := []) (HasPinCount.one isPin) (HasPinCount.one isPin)
        (HasPinCount.ofPath _ s.2.1) (HasPinCount.ofPath _ s.2.2)
        (SetLike.one_mem_graded _) (ofPath_mem_gradeBy D.degree s.1.2.1)]
    simp [embedShuffle_single]
  · intro a
    refine Finsupp.induction_linear a (by simp)
      (fun x y hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy]) (fun s r ↦ ?_)
    rw [show Finsupp.single s r = r • Finsupp.single s 1 by simp, map_smul, LinearMap.smul_apply]
    congr 1
    rw [shuffleOne_eq_embed, ← embedShuffle_single s,
      shuffleMulBil_embed D isPin (w₂ := []) (HasPinCount.ofPath _ s.2.1) (HasPinCount.ofPath _ s.2.2)
        (HasPinCount.one isPin) (HasPinCount.one isPin)
        (ofPath_mem_gradeBy D.degree s.1.2.2) (SetLike.one_mem_graded _)]
    simp [embedShuffle_single]

/-- Ring structure on `ShuffleIdx isPin →₀ R` (not a global instance, since it depends on
`D.degree`). -/
@[instance_reducible]
def shuffleRing (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) :
    Ring (ShuffleIdx isPin →₀ R) :=
  { mul := fun a b ↦ shuffleMulBil D isPin a b
    one := shuffleOne R isPin
    mul_assoc := (shuffleRing_proofs D isPin).1
    one_mul := (shuffleRing_proofs D isPin).2.1
    mul_one := (shuffleRing_proofs D isPin).2.2.1
    left_distrib := fun a b c ↦ map_add (shuffleMulBil D isPin a) b c
    right_distrib := fun a b c ↦ LinearMap.map_add₂ (shuffleMulBil D isPin) a b c
    zero_mul := fun a ↦ LinearMap.map_zero₂ (shuffleMulBil D isPin) a
    mul_zero := fun a ↦ map_zero (shuffleMulBil D isPin a)
    __ := (inferInstance : AddCommGroup (ShuffleIdx isPin →₀ R)) }

/-- `R`-algebra structure on `ShuffleIdx isPin →₀ R` compatible with its `Finsupp` module
structure. -/
@[instance_reducible]
def shuffleAlgebra (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) :
    @Algebra R (ShuffleIdx isPin →₀ R) _ (shuffleRing D isPin).toSemiring :=
  letI : Ring (ShuffleIdx isPin →₀ R) := shuffleRing D isPin
  Algebra.ofModule (shuffleRing_proofs D isPin).2.2.2.1 (shuffleRing_proofs D isPin).2.2.2.2

/-- Degree-`m` submodule of `ShuffleIdx isPin →₀ R`: elements supported on indices of total degree
`m`. -/
def shuffleGrading (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (m : ℤ) : Submodule R (ShuffleIdx isPin →₀ R) where
  carrier := { f | ∀ s ∈ f.support, shuffleDeg D isPin s = m }
  add_mem' {a b} ha hb s hs := by
    classical
    rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
    · exact ha s h
    · exact hb s h
  zero_mem' s hs := by simp at hs
  smul_mem' r f hf s hs := hf s (Finsupp.support_smul hs)

lemma single_mem_shuffleGrading {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (s : ShuffleIdx isPin) (r : R) :
    Finsupp.single s r ∈ shuffleGrading D isPin (shuffleDeg D isPin s) := by
  intro t ht
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ht)]

lemma embedShuffle_mem_shuffleGrading (D : QuiverDGData R (n := n))
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (w : List Bool) {dx dy : ℤ}
    {x y : pathAlgebra R (Fin n)} (hx : x ∈ gradeBy R D.degree dx)
    (hy : y ∈ gradeBy R D.degree dy) :
    embedShuffle isPin w x y ∈ shuffleGrading D isPin (dx + dy) := by
  rw [mem_gradeBy_iff] at hx hy
  rw [pathAlgebra_eq_sum x, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  rw [pathAlgebra_eq_sum y, map_sum]
  refine Submodule.sum_mem _ fun q hq ↦ ?_
  rw [map_smul, map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  by_cases h : pinCount isPin p.2.2 = w.count false ∧ pinCount isPin q.2.2 = w.count true
  · rw [embedShuffle_ofPath w p q h]
    have hdx : p.2.2.addWeight D.degree = dx := hx p hp
    have hdy : q.2.2.addWeight D.degree = dy := hy q hq
    rw [← hdx, ← hdy]
    exact single_mem_shuffleGrading ⟨(w, p, q), h⟩ 1
  · rw [embedShuffle_ofPath_of_not w p q h]
    exact zero_mem _

lemma shuffleGrading_eq_span (D : QuiverDGData R (n := n))
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (m : ℤ) :
    shuffleGrading D isPin m =
      Submodule.span R { f | ∃ s : ShuffleIdx isPin, shuffleDeg D isPin s = m ∧ f = Finsupp.single s 1 } := by
  apply le_antisymm
  · intro f hf
    rw [← Finsupp.sum_single f, Finsupp.sum]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    rw [show Finsupp.single s (f s) = f s • Finsupp.single s 1 by simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hf s hs, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl, rfl⟩
    exact single_mem_shuffleGrading s 1

def shuffleDecompose (D : QuiverDGData R (n := n))
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (f : ShuffleIdx isPin →₀ R) :
    ⨁ m : ℤ, shuffleGrading D isPin m :=
  f.sum fun s r ↦
    DirectSum.of (fun m : ℤ ↦ shuffleGrading D isPin m) (shuffleDeg D isPin s)
      ⟨Finsupp.single s r, single_mem_shuffleGrading s r⟩

/-- `GradedAlgebra` instance for `shuffleGrading`. -/
@[instance_reducible]
def shuffleGradedAlgebra (D : QuiverDGData R (n := n))
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) :
    letI := shuffleRing D isPin
    letI := shuffleAlgebra D isPin
    GradedAlgebra (shuffleGrading D isPin) :=
  letI : Ring (ShuffleIdx isPin →₀ R) := shuffleRing D isPin
  letI : Algebra R (ShuffleIdx isPin →₀ R) := shuffleAlgebra D isPin
  { one_mem := by
      change shuffleOne R isPin ∈ shuffleGrading D isPin 0
      rw [shuffleOne_eq_embed]
      simpa using embedShuffle_mem_shuffleGrading D isPin [] (dx := 0) (dy := 0)
        (SetLike.one_mem_graded _) (SetLike.one_mem_graded _)
    mul_mem := fun m₁ m₂ a b ha hb ↦ by
      change shuffleMulBil D isPin a b ∈ shuffleGrading D isPin (m₁ + m₂)
      rw [shuffleGrading_eq_span] at ha hb
      refine Submodule.span_induction
        (p := fun u _ ↦ shuffleMulBil D isPin u b ∈ shuffleGrading D isPin (m₁ + m₂))
        ?_ (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply]; exact add_mem h₁ h₂)
        (fun r _ _ h₁ ↦ by simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r h₁)
        ha
      rintro _ ⟨s₁, hs₁, rfl⟩
      refine Submodule.span_induction
        (p := fun v _ ↦ shuffleMulBil D isPin (Finsupp.single s₁ 1) v ∈ shuffleGrading D isPin (m₁ + m₂))
        ?_ (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
        (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) hb
      rintro _ ⟨s₂, hs₂, rfl⟩
      rw [shuffleMulBil_single D isPin, shuffleMulIdx]
      refine zsmul_mem ?_ _
      have hmem := embedShuffle_mem_shuffleGrading D isPin (s₁.1.1 ++ s₂.1.1)
        (ofPath_mul_ofPath_mem_gradeBy (wt := D.degree) s₁.1.2.1 s₂.1.2.1)
        (ofPath_mul_ofPath_mem_gradeBy (wt := D.degree) s₁.1.2.2 s₂.1.2.2)
      rwa [show s₁.1.2.1.2.2.addWeight D.degree + s₂.1.2.1.2.2.addWeight D.degree +
          (s₁.1.2.2.2.2.addWeight D.degree + s₂.1.2.2.2.2.addWeight D.degree) = m₁ + m₂ by
        dsimp only [shuffleDeg] at hs₁ hs₂; omega] at hmem
    decompose' := shuffleDecompose D isPin
    left_inv := fun f ↦ by
      classical
      rw [shuffleDecompose, Finsupp.sum, map_sum]
      conv_rhs => rw [← Finsupp.sum_single f, Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [DirectSum.coeAddMonoidHom_of]
    right_inv := fun x ↦ by
      classical
      induction x using DirectSum.induction_on with
      | zero => simp [shuffleDecompose]
      | of m f =>
        rw [DirectSum.coeAddMonoidHom_of, shuffleDecompose, Finsupp.sum]
        have hmem_s : ∀ s : ShuffleIdx isPin,
            Finsupp.single s (f.1 s) ∈ shuffleGrading D isPin m := fun s ↦ by
          by_cases hs : s ∈ f.1.support
          · have hm : shuffleDeg D isPin s = m := f.2 s hs
            exact hm ▸ single_mem_shuffleGrading s (f.1 s)
          · rw [Finsupp.notMem_support_iff.mp hs, Finsupp.single_zero]; exact zero_mem _
        have hterm : ∀ s ∈ f.1.support,
            DirectSum.of (fun t : ℤ ↦ shuffleGrading D isPin t) (shuffleDeg D isPin s)
              ⟨Finsupp.single s (f.1 s), single_mem_shuffleGrading s (f.1 s)⟩ =
            DirectSum.of (fun t : ℤ ↦ shuffleGrading D isPin t) m
              ⟨Finsupp.single s (f.1 s), hmem_s s⟩ := by
          intro s hs
          have hm : shuffleDeg D isPin s = m := f.2 s hs
          cases hm; rfl
        rw [Finset.sum_congr rfl hterm, ← map_sum]
        congr 1; apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        exact Finsupp.sum_single f.1
      | add x y hx hy =>
        rw [map_add]
        have hadd : ∀ a b : ShuffleIdx isPin →₀ R,
            shuffleDecompose D isPin (a + b) =
              shuffleDecompose D isPin a + shuffleDecompose D isPin b := fun a b ↦ by
          simp only [shuffleDecompose]
          exact Finsupp.sum_add_index'
            (fun s ↦ by
              have hz : (⟨Finsupp.single s 0, single_mem_shuffleGrading s 0⟩ :
                  shuffleGrading D isPin (shuffleDeg D isPin s)) = 0 := by
                apply Subtype.ext; exact Finsupp.single_zero s
              rw [hz, map_zero])
            (fun s r₁ r₂ ↦ by
              rw [← map_add]; congr 1; apply Subtype.ext; exact Finsupp.single_add s r₁ r₂)
        rw [hadd, hx, hy] }

/-- Differential on a single shuffle basis index. -/
def shuffleDIdx (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (s : ShuffleIdx isPin) : ShuffleIdx isPin →₀ R :=
  let w := s.1.1
  let p : pathAlgebra R (Fin n) := ofPath s.1.2.1
  let q : pathAlgebra R (Fin n) := ofPath s.1.2.2
  embedShuffle isPin w (dKeep D isPin p) q
    + ∑ k ∈ Finset.range (w.count false),
        embedShuffle isPin (eraseNth false w k) (dDrop D isPin k p) q
    + ((s.1.2.1.2.2.addWeight D.degree).negOnePow : ℤ) • (
        embedShuffle isPin w p (dKeep D isPin q)
        + ∑ k ∈ Finset.range (w.count true),
            embedShuffle isPin (eraseNth true w k) p (dDrop D isPin k q))

/-- `R`-linear differential on `ShuffleIdx isPin →₀ R`. -/
def shuffleD (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) :
    (ShuffleIdx isPin →₀ R) →ₗ[R] (ShuffleIdx isPin →₀ R) :=
  (Finsupp.basisSingleOne : Module.Basis (ShuffleIdx isPin) R _).constr R (shuffleDIdx D isPin)

lemma shuffleD_single (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (s : ShuffleIdx isPin) :
    shuffleD D isPin (Finsupp.single s 1) = shuffleDIdx D isPin s := by
  dsimp only [shuffleD]
  rw [show Finsupp.single s (1 : R) = Finsupp.basisSingleOne s from rfl,
      Module.Basis.constr_basis]

lemma shuffleD_embed (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    {w : List Bool} {x y : pathAlgebra R (Fin n)} {dx : ℤ}
    (hx : HasPinCount isPin (w.count false) x) (hy : HasPinCount isPin (w.count true) y)
    (hdx : x ∈ gradeBy R D.degree dx) :
    shuffleD D isPin (embedShuffle isPin w x y) =
      embedShuffle isPin w (dKeep D isPin x) y
      + ∑ k ∈ Finset.range (w.count false),
          embedShuffle isPin (eraseNth false w k) (dDrop D isPin k x) y
      + (dx.negOnePow : ℤ) • (
          embedShuffle isPin w x (dKeep D isPin y)
          + ∑ k ∈ Finset.range (w.count true),
              embedShuffle isPin (eraseNth true w k) x (dDrop D isPin k y)) := by
  refine hasPinCount_gradeBy_induction (fun u ↦
      shuffleD D isPin (embedShuffle isPin w u y) =
        embedShuffle isPin w (dKeep D isPin u) y
        + ∑ k ∈ Finset.range (w.count false),
            embedShuffle isPin (eraseNth false w k) (dDrop D isPin k u) y
        + (dx.negOnePow : ℤ) • (
            embedShuffle isPin w u (dKeep D isPin y)
            + ∑ k ∈ Finset.range (w.count true),
                embedShuffle isPin (eraseNth true w k) u (dDrop D isPin k y))) (by simp)
    (fun a b ha hb ↦ by
      simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib, smul_add, ha, hb]; abel)
    (fun r a ha ↦ by
      simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum, smul_add,
        smul_comm (dx.negOnePow : ℤ) r, ha]) ?_ hx hdx
  intro p hp hdp
  refine hasPinCount_induction (fun u ↦
      shuffleD D isPin (embedShuffle isPin w (ofPath p) u) =
        embedShuffle isPin w (dKeep D isPin (ofPath p)) u
        + ∑ k ∈ Finset.range (w.count false),
            embedShuffle isPin (eraseNth false w k) (dDrop D isPin k (ofPath p)) u
        + (dx.negOnePow : ℤ) • (
            embedShuffle isPin w (ofPath p) (dKeep D isPin u)
            + ∑ k ∈ Finset.range (w.count true),
                embedShuffle isPin (eraseNth true w k) (ofPath p) (dDrop D isPin k u))) (by simp)
    (fun a b ha hb ↦ by
      simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib, smul_add, ha, hb]; abel)
    (fun r a ha ↦ by
      simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum, smul_add,
        smul_comm (dx.negOnePow : ℤ) r, ha]) ?_ hy
  intro q hq
  rw [embedShuffle_ofPath w p q ⟨hp, hq⟩, shuffleD_single D isPin, shuffleDIdx, hdp]

lemma shuffleD_mem (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (m : ℤ) (a : ShuffleIdx isPin →₀ R) (ha : a ∈ shuffleGrading D isPin m) :
    shuffleD D isPin a ∈ shuffleGrading D isPin (m + 1) := by
  rw [shuffleGrading_eq_span] at ha
  refine Submodule.span_induction
    (p := fun u _ ↦ shuffleD D isPin u ∈ shuffleGrading D isPin (m + 1))
    ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) ha
  rintro _ ⟨s, rfl, rfl⟩
  rw [shuffleD_single D isPin, shuffleDIdx]
  refine add_mem (add_mem ?_ ?_) (zsmul_mem (add_mem ?_ ?_) _)
  · simpa [shuffleDeg, add_right_comm] using
      embedShuffle_mem_shuffleGrading D isPin s.1.1
        (dKeep_mem_gradeBy D isPin (ofPath_mem_gradeBy D.degree s.1.2.1))
        (ofPath_mem_gradeBy D.degree s.1.2.2)
  · exact Submodule.sum_mem _ fun k _ ↦ by
      simpa [shuffleDeg, add_right_comm] using
        embedShuffle_mem_shuffleGrading D isPin (eraseNth false s.1.1 k)
          (dDrop_mem_gradeBy D isPin (ofPath_mem_gradeBy D.degree s.1.2.1) k)
          (ofPath_mem_gradeBy D.degree s.1.2.2)
  · simpa [shuffleDeg, add_assoc] using
      embedShuffle_mem_shuffleGrading D isPin s.1.1
        (ofPath_mem_gradeBy D.degree s.1.2.1)
        (dKeep_mem_gradeBy D isPin (ofPath_mem_gradeBy D.degree s.1.2.2))
  · exact Submodule.sum_mem _ fun k _ ↦ by
      simpa [shuffleDeg, add_assoc] using
        embedShuffle_mem_shuffleGrading D isPin (eraseNth true s.1.1 k)
          (ofPath_mem_gradeBy D.degree s.1.2.1)
          (dDrop_mem_gradeBy D isPin (ofPath_mem_gradeBy D.degree s.1.2.2) k)

lemma shuffleD_leibniz (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (hpin_free : ∀ {i j : Fin n} (e : Q.Hom i j), IsPinFree isPin (D.boundary e))
    (m₁ m₂ : ℤ) (a b : ShuffleIdx isPin →₀ R)
    (ha : a ∈ shuffleGrading D isPin m₁) (hb : b ∈ shuffleGrading D isPin m₂) :
    shuffleD D isPin (shuffleMulBil D isPin a b) =
      shuffleMulBil D isPin (shuffleD D isPin a) b +
        (m₁.negOnePow : ℤ) • shuffleMulBil D isPin a (shuffleD D isPin b) := by
  rw [shuffleGrading_eq_span] at ha hb
  refine Submodule.span_induction
    (p := fun u _ ↦ shuffleD D isPin (shuffleMulBil D isPin u b) =
      shuffleMulBil D isPin (shuffleD D isPin u) b +
        (m₁.negOnePow : ℤ) • shuffleMulBil D isPin u (shuffleD D isPin b))
    ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, smul_add, h₁, h₂]; abel)
    (fun r _ _ h₁ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_add, smul_comm (m₁.negOnePow : ℤ) r, h₁]) ha
  rintro _ ⟨s₁, hs₁, rfl⟩
  refine Submodule.span_induction
    (p := fun v _ ↦ shuffleD D isPin (shuffleMulBil D isPin (Finsupp.single s₁ 1) v) =
      shuffleMulBil D isPin (shuffleD D isPin (Finsupp.single s₁ 1)) v +
        (m₁.negOnePow : ℤ) • shuffleMulBil D isPin (Finsupp.single s₁ 1) (shuffleD D isPin v))
    ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, smul_add, h₁, h₂]; abel)
    (fun r _ _ h₁ ↦ by simp only [map_smul, smul_add, smul_comm (m₁.negOnePow : ℤ) r, h₁]) hb
  rintro _ ⟨s₂, _, rfl⟩
  rcases s₁ with ⟨⟨w₁, p₁, q₁⟩, hp₁, hq₁⟩
  rcases s₂ with ⟨⟨w₂, p₂, q₂⟩, hp₂, hq₂⟩
  set dp₁ := p₁.2.2.addWeight D.degree
  set dq₁ := q₁.2.2.addWeight D.degree
  set dp₂ := p₂.2.2.addWeight D.degree
  set dq₂ := q₂.2.2.addWeight D.degree
  have hm₁ : m₁ = dp₁ + dq₁ := hs₁.symm
  set xp₁ : pathAlgebra R (Fin n) := ofPath p₁
  set xq₁ : pathAlgebra R (Fin n) := ofPath q₁
  set xp₂ : pathAlgebra R (Fin n) := ofPath p₂
  set xq₂ : pathAlgebra R (Fin n) := ofPath q₂
  have hpc_p₁ : HasPinCount isPin (w₁.count false) xp₁ := HasPinCount.ofPath _ hp₁
  have hpc_q₁ : HasPinCount isPin (w₁.count true) xq₁ := HasPinCount.ofPath _ hq₁
  have hpc_p₂ : HasPinCount isPin (w₂.count false) xp₂ := HasPinCount.ofPath _ hp₂
  have hpc_q₂ : HasPinCount isPin (w₂.count true) xq₂ := HasPinCount.ofPath _ hq₂
  have hg_p₁ : xp₁ ∈ gradeBy R D.degree dp₁ := ofPath_mem_gradeBy D.degree p₁
  have hg_q₁ : xq₁ ∈ gradeBy R D.degree dq₁ := ofPath_mem_gradeBy D.degree q₁
  have hg_p₂ : xp₂ ∈ gradeBy R D.degree dp₂ := ofPath_mem_gradeBy D.degree p₂
  have hg_q₂ : xq₂ ∈ gradeBy R D.degree dq₂ := ofPath_mem_gradeBy D.degree q₂
  rw [shuffleMulBil_single D isPin, shuffleMulIdx, map_zsmul, shuffleD_single D isPin,
    shuffleD_single D isPin, shuffleDIdx, shuffleDIdx]
  rw [shuffleD_embed D isPin (dx := dp₁ + dp₂)
    (by rw [List.count_append]; exact hpc_p₁.mul hpc_p₂)
    (by rw [List.count_append]; exact hpc_q₁.mul hpc_q₂)
    (SetLike.mul_mem_graded hg_p₁ hg_p₂)]
  rw [dKeep_mul D isPin hg_p₁, dKeep_mul D isPin hg_q₁, List.count_append, List.count_append,
    Finset.sum_range_add, Finset.sum_range_add]
  have hsumP1 : ∑ k ∈ Finset.range (w₁.count false),
      embedShuffle isPin (eraseNth false (w₁ ++ w₂) k) (dDrop D isPin k (xp₁ * xp₂)) (xq₁ * xq₂) =
      ∑ k ∈ Finset.range (w₁.count false),
        embedShuffle isPin (eraseNth false w₁ k ++ w₂) (dDrop D isPin k xp₁ * xp₂) (xq₁ * xq₂) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [eraseNth_append_left false w₁ w₂ k hk,
        dDrop_mul_of_hasPinCount_left D isPin hpc_p₁ k hk]
  have hsumP2 : ∑ k ∈ Finset.range (w₂.count false),
      embedShuffle isPin (eraseNth false (w₁ ++ w₂) (w₁.count false + k))
        (dDrop D isPin (w₁.count false + k) (xp₁ * xp₂)) (xq₁ * xq₂) =
      ∑ k ∈ Finset.range (w₂.count false),
        (dp₁.negOnePow : ℤ) • embedShuffle isPin (w₁ ++ eraseNth false w₂ k)
          (xp₁ * dDrop D isPin k xp₂) (xq₁ * xq₂) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [eraseNth_append_right, dDrop_mul_of_hasPinCount_right D isPin hpc_p₁ hg_p₁ k,
        map_zsmul, LinearMap.smul_apply]
  have hsumQ1 : ∑ k ∈ Finset.range (w₁.count true),
      embedShuffle isPin (eraseNth true (w₁ ++ w₂) k) (xp₁ * xp₂) (dDrop D isPin k (xq₁ * xq₂)) =
      ∑ k ∈ Finset.range (w₁.count true),
        embedShuffle isPin (eraseNth true w₁ k ++ w₂) (xp₁ * xp₂) (dDrop D isPin k xq₁ * xq₂) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [eraseNth_append_left true w₁ w₂ k hk,
        dDrop_mul_of_hasPinCount_left D isPin hpc_q₁ k hk]
  have hsumQ2 : ∑ k ∈ Finset.range (w₂.count true),
      embedShuffle isPin (eraseNth true (w₁ ++ w₂) (w₁.count true + k))
        (xp₁ * xp₂) (dDrop D isPin (w₁.count true + k) (xq₁ * xq₂)) =
      ∑ k ∈ Finset.range (w₂.count true),
        (dq₁.negOnePow : ℤ) • embedShuffle isPin (w₁ ++ eraseNth true w₂ k)
          (xp₁ * xp₂) (xq₁ * dDrop D isPin k xq₂) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [eraseNth_append_right, dDrop_mul_of_hasPinCount_right D isPin hpc_q₁ hg_q₁ k, map_zsmul]
  rw [hsumP1, hsumP2, hsumQ1, hsumQ2]
  dsimp only
  simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_zsmul,
    LinearMap.smul_apply, smul_add, smul_smul,
    ← embedShuffle_ofPath w₁ p₁ q₁ ⟨hp₁, hq₁⟩, ← embedShuffle_ofPath w₂ p₂ q₂ ⟨hp₂, hq₂⟩]
  rw [shuffleMulBil_embed D isPin (dKeep_hasPinCount D isPin hpin_free hpc_p₁) hpc_q₁ hpc_p₂ hpc_q₂ hg_q₁ hg_p₂,
      shuffleMulBil_embed D isPin hpc_p₁ (dKeep_hasPinCount D isPin hpin_free hpc_q₁) hpc_p₂ hpc_q₂
        (dKeep_mem_gradeBy D isPin hg_q₁) hg_p₂,
      shuffleMulBil_embed D isPin hpc_p₁ hpc_q₁ (dKeep_hasPinCount D isPin hpin_free hpc_p₂) hpc_q₂
        hg_q₁ (dKeep_mem_gradeBy D isPin hg_p₂),
      shuffleMulBil_embed D isPin hpc_p₁ hpc_q₁ hpc_p₂ (dKeep_hasPinCount D isPin hpin_free hpc_q₂)
        hg_q₁ hg_p₂]
  have hrP1 : ∑ k ∈ Finset.range (w₁.count false),
      shuffleMulBil D isPin (embedShuffle isPin (eraseNth false w₁ k) (dDrop D isPin k xp₁) xq₁)
        (embedShuffle isPin w₂ xp₂ xq₂) =
      ∑ k ∈ Finset.range (w₁.count false),
        ((dq₁ * dp₂).negOnePow : ℤ) •
          embedShuffle isPin (eraseNth false w₁ k ++ w₂) (dDrop D isPin k xp₁ * xp₂) (xq₁ * xq₂) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      exact shuffleMulBil_embed D isPin
        (by rw [count_eraseNth_self false w₁ k hk]; exact dDrop_hasPinCount D isPin hpin_free hpc_p₁ k)
        (by rw [count_eraseNth_ne (by decide) w₁ k]; exact hpc_q₁)
        hpc_p₂ hpc_q₂ hg_q₁ hg_p₂
  have hrQ1 : ∑ k ∈ Finset.range (w₁.count true),
      shuffleMulBil D isPin (embedShuffle isPin (eraseNth true w₁ k) xp₁ (dDrop D isPin k xq₁))
        (embedShuffle isPin w₂ xp₂ xq₂) =
      ∑ k ∈ Finset.range (w₁.count true),
        (((dq₁ + 1) * dp₂).negOnePow : ℤ) •
          embedShuffle isPin (eraseNth true w₁ k ++ w₂) (xp₁ * xp₂) (dDrop D isPin k xq₁ * xq₂) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      exact shuffleMulBil_embed D isPin
        (by rw [count_eraseNth_ne (by decide) w₁ k]; exact hpc_p₁)
        (by rw [count_eraseNth_self true w₁ k hk]; exact dDrop_hasPinCount D isPin hpin_free hpc_q₁ k)
        hpc_p₂ hpc_q₂ (dDrop_mem_gradeBy D isPin hg_q₁ k) hg_p₂
  have hrP2 : ∑ k ∈ Finset.range (w₂.count false),
      shuffleMulBil D isPin (embedShuffle isPin w₁ xp₁ xq₁)
        (embedShuffle isPin (eraseNth false w₂ k) (dDrop D isPin k xp₂) xq₂) =
      ∑ k ∈ Finset.range (w₂.count false),
        ((dq₁ * (dp₂ + 1)).negOnePow : ℤ) •
          embedShuffle isPin (w₁ ++ eraseNth false w₂ k) (xp₁ * dDrop D isPin k xp₂) (xq₁ * xq₂) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      exact shuffleMulBil_embed D isPin hpc_p₁ hpc_q₁
        (by rw [count_eraseNth_self false w₂ k hk]; exact dDrop_hasPinCount D isPin hpin_free hpc_p₂ k)
        (by rw [count_eraseNth_ne (by decide) w₂ k]; exact hpc_q₂)
        hg_q₁ (dDrop_mem_gradeBy D isPin hg_p₂ k)
  have hrQ2 : ∑ k ∈ Finset.range (w₂.count true),
      shuffleMulBil D isPin (embedShuffle isPin w₁ xp₁ xq₁)
        (embedShuffle isPin (eraseNth true w₂ k) xp₂ (dDrop D isPin k xq₂)) =
      ∑ k ∈ Finset.range (w₂.count true),
        ((dq₁ * dp₂).negOnePow : ℤ) •
          embedShuffle isPin (w₁ ++ eraseNth true w₂ k) (xp₁ * xp₂) (xq₁ * dDrop D isPin k xq₂) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      exact shuffleMulBil_embed D isPin hpc_p₁ hpc_q₁
        (by rw [count_eraseNth_ne (by decide) w₂ k]; exact hpc_p₂)
        (by rw [count_eraseNth_self true w₂ k hk]; exact dDrop_hasPinCount D isPin hpin_free hpc_q₂ k)
        hg_q₁ hg_p₂
  rw [hrP1, hrQ1, hrP2, hrQ2]
  simp only [Finset.smul_sum, smul_smul, hm₁]
  have hs1 : ((dq₁ * dp₂).negOnePow : ℤ) * (dp₁.negOnePow : ℤ) =
      ((dp₁ + dq₁).negOnePow : ℤ) * ((dq₁ * (dp₂ + 1)).negOnePow : ℤ) := by
    rw [← sgn_add, ← sgn_add]
    exact sgn_eq_of_even_sub ⟨-dq₁, by ring⟩
  have hs2 : ((dq₁ * dp₂).negOnePow : ℤ) * ((dp₁ + dp₂).negOnePow : ℤ) =
      (dp₁.negOnePow : ℤ) * (((dq₁ + 1) * dp₂).negOnePow : ℤ) := by
    rw [← sgn_add, ← sgn_add]
    exact sgn_eq_of_even_sub ⟨0, by ring⟩
  have hs3 : ((dq₁ * dp₂).negOnePow : ℤ) * (((dp₁ + dp₂).negOnePow : ℤ) * (dq₁.negOnePow : ℤ)) =
      ((dp₁ + dq₁).negOnePow : ℤ) * ((dp₂.negOnePow : ℤ) * ((dq₁ * dp₂).negOnePow : ℤ)) := by
    simp only [← sgn_add]
    exact sgn_eq_of_even_sub ⟨0, by ring⟩
  have hq2_rhs : ((dp₁ + dq₁).negOnePow : ℤ) * (dp₂.negOnePow : ℤ) * ((dq₁ * dp₂).negOnePow : ℤ) =
      ((dq₁ * dp₂).negOnePow : ℤ) * ((dp₁ + dp₂).negOnePow : ℤ) * (dq₁.negOnePow : ℤ) := by
    simp only [← sgn_add]; exact sgn_eq_of_even_sub ⟨0, by ring⟩
  have hp2_rhs : ((dp₁ + dq₁).negOnePow : ℤ) * ((dq₁ * (dp₂ + 1)).negOnePow : ℤ) =
      ((dq₁ * dp₂).negOnePow : ℤ) * (dp₁.negOnePow : ℤ) := hs1.symm
  have hq1_rhs : (dp₁.negOnePow : ℤ) * (((dq₁ + 1) * dp₂).negOnePow : ℤ) =
      ((dq₁ * dp₂).negOnePow : ℤ) * ((dp₁ + dp₂).negOnePow : ℤ) := hs2.symm
  dsimp only [dp₁, dq₁, dp₂, dq₂, xp₁, xq₁, xp₂, xq₂] at hp2_rhs hq1_rhs hq2_rhs ⊢
  simp only [← mul_assoc, hp2_rhs, hq1_rhs, hq2_rhs]
  abel

lemma shuffleD_sq_zero (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (hpin_free : ∀ {i j : Fin n} (e : Q.Hom i j), IsPinFree isPin (D.boundary e))
    (a : ShuffleIdx isPin →₀ R) :
    shuffleD D isPin (shuffleD D isPin a) = 0 := by
  refine Finsupp.induction_linear a (by simp)
    (fun x y hx hy ↦ by simp only [map_add, hx, hy, add_zero]) (fun s r ↦ ?_)
  rw [show Finsupp.single s r = r • Finsupp.single s 1 by simp, map_smul, map_smul]
  suffices h : shuffleD D isPin (shuffleD D isPin (Finsupp.single s 1)) = 0 by rw [h, smul_zero]
  rcases s with ⟨⟨w, p, q⟩, hp, hq⟩
  set dp := p.2.2.addWeight D.degree
  set xp : pathAlgebra R (Fin n) := ofPath p
  set xq : pathAlgebra R (Fin n) := ofPath q
  have hpc_p : HasPinCount isPin (w.count false) xp := HasPinCount.ofPath _ hp
  have hpc_q : HasPinCount isPin (w.count true) xq := HasPinCount.ofPath _ hq
  have hg_p : xp ∈ gradeBy R D.degree dp := ofPath_mem_gradeBy D.degree p
  rw [shuffleD_single D isPin, shuffleDIdx]
  dsimp only
  simp only [map_add, map_sum, map_zsmul]
  rw [shuffleD_embed D isPin (dKeep_hasPinCount D isPin hpin_free hpc_p) hpc_q
        (dKeep_mem_gradeBy D isPin hg_p),
      shuffleD_embed D isPin hpc_p (dKeep_hasPinCount D isPin hpin_free hpc_q) hg_p,
      dKeep_dKeep D isPin hpin_free xp, dKeep_dKeep D isPin hpin_free xq]
  have hdP : ∑ k ∈ Finset.range (w.count false),
      shuffleD D isPin (embedShuffle isPin (eraseNth false w k) (dDrop D isPin k xp) xq) =
      ∑ k ∈ Finset.range (w.count false),
        (embedShuffle isPin (eraseNth false w k) (dKeep D isPin (dDrop D isPin k xp)) xq
        + ∑ j ∈ Finset.range (w.count false - 1),
            embedShuffle isPin (eraseNth false (eraseNth false w k) j)
              (dDrop D isPin j (dDrop D isPin k xp)) xq
        + ((dp + 1).negOnePow : ℤ) • (
            embedShuffle isPin (eraseNth false w k) (dDrop D isPin k xp) (dKeep D isPin xq)
            + ∑ j ∈ Finset.range (w.count true),
                embedShuffle isPin (eraseNth true (eraseNth false w k) j)
                  (dDrop D isPin k xp) (dDrop D isPin j xq))) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [shuffleD_embed D isPin
        (by rw [count_eraseNth_self false w k hk]; exact dDrop_hasPinCount D isPin hpin_free hpc_p k)
        (by rw [count_eraseNth_ne (by decide) w k]; exact hpc_q)
        (dDrop_mem_gradeBy D isPin hg_p k),
        count_eraseNth_self false w k hk, count_eraseNth_ne (by decide) w k]
  have hdQ : ∑ k ∈ Finset.range (w.count true),
      shuffleD D isPin (embedShuffle isPin (eraseNth true w k) xp (dDrop D isPin k xq)) =
      ∑ k ∈ Finset.range (w.count true),
        (embedShuffle isPin (eraseNth true w k) (dKeep D isPin xp) (dDrop D isPin k xq)
        + ∑ j ∈ Finset.range (w.count false),
            embedShuffle isPin (eraseNth false (eraseNth true w k) j)
              (dDrop D isPin j xp) (dDrop D isPin k xq)
        + (dp.negOnePow : ℤ) • (
            embedShuffle isPin (eraseNth true w k) xp (dKeep D isPin (dDrop D isPin k xq))
            + ∑ j ∈ Finset.range (w.count true - 1),
                embedShuffle isPin (eraseNth true (eraseNth true w k) j)
                  xp (dDrop D isPin j (dDrop D isPin k xq)))) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [shuffleD_embed D isPin
        (by rw [count_eraseNth_ne (by decide) w k]; exact hpc_p)
        (by rw [count_eraseNth_self true w k hk]; exact dDrop_hasPinCount D isPin hpin_free hpc_q k)
        hg_p,
        count_eraseNth_ne (by decide) w k, count_eraseNth_self true w k hk]
  rw [hdP, hdQ]
  simp only [map_zero, LinearMap.zero_apply, zero_add, Finset.sum_add_distrib, smul_add,
    Finset.smul_sum, sgn_smul_smul, sgn_add_one, neg_smul, Finset.sum_neg_distrib]
  -- Cancel pure-p (dKeep, dDrop) + (dDrop, dKeep)
  have hpk : ∑ k ∈ Finset.range (w.count false),
        embedShuffle isPin (eraseNth false w k) (dDrop D isPin k (dKeep D isPin xp)) xq +
      ∑ k ∈ Finset.range (w.count false),
        embedShuffle isPin (eraseNth false w k) (dKeep D isPin (dDrop D isPin k xp)) xq = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [← LinearMap.add_apply, ← map_add, dDrop_dKeep_add_dKeep_dDrop D isPin hpin_free,
        map_zero, LinearMap.zero_apply]
  -- Cancel pure-q (dKeep, dDrop) + (dDrop, dKeep)
  have hqk : ∑ k ∈ Finset.range (w.count true),
        embedShuffle isPin (eraseNth true w k) xp (dDrop D isPin k (dKeep D isPin xq)) +
      ∑ k ∈ Finset.range (w.count true),
        embedShuffle isPin (eraseNth true w k) xp (dKeep D isPin (dDrop D isPin k xq)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [← map_add, dDrop_dKeep_add_dKeep_dDrop D isPin hpin_free, map_zero]
  -- Cancel pure-p double dDrop
  have hpp : ∑ k ∈ Finset.range (w.count false), ∑ j ∈ Finset.range (w.count false - 1),
      embedShuffle isPin (eraseNth false (eraseNth false w k) j)
        (dDrop D isPin j (dDrop D isPin k xp)) xq = 0 :=
    sum_range_pair_zero (w.count false) _ fun a b hab _ ↦ by
      rw [eraseNth_comm_same false w a b hab, ← LinearMap.add_apply, ← map_add,
        dDrop_dDrop_anti D isPin hpin_free hab, map_zero, LinearMap.zero_apply]
  -- Cancel pure-q double dDrop
  have hqq : ∑ k ∈ Finset.range (w.count true), ∑ j ∈ Finset.range (w.count true - 1),
      embedShuffle isPin (eraseNth true (eraseNth true w k) j)
        xp (dDrop D isPin j (dDrop D isPin k xq)) = 0 :=
    sum_range_pair_zero (w.count true) _ fun a b hab _ ↦ by
      rw [eraseNth_comm_same true w a b hab, ← map_add,
        dDrop_dDrop_anti D isPin hpin_free hab, map_zero]
  -- Rewrite cross double dDrop sums to match
  have hcross : ∑ k ∈ Finset.range (w.count true), ∑ j ∈ Finset.range (w.count false),
        (dp.negOnePow : ℤ) • embedShuffle isPin (eraseNth false (eraseNth true w k) j)
          (dDrop D isPin j xp) (dDrop D isPin k xq) =
      ∑ j ∈ Finset.range (w.count false), ∑ k ∈ Finset.range (w.count true),
        (dp.negOnePow : ℤ) • embedShuffle isPin (eraseNth true (eraseNth false w j) k)
          (dDrop D isPin j xp) (dDrop D isPin k xq) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eraseNth_comm_ne (by decide)]
  have hqq' : ∑ k ∈ Finset.range (w.count true),
      (dp.negOnePow : ℤ) • ∑ j ∈ Finset.range (w.count true - 1),
        (dp.negOnePow : ℤ) • embedShuffle isPin (eraseNth true (eraseNth true w k) j)
          xp (dDrop D isPin j (dDrop D isPin k xq)) = 0 := by
    simp only [Finset.smul_sum, sgn_smul_smul]; exact hqq
  dsimp only [dp, xp, xq] at hpk hqk hpp hqq hcross ⊢
  simp only [sgn_smul_smul]
  rw [hpp, hqq, hcross, eq_neg_of_add_eq_zero_right hpk, eq_neg_of_add_eq_zero_right hqk]
  abel

/-- The quotient-free amalgamated free-product DG algebra `(D ⊗ D₀) *_{D₀ ⊗ D₀} (D₀ ⊗ D)`. -/
def shuffleDGA (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (hpin_free : ∀ {i j : Fin n} (e : Q.Hom i j), IsPinFree isPin (D.boundary e)) :
    DifferentialGradedAlgebra.{0, 0} R where
  A := ShuffleIdx isPin →₀ R
  ring := shuffleRing D isPin
  isAlg := shuffleAlgebra D isPin
  grading := shuffleGrading D isPin
  gradedAlg := shuffleGradedAlgebra D isPin
  d := shuffleD D isPin
  d_comp_d := LinearMap.ext (shuffleD_sq_zero D isPin hpin_free)
  d_mem := shuffleD_mem D isPin
  leibniz := shuffleD_leibniz D isPin hpin_free

end ShuffleDGA

/-! ## Section 5: Canonical inclusions and graded commutativity -/

section Inclusions

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
  (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
  (hpin_free : ∀ {i j : Fin n} (e : Q.Hom i j), IsPinFree isPin (D.boundary e))

/-- Left algebra inclusion `D.algebra.A →ₐ[R] shuffleDGA.A`. -/
def shuffleInclLAlg : pathAlgebra R (Fin n) →ₐ[R] (shuffleDGA D isPin hpin_free).A :=
  letI : Ring (ShuffleIdx isPin →₀ R) := shuffleRing D isPin
  letI : Algebra R (ShuffleIdx isPin →₀ R) := shuffleAlgebra D isPin
  pathLift R (B := (shuffleDGA D isPin hpin_free).A)
    (fun p ↦ embedShuffle isPin (List.replicate (pinCount isPin p.2.2) false) (ofPath p) 1)
    (fun {a b c} p q ↦ by
      change shuffleMulBil D isPin _ _ = _
      rw [shuffleMulBil_embed D isPin
        (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin) ⟨a, b, p⟩ rfl)
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin)
        (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin) ⟨c, a, q⟩ rfl)
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin)
        (SetLike.one_mem_graded _) (ofPath_mem_gradeBy D.degree ⟨c, a, q⟩)]
      simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, mul_one,
        ofPath_mul_ofPath_of_comp, pinCount_comp, List.replicate_add])
    (fun {x y} hxy ↦ by
      change shuffleMulBil D isPin _ _ = 0
      rw [shuffleMulBil_embed D isPin
        (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin) x rfl)
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin)
        (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin) y rfl)
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin)
        (SetLike.one_mem_graded _) (ofPath_mem_gradeBy D.degree y),
        ofPath_mul_ofPath_of_not_composable hxy, map_zero, LinearMap.zero_apply, smul_zero])
    (by
      have hfin : Fintype.ofFinite (Fin n) = Fin.fintype n := Subsingleton.elim _ _
      rw [hfin]
      change ∑ i : Fin n, embedShuffle isPin (List.replicate (pinCount isPin (Quiver.Path.nil (a := i))) false)
        (ofPath ⟨i, i, .nil⟩) 1 = shuffleOne R isPin
      simp only [pinCount_nil, List.replicate_zero, ← vertexIdempotent_eq_ofPath]
      rw [← LinearMap.sum_apply, ← map_sum, ← one_def, shuffleOne_eq_embed])

/-- Left inclusion `D.algebra → shuffleDGA D isPin hpin_free`, sending `ofPath p` to
`∑ j, single (replicate (pinCount p) false, p, nil j) 1`. -/
def shuffleInclL : D.algebra.Hom (shuffleDGA D isPin hpin_free) where
  toAlgebraHom := shuffleInclLAlg D isPin hpin_free
  map_grading := fun m x hx ↦ by
    change x ∈ gradeBy R D.degree m at hx
    rw [gradeBy_eq_span_image_basis] at hx
    refine Submodule.span_induction
      (p := fun u _ ↦ shuffleInclLAlg D isPin hpin_free u ∈ shuffleGrading D isPin m)
      ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
      (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) hx
    rintro _ ⟨p, hp, rfl⟩
    rw [coe_pathAlgebraBasis]
    change pathLift R (B := (shuffleDGA D isPin hpin_free).A) _ _ _ _ (ofPath p) ∈ shuffleGrading D isPin m
    rw [pathLift_ofPath]
    change p.2.2.addWeight D.degree = m at hp
    simpa [hp] using embedShuffle_mem_shuffleGrading D isPin
      (List.replicate (pinCount isPin p.2.2) false) (ofPath_mem_gradeBy D.degree p)
      (SetLike.one_mem_graded _)
  map_d := fun x ↦ by
    have hg_hpc : ∀ (m : ℕ) (u : pathAlgebra R (Fin n)), HasPinCount isPin m u →
        shuffleInclLAlg D isPin hpin_free u = embedShuffle isPin (List.replicate m false) u 1 :=
      fun m u hu ↦ hasPinCount_induction
        (fun v ↦ shuffleInclLAlg D isPin hpin_free v = embedShuffle isPin (List.replicate m false) v 1)
        (by simp)
        (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb])
        (fun r a ha ↦ by simp only [map_smul, LinearMap.smul_apply, ha])
        (fun r hr ↦ by
          change pathLift R (B := (shuffleDGA D isPin hpin_free).A) _ _ _ _ (ofPath r) = _
          rw [pathLift_ofPath, hr]) hu
    change shuffleInclLAlg D isPin hpin_free (liftDerivation R D.degree D.boundary x) =
      shuffleD D isPin (shuffleInclLAlg D isPin hpin_free x)
    rw [pathAlgebra_eq_sum x]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun ⟨i, j, p⟩ _ ↦ ?_
    congr 1
    rw [← dKeep_add_sum_dDrop D isPin p, map_add, map_sum,
      hg_hpc _ _ (dKeep_hasPinCount D isPin hpin_free (HasPinCount.ofPath ⟨i, j, p⟩ rfl)),
      hg_hpc _ _ (HasPinCount.ofPath ⟨i, j, p⟩ rfl),
      shuffleD_embed D isPin (by simpa using HasPinCount.ofPath (R := R) (isPin := isPin) ⟨i, j, p⟩ rfl)
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin) (ofPath_mem_gradeBy D.degree ⟨i, j, p⟩)]
    simp only [dKeep_one, map_zero, LinearMap.zero_apply, List.count_replicate, beq_self_eq_true,
      ↓reduceIte, Bool.false_eq_true, Finset.range_zero, Finset.sum_empty, add_zero, smul_zero]
    have hsum : ∑ k ∈ Finset.range (pinCount isPin p),
          shuffleInclLAlg D isPin hpin_free (dDrop D isPin k (ofPath ⟨i, j, p⟩)) =
        ∑ k ∈ Finset.range (pinCount isPin p),
          embedShuffle isPin (eraseNth false (List.replicate (pinCount isPin p) false) k)
            (dDrop D isPin k (ofPath ⟨i, j, p⟩)) 1 :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [eraseNth_replicate false _ k hk]
        exact hg_hpc _ _ (dDrop_hasPinCount D isPin hpin_free
          (HasPinCount.ofPath (R := R) (isPin := isPin) ⟨i, j, p⟩ rfl) k)
    rw [hsum]
    simp [dDrop_one]

lemma shuffleInclL_ofPath (p : TauCeti.Quiver.TotalPath (Fin n)) :
    (shuffleInclL D isPin hpin_free).toAlgebraHom (ofPath p) =
      embedShuffle isPin (List.replicate (pinCount isPin p.2.2) false) (ofPath p) 1 := by
  change pathLift R (B := (shuffleDGA D isPin hpin_free).A) _ _ _ _ (ofPath p) = _
  rw [pathLift_ofPath]

lemma shuffleInclL_of_hasPinCount {m : ℕ} {x : pathAlgebra R (Fin n)}
    (hx : HasPinCount isPin m x) :
    (shuffleInclL D isPin hpin_free).toAlgebraHom x =
      embedShuffle isPin (List.replicate m false) x 1 :=
  hasPinCount_induction
    (fun v ↦ (shuffleInclL D isPin hpin_free).toAlgebraHom v =
      embedShuffle isPin (List.replicate m false) v 1)
    (by simp)
    (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb])
    (fun r a ha ↦ by simp only [map_smul, LinearMap.smul_apply, ha])
    (fun p hp ↦ by rw [shuffleInclL_ofPath, hp]) hx

/-- Right algebra inclusion `D.algebra.A →ₐ[R] shuffleDGA.A`. -/
def shuffleInclRAlg : pathAlgebra R (Fin n) →ₐ[R] (shuffleDGA D isPin hpin_free).A :=
  letI : Ring (ShuffleIdx isPin →₀ R) := shuffleRing D isPin
  letI : Algebra R (ShuffleIdx isPin →₀ R) := shuffleAlgebra D isPin
  pathLift R (B := (shuffleDGA D isPin hpin_free).A)
    (fun q ↦ embedShuffle isPin (List.replicate (pinCount isPin q.2.2) true) 1 (ofPath q))
    (fun {a b c} p q ↦ by
      change shuffleMulBil D isPin _ _ = _
      rw [shuffleMulBil_embed D isPin
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin)
        (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin) ⟨a, b, p⟩ rfl)
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin)
        (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin) ⟨c, a, q⟩ rfl)
        (ofPath_mem_gradeBy D.degree ⟨a, b, p⟩) (SetLike.one_mem_graded _)]
      simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, mul_one,
        ofPath_mul_ofPath_of_comp, pinCount_comp, List.replicate_add])
    (fun {x y} hxy ↦ by
      change shuffleMulBil D isPin _ _ = 0
      rw [shuffleMulBil_embed D isPin
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin)
        (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin) x rfl)
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin)
        (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin) y rfl)
        (ofPath_mem_gradeBy D.degree x) (SetLike.one_mem_graded _),
        ofPath_mul_ofPath_of_not_composable hxy, map_zero, smul_zero])
    (by
      have hfin : Fintype.ofFinite (Fin n) = Fin.fintype n := Subsingleton.elim _ _
      rw [hfin]
      change ∑ j : Fin n, embedShuffle isPin (List.replicate (pinCount isPin (Quiver.Path.nil (a := j))) true)
        1 (ofPath ⟨j, j, .nil⟩) = shuffleOne R isPin
      simp only [pinCount_nil, List.replicate_zero, ← vertexIdempotent_eq_ofPath]
      rw [← map_sum, ← one_def, shuffleOne_eq_embed])

/-- Right inclusion `D.algebra → shuffleDGA D isPin hpin_free`, sending `ofPath q` to
`∑ i, single (replicate (pinCount q) true, nil i, q) 1`. -/
def shuffleInclR : D.algebra.Hom (shuffleDGA D isPin hpin_free) where
  toAlgebraHom := shuffleInclRAlg D isPin hpin_free
  map_grading := fun m x hx ↦ by
    change x ∈ gradeBy R D.degree m at hx
    rw [gradeBy_eq_span_image_basis] at hx
    refine Submodule.span_induction
      (p := fun u _ ↦ shuffleInclRAlg D isPin hpin_free u ∈ shuffleGrading D isPin m)
      ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
      (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) hx
    rintro _ ⟨q, hq, rfl⟩
    rw [coe_pathAlgebraBasis]
    change pathLift R (B := (shuffleDGA D isPin hpin_free).A) _ _ _ _ (ofPath q) ∈ shuffleGrading D isPin m
    rw [pathLift_ofPath]
    change q.2.2.addWeight D.degree = m at hq
    simpa [hq] using embedShuffle_mem_shuffleGrading D isPin
      (List.replicate (pinCount isPin q.2.2) true) (SetLike.one_mem_graded _)
      (ofPath_mem_gradeBy D.degree q)
  map_d := fun x ↦ by
    have hg_hpc : ∀ (m : ℕ) (u : pathAlgebra R (Fin n)), HasPinCount isPin m u →
        shuffleInclRAlg D isPin hpin_free u = embedShuffle isPin (List.replicate m true) 1 u :=
      fun m u hu ↦ hasPinCount_induction
        (fun v ↦ shuffleInclRAlg D isPin hpin_free v = embedShuffle isPin (List.replicate m true) 1 v)
        (by simp)
        (fun a b ha hb ↦ by simp only [map_add, ha, hb])
        (fun r a ha ↦ by simp only [map_smul, ha])
        (fun r hr ↦ by
          change pathLift R (B := (shuffleDGA D isPin hpin_free).A) _ _ _ _ (ofPath r) = _
          rw [pathLift_ofPath, hr]) hu
    change shuffleInclRAlg D isPin hpin_free (liftDerivation R D.degree D.boundary x) =
      shuffleD D isPin (shuffleInclRAlg D isPin hpin_free x)
    rw [pathAlgebra_eq_sum x]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun ⟨i, j, q⟩ _ ↦ ?_
    congr 1
    rw [← dKeep_add_sum_dDrop D isPin q, map_add, map_sum,
      hg_hpc _ _ (dKeep_hasPinCount D isPin hpin_free (HasPinCount.ofPath ⟨i, j, q⟩ rfl)),
      hg_hpc _ _ (HasPinCount.ofPath ⟨i, j, q⟩ rfl),
      shuffleD_embed D isPin (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin)
        (by simpa using HasPinCount.ofPath (R := R) (isPin := isPin) ⟨i, j, q⟩ rfl)
        (SetLike.one_mem_graded _)]
    simp only [dKeep_one, map_zero, LinearMap.zero_apply, List.count_replicate, beq_self_eq_true,
      ↓reduceIte, Bool.true_eq_false, Finset.range_zero, Finset.sum_empty, add_zero, zero_add,
      Int.negOnePow_zero, Units.val_one, one_zsmul]
    have hsum : ∑ k ∈ Finset.range (pinCount isPin q),
          shuffleInclRAlg D isPin hpin_free (dDrop D isPin k (ofPath ⟨i, j, q⟩)) =
        ∑ k ∈ Finset.range (pinCount isPin q),
          embedShuffle isPin (eraseNth true (List.replicate (pinCount isPin q) true) k)
            1 (dDrop D isPin k (ofPath ⟨i, j, q⟩)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [eraseNth_replicate true _ k hk]
        exact hg_hpc _ _ (dDrop_hasPinCount D isPin hpin_free
          (HasPinCount.ofPath (R := R) (isPin := isPin) ⟨i, j, q⟩ rfl) k)
    rw [hsum]
    simp [dDrop_one]

lemma shuffleInclR_ofPath (q : TauCeti.Quiver.TotalPath (Fin n)) :
    (shuffleInclR D isPin hpin_free).toAlgebraHom (ofPath q) =
      embedShuffle isPin (List.replicate (pinCount isPin q.2.2) true) 1 (ofPath q) := by
  change pathLift R (B := (shuffleDGA D isPin hpin_free).A) _ _ _ _ (ofPath q) = _
  rw [pathLift_ofPath]

lemma shuffleInclR_of_hasPinCount {m : ℕ} {y : pathAlgebra R (Fin n)}
    (hy : HasPinCount isPin m y) :
    (shuffleInclR D isPin hpin_free).toAlgebraHom y =
      embedShuffle isPin (List.replicate m true) 1 y :=
  hasPinCount_induction
    (fun v ↦ (shuffleInclR D isPin hpin_free).toAlgebraHom v =
      embedShuffle isPin (List.replicate m true) 1 v)
    (by simp)
    (fun a b ha hb ↦ by simp only [map_add, ha, hb])
    (fun r a ha ↦ by simp only [map_smul, ha])
    (fun q hq ↦ by rw [shuffleInclR_ofPath, hq]) hy

lemma shuffleInclL_mul_inclR_ofPath (p q : TauCeti.Quiver.TotalPath (Fin n)) :
    (shuffleInclL D isPin hpin_free).toAlgebraHom (ofPath p) *
        (shuffleInclR D isPin hpin_free).toAlgebraHom (ofPath q) =
      embedShuffle isPin
        (List.replicate (pinCount isPin p.2.2) false ++ List.replicate (pinCount isPin q.2.2) true)
        (ofPath p) (ofPath q) := by
  rw [shuffleInclL_ofPath, shuffleInclR_ofPath]
  change shuffleMulBil D isPin _ _ = _
  rw [shuffleMulBil_embed D isPin
    (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin) p rfl)
    (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin)
    (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin)
    (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin) q rfl)
    (SetLike.one_mem_graded _) (SetLike.one_mem_graded _)]
  simp

lemma shuffleInclR_mul_inclL_ofPath (p q : TauCeti.Quiver.TotalPath (Fin n)) :
    (shuffleInclR D isPin hpin_free).toAlgebraHom (ofPath q) *
        (shuffleInclL D isPin hpin_free).toAlgebraHom (ofPath p) =
      ((p.2.2.addWeight D.degree * q.2.2.addWeight D.degree).negOnePow : ℤ) •
        embedShuffle isPin
          (List.replicate (pinCount isPin q.2.2) true ++ List.replicate (pinCount isPin p.2.2) false)
          (ofPath p) (ofPath q) := by
  rw [shuffleInclR_ofPath, shuffleInclL_ofPath]
  change shuffleMulBil D isPin _ _ = _
  rw [shuffleMulBil_embed D isPin
    (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin)
    (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin) q rfl)
    (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin) p rfl)
    (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin)
    (ofPath_mem_gradeBy D.degree q) (ofPath_mem_gradeBy D.degree p)]
  simp [mul_comm]

lemma shuffleInclL_idem_mul_inclR_idem (i j : Fin n) :
    (shuffleInclL D isPin hpin_free).toAlgebraHom (vertexIdempotent R i) *
        (shuffleInclR D isPin hpin_free).toAlgebraHom (vertexIdempotent R j) =
      Finsupp.single (shuffleNil isPin i j) 1 := by
  rw [vertexIdempotent_eq_ofPath, vertexIdempotent_eq_ofPath, shuffleInclL_mul_inclR_ofPath]
  simp only [pinCount_nil, List.replicate_zero, List.append_nil]
  rw [embedShuffle_ofPath [] _ _ ⟨rfl, rfl⟩]; rfl

lemma shuffleInclL_comm_R_ofPath (p q : TauCeti.Quiver.TotalPath (Fin n))
    (hpq : pinCount isPin p.2.2 = 0 ∨ pinCount isPin q.2.2 = 0) :
    (shuffleInclR D isPin hpin_free).toAlgebraHom (ofPath q) *
        (shuffleInclL D isPin hpin_free).toAlgebraHom (ofPath p) =
      ((p.2.2.addWeight D.degree * q.2.2.addWeight D.degree).negOnePow : ℤ) •
        ((shuffleInclL D isPin hpin_free).toAlgebraHom (ofPath p) *
          (shuffleInclR D isPin hpin_free).toAlgebraHom (ofPath q)) := by
  rw [shuffleInclR_mul_inclL_ofPath, shuffleInclL_mul_inclR_ofPath]
  rcases hpq with hp | hq
  · rw [hp, List.replicate_zero, List.nil_append, List.append_nil]
  · rw [hq, List.replicate_zero, List.nil_append, List.append_nil]

/-- `shuffleInclL` and `shuffleInclR` graded-commute on homogeneous elements whenever either factor
is pin-free. -/
lemma shuffleInclL_comm_R {dx dy : ℤ} {x y : pathAlgebra R (Fin n)}
    (hx : x ∈ gradeBy R D.degree dx) (hy : y ∈ gradeBy R D.degree dy)
    (hpf : IsPinFree isPin x ∨ IsPinFree isPin y) :
    (shuffleInclR D isPin hpin_free).toAlgebraHom y *
        (shuffleInclL D isPin hpin_free).toAlgebraHom x =
      ((dx * dy).negOnePow : ℤ) •
        ((shuffleInclL D isPin hpin_free).toAlgebraHom x *
          (shuffleInclR D isPin hpin_free).toAlgebraHom y) := by
  rw [mem_gradeBy_iff] at hx hy
  rw [pathAlgebra_eq_sum x, pathAlgebra_eq_sum y, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul,
    Finset.smul_sum]
  simp_rw [Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  simp only [map_smul, smul_mul_assoc, mul_smul_comm]
  conv_rhs =>
    rw [smul_comm ((dx * dy).negOnePow : ℤ) ((pathAlgebraBasis R (Fin n)).repr y q),
        smul_comm ((dx * dy).negOnePow : ℤ) ((pathAlgebraBasis R (Fin n)).repr x p),
        smul_comm ((pathAlgebraBasis R (Fin n)).repr y q) ((pathAlgebraBasis R (Fin n)).repr x p)]
  congr 1; congr 1
  rw [← hx p hp, ← hy q hq]
  exact shuffleInclL_comm_R_ofPath D isPin hpin_free p q (hpf.imp (fun h ↦ h p hp) (fun h ↦ h q hq))

end Inclusions

/-! ## Section 6: Universal property and uniqueness -/

section Universal

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]

/-- Factorization of a path `p : i ⟶ j` at its leftmost (outermost `cons`) pin arrow:
`p = (rest.cons arrow).comp pref`, with `pref` pin-free and `isPin arrow = true`. -/
structure FirstPinSplit (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) {i j : Fin n}
    (p : Quiver.Path i j) where
  mid₁ : Fin n
  mid₂ : Fin n
  rest : Quiver.Path i mid₁
  arrow : Q.Hom mid₁ mid₂
  pref : Quiver.Path mid₂ j
  hpin : isPin arrow = true
  hpref : pinCount isPin pref = 0
  heq : (rest.cons arrow).comp pref = p

/-- Split a path with at least one pin arrow at its leftmost pin arrow. -/
def splitFirstPin (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) {i : Fin n} :
    ∀ {j : Fin n} (p : Quiver.Path i j), 0 < pinCount isPin p → FirstPinSplit isPin p
  | _, .nil, h => absurd h (by simp)
  | _, .cons q a, h =>
    if ha : isPin a = true then
      ⟨_, _, q, a, .nil, ha, rfl, rfl⟩
    else
      let s := splitFirstPin isPin q (by
        have haf : isPin a = false := Bool.eq_false_iff.mpr ha
        simpa [haf] using h)
      ⟨s.mid₁, s.mid₂, s.rest, s.arrow, s.pref.cons a, s.hpin,
        by have haf : isPin a = false := Bool.eq_false_iff.mpr ha; simp [haf, s.hpref],
        by rw [Quiver.Path.comp_cons, s.heq]⟩

lemma FirstPinSplit.pinCount_eq {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {i j : Fin n}
    {p : Quiver.Path i j} (s : FirstPinSplit isPin p) :
    pinCount isPin p = 1 + pinCount isPin s.rest := by
  rcases s with ⟨m₁, m₂, rest, arrow, pref, hpin, hpref, rfl⟩
  rw [pinCount_comp, pinCount_cons, hpref, hpin]; simp

lemma FirstPinSplit.ofPath_eq {R : Type} [CommRing R]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {i j : Fin n}
    {p : Quiver.Path i j} (s : FirstPinSplit isPin p) :
    (ofPath ⟨i, j, p⟩ : pathAlgebra R (Fin n)) =
      ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow * ofPath ⟨i, s.mid₁, s.rest⟩ := by
  rcases s with ⟨m₁, m₂, rest, arrow, pref, hpin, hpref, rfl⟩
  rw [← ofPath_mul_ofPath_of_comp, ofPath_cons_eq, mul_assoc]

lemma FirstPinSplit.addWeight_eq (wt : ∀ {i j : Fin n}, Q.Hom i j → ℤ)
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {i j : Fin n}
    {p : Quiver.Path i j} (s : FirstPinSplit isPin p) :
    p.addWeight wt = (s.pref.addWeight wt + wt s.arrow) + s.rest.addWeight wt := by
  rcases s with ⟨m₁, m₂, rest, arrow, pref, hpin, hpref, rfl⟩
  rw [Quiver.Path.addWeight_comp, Quiver.Path.addWeight_cons]; ring

/-- Uniqueness of the leftmost-pin factorization. -/
private lemma firstPinSplit_unique {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool}
    {i j₁ j₂ k₁ k₂ l : Fin n}
    (pref₁ : Quiver.Path k₁ l) (a₁ : Q.Hom j₁ k₁) (rest₁ : Quiver.Path i j₁)
    (pref₂ : Quiver.Path k₂ l) (a₂ : Q.Hom j₂ k₂) (rest₂ : Quiver.Path i j₂)
    (hpref₁ : pinCount isPin pref₁ = 0) (ha₁ : isPin a₁ = true)
    (hpref₂ : pinCount isPin pref₂ = 0) (ha₂ : isPin a₂ = true)
    (heq : (rest₁.cons a₁).comp pref₁ = (rest₂.cons a₂).comp pref₂) :
    (ofPath ⟨k₁, l, pref₁⟩ * ofArrow a₁ : pathAlgebra R (Fin n)) =
      ofPath ⟨k₂, l, pref₂⟩ * ofArrow a₂ ∧
    (⟨i, j₁, rest₁⟩ : TauCeti.Quiver.TotalPath (Fin n)) = ⟨i, j₂, rest₂⟩ := by
  cases pref₁ with
  | nil =>
    cases pref₂ with
    | nil =>
      simp only [Quiver.Path.comp_nil] at heq
      cases heq
      exact ⟨rfl, rfl⟩
    | cons pref₂ b₂ =>
      rw [Quiver.Path.comp_nil, Quiver.Path.comp_cons] at heq
      cases heq
      simp [ha₁] at hpref₂
  | cons pref₁ b₁ =>
    cases pref₂ with
    | nil =>
      rw [Quiver.Path.comp_nil, Quiver.Path.comp_cons] at heq
      cases heq
      simp [ha₂] at hpref₁
    | cons pref₂ b₂ =>
      rw [Quiver.Path.comp_cons, Quiver.Path.comp_cons] at heq
      have hcons_inj : ∀ {u v₁ v₂ w : Fin n} {p₁ : Quiver.Path u v₁} {e₁ : Q.Hom v₁ w}
          {p₂ : Quiver.Path u v₂} {e₂ : Q.Hom v₂ w},
          p₁.cons e₁ = p₂.cons e₂ → ∃ hv : v₁ = v₂, HEq p₁ p₂ ∧ HEq e₁ e₂ := by
        rintro _ _ _ _ _ _ _ _ h; cases h; exact ⟨rfl, HEq.rfl, HEq.rfl⟩
      obtain ⟨hk, hp', hb'⟩ := hcons_inj heq
      cases hk
      cases eq_of_heq hb'
      have hp'' := eq_of_heq hp'
      have hb : isPin b₁ = false := by cases h : isPin b₁ <;> simp [h] at hpref₁ ⊢
      simp only [pinCount_cons, hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpref₁ hpref₂
      obtain ⟨h1, h2⟩ := firstPinSplit_unique pref₁ a₁ rest₁ pref₂ a₂ rest₂
        hpref₁ ha₁ hpref₂ ha₂ hp''
      refine ⟨?_, h2⟩
      rw [ofPath_cons_eq, ofPath_cons_eq, mul_assoc, mul_assoc, h1]

variable (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)

/-- Recursive evaluation of a shuffle basis triple `(w, p, q)` into a target DGA `E`. -/
def evalShuffle {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ f₂ : D.algebra.Hom E) :
    ∀ (w : List Bool) (p q : TauCeti.Quiver.TotalPath (Fin n)),
      pinCount isPin p.2.2 = w.count false → pinCount isPin q.2.2 = w.count true → E.A
  | [], p, q, _, _ => f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (ofPath q)
  | false :: w', ⟨i, j, p⟩, q, hp, hq =>
    let s := splitFirstPin isPin p (by simp only [List.count_cons_self] at hp; omega)
    f₁.toAlgebraHom (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow) *
      evalShuffle f₁ f₂ w' ⟨i, s.mid₁, s.rest⟩ q
        (by have h1 := s.pinCount_eq; simp only [List.count_cons_self] at hp; dsimp only; omega)
        (by simp only [List.count_cons_of_ne (by decide : false ≠ true)] at hq; exact hq)
  | true :: w', p, ⟨k, l, q⟩, hp, hq =>
    let s := splitFirstPin isPin q (by simp only [List.count_cons_self] at hq; omega)
    ((p.2.2.addWeight D.degree * (s.pref.addWeight D.degree + D.degree s.arrow)).negOnePow : ℤ) •
      (f₂.toAlgebraHom (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow) *
        evalShuffle f₁ f₂ w' p ⟨k, s.mid₁, s.rest⟩
          (by simp only [List.count_cons_of_ne (by decide : true ≠ false)] at hp; exact hp)
          (by have h1 := s.pinCount_eq; simp only [List.count_cons_self] at hq; dsimp only; omega))

private lemma evalShuffle_cons_false {E : DifferentialGradedAlgebra.{0, 0} R}
    (f₁ f₂ : D.algebra.Hom E) (w' : List Bool) {i j₁ j₂ l : Fin n}
    (pref : Quiver.Path j₂ l) (a : Q.Hom j₁ j₂) (rest : Quiver.Path i j₁)
    (q : TauCeti.Quiver.TotalPath (Fin n))
    (hpref : pinCount isPin pref = 0) (ha : isPin a = true)
    (hrest : pinCount isPin rest = w'.count false) (hq : pinCount isPin q.2.2 = w'.count true)
    (hp : pinCount isPin ((rest.cons a).comp pref) = (false :: w').count false)
    (hq' : pinCount isPin q.2.2 = (false :: w').count true) :
    evalShuffle D isPin f₁ f₂ (false :: w') ⟨i, l, (rest.cons a).comp pref⟩ q hp hq' =
      f₁.toAlgebraHom (ofPath ⟨j₂, l, pref⟩ * ofArrow a) *
        evalShuffle D isPin f₁ f₂ w' ⟨i, j₁, rest⟩ q hrest hq := by
  dsimp only [evalShuffle]
  set s := splitFirstPin isPin ((rest.cons a).comp pref) (by simp at hp; omega)
  obtain ⟨h1, h2⟩ := firstPinSplit_unique (R := R) s.pref s.arrow s.rest pref a rest
    s.hpref s.hpin hpref ha s.heq
  rw [h1]
  congr 1
  have hev : ∀ {u v : TauCeti.Quiver.TotalPath (Fin n)} (h : u = v) hu hv hu' hv',
      evalShuffle D isPin f₁ f₂ w' u q hu hu' = evalShuffle D isPin f₁ f₂ w' v q hv hv' := by
    rintro _ _ rfl _ _ _ _; rfl
  exact hev h2 _ _ _ _

private lemma evalShuffle_cons_true {E : DifferentialGradedAlgebra.{0, 0} R}
    (f₁ f₂ : D.algebra.Hom E) (w' : List Bool) (p : TauCeti.Quiver.TotalPath (Fin n))
    {i j₁ j₂ l : Fin n}
    (pref : Quiver.Path j₂ l) (a : Q.Hom j₁ j₂) (rest : Quiver.Path i j₁)
    (hpref : pinCount isPin pref = 0) (ha : isPin a = true)
    (hp : pinCount isPin p.2.2 = w'.count false) (hrest : pinCount isPin rest = w'.count true)
    (hp' : pinCount isPin p.2.2 = (true :: w').count false)
    (hq : pinCount isPin ((rest.cons a).comp pref) = (true :: w').count true) :
    evalShuffle D isPin f₁ f₂ (true :: w') p ⟨i, l, (rest.cons a).comp pref⟩ hp' hq =
      ((p.2.2.addWeight D.degree * (pref.addWeight D.degree + D.degree a)).negOnePow : ℤ) •
        (f₂.toAlgebraHom (ofPath ⟨j₂, l, pref⟩ * ofArrow a) *
          evalShuffle D isPin f₁ f₂ w' p ⟨i, j₁, rest⟩ hp hrest) := by
  dsimp only [evalShuffle]
  set s := splitFirstPin isPin ((rest.cons a).comp pref) (by simp at hq; omega)
  obtain ⟨h1, h2⟩ := firstPinSplit_unique (R := R) s.pref s.arrow s.rest pref a rest
    s.hpref s.hpin hpref ha s.heq
  have hwt : s.pref.addWeight D.degree + D.degree s.arrow = pref.addWeight D.degree + D.degree a := by
    have hs1 := s.addWeight_eq D.degree
    rw [Quiver.Path.addWeight_comp, Quiver.Path.addWeight_cons] at hs1
    have hrest_wt : s.rest.addWeight D.degree = rest.addWeight D.degree := by
      have := congrArg (fun t : TauCeti.Quiver.TotalPath (Fin n) ↦ t.2.2.addWeight D.degree) h2
      exact this
    omega
  rw [h1, hwt]
  congr 1; congr 1
  have hev : ∀ {u v : TauCeti.Quiver.TotalPath (Fin n)} (h : u = v) hu hv hu' hv',
      evalShuffle D isPin f₁ f₂ w' p u hu' hu = evalShuffle D isPin f₁ f₂ w' p v hv' hv := by
    rintro _ _ rfl _ _ _ _; rfl
  exact hev h2 _ _ _ _

/-- Underlying `R`-linear map of `shuffleLiftPair`. -/
def shuffleLiftLin {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ f₂ : D.algebra.Hom E) :
    (ShuffleIdx isPin →₀ R) →ₗ[R] E.A :=
  (Finsupp.basisSingleOne : Module.Basis (ShuffleIdx isPin) R _).constr R fun s ↦
    evalShuffle D isPin f₁ f₂ s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2

lemma shuffleLiftLin_single {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ f₂ : D.algebra.Hom E)
    (s : ShuffleIdx isPin) :
    shuffleLiftLin D isPin f₁ f₂ (Finsupp.single s 1) =
      evalShuffle D isPin f₁ f₂ s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2 := by
  dsimp only [shuffleLiftLin]
  rw [show Finsupp.single s (1 : R) = Finsupp.basisSingleOne s from rfl,
      Module.Basis.constr_basis]

lemma shuffleLiftLin_embed_ofPath {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ f₂ : D.algebra.Hom E)
    (w : List Bool) (p q : TauCeti.Quiver.TotalPath (Fin n))
    (hp : pinCount isPin p.2.2 = w.count false) (hq : pinCount isPin q.2.2 = w.count true) :
    shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w (ofPath p) (ofPath q)) =
      evalShuffle D isPin f₁ f₂ w p q hp hq := by
  rw [embedShuffle_ofPath w p q ⟨hp, hq⟩, shuffleLiftLin_single]

private lemma evalShuffle_left_mul_pinFree_L {E : DifferentialGradedAlgebra.{0, 0} R}
    (f₁ f₂ : D.algebra.Hom E)
    (hcomm : ∀ (p q : TauCeti.Quiver.TotalPath (Fin n)),
      pinCount isPin p.2.2 = 0 ∨ pinCount isPin q.2.2 = 0 →
      f₂.toAlgebraHom (ofPath q) * f₁.toAlgebraHom (ofPath p) =
        ((p.2.2.addWeight D.degree * q.2.2.addWeight D.degree).negOnePow : ℤ) •
          (f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (ofPath q))) :
    ∀ (w : List Bool) (p₁ p₂ q : TauCeti.Quiver.TotalPath (Fin n))
      (_ : pinCount isPin p₁.2.2 = 0)
      (hp₂ : pinCount isPin p₂.2.2 = w.count false) (hq : pinCount isPin q.2.2 = w.count true),
      f₁.toAlgebraHom (ofPath p₁) * evalShuffle D isPin f₁ f₂ w p₂ q hp₂ hq =
        shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w (ofPath p₁ * ofPath p₂) (ofPath q))
  | [], ⟨i₁, j₁, p₁⟩, ⟨i₂, j₂, p₂⟩, q, hp₁, hp₂, hq => by
    simp only [evalShuffle, ← mul_assoc, ← map_mul]
    by_cases h : j₂ = i₁
    · subst h
      rw [ofPath_mul_ofPath_of_comp,
        shuffleLiftLin_embed_ofPath D isPin f₁ f₂ [] _ _ (by rw [pinCount_comp, hp₁, hp₂, Nat.zero_add]) hq]
      rfl
    · rw [ofPath_mul_ofPath_of_not_composable h, map_zero, zero_mul, map_zero, LinearMap.zero_apply,
        map_zero]
  | false :: w', ⟨i₁, j₁, p₁⟩, ⟨i₂, j₂, p₂⟩, q, hp₁, hp₂, hq => by
    dsimp only [evalShuffle]
    set s := splitFirstPin isPin p₂ (by simp only [List.count_cons_self] at hp₂; omega)
    rw [← mul_assoc, ← map_mul, ← mul_assoc]
    by_cases h : j₂ = i₁
    · subst h
      rw [ofPath_mul_ofPath_of_comp, ofPath_mul_ofPath_of_comp,
        show p₂.comp p₁ = (s.rest.cons s.arrow).comp (s.pref.comp p₁) by
          rw [← Quiver.Path.comp_assoc, s.heq]]
      rw [shuffleLiftLin_embed_ofPath D isPin f₁ f₂ (false :: w') _ q
        (by rw [pinCount_comp, pinCount_comp, hp₁, s.hpref, pinCount_cons, s.hpin]
            have := s.pinCount_eq; simp at hp₂ ⊢; omega) hq]
      exact (evalShuffle_cons_false D isPin f₁ f₂ w' (s.pref.comp p₁) s.arrow s.rest q
        (by rw [pinCount_comp, hp₁, s.hpref]) s.hpin _ _ _ _).symm
    · rw [ofPath_mul_ofPath_of_not_composable h, ofPath_mul_ofPath_of_not_composable h]
      simp
  | true :: w', ⟨i₁, j₁, p₁⟩, ⟨i₂, j₂, p₂⟩, ⟨k, l, q⟩, hp₁, hp₂, hq => by
    dsimp only [evalShuffle]
    set s := splitFirstPin isPin q (by simp at hq; omega)
    rw [mul_smul_comm, ← mul_assoc]
    have hq_head : (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow : pathAlgebra R (Fin n)) =
        ofPath ⟨s.mid₁, l, s.arrow.toPath.comp s.pref⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
    have hc := hcomm ⟨i₁, j₁, p₁⟩ ⟨s.mid₁, l, s.arrow.toPath.comp s.pref⟩ (Or.inl hp₁)
    rw [← hq_head] at hc
    rw [Quiver.Path.addWeight_comp, Quiver.Hom.toPath, Quiver.Path.addWeight_cons,
      Quiver.Path.addWeight_nil, zero_add, add_comm] at hc
    have hc' : f₁.toAlgebraHom (ofPath ⟨i₁, j₁, p₁⟩) *
          f₂.toAlgebraHom (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow) =
        ((p₁.addWeight D.degree * (s.pref.addWeight D.degree + D.degree s.arrow)).negOnePow : ℤ) •
          (f₂.toAlgebraHom (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow) *
            f₁.toAlgebraHom (ofPath ⟨i₁, j₁, p₁⟩)) := by
      rw [hc, sgn_smul_smul]
    rw [hc', smul_mul_assoc, smul_smul, mul_assoc,
      evalShuffle_left_mul_pinFree_L f₁ f₂ hcomm w' ⟨i₁, j₁, p₁⟩ ⟨i₂, j₂, p₂⟩
        ⟨k, s.mid₁, s.rest⟩ hp₁ (by simpa using hp₂)
        (by have := s.pinCount_eq; simp only [List.count_cons_self] at hq; dsimp only; omega)]
    by_cases h : j₂ = i₁
    · subst h
      rw [ofPath_mul_ofPath_of_comp,
        shuffleLiftLin_embed_ofPath D isPin f₁ f₂ w' _ _ (by rw [pinCount_comp, hp₁]; simpa using hp₂) _,
        shuffleLiftLin_embed_ofPath D isPin f₁ f₂ (true :: w') _ _ (by rw [pinCount_comp, hp₁, Nat.zero_add, hp₂]) hq]
      dsimp only [evalShuffle]
      rw [Quiver.Path.addWeight_comp, add_mul, ← sgn_add, add_comm]
    · rw [ofPath_mul_ofPath_of_not_composable h]
      simp

private lemma evalShuffle_left_mul_pinFree_R {E : DifferentialGradedAlgebra.{0, 0} R}
    (f₁ f₂ : D.algebra.Hom E)
    (hcomm : ∀ (p q : TauCeti.Quiver.TotalPath (Fin n)),
      pinCount isPin p.2.2 = 0 ∨ pinCount isPin q.2.2 = 0 →
      f₂.toAlgebraHom (ofPath q) * f₁.toAlgebraHom (ofPath p) =
        ((p.2.2.addWeight D.degree * q.2.2.addWeight D.degree).negOnePow : ℤ) •
          (f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (ofPath q))) :
    ∀ (w : List Bool) (p q₁ q₂ : TauCeti.Quiver.TotalPath (Fin n))
      (_ : pinCount isPin q₁.2.2 = 0)
      (hp : pinCount isPin p.2.2 = w.count false) (hq₂ : pinCount isPin q₂.2.2 = w.count true),
      f₂.toAlgebraHom (ofPath q₁) * evalShuffle D isPin f₁ f₂ w p q₂ hp hq₂ =
        ((p.2.2.addWeight D.degree * q₁.2.2.addWeight D.degree).negOnePow : ℤ) •
          shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w (ofPath p) (ofPath q₁ * ofPath q₂))
  | [], p, ⟨i₁, j₁, q₁⟩, ⟨i₂, j₂, q₂⟩, hq₁, hp, hq₂ => by
    dsimp only [evalShuffle]
    rw [← mul_assoc, hcomm p ⟨i₁, j₁, q₁⟩ (Or.inr hq₁), smul_mul_assoc, mul_assoc, ← map_mul]
    congr 1
    by_cases h : j₂ = i₁
    · subst h
      rw [ofPath_mul_ofPath_of_comp,
        shuffleLiftLin_embed_ofPath D isPin f₁ f₂ [] p _ hp (by rw [pinCount_comp, hq₁, hq₂, Nat.zero_add])]
      rfl
    · rw [ofPath_mul_ofPath_of_not_composable h]
      simp
  | false :: w', ⟨i, j, p⟩, q₁, q₂, hq₁, hp, hq₂ => by
    dsimp only [evalShuffle]
    set s := splitFirstPin isPin p (by simp at hp; omega)
    rw [← mul_assoc]
    have hp_head : (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow : pathAlgebra R (Fin n)) =
        ofPath ⟨s.mid₁, j, s.arrow.toPath.comp s.pref⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
    have hc := hcomm ⟨s.mid₁, j, s.arrow.toPath.comp s.pref⟩ q₁ (Or.inr hq₁)
    rw [← hp_head, Quiver.Path.addWeight_comp, Quiver.Hom.toPath, Quiver.Path.addWeight_cons,
      Quiver.Path.addWeight_nil, zero_add, add_comm] at hc
    rw [hc, smul_mul_assoc, mul_assoc,
      evalShuffle_left_mul_pinFree_R f₁ f₂ hcomm w' ⟨i, s.mid₁, s.rest⟩ q₁ q₂ hq₁
        (by have := s.pinCount_eq; simp only [List.count_cons_self] at hp; dsimp only; omega) (by simpa using hq₂),
      mul_smul_comm, smul_smul]
    rcases q₁ with ⟨i₁, j₁, q₁⟩
    rcases q₂ with ⟨i₂, j₂, q₂⟩
    by_cases h : j₂ = i₁
    · subst h
      rw [ofPath_mul_ofPath_of_comp,
        shuffleLiftLin_embed_ofPath D isPin f₁ f₂ w' _ _ _ (by rw [pinCount_comp, hq₁]; simpa using hq₂),
        shuffleLiftLin_embed_ofPath D isPin f₁ f₂ (false :: w') _ _ hp (by rw [pinCount_comp, hq₁, hq₂, Nat.zero_add])]
      dsimp only [evalShuffle]
      rw [← sgn_add, ← add_mul, ← s.addWeight_eq D.degree]
    · rw [ofPath_mul_ofPath_of_not_composable h]
      simp
  | true :: w', p, ⟨i₁, j₁, q₁⟩, ⟨i₂, j₂, q₂⟩, hq₁, hp, hq₂ => by
    dsimp only [evalShuffle]
    set s := splitFirstPin isPin q₂ (by simp at hq₂; omega)
    rw [mul_smul_comm, ← mul_assoc, ← map_mul, ← mul_assoc]
    by_cases h : j₂ = i₁
    · subst h
      rw [ofPath_mul_ofPath_of_comp, ofPath_mul_ofPath_of_comp,
        show q₂.comp q₁ = (s.rest.cons s.arrow).comp (s.pref.comp q₁) by
          rw [← Quiver.Path.comp_assoc, s.heq],
        shuffleLiftLin_embed_ofPath D isPin f₁ f₂ (true :: w') p _ hp
          (by rw [pinCount_comp, pinCount_comp, hq₁, s.hpref, pinCount_cons, s.hpin]
              have := s.pinCount_eq; simp at hq₂ ⊢; omega),
        evalShuffle_cons_true D isPin f₁ f₂ w' p (s.pref.comp q₁) s.arrow s.rest
          (by rw [pinCount_comp, hq₁, s.hpref]) s.hpin
          (by simpa using hp) (by have := s.pinCount_eq; simp only [List.count_cons_self] at hq₂; omega)
          hp (by rw [pinCount_comp, pinCount_comp, hq₁, s.hpref, pinCount_cons, s.hpin]
                 have h1 := s.pinCount_eq
                 simp only [List.count_cons_self] at hq₂
                 simp only [List.count_cons_self, ↓reduceIte, Nat.zero_add]
                 omega),
        smul_smul, Quiver.Path.addWeight_comp, ← sgn_add]
      congr 1
      exact sgn_eq_of_even_sub ⟨-(p.2.2.addWeight D.degree * q₁.addWeight D.degree), by dsimp only [s]; ring⟩
    · rw [ofPath_mul_ofPath_of_not_composable h, ofPath_mul_ofPath_of_not_composable h]
      simp

private lemma evalShuffle_left_mul_pinFree_L_lin {E : DifferentialGradedAlgebra.{0, 0} R}
    (f₁ f₂ : D.algebra.Hom E)
    (hcomm : ∀ (p q : TauCeti.Quiver.TotalPath (Fin n)),
      pinCount isPin p.2.2 = 0 ∨ pinCount isPin q.2.2 = 0 →
      f₂.toAlgebraHom (ofPath q) * f₁.toAlgebraHom (ofPath p) =
        ((p.2.2.addWeight D.degree * q.2.2.addWeight D.degree).negOnePow : ℤ) •
          (f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (ofPath q)))
    (w : List Bool) {x₁ x₂ y : pathAlgebra R (Fin n)}
    (hx₁ : IsPinFree isPin x₁) (hx₂ : HasPinCount isPin (w.count false) x₂)
    (hy : HasPinCount isPin (w.count true) y) :
    f₁.toAlgebraHom x₁ * shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w x₂ y) =
      shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w (x₁ * x₂) y) := by
  refine hasPinCount_induction (fun u ↦
      f₁.toAlgebraHom u * shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w x₂ y) =
        shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w (u * x₂) y)) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, add_mul, LinearMap.add_apply, ha, hb])
    (fun r a ha ↦ by simp only [map_smul, smul_mul_assoc, LinearMap.smul_apply, ha]) ?_ hx₁
  intro p₁ hp₁
  refine hasPinCount_induction (fun u ↦
      f₁.toAlgebraHom (ofPath p₁) * shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w u y) =
        shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w (ofPath p₁ * u) y)) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, mul_add, LinearMap.add_apply, ha, hb])
    (fun r a ha ↦ by simp only [map_smul, mul_smul_comm, LinearMap.smul_apply, ha]) ?_ hx₂
  intro p₂ hp₂
  refine hasPinCount_induction (fun u ↦
      f₁.toAlgebraHom (ofPath p₁) *
          shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w (ofPath p₂) u) =
        shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w (ofPath p₁ * ofPath p₂) u)) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, mul_add, ha, hb])
    (fun r a ha ↦ by simp only [map_smul, mul_smul_comm, ha]) ?_ hy
  intro q hq
  rw [shuffleLiftLin_embed_ofPath D isPin f₁ f₂ w p₂ q hp₂ hq]
  exact evalShuffle_left_mul_pinFree_L D isPin f₁ f₂ hcomm w p₁ p₂ q hp₁ hp₂ hq

private lemma evalShuffle_left_mul_pinFree_R_lin {E : DifferentialGradedAlgebra.{0, 0} R}
    (f₁ f₂ : D.algebra.Hom E)
    (hcomm : ∀ (p q : TauCeti.Quiver.TotalPath (Fin n)),
      pinCount isPin p.2.2 = 0 ∨ pinCount isPin q.2.2 = 0 →
      f₂.toAlgebraHom (ofPath q) * f₁.toAlgebraHom (ofPath p) =
        ((p.2.2.addWeight D.degree * q.2.2.addWeight D.degree).negOnePow : ℤ) •
          (f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (ofPath q)))
    (w : List Bool) {p : TauCeti.Quiver.TotalPath (Fin n)} {y₁ y₂ : pathAlgebra R (Fin n)}
    {dy₁ : ℤ} (hy₁ : IsPinFree isPin y₁) (hdy₁ : y₁ ∈ gradeBy R D.degree dy₁)
    (hp : pinCount isPin p.2.2 = w.count false) (hy₂ : HasPinCount isPin (w.count true) y₂) :
    f₂.toAlgebraHom y₁ * shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w (ofPath p) y₂) =
      ((p.2.2.addWeight D.degree * dy₁).negOnePow : ℤ) •
        shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w (ofPath p) (y₁ * y₂)) := by
  refine hasPinCount_gradeBy_induction (fun u ↦
      f₂.toAlgebraHom u * shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w (ofPath p) y₂) =
        ((p.2.2.addWeight D.degree * dy₁).negOnePow : ℤ) •
          shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w (ofPath p) (u * y₂))) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, add_mul, smul_add, ha, hb])
    (fun r a ha ↦ by simp only [map_smul, smul_mul_assoc, smul_comm _ r, ha]) ?_ hy₁ hdy₁
  intro q₁ hq₁ hdq₁
  refine hasPinCount_induction (fun u ↦
      f₂.toAlgebraHom (ofPath q₁) *
          shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w (ofPath p) u) =
        ((p.2.2.addWeight D.degree * dy₁).negOnePow : ℤ) •
          shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w (ofPath p) (ofPath q₁ * u))) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, mul_add, smul_add, ha, hb])
    (fun r a ha ↦ by simp only [map_smul, mul_smul_comm, smul_comm _ r, ha]) ?_ hy₂
  intro q₂ hq₂
  rw [shuffleLiftLin_embed_ofPath D isPin f₁ f₂ w p q₂ hp hq₂, ← hdq₁]
  exact evalShuffle_left_mul_pinFree_R D isPin f₁ f₂ hcomm w p q₁ q₂ hq₁ hp hq₂

private lemma evalShuffle_left_mul_head_L {E : DifferentialGradedAlgebra.{0, 0} R}
    (f₁ f₂ : D.algebra.Hom E) (w' : List Bool) {j₁ j₂ : Fin n}
    (a : Q.Hom j₁ j₂) (ha : isPin a = true)
    {x₁ x₂ y : pathAlgebra R (Fin n)} (hx₁ : IsPinFree isPin x₁)
    (hx₁r : x₁ * vertexIdempotent R j₂ = x₁)
    (hx₂ : HasPinCount isPin (w'.count false) x₂) (hx₂l : vertexIdempotent R j₁ * x₂ = x₂)
    (hy : HasPinCount isPin (w'.count true) y) :
    f₁.toAlgebraHom (x₁ * ofArrow a) * shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w' x₂ y) =
      shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin (false :: w') (x₁ * ofArrow a * x₂) y) := by
  have hx₁_ind : ∀ u : pathAlgebra R (Fin n), HasPinCount isPin 0 u →
      u * vertexIdempotent R j₂ = u →
      f₁.toAlgebraHom (u * ofArrow a) * shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w' x₂ y) =
        shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin (false :: w') (u * ofArrow a * x₂) y) := by
    intro u hu hur
    rw [← hur, pathAlgebra_eq_sum u, Finset.sum_mul]
    simp only [Finset.sum_mul, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun ⟨i₁, k₁, pref⟩ hpref ↦ ?_
    rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    simp only [map_smul, smul_mul_assoc, LinearMap.smul_apply]
    congr 1
    by_cases h : i₁ = j₂
    · subst h
      rw [ofPath_mul_vertexIdempotent]
      refine hasPinCount_left_idem_induction (fun u ↦
          f₁.toAlgebraHom (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a) *
              shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w' u y) =
            shuffleLiftLin D isPin f₁ f₂
              (embedShuffle isPin (false :: w') (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a * u) y))
        (by simp)
        (fun a b ha' hb' ↦ by simp only [map_add, mul_add, LinearMap.add_apply, ha', hb'])
        (fun r a ha' ↦ by simp only [map_smul, mul_smul_comm, LinearMap.smul_apply, ha'])
        ?_ hx₂ hx₂l
      intro i₂ rest hrest
      refine hasPinCount_induction (fun u ↦
          f₁.toAlgebraHom (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a) *
              shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w' (ofPath ⟨i₂, j₁, rest⟩) u) =
            shuffleLiftLin D isPin f₁ f₂
              (embedShuffle isPin (false :: w')
                (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a * ofPath ⟨i₂, j₁, rest⟩) u)) (by simp)
        (fun a b ha' hb' ↦ by simp only [map_add, mul_add, ha', hb'])
        (fun r a ha' ↦ by simp only [map_smul, mul_smul_comm, ha']) ?_ hy
      intro q hq
      rw [shuffleLiftLin_embed_ofPath D isPin f₁ f₂ w' ⟨i₂, j₁, rest⟩ q hrest hq,
        mul_assoc, ← ofPath_cons_eq rest a, ofPath_mul_ofPath_of_comp,
        shuffleLiftLin_embed_ofPath D isPin f₁ f₂ (false :: w') _ q
          (by rw [pinCount_comp, pinCount_cons, hu _ hpref, ha, hrest]; simp; omega)
          (by simpa using hq)]
      exact (evalShuffle_cons_false D isPin f₁ f₂ w' pref a rest q (hu _ hpref) ha hrest hq _ _).symm
    · rw [ofPath_mul_vertexIdempotent_of_ne ⟨i₁, k₁, pref⟩ (Ne.symm h)]; simp
  exact hx₁_ind x₁ hx₁ hx₁r

private lemma evalShuffle_left_mul_head_R {E : DifferentialGradedAlgebra.{0, 0} R}
    (f₁ f₂ : D.algebra.Hom E) (w' : List Bool) {j₁ j₂ : Fin n}
    (a : Q.Hom j₁ j₂) (ha : isPin a = true)
    {x y₁ y₂ : pathAlgebra R (Fin n)} {dx dy₁ : ℤ}
    (hx : HasPinCount isPin (w'.count false) x) (hdx : x ∈ gradeBy R D.degree dx)
    (hy₁ : IsPinFree isPin y₁) (hdy₁ : y₁ ∈ gradeBy R D.degree dy₁)
    (hy₁r : y₁ * vertexIdempotent R j₂ = y₁)
    (hy₂ : HasPinCount isPin (w'.count true) y₂) (hy₂l : vertexIdempotent R j₁ * y₂ = y₂) :
    ((dx * (dy₁ + D.degree a)).negOnePow : ℤ) •
      (f₂.toAlgebraHom (y₁ * ofArrow a) * shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w' x y₂)) =
      shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin (true :: w') x (y₁ * ofArrow a * y₂)) := by
  rw [← hy₁r]
  refine hasPinCount_gradeBy_induction (fun u ↦
      ((dx * (dy₁ + D.degree a)).negOnePow : ℤ) •
        (f₂.toAlgebraHom (u * vertexIdempotent R j₂ * ofArrow a) *
          shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w' x y₂)) =
        shuffleLiftLin D isPin f₁ f₂
          (embedShuffle isPin (true :: w') x (u * vertexIdempotent R j₂ * ofArrow a * y₂))) (by simp)
    (fun a b ha' hb' ↦ by simp only [add_mul, map_add, smul_add, ha', hb'])
    (fun r a ha' ↦ by simp only [smul_mul_assoc, map_smul, smul_comm _ r, ha']) ?_ hy₁ hdy₁
  rintro ⟨i₁, k₁, pref⟩ hpref hdpref
  by_cases h : i₁ = j₂
  · subst h
    rw [ofPath_mul_vertexIdempotent]
    refine hasPinCount_gradeBy_induction (fun u ↦
        ((dx * (dy₁ + D.degree a)).negOnePow : ℤ) •
          (f₂.toAlgebraHom (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a) *
            shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w' u y₂)) =
          shuffleLiftLin D isPin f₁ f₂
            (embedShuffle isPin (true :: w') u (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a * y₂))) (by simp)
      (fun a' b' ha' hb' ↦ by
        rw [map_add, LinearMap.add_apply, map_add, mul_add (f₂.toAlgebraHom _), smul_add, ha', hb',
          ← map_add, ← LinearMap.add_apply, ← map_add])
      (fun r a' ha' ↦ by
        simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_comm _ r, ha']) ?_ hx hdx
    intro p hp hdp
    refine hasPinCount_left_idem_induction (fun u ↦
        ((dx * (dy₁ + D.degree a)).negOnePow : ℤ) •
          (f₂.toAlgebraHom (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a) *
            shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w' (ofPath p) u)) =
          shuffleLiftLin D isPin f₁ f₂
            (embedShuffle isPin (true :: w') (ofPath p) (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a * u)))
      (by simp)
      (fun a' b' ha' hb' ↦ by
        rw [map_add, map_add, mul_add (f₂.toAlgebraHom _), smul_add, ha', hb',
          ← map_add, ← map_add, ← mul_add (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a)])
      (fun r a ha' ↦ by simp only [map_smul, mul_smul_comm, smul_comm _ r, ha']) ?_ hy₂ hy₂l
    intro i₂ rest hrest
    rw [shuffleLiftLin_embed_ofPath D isPin f₁ f₂ w' p ⟨i₂, j₁, rest⟩ hp hrest,
      mul_assoc, ← ofPath_cons_eq rest a, ofPath_mul_ofPath_of_comp,
      shuffleLiftLin_embed_ofPath D isPin f₁ f₂ (true :: w') p _
        (by simpa using hp)
        (by rw [pinCount_comp, pinCount_cons, hpref, ha, hrest]; simp; omega),
      ← hdp, ← hdpref]
    exact (evalShuffle_cons_true D isPin f₁ f₂ w' p pref a rest hpref ha hp hrest _ _).symm
  · rw [ofPath_mul_vertexIdempotent_of_ne ⟨i₁, k₁, pref⟩ (Ne.symm h)]; simp

lemma shuffleLiftPair_proofs {hpin_free : ∀ {i j : Fin n} (e : Q.Hom i j), IsPinFree isPin (D.boundary e)}
    {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ f₂ : D.algebra.Hom E)
    (hcomm : ∀ (p q : TauCeti.Quiver.TotalPath (Fin n)),
      pinCount isPin p.2.2 = 0 ∨ pinCount isPin q.2.2 = 0 →
      f₂.toAlgebraHom (ofPath q) * f₁.toAlgebraHom (ofPath p) =
        ((p.2.2.addWeight D.degree * q.2.2.addWeight D.degree).negOnePow : ℤ) •
          (f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (ofPath q))) :
    let g := shuffleLiftLin D isPin f₁ f₂
    g (shuffleOne R isPin) = 1 ∧
    (∀ a b, g (shuffleMulBil D isPin a b) = g a * g b) ∧
    (∀ m a, a ∈ shuffleGrading D isPin m → g a ∈ E.grading m) ∧
    (∀ a, g (shuffleD D isPin a) = E.d (g a)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shuffleOne, map_sum]
    simp_rw [map_sum, shuffleLiftLin_single D isPin, shuffleNil, evalShuffle,
      ← vertexIdempotent_eq_ofPath, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, ← one_def,
      map_one, mul_one]
  · intro a b
    refine Finsupp.induction_linear a (by simp)
      (fun x y hx hy ↦ by simp only [map_add, LinearMap.add_apply, add_mul, hx, hy]) (fun s₁ r₁ ↦ ?_)
    refine Finsupp.induction_linear b (by simp)
      (fun x y hx hy ↦ by simp only [map_add, mul_add, hx, hy]) (fun s₂ r₂ ↦ ?_)
    rw [show Finsupp.single s₁ r₁ = r₁ • Finsupp.single s₁ 1 by simp,
        show Finsupp.single s₂ r₂ = r₂ • Finsupp.single s₂ 1 by simp]
    simp only [map_smul, LinearMap.smul_apply, smul_mul_smul_comm, smul_smul]
    rw [mul_comm r₂ r₁]
    congr 1
    rcases s₁ with ⟨⟨w₁, p₁, q₁⟩, hp₁, hq₁⟩
    rcases s₂ with ⟨⟨w₂, p₂, q₂⟩, hp₂, hq₂⟩
    have hmul : ∀ (w₁ : List Bool) (p₁ q₁ : TauCeti.Quiver.TotalPath (Fin n))
        (hp₁ : pinCount isPin p₁.2.2 = w₁.count false)
        (hq₁ : pinCount isPin q₁.2.2 = w₁.count true),
        shuffleLiftLin D isPin f₁ f₂
          (shuffleMulBil D isPin (Finsupp.single ⟨(w₁, p₁, q₁), hp₁, hq₁⟩ 1)
            (Finsupp.single ⟨(w₂, p₂, q₂), hp₂, hq₂⟩ 1)) =
        evalShuffle D isPin f₁ f₂ w₁ p₁ q₁ hp₁ hq₁ *
          evalShuffle D isPin f₁ f₂ w₂ p₂ q₂ hp₂ hq₂ := by
      intro w₁
      induction w₁ with
      | nil =>
        intro p₁ q₁ hp₁ hq₁
        rw [shuffleMulBil_single D isPin, shuffleMulIdx, List.nil_append, map_zsmul]
        dsimp only [evalShuffle]
        rw [mul_assoc,
          evalShuffle_left_mul_pinFree_R D isPin f₁ f₂ hcomm w₂ p₂ q₁ q₂ hq₁ hp₂ hq₂,
          mul_smul_comm,
          evalShuffle_left_mul_pinFree_L_lin D isPin f₁ f₂ hcomm w₂ (HasPinCount.ofPath _ hp₁)
            (HasPinCount.ofPath _ hp₂)
            (by simpa using (HasPinCount.ofPath _ hq₁).mul (HasPinCount.ofPath _ hq₂)),
          mul_comm]
      | cons b w₁' ih =>
        cases b
        · rintro ⟨i₁, j₁, p₁⟩ q₁ hp₁ hq₁
          dsimp only [evalShuffle]
          set s := splitFirstPin isPin p₁ (by simp only [List.count_cons_self] at hp₁; omega)
          rw [mul_assoc, ← ih ⟨i₁, s.mid₁, s.rest⟩ q₁
            (by have := s.pinCount_eq; simp only [List.count_cons_self] at hp₁; dsimp only; omega) (by simpa using hq₁),
            shuffleMulBil_single D isPin, shuffleMulIdx, shuffleMulBil_single D isPin, shuffleMulIdx]
          dsimp only
          rw [map_zsmul, map_zsmul, mul_smul_comm]
          congr 1
          rw [evalShuffle_left_mul_head_L D isPin f₁ f₂ (w₁' ++ w₂) s.arrow s.hpin
            (HasPinCount.ofPath _ s.hpref) (ofPath_mul_vertexIdempotent s.pref)
            (by rw [List.count_append]
                exact (HasPinCount.ofPath _ (by have := s.pinCount_eq; simp only [List.count_cons_self] at hp₁; dsimp only; omega)).mul
                  (HasPinCount.ofPath _ hp₂))
            (by rw [← mul_assoc, vertexIdempotent_mul_ofPath])
            (by rw [List.count_append]
                exact (HasPinCount.ofPath _ (by simpa using hq₁)).mul (HasPinCount.ofPath _ hq₂)),
            ← mul_assoc, ← s.ofPath_eq (R := R)]
          rfl
        · rintro p₁ ⟨k₁, l₁, q₁⟩ hp₁ hq₁
          dsimp only [evalShuffle]
          set s := splitFirstPin isPin q₁ (by simp only [List.count_cons_self] at hq₁; omega)
          rw [smul_mul_assoc, mul_assoc, ← ih p₁ ⟨k₁, s.mid₁, s.rest⟩
            (by simpa using hp₁) (by have := s.pinCount_eq; simp only [List.count_cons_self] at hq₁; dsimp only; omega),
            shuffleMulBil_single D isPin, shuffleMulIdx, shuffleMulBil_single D isPin, shuffleMulIdx]
          dsimp only
          rw [map_zsmul, map_zsmul, mul_smul_comm, smul_smul]
          have hhead := evalShuffle_left_mul_head_R D isPin f₁ f₂ (w₁' ++ w₂) s.arrow s.hpin
            (dx := p₁.2.2.addWeight D.degree + p₂.2.2.addWeight D.degree)
            (dy₁ := s.pref.addWeight D.degree)
            (by rw [List.count_append]
                exact (HasPinCount.ofPath _ (by simpa using hp₁)).mul (HasPinCount.ofPath _ hp₂))
            (ofPath_mul_ofPath_mem_gradeBy p₁ p₂)
            (HasPinCount.ofPath _ s.hpref) (ofPath_mem_gradeBy D.degree ⟨s.mid₂, l₁, s.pref⟩)
            (ofPath_mul_vertexIdempotent s.pref)
            (by rw [List.count_append]
                exact (HasPinCount.ofPath (R := R) ⟨k₁, s.mid₁, s.rest⟩
                  (by have := s.pinCount_eq; simp only [List.count_cons_self] at hq₁; dsimp only; omega)).mul
                  (HasPinCount.ofPath _ hq₂))
            (by rw [← mul_assoc, vertexIdempotent_mul_ofPath])
          rw [← mul_assoc, ← s.ofPath_eq (R := R)] at hhead
          change ((q₁.addWeight D.degree * p₂.2.2.addWeight D.degree).negOnePow : ℤ) •
            shuffleLiftLin D isPin f₁ f₂
              (embedShuffle isPin (true :: (w₁' ++ w₂)) (ofPath p₁ * ofPath p₂)
                (ofPath ⟨k₁, l₁, q₁⟩ * ofPath q₂)) = _
          rw [← hhead, smul_smul]
          congr 1
          rw [← sgn_add, ← sgn_add, s.addWeight_eq D.degree]
          exact sgn_eq_of_even_sub ⟨(s.pref.addWeight D.degree + D.degree s.arrow) * p₂.2.2.addWeight D.degree, by ring⟩
    rw [shuffleLiftLin_single D isPin, shuffleLiftLin_single D isPin]
    exact hmul w₁ p₁ q₁ hp₁ hq₁
  · intro m a ha
    rw [shuffleGrading_eq_span] at ha
    refine Submodule.span_induction
      (p := fun u _ ↦ shuffleLiftLin D isPin f₁ f₂ u ∈ E.grading m)
      ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
      (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) ha
    rintro _ ⟨⟨⟨w, p, q⟩, hp, hq⟩, rfl, rfl⟩
    rw [shuffleLiftLin_single D isPin]
    have hgr : ∀ (w : List Bool) (p q : TauCeti.Quiver.TotalPath (Fin n))
        (hp : pinCount isPin p.2.2 = w.count false) (hq : pinCount isPin q.2.2 = w.count true),
        evalShuffle D isPin f₁ f₂ w p q hp hq ∈
          E.grading (p.2.2.addWeight D.degree + q.2.2.addWeight D.degree) := by
      intro w
      induction w with
      | nil =>
        intro p q _ _
        exact SetLike.mul_mem_graded
          (f₁.map_grading _ _ (ofPath_mem_gradeBy D.degree p))
          (f₂.map_grading _ _ (ofPath_mem_gradeBy D.degree q))
      | cons b w' ih =>
        cases b
        · rintro ⟨i, j, p⟩ q hp hq
          dsimp only [evalShuffle]
          set s := splitFirstPin isPin p (by simp only [List.count_cons_self] at hp; omega)
          have hm := SetLike.mul_mem_graded
            (f₁.map_grading _ _ (SetLike.mul_mem_graded
              (ofPath_mem_gradeBy D.degree ⟨s.mid₂, j, s.pref⟩)
              (ofArrow_mem_gradeBy D.degree s.arrow)))
            (ih ⟨i, s.mid₁, s.rest⟩ q
              (by have := s.pinCount_eq; simp only [List.count_cons_self] at hp; dsimp only; omega) (by simpa using hq))
          rwa [← add_assoc, ← s.addWeight_eq D.degree] at hm
        · rintro p ⟨k, l, q⟩ hp hq
          dsimp only [evalShuffle]
          set s := splitFirstPin isPin q (by simp only [List.count_cons_self] at hq; omega)
          have hm := zsmul_mem (SetLike.mul_mem_graded
            (f₂.map_grading _ _ (SetLike.mul_mem_graded
              (ofPath_mem_gradeBy D.degree ⟨s.mid₂, l, s.pref⟩)
              (ofArrow_mem_gradeBy D.degree s.arrow)))
            (ih p ⟨k, s.mid₁, s.rest⟩
              (by simpa using hp) (by have := s.pinCount_eq; simp only [List.count_cons_self] at hq; dsimp only; omega)))
            ((p.2.2.addWeight D.degree * (s.pref.addWeight D.degree + D.degree s.arrow)).negOnePow : ℤ)
          rwa [show s.pref.addWeight D.degree + D.degree s.arrow +
              (p.2.2.addWeight D.degree + s.rest.addWeight D.degree) =
              p.2.2.addWeight D.degree + q.addWeight D.degree by
            rw [s.addWeight_eq D.degree]; ring] at hm
    exact hgr w p q hp hq
  · intro a
    refine Finsupp.induction_linear a (by simp)
      (fun x y hx hy ↦ by simp only [map_add, hx, hy]) (fun s r ↦ ?_)
    rw [show Finsupp.single s r = r • Finsupp.single s 1 by simp, map_smul, map_smul,
      map_smul, map_smul]
    congr 1
    rcases s with ⟨⟨w, p, q⟩, hp, hq⟩
    have hnil_lin : ∀ {x y : pathAlgebra R (Fin n)}, IsPinFree isPin x → IsPinFree isPin y →
        shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin [] x y) =
          f₁.toAlgebraHom x * f₂.toAlgebraHom y := fun {x y} hx hy ↦ by
      refine hasPinCount_induction (fun u ↦
          shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin [] u y) =
            f₁.toAlgebraHom u * f₂.toAlgebraHom y) (by simp)
        (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, add_mul, ha, hb])
        (fun r a ha ↦ by simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, ha]) ?_ hx
      intro p hp
      refine hasPinCount_induction (fun u ↦
          shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin [] (ofPath p) u) =
            f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom u) (by simp)
        (fun a b ha hb ↦ by simp only [map_add, mul_add, ha, hb])
        (fun r a ha ↦ by simp only [map_smul, mul_smul_comm, ha]) ?_ hy
      intro q hq
      exact shuffleLiftLin_embed_ofPath D isPin f₁ f₂ [] p q hp hq
    have hgr_eval : ∀ (w : List Bool) (p q : TauCeti.Quiver.TotalPath (Fin n))
        (hp : pinCount isPin p.2.2 = w.count false) (hq : pinCount isPin q.2.2 = w.count true),
        evalShuffle D isPin f₁ f₂ w p q hp hq ∈
          E.grading (p.2.2.addWeight D.degree + q.2.2.addWeight D.degree) := by
      intro w
      induction w with
      | nil =>
        intro p q _ _
        exact SetLike.mul_mem_graded
          (f₁.map_grading _ _ (ofPath_mem_gradeBy D.degree p))
          (f₂.map_grading _ _ (ofPath_mem_gradeBy D.degree q))
      | cons b w' ih =>
        cases b
        · rintro ⟨i, j, p⟩ q hp hq
          dsimp only [evalShuffle]
          set s := splitFirstPin isPin p (by simp only [List.count_cons_self] at hp; omega)
          have hm := SetLike.mul_mem_graded
            (f₁.map_grading _ _ (SetLike.mul_mem_graded
              (ofPath_mem_gradeBy D.degree ⟨s.mid₂, j, s.pref⟩)
              (ofArrow_mem_gradeBy D.degree s.arrow)))
            (ih ⟨i, s.mid₁, s.rest⟩ q
              (by have := s.pinCount_eq; simp only [List.count_cons_self] at hp; dsimp only; omega) (by simpa using hq))
          rwa [← add_assoc, ← s.addWeight_eq D.degree] at hm
        · rintro p ⟨k, l, q⟩ hp hq
          dsimp only [evalShuffle]
          set s := splitFirstPin isPin q (by simp only [List.count_cons_self] at hq; omega)
          have hm := zsmul_mem (SetLike.mul_mem_graded
            (f₂.map_grading _ _ (SetLike.mul_mem_graded
              (ofPath_mem_gradeBy D.degree ⟨s.mid₂, l, s.pref⟩)
              (ofArrow_mem_gradeBy D.degree s.arrow)))
            (ih p ⟨k, s.mid₁, s.rest⟩
              (by simpa using hp) (by have := s.pinCount_eq; simp only [List.count_cons_self] at hq; dsimp only; omega)))
            ((p.2.2.addWeight D.degree * (s.pref.addWeight D.degree + D.degree s.arrow)).negOnePow : ℤ)
          rwa [show s.pref.addWeight D.degree + D.degree s.arrow +
              (p.2.2.addWeight D.degree + s.rest.addWeight D.degree) =
              p.2.2.addWeight D.degree + q.addWeight D.degree by
            rw [s.addWeight_eq D.degree]; ring] at hm
    have hd_all : ∀ (w : List Bool) (p q : TauCeti.Quiver.TotalPath (Fin n))
        (hp : pinCount isPin p.2.2 = w.count false) (hq : pinCount isPin q.2.2 = w.count true),
        shuffleLiftLin D isPin f₁ f₂ (shuffleD D isPin (Finsupp.single ⟨(w, p, q), hp, hq⟩ 1)) =
          E.d (evalShuffle D isPin f₁ f₂ w p q hp hq) := by
      intro w
      induction w with
      | nil =>
        intro p q hp hq
        rw [shuffleD_single D isPin, shuffleDIdx]
        dsimp only [evalShuffle]
        simp only [List.count_nil, Finset.range_zero, Finset.sum_empty, add_zero, map_add, map_zsmul]
        rw [hnil_lin (dKeep_hasPinCount D isPin hpin_free (HasPinCount.ofPath _ hp))
              (HasPinCount.ofPath _ hq),
            hnil_lin (HasPinCount.ofPath _ hp)
              (dKeep_hasPinCount D isPin hpin_free (HasPinCount.ofPath _ hq)),
            dKeep_eq_d_of_isPinFree D isPin (HasPinCount.ofPath _ hp),
            dKeep_eq_d_of_isPinFree D isPin (HasPinCount.ofPath _ hq),
            f₁.map_d, f₂.map_d,
            E.leibniz _ _ _ _ (f₁.map_grading _ _ (ofPath_mem_gradeBy D.degree p))
              (f₂.map_grading _ _ (ofPath_mem_gradeBy D.degree q))]
      | cons b w' ih =>
        cases b
        · rintro ⟨i, j, p⟩ q hp hq
          dsimp only [evalShuffle]
          set s := splitFirstPin isPin p (by simp only [List.count_cons_self] at hp; omega)
          have hrest_pc : pinCount isPin s.rest = w'.count false := by
            have := s.pinCount_eq; simp only [List.count_cons_self] at hp; omega
          have hq_pc : pinCount isPin q.2.2 = w'.count true := by simpa using hq
          set xpref : pathAlgebra R (Fin n) := ofPath ⟨s.mid₂, j, s.pref⟩
          set xa : pathAlgebra R (Fin n) := ofArrow s.arrow
          set xrest : pathAlgebra R (Fin n) := ofPath ⟨i, s.mid₁, s.rest⟩
          set xq : pathAlgebra R (Fin n) := ofPath q
          set dpref := s.pref.addWeight D.degree
          set da := D.degree s.arrow
          set drest := s.rest.addWeight D.degree
          have hpref_pc : IsPinFree isPin xpref := HasPinCount.ofPath _ s.hpref
          have hpref_g : xpref ∈ gradeBy R D.degree dpref :=
            ofPath_mem_gradeBy (k := R) D.degree ⟨s.mid₂, _, s.pref⟩
          have ha_g : xa ∈ gradeBy R D.degree da := ofArrow_mem_gradeBy D.degree s.arrow
          have ha_pc : HasPinCount isPin 1 xa := by
            simpa [xa, s.hpin] using HasPinCount.ofArrow (R := R) isPin s.arrow
          have hhead_g : xpref * xa ∈ gradeBy R D.degree (dpref + da) :=
            SetLike.mul_mem_graded hpref_g ha_g
          have hhead_pc : HasPinCount isPin 1 (xpref * xa) := by
            simpa using hpref_pc.mul ha_pc
          have hrest_hpc : HasPinCount isPin (w'.count false) xrest := HasPinCount.ofPath _ hrest_pc
          have hq_hpc : HasPinCount isPin (w'.count true) xq := HasPinCount.ofPath _ hq_pc
          have hp_eq : (ofPath ⟨i, j, p⟩ : pathAlgebra R (Fin n)) = xpref * xa * xrest := s.ofPath_eq
          have hdk_p : dKeep D isPin (ofPath ⟨i, j, p⟩) =
              dKeep D isPin xpref * xa * xrest +
                ((dpref + da).negOnePow : ℤ) • (xpref * xa * dKeep D isPin xrest) := by
            rw [hp_eq, dKeep_mul D isPin hhead_g, dKeep_mul D isPin hpref_g, dKeep_ofArrow,
              keepBoundary, if_pos s.hpin, mul_zero, smul_zero, add_zero]
          have hdd0_p' : dDrop D isPin 0 (ofPath ⟨i, j, p⟩) =
              (dpref.negOnePow : ℤ) • ((xpref * D.boundary s.arrow) * xrest) := by
            rw [hp_eq, mul_assoc, dDrop_mul_left_of_isPinFree D isPin hpref_pc hpref_g 0,
              dDrop_ofArrow_mul_pin_zero D isPin s.arrow s.hpin, mul_assoc]
          have hdds_p : ∀ k : ℕ, dDrop D isPin (k + 1) (ofPath ⟨i, j, p⟩) =
              ((dpref + da).negOnePow : ℤ) • (xpref * xa * dDrop D isPin k xrest) := fun k ↦ by
            rw [hp_eq, show k + 1 = 1 + k by omega,
              dDrop_mul_of_hasPinCount_right D isPin hhead_pc hhead_g k]
          have hd_head : D.algebra.d (xpref * xa) =
              dKeep D isPin xpref * xa + (dpref.negOnePow : ℤ) • (xpref * D.boundary s.arrow) := by
            change liftDerivation R D.degree D.boundary (xpref * xa) = _
            rw [liftDerivation_mul R D.degree D.boundary D.boundary_left D.boundary_right hpref_g,
              dKeep_eq_d_of_isPinFree D isPin hpref_pc,
              liftDerivation_ofArrow R D.degree D.boundary D.boundary_right, Units.smul_def]
          rw [E.leibniz (dpref + da) (drest + q.2.2.addWeight D.degree) _ _
            (f₁.map_grading _ _ hhead_g) (hgr_eval w' ⟨i, s.mid₁, s.rest⟩ q hrest_pc hq_pc),
            ← f₁.map_d, hd_head, ← ih ⟨i, s.mid₁, s.rest⟩ q hrest_pc hq_pc,
            ← shuffleLiftLin_embed_ofPath D isPin f₁ f₂ w' ⟨i, s.mid₁, s.rest⟩ q hrest_pc hq_pc,
            map_add, map_zsmul, add_mul, smul_mul_assoc,
            shuffleD_single D isPin, shuffleDIdx, shuffleD_single D isPin, shuffleDIdx]
          dsimp only
          simp only [List.count_cons_self, Finset.sum_range_succ', eraseNth_cons_self_zero,
            eraseNth_cons_self_succ, List.count_cons_of_ne (by decide : false ≠ true),
            eraseNth_cons_ne (by decide : false ≠ true),
            map_add, map_sum, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
            mul_add, Finset.mul_sum, mul_smul_comm, smul_add, Finset.smul_sum, smul_smul]
          rw [evalShuffle_left_mul_head_L D isPin f₁ f₂ w' s.arrow s.hpin
                (dKeep_hasPinCount D isPin hpin_free hpref_pc) (dKeep_right_idem D isPin s.pref)
                hrest_hpc (vertexIdempotent_mul_ofPath s.rest) hq_hpc,
              evalShuffle_left_mul_pinFree_L_lin D isPin f₁ f₂ hcomm w'
                (by simpa using hpref_pc.mul (hpin_free s.arrow)) hrest_hpc hq_hpc,
              evalShuffle_left_mul_head_L D isPin f₁ f₂ w' s.arrow s.hpin
                hpref_pc (ofPath_mul_vertexIdempotent s.pref)
                (dKeep_hasPinCount D isPin hpin_free hrest_hpc) (dKeep_left_idem D isPin s.rest)
                hq_hpc,
              evalShuffle_left_mul_head_L D isPin f₁ f₂ w' s.arrow s.hpin
                hpref_pc (ofPath_mul_vertexIdempotent s.pref)
                hrest_hpc (vertexIdempotent_mul_ofPath s.rest)
                (dKeep_hasPinCount D isPin hpin_free hq_hpc)]
          have hsP : ∑ k ∈ Finset.range (w'.count false),
              ((dpref + da).negOnePow : ℤ) • (f₁.toAlgebraHom (xpref * xa) *
                shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin (eraseNth false w' k)
                  (dDrop D isPin k xrest) xq)) =
              ∑ k ∈ Finset.range (w'.count false),
                shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin (false :: eraseNth false w' k)
                  (dDrop D isPin (k + 1) (ofPath ⟨i, j, p⟩)) xq) :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [Finset.mem_range] at hk
              rw [hdds_p k, map_zsmul, LinearMap.smul_apply, map_zsmul,
                evalShuffle_left_mul_head_L D isPin f₁ f₂ (eraseNth false w' k) s.arrow s.hpin
                  hpref_pc (ofPath_mul_vertexIdempotent s.pref)
                  (by rw [count_eraseNth_self false w' k hk]
                      exact dDrop_hasPinCount D isPin hpin_free hrest_hpc k)
                  (by rw [dDrop_ofPath]; exact dDropPath_left_idem D isPin s.rest k)
                  (by rw [count_eraseNth_ne (by decide) w' k]; exact hq_hpc)]
          have hsQ : ∑ k ∈ Finset.range (w'.count true),
              (((dpref + da).negOnePow : ℤ) * (drest.negOnePow : ℤ)) •
                (f₁.toAlgebraHom (xpref * xa) *
                  shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin (eraseNth true w' k)
                    xrest (dDrop D isPin k xq))) =
              ∑ k ∈ Finset.range (w'.count true),
                ((p.addWeight D.degree).negOnePow : ℤ) •
                  shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin (false :: eraseNth true w' k)
                    (ofPath ⟨i, j, p⟩) (dDrop D isPin k xq)) :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [Finset.mem_range] at hk
              rw [← sgn_add, ← s.addWeight_eq D.degree, hp_eq,
                evalShuffle_left_mul_head_L D isPin f₁ f₂ (eraseNth true w' k) s.arrow s.hpin
                  hpref_pc (ofPath_mul_vertexIdempotent s.pref)
                  (by rw [count_eraseNth_ne (by decide) w' k]; exact hrest_hpc)
                  (vertexIdempotent_mul_ofPath s.rest)
                  (by rw [count_eraseNth_self true w' k hk]
                      exact dDrop_hasPinCount D isPin hpin_free hq_hpc k)]
          rw [hsP, hsQ, ← sgn_add, ← s.addWeight_eq D.degree, hdk_p, hdd0_p',
            hp_eq]
          simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply]
          dsimp only [xa, xpref, xrest, xq, dpref, da, drest]
          abel
        · rintro p ⟨k, l, q⟩ hp hq
          dsimp only [evalShuffle]
          set s := splitFirstPin isPin q (by simp only [List.count_cons_self] at hq; omega)
          have hrest_pc : pinCount isPin s.rest = w'.count true := by
            have := s.pinCount_eq; simp only [List.count_cons_self] at hq; omega
          have hp_pc : pinCount isPin p.2.2 = w'.count false := by simpa using hp
          set xp : pathAlgebra R (Fin n) := ofPath p
          set xpref : pathAlgebra R (Fin n) := ofPath ⟨s.mid₂, l, s.pref⟩
          set xa : pathAlgebra R (Fin n) := ofArrow s.arrow
          set xrest : pathAlgebra R (Fin n) := ofPath ⟨k, s.mid₁, s.rest⟩
          set dp := p.2.2.addWeight D.degree
          set dpref := s.pref.addWeight D.degree
          set da := D.degree s.arrow
          have hp_hpc : HasPinCount isPin (w'.count false) xp := HasPinCount.ofPath _ hp_pc
          have hp_g : xp ∈ gradeBy R D.degree dp := ofPath_mem_gradeBy D.degree p
          have hpref_pc : IsPinFree isPin xpref := HasPinCount.ofPath _ s.hpref
          have hpref_g : xpref ∈ gradeBy R D.degree dpref :=
            ofPath_mem_gradeBy (k := R) D.degree ⟨s.mid₂, _, s.pref⟩
          have ha_g : xa ∈ gradeBy R D.degree da := ofArrow_mem_gradeBy D.degree s.arrow
          have ha_pc : HasPinCount isPin 1 xa := by
            simpa [xa, s.hpin] using HasPinCount.ofArrow (R := R) isPin s.arrow
          have hhead_g : xpref * xa ∈ gradeBy R D.degree (dpref + da) :=
            SetLike.mul_mem_graded hpref_g ha_g
          have hhead_pc : HasPinCount isPin 1 (xpref * xa) := by
            simpa using hpref_pc.mul ha_pc
          have hrest_hpc : HasPinCount isPin (w'.count true) xrest := HasPinCount.ofPath _ hrest_pc
          have hq_eq : (ofPath ⟨k, l, q⟩ : pathAlgebra R (Fin n)) = xpref * xa * xrest := s.ofPath_eq
          have hdk_q : dKeep D isPin (ofPath ⟨k, l, q⟩) =
              dKeep D isPin xpref * xa * xrest +
                ((dpref + da).negOnePow : ℤ) • (xpref * xa * dKeep D isPin xrest) := by
            rw [hq_eq, dKeep_mul D isPin hhead_g, dKeep_mul D isPin hpref_g, dKeep_ofArrow,
              keepBoundary, if_pos s.hpin, mul_zero, smul_zero, add_zero]
          have hdd0_q : dDrop D isPin 0 (ofPath ⟨k, l, q⟩) =
              (dpref.negOnePow : ℤ) • ((xpref * D.boundary s.arrow) * xrest) := by
            rw [hq_eq, mul_assoc, dDrop_mul_left_of_isPinFree D isPin hpref_pc hpref_g 0,
              dDrop_ofArrow_mul_pin_zero D isPin s.arrow s.hpin, mul_assoc]
          have hdds_q : ∀ m : ℕ, dDrop D isPin (m + 1) (ofPath ⟨k, l, q⟩) =
              ((dpref + da).negOnePow : ℤ) • (xpref * xa * dDrop D isPin m xrest) := fun m ↦ by
            rw [hq_eq, show m + 1 = 1 + m by omega,
              dDrop_mul_of_hasPinCount_right D isPin hhead_pc hhead_g m]
          have hd_head : D.algebra.d (xpref * xa) =
              dKeep D isPin xpref * xa + (dpref.negOnePow : ℤ) • (xpref * D.boundary s.arrow) := by
            change liftDerivation R D.degree D.boundary (xpref * xa) = _
            rw [liftDerivation_mul R D.degree D.boundary D.boundary_left D.boundary_right hpref_g,
              dKeep_eq_d_of_isPinFree D isPin hpref_pc,
              liftDerivation_ofArrow R D.degree D.boundary D.boundary_right, Units.smul_def]
          have pullR : ∀ (c : ℤ) (w'' : List Bool) {u v₁ v₂ : pathAlgebra R (Fin n)} {du dv₁ : ℤ},
              HasPinCount isPin (w''.count false) u → u ∈ gradeBy R D.degree du →
              IsPinFree isPin v₁ → v₁ ∈ gradeBy R D.degree dv₁ →
              v₁ * vertexIdempotent R s.mid₂ = v₁ →
              HasPinCount isPin (w''.count true) v₂ → vertexIdempotent R s.mid₁ * v₂ = v₂ →
              f₂.toAlgebraHom (v₁ * xa) *
                shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin w'' u v₂) =
              ((du * (dv₁ + da)).negOnePow : ℤ) •
                shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin (true :: w'') u (v₁ * xa * v₂)) :=
            fun _ w'' _ _ _ _ _ hu hdu hv₁ hdv₁ hv₁r hv₂ hv₂l ↦ by
              rw [← evalShuffle_left_mul_head_R D isPin f₁ f₂ w'' s.arrow s.hpin hu hdu hv₁ hdv₁ hv₁r
                hv₂ hv₂l, sgn_smul_smul]
          rw [map_zsmul, E.leibniz (dpref + da) (dp + s.rest.addWeight D.degree) _ _
            (f₂.map_grading _ _ hhead_g) (hgr_eval w' p ⟨k, s.mid₁, s.rest⟩ hp_pc hrest_pc),
            ← f₂.map_d, hd_head, ← ih p ⟨k, s.mid₁, s.rest⟩ hp_pc hrest_pc,
            ← shuffleLiftLin_embed_ofPath D isPin f₁ f₂ w' p ⟨k, s.mid₁, s.rest⟩ hp_pc hrest_pc,
            shuffleD_single D isPin, shuffleDIdx, shuffleD_single D isPin, shuffleDIdx]
          dsimp only
          simp only [List.count_cons_self, Finset.sum_range_succ', eraseNth_cons_self_zero,
            eraseNth_cons_self_succ, List.count_cons_of_ne (by decide : true ≠ false),
            eraseNth_cons_ne (by decide : true ≠ false),
            map_add, map_sum, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
            add_mul, mul_add, smul_mul_assoc, Finset.mul_sum, mul_smul_comm, smul_add,
            Finset.smul_sum, smul_smul]
          rw [pullR 0 w' hp_hpc hp_g (dKeep_hasPinCount D isPin hpin_free hpref_pc)
                (dKeep_mem_gradeBy D isPin hpref_g) (dKeep_right_idem D isPin s.pref)
                hrest_hpc (vertexIdempotent_mul_ofPath s.rest),
              evalShuffle_left_mul_pinFree_R_lin D isPin f₁ f₂ hcomm w' (dy₁ := dpref + da + 1)
                (by simpa using hpref_pc.mul (hpin_free s.arrow))
                (by rw [show dpref + da + 1 = dpref + (da + 1) by ring]
                    exact SetLike.mul_mem_graded hpref_g (D.boundary_degree s.arrow))
                hp_pc hrest_hpc,
              pullR 0 w' (dKeep_hasPinCount D isPin hpin_free hp_hpc) (dKeep_mem_gradeBy D isPin hp_g)
                hpref_pc hpref_g (ofPath_mul_vertexIdempotent s.pref)
                hrest_hpc (vertexIdempotent_mul_ofPath s.rest),
              pullR 0 w' hp_hpc hp_g hpref_pc hpref_g (ofPath_mul_vertexIdempotent s.pref)
                (dKeep_hasPinCount D isPin hpin_free hrest_hpc) (dKeep_left_idem D isPin s.rest)]
          have hsP : ∀ m ∈ Finset.range (w'.count false),
              f₂.toAlgebraHom (xpref * xa) *
                shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin (eraseNth false w' m)
                  (dDrop D isPin m xp) xrest) =
              (((dp + 1) * (dpref + da)).negOnePow : ℤ) •
                shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin (true :: eraseNth false w' m)
                  (dDrop D isPin m xp) (xpref * xa * xrest)) := fun m hm ↦ by
            rw [Finset.mem_range] at hm
            exact pullR 0 (eraseNth false w' m)
              (by rw [count_eraseNth_self false w' m hm]
                  exact dDrop_hasPinCount D isPin hpin_free hp_hpc m)
              (dDrop_mem_gradeBy D isPin hp_g m) hpref_pc hpref_g (ofPath_mul_vertexIdempotent s.pref)
              (by rw [count_eraseNth_ne (by decide) w' m]; exact hrest_hpc)
              (vertexIdempotent_mul_ofPath s.rest)
          have hsQ : ∀ m ∈ Finset.range (w'.count true),
              f₂.toAlgebraHom (xpref * xa) *
                shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin (eraseNth true w' m)
                  xp (dDrop D isPin m xrest)) =
              ((dp * (dpref + da)).negOnePow : ℤ) •
                shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin (true :: eraseNth true w' m)
                  xp (xpref * xa * dDrop D isPin m xrest)) := fun m hm ↦ by
            rw [Finset.mem_range] at hm
            exact pullR 0 (eraseNth true w' m)
              (by rw [count_eraseNth_ne (by decide) w' m]; exact hp_hpc) hp_g
              hpref_pc hpref_g (ofPath_mul_vertexIdempotent s.pref)
              (by rw [count_eraseNth_self true w' m hm]
                  exact dDrop_hasPinCount D isPin hpin_free hrest_hpc m)
              (by rw [dDrop_ofPath]; exact dDropPath_left_idem D isPin s.rest m)
          have heq1 : ((dp * (dpref + da)).negOnePow : ℤ) * ((dp * (dpref + 1 + da)).negOnePow : ℤ) =
              (dp.negOnePow : ℤ) := by
            rw [← sgn_add]; exact sgn_eq_of_even_sub ⟨dp * (dpref + da), by ring⟩
          have heq2 : ((dp * (dpref + da)).negOnePow : ℤ) * (dpref.negOnePow : ℤ) *
              ((dp * (dpref + da + 1)).negOnePow : ℤ) = (dp.negOnePow : ℤ) * (dpref.negOnePow : ℤ) := by
            simp only [← sgn_add]; exact sgn_eq_of_even_sub ⟨dp * (dpref + da), by ring⟩
          have heq3 : ((dp * (dpref + da)).negOnePow : ℤ) * ((dpref + da).negOnePow : ℤ) *
              (((dp + 1) * (dpref + da)).negOnePow : ℤ) = 1 := by
            simp only [← sgn_add]
            exact sgn_eq_of_even_sub (b := 0) ⟨(dp + 1) * (dpref + da), by ring⟩
          have heq4 : ((dp * (dpref + da)).negOnePow : ℤ) * ((dpref + da).negOnePow : ℤ) *
              (dp.negOnePow : ℤ) * ((dp * (dpref + da)).negOnePow : ℤ) =
              (dp.negOnePow : ℤ) * ((dpref + da).negOnePow : ℤ) := by
            simp only [← sgn_add]; exact sgn_eq_of_even_sub ⟨dp * (dpref + da), by ring⟩
          have hsP' : ∑ m ∈ Finset.range (w'.count false),
              (((dp * (dpref + da)).negOnePow : ℤ) * ((dpref + da).negOnePow : ℤ)) •
                (f₂.toAlgebraHom (xpref * xa) *
                  shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin (eraseNth false w' m)
                    (dDrop D isPin m xp) xrest)) =
              ∑ m ∈ Finset.range (w'.count false),
                shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin (true :: eraseNth false w' m)
                  (dDrop D isPin m xp) (xpref * xa * xrest)) :=
            Finset.sum_congr rfl fun m hm ↦ by
              rw [hsP m hm, smul_smul, heq3, one_zsmul]
          have hsQ' : ∑ m ∈ Finset.range (w'.count true),
              (((dp * (dpref + da)).negOnePow : ℤ) * ((dpref + da).negOnePow : ℤ) * (dp.negOnePow : ℤ)) •
                (f₂.toAlgebraHom (xpref * xa) *
                  shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin (eraseNth true w' m)
                    xp (dDrop D isPin m xrest))) =
              ∑ m ∈ Finset.range (w'.count true),
                (dp.negOnePow : ℤ) •
                  shuffleLiftLin D isPin f₁ f₂ (embedShuffle isPin (true :: eraseNth true w' m)
                    xp (dDrop D isPin (m + 1) (ofPath ⟨k, l, q⟩))) :=
            Finset.sum_congr rfl fun m hm ↦ by
              rw [hsQ m hm, smul_smul, heq4,
                hdds_q m, map_zsmul, map_zsmul, smul_smul]
          rw [hdk_q, hdd0_q, hq_eq]
          simp only [map_add, map_zsmul, smul_add, smul_smul, ← mul_assoc, ← mul_add dp dpref da]
          rw [hsP', hsQ', heq1, heq2, heq3, heq4, one_zsmul, hq_eq]
          dsimp only [dp, xp]
          simp only [Nat.add_comm _ 1]
          abel
    rw [shuffleLiftLin_single D isPin]
    exact hd_all w p q hp hq

/-- Universal property of `shuffleDGA`: any pair of DG algebra homomorphisms `f₁, f₂ : D → E`
that graded-commute whenever either factor is pin-free glue to a strict DG algebra homomorphism
`shuffleDGA → E`. -/
def shuffleLiftPair {hpin_free : ∀ {i j : Fin n} (e : Q.Hom i j), IsPinFree isPin (D.boundary e)}
    {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ f₂ : D.algebra.Hom E)
    (hcomm : ∀ (p q : TauCeti.Quiver.TotalPath (Fin n)),
      pinCount isPin p.2.2 = 0 ∨ pinCount isPin q.2.2 = 0 →
      f₂.toAlgebraHom (ofPath q) * f₁.toAlgebraHom (ofPath p) =
        ((p.2.2.addWeight D.degree * q.2.2.addWeight D.degree).negOnePow : ℤ) •
          (f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (ofPath q))) :
    (shuffleDGA D isPin hpin_free).Hom E :=
  let h := shuffleLiftPair_proofs D isPin (hpin_free := hpin_free) f₁ f₂ hcomm
  letI : Ring (ShuffleIdx isPin →₀ R) := shuffleRing D isPin
  letI : Algebra R (ShuffleIdx isPin →₀ R) := shuffleAlgebra D isPin
  { toAlgebraHom :=
      { toFun := shuffleLiftLin D isPin f₁ f₂
        map_one' := h.1
        map_mul' := h.2.1
        map_zero' := map_zero _
        map_add' := map_add _
        commutes' := fun r ↦ by
          change shuffleLiftLin D isPin f₁ f₂ (r • shuffleOne R isPin) = algebraMap R E.A r
          rw [map_smul, h.1, ← Algebra.algebraMap_eq_smul_one] }
    map_grading := h.2.2.1
    map_d := h.2.2.2 }

lemma shuffleLiftPair_single
    {hpin_free : ∀ {i j : Fin n} (e : Q.Hom i j), IsPinFree isPin (D.boundary e)}
    {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ f₂ : D.algebra.Hom E) (hcomm)
    (s : ShuffleIdx isPin) :
    (shuffleLiftPair D isPin (hpin_free := hpin_free) f₁ f₂ hcomm).toAlgebraHom
      (Finsupp.single s 1) =
      evalShuffle D isPin f₁ f₂ s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2 :=
  shuffleLiftLin_single D isPin f₁ f₂ s

private lemma shuffleDgaHom_ext {A B : DifferentialGradedAlgebra.{0, 0} R} {f g : A.Hom B}
    (h : f.toAlgebraHom = g.toAlgebraHom) : f = g := by
  cases f; cases g; congr

lemma shuffleLiftPair_comp_inclL
    (hpin_free : ∀ {i j : Fin n} (e : Q.Hom i j), IsPinFree isPin (D.boundary e))
    {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ f₂ : D.algebra.Hom E) (hcomm) :
    (shuffleLiftPair D isPin (hpin_free := hpin_free) f₁ f₂ hcomm).comp
      (shuffleInclL D isPin hpin_free) = f₁ := by
  apply shuffleDgaHom_ext
  apply AlgHom.toLinearMap_injective
  apply (pathAlgebraBasis R (Fin n)).ext
  intro p
  rw [coe_pathAlgebraBasis]
  change shuffleLiftLin D isPin f₁ f₂
    ((shuffleInclL D isPin hpin_free).toAlgebraHom (ofPath p)) = f₁.toAlgebraHom (ofPath p)
  rw [shuffleInclL_ofPath, one_def, map_sum, map_sum]
  have hterm : ∀ (m : ℕ) (p : TauCeti.Quiver.TotalPath (Fin n)) (j : Fin n)
      (hp : pinCount isPin p.2.2 = (List.replicate m false).count false)
      (hj : pinCount isPin (Quiver.Path.nil (a := j)) = (List.replicate m false).count true),
      evalShuffle D isPin f₁ f₂ (List.replicate m false) p ⟨j, j, .nil⟩ hp hj =
        f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (vertexIdempotent R j) := by
    intro m
    induction m with
    | zero => intro p j _ _; rw [vertexIdempotent_eq_ofPath]; rfl
    | succ m ih =>
      rintro ⟨i, k, p⟩ j hp hj
      simp only [List.replicate_succ]
      dsimp only [evalShuffle]
      set s := splitFirstPin isPin p (by simp at hp; omega)
      rw [ih ⟨i, s.mid₁, s.rest⟩ j _ _, ← mul_assoc, ← map_mul, ← s.ofPath_eq (R := R)]
  have hsum : ∑ j : Fin n, shuffleLiftLin D isPin f₁ f₂
      (embedShuffle isPin (List.replicate (pinCount isPin p.2.2) false) (ofPath p)
        (vertexIdempotent R j)) =
      ∑ j : Fin n, f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (vertexIdempotent R j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [vertexIdempotent_eq_ofPath,
        shuffleLiftLin_embed_ofPath D isPin f₁ f₂ _ p ⟨j, j, .nil⟩
          (by simp [List.count_replicate]) (by simp [List.count_replicate])]
      rw [← vertexIdempotent_eq_ofPath]
      exact hterm _ p j _ _
  rw [hsum, ← Finset.mul_sum, ← map_sum, ← one_def, map_one, mul_one]

lemma shuffleLiftPair_comp_inclR
    (hpin_free : ∀ {i j : Fin n} (e : Q.Hom i j), IsPinFree isPin (D.boundary e))
    {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ f₂ : D.algebra.Hom E) (hcomm) :
    (shuffleLiftPair D isPin (hpin_free := hpin_free) f₁ f₂ hcomm).comp
      (shuffleInclR D isPin hpin_free) = f₂ := by
  apply shuffleDgaHom_ext
  apply AlgHom.toLinearMap_injective
  apply (pathAlgebraBasis R (Fin n)).ext
  intro q
  rw [coe_pathAlgebraBasis]
  change shuffleLiftLin D isPin f₁ f₂
    ((shuffleInclR D isPin hpin_free).toAlgebraHom (ofPath q)) = f₂.toAlgebraHom (ofPath q)
  rw [shuffleInclR_ofPath, one_def, map_sum, LinearMap.sum_apply, map_sum]
  have hterm : ∀ (m : ℕ) (i : Fin n) (q : TauCeti.Quiver.TotalPath (Fin n))
      (hi : pinCount isPin (Quiver.Path.nil (a := i)) = (List.replicate m true).count false)
      (hq : pinCount isPin q.2.2 = (List.replicate m true).count true),
      evalShuffle D isPin f₁ f₂ (List.replicate m true) ⟨i, i, .nil⟩ q hi hq =
        f₁.toAlgebraHom (vertexIdempotent R i) * f₂.toAlgebraHom (ofPath q) := by
    intro m
    induction m with
    | zero => intro i q _ _; rw [vertexIdempotent_eq_ofPath]; rfl
    | succ m ih =>
      rintro i ⟨j, k, q⟩ hi hq
      simp only [List.replicate_succ]
      dsimp only [evalShuffle]
      set s := splitFirstPin isPin q (by simp at hq; omega)
      rw [Quiver.Path.addWeight_nil, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul,
        ih i ⟨j, s.mid₁, s.rest⟩ _ _, ← mul_assoc]
      have hhead : (ofPath ⟨s.mid₂, k, s.pref⟩ * ofArrow s.arrow : pathAlgebra R (Fin n)) =
          ofPath ⟨s.mid₁, k, s.arrow.toPath.comp s.pref⟩ := by
        rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
      rw [vertexIdempotent_eq_ofPath, hhead,
        hcomm ⟨i, i, .nil⟩ ⟨s.mid₁, k, s.arrow.toPath.comp s.pref⟩ (Or.inl rfl),
        Quiver.Path.addWeight_nil, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul,
        ← hhead, mul_assoc, ← map_mul, ← s.ofPath_eq (R := R)]
  have hsum : ∑ i : Fin n, shuffleLiftLin D isPin f₁ f₂
      (embedShuffle isPin (List.replicate (pinCount isPin q.2.2) true)
        (vertexIdempotent R i) (ofPath q)) =
      ∑ i : Fin n, f₁.toAlgebraHom (vertexIdempotent R i) * f₂.toAlgebraHom (ofPath q) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [vertexIdempotent_eq_ofPath,
        shuffleLiftLin_embed_ofPath D isPin f₁ f₂ _ ⟨i, i, .nil⟩ q
          (by simp [List.count_replicate]) (by simp [List.count_replicate])]
      rw [← vertexIdempotent_eq_ofPath]
      exact hterm _ i q _ _
  rw [hsum, ← Finset.sum_mul, ← map_sum, ← one_def, map_one, one_mul]

/-- Two DG algebra homomorphisms out of `shuffleDGA` agree iff they agree on `shuffleInclL` and
`shuffleInclR`. -/
lemma shuffleHom_ext
    (hpin_free : ∀ {i j : Fin n} (e : Q.Hom i j), IsPinFree isPin (D.boundary e))
    {E : DifferentialGradedAlgebra.{0, 0} R}
    {g₁ g₂ : (shuffleDGA D isPin hpin_free).Hom E}
    (hL : g₁.comp (shuffleInclL D isPin hpin_free) = g₂.comp (shuffleInclL D isPin hpin_free))
    (hR : g₁.comp (shuffleInclR D isPin hpin_free) = g₂.comp (shuffleInclR D isPin hpin_free)) :
    g₁ = g₂ := by
  have heL : ∀ x, g₁.toAlgebraHom ((shuffleInclL D isPin hpin_free).toAlgebraHom x) =
      g₂.toAlgebraHom ((shuffleInclL D isPin hpin_free).toAlgebraHom x) := fun x ↦
    congrArg (fun f ↦ f.toAlgebraHom x) hL
  have heR : ∀ y, g₁.toAlgebraHom ((shuffleInclR D isPin hpin_free).toAlgebraHom y) =
      g₂.toAlgebraHom ((shuffleInclR D isPin hpin_free).toAlgebraHom y) := fun y ↦
    congrArg (fun f ↦ f.toAlgebraHom y) hR
  have hsingle : ∀ (w : List Bool) (p q : TauCeti.Quiver.TotalPath (Fin n))
      (hp : pinCount isPin p.2.2 = w.count false) (hq : pinCount isPin q.2.2 = w.count true),
      g₁.toAlgebraHom (Finsupp.single ⟨(w, p, q), hp, hq⟩ 1) =
        g₂.toAlgebraHom (Finsupp.single ⟨(w, p, q), hp, hq⟩ 1) := by
    intro w
    induction w with
    | nil =>
      intro p q hp hq
      have heq : (Finsupp.single ⟨([], p, q), hp, hq⟩ 1 : (shuffleDGA D isPin hpin_free).A) =
          (shuffleInclL D isPin hpin_free).toAlgebraHom (ofPath p) *
            (shuffleInclR D isPin hpin_free).toAlgebraHom (ofPath q) := by
        rw [shuffleInclL_mul_inclR_ofPath]
        have hp0 : pinCount isPin p.2.2 = 0 := hp
        have hq0 : pinCount isPin q.2.2 = 0 := hq
        rw [show List.replicate (pinCount isPin p.2.2) false ++
              List.replicate (pinCount isPin q.2.2) true = [] by rw [hp0, hq0]; rfl,
            embedShuffle_ofPath [] p q ⟨hp, hq⟩]
      rw [heq, map_mul, map_mul, heL, heR]
    | cons b w' ih =>
      cases b
      · rintro ⟨i, j, p⟩ q hp hq
        set s := splitFirstPin isPin p (by simp at hp; omega)
        have hrest_pc : pinCount isPin s.rest = w'.count false := by
          have := s.pinCount_eq; simp only [List.count_cons_self] at hp; omega
        have hq_pc : pinCount isPin q.2.2 = w'.count true := by simpa using hq
        have hhead_pc : HasPinCount (R := R) isPin 1 (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow) := by
          have ha : HasPinCount (R := R) isPin 1 (ofArrow s.arrow) := by
            simpa [s.hpin] using HasPinCount.ofArrow (R := R) isPin s.arrow
          simpa using (HasPinCount.ofPath (R := R) ⟨s.mid₂, j, s.pref⟩ s.hpref).mul ha
        have h1_eq : (embedShuffle isPin (List.replicate 1 false)
              (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow) 1) =
            (shuffleInclL D isPin hpin_free).toAlgebraHom
              (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow) :=
          (shuffleInclL_of_hasPinCount D isPin hpin_free hhead_pc).symm
        let lhs : (shuffleDGA D isPin hpin_free).A :=
          Finsupp.single ⟨(false :: w', ⟨i, j, p⟩, q), hp, hq⟩ 1
        let mid : (shuffleDGA D isPin hpin_free).A :=
          (shuffleInclL D isPin hpin_free).toAlgebraHom
            (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow)
        let rhs : (shuffleDGA D isPin hpin_free).A :=
          Finsupp.single ⟨(w', ⟨i, s.mid₁, s.rest⟩, q), hrest_pc, hq_pc⟩ 1
        have heq : lhs = mid * rhs := by
          change Finsupp.single ⟨(false :: w', ⟨i, j, p⟩, q), hp, hq⟩ 1 =
            shuffleMulBil D isPin
              ((shuffleInclL D isPin hpin_free).toAlgebraHom
                (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow))
              (Finsupp.single ⟨(w', ⟨i, s.mid₁, s.rest⟩, q), hrest_pc, hq_pc⟩ 1)
          rw [← h1_eq, ← embedShuffle_ofPath w' ⟨i, s.mid₁, s.rest⟩ q ⟨hrest_pc, hq_pc⟩]
          rw [shuffleMulBil_embed D isPin
            (by simpa [List.count_replicate] using hhead_pc)
            (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin)
            (HasPinCount.ofPath _ hrest_pc) (HasPinCount.ofPath _ hq_pc)
            (SetLike.one_mem_graded _) (ofPath_mem_gradeBy D.degree _),
            ← s.ofPath_eq (R := R), one_mul]
          simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, List.replicate_one,
            List.singleton_append]
          exact (embedShuffle_ofPath (false :: w') ⟨i, j, p⟩ q ⟨hp, hq⟩).symm
        change g₁.toAlgebraHom lhs = g₂.toAlgebraHom lhs
        rw [heq, map_mul, map_mul, heL, ih ⟨i, s.mid₁, s.rest⟩ q hrest_pc hq_pc]
      · rintro p ⟨k, l, q⟩ hp hq
        set s := splitFirstPin isPin q (by simp at hq; omega)
        have hrest_pc : pinCount isPin s.rest = w'.count true := by
          have := s.pinCount_eq; simp only [List.count_cons_self] at hq; omega
        have hp_pc : pinCount isPin p.2.2 = w'.count false := by simpa using hp
        have hhead_pc : HasPinCount (R := R) isPin 1 (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow) := by
          have ha : HasPinCount (R := R) isPin 1 (ofArrow s.arrow) := by
            simpa [s.hpin] using HasPinCount.ofArrow (R := R) isPin s.arrow
          simpa using (HasPinCount.ofPath (R := R) ⟨s.mid₂, l, s.pref⟩ s.hpref).mul ha
        have h1_eq : (embedShuffle isPin (List.replicate 1 true) 1
              (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow)) =
            (shuffleInclR D isPin hpin_free).toAlgebraHom
              (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow) :=
          (shuffleInclR_of_hasPinCount D isPin hpin_free hhead_pc).symm
        let lhs : (shuffleDGA D isPin hpin_free).A :=
          Finsupp.single ⟨(true :: w', p, ⟨k, l, q⟩), hp, hq⟩ 1
        let mid : (shuffleDGA D isPin hpin_free).A :=
          (shuffleInclR D isPin hpin_free).toAlgebraHom
            (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow)
        let rhs : (shuffleDGA D isPin hpin_free).A :=
          Finsupp.single ⟨(w', p, ⟨k, s.mid₁, s.rest⟩), hp_pc, hrest_pc⟩ 1
        have heq : lhs =
            ((p.2.2.addWeight D.degree * (s.pref.addWeight D.degree + D.degree s.arrow)).negOnePow : ℤ) •
              (mid * rhs) := by
          change (Finsupp.single (α := ShuffleIdx isPin) ⟨(true :: w', p, ⟨k, l, q⟩), hp, hq⟩ 1 :
                ShuffleIdx isPin →₀ R) =
            _ • shuffleMulBil D isPin
              ((shuffleInclR D isPin hpin_free).toAlgebraHom
                (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow))
              (Finsupp.single (α := ShuffleIdx isPin) ⟨(w', p, ⟨k, s.mid₁, s.rest⟩), hp_pc, hrest_pc⟩ 1)
          rw [← h1_eq, ← embedShuffle_ofPath w' p ⟨k, s.mid₁, s.rest⟩ ⟨hp_pc, hrest_pc⟩]
          rw [shuffleMulBil_embed D isPin
            (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin)
            (by simpa [List.count_replicate] using hhead_pc)
            (HasPinCount.ofPath _ hp_pc) (HasPinCount.ofPath _ hrest_pc)
            (SetLike.mul_mem_graded (ofPath_mem_gradeBy (k := R) D.degree _) (ofArrow_mem_gradeBy D.degree _))
            (ofPath_mem_gradeBy (k := R) D.degree p),
            ← s.ofPath_eq (R := R), one_mul, mul_comm (s.pref.addWeight D.degree + D.degree s.arrow),
            sgn_smul_smul, List.replicate_one, List.singleton_append]
          exact (embedShuffle_ofPath (true :: w') p ⟨k, l, q⟩ ⟨hp, hq⟩).symm
        change g₁.toAlgebraHom lhs = g₂.toAlgebraHom lhs
        rw [heq, map_zsmul, map_zsmul, map_mul, map_mul, heR,
          ih p ⟨k, s.mid₁, s.rest⟩ hp_pc hrest_pc]
  apply shuffleDgaHom_ext
  apply AlgHom.ext
  intro a
  refine Finsupp.induction_linear a (by simp)
    (fun x y hx hy ↦ by simp only [map_add, hx, hy]) (fun ⟨⟨w, p, q⟩, hp, hq⟩ r ↦ ?_)
  rw [show (Finsupp.single ⟨(w, p, q), hp, hq⟩ r : ShuffleIdx isPin →₀ R) =
      r • Finsupp.single ⟨(w, p, q), hp, hq⟩ 1 by simp]
  change g₁.toAlgebraHom (r • Finsupp.single ⟨(w, p, q), hp, hq⟩ 1) =
    g₂.toAlgebraHom (r • Finsupp.single ⟨(w, p, q), hp, hq⟩ 1)
  rw [map_smul, map_smul, hsingle w p q hp hq]

end Universal

end IntegralARC.Kernel
