/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # The small polynomial complex for `RHom(L_i, L_j)` (Proposition 3.5, Step 3)

Over an arbitrary commutative ring `R` and for all `i, j : ℕ` (with `s = i + j`), this module
defines the explicit 3-term cochain complex `(small)` from Section 3.3 of the manuscript:

  `R --d⁰--> R[z]_{≤ s} ⊕ R^s ⊕ R --∂--> R[z]_{≤ 2s}`

together with its pinned augmentation

  `R --d⁰--> R[z]_{≤ s} ⊕ R^s ⊕ R --(∂, proj_e)--> R[z]_{≤ 2s} ⊕ R`.

By induction on `min(i, j)` (Step 3 of Proposition 3.5), all eliminations split over `R`
(in particular over `ℤ` and over every field `k`), yielding:
- For `i ≠ j`: `d⁰` is injective, `ker ∂ = im d⁰`, and `∂` is surjective (`H^* = 0` unpinned;
  `H^2 ≃ R` via the pin coordinate `(0, 1)` and `H^m = 0` for `m ≠ 2` pinned).
- For `i = j`: `d⁰ = 0`, `∂` is surjective, and `ker ∂ = { (0, 0, e) | e ∈ R } ≃ R` via the `e`
  projection (`H^0 ≃ R`, `H^1 ≃ R`, `H^2 = 0` unpinned; `H^0 ≃ R`, `H^1 = H^2 = 0` pinned).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

section SmallPoly

private lemma if_t {p : Prop} [Decidable p] {α : Type*} {a b : α} (h : p) :
    (if p then a else b) = a := by split_ifs; rfl

private lemma if_f {p : Prop} [Decidable p] {α : Type*} {a b : α} (h : ¬p) :
    (if p then a else b) = b := by split_ifs; rfl

private lemma dif_t {p : Prop} [Decidable p] {α : Type*} {a : p → α} {b : ¬p → α} (h : p) :
    (if hp : p then a hp else b hp) = a h := by split_ifs; rfl

private lemma dif_f {p : Prop} [Decidable p] {α : Type*} {a : p → α} {b : ¬p → α} (h : ¬p) :
    (if hp : p then a hp else b hp) = b h := by split_ifs; rfl

variable (R : Type) [CommRing R]

/-- Degree-1 carrier `R[z]_{≤ i + j} ⊕ R^{i + j} ⊕ R` of the small polynomial complex. -/
abbrev SmallDeg1 (i j : ℕ) := (Fin (i + j + 1) → R) × (Fin (i + j) → R) × R

/-- Degree-2 carrier `R[z]_{≤ 2(i + j)}` of the small polynomial complex. -/
abbrev SmallDeg2 (i j : ℕ) := Fin (2 * (i + j) + 1) → R

/-- Degree-0 differential `d⁰(r) = (r • (z^i - z^j), 0, 0)`. -/
def smallD0 (i j : ℕ) : R →ₗ[R] SmallDeg1 R i j where
  toFun r :=
    (fun k ↦ (if k.1 = i then r else 0) - (if k.1 = j then r else 0), 0, 0)
  map_add' x y := by
    refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun _ ↦ ?_) ?_)
    · change ((if k.1 = i then x + y else 0) - if k.1 = j then x + y else 0) =
        ((if k.1 = i then x else 0) - if k.1 = j then x else 0) +
        ((if k.1 = i then y else 0) - if k.1 = j then y else 0)
      split_ifs <;> ring
    · exact (add_zero (0 : R)).symm
    · exact (add_zero (0 : R)).symm
  map_smul' c x := by
    refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun _ ↦ ?_) ?_)
    · change ((if k.1 = i then c • x else 0) - if k.1 = j then c • x else 0) =
        c • ((if k.1 = i then x else 0) - if k.1 = j then x else 0)
      simp only [smul_eq_mul]; split_ifs <;> ring
    · exact (smul_zero c).symm
    · exact (smul_zero c).symm

lemma smallD0_apply_fst (i j : ℕ) (r : R) (k : Fin (i + j + 1)) :
    (smallD0 R i j r).1 k = (if k.1 = i then r else 0) - (if k.1 = j then r else 0) := rfl

lemma smallD0_eq_zero_of_eq (i : ℕ) : smallD0 R i i = 0 := by
  apply LinearMap.ext; intro r
  refine Prod.ext (funext fun k ↦ ?_) (Prod.ext rfl rfl)
  simp [smallD0_apply_fst]

/-- The explicit polynomial differential `∂(C, λ, e)` in `R[z]_{≤ 2(i + j)}` (equation `(poly)`). -/
def smallD1Fun (i j : ℕ) (x : SmallDeg1 R i j) (d : Fin (2 * (i + j) + 1)) : R :=
  let C := x.1
  let lam := x.2.1
  let e := x.2.2
  let tC2 : R := if d.1 % 2 = 0 then C ⟨d.1 / 2, by omega⟩ else 0
  let tCi : R := if h : i ≤ d.1 ∧ d.1 ≤ 2 * i + j then C ⟨d.1 - i, by omega⟩ else 0
  let tCj : R := if h : j ≤ d.1 ∧ d.1 ≤ i + 2 * j then C ⟨d.1 - j, by omega⟩ else 0
  let tEi : R := if d.1 = 2 * i then e else 0
  let tEj : R := if d.1 = 2 * j then e else 0
  let tM2 : R :=
    if h : 2 * j + 1 ≤ d.1 ∧ d.1 < 2 * (i + j) ∧ d.1 % 2 = 1 then
      lam ⟨(2 * (i + j) - 1 - d.1) / 2, by omega⟩
    else 0
  let tN2 : R :=
    if h : 1 ≤ d.1 ∧ d.1 < 2 * i ∧ d.1 % 2 = 1 then
      lam ⟨i + j - 1 - (d.1 - 1) / 2, by omega⟩
    else 0
  let tM1 : R :=
    if h : 2 * j ≤ d.1 ∧ d.1 < i + 2 * j then
      lam ⟨i + 2 * j - 1 - d.1, by omega⟩
    else 0
  let tV1 : R :=
    if h : j + 1 ≤ d.1 ∧ d.1 ≤ 2 * j then
      lam ⟨i + 2 * j - d.1, by omega⟩
    else 0
  tC2 - tCi - tCj + tEi - tEj + tM2 - tN2 - tM1 - tV1

/-- Degree-1 differential `∂ : R[z]_{≤ i + j} ⊕ R^{i + j} ⊕ R → R[z]_{≤ 2(i + j)}`. -/
def smallD1 (i j : ℕ) : SmallDeg1 R i j →ₗ[R] SmallDeg2 R i j where
  toFun := smallD1Fun R i j
  map_add' x y := funext fun d ↦ by
    dsimp only [smallD1Fun, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    have h1 : (if d.1 % 2 = 0 then x.1 ⟨d.1 / 2, by omega⟩ + y.1 ⟨d.1 / 2, by omega⟩ else 0) =
        (if d.1 % 2 = 0 then x.1 ⟨d.1 / 2, by omega⟩ else 0) +
        (if d.1 % 2 = 0 then y.1 ⟨d.1 / 2, by omega⟩ else 0) := by split_ifs <;> ring
    have h2 : (if h : i ≤ d.1 ∧ d.1 ≤ 2 * i + j then x.1 ⟨d.1 - i, by omega⟩ + y.1 ⟨d.1 - i, by omega⟩ else 0) =
        (if h : i ≤ d.1 ∧ d.1 ≤ 2 * i + j then x.1 ⟨d.1 - i, by omega⟩ else 0) +
        (if h : i ≤ d.1 ∧ d.1 ≤ 2 * i + j then y.1 ⟨d.1 - i, by omega⟩ else 0) := by split_ifs <;> ring
    have h3 : (if h : j ≤ d.1 ∧ d.1 ≤ i + 2 * j then x.1 ⟨d.1 - j, by omega⟩ + y.1 ⟨d.1 - j, by omega⟩ else 0) =
        (if h : j ≤ d.1 ∧ d.1 ≤ i + 2 * j then x.1 ⟨d.1 - j, by omega⟩ else 0) +
        (if h : j ≤ d.1 ∧ d.1 ≤ i + 2 * j then y.1 ⟨d.1 - j, by omega⟩ else 0) := by split_ifs <;> ring
    have h4 : (if d.1 = 2 * i then x.2.2 + y.2.2 else 0) =
        (if d.1 = 2 * i then x.2.2 else 0) + (if d.1 = 2 * i then y.2.2 else 0) := by split_ifs <;> ring
    have h5 : (if d.1 = 2 * j then x.2.2 + y.2.2 else 0) =
        (if d.1 = 2 * j then x.2.2 else 0) + (if d.1 = 2 * j then y.2.2 else 0) := by split_ifs <;> ring
    have h6 : (if h : 2 * j + 1 ≤ d.1 ∧ d.1 < 2 * (i + j) ∧ d.1 % 2 = 1 then
          x.2.1 ⟨(2 * (i + j) - 1 - d.1) / 2, by omega⟩ + y.2.1 ⟨(2 * (i + j) - 1 - d.1) / 2, by omega⟩ else 0) =
        (if h : 2 * j + 1 ≤ d.1 ∧ d.1 < 2 * (i + j) ∧ d.1 % 2 = 1 then
          x.2.1 ⟨(2 * (i + j) - 1 - d.1) / 2, by omega⟩ else 0) +
        (if h : 2 * j + 1 ≤ d.1 ∧ d.1 < 2 * (i + j) ∧ d.1 % 2 = 1 then
          y.2.1 ⟨(2 * (i + j) - 1 - d.1) / 2, by omega⟩ else 0) := by split_ifs <;> ring
    have h7 : (if h : 1 ≤ d.1 ∧ d.1 < 2 * i ∧ d.1 % 2 = 1 then
          x.2.1 ⟨i + j - 1 - (d.1 - 1) / 2, by omega⟩ + y.2.1 ⟨i + j - 1 - (d.1 - 1) / 2, by omega⟩ else 0) =
        (if h : 1 ≤ d.1 ∧ d.1 < 2 * i ∧ d.1 % 2 = 1 then
          x.2.1 ⟨i + j - 1 - (d.1 - 1) / 2, by omega⟩ else 0) +
        (if h : 1 ≤ d.1 ∧ d.1 < 2 * i ∧ d.1 % 2 = 1 then
          y.2.1 ⟨i + j - 1 - (d.1 - 1) / 2, by omega⟩ else 0) := by split_ifs <;> ring
    have h8 : (if h : 2 * j ≤ d.1 ∧ d.1 < i + 2 * j then
          x.2.1 ⟨i + 2 * j - 1 - d.1, by omega⟩ + y.2.1 ⟨i + 2 * j - 1 - d.1, by omega⟩ else 0) =
        (if h : 2 * j ≤ d.1 ∧ d.1 < i + 2 * j then
          x.2.1 ⟨i + 2 * j - 1 - d.1, by omega⟩ else 0) +
        (if h : 2 * j ≤ d.1 ∧ d.1 < i + 2 * j then
          y.2.1 ⟨i + 2 * j - 1 - d.1, by omega⟩ else 0) := by split_ifs <;> ring
    have h9 : (if h : j + 1 ≤ d.1 ∧ d.1 ≤ 2 * j then
          x.2.1 ⟨i + 2 * j - d.1, by omega⟩ + y.2.1 ⟨i + 2 * j - d.1, by omega⟩ else 0) =
        (if h : j + 1 ≤ d.1 ∧ d.1 ≤ 2 * j then
          x.2.1 ⟨i + 2 * j - d.1, by omega⟩ else 0) +
        (if h : j + 1 ≤ d.1 ∧ d.1 ≤ 2 * j then
          y.2.1 ⟨i + 2 * j - d.1, by omega⟩ else 0) := by split_ifs <;> ring
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]; ring
  map_smul' c x := funext fun d ↦ by
    dsimp only [smallD1Fun, RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    have h1 : (if d.1 % 2 = 0 then c * x.1 ⟨d.1 / 2, by omega⟩ else 0) =
        c * (if d.1 % 2 = 0 then x.1 ⟨d.1 / 2, by omega⟩ else 0) := by split_ifs <;> ring
    have h2 : (if h : i ≤ d.1 ∧ d.1 ≤ 2 * i + j then c * x.1 ⟨d.1 - i, by omega⟩ else 0) =
        c * (if h : i ≤ d.1 ∧ d.1 ≤ 2 * i + j then x.1 ⟨d.1 - i, by omega⟩ else 0) := by split_ifs <;> ring
    have h3 : (if h : j ≤ d.1 ∧ d.1 ≤ i + 2 * j then c * x.1 ⟨d.1 - j, by omega⟩ else 0) =
        c * (if h : j ≤ d.1 ∧ d.1 ≤ i + 2 * j then x.1 ⟨d.1 - j, by omega⟩ else 0) := by split_ifs <;> ring
    have h4 : (if d.1 = 2 * i then c * x.2.2 else 0) =
        c * (if d.1 = 2 * i then x.2.2 else 0) := by split_ifs <;> ring
    have h5 : (if d.1 = 2 * j then c * x.2.2 else 0) =
        c * (if d.1 = 2 * j then x.2.2 else 0) := by split_ifs <;> ring
    have h6 : (if h : 2 * j + 1 ≤ d.1 ∧ d.1 < 2 * (i + j) ∧ d.1 % 2 = 1 then
          c * x.2.1 ⟨(2 * (i + j) - 1 - d.1) / 2, by omega⟩ else 0) =
        c * (if h : 2 * j + 1 ≤ d.1 ∧ d.1 < 2 * (i + j) ∧ d.1 % 2 = 1 then
          x.2.1 ⟨(2 * (i + j) - 1 - d.1) / 2, by omega⟩ else 0) := by split_ifs <;> ring
    have h7 : (if h : 1 ≤ d.1 ∧ d.1 < 2 * i ∧ d.1 % 2 = 1 then
          c * x.2.1 ⟨i + j - 1 - (d.1 - 1) / 2, by omega⟩ else 0) =
        c * (if h : 1 ≤ d.1 ∧ d.1 < 2 * i ∧ d.1 % 2 = 1 then
          x.2.1 ⟨i + j - 1 - (d.1 - 1) / 2, by omega⟩ else 0) := by split_ifs <;> ring
    have h8 : (if h : 2 * j ≤ d.1 ∧ d.1 < i + 2 * j then
          c * x.2.1 ⟨i + 2 * j - 1 - d.1, by omega⟩ else 0) =
        c * (if h : 2 * j ≤ d.1 ∧ d.1 < i + 2 * j then
          x.2.1 ⟨i + 2 * j - 1 - d.1, by omega⟩ else 0) := by split_ifs <;> ring
    have h9 : (if h : j + 1 ≤ d.1 ∧ d.1 ≤ 2 * j then
          c * x.2.1 ⟨i + 2 * j - d.1, by omega⟩ else 0) =
        c * (if h : j + 1 ≤ d.1 ∧ d.1 ≤ 2 * j then
          x.2.1 ⟨i + 2 * j - d.1, by omega⟩ else 0) := by split_ifs <;> ring
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]; ring

/-- `∂ ∘ d⁰ = 0`. -/
theorem smallD1_comp_smallD0 (i j : ℕ) :
    (smallD1 R i j).comp (smallD0 R i j) = 0 := by
  apply LinearMap.ext; intro r; funext d
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, smallD1,
    LinearMap.coe_mk, AddHom.coe_mk, smallD1Fun, smallD0]
  have hd : d.1 ≤ 2 * (i + j) := by omega
  simp only [dite_eq_ite, ite_self, sub_zero, add_zero]
  have hC2 : (if d.1 % 2 = 0 then
      (if d.1 / 2 = i then r else 0) - (if d.1 / 2 = j then r else 0) else 0) =
      (if d.1 = 2 * i then r else 0) - (if d.1 = 2 * j then r else 0) := by
    split_ifs <;> first | omega | ring
  have hCi : (if h : i ≤ d.1 ∧ d.1 ≤ 2 * i + j then
      (if d.1 - i = i then r else 0) - (if d.1 - i = j then r else 0) else 0) =
      (if d.1 = 2 * i then r else 0) - (if d.1 = i + j then r else 0) := by
    split_ifs <;> first | omega | ring
  have hCj : (if h : j ≤ d.1 ∧ d.1 ≤ i + 2 * j then
      (if d.1 - j = i then r else 0) - (if d.1 - j = j then r else 0) else 0) =
      (if d.1 = i + j then r else 0) - (if d.1 = 2 * j then r else 0) := by
    split_ifs <;> first | omega | ring
  rw [hC2, hCi, hCj]; ring

/-- On the diagonal `i = j`, `(0, 0, e)` lies in `ker ∂`. -/
theorem smallD1_e_eq_zero (i : ℕ) (e : R) :
    smallD1 R i i (0, 0, e) = 0 := by
  funext d
  simp only [smallD1, LinearMap.coe_mk, AddHom.coe_mk, smallD1Fun, Pi.zero_apply, dite_eq_ite,
    ite_self]
  ring

/-! ### Exactness of `smallD0` and `smallD1` by induction on `min i j` -/

/-- Base case `i = 0, j = 0`: `smallD1` sends `(C, lam, e) ↦ -C 0`. -/
private lemma smallD1_zero_zero (x : SmallDeg1 R 0 0) :
    smallD1 R 0 0 x 0 = -(x.1 0) := by
  simp only [smallD1, LinearMap.coe_mk, AddHom.coe_mk, smallD1Fun]
  simp

/-- Bottom-up recursion for surjectivity in the base case `i = 0, j = m + 1`. -/
private def cfunZeroSucc (m : ℕ) (y : SmallDeg2 R 0 (m + 1)) : ℕ → R
  | 0 => 0
  | k + 1 =>
    if hk : k + 1 ≤ m + 1 then
      (if (k + 1) % 2 = 0 then cfunZeroSucc m y ((k + 1) / 2) else 0) - y ⟨k + 1, by omega⟩
    else 0
termination_by n => n
decreasing_by omega

/-- Top-down recursion for surjectivity in the base case `i = m + 1, j = 0`. -/
private def crevSuccZero (m : ℕ) (y : SmallDeg2 R (m + 1) 0) : ℕ → R
  | 0 => 0
  | t + 1 =>
    if ht : t + 1 ≤ m + 1 then
      let d := 2 * (m + 1) - (t + 1)
      (if d % 2 = 0 then crevSuccZero m y (m + 1 - d / 2) else 0) - y ⟨d, by omega⟩
    else 0
termination_by n => n
decreasing_by omega

/-- Base case `i = 0, j = m + 1`: `smallD0` is injective, `ker ∂ = im d⁰`, `∂` is surjective. -/
private theorem small_exact_zero_succ (m : ℕ) :
    Function.Injective (smallD0 R 0 (m + 1)) ∧
    (∀ x, smallD1 R 0 (m + 1) x = 0 → ∃ r, smallD0 R 0 (m + 1) r = x) ∧
    Function.Surjective (smallD1 R 0 (m + 1)) := by
  -- Helper: evaluate `smallD1 R 0 (m + 1)` at each degree `d`.
  have hval0 : ∀ x : SmallDeg1 R 0 (m + 1), smallD1 R 0 (m + 1) x ⟨0, by omega⟩ = x.2.2 := by
    intro x
    dsimp only [smallD1, LinearMap.coe_mk, AddHom.coe_mk, smallD1Fun]
    rw [if_t (by omega), dif_t (by omega), dif_f (by omega), if_t (by omega),
      if_f (by omega), dif_f (by omega), dif_f (by omega), dif_f (by omega),
      dif_f (by omega)]
    ring
  have hvalMid : ∀ (x : SmallDeg1 R 0 (m + 1)) (d : ℕ) (hd1 : 1 ≤ d) (hdm : d ≤ m + 1),
      smallD1 R 0 (m + 1) x ⟨d, by omega⟩ =
        (if d % 2 = 0 then x.1 ⟨d / 2, by omega⟩ else 0) - x.1 ⟨d, by omega⟩ -
          (if d = m + 1 then x.1 ⟨0, by omega⟩ else 0) := by
    intro x d hd1 hdm
    dsimp only [smallD1, LinearMap.coe_mk, AddHom.coe_mk, smallD1Fun]
    have hCi : (if h : 0 ≤ d ∧ d ≤ 2 * 0 + (m + 1) then x.1 ⟨d - 0, by omega⟩ else 0) =
        x.1 ⟨d, by omega⟩ := by
      rw [dif_t (by omega)]; rfl
    have hCj : (if h : m + 1 ≤ d ∧ d ≤ 0 + 2 * (m + 1) then x.1 ⟨d - (m + 1), by omega⟩ else 0) =
        (if d = m + 1 then x.1 ⟨0, by omega⟩ else 0) := by
      split_ifs <;> first | omega | (exact congrArg x.1 (Fin.ext (by dsimp; omega))) | rfl
    rw [hCi, hCj, if_f (p := d = 2 * 0) (by omega), if_f (p := d = 2 * (m + 1)) (by omega),
      dif_f (by omega), dif_f (by omega), dif_f (by omega), dif_f (by omega)]
    ring
  have hvalHi : ∀ (x : SmallDeg1 R 0 (m + 1)) (d : ℕ) (hd1 : m + 2 ≤ d) (hdm : d ≤ 2 * (m + 1)),
      smallD1 R 0 (m + 1) x ⟨d, by omega⟩ =
        (if d % 2 = 0 then x.1 ⟨d / 2, by omega⟩ else 0) -
          x.1 ⟨d - (m + 1), by omega⟩ -
          (if d = 2 * (m + 1) then x.2.2 else 0) -
          x.2.1 ⟨2 * (m + 1) - d, by omega⟩ := by
    intro x d hd1 hdm
    dsimp only [smallD1, LinearMap.coe_mk, AddHom.coe_mk, smallD1Fun]
    have hV1 : (if h : m + 1 + 1 ≤ d ∧ d ≤ 2 * (m + 1) then
        x.2.1 ⟨0 + 2 * (m + 1) - d, by omega⟩ else 0) =
        x.2.1 ⟨2 * (m + 1) - d, by omega⟩ := by
      rw [dif_t (by omega)]; exact congrArg x.2.1 (Fin.ext (by dsimp; omega))
    rw [hV1, dif_f (by omega), dif_t (by omega), if_f (p := d = 2 * 0) (by omega),
      dif_f (by omega), dif_f (by omega), dif_f (by omega)]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity of `smallD0 R 0 (m + 1)`: read at coordinate `0`.
    intro r₁ r₂ h
    have h0 := congrArg (fun x : SmallDeg1 R 0 (m + 1) ↦ x.1 ⟨0, by omega⟩) h
    simpa [smallD0_apply_fst] using h0
  · -- `ker ∂ ⊆ im d⁰`.
    intro x hx
    have he : x.2.2 = 0 := by
      have h0 := congrFun hx ⟨0, by omega⟩
      rw [hval0] at h0; exact h0
    have hC_mid : ∀ k : ℕ, (hk : 1 ≤ k) → (hkm : k ≤ m) → x.1 ⟨k, by omega⟩ = 0 := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk hkm
        have hd := congrFun hx ⟨k, by omega⟩
        rw [hvalMid x k hk (by omega)] at hd
        have hne : k ≠ m + 1 := by omega
        simp only [Pi.zero_apply, hne, ↓reduceIte, sub_zero] at hd
        by_cases h2 : k % 2 = 0
        · have hk2 : 1 ≤ k / 2 := by omega
          have hlt : k / 2 < k := by omega
          have hprev := ih (k / 2) hlt hk2 (by omega)
          simp only [h2, ↓reduceIte, hprev, zero_sub, neg_eq_zero] at hd
          exact hd
        · simp only [h2, ↓reduceIte, zero_sub, neg_eq_zero] at hd
          exact hd
    have hC_top : x.1 ⟨m + 1, by omega⟩ = -(x.1 ⟨0, by omega⟩) := by
      have hd := congrFun hx ⟨m + 1, by omega⟩
      rw [hvalMid x (m + 1) (by omega) le_rfl] at hd
      simp only [Pi.zero_apply, ↓reduceIte] at hd
      have hhalf : (if (m + 1) % 2 = 0 then x.1 ⟨(m + 1) / 2, by omega⟩ else 0) = 0 := by
        split_ifs with h2
        · exact hC_mid ((m + 1) / 2) (by omega) (by omega)
        · rfl
      rw [hhalf, zero_sub] at hd
      exact eq_neg_of_add_eq_zero_left (by linear_combination -hd)
    have hlam : x.2.1 = 0 := by
      funext r
      have hd := congrFun hx ⟨2 * (m + 1) - r.1, by omega⟩
      rw [hvalHi x (2 * (m + 1) - r.1) (by omega) (by omega)] at hd
      have hidx : 2 * (m + 1) - (2 * (m + 1) - r.1) = r.1 := by omega
      have hr : (⟨2 * (m + 1) - (2 * (m + 1) - r.1), by omega⟩ : Fin (0 + (m + 1))) = r :=
        Fin.ext hidx
      rw [hr, he] at hd
      simp only [Pi.zero_apply, ite_self, sub_zero] at hd
      by_cases hr0 : r.1 = 0
      · have h1 : (2 * (m + 1) - r.1) % 2 = 0 := by omega
        have h2 : (2 * (m + 1) - r.1) / 2 = m + 1 := by omega
        have h3 : 2 * (m + 1) - r.1 - (m + 1) = m + 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte, sub_self, zero_sub, neg_eq_zero] at hd
        exact hd
      · have hC1 : (if (2 * (m + 1) - r.1) % 2 = 0 then
            x.1 ⟨(2 * (m + 1) - r.1) / 2, by omega⟩ else 0) = 0 := by
          split_ifs with h2
          · exact hC_mid ((2 * (m + 1) - r.1) / 2) (by omega) (by omega)
          · rfl
        have hC2 : x.1 ⟨2 * (m + 1) - r.1 - (m + 1), by omega⟩ = 0 :=
          hC_mid (2 * (m + 1) - r.1 - (m + 1)) (by omega) (by omega)
        rw [hC1, hC2] at hd
        simp only [sub_zero, zero_sub, neg_eq_zero] at hd
        exact hd
    refine ⟨x.1 ⟨0, by omega⟩, ?_⟩
    refine Prod.ext (funext fun k ↦ ?_) (Prod.ext hlam.symm he.symm)
    rw [smallD0_apply_fst]
    by_cases hk0 : k.1 = 0
    · have hk' : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk']; simp
    · by_cases hkm : k.1 = m + 1
      · have hk' : k = ⟨m + 1, by omega⟩ := Fin.ext hkm
        rw [hk']; simp [hC_top]
      · simp [hk0, hkm, hC_mid k.1 (by omega) (by omega)]
  · -- Surjectivity of `smallD1 R 0 (m + 1)`: set `C 0 = 0`, `e = y 0`, solve `C 1..C(m+1)` bottom-up, then `lam`.
    intro y
    let e : R := y ⟨0, by omega⟩
    let Cfun : ℕ → R := cfunZeroSucc R m y
    have hC0 : Cfun 0 = 0 := by rw [show Cfun 0 = cfunZeroSucc R m y 0 from rfl, cfunZeroSucc]
    have hCk : ∀ k, (hk1 : 1 ≤ k) → (hkm : k ≤ m + 1) →
        Cfun k = (if k % 2 = 0 then Cfun (k / 2) else 0) - y ⟨k, by omega⟩ := fun k hk1 hkm ↦ by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      change cfunZeroSucc R m y (k' + 1) = _
      rw [cfunZeroSucc, dif_t hkm]
    let C : Fin (0 + (m + 1) + 1) → R := fun k ↦ Cfun k.1
    let lam : Fin (0 + (m + 1)) → R := fun r ↦
      let d := 2 * (m + 1) - r.1
      (if d % 2 = 0 then C ⟨d / 2, by omega⟩ else 0) -
        C ⟨d - (m + 1), by omega⟩ -
        (if d = 2 * (m + 1) then e else 0) - y ⟨d, by omega⟩
    refine ⟨(C, lam, e), funext fun d ↦ ?_⟩
    by_cases hd0 : d.1 = 0
    · have hd' : d = ⟨0, by omega⟩ := Fin.ext hd0
      rw [hd']; exact hval0 (C, lam, e)
    · by_cases hdm : d.1 ≤ m + 1
      · have hd' : d = ⟨d.1, by omega⟩ := Fin.ext rfl
        rw [hd', hvalMid (C, lam, e) d.1 (by omega) hdm]
        change (if d.1 % 2 = 0 then Cfun (d.1 / 2) else 0) - Cfun d.1 -
          (if d.1 = m + 1 then Cfun 0 else 0) = y ⟨d.1, by omega⟩
        rw [hC0, ite_self, sub_zero, hCk d.1 (by omega) hdm]
        ring
      · have hd' : d = ⟨d.1, by omega⟩ := Fin.ext rfl
        rw [hd', hvalHi (C, lam, e) d.1 (by omega) (by omega)]
        dsimp only [lam]
        have hidx : 2 * (m + 1) - (2 * (m + 1) - d.1) = d.1 := by omega
        simp only [hidx]
        ring

/-- Base case `i = m + 1, j = 0`: `smallD0` is injective, `ker ∂ = im d⁰`, `∂` is surjective. -/
private theorem small_exact_succ_zero (m : ℕ) :
    Function.Injective (smallD0 R (m + 1) 0) ∧
    (∀ x, smallD1 R (m + 1) 0 x = 0 → ∃ r, smallD0 R (m + 1) 0 r = x) ∧
    Function.Surjective (smallD1 R (m + 1) 0) := by
  have hvalLo : ∀ (x : SmallDeg1 R (m + 1) 0) (d : ℕ) (hdm : d ≤ m),
      smallD1 R (m + 1) 0 x ⟨d, by omega⟩ =
        (if d % 2 = 0 then x.1 ⟨d / 2, by omega⟩ else 0) - x.1 ⟨d, by omega⟩ -
          (if d = 0 then x.2.2 else 0) - x.2.1 ⟨m - d, by omega⟩ := by
    intro x d hdm
    dsimp only [smallD1, LinearMap.coe_mk, AddHom.coe_mk, smallD1Fun]
    have hCj : (if h : 0 ≤ d ∧ d ≤ m + 1 + 2 * 0 then x.1 ⟨d - 0, by omega⟩ else 0) =
        x.1 ⟨d, by omega⟩ := by
      rw [dif_t (by omega)]; rfl
    have hM2N2 : (if h : 2 * 0 + 1 ≤ d ∧ d < 2 * (m + 1 + 0) ∧ d % 2 = 1 then
          x.2.1 ⟨(2 * (m + 1 + 0) - 1 - d) / 2, by omega⟩ else 0) -
        (if h : 1 ≤ d ∧ d < 2 * (m + 1) ∧ d % 2 = 1 then
          x.2.1 ⟨m + 1 + 0 - 1 - (d - 1) / 2, by omega⟩ else 0) = 0 := by
      split_ifs <;> first | omega | (exact sub_eq_zero.mpr (congrArg x.2.1 (Fin.ext (by dsimp; omega)))) | ring
    have hM1 : (if h : 2 * 0 ≤ d ∧ d < m + 1 + 2 * 0 then
        x.2.1 ⟨m + 1 + 2 * 0 - 1 - d, by omega⟩ else 0) = x.2.1 ⟨m - d, by omega⟩ := by
      rw [dif_t (by omega)]; rfl
    rw [hCj, hM1, dif_f (p := m + 1 ≤ d ∧ d ≤ 2 * (m + 1) + 0) (by omega),
      if_f (p := d = 2 * (m + 1)) (by omega),
      dif_f (p := 0 + 1 ≤ d ∧ d ≤ 2 * 0) (by omega)]
    have hEj : (if d = 2 * 0 then x.2.2 else 0) = (if d = 0 then x.2.2 else 0) := by rfl
    rw [hEj]
    linear_combination hM2N2
  have hvalMid : ∀ (x : SmallDeg1 R (m + 1) 0) (d : ℕ) (hd1 : m + 1 ≤ d) (hdm : d ≤ 2 * m + 1),
      smallD1 R (m + 1) 0 x ⟨d, by omega⟩ =
        (if d % 2 = 0 then x.1 ⟨d / 2, by omega⟩ else 0) -
          x.1 ⟨d - (m + 1), by omega⟩ -
          (if d = m + 1 then x.1 ⟨m + 1, by omega⟩ else 0) := by
    intro x d hd1 hdm
    dsimp only [smallD1, LinearMap.coe_mk, AddHom.coe_mk, smallD1Fun]
    have hCj : (if h : 0 ≤ d ∧ d ≤ m + 1 + 2 * 0 then x.1 ⟨d - 0, by omega⟩ else 0) =
        (if d = m + 1 then x.1 ⟨m + 1, by omega⟩ else 0) := by
      split_ifs <;> first | omega | (exact congrArg x.1 (Fin.ext (by dsimp; omega))) | rfl
    have hM2N2 : (if h : 2 * 0 + 1 ≤ d ∧ d < 2 * (m + 1 + 0) ∧ d % 2 = 1 then
          x.2.1 ⟨(2 * (m + 1 + 0) - 1 - d) / 2, by omega⟩ else 0) -
        (if h : 1 ≤ d ∧ d < 2 * (m + 1) ∧ d % 2 = 1 then
          x.2.1 ⟨m + 1 + 0 - 1 - (d - 1) / 2, by omega⟩ else 0) = 0 := by
      split_ifs <;> first | omega | (exact sub_eq_zero.mpr (congrArg x.2.1 (Fin.ext (by dsimp; omega)))) | ring
    rw [hCj, dif_t (p := m + 1 ≤ d ∧ d ≤ 2 * (m + 1) + 0) (by omega),
      if_f (p := d = 2 * (m + 1)) (by omega), if_f (p := d = 2 * 0) (by omega),
      dif_f (p := 2 * 0 ≤ d ∧ d < m + 1 + 2 * 0) (by omega),
      dif_f (p := 0 + 1 ≤ d ∧ d ≤ 2 * 0) (by omega)]
    linear_combination hM2N2
  have hvalTop : ∀ x : SmallDeg1 R (m + 1) 0,
      smallD1 R (m + 1) 0 x ⟨2 * (m + 1), by omega⟩ = x.2.2 := by
    intro x
    dsimp only [smallD1, LinearMap.coe_mk, AddHom.coe_mk, smallD1Fun]
    have hC2 : (if 2 * (m + 1) % 2 = 0 then x.1 ⟨2 * (m + 1) / 2, by omega⟩ else 0) =
        x.1 ⟨m + 1, by omega⟩ := by
      rw [if_t (by omega)]
      exact congrArg x.1 (Fin.ext (by dsimp; omega))
    have hCi : (if h : m + 1 ≤ 2 * (m + 1) ∧ 2 * (m + 1) ≤ 2 * (m + 1) + 0 then
        x.1 ⟨2 * (m + 1) - (m + 1), by omega⟩ else 0) = x.1 ⟨m + 1, by omega⟩ := by
      rw [dif_t (by omega)]
      exact congrArg x.1 (Fin.ext (by dsimp; omega))
    rw [hC2, hCi, dif_f (by omega), if_t rfl, if_f (by omega), dif_f (by omega),
      dif_f (by omega), dif_f (by omega), dif_f (by omega)]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity of `smallD0 R (m + 1) 0`: read at coordinate `m + 1`.
    intro r₁ r₂ h
    have htop := congrArg (fun x : SmallDeg1 R (m + 1) 0 ↦ x.1 ⟨m + 1, by omega⟩) h
    simpa [smallD0_apply_fst] using htop
  · -- `ker ∂ ⊆ im d⁰`.
    intro x hx
    have he : x.2.2 = 0 := by
      have ht := congrFun hx ⟨2 * (m + 1), by omega⟩
      rw [hvalTop] at ht; exact ht
    -- Solve `C a = 0` for `1 ≤ a ≤ m` top-down by strong induction on `m - a`.
    have hC_mid : ∀ t : ℕ, (ht : t < m) → x.1 ⟨m - t, by omega⟩ = 0 := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        intro ht
        let a := m - t
        have ha1 : 1 ≤ a := by omega
        have ham : a ≤ m := by omega
        have hd := congrFun hx ⟨m + 1 + a, by omega⟩
        rw [hvalMid x (m + 1 + a) (by omega) (by omega)] at hd
        have hne : m + 1 + a ≠ m + 1 := by omega
        have hsub : m + 1 + a - (m + 1) = a := by omega
        simp only [Pi.zero_apply, hne, hsub, ↓reduceIte, sub_zero] at hd
        by_cases h2 : (m + 1 + a) % 2 = 0
        · have hlt : m - (m + 1 + a) / 2 < t := by omega
          have hprev := ih (m - (m + 1 + a) / 2) hlt (by omega)
          have heq : (⟨m - (m - (m + 1 + a) / 2), by omega⟩ : Fin (m + 1 + 0 + 1)) =
              ⟨(m + 1 + a) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq] at hprev
          simp only [h2, ↓reduceIte, hprev, zero_sub, neg_eq_zero] at hd
          exact hd
        · simp only [h2, ↓reduceIte, zero_sub, neg_eq_zero] at hd
          exact hd
    have hC_mid' : ∀ a : ℕ, (ha1 : 1 ≤ a) → (ham : a ≤ m) → x.1 ⟨a, by omega⟩ = 0 := fun a ha1 ham ↦ by
      have h := hC_mid (m - a) (by omega)
      have heq : (⟨m - (m - a), by omega⟩ : Fin (m + 1 + 0 + 1)) = ⟨a, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [heq] at h
    have hC_zero : x.1 ⟨0, by omega⟩ = -(x.1 ⟨m + 1, by omega⟩) := by
      have hd := congrFun hx ⟨m + 1, by omega⟩
      rw [hvalMid x (m + 1) le_rfl (by omega)] at hd
      simp only [Pi.zero_apply, ↓reduceIte, Nat.sub_self] at hd
      have hhalf : (if (m + 1) % 2 = 0 then x.1 ⟨(m + 1) / 2, by omega⟩ else 0) = 0 := by
        split_ifs with h2
        · exact hC_mid' ((m + 1) / 2) (by omega) (by omega)
        · rfl
      rw [hhalf, zero_sub] at hd
      exact eq_neg_of_add_eq_zero_left (by linear_combination -hd)
    have hlam : x.2.1 = 0 := by
      funext r
      have hd := congrFun hx ⟨m - r.1, by omega⟩
      rw [hvalLo x (m - r.1) (by omega)] at hd
      have hr : (⟨m - (m - r.1), by omega⟩ : Fin (m + 1 + 0)) = r := Fin.ext (by dsimp; omega)
      rw [hr, he] at hd
      simp only [Pi.zero_apply, ite_self, sub_zero] at hd
      by_cases hr0 : r.1 = m
      · have h0 : m - r.1 = 0 := by omega
        simp only [h0, Nat.zero_mod, ↓reduceIte, Nat.zero_div, sub_self, zero_sub, neg_eq_zero] at hd
        exact hd
      · have h1 : (if (m - r.1) % 2 = 0 then x.1 ⟨(m - r.1) / 2, by omega⟩ else 0) = 0 := by
          split_ifs with h2
          · exact hC_mid' ((m - r.1) / 2) (by omega) (by omega)
          · rfl
        have h2 : x.1 ⟨m - r.1, by omega⟩ = 0 := hC_mid' (m - r.1) (by omega) (by omega)
        rw [h1, h2] at hd
        simp only [sub_zero, zero_sub, neg_eq_zero] at hd
        exact hd
    refine ⟨x.1 ⟨m + 1, by omega⟩, ?_⟩
    refine Prod.ext (funext fun k ↦ ?_) (Prod.ext hlam.symm he.symm)
    rw [smallD0_apply_fst]
    by_cases hk0 : k.1 = 0
    · have hk' : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk', hC_zero]; simp
    · by_cases hkm : k.1 = m + 1
      · have hk' : k = ⟨m + 1, by omega⟩ := Fin.ext hkm
        rw [hk']; simp
      · simp [hk0, hkm, hC_mid' k.1 (by omega) (by omega)]
  · -- Surjectivity of `smallD1 R (m + 1) 0`: set `C (m+1) = 0`, `e = y (2m+2)`, solve `C m..C 0` top-down, then `lam`.
    intro y
    let e : R := y ⟨2 * (m + 1), by omega⟩
    let Crev : ℕ → R := crevSuccZero R m y
    have hCrev0 : Crev 0 = 0 := by rw [show Crev 0 = crevSuccZero R m y 0 from rfl, crevSuccZero]
    have hCrevt : ∀ t, 1 ≤ t → t ≤ m + 1 →
        Crev t = (if (2 * (m + 1) - t) % 2 = 0 then Crev (m + 1 - (2 * (m + 1) - t) / 2) else 0) -
          y ⟨2 * (m + 1) - t, by omega⟩ := fun t ht1 htm ↦ by
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      change crevSuccZero R m y (t' + 1) = _
      rw [crevSuccZero, dif_t htm]
    let C : Fin (m + 1 + 0 + 1) → R := fun k ↦ Crev (m + 1 - k.1)
    let lam : Fin (m + 1 + 0) → R := fun r ↦
      let d := m - r.1
      (if d % 2 = 0 then C ⟨d / 2, by omega⟩ else 0) - C ⟨d, by omega⟩ -
        (if d = 0 then e else 0) - y ⟨d, by omega⟩
    refine ⟨(C, lam, e), funext fun d ↦ ?_⟩
    by_cases hdm : d.1 ≤ m
    · have hd' : d = ⟨d.1, by omega⟩ := Fin.ext rfl
      rw [hd', hvalLo (C, lam, e) d.1 hdm]
      dsimp only [lam]
      have hidx : m - (m - d.1) = d.1 := by omega
      simp only [hidx]
      ring
    · by_cases htop : d.1 = 2 * (m + 1)
      · have hd' : d = ⟨2 * (m + 1), by omega⟩ := Fin.ext htop
        rw [hd']; exact hvalTop (C, lam, e)
      · have hd' : d = ⟨d.1, by omega⟩ := Fin.ext rfl
        rw [hd', hvalMid (C, lam, e) d.1 (by omega) (by omega)]
        dsimp only [C]
        have ht1 : 1 ≤ 2 * (m + 1) - d.1 := by omega
        have htm : 2 * (m + 1) - d.1 ≤ m + 1 := by omega
        have hsub : m + 1 - (d.1 - (m + 1)) = 2 * (m + 1) - d.1 := by omega
        have hsub2 : 2 * (m + 1) - (2 * (m + 1) - d.1) = d.1 := by omega
        rw [hsub, hCrevt (2 * (m + 1) - d.1) ht1 htm]
        simp only [hsub2, Nat.sub_self, hCrev0, ite_self, sub_zero]
        ring

/-! ### Induction step `(i + 1, j + 1) ↔ (i, j)` -/

/-- Lift a degree-1 element from `(i, j)` to `(i + 1, j + 1)` by `C ↦ z C`, `λ ↦ (0, λ, 0)`. -/
def liftDeg1 (i j : ℕ) (x : SmallDeg1 R i j) : SmallDeg1 R (i + 1) (j + 1) :=
  (fun k ↦ if h : 1 ≤ k.1 ∧ k.1 ≤ i + j + 1 then x.1 ⟨k.1 - 1, by omega⟩ else 0,
   fun r ↦ if h : 1 ≤ r.1 ∧ r.1 ≤ i + j then x.2.1 ⟨r.1 - 1, by omega⟩ else 0,
   x.2.2)

/-- Restrict a degree-1 element from `(i + 1, j + 1)` to `(i, j)` by dropping extremes. -/
def dropDeg1 (i j : ℕ) (x : SmallDeg1 R (i + 1) (j + 1)) : SmallDeg1 R i j :=
  (fun k ↦ x.1 ⟨k.1 + 1, by omega⟩,
   fun r ↦ x.2.1 ⟨r.1 + 1, by omega⟩,
   x.2.2)

lemma liftDeg1_smallD0 (i j : ℕ) (r : R) :
    liftDeg1 R i j (smallD0 R i j r) = smallD0 R (i + 1) (j + 1) r := by
  refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun m ↦ ?_) rfl)
  · simp only [liftDeg1, smallD0_apply_fst]
    split_ifs <;> try omega
    all_goals ring
  · simp [liftDeg1, smallD0]

/-- Key scaling identity: `∂_{i+1, j+1}(liftDeg1 x) = z^2 · ∂_{i, j}(x)`. -/
lemma smallD1_liftDeg1 (i j : ℕ) (x : SmallDeg1 R i j)
    (d : Fin (2 * ((i + 1) + (j + 1)) + 1)) :
    smallD1 R (i + 1) (j + 1) (liftDeg1 R i j x) d =
      if h : 2 ≤ d.1 ∧ d.1 ≤ 2 * (i + j) + 2 then
        smallD1 R i j x ⟨d.1 - 2, by omega⟩
      else 0 := by
  simp only [smallD1, LinearMap.coe_mk, AddHom.coe_mk, smallD1Fun, liftDeg1]
  by_cases hd : 2 ≤ d.1 ∧ d.1 ≤ 2 * (i + j) + 2
  · rw [dif_t hd]
    have hC2 : (if d.1 % 2 = 0 then
        if h : 1 ≤ d.1 / 2 ∧ d.1 / 2 ≤ i + j + 1 then x.1 ⟨d.1 / 2 - 1, by omega⟩ else 0
      else 0) = (if (d.1 - 2) % 2 = 0 then x.1 ⟨(d.1 - 2) / 2, by omega⟩ else 0) := by
      split_ifs <;> first | omega | (exact congrArg x.1 (Fin.ext (by dsimp; omega))) | rfl
    have hCi : (if h : i + 1 ≤ d.1 ∧ d.1 ≤ 2 * (i + 1) + (j + 1) then
        if h' : 1 ≤ d.1 - (i + 1) ∧ d.1 - (i + 1) ≤ i + j + 1 then x.1 ⟨d.1 - (i + 1) - 1, by omega⟩ else 0
      else 0) = (if h : i ≤ d.1 - 2 ∧ d.1 - 2 ≤ 2 * i + j then x.1 ⟨d.1 - 2 - i, by omega⟩ else 0) := by
      split_ifs <;> first | omega | (exact congrArg x.1 (Fin.ext (by dsimp; omega))) | rfl
    have hCj : (if h : j + 1 ≤ d.1 ∧ d.1 ≤ i + 1 + 2 * (j + 1) then
        if h' : 1 ≤ d.1 - (j + 1) ∧ d.1 - (j + 1) ≤ i + j + 1 then x.1 ⟨d.1 - (j + 1) - 1, by omega⟩ else 0
      else 0) = (if h : j ≤ d.1 - 2 ∧ d.1 - 2 ≤ i + 2 * j then x.1 ⟨d.1 - 2 - j, by omega⟩ else 0) := by
      split_ifs <;> first | omega | (exact congrArg x.1 (Fin.ext (by dsimp; omega))) | rfl
    have hEi : (if d.1 = 2 * (i + 1) then x.2.2 else 0) =
        (if d.1 - 2 = 2 * i then x.2.2 else 0) := by split_ifs <;> first | omega | rfl
    have hEj : (if d.1 = 2 * (j + 1) then x.2.2 else 0) =
        (if d.1 - 2 = 2 * j then x.2.2 else 0) := by split_ifs <;> first | omega | rfl
    have hM2 : (if h : 2 * (j + 1) + 1 ≤ d.1 ∧ d.1 < 2 * (i + 1 + (j + 1)) ∧ d.1 % 2 = 1 then
        if h' : 1 ≤ (2 * (i + 1 + (j + 1)) - 1 - d.1) / 2 ∧
            (2 * (i + 1 + (j + 1)) - 1 - d.1) / 2 ≤ i + j then
          x.2.1 ⟨(2 * (i + 1 + (j + 1)) - 1 - d.1) / 2 - 1, by omega⟩
        else 0
      else 0) = (if h : 2 * j + 1 ≤ d.1 - 2 ∧ d.1 - 2 < 2 * (i + j) ∧ (d.1 - 2) % 2 = 1 then
        x.2.1 ⟨(2 * (i + j) - 1 - (d.1 - 2)) / 2, by omega⟩ else 0) := by
      split_ifs <;> first | omega | (exact congrArg x.2.1 (Fin.ext (by dsimp; omega))) | rfl
    have hN2 : (if h : 1 ≤ d.1 ∧ d.1 < 2 * (i + 1) ∧ d.1 % 2 = 1 then
        if h' : 1 ≤ i + 1 + (j + 1) - 1 - (d.1 - 1) / 2 ∧
            i + 1 + (j + 1) - 1 - (d.1 - 1) / 2 ≤ i + j then
          x.2.1 ⟨i + 1 + (j + 1) - 1 - (d.1 - 1) / 2 - 1, by omega⟩
        else 0
      else 0) = (if h : 1 ≤ d.1 - 2 ∧ d.1 - 2 < 2 * i ∧ (d.1 - 2) % 2 = 1 then
        x.2.1 ⟨i + j - 1 - (d.1 - 2 - 1) / 2, by omega⟩ else 0) := by
      split_ifs <;> first | omega | (exact congrArg x.2.1 (Fin.ext (by dsimp; omega))) | rfl
    have hM1 : (if h : 2 * (j + 1) ≤ d.1 ∧ d.1 < i + 1 + 2 * (j + 1) then
        if h' : 1 ≤ i + 1 + 2 * (j + 1) - 1 - d.1 ∧
            i + 1 + 2 * (j + 1) - 1 - d.1 ≤ i + j then
          x.2.1 ⟨i + 1 + 2 * (j + 1) - 1 - d.1 - 1, by omega⟩
        else 0
      else 0) = (if h : 2 * j ≤ d.1 - 2 ∧ d.1 - 2 < i + 2 * j then
        x.2.1 ⟨i + 2 * j - 1 - (d.1 - 2), by omega⟩ else 0) := by
      split_ifs <;> first | omega | (exact congrArg x.2.1 (Fin.ext (by dsimp; omega))) | rfl
    have hV1 : (if h : j + 1 + 1 ≤ d.1 ∧ d.1 ≤ 2 * (j + 1) then
        if h' : 1 ≤ i + 1 + 2 * (j + 1) - d.1 ∧
            i + 1 + 2 * (j + 1) - d.1 ≤ i + j then
          x.2.1 ⟨i + 1 + 2 * (j + 1) - d.1 - 1, by omega⟩
        else 0
      else 0) = (if h : j + 1 ≤ d.1 - 2 ∧ d.1 - 2 ≤ 2 * j then
        x.2.1 ⟨i + 2 * j - (d.1 - 2), by omega⟩ else 0) := by
      split_ifs <;> first | omega | (exact congrArg x.2.1 (Fin.ext (by dsimp; omega))) | rfl
    rw [hC2, hCi, hCj, hEi, hEj, hM2, hN2, hM1, hV1]
  · rw [dif_f hd]
    have hC2 : (if d.1 % 2 = 0 then
        if h : 1 ≤ d.1 / 2 ∧ d.1 / 2 ≤ i + j + 1 then x.1 ⟨d.1 / 2 - 1, by omega⟩ else 0
      else 0) = 0 := by split_ifs <;> first | omega | rfl
    have hCi : (if h : i + 1 ≤ d.1 ∧ d.1 ≤ 2 * (i + 1) + (j + 1) then
        if h' : 1 ≤ d.1 - (i + 1) ∧ d.1 - (i + 1) ≤ i + j + 1 then x.1 ⟨d.1 - (i + 1) - 1, by omega⟩ else 0
      else 0) = 0 := by split_ifs <;> first | omega | rfl
    have hCj : (if h : j + 1 ≤ d.1 ∧ d.1 ≤ i + 1 + 2 * (j + 1) then
        if h' : 1 ≤ d.1 - (j + 1) ∧ d.1 - (j + 1) ≤ i + j + 1 then x.1 ⟨d.1 - (j + 1) - 1, by omega⟩ else 0
      else 0) = 0 := by split_ifs <;> first | omega | rfl
    have hEi : (if d.1 = 2 * (i + 1) then x.2.2 else 0) = 0 := by split_ifs <;> first | omega | rfl
    have hEj : (if d.1 = 2 * (j + 1) then x.2.2 else 0) = 0 := by split_ifs <;> first | omega | rfl
    have hM2 : (if h : 2 * (j + 1) + 1 ≤ d.1 ∧ d.1 < 2 * (i + 1 + (j + 1)) ∧ d.1 % 2 = 1 then
        if h' : 1 ≤ (2 * (i + 1 + (j + 1)) - 1 - d.1) / 2 ∧
            (2 * (i + 1 + (j + 1)) - 1 - d.1) / 2 ≤ i + j then
          x.2.1 ⟨(2 * (i + 1 + (j + 1)) - 1 - d.1) / 2 - 1, by omega⟩
        else 0
      else 0) = 0 := by split_ifs <;> first | omega | rfl
    have hN2 : (if h : 1 ≤ d.1 ∧ d.1 < 2 * (i + 1) ∧ d.1 % 2 = 1 then
        if h' : 1 ≤ i + 1 + (j + 1) - 1 - (d.1 - 1) / 2 ∧
            i + 1 + (j + 1) - 1 - (d.1 - 1) / 2 ≤ i + j then
          x.2.1 ⟨i + 1 + (j + 1) - 1 - (d.1 - 1) / 2 - 1, by omega⟩
        else 0
      else 0) = 0 := by split_ifs <;> first | omega | rfl
    have hM1 : (if h : 2 * (j + 1) ≤ d.1 ∧ d.1 < i + 1 + 2 * (j + 1) then
        if h' : 1 ≤ i + 1 + 2 * (j + 1) - 1 - d.1 ∧
            i + 1 + 2 * (j + 1) - 1 - d.1 ≤ i + j then
          x.2.1 ⟨i + 1 + 2 * (j + 1) - 1 - d.1 - 1, by omega⟩
        else 0
      else 0) = 0 := by split_ifs <;> first | omega | rfl
    have hV1 : (if h : j + 1 + 1 ≤ d.1 ∧ d.1 ≤ 2 * (j + 1) then
        if h' : 1 ≤ i + 1 + 2 * (j + 1) - d.1 ∧
            i + 1 + 2 * (j + 1) - d.1 ≤ i + j then
          x.2.1 ⟨i + 1 + 2 * (j + 1) - d.1 - 1, by omega⟩
        else 0
      else 0) = 0 := by split_ifs <;> first | omega | rfl
    rw [hC2, hCi, hCj, hEi, hEj, hM2, hN2, hM1, hV1]; ring

/-- Extreme coefficients `d = 0, 2s+4` of `∂_{i+1, j+1}(x)` read `C 0` and `C (s+2)`. -/
private lemma smallD1_extremes_C (i j : ℕ) (x : SmallDeg1 R (i + 1) (j + 1)) :
    smallD1 R (i + 1) (j + 1) x ⟨0, by omega⟩ = x.1 ⟨0, by omega⟩ ∧
    smallD1 R (i + 1) (j + 1) x ⟨2 * (i + 1 + (j + 1)), by omega⟩ =
      x.1 ⟨i + 1 + (j + 1), by omega⟩ := by
  constructor
  · dsimp only [smallD1, LinearMap.coe_mk, AddHom.coe_mk, smallD1Fun]
    rw [if_t (by omega), dif_f (by omega), dif_f (by omega), if_f (by omega),
      if_f (by omega), dif_f (by omega), dif_f (by omega), dif_f (by omega),
      dif_f (by omega)]
    ring
  · dsimp only [smallD1, LinearMap.coe_mk, AddHom.coe_mk, smallD1Fun]
    have hC2 : (if 2 * (i + 1 + (j + 1)) % 2 = 0 then
        x.1 ⟨2 * (i + 1 + (j + 1)) / 2, by omega⟩ else 0) =
        x.1 ⟨i + 1 + (j + 1), by omega⟩ := by
      rw [if_t (by omega)]
      exact congrArg x.1 (Fin.ext (by dsimp; omega))
    rw [hC2, dif_f (by omega), dif_f (by omega), if_f (by omega), if_f (by omega),
      dif_f (by omega), dif_f (by omega), dif_f (by omega), dif_f (by omega)]
    ring

/-- Next-to-extreme coefficients `d = 1, 2s+3` when `C 0 = C (s+2) = 0` read `-λ_{s+1}` and `λ_0`. -/
private lemma smallD1_extremes_lam (i j : ℕ) (x : SmallDeg1 R (i + 1) (j + 1))
    (hC0 : x.1 ⟨0, by omega⟩ = 0) (hCs : x.1 ⟨i + 1 + (j + 1), by omega⟩ = 0) :
    smallD1 R (i + 1) (j + 1) x ⟨1, by omega⟩ = -(x.2.1 ⟨i + j + 1, by omega⟩) ∧
    smallD1 R (i + 1) (j + 1) x ⟨2 * (i + j) + 3, by omega⟩ = x.2.1 ⟨0, by omega⟩ := by
  constructor
  · dsimp only [smallD1, LinearMap.coe_mk, AddHom.coe_mk, smallD1Fun]
    have hCi : (if h : i + 1 ≤ 1 ∧ 1 ≤ 2 * (i + 1) + (j + 1) then x.1 ⟨1 - (i + 1), by omega⟩ else 0) = 0 := by
      split_ifs with h
      · exact (congrArg x.1 (Fin.ext (by dsimp; omega))).trans hC0
      · rfl
    have hCj : (if h : j + 1 ≤ 1 ∧ 1 ≤ i + 1 + 2 * (j + 1) then x.1 ⟨1 - (j + 1), by omega⟩ else 0) = 0 := by
      split_ifs with h
      · exact (congrArg x.1 (Fin.ext (by dsimp; omega))).trans hC0
      · rfl
    have hN2 : (if h : 1 ≤ 1 ∧ 1 < 2 * (i + 1) ∧ 1 % 2 = 1 then
        x.2.1 ⟨i + 1 + (j + 1) - 1 - (1 - 1) / 2, by omega⟩ else 0) =
        x.2.1 ⟨i + j + 1, by omega⟩ := by
      rw [dif_t (by omega)]
      exact congrArg x.2.1 (Fin.ext (by dsimp; omega))
    rw [hCi, hCj, hN2, if_f (by omega), if_f (by omega), if_f (by omega),
      dif_f (by omega), dif_f (by omega), dif_f (by omega)]
    ring
  · dsimp only [smallD1, LinearMap.coe_mk, AddHom.coe_mk, smallD1Fun]
    have hCi : (if h : i + 1 ≤ 2 * (i + j) + 3 ∧ 2 * (i + j) + 3 ≤ 2 * (i + 1) + (j + 1) then
        x.1 ⟨2 * (i + j) + 3 - (i + 1), by omega⟩ else 0) = 0 := by
      split_ifs with h
      · exact (congrArg x.1 (Fin.ext (by dsimp; omega))).trans hCs
      · rfl
    have hCj : (if h : j + 1 ≤ 2 * (i + j) + 3 ∧ 2 * (i + j) + 3 ≤ i + 1 + 2 * (j + 1) then
        x.1 ⟨2 * (i + j) + 3 - (j + 1), by omega⟩ else 0) = 0 := by
      split_ifs with h
      · exact (congrArg x.1 (Fin.ext (by dsimp; omega))).trans hCs
      · rfl
    have hM2 : (if h : 2 * (j + 1) + 1 ≤ 2 * (i + j) + 3 ∧ 2 * (i + j) + 3 < 2 * (i + 1 + (j + 1)) ∧
          (2 * (i + j) + 3) % 2 = 1 then
        x.2.1 ⟨(2 * (i + 1 + (j + 1)) - 1 - (2 * (i + j) + 3)) / 2, by omega⟩ else 0) =
        x.2.1 ⟨0, by omega⟩ := by
      rw [dif_t (by omega)]
      exact congrArg x.2.1 (Fin.ext (by dsimp; omega))
    rw [hCi, hCj, hM2, if_f (by omega), if_f (by omega), if_f (by omega),
      dif_f (by omega), dif_f (by omega), dif_f (by omega)]
    ring

/-- If all four extreme coordinates vanish, `x = liftDeg1 (dropDeg1 x)`. -/
private lemma eq_liftDeg1_dropDeg1 (i j : ℕ) (x : SmallDeg1 R (i + 1) (j + 1))
    (hC0 : x.1 ⟨0, by omega⟩ = 0) (hCs : x.1 ⟨i + 1 + (j + 1), by omega⟩ = 0)
    (hl0 : x.2.1 ⟨0, by omega⟩ = 0) (hls : x.2.1 ⟨i + j + 1, by omega⟩ = 0) :
    x = liftDeg1 R i j (dropDeg1 R i j x) := by
  refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun r ↦ ?_) rfl)
  · simp only [liftDeg1, dropDeg1]
    split_ifs with h
    · exact congrArg x.1 (Fin.ext (by dsimp; omega))
    · have hk : k.1 = 0 ∨ k.1 = i + 1 + (j + 1) := by omega
      rcases hk with h0 | hs
      · exact (congrArg x.1 (Fin.ext h0)).trans hC0
      · exact (congrArg x.1 (Fin.ext hs)).trans hCs
  · simp only [liftDeg1, dropDeg1]
    split_ifs with h
    · exact congrArg x.2.1 (Fin.ext (by dsimp; omega))
    · have hr : r.1 = 0 ∨ r.1 = i + j + 1 := by omega
      rcases hr with h0 | hs
      · exact (congrArg x.2.1 (Fin.ext h0)).trans hl0
      · exact (congrArg x.2.1 (Fin.ext hs)).trans hls

/-- **Main exactness theorem for the off-diagonal small polynomial complex (`i ≠ j`)** over any
commutative ring `R`: `smallD0` is injective, `ker smallD1 = im smallD0`, and `smallD1` is surjective. -/
theorem small_exact_ne : ∀ (i j : ℕ), i ≠ j →
    Function.Injective (smallD0 R i j) ∧
    (∀ x, smallD1 R i j x = 0 → ∃ r, smallD0 R i j r = x) ∧
    Function.Surjective (smallD1 R i j)
  | 0, 0, h => absurd rfl h
  | 0, m + 1, _ => small_exact_zero_succ R m
  | m + 1, 0, _ => small_exact_succ_zero R m
  | i + 1, j + 1, h => by
    have hij : i ≠ j := fun he ↦ h (congrArg (· + 1) he)
    obtain ⟨hinj, hker, hsurj⟩ := small_exact_ne i j hij
    refine ⟨?_, ?_, ?_⟩
    · intro r₁ r₂ heq
      apply hinj
      have hdrop := congrArg (dropDeg1 R i j) heq
      rw [← liftDeg1_smallD0, ← liftDeg1_smallD0] at hdrop
      refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun m ↦ ?_) rfl)
      · have hk := congrArg (fun z : SmallDeg1 R i j ↦ z.1 k) hdrop
        have hk_le : k.1 ≤ i + j := by omega
        simpa [dropDeg1, liftDeg1, hk_le] using hk
      · rfl
    · intro x hx
      have ⟨hC0, hCs⟩ := smallD1_extremes_C R i j x
      rw [hx] at hC0 hCs
      have ⟨hls, hl0⟩ := smallD1_extremes_lam R i j x hC0.symm hCs.symm
      rw [hx] at hls hl0
      have hls' : x.2.1 ⟨i + j + 1, by omega⟩ = 0 := by
        simpa [Pi.zero_apply, neg_eq_zero] using hls.symm
      have hx_eq := eq_liftDeg1_dropDeg1 R i j x hC0.symm hCs.symm hl0.symm hls'
      have hdrop_ker : smallD1 R i j (dropDeg1 R i j x) = 0 := by
        funext d
        have hd := congrFun hx ⟨d.1 + 2, by omega⟩
        rw [hx_eq, smallD1_liftDeg1] at hd
        have hcond : 2 ≤ d.1 + 2 ∧ d.1 + 2 ≤ 2 * (i + j) + 2 := by omega
        simpa [hcond] using hd
      obtain ⟨r, hr⟩ := hker (dropDeg1 R i j x) hdrop_ker
      exact ⟨r, by rw [← liftDeg1_smallD0, hr, ← hx_eq]⟩
    · intro y
      -- Step 1: kill `y 0` and `y (2s+4)` using `x₁ = (y 0 · 1 + y (2s+4) · z^{s+2}, 0, 0)`.
      let x1 : SmallDeg1 R (i + 1) (j + 1) :=
        (fun k ↦ (if k.1 = 0 then y ⟨0, by omega⟩ else 0) +
          (if k.1 = i + 1 + (j + 1) then y ⟨2 * (i + 1 + (j + 1)), by omega⟩ else 0), 0, 0)
      let y1 := y - smallD1 R (i + 1) (j + 1) x1
      have hy1_0 : y1 ⟨0, by omega⟩ = 0 := by
        have h := (smallD1_extremes_C R i j x1).1
        simp only [y1, Pi.sub_apply, h, x1]; simp
      have hy1_top : y1 ⟨2 * (i + 1 + (j + 1)), by omega⟩ = 0 := by
        have h := (smallD1_extremes_C R i j x1).2
        simp only [y1, Pi.sub_apply, h, x1]; simp
      -- Step 2: kill `y1 1` and `y1 (2s+3)` using `x₂ = (0, λ_0 = y1(2s+3), λ_{s+1} = -y1(1), 0)`.
      let x2 : SmallDeg1 R (i + 1) (j + 1) :=
        (0, fun r ↦ (if r.1 = 0 then y1 ⟨2 * (i + j) + 3, by omega⟩ else 0) -
          (if r.1 = i + j + 1 then y1 ⟨1, by omega⟩ else 0), 0)
      let y2 := y1 - smallD1 R (i + 1) (j + 1) x2
      have hx2_C : (smallD1 R (i + 1) (j + 1) x2 ⟨0, by omega⟩ = 0) ∧
          (smallD1 R (i + 1) (j + 1) x2 ⟨2 * (i + 1 + (j + 1)), by omega⟩ = 0) :=
        smallD1_extremes_C R i j x2
      have hx2_L := smallD1_extremes_lam R i j x2 rfl rfl
      have hy2_0 : y2 ⟨0, by omega⟩ = 0 := by
        simp only [y2, Pi.sub_apply, hy1_0, hx2_C.1, sub_self]
      have hy2_top : y2 ⟨2 * (i + 1 + (j + 1)), by omega⟩ = 0 := by
        simp only [y2, Pi.sub_apply, hy1_top, hx2_C.2, sub_self]
      have hy2_1 : y2 ⟨1, by omega⟩ = 0 := by
        simp only [y2, Pi.sub_apply, hx2_L.1, x2]; simp
      have hy2_pen : y2 ⟨2 * (i + j) + 3, by omega⟩ = 0 := by
        simp only [y2, Pi.sub_apply, hx2_L.2, x2]; simp
      -- Step 3: apply IH to the interior of `y2`.
      obtain ⟨x3, hx3⟩ := hsurj (fun d ↦ y2 ⟨d.1 + 2, by omega⟩)
      refine ⟨x1 + x2 + liftDeg1 R i j x3, funext fun d ↦ ?_⟩
      simp only [map_add, Pi.add_apply]
      by_cases hd : 2 ≤ d.1 ∧ d.1 ≤ 2 * (i + j) + 2
      · rw [smallD1_liftDeg1, dif_t hd]
        have h3 := congrFun hx3 ⟨d.1 - 2, by omega⟩
        have hd_eq : (⟨d.1 - 2 + 2, by omega⟩ : Fin (2 * (i + 1 + (j + 1)) + 1)) = d :=
          Fin.ext (by dsimp; have := hd.1; omega)
        rw [hd_eq] at h3
        rw [h3]
        simp only [y2, y1, Pi.sub_apply]; ring
      · rw [smallD1_liftDeg1, dif_f hd, add_zero]
        have h4 : d.1 = 0 ∨ d.1 = 1 ∨ d.1 = 2 * (i + j) + 3 ∨ d.1 = 2 * (i + j) + 4 := by omega
        rcases h4 with h0 | h1 | h3 | h4
        · have hd' : d = ⟨0, by omega⟩ := Fin.ext h0; rw [hd']
          have := hy2_0; simp only [y2, y1, Pi.sub_apply] at this; linear_combination -this
        · have hd' : d = ⟨1, by omega⟩ := Fin.ext h1; rw [hd']
          have := hy2_1; simp only [y2, y1, Pi.sub_apply] at this; linear_combination -this
        · have hd' : d = ⟨2 * (i + j) + 3, by omega⟩ := Fin.ext h3; rw [hd']
          have := hy2_pen; simp only [y2, y1, Pi.sub_apply] at this; linear_combination -this
        · have hd' : d = ⟨2 * (i + 1 + (j + 1)), by omega⟩ := Fin.ext (by dsimp; omega); rw [hd']
          have := hy2_top; simp only [y2, y1, Pi.sub_apply] at this; linear_combination -this

/-- **Main exactness theorem for the diagonal small polynomial complex (`i = j`)** over any
commutative ring `R`: `smallD0 = 0`, `ker smallD1 = { (0, 0, e) | e ∈ R }`, and `smallD1` is surjective. -/
theorem small_exact_diag : ∀ (i : ℕ),
    (∀ x, smallD1 R i i x = 0 → x = (0, 0, x.2.2)) ∧
    Function.Surjective (smallD1 R i i)
  | 0 => by
    refine ⟨fun x hx ↦ ?_, fun y ↦ ?_⟩
    · have h0 := congrFun hx 0
      rw [smallD1_zero_zero] at h0
      have hC0 : x.1 0 = 0 := neg_eq_zero.mp h0
      refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun r ↦ r.elim0) rfl)
      have hk : k = 0 := Fin.ext (by omega)
      subst hk; exact hC0
    · refine ⟨(fun _ ↦ -(y 0), 0, 0), funext fun d ↦ ?_⟩
      have hd : d = 0 := Fin.ext (by omega)
      subst hd; rw [smallD1_zero_zero]; simp
  | i + 1 => by
    obtain ⟨hker, hsurj⟩ := small_exact_diag i
    refine ⟨?_, ?_⟩
    · intro x hx
      have ⟨hC0, hCs⟩ := smallD1_extremes_C R i i x
      rw [hx] at hC0 hCs
      have ⟨hls, hl0⟩ := smallD1_extremes_lam R i i x hC0.symm hCs.symm
      rw [hx] at hls hl0
      have hls' : x.2.1 ⟨i + i + 1, by omega⟩ = 0 := by
        simpa [Pi.zero_apply, neg_eq_zero] using hls.symm
      have hx_eq := eq_liftDeg1_dropDeg1 R i i x hC0.symm hCs.symm hl0.symm hls'
      have hdrop_ker : smallD1 R i i (dropDeg1 R i i x) = 0 := by
        funext d
        have hd := congrFun hx ⟨d.1 + 2, by omega⟩
        rw [hx_eq, smallD1_liftDeg1] at hd
        have hcond : 2 ≤ d.1 + 2 ∧ d.1 + 2 ≤ 2 * (i + i) + 2 := by omega
        simpa [hcond] using hd
      have hdrop := hker (dropDeg1 R i i x) hdrop_ker
      rw [hx_eq, hdrop]
      refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun r ↦ ?_) rfl)
      · simp [liftDeg1]
      · simp [liftDeg1]
    · intro y
      let x1 : SmallDeg1 R (i + 1) (i + 1) :=
        (fun k ↦ (if k.1 = 0 then y ⟨0, by omega⟩ else 0) +
          (if k.1 = i + 1 + (i + 1) then y ⟨2 * (i + 1 + (i + 1)), by omega⟩ else 0), 0, 0)
      let y1 := y - smallD1 R (i + 1) (i + 1) x1
      have hy1_0 : y1 ⟨0, by omega⟩ = 0 := by
        have h := (smallD1_extremes_C R i i x1).1
        simp only [y1, Pi.sub_apply, h, x1]; simp
      have hy1_top : y1 ⟨2 * (i + 1 + (i + 1)), by omega⟩ = 0 := by
        have h := (smallD1_extremes_C R i i x1).2
        simp only [y1, Pi.sub_apply, h, x1]; simp
      let x2 : SmallDeg1 R (i + 1) (i + 1) :=
        (0, fun r ↦ (if r.1 = 0 then y1 ⟨2 * (i + i) + 3, by omega⟩ else 0) -
          (if r.1 = i + i + 1 then y1 ⟨1, by omega⟩ else 0), 0)
      let y2 := y1 - smallD1 R (i + 1) (i + 1) x2
      have hx2_C : (smallD1 R (i + 1) (i + 1) x2 ⟨0, by omega⟩ = 0) ∧
          (smallD1 R (i + 1) (i + 1) x2 ⟨2 * (i + 1 + (i + 1)), by omega⟩ = 0) :=
        smallD1_extremes_C R i i x2
      have hx2_L := smallD1_extremes_lam R i i x2 rfl rfl
      have hy2_0 : y2 ⟨0, by omega⟩ = 0 := by
        simp only [y2, Pi.sub_apply, hy1_0, hx2_C.1, sub_self]
      have hy2_top : y2 ⟨2 * (i + 1 + (i + 1)), by omega⟩ = 0 := by
        simp only [y2, Pi.sub_apply, hy1_top, hx2_C.2, sub_self]
      have hy2_1 : y2 ⟨1, by omega⟩ = 0 := by
        simp only [y2, Pi.sub_apply, hx2_L.1, x2]; simp
      have hy2_pen : y2 ⟨2 * (i + i) + 3, by omega⟩ = 0 := by
        simp only [y2, Pi.sub_apply, hx2_L.2, x2]; simp
      obtain ⟨x3, hx3⟩ := hsurj (fun d ↦ y2 ⟨d.1 + 2, by omega⟩)
      refine ⟨x1 + x2 + liftDeg1 R i i x3, funext fun d ↦ ?_⟩
      simp only [map_add, Pi.add_apply]
      by_cases hd : 2 ≤ d.1 ∧ d.1 ≤ 2 * (i + i) + 2
      · rw [smallD1_liftDeg1, dif_t hd]
        have h3 := congrFun hx3 ⟨d.1 - 2, by omega⟩
        have hd_eq : (⟨d.1 - 2 + 2, by omega⟩ : Fin (2 * (i + 1 + (i + 1)) + 1)) = d :=
          Fin.ext (by dsimp; have := hd.1; omega)
        rw [hd_eq] at h3
        rw [h3]
        simp only [y2, y1, Pi.sub_apply]; ring
      · rw [smallD1_liftDeg1, dif_f hd, add_zero]
        have h4 : d.1 = 0 ∨ d.1 = 1 ∨ d.1 = 2 * (i + i) + 3 ∨ d.1 = 2 * (i + i) + 4 := by omega
        rcases h4 with h0 | h1 | h3 | h4
        · have hd' : d = ⟨0, by omega⟩ := Fin.ext h0; rw [hd']
          have := hy2_0; simp only [y2, y1, Pi.sub_apply] at this; linear_combination -this
        · have hd' : d = ⟨1, by omega⟩ := Fin.ext h1; rw [hd']
          have := hy2_1; simp only [y2, y1, Pi.sub_apply] at this; linear_combination -this
        · have hd' : d = ⟨2 * (i + i) + 3, by omega⟩ := Fin.ext h3; rw [hd']
          have := hy2_pen; simp only [y2, y1, Pi.sub_apply] at this; linear_combination -this
        · have hd' : d = ⟨2 * (i + 1 + (i + 1)), by omega⟩ := Fin.ext (by dsimp; omega); rw [hd']
          have := hy2_top; simp only [y2, y1, Pi.sub_apply] at this; linear_combination -this

/-! ### Pinned small polynomial complex (`∂_pin(C, λ, e) = (∂(C, λ, e), e)`) -/

/-- Pinned degree-1 differential `(∂, proj_e) : SmallDeg1 R i j → SmallDeg2 R i j × R`. -/
def smallPinD1 (i j : ℕ) : SmallDeg1 R i j →ₗ[R] SmallDeg2 R i j × R where
  toFun x := (smallD1 R i j x, x.2.2)
  map_add' x y := Prod.ext (map_add (smallD1 R i j) x y) rfl
  map_smul' c x := Prod.ext (map_smul (smallD1 R i j) c x) rfl

theorem smallPinD1_comp_smallD0 (i j : ℕ) :
    (smallPinD1 R i j).comp (smallD0 R i j) = 0 := by
  apply LinearMap.ext; intro r
  refine Prod.ext (funext fun d ↦ ?_) rfl
  exact congrFun (LinearMap.congr_fun (smallD1_comp_smallD0 R i j) r) d

/-- On the diagonal `i = j`, `smallPinD1` is an `R`-linear isomorphism (`H^1 = H^2 = 0`). -/
theorem smallPinD1_bijective_diag (i : ℕ) :
    Function.Bijective (smallPinD1 R i i) := by
  obtain ⟨hker, hsurj⟩ := small_exact_diag R i
  constructor
  · intro x₁ x₂ h
    have hsub : smallPinD1 R i i (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
    have h1 : smallD1 R i i (x₁ - x₂) = 0 := congrArg Prod.fst hsub
    have h2 : (x₁ - x₂).2.2 = 0 := congrArg Prod.snd hsub
    have hk := hker (x₁ - x₂) h1
    rw [h2] at hk
    exact sub_eq_zero.mp hk
  · rintro ⟨y, e⟩
    obtain ⟨x, hx⟩ := hsurj y
    refine ⟨(x.1, x.2.1, e), Prod.ext ?_ rfl⟩
    have hdiff : (x.1, x.2.1, e) = x + (0, 0, e - x.2.2) := by
      refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    change smallD1 R i i (x.1, x.2.1, e) = y
    rw [hdiff, map_add, hx, smallD1_e_eq_zero, add_zero]

/-- Off the diagonal `i ≠ j`, `ker smallPinD1 = im smallD0`, and `coker smallPinD1 ≃ R`
via the pin coordinate `(0, 1)`. -/
theorem smallPin_exact_ne (i j : ℕ) (hij : i ≠ j) :
    (∀ x, smallPinD1 R i j x = 0 → ∃ r, smallD0 R i j r = x) ∧
    (∀ y : SmallDeg2 R i j × R, ∃ (x : SmallDeg1 R i j) (c : R),
      smallPinD1 R i j x + (0, c) = y) ∧
    (∀ c : R, (∃ x : SmallDeg1 R i j, smallPinD1 R i j x = (0, c)) → c = 0) := by
  obtain ⟨_, hker, hsurj⟩ := small_exact_ne R i j hij
  refine ⟨fun x hx ↦ hker x (congrArg Prod.fst hx), ?_, ?_⟩
  · rintro ⟨y, b⟩
    obtain ⟨x, hx⟩ := hsurj y
    refine ⟨x, b - x.2.2, Prod.ext ?_ ?_⟩
    · change smallD1 R i j x + 0 = y; rw [hx, add_zero]
    · change x.2.2 + (b - x.2.2) = b; ring
  · rintro c ⟨x, hx⟩
    have h1 : smallD1 R i j x = 0 := congrArg Prod.fst hx
    have h2 : x.2.2 = c := congrArg Prod.snd hx
    obtain ⟨r, rfl⟩ := hker x h1
    exact h2.symm

end SmallPoly

end IntegralARC.ProjectiveLine
