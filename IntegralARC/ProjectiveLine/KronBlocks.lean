/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SDR
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Universal Kronecker diagonal-difference SDRs (`KronBlocks`)

Every pure-Kronecker arrow and relation block in `Var_{A₀}(L_i, L_j)` (`abv, c, mn, q, vz,
rel1, rel3, rel4, rel5, rel6`) is governed by two universal diagonal-difference operators
over any `R`-module `V`:

1. `diagSurjOp R V a b` (`a ≤ b`):
   `(Fin (a + 1) → Fin b → V) →ₗ[R] (Fin a → Fin (b + 1) → V)`
   `(D v) r j = v r (j - 1) - v (r + 1) j`
   which is split surjective over any commutative ring `R`, with kernel `Fin (b - a) → V`
   (`diagSurjSDR`).
2. `diagInjOp R V k m`:
   `(Fin k → Fin m → V) →ₗ[R] (Fin (k + 1) → Fin (m + 1) → V)`
   `(E u) r j = u (r - 1) j - u r (j - 1)`
   which is split injective over any commutative ring `R`, with cokernel `Fin (k + m + 1) → V`
   (`diagInjSDR`).

Both operators are proved via explicit telescoping-sum right/left inverses.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open scoped BigOperators

private lemma if_t {α : Sort*} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma if_f {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a b : α} :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma dif_t {α : Sort*} {p : Prop} [Decidable p] (h : p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = a h := by split_ifs; rfl

private lemma dif_f {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = b h := by split_ifs; rfl

/-- Telescoping sum helper: `∑ t : Fin n, (f t.succ - f t.castSucc) = f (Fin.last n) - f 0`. -/
private lemma sum_fin_telescope {M : Type} [AddCommGroup M] :
    ∀ (n : ℕ) (f : Fin (n + 1) → M),
      ∑ t : Fin n, (f t.succ - f t.castSucc) = f (Fin.last n) - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin n, (f i.succ.succ - f i.succ.castSucc)) =
        ∑ i : Fin n, (f i.succ.succ - f i.castSucc.succ) :=
      Finset.sum_congr rfl fun i _ ↦ rfl
    rw [htail, sum_fin_telescope n (fun k ↦ f k.succ)]
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_last]
    abel

section DiagSurj

variable (R : Type) [CommRing R] (V : Type) [AddCommGroup V] [Module R V]

/-- The diagonal-difference operator
`(diagSurjOp v) r j = (if 0 < j then v r (j - 1) else 0) - (if j < b then v (r + 1) j else 0)`. -/
def diagSurjOp (a b : ℕ) :
    (Fin (a + 1) → Fin b → V) →ₗ[R] (Fin a → Fin (b + 1) → V) where
  toFun v r j :=
    (if h : 0 < j.1 then v r.castSucc ⟨j.1 - 1, by omega⟩ else 0) -
    (if h : j.1 < b then v r.succ ⟨j.1, h⟩ else 0)
  map_add' u v := by
    funext r j
    change (if h : 0 < j.1 then u r.castSucc ⟨j.1 - 1, by omega⟩ + v r.castSucc ⟨j.1 - 1, by omega⟩ else 0) -
      (if h : j.1 < b then u r.succ ⟨j.1, h⟩ + v r.succ ⟨j.1, h⟩ else 0) =
      ((if h : 0 < j.1 then u r.castSucc ⟨j.1 - 1, by omega⟩ else 0) -
        (if h : j.1 < b then u r.succ ⟨j.1, h⟩ else 0)) +
      ((if h : 0 < j.1 then v r.castSucc ⟨j.1 - 1, by omega⟩ else 0) -
        (if h : j.1 < b then v r.succ ⟨j.1, h⟩ else 0))
    by_cases h1 : 0 < j.1 <;> by_cases h2 : j.1 < b
    · rw [dif_t h1, dif_t h2, dif_t h1, dif_t h2, dif_t h1, dif_t h2]; abel
    · rw [dif_t h1, dif_f h2, dif_t h1, dif_f h2, dif_t h1, dif_f h2]; abel
    · rw [dif_f h1, dif_t h2, dif_f h1, dif_t h2, dif_f h1, dif_t h2]; abel
    · rw [dif_f h1, dif_f h2, dif_f h1, dif_f h2, dif_f h1, dif_f h2]; abel
  map_smul' c v := by
    funext r j
    change (if h : 0 < j.1 then c • v r.castSucc ⟨j.1 - 1, by omega⟩ else 0) -
      (if h : j.1 < b then c • v r.succ ⟨j.1, h⟩ else 0) =
      c • ((if h : 0 < j.1 then v r.castSucc ⟨j.1 - 1, by omega⟩ else 0) -
        (if h : j.1 < b then v r.succ ⟨j.1, h⟩ else 0))
    by_cases h1 : 0 < j.1 <;> by_cases h2 : j.1 < b
    · rw [dif_t h1, dif_t h2, dif_t h1, dif_t h2, smul_sub]
    · rw [dif_t h1, dif_f h2, dif_t h1, dif_f h2, sub_zero, sub_zero]
    · rw [dif_f h1, dif_t h2, dif_f h1, dif_t h2, zero_sub, zero_sub, smul_neg]
    · rw [dif_f h1, dif_f h2, dif_f h1, dif_f h2, sub_self, smul_zero]

/-- Kernel inclusion `ι : (Fin (b - a) → V) →ₗ[R] (Fin (a + 1) → Fin b → V)` placing `c (j - r)`
on the central band `r ≤ j < r + (b - a)`. -/
def diagSurjIncl (a b : ℕ) :
    (Fin (b - a) → V) →ₗ[R] (Fin (a + 1) → Fin b → V) where
  toFun c r j :=
    if h : r.1 ≤ j.1 ∧ j.1 < r.1 + (b - a) then c ⟨j.1 - r.1, by omega⟩ else 0
  map_add' u v := by
    funext r j
    change (if h : r.1 ≤ j.1 ∧ j.1 < r.1 + (b - a) then
        u ⟨j.1 - r.1, by omega⟩ + v ⟨j.1 - r.1, by omega⟩ else 0) =
      (if h : r.1 ≤ j.1 ∧ j.1 < r.1 + (b - a) then u ⟨j.1 - r.1, by omega⟩ else 0) +
      (if h : r.1 ≤ j.1 ∧ j.1 < r.1 + (b - a) then v ⟨j.1 - r.1, by omega⟩ else 0)
    by_cases h : r.1 ≤ j.1 ∧ j.1 < r.1 + (b - a)
    · rw [dif_t h, dif_t h, dif_t h]
    · rw [dif_f h, dif_f h, dif_f h, add_zero]
  map_smul' s c := by
    funext r j
    change (if h : r.1 ≤ j.1 ∧ j.1 < r.1 + (b - a) then s • c ⟨j.1 - r.1, by omega⟩ else 0) =
      s • (if h : r.1 ≤ j.1 ∧ j.1 < r.1 + (b - a) then c ⟨j.1 - r.1, by omega⟩ else 0)
    by_cases h : r.1 ≤ j.1 ∧ j.1 < r.1 + (b - a)
    · rw [dif_t h, dif_t h]
    · rw [dif_f h, dif_f h, smul_zero]

/-- Kernel projection `π : (Fin (a + 1) → Fin b → V) →ₗ[R] (Fin (b - a) → V)` reading row `0`. -/
def diagSurjProj (a b : ℕ) :
    (Fin (a + 1) → Fin b → V) →ₗ[R] (Fin (b - a) → V) where
  toFun v d := v 0 ⟨d.1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit right inverse `sec` to `diagSurjOp` when `a ≤ b`. -/
def diagSurjSec (a b : ℕ) (hab : a ≤ b) :
    (Fin a → Fin (b + 1) → V) →ₗ[R] (Fin (a + 1) → Fin b → V) where
  toFun w r j :=
    if h : j.1 < r.1 + (b - a) then
      -(∑ t : Fin (min r.1 (j.1 + 1)),
        w ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩)
    else
      ∑ t : Fin (b - j.1),
        w ⟨r.1 + t.1, by omega⟩ ⟨j.1 + 1 + t.1, by omega⟩
  map_add' u v := by
    funext r j
    change (if h : j.1 < r.1 + (b - a) then
        -(∑ t : Fin (min r.1 (j.1 + 1)),
          (u ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩ +
           v ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩))
      else
        ∑ t : Fin (b - j.1),
          (u ⟨r.1 + t.1, by omega⟩ ⟨j.1 + 1 + t.1, by omega⟩ +
           v ⟨r.1 + t.1, by omega⟩ ⟨j.1 + 1 + t.1, by omega⟩)) =
      (if h : j.1 < r.1 + (b - a) then
        -(∑ t : Fin (min r.1 (j.1 + 1)), u ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩)
      else ∑ t : Fin (b - j.1), u ⟨r.1 + t.1, by omega⟩ ⟨j.1 + 1 + t.1, by omega⟩) +
      (if h : j.1 < r.1 + (b - a) then
        -(∑ t : Fin (min r.1 (j.1 + 1)), v ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩)
      else ∑ t : Fin (b - j.1), v ⟨r.1 + t.1, by omega⟩ ⟨j.1 + 1 + t.1, by omega⟩)
    by_cases h : j.1 < r.1 + (b - a)
    · rw [dif_t h, dif_t h, dif_t h, Finset.sum_add_distrib, neg_add]
    · rw [dif_f h, dif_f h, dif_f h, Finset.sum_add_distrib]
  map_smul' c w := by
    funext r j
    change (if h : j.1 < r.1 + (b - a) then
        -(∑ t : Fin (min r.1 (j.1 + 1)), c • w ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩)
      else ∑ t : Fin (b - j.1), c • w ⟨r.1 + t.1, by omega⟩ ⟨j.1 + 1 + t.1, by omega⟩) =
      c • (if h : j.1 < r.1 + (b - a) then
        -(∑ t : Fin (min r.1 (j.1 + 1)), w ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩)
      else ∑ t : Fin (b - j.1), w ⟨r.1 + t.1, by omega⟩ ⟨j.1 + 1 + t.1, by omega⟩)
    by_cases h : j.1 < r.1 + (b - a)
    · rw [dif_t h, dif_t h, ← Finset.smul_sum, smul_neg]
    · rw [dif_f h, dif_f h, ← Finset.smul_sum]

lemma diagSurjProj_incl (a b : ℕ) (c : Fin (b - a) → V) :
    diagSurjProj R V a b (diagSurjIncl R V a b c) = c := by
  funext d
  dsimp only [diagSurjProj, diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
  have h : (0 : Fin (a + 1)).1 ≤ d.1 ∧ d.1 < (0 : Fin (a + 1)).1 + (b - a) := by
    simp
  rw [dif_t h]
  rfl

lemma diagSurjOp_incl (a b : ℕ) (c : Fin (b - a) → V) :
    diagSurjOp R V a b (diagSurjIncl R V a b c) = 0 := by
  funext r j
  dsimp only [diagSurjOp, diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  by_cases h0 : 0 < j.1
  · by_cases hb : j.1 < b
    · rw [dif_t h0, dif_t hb]
      by_cases hc : r.1 + 1 ≤ j.1 ∧ j.1 < r.1 + 1 + (b - a)
      · have hc1 : r.castSucc.1 ≤ j.1 - 1 ∧ j.1 - 1 < r.castSucc.1 + (b - a) := by
          simp only [Fin.val_castSucc]; omega
        have hc2 : r.succ.1 ≤ j.1 ∧ j.1 < r.succ.1 + (b - a) := by
          simp only [Fin.val_succ]; omega
        rw [dif_t hc1, dif_t hc2]
        have heq : (⟨j.1 - 1 - r.castSucc.1, by omega⟩ : Fin (b - a)) =
            ⟨j.1 - r.succ.1, by omega⟩ := Fin.ext (by simp; omega)
        rw [heq, sub_self]
      · have hc1 : ¬ (r.castSucc.1 ≤ j.1 - 1 ∧ j.1 - 1 < r.castSucc.1 + (b - a)) := by
          simp only [Fin.val_castSucc]; omega
        have hc2 : ¬ (r.succ.1 ≤ j.1 ∧ j.1 < r.succ.1 + (b - a)) := by
          simp only [Fin.val_succ]; omega
        rw [dif_f hc1, dif_f hc2, sub_self]
    · rw [dif_t h0, dif_f hb, sub_zero]
      have hc1 : ¬ (r.castSucc.1 ≤ j.1 - 1 ∧ j.1 - 1 < r.castSucc.1 + (b - a)) := by
        simp only [Fin.val_castSucc]; omega
      rw [dif_f hc1]
  · rw [dif_f h0, zero_sub]
    by_cases hb : j.1 < b
    · rw [dif_t hb]
      have hc2 : ¬ (r.succ.1 ≤ j.1 ∧ j.1 < r.succ.1 + (b - a)) := by
        simp only [Fin.val_succ]; omega
      rw [dif_f hc2, neg_zero]
    · rw [dif_f hb, neg_zero]

lemma diagSurjOp_sec (a b : ℕ) (hab : a ≤ b) (w : Fin a → Fin (b + 1) → V) :
    diagSurjOp R V a b (diagSurjSec R V a b hab w) = w := by
  funext r j
  dsimp only [diagSurjOp, diagSurjSec, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hband : j.1 < r.1 + 1 + (b - a)
  · by_cases h0 : 0 < j.1
    · have hlt_b : j.1 < b := by omega
      rw [dif_t h0, dif_t hlt_b]
      have h1 : j.1 - 1 < r.castSucc.1 + (b - a) := by simp only [Fin.val_castSucc]; omega
      have h2 : j.1 < r.succ.1 + (b - a) := by simp only [Fin.val_succ]; omega
      rw [dif_t h1, dif_t h2]
      have hmin : min r.succ.1 (j.1 + 1) = min r.castSucc.1 (j.1 - 1 + 1) + 1 := by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      let n := min r.castSucc.1 (j.1 - 1 + 1)
      have hsum2 :
          (∑ t : Fin (min r.succ.1 (j.1 + 1)),
            w ⟨r.succ.1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩) =
          w r j +
          (∑ t : Fin n,
            w ⟨r.castSucc.1 - 1 - t.1, by omega⟩ ⟨j.1 - 1 - t.1, by omega⟩) := by
        have hcast :
            (∑ t : Fin (min r.succ.1 (j.1 + 1)),
              w ⟨r.succ.1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩) =
            ∑ t : Fin (n + 1),
              w ⟨r.succ.1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩ :=
          Finset.sum_equiv (finCongr hmin) (fun _ ↦ by simp) (fun t _ ↦ by
            congr 1 <;> (apply Fin.ext; simp [finCongr]))
        rw [hcast, Fin.sum_univ_succ]
        have hhead : w ⟨r.succ.1 - 1 - (0 : Fin (n + 1)).1, by omega⟩
            ⟨j.1 - (0 : Fin (n + 1)).1, by omega⟩ = w r j := by
          congr 1 <;> (apply Fin.ext; simp)
        have htail :
            (∑ t : Fin n, w ⟨r.succ.1 - 1 - t.succ.1, by omega⟩ ⟨j.1 - t.succ.1, by omega⟩) =
            ∑ t : Fin n, w ⟨r.castSucc.1 - 1 - t.1, by omega⟩ ⟨j.1 - 1 - t.1, by omega⟩ :=
          Finset.sum_congr rfl fun t _ ↦ by
            congr 1 <;> (apply Fin.ext; simp; omega)
        rw [hhead, htail]
      rw [hsum2]; abel
    · have hj0 : j.1 = 0 := by omega
      have hlt_b : j.1 < b := by omega
      rw [dif_f h0, dif_t hlt_b, zero_sub]
      have h2 : j.1 < r.succ.1 + (b - a) := by simp only [Fin.val_succ]; omega
      rw [dif_t h2, neg_neg]
      have hmin : min r.succ.1 (j.1 + 1) = 1 := by simp only [Fin.val_succ]; omega
      have hcast :
          (∑ t : Fin (min r.succ.1 (j.1 + 1)),
            w ⟨r.succ.1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩) =
          ∑ t : Fin 1, w ⟨r.succ.1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩ :=
        Finset.sum_equiv (finCongr hmin) (fun _ ↦ ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩)
          (fun t _ ↦ by
            congr 1 <;> (apply Fin.ext; simp only [finCongr_apply, Fin.val_cast]))
      rw [hcast, Fin.sum_univ_one]
      congr 1 <;> (apply Fin.ext; simp)
  · have h0 : 0 < j.1 := by omega
    rw [dif_t h0]
    have h1 : ¬ (j.1 - 1 < r.castSucc.1 + (b - a)) := by simp only [Fin.val_castSucc]; omega
    rw [dif_f h1]
    by_cases hlt_b : j.1 < b
    · rw [dif_t hlt_b]
      have h2 : ¬ (j.1 < r.succ.1 + (b - a)) := by simp only [Fin.val_succ]; omega
      rw [dif_f h2]
      have hlen : b - (j.1 - 1) = (b - j.1) + 1 := by omega
      have hcast :
          (∑ t : Fin (b - (j.1 - 1)),
            w ⟨r.castSucc.1 + t.1, by omega⟩ ⟨(j.1 - 1) + 1 + t.1, by omega⟩) =
          ∑ t : Fin ((b - j.1) + 1),
            w ⟨r.castSucc.1 + t.1, by omega⟩ ⟨(j.1 - 1) + 1 + t.1, by omega⟩ :=
        Finset.sum_equiv (finCongr hlen) (fun _ ↦ by simp) (fun t _ ↦ by
          congr 1 <;> (apply Fin.ext; simp [finCongr]))
      rw [hcast, Fin.sum_univ_succ]
      have hhead : w ⟨r.castSucc.1 + (0 : Fin ((b - j.1) + 1)).1, by omega⟩
          ⟨(j.1 - 1) + 1 + (0 : Fin ((b - j.1) + 1)).1, by omega⟩ = w r j := by
        congr 1 <;> (apply Fin.ext; simp; omega)
      have htail :
          (∑ t : Fin (b - j.1),
            w ⟨r.castSucc.1 + t.succ.1, by omega⟩ ⟨(j.1 - 1) + 1 + t.succ.1, by omega⟩) =
          ∑ t : Fin (b - j.1),
            w ⟨r.succ.1 + t.1, by omega⟩ ⟨j.1 + 1 + t.1, by omega⟩ :=
        Finset.sum_congr rfl fun t _ ↦ by
          congr 1 <;> (apply Fin.ext; simp; omega)
      rw [hhead, htail, add_sub_cancel_right]
    · have hjb : j.1 = b := by omega
      rw [dif_f hlt_b, sub_zero]
      have hlen : b - (j.1 - 1) = 1 := by omega
      have hcast :
          (∑ t : Fin (b - (j.1 - 1)),
            w ⟨r.castSucc.1 + t.1, by omega⟩ ⟨(j.1 - 1) + 1 + t.1, by omega⟩) =
          ∑ t : Fin 1,
            w ⟨r.castSucc.1 + t.1, by omega⟩ ⟨(j.1 - 1) + 1 + t.1, by omega⟩ :=
        Finset.sum_equiv (finCongr hlen) (fun _ ↦ ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩)
          (fun t _ ↦ by
            congr 1 <;> (apply Fin.ext; simp only [finCongr_apply, Fin.val_cast]))
      rw [hcast, Fin.sum_univ_one]
      congr 1 <;> (apply Fin.ext; simp; omega)

lemma diagSurj_split (a b : ℕ) (hab : a ≤ b) (v : Fin (a + 1) → Fin b → V) :
    diagSurjIncl R V a b (diagSurjProj R V a b v) +
      diagSurjSec R V a b hab (diagSurjOp R V a b v) = v := by
  funext r j
  change diagSurjIncl R V a b (diagSurjProj R V a b v) r j +
    diagSurjSec R V a b hab (diagSurjOp R V a b v) r j = v r j
  dsimp only [diagSurjIncl, diagSurjProj, diagSurjSec, diagSurjOp, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hband : j.1 < r.1 + (b - a)
  · rw [dif_t hband]
    by_cases hle : r.1 ≤ j.1
    · rw [dif_t ⟨hle, hband⟩]
      have hmin : min r.1 (j.1 + 1) = r.1 := by omega
      let g : Fin (r.1 + 1) → V := fun k ↦ v ⟨r.1 - k.1, by omega⟩ ⟨j.1 - k.1, by omega⟩
      have hcast :
          (∑ t : Fin (min r.1 (j.1 + 1)),
            ((if h : 0 < j.1 - t.1 then
                v (⟨r.1 - 1 - t.1, by omega⟩ : Fin a).castSucc ⟨j.1 - t.1 - 1, by omega⟩
              else 0) -
             (if h : j.1 - t.1 < b then
                v (⟨r.1 - 1 - t.1, by omega⟩ : Fin a).succ ⟨j.1 - t.1, h⟩
              else 0))) =
          ∑ t : Fin r.1, (g t.succ - g t.castSucc) := by
        refine Finset.sum_equiv (finCongr hmin) (fun _ ↦ by simp) (fun t _ ↦ ?_)
        have hpos : 0 < j.1 - t.1 := by omega
        have hlt : j.1 - t.1 < b := by omega
        rw [dif_t hpos, dif_t hlt]
        dsimp only [g]
        congr 1 <;> (congr 1 <;> (apply Fin.ext; simp [finCongr]; omega))
      rw [hcast, sum_fin_telescope r.1 g]
      have hg0 : g 0 = v r j := by
        dsimp only [g]; congr 1 <;> (apply Fin.ext; simp)
      have hgl : g (Fin.last r.1) = v 0 ⟨j.1 - r.1, by omega⟩ := by
        dsimp only [g]; congr 1 <;> (apply Fin.ext; simp)
      rw [hg0, hgl]; abel
    · rw [dif_f (fun h ↦ hle h.1), zero_add]
      have hmin : min r.1 (j.1 + 1) = j.1 + 1 := by omega
      let g : Fin (j.1 + 2) → V := fun k ↦
        if hk : k.1 ≤ j.1 then v ⟨r.1 - k.1, by omega⟩ ⟨j.1 - k.1, by omega⟩ else 0
      have hcast :
          (∑ t : Fin (min r.1 (j.1 + 1)),
            ((if h : 0 < j.1 - t.1 then
                v (⟨r.1 - 1 - t.1, by omega⟩ : Fin a).castSucc ⟨j.1 - t.1 - 1, by omega⟩
              else 0) -
             (if h : j.1 - t.1 < b then
                v (⟨r.1 - 1 - t.1, by omega⟩ : Fin a).succ ⟨j.1 - t.1, h⟩
              else 0))) =
          ∑ t : Fin (j.1 + 1), (g t.succ - g t.castSucc) := by
        refine Finset.sum_equiv (finCongr hmin) (fun _ ↦ by simp) (fun t _ ↦ ?_)
        have hlt : j.1 - t.1 < b := by omega
        rw [dif_t hlt]
        dsimp only [g]
        have hcast_le : (finCongr hmin t).castSucc.1 ≤ j.1 := by simp [finCongr]; omega
        rw [dif_t hcast_le]
        by_cases hpos : 0 < j.1 - t.1
        · have hsucc_le : (finCongr hmin t).succ.1 ≤ j.1 := by simp [finCongr]; omega
          rw [dif_t hpos, dif_t hsucc_le]
          congr 1 <;> (congr 1 <;> (apply Fin.ext; simp [finCongr]; omega))
        · have hsucc_nle : ¬ ((finCongr hmin t).succ.1 ≤ j.1) := by simp [finCongr]; omega
          rw [dif_f hpos, dif_f hsucc_nle]
          congr 2 <;> (apply Fin.ext; simp [finCongr]; omega)
      rw [hcast, sum_fin_telescope (j.1 + 1) g]
      have hg0 : g 0 = v r j := by
        dsimp only [g]; rw [dif_t (by simp)]
        congr 1 <;> (apply Fin.ext; simp)
      have hgl : g (Fin.last (j.1 + 1)) = 0 := by
        dsimp only [g]; exact dif_f (by simp)
      rw [hg0, hgl, zero_sub, neg_neg]
  · rw [dif_f (fun h ↦ hband h.2), dif_f hband, zero_add]
    let g : Fin ((b - j.1) + 1) → V := fun k ↦
      if hk : j.1 + k.1 < b then v ⟨r.1 + k.1, by omega⟩ ⟨j.1 + k.1, hk⟩ else 0
    have hcast :
        (∑ t : Fin (b - j.1),
          ((if h : 0 < j.1 + 1 + t.1 then
              v (⟨r.1 + t.1, by omega⟩ : Fin a).castSucc ⟨j.1 + 1 + t.1 - 1, by omega⟩
            else 0) -
           (if h : j.1 + 1 + t.1 < b then
              v (⟨r.1 + t.1, by omega⟩ : Fin a).succ ⟨j.1 + 1 + t.1, h⟩
            else 0))) =
        -(∑ t : Fin (b - j.1), (g t.succ - g t.castSucc)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hpos : 0 < j.1 + 1 + t.1 := by omega
      have hlt0 : j.1 + t.castSucc.1 < b := by simp; omega
      rw [dif_t hpos]
      dsimp only [g]
      rw [dif_t hlt0]
      have e1 : v (⟨r.1 + t.1, by omega⟩ : Fin a).castSucc ⟨j.1 + 1 + t.1 - 1, by omega⟩ =
          v ⟨r.1 + t.castSucc.1, by omega⟩ ⟨j.1 + t.castSucc.1, hlt0⟩ := by
        congr 1 <;> (apply Fin.ext; simp)
      by_cases hlt1 : j.1 + 1 + t.1 < b
      · have hlt1' : j.1 + t.succ.1 < b := by simp; omega
        rw [dif_t hlt1, dif_t hlt1']
        have e2 : v (⟨r.1 + t.1, by omega⟩ : Fin a).succ ⟨j.1 + 1 + t.1, hlt1⟩ =
            v ⟨r.1 + t.succ.1, by omega⟩ ⟨j.1 + t.succ.1, hlt1'⟩ := by
          congr 1 <;> (apply Fin.ext; simp; omega)
        rw [e1, e2]; abel
      · have hlt1' : ¬ (j.1 + t.succ.1 < b) := by simp; omega
        rw [dif_f hlt1, dif_f hlt1', e1]; abel
    rw [hcast, sum_fin_telescope (b - j.1) g]
    have hg0 : g 0 = v r j := by
      dsimp only [g]; rw [dif_t (by simp only [Fin.val_zero, add_zero]; exact j.2)]
      congr 1 <;> (apply Fin.ext; simp)
    have hgl : g (Fin.last (b - j.1)) = 0 := by
      dsimp only [g]; exact dif_f (by simp only [Fin.val_last]; omega)
    rw [hg0, hgl, zero_sub, neg_neg]

/-- Universal SDR for `diagSurjOp R V a b` (`a ≤ b`) in degrees `q, q + 1`, retracting onto
`Fin (b - a) → V` in degree `q`. -/
def diagSurjSDR (q : ℤ) (a b : ℕ) (hab : a ≤ b) :
    SDR (SDR.twoTermComplex q (diagSurjOp R V a b))
      (SDR.singleComplex q (Fin (b - a) → V)) :=
  SDR.splitSurjSDR q (diagSurjOp R V a b) (diagSurjSec R V a b hab)
    (diagSurjIncl R V a b) (diagSurjProj R V a b)
    (diagSurjOp_sec R V a b hab) (diagSurjProj_incl R V a b)
    (diagSurjOp_incl R V a b) (diagSurj_split R V a b hab)

end DiagSurj

section DiagInj

variable (R : Type) [CommRing R] (V : Type) [AddCommGroup V] [Module R V]

/-- The anti-diagonal difference operator
`(diagInjOp u) r j = (if 0 < r ∧ j < m then u (r - 1) j else 0) - (if r < k ∧ 0 < j then u r (j - 1) else 0)`. -/
def diagInjOp (k m : ℕ) :
    (Fin k → Fin m → V) →ₗ[R] (Fin (k + 1) → Fin (m + 1) → V) where
  toFun u r j :=
    (if h : 0 < r.1 ∧ j.1 < m then u ⟨r.1 - 1, by omega⟩ ⟨j.1, h.2⟩ else 0) -
    (if h : r.1 < k ∧ 0 < j.1 then u ⟨r.1, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0)
  map_add' u v := by
    funext r j
    change (if h : 0 < r.1 ∧ j.1 < m then u ⟨r.1 - 1, by omega⟩ ⟨j.1, h.2⟩ + v ⟨r.1 - 1, by omega⟩ ⟨j.1, h.2⟩ else 0) -
      (if h : r.1 < k ∧ 0 < j.1 then u ⟨r.1, h.1⟩ ⟨j.1 - 1, by omega⟩ + v ⟨r.1, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0) =
      ((if h : 0 < r.1 ∧ j.1 < m then u ⟨r.1 - 1, by omega⟩ ⟨j.1, h.2⟩ else 0) -
        (if h : r.1 < k ∧ 0 < j.1 then u ⟨r.1, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0)) +
      ((if h : 0 < r.1 ∧ j.1 < m then v ⟨r.1 - 1, by omega⟩ ⟨j.1, h.2⟩ else 0) -
        (if h : r.1 < k ∧ 0 < j.1 then v ⟨r.1, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0))
    by_cases h1 : 0 < r.1 ∧ j.1 < m <;> by_cases h2 : r.1 < k ∧ 0 < j.1
    · rw [dif_t h1, dif_t h2, dif_t h1, dif_t h2, dif_t h1, dif_t h2]; abel
    · rw [dif_t h1, dif_f h2, dif_t h1, dif_f h2, dif_t h1, dif_f h2]; abel
    · rw [dif_f h1, dif_t h2, dif_f h1, dif_t h2, dif_f h1, dif_t h2]; abel
    · rw [dif_f h1, dif_f h2, dif_f h1, dif_f h2, dif_f h1, dif_f h2]; abel
  map_smul' c u := by
    funext r j
    change (if h : 0 < r.1 ∧ j.1 < m then c • u ⟨r.1 - 1, by omega⟩ ⟨j.1, h.2⟩ else 0) -
      (if h : r.1 < k ∧ 0 < j.1 then c • u ⟨r.1, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0) =
      c • ((if h : 0 < r.1 ∧ j.1 < m then u ⟨r.1 - 1, by omega⟩ ⟨j.1, h.2⟩ else 0) -
        (if h : r.1 < k ∧ 0 < j.1 then u ⟨r.1, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0))
    by_cases h1 : 0 < r.1 ∧ j.1 < m <;> by_cases h2 : r.1 < k ∧ 0 < j.1
    · rw [dif_t h1, dif_t h2, dif_t h1, dif_t h2, smul_sub]
    · rw [dif_t h1, dif_f h2, dif_t h1, dif_f h2, sub_zero, sub_zero]
    · rw [dif_f h1, dif_t h2, dif_f h1, dif_t h2, zero_sub, zero_sub, smul_neg]
    · rw [dif_f h1, dif_f h2, dif_f h1, dif_f h2, sub_self, smul_zero]

/-- Cokernel projection summing along anti-diagonals `r + j = d`. -/
def diagInjProj (k m : ℕ) :
    (Fin (k + 1) → Fin (m + 1) → V) →ₗ[R] (Fin (k + m + 1) → V) where
  toFun w d :=
    ∑ r : Fin (k + 1), if h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ m then w r ⟨d.1 - r.1, by omega⟩ else 0
  map_add' u v := by
    funext d
    change (∑ r : Fin (k + 1),
        if h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ m then
          u r ⟨d.1 - r.1, by omega⟩ + v r ⟨d.1 - r.1, by omega⟩
        else 0) =
      (∑ r : Fin (k + 1), if h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ m then u r ⟨d.1 - r.1, by omega⟩ else 0) +
      (∑ r : Fin (k + 1), if h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ m then v r ⟨d.1 - r.1, by omega⟩ else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ m
    · rw [dif_t h, dif_t h, dif_t h]
    · rw [dif_f h, dif_f h, dif_f h, add_zero]
  map_smul' c w := by
    funext d
    change (∑ r : Fin (k + 1),
        if h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ m then c • w r ⟨d.1 - r.1, by omega⟩ else 0) =
      c • (∑ r : Fin (k + 1), if h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ m then w r ⟨d.1 - r.1, by omega⟩ else 0)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ m
    · rw [dif_t h, dif_t h]
    · rw [dif_f h, dif_f h, smul_zero]

/-- Cokernel inclusion placing `c (r + j)` on the top-right rim `r = 0 ∨ j = m`. -/
def diagInjIncl (k m : ℕ) :
    (Fin (k + m + 1) → V) →ₗ[R] (Fin (k + 1) → Fin (m + 1) → V) where
  toFun c r j := if r.1 = 0 ∨ j.1 = m then c ⟨r.1 + j.1, by omega⟩ else 0
  map_add' u v := by
    funext r j
    change (if r.1 = 0 ∨ j.1 = m then u ⟨r.1 + j.1, by omega⟩ + v ⟨r.1 + j.1, by omega⟩ else 0) =
      (if r.1 = 0 ∨ j.1 = m then u ⟨r.1 + j.1, by omega⟩ else 0) +
      (if r.1 = 0 ∨ j.1 = m then v ⟨r.1 + j.1, by omega⟩ else 0)
    by_cases h : r.1 = 0 ∨ j.1 = m
    · rw [if_t h, if_t h, if_t h]
    · rw [if_f h, if_f h, if_f h, add_zero]
  map_smul' s c := by
    funext r j
    change (if r.1 = 0 ∨ j.1 = m then s • c ⟨r.1 + j.1, by omega⟩ else 0) =
      s • (if r.1 = 0 ∨ j.1 = m then c ⟨r.1 + j.1, by omega⟩ else 0)
    by_cases h : r.1 = 0 ∨ j.1 = m
    · rw [if_t h, if_t h]
    · rw [if_f h, if_f h, smul_zero]

/-- Explicit left inverse `ret` to `diagInjOp` via partial anti-diagonal sums. -/
def diagInjRet (k m : ℕ) :
    (Fin (k + 1) → Fin (m + 1) → V) →ₗ[R] (Fin k → Fin m → V) where
  toFun w r j :=
    ∑ t : Fin (min (k - r.1) (j.1 + 1)),
      w ⟨r.1 + 1 + t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩
  map_add' u v := by
    funext r j
    change (∑ t : Fin (min (k - r.1) (j.1 + 1)),
        (u ⟨r.1 + 1 + t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩ +
         v ⟨r.1 + 1 + t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩)) =
      (∑ t : Fin (min (k - r.1) (j.1 + 1)), u ⟨r.1 + 1 + t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩) +
      (∑ t : Fin (min (k - r.1) (j.1 + 1)), v ⟨r.1 + 1 + t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩)
    rw [Finset.sum_add_distrib]
  map_smul' c w := by
    funext r j
    change (∑ t : Fin (min (k - r.1) (j.1 + 1)),
        c • w ⟨r.1 + 1 + t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩) =
      c • (∑ t : Fin (min (k - r.1) (j.1 + 1)), w ⟨r.1 + 1 + t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩)
    rw [Finset.smul_sum]

lemma diagInjProj_incl (k m : ℕ) (c : Fin (k + m + 1) → V) :
    diagInjProj R V k m (diagInjIncl R V k m c) = c := by
  funext d
  dsimp only [diagInjProj, diagInjIncl, LinearMap.coe_mk, AddHom.coe_mk]
  let r0 : Fin (k + 1) := ⟨if d.1 ≤ m then 0 else d.1 - m, by split_ifs <;> omega⟩
  rw [Finset.sum_eq_single r0]
  · have hmem : r0.1 ≤ d.1 ∧ d.1 - r0.1 ≤ m := by dsimp only [r0]; split_ifs <;> omega
    rw [dif_t hmem]
    have hrim : r0.1 = 0 ∨ d.1 - r0.1 = m := by dsimp only [r0]; split_ifs <;> omega
    rw [if_t hrim]
    congr 1; apply Fin.ext; dsimp only [r0]; split_ifs <;> omega
  · intro r _ hne
    by_cases hmem : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ m
    · rw [dif_t hmem]
      have hnot : ¬ (r.1 = 0 ∨ d.1 - r.1 = m) := by
        intro h
        apply hne; apply Fin.ext; dsimp only [r0]
        rcases h with h0 | hm
        · split_ifs <;> omega
        · split_ifs <;> omega
      rw [if_f hnot]
    · rw [dif_f hmem]
  · intro h; exact (h (Finset.mem_univ r0)).elim

lemma diagInjProj_op (k m : ℕ) (u : Fin k → Fin m → V) :
    diagInjProj R V k m (diagInjOp R V k m u) = 0 := by
  funext d
  dsimp only [diagInjProj, diagInjOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  let f : Fin (k + 2) → V := fun r ↦
    if h : 0 < r.1 ∧ r.1 ≤ k ∧ r.1 ≤ d.1 ∧ d.1 - r.1 < m then
      u ⟨r.1 - 1, by omega⟩ ⟨d.1 - r.1, h.2.2.2⟩
    else 0
  have hterm : ∀ r : Fin (k + 1),
      (if h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ m then
        (if h1 : 0 < r.1 ∧ d.1 - r.1 < m then u ⟨r.1 - 1, by omega⟩ ⟨d.1 - r.1, h1.2⟩ else 0) -
        (if h2 : r.1 < k ∧ 0 < d.1 - r.1 then u ⟨r.1, h2.1⟩ ⟨d.1 - r.1 - 1, by omega⟩ else 0)
      else 0) = -(f r.succ - f r.castSucc) := by
    intro r
    dsimp only [f]
    by_cases hmem : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ m
    · rw [dif_t hmem]
      have h1_iff : (0 < r.1 ∧ d.1 - r.1 < m) ↔
          (0 < r.castSucc.1 ∧ r.castSucc.1 ≤ k ∧ r.castSucc.1 ≤ d.1 ∧ d.1 - r.castSucc.1 < m) := by
        simp only [Fin.val_castSucc]; omega
      have h2_iff : (r.1 < k ∧ 0 < d.1 - r.1) ↔
          (0 < r.succ.1 ∧ r.succ.1 ≤ k ∧ r.succ.1 ≤ d.1 ∧ d.1 - r.succ.1 < m) := by
        simp only [Fin.val_succ]; omega
      have e1 : (if h1 : 0 < r.1 ∧ d.1 - r.1 < m then u ⟨r.1 - 1, by omega⟩ ⟨d.1 - r.1, h1.2⟩ else 0) =
          (if h : 0 < r.castSucc.1 ∧ r.castSucc.1 ≤ k ∧ r.castSucc.1 ≤ d.1 ∧ d.1 - r.castSucc.1 < m then
            u ⟨r.castSucc.1 - 1, by omega⟩ ⟨d.1 - r.castSucc.1, h.2.2.2⟩ else 0) := by
        by_cases h1 : 0 < r.1 ∧ d.1 - r.1 < m
        · rw [dif_t h1, dif_t (h1_iff.mp h1)]
          congr 1 <;> (apply Fin.ext; simp)
        · rw [dif_f h1, dif_f (fun h ↦ h1 (h1_iff.mpr h))]
      have e2 : (if h2 : r.1 < k ∧ 0 < d.1 - r.1 then u ⟨r.1, h2.1⟩ ⟨d.1 - r.1 - 1, by omega⟩ else 0) =
          (if h : 0 < r.succ.1 ∧ r.succ.1 ≤ k ∧ r.succ.1 ≤ d.1 ∧ d.1 - r.succ.1 < m then
            u ⟨r.succ.1 - 1, by omega⟩ ⟨d.1 - r.succ.1, h.2.2.2⟩ else 0) := by
        by_cases h2 : r.1 < k ∧ 0 < d.1 - r.1
        · rw [dif_t h2, dif_t (h2_iff.mp h2)]
          congr 1 <;> (apply Fin.ext; simp; omega)
        · rw [dif_f h2, dif_f (fun h ↦ h2 (h2_iff.mpr h))]
      rw [e1, e2]; abel
    · rw [dif_f hmem]
      have hnot1 : ¬ (0 < r.castSucc.1 ∧ r.castSucc.1 ≤ k ∧ r.castSucc.1 ≤ d.1 ∧ d.1 - r.castSucc.1 < m) := by
        simp only [Fin.val_castSucc]; omega
      have hnot2 : ¬ (0 < r.succ.1 ∧ r.succ.1 ≤ k ∧ r.succ.1 ≤ d.1 ∧ d.1 - r.succ.1 < m) := by
        simp only [Fin.val_succ]; omega
      rw [dif_f hnot1, dif_f hnot2]; simp
  calc
    (∑ r : Fin (k + 1), _) = ∑ r : Fin (k + 1), -(f r.succ - f r.castSucc) :=
      Finset.sum_congr rfl fun r _ ↦ hterm r
    _ = -(∑ r : Fin (k + 1), (f r.succ - f r.castSucc)) :=
      Finset.sum_neg_distrib (f := fun r : Fin (k + 1) ↦ f r.succ - f r.castSucc)
    _ = -(f (Fin.last (k + 1)) - f 0) := by rw [sum_fin_telescope]
    _ = 0 := by
      have hf0 : f 0 = 0 := dif_f (by simp)
      have hfl : f (Fin.last (k + 1)) = 0 := dif_f (by simp)
      rw [hf0, hfl, sub_self, neg_zero]

lemma diagInjRet_op (k m : ℕ) (u : Fin k → Fin m → V) :
    diagInjRet R V k m (diagInjOp R V k m u) = u := by
  funext r j
  dsimp only [diagInjRet, diagInjOp, LinearMap.coe_mk, AddHom.coe_mk]
  let L := min (k - r.1) (j.1 + 1)
  let g : Fin (L + 1) → V := fun t ↦
    if ht : t.1 < L then u ⟨r.1 + t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩ else 0
  have hcast :
      (∑ t : Fin L,
        ((if h1 : 0 < r.1 + 1 + t.1 ∧ j.1 - t.1 < m then
            u ⟨r.1 + 1 + t.1 - 1, by omega⟩ ⟨j.1 - t.1, h1.2⟩ else 0) -
         (if h2 : r.1 + 1 + t.1 < k ∧ 0 < j.1 - t.1 then
            u ⟨r.1 + 1 + t.1, h2.1⟩ ⟨j.1 - t.1 - 1, by omega⟩ else 0))) =
      -(∑ t : Fin L, (g t.succ - g t.castSucc)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h1 : 0 < r.1 + 1 + t.1 ∧ j.1 - t.1 < m := by omega
    rw [dif_t h1]
    dsimp only [g]
    have hlt0 : t.castSucc.1 < L := by simp only [Fin.val_castSucc]; exact t.2
    rw [dif_t hlt0]
    have e1 : u ⟨r.1 + 1 + t.1 - 1, by omega⟩ ⟨j.1 - t.1, h1.2⟩ =
        u ⟨r.1 + t.castSucc.1, by omega⟩ ⟨j.1 - t.castSucc.1, by omega⟩ := by
      congr 1 <;> (apply Fin.ext; simp)
    by_cases h2 : r.1 + 1 + t.1 < k ∧ 0 < j.1 - t.1
    · have hlt1 : t.succ.1 < L := by simp only [Fin.val_succ, L]; omega
      rw [dif_t h2, dif_t hlt1]
      have e2 : u ⟨r.1 + 1 + t.1, h2.1⟩ ⟨j.1 - t.1 - 1, by omega⟩ =
          u ⟨r.1 + t.succ.1, by omega⟩ ⟨j.1 - t.succ.1, by omega⟩ := by
        congr 1 <;> (apply Fin.ext; simp; omega)
      rw [e1, e2]; abel
    · have hlt1 : ¬ (t.succ.1 < L) := by simp only [Fin.val_succ, L]; omega
      rw [dif_f h2, dif_f hlt1, e1]; abel
  rw [hcast, sum_fin_telescope L g]
  have hLpos : (0 : Fin (L + 1)).1 < L := by dsimp only [L]; simp; omega
  have hg0 : g 0 = u r j := by
    dsimp only [g]; rw [dif_t hLpos]; congr 1 <;> (apply Fin.ext; simp)
  have hgl : g (Fin.last L) = 0 := by
    dsimp only [g]; exact dif_f (by simp)
  rw [hg0, hgl, zero_sub, neg_neg]

lemma diagInj_split (k m : ℕ) (w : Fin (k + 1) → Fin (m + 1) → V) :
    diagInjIncl R V k m (diagInjProj R V k m w) +
      diagInjOp R V k m (diagInjRet R V k m w) = w := by
  funext r j
  change diagInjIncl R V k m (diagInjProj R V k m w) r j +
    diagInjOp R V k m (diagInjRet R V k m w) r j = w r j
  dsimp only [diagInjIncl, diagInjProj, diagInjOp, diagInjRet, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hrim : r.1 = 0 ∨ j.1 = m
  · rw [if_t hrim]
    have h1 : ¬ (0 < r.1 ∧ j.1 < m) := by omega
    rw [dif_f h1, zero_sub]
    let d := r.1 + j.1
    have hsum_all :
        (∑ r' : Fin (k + 1), if h : r'.1 ≤ d ∧ d - r'.1 ≤ m then w r' ⟨d - r'.1, by omega⟩ else 0) =
        w r j +
        (if h2 : r.1 < k ∧ 0 < j.1 then
          ∑ t : Fin (min (k - r.1) ((j.1 - 1) + 1)),
            w ⟨r.1 + 1 + t.1, by omega⟩ ⟨j.1 - 1 - t.1, by omega⟩
        else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have hself : (if h : r.1 ≤ d ∧ d - r.1 ≤ m then w r ⟨d - r.1, by omega⟩ else 0) = w r j := by
        rw [dif_t (by dsimp only [d]; omega)]
        congr 1; apply Fin.ext; dsimp only [d]; omega
      rw [hself]
      congr 1
      by_cases h2 : r.1 < k ∧ 0 < j.1
      · rw [dif_t h2]
        let L := min (k - r.1) ((j.1 - 1) + 1)
        let f : Fin L → Fin (k + 1) := fun t ↦ ⟨r.1 + 1 + t.1, by omega⟩
        have hfinj : Function.Injective f := fun t₁ t₂ h ↦
          Fin.ext (by have := congrArg Fin.val h; dsimp only [f] at this; omega)
        have hsub : Finset.univ.image f ⊆ Finset.univ.erase r := by
          intro r' hr'
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr'
          exact Finset.mem_erase.mpr
            ⟨by intro h; have := congrArg Fin.val h; dsimp only [f] at this; omega, Finset.mem_univ _⟩
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun a _ b _ h ↦ hfinj h)]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hcond : (f t).1 ≤ d ∧ d - (f t).1 ≤ m := by dsimp only [f, d, L]; omega
          rw [dif_t hcond]
          congr 1; apply Fin.ext; dsimp only [f, d]; omega
        · intro r' hr' hnot
          have hne : r' ≠ r := (Finset.mem_erase.mp hr').1
          have hcond : ¬ (r'.1 ≤ d ∧ d - r'.1 ≤ m) := by
            intro h
            have hlt : r.1 < r'.1 := by
              have hne' : r'.1 ≠ r.1 := fun heq ↦ hne (Fin.ext heq)
              dsimp only [d] at h; omega
            have ht : r'.1 - r.1 - 1 < L := by dsimp only [L, d] at *; omega
            apply hnot
            exact Finset.mem_image.mpr ⟨⟨r'.1 - r.1 - 1, ht⟩, Finset.mem_univ _,
              Fin.ext (by dsimp only [f]; omega)⟩
          rw [dif_f hcond]
      · rw [dif_f h2]
        refine Finset.sum_eq_zero fun r' hr' ↦ ?_
        have hne : r' ≠ r := (Finset.mem_erase.mp hr').1
        have hnot : ¬ (r'.1 ≤ d ∧ d - r'.1 ≤ m) := by
          have hne' : r'.1 ≠ r.1 := fun h ↦ hne (Fin.ext h)
          dsimp only [d]; omega
        rw [dif_f hnot]
    rw [hsum_all]; abel
  · rw [if_f hrim, zero_add]
    have h1 : 0 < r.1 ∧ j.1 < m := by omega
    rw [dif_t h1]
    by_cases h2 : r.1 < k ∧ 0 < j.1
    · rw [dif_t h2]
      have hlen : min (k - (r.1 - 1)) (j.1 + 1) = min (k - r.1) ((j.1 - 1) + 1) + 1 := by omega
      let L2 := min (k - r.1) ((j.1 - 1) + 1)
      have hcast :
          (∑ t : Fin (min (k - (r.1 - 1)) (j.1 + 1)),
            w ⟨(r.1 - 1) + 1 + t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩) =
          ∑ t : Fin (L2 + 1),
            w ⟨(r.1 - 1) + 1 + t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩ :=
        Finset.sum_equiv (finCongr hlen) (fun _ ↦ by simp) (fun t _ ↦ by
          congr 1 <;> (apply Fin.ext; simp [finCongr]))
      rw [hcast, Fin.sum_univ_succ]
      have hhead : w ⟨(r.1 - 1) + 1 + (0 : Fin (L2 + 1)).1, by omega⟩
          ⟨j.1 - (0 : Fin (L2 + 1)).1, by omega⟩ = w r j := by
        congr 1 <;> (apply Fin.ext; simp; omega)
      have htail :
          (∑ t : Fin L2,
            w ⟨(r.1 - 1) + 1 + t.succ.1, by omega⟩ ⟨j.1 - t.succ.1, by omega⟩) =
          ∑ t : Fin L2,
            w ⟨r.1 + 1 + t.1, by omega⟩ ⟨j.1 - 1 - t.1, by omega⟩ :=
        Finset.sum_congr rfl fun t _ ↦ by
          congr 1 <;> (apply Fin.ext; simp; omega)
      rw [hhead, htail, add_sub_cancel_right]
    · rw [dif_f h2, sub_zero]
      have hlen : min (k - (r.1 - 1)) (j.1 + 1) = 1 := by omega
      have hcast :
          (∑ t : Fin (min (k - (r.1 - 1)) (j.1 + 1)),
            w ⟨(r.1 - 1) + 1 + t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩) =
          ∑ t : Fin 1,
            w ⟨(r.1 - 1) + 1 + t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩ :=
        Finset.sum_equiv (finCongr hlen) (fun _ ↦ ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩)
          (fun t _ ↦ by
            congr 1 <;> (apply Fin.ext; simp only [finCongr_apply, Fin.val_cast]))
      rw [hcast, Fin.sum_univ_one]
      congr 1 <;> (apply Fin.ext; simp; omega)

/-- Universal SDR for `diagInjOp R V k m` in degrees `q, q + 1`, retracting onto
`Fin (k + m + 1) → V` in degree `q + 1`. -/
def diagInjSDR (q : ℤ) (k m : ℕ) :
    SDR (SDR.twoTermComplex q (diagInjOp R V k m))
      (SDR.singleComplex (q + 1) (Fin (k + m + 1) → V)) :=
  SDR.splitInjSDR q (diagInjOp R V k m) (diagInjRet R V k m)
    (diagInjIncl R V k m) (diagInjProj R V k m)
    (diagInjRet_op R V k m) (diagInjProj_incl R V k m)
    (diagInjProj_op R V k m) (diagInj_split R V k m)

end DiagInj

end IntegralARC.ProjectiveLine
