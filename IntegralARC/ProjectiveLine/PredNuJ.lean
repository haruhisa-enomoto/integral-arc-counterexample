/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredNuMap
public import IntegralARC.ProjectiveLine.PredIota

/-! # Compatibility homotopies of `j : R̃(-1) → R` with `h` and `ι`

Uses `drinRowContract` (`PredNuMap.lean`) to prove that `j = (j₁, j₀, jY, jX) : R̃(-1) → R`
is homotopically compatible with `h̃` and `ι̃`:
1. `tri2_0Diff`: generic `Tri2_0` homotopy builder comparing `φ * j₁` against a cocycle `α : T → R₁`.
2. `hDiff1` (`hDiff1X`, `hDiff1Y`, `hDiff1R`): on `P(1)₁ = {p1r, p1x, p1y}`, compares
   `predH1 * j₁` against `(ah0, ah1 * xR, ah1 * yR)`.
3. `eH0` and `hDiff0` (`hDiff0`, `hDiff0Y`, `hDiff0X`): on `P₁`, compares `eH0 * j₀` against `ah1`
   and gives the matching 2-homotopies for `jY` and `jX` via `Tri2_1`.
4. `iotaDiff1`: on `P(1)₀`, compares `predIota01 .p0 * j₁` against `aiota1`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

/-! ## Section 1: Generic `Tri2_0` difference contraction -/

section Tri2_0Diff

variable (R : Type) [CommRing R]

private lemma np_0_j : ((Int.negOnePow 0 : ℤˣ) : ℤ) = 1 := rfl
private lemma np_1_j : ((Int.negOnePow 1 : ℤˣ) : ℤ) = -1 := rfl
private lemma np_m1_j : ((Int.negOnePow (-1) : ℤˣ) : ℤ) = -1 := rfl

private lemma fin12_val_j :
    (0 : Fin 12).1 = 0 ∧ (1 : Fin 12).1 = 1 ∧ (2 : Fin 12).1 = 2 ∧ (3 : Fin 12).1 = 3 ∧
    (4 : Fin 12).1 = 4 ∧ (5 : Fin 12).1 = 5 ∧ (6 : Fin 12).1 = 6 ∧ (7 : Fin 12).1 = 7 ∧
    (8 : Fin 12).1 = 8 ∧ (9 : Fin 12).1 = 9 ∧ (10 : Fin 12).1 = 10 ∧ (11 : Fin 12).1 = 11 := by
  decide

private lemma fin17_val_j :
    (0 : Fin 17).1 = 0 ∧ (1 : Fin 17).1 = 1 ∧ (2 : Fin 17).1 = 2 ∧ (3 : Fin 17).1 = 3 ∧
    (4 : Fin 17).1 = 4 ∧ (5 : Fin 17).1 = 5 ∧ (6 : Fin 17).1 = 6 ∧ (7 : Fin 17).1 = 7 ∧
    (8 : Fin 17).1 = 8 ∧ (9 : Fin 17).1 = 9 ∧ (10 : Fin 17).1 = 10 ∧ (11 : Fin 17).1 = 11 ∧
    (12 : Fin 17).1 = 12 ∧ (13 : Fin 17).1 = 13 ∧ (14 : Fin 17).1 = 14 ∧ (15 : Fin 17).1 = 15 ∧
    (16 : Fin 17).1 = 16 := by
  decide

private lemma vspec_sum_j {ι : Type} [Fintype ι] {l r : Fin 8} {d : ℤ} {f : ι → (vAlg R).A}
    (hf : ∀ i, VSpec R l r d (f i)) : VSpec R l r d (∑ i, f i) :=
  ⟨by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hf i).left,
   by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (hf i).right,
   Submodule.sum_mem _ fun i _ ↦ (hf i).mem⟩

private lemma p1VV_7_mid (c : Fin 12) (h1 : 1 ≤ c.1) (h2 : c.1 ≤ 10) : p1VV R (.inl 7) c = 4 := by
  change (if c.1 = 0 then 3 else if c.1 = 11 then 6 else 4) = 4
  simp [show c.1 ≠ 0 by omega, show c.1 ≠ 11 by omega]

private lemma p1VDeg_7_mid (c : Fin 12) (h1 : 1 ≤ c.1) (h2 : c.1 ≤ 10) :
    p1VDeg R (.inl 7) c = 0 := by
  change (if c.1 = 0 then 1 else if c.1 = 11 then -1 else 0) = 0
  simp [show c.1 ≠ 0 by omega, show c.1 ≠ 11 by omega]

/-- Sum over `R0Idx` of `φ i r * predJ1Row R r a`, shifted by `-(α, e, 0)`. -/
def tri2_0DiffCocycle {ι : Type} (φ : ι → R0Idx → (vAlg R).A)
    (α : ι → (vAlg R).A) (e : ι → Fin 12 → (vAlg R).A) (i : ι) (a : Fin 12) : (vAlg R).A :=
  (∑ r : R0Idx, φ i r * predJ1Row R r a) -
    (if a.1 = 0 then α i else if a.1 = 11 then 0 else e i a)

/-- Explicit `Tri2_0` homotopy rows `y i b` satisfying `d_T(y) = z + y * δ_7` (negated
`drinRowContract`). -/
def tri2_0DiffRow {ι : Type} (φ : ι → R0Idx → (vAlg R).A)
    (α : ι → (vAlg R).A) (e : ι → Fin 12 → (vAlg R).A) (i : ι) (b : Fin 12) : (vAlg R).A :=
  -drinRowContract R (.inl 7) (tri2_0DiffCocycle R φ α e) i b

lemma tri2_0DiffCocycle_spec {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data (vAlg R) ι} {l : ι → Fin 8}
    {φ : ι → R0Idx → (vAlg R).A} {α : ι → (vAlg R).A} {e : ι → Fin 12 → (vAlg R).A}
    (hφ : ∀ i r, VSpec R (l i) r.1.base (r.1.deg - T.deg i) (φ i r))
    (hα : ∀ i, VSpec R (l i) 3 (-T.deg i) (α i))
    (he : ∀ i c, 1 ≤ c.1 → c.1 ≤ 10 → VSpec R (l i) 4 (-1 - T.deg i) (e i c))
    (i : ι) (a : Fin 12) :
    VSpec R (l i) (p1VV R (.inl 7) a) (-1 + p1VDeg R (.inl 7) a - T.deg i)
      (tri2_0DiffCocycle R φ α e i a) := by
  refine (vspec_sum_j R fun r ↦ ((hφ i r).mul (predJ1Row_spec R r a)).cast_deg (by ring)).sub ?_
  by_cases ha0 : a.1 = 0
  · have : a = 0 := Fin.ext ha0; subst this; exact (hα i).cast_deg (by change -T.deg i = -1 + 1 - T.deg i; omega)
  · by_cases ha11 : a.1 = 11
    · have : a = 11 := Fin.ext ha11; subst this; exact VSpec.zero
    · have hm : 1 ≤ a.1 ∧ a.1 ≤ 10 := by omega
      simp only [ha0, ha11, ↓reduceIte]
      rw [p1VV_7_mid R a hm.1 hm.2, p1VDeg_7_mid R a hm.1 hm.2]
      exact (he i a hm.1 hm.2).cast_deg (by ring)

lemma tri2_0DiffRow_spec {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data (vAlg R) ι} {l : ι → Fin 8}
    {φ : ι → R0Idx → (vAlg R).A} {α : ι → (vAlg R).A} {e : ι → Fin 12 → (vAlg R).A}
    (hφ : ∀ i r, VSpec R (l i) r.1.base (r.1.deg - T.deg i) (φ i r))
    (hα : ∀ i, VSpec R (l i) 3 (-T.deg i) (α i))
    (he : ∀ i c, 1 ≤ c.1 → c.1 ≤ 10 → VSpec R (l i) 4 (-1 - T.deg i) (e i c))
    (i : ι) (b : Fin 12) :
    VSpec R (l i) (p1VV R (.inl 7) b) (-2 + p1VDeg R (.inl 7) b - T.deg i)
      (tri2_0DiffRow R φ α e i b) :=
  ((drinRowContract_spec (T := T) (k := .inl 7) (q := -1) (tri2_0DiffCocycle_spec R hφ hα he) i b).neg).cast_deg
    (by ring)

lemma tri2_0DiffCocycle_d (D : PredData R) {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data (vAlg R) ι} {l : ι → Fin 8}
    {φ : ι → R0Idx → (vAlg R).A} {α : ι → (vAlg R).A} {e : ι → Fin 12 → (vAlg R).A}
    (hφ : ∀ i r, VSpec R (l i) r.1.base (r.1.deg - T.deg i) (φ i r))
    (hφ_d : ∀ i r, (∑ j : ι, T.δ i j * φ j r) + ((T.deg i).negOnePow : ℤ) • (vAlg R).d (φ i r) =
      ∑ s : R0Idx, φ i s * p1PredDelta R D s.1 r.1)
    (hα_d : ∀ i, (∑ j : ι, T.δ i j * α j) + ((T.deg i).negOnePow : ℤ) • (vAlg R).d (α i) = 0)
    (he_d : ∀ i c, 1 ≤ c.1 → c.1 ≤ 10 →
      (∑ j : ι, T.δ i j * e j c) + ((T.deg i).negOnePow : ℤ) • (vAlg R).d (e i c) =
        (∑ r : R0Idx, φ i r * predJ1Cocycle R r c) - α i * p1V R (tri2_0In R c.1))
    (h11 : ∀ i, φ i ⟨.r0q 1, rfl⟩ = α i * p1V R (ar2 R) +
      ∑ c : Fin 12, if 1 ≤ c.1 ∧ c.1 ≤ 10 then e i c * p1V R (tri2_0Out R c.1) else 0)
    (i : ι) (c : Fin 12) :
    (∑ j : ι, T.δ i j * tri2_0DiffCocycle R φ α e j c) +
      ((T.deg i).negOnePow : ℤ) • (vAlg R).d (tri2_0DiffCocycle R φ α e i c) =
      ((-1 : ℤ).negOnePow : ℤ) • ∑ a : Fin 12, tri2_0DiffCocycle R φ α e i a *
        p1VDrinDelta R (.inl 7) a c := by
  let ψ : ι → Fin 12 → (vAlg R).A := fun u a ↦ ∑ r : R0Idx, φ u r * predJ1Row R r a
  have hdψ : (∑ j : ι, T.δ i j * ψ j c) + ((T.deg i).negOnePow : ℤ) • (vAlg R).d (ψ i c) =
      ∑ r : R0Idx, φ i r * ((∑ s : R0Idx, p1PredDelta R D r.1 s.1 * predJ1Row R s c) +
        ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (predJ1Row R r c)) := by
    have h1 : ∑ j : ι, T.δ i j * ψ j c = ∑ r : R0Idx, (∑ j : ι, T.δ i j * φ j r) * predJ1Row R r c := by
      simp only [ψ, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
    have h2 : ((T.deg i).negOnePow : ℤ) • (vAlg R).d (ψ i c) =
        ∑ r : R0Idx, ((((T.deg i).negOnePow : ℤ) • (vAlg R).d (φ i r)) * predJ1Row R r c +
          φ i r * (((r.1.deg).negOnePow : ℤ) • (vAlg R).d (predJ1Row R r c))) := by
      dsimp only [ψ]; rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [DGA.leibniz_left (vAlg R) (hφ i r).mem (predJ1Row R r c), smul_add, ← smul_mul_assoc,
        smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
        show T.deg i + (r.1.deg - T.deg i) = r.1.deg by ring, ← mul_smul_comm]
    rw [h1, h2, ← Finset.sum_add_distrib]
    simp_rw [← add_assoc, ← add_mul, hφ_d i, Finset.sum_mul, mul_assoc, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp_rw [← Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_add]
  have hsub : ∀ {G : Type} [AddCommGroup G] (a b x y : G), (a - b) + (x - y) = (a + x) - (b + y) :=
    fun _ _ _ _ ↦ by abel
  let β : ι → Fin 12 → (vAlg R).A := fun u a ↦ if a.1 = 0 then α u else if a.1 = 11 then 0 else e u a
  have hsplit : (∑ j : ι, T.δ i j * tri2_0DiffCocycle R φ α e j c) +
      ((T.deg i).negOnePow : ℤ) • (vAlg R).d (tri2_0DiffCocycle R φ α e i c) =
      ((∑ j : ι, T.δ i j * ψ j c) + ((T.deg i).negOnePow : ℤ) • (vAlg R).d (ψ i c)) -
      ((∑ j : ι, T.δ i j * β j c) + ((T.deg i).negOnePow : ℤ) • (vAlg R).d (β i c)) := by
    change (∑ j, T.δ i j * (ψ j c - β j c)) + ((T.deg i).negOnePow : ℤ) • (vAlg R).d (ψ i c - β i c) = _
    simp only [mul_sub, Finset.sum_sub_distrib, map_sub, smul_sub]; exact hsub _ _ _ _
  have hR : ((-1 : ℤ).negOnePow : ℤ) • ∑ a : Fin 12, tri2_0DiffCocycle R φ α e i a *
      p1VDrinDelta R (.inl 7) a c =
      (∑ a : Fin 12, β i a * p1V R (tri2_0Del R a c)) - ∑ a : Fin 12, ψ i a * p1V R (tri2_0Del R a c) := by
    rw [np_m1_j, neg_one_zsmul]
    change -(∑ a : Fin 12, (ψ i a - β i a) * p1V R (tri2_0Del R a c)) = _
    simp only [sub_mul, Finset.sum_sub_distrib, neg_sub]
  rw [hsplit, hdψ, hR]
  by_cases hc0 : c.1 = 0
  · have hc : c = 0 := Fin.ext hc0; subst hc
    have hψ0 : ∀ r : R0Idx, (∑ s : R0Idx, p1PredDelta R D r.1 s.1 * predJ1Row R s 0) +
        ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (predJ1Row R r 0) = 0 := predJ1_d R D
    have hd0 : ∀ a : Fin 12, p1V R (tri2_0Del R a 0) = 0 := fun a ↦ by
      rw [show tri2_0Del R a 0 = 0 by
        change (if a.1 = 0 ∧ 0 = 11 then _ else if a.1 = 0 then tri2_0In R 0 else if 0 = 11 then _ else 0) = 0
        simp [tri2_0In], p1V_zero]
    simp only [hψ0, mul_zero, Finset.sum_const_zero, zero_sub, β, Fin.val_zero, ↓reduceIte,
      hα_d i, neg_zero, hd0, sub_self]
  · by_cases hc11 : c.1 = 11
    · have hc : c = 11 := Fin.ext hc11; subst hc
      simp_rw [predJ1_kQ_d R D, mul_sub]
      simp only [Finset.sum_sub_distrib, β, fin12_val_j, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte,
        mul_zero, Finset.sum_const_zero, vd_zero, smul_zero, add_zero, sub_zero]
      have hx11 : ∑ r : R0Idx, φ i r * predJ1Cocycle R r 11 = φ i ⟨.r0q 1, rfl⟩ := by
        rw [sum_r0Idx_single ⟨.r0q 1, rfl⟩]
        · exact (hφ i ⟨.r0q 1, rfl⟩).right
        · rintro ⟨r, hr⟩ hne
          have : predJ1Cocycle R ⟨r, hr⟩ 11 = 0 := by
            cases r with
            | r0q k => fin_cases k <;> first | exact absurd rfl hne | rfl
            | r0a k | r0b k | r0qr k => fin_cases k <;> rfl
            | r0c k => fin_cases k <;> rfl
            | _ => rfl
          rw [this, mul_zero]
      have hψsum : ∑ a : Fin 12, ψ i a * p1V R (tri2_0Del R a 11) =
          (∑ r : R0Idx, φ i r * predJ1 R r * p1V R (ar2 R)) +
          ∑ r : R0Idx, ∑ a : Fin 12, φ i r * (predJ1Row R r a *
            (if 1 ≤ a.1 ∧ a.1 ≤ 10 then p1V R (tri2_0Out R a.1) else 0)) := by
        rw [Fin.sum_univ_succ]
        congr 1
        · change (∑ r : R0Idx, φ i r * predJ1 R r) * p1V R (ar2 R) = _; exact Finset.sum_mul ..
        · rw [Finset.sum_comm, show (∑ a : Fin 12, ∑ r : R0Idx, φ i r * (predJ1Row R r a *
              if 1 ≤ a.1 ∧ a.1 ≤ 10 then p1V R (tri2_0Out R a.1) else 0)) =
            (∑ r : R0Idx, φ i r * (predJ1Row R r 0 * if 1 ≤ (0 : Fin 12).1 ∧ (0 : Fin 12).1 ≤ 10 then p1V R (tri2_0Out R 0) else 0)) +
            ∑ a : Fin 11, ∑ r : R0Idx, φ i r * (predJ1Row R r a.succ *
              if 1 ≤ a.succ.1 ∧ a.succ.1 ≤ 10 then p1V R (tri2_0Out R a.succ.1) else 0) from Fin.sum_univ_succ _]
          simp only [Fin.isValue, Fin.val_zero, Nat.reduceLeDiff, false_and, ↓reduceIte, mul_zero,
            Finset.sum_const_zero, zero_add]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only [ψ]; simp_rw [← mul_assoc, ← Finset.sum_mul]
          refine congrArg ((∑ x : R0Idx, φ i x * predJ1Row R x a.succ) * ·) ?_
          have halt := a.isLt
          by_cases ha : a.succ.1 = 11
          · have : tri2_0Del R a.succ 11 = 0 := by
              unfold tri2_0Del p1TestTri2_0 mkP1Test
              simp only [ha, fin12_val_j, Nat.reduceEqDiff, false_and, ↓reduceIte, tri2_0Out]
            rw [this, p1V_zero, ite_eq_right (by omega)]
          · have hm : 1 ≤ a.succ.1 ∧ a.succ.1 ≤ 10 := by simp only [Fin.val_succ] at ha ⊢; omega
            have ha0 : a.succ.1 ≠ 0 := by simp only [Fin.val_succ]; omega
            rw [ite_eq_left hm]
            exact congrArg (p1V R) (by
              unfold tri2_0Del p1TestTri2_0 mkP1Test
              simp only [ha0, fin12_val_j, false_and, ↓reduceIte])
      have hβsum : ∑ a : Fin 12, β i a * p1V R (tri2_0Del R a 11) =
          α i * p1V R (ar2 R) +
          ∑ a : Fin 12, if 1 ≤ a.1 ∧ a.1 ≤ 10 then e i a * p1V R (tri2_0Out R a.1) else 0 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun a : Fin 12 ↦ if 1 ≤ a.1 ∧ a.1 ≤ 10 then e i a * p1V R (tri2_0Out R a.1) else 0),
          ite_eq_right (by decide), zero_add]
        refine congrArg (α i * p1V R (ar2 R) + ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
        have halt := a.isLt
        have ha0 : a.succ.1 ≠ 0 := by simp only [Fin.val_succ]; omega
        by_cases ha11 : a.succ.1 = 11
        · simp only [β, ha0, ha11, Nat.reduceEqDiff, Nat.reduceLeDiff, and_false, ↓reduceIte, zero_mul]
        · have hm : 1 ≤ a.succ.1 ∧ a.succ.1 ≤ 10 := by simp only [Fin.val_succ] at ha11 ⊢; omega
          simp only [β, ha0, ha11, hm, and_self, ↓reduceIte]
          exact congrArg (fun x ↦ e i a.succ * p1V R x) (by
            unfold tri2_0Del p1TestTri2_0 mkP1Test
            simp only [ha0, fin12_val_j, false_and, ↓reduceIte])
      rw [hx11, h11 i, hβsum, hψsum]
      simp_rw [Finset.mul_sum, mul_assoc]
      rw [sub_sub]
    · have hm : 1 ≤ c.1 ∧ c.1 ≤ 10 := by omega
      simp_rw [predJ1_k1_d R D _ c hm.1 hm.2, mul_sub]
      simp only [Finset.sum_sub_distrib, β, hc0, hc11, ↓reduceIte, he_d i c hm.1 hm.2]
      have hdel : ∀ (g : Fin 12 → (vAlg R).A),
          ∑ a : Fin 12, g a * p1V R (tri2_0Del R a c) = g 0 * p1V R (tri2_0In R c.1) := fun g ↦ by
        rw [Finset.sum_eq_single 0 (fun a _ ha ↦ by
          have ha0 : a.1 ≠ 0 := fun h' ↦ ha (Fin.ext h')
          rw [show tri2_0Del R a c = 0 by
            change (if a.1 = 0 ∧ c.1 = 11 then _ else if a.1 = 0 then _ else if c.1 = 11 then _ else 0) = 0
            simp [ha0, hc11], p1V_zero, mul_zero]) (by simp)]
        congr 2; change (if 0 = 0 ∧ c.1 = 11 then _ else if 0 = 0 then tri2_0In R c.1 else _) = _
        simp [hc11]
      rw [hdel, hdel]
      change _ - (∑ r : R0Idx, φ i r * (predJ1 R r * p1V R (tri2_0In R c.1))) - _ =
        α i * p1V R (tri2_0In R c.1) - (∑ r : R0Idx, φ i r * predJ1 R r) * p1V R (tri2_0In R c.1)
      simp_rw [Finset.sum_mul, mul_assoc]
      exact (fun {G : Type} [AddCommGroup G] (u v w : G) ↦ (by abel : u - v - (u - w) = w - v)) _ _ _

lemma tri2_0DiffRow_d (D : PredData R) {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data (vAlg R) ι} {l : ι → Fin 8}
    {φ : ι → R0Idx → (vAlg R).A} {α : ι → (vAlg R).A} {e : ι → Fin 12 → (vAlg R).A}
    (hφ : ∀ i r, VSpec R (l i) r.1.base (r.1.deg - T.deg i) (φ i r))
    (hα : ∀ i, VSpec R (l i) 3 (-T.deg i) (α i))
    (he : ∀ i c, 1 ≤ c.1 → c.1 ≤ 10 → VSpec R (l i) 4 (-1 - T.deg i) (e i c))
    (hφ_d : ∀ i r, (∑ j : ι, T.δ i j * φ j r) + ((T.deg i).negOnePow : ℤ) • (vAlg R).d (φ i r) =
      ∑ s : R0Idx, φ i s * p1PredDelta R D s.1 r.1)
    (hα_d : ∀ i, (∑ j : ι, T.δ i j * α j) + ((T.deg i).negOnePow : ℤ) • (vAlg R).d (α i) = 0)
    (he_d : ∀ i c, 1 ≤ c.1 → c.1 ≤ 10 →
      (∑ j : ι, T.δ i j * e j c) + ((T.deg i).negOnePow : ℤ) • (vAlg R).d (e i c) =
        (∑ r : R0Idx, φ i r * predJ1Cocycle R r c) - α i * p1V R (tri2_0In R c.1))
    (h11 : ∀ i, φ i ⟨.r0q 1, rfl⟩ = α i * p1V R (ar2 R) +
      ∑ c : Fin 12, if 1 ≤ c.1 ∧ c.1 ≤ 10 then e i c * p1V R (tri2_0Out R c.1) else 0)
    (i : ι) (b : Fin 12) :
    (∑ j : ι, T.δ i j * tri2_0DiffRow R φ α e j b) +
      ((T.deg i).negOnePow : ℤ) • (vAlg R).d (tri2_0DiffRow R φ α e i b) =
      tri2_0DiffCocycle R φ α e i b +
        ∑ c : Fin 12, tri2_0DiffRow R φ α e i c * p1V R (tri2_0Del R c b) := by
  have h := drinRowContract_eq (T := T) (k := .inl 7) (q := -1)
    (tri2_0DiffCocycle_spec R hφ hα he)
    (tri2_0DiffCocycle_d R D hφ hφ_d hα_d he_d h11) i b
  rw [np_m1_j, neg_one_zsmul] at h
  dsimp only [tri2_0DiffRow]
  simp only [mul_neg, Finset.sum_neg_distrib, vd_neg, smul_neg, neg_mul]
  have hfin : ∀ {G : Type} [AddCommGroup G] {x s d1 d2 : G},
      x = s + -(d1 + d2) → -d1 + -d2 = x + -s := fun h' ↦ by rw [h']; abel
  exact hfin h

end Tri2_0Diff

/-! ## Section 2: `h̃₁` compatibility on `P(1)₁ = {p1r, p1x, p1y}` -/

section HDiff1

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)

/-- The 3 generators of `P(1)₁`. -/
abbrev P1Gen := { p : PredIdx // p.vert = 1 }

/-- `TwistCol.Data` for `P(1)₁` (`p1r` deg 1 base 0, `p1x, p1y` deg 0 base 1). -/
def predP1Data : Data (vAlg R) P1Gen :=
  subBy (p1PredData R D) (fun p ↦ p.vert = 1)
    (fun p q hp hq ↦ p1PredDelta_vert R D p q (fun h ↦ hq (h.trans hp)))

private lemma p1Delta_eq (p q : P1Gen) :
    (predP1Data R D).δ p q = p1PredDelta R D p.1 q.1 := rfl

private lemma p1Gen_phi_d (p : P1Gen) (r : R0Idx) :
    (∑ q : P1Gen, (predP1Data R D).δ p q * pVal R (predH1 R D H) q.1 r.1) +
      (((predP1Data R D).deg p).negOnePow : ℤ) • (vAlg R).d (pVal R (predH1 R D H) p.1 r.1) =
      ∑ s : R0Idx, pVal R (predH1 R D H) p.1 s.1 * p1PredDelta R D s.1 r.1 := by
  have h := congrArg (fun M ↦ pVal R M p.1 r.1) (pD_predH1 R D H)
  change TwistEnd.val (p1PredData R D) (TwistEnd.dLin (p1PredData R D) (predH1 R D H)) p.1 r.1 = 0 at h
  rw [TwistEnd.val_dLin_homog (p1PredData R D) (predH1_mem R D H) p.1 r.1, np_0_j, one_zsmul] at h
  have hL : ∑ q : P1Gen, p1PredDelta R D p.1 q.1 * pVal R (predH1 R D H) q.1 r.1 =
      ∑ q : PredIdx, p1PredDelta R D p.1 q * pVal R (predH1 R D H) q r.1 :=
    (sum_subtype_of_zero (fun q : PredIdx ↦ q.vert = 1)
      (fun q ↦ p1PredDelta R D p.1 q * pVal R (predH1 R D H) q r.1) fun q hq ↦ by
        rw [p1PredDelta_vert R D p.1 q (p.2.symm ▸ Ne.symm hq), zero_mul]).symm
  have hR : ∑ s : R0Idx, pVal R (predH1 R D H) p.1 s.1 * p1PredDelta R D s.1 r.1 =
      ∑ s : PredIdx, pVal R (predH1 R D H) p.1 s * p1PredDelta R D s r.1 :=
    (sum_subtype_of_zero (fun s : PredIdx ↦ s.vert = 2)
      (fun s ↦ pVal R (predH1 R D H) p.1 s * p1PredDelta R D s r.1) fun s hs ↦ by
        rw [p1PredDelta_vert R D s r.1 (r.2.symm ▸ hs), mul_zero]).symm
  change (∑ q : P1Gen, p1PredDelta R D p.1 q.1 * pVal R (predH1 R D H) q.1 r.1) +
    ((p.1.deg).negOnePow : ℤ) • (vAlg R).d (pVal R (predH1 R D H) p.1 r.1) = _
  rw [hL, hR]; exact sub_eq_zero.mp h

/-- Target `(ah1 * xR, ah1 * yR, ah0) : P(1)₁ → R₁`. -/
def hDiff1Alpha (p : P1Gen) : (vAlg R).A :=
  match p.1 with
  | .p1x => p1V R (ah1 R * xR R)
  | .p1y => p1V R (ah1 R * yR R)
  | .p1r => p1V R (ah0 R)
  | _ => 0

/-- Middle `E`-homotopies for `predH1 * j₁ ≈ hDiff1Alpha`. -/
def hDiff1E (p : P1Gen) (c : Fin 12) : (vAlg R).A :=
  match p.1, c.1 with
  | .p1x, 3 => p1V R (-(ah1 R * aaR R 3))
  | .p1x, 4 => -D.zero.p1.h₁
  | .p1x, 6 => p1V R (-(ah1 R * abR R 3))
  | .p1x, 7 => p1V R (-(ar1 R 0))
  | .p1x, 8 => p1V R (-(ar1 R 1))
  | .p1x, 9 => p1V R (-(ar1 R 2))
  | .p1x, 10 => p1V R (-(ah1 R * acR R 4))
  | .p1y, 1 => p1V R (-(ah1 R * aaR R 0))
  | .p1y, 2 => p1V R (ah1 R * aaR R 1)
  | .p1y, 3 => p1V R (ah1 R * aaR R 2) - D.inf.p0.h₁
  | .p1y, 4 => p1V R (-(ah1 R * abR R 0))
  | .p1y, 5 => p1V R (ah1 R * abR R 1)
  | .p1y, 6 => p1V R (ah1 R * abR R 2)
  | .p1y, 7 => p1V R (-(ah1 R * acR R 0))
  | .p1y, 8 => p1V R (ah1 R * acR R 1 - ar1 R 0)
  | .p1y, 9 => p1V R (ah1 R * acR R 2 - ar1 R 1)
  | .p1y, 10 => p1V R (ah1 R * acR R 3 - ar1 R 2)
  | .p1r, 3 => -D.inf.p0.h₀
  | .p1r, 4 => D.zero.p1.h₀
  | .p1r, 7 => p1V R (-(pA R (.rel1S 0) rfl))
  | .p1r, 8 => p1V R (pA R (.rel1S 1) rfl)
  | .p1r, 9 => p1V R (pA R (.rel1S 2) rfl)
  | .p1r, 10 => p1V R (pA R (.rel1S 3) rfl)
  | _, _ => 0

private lemma hDiff1_phi_spec (p : P1Gen) (r : R0Idx) :
    VSpec R p.1.base r.1.base (r.1.deg - (predP1Data R D).deg p) (pVal R (predH1 R D H) p.1 r.1) :=
  ⟨((predH1 R D H).cut p.1 r.1).1, ((predH1 R D H).cut p.1 r.1).2,
   by have := predH1_mem R D H p.1 r.1
      change pVal R (predH1 R D H) p.1 r.1 ∈ (vAlg R).grading (0 + r.1.deg - p.1.deg) at this
      rwa [show 0 + r.1.deg - p.1.deg = r.1.deg - (predP1Data R D).deg p by
        change 0 + r.1.deg - p.1.deg = r.1.deg - p.1.deg; omega] at this⟩

private lemma hDiff1_alpha_spec (p : P1Gen) :
    VSpec R p.1.base 3 (-(predP1Data R D).deg p) (hDiff1Alpha R p) := by
  rcases p with ⟨p, hp⟩
  cases p with
  | p1x => exact VSpec.ofC0 ((c0_h1 R).mul (c0_xR R))
  | p1y => exact VSpec.ofC0 ((c0_h1 R).mul (c0_yR R))
  | p1r => exact VSpec.ofHS (HasSpec.ofLabel R .h0 rfl)
  | _ => simp [PredIdx.vert] at hp

private lemma hDiff1_e_spec (p : P1Gen) (c : Fin 12) (h1 : 1 ≤ c.1) (h2 : c.1 ≤ 10) :
    VSpec R p.1.base 4 (-1 - (predP1Data R D).deg p) (hDiff1E R D p c) := by
  have hh := (c0_h1 (withPin := true) R).spec
  rcases p with ⟨p, hp⟩
  rcases c with ⟨cn, hcn⟩
  cases p with
  | p1x =>
    match cn with
    | 3 => exact VSpec.ofHS (hh.mul (HasSpec.ofLabel R (.abvR 0 3) rfl)).neg
    | 4 => exact D.zero.p1.h₁_spec.neg
    | 6 => exact VSpec.ofHS (hh.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).neg
    | 7 => exact VSpec.ofHS (HasSpec.ofLabel R (.rel1 0) rfl).neg
    | 8 => exact VSpec.ofHS (HasSpec.ofLabel R (.rel1 1) rfl).neg
    | 9 => exact VSpec.ofHS (HasSpec.ofLabel R (.rel1 2) rfl).neg
    | 10 => exact VSpec.ofHS (hh.mul (HasSpec.ofLabel R (.cR 4) rfl)).neg
    | 0 | 1 | 2 | 5 | _ + 11 => exact VSpec.zero
  | p1y =>
    match cn with
    | 1 => exact VSpec.ofHS (hh.mul (HasSpec.ofLabel R (.abvR 0 0) rfl)).neg
    | 2 => exact VSpec.ofHS (hh.mul (HasSpec.ofLabel R (.abvR 0 1) rfl))
    | 3 => exact (VSpec.ofHS (hh.mul (HasSpec.ofLabel R (.abvR 0 2) rfl))).sub D.inf.p0.h₁_spec
    | 4 => exact VSpec.ofHS (hh.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)).neg
    | 5 => exact VSpec.ofHS (hh.mul (HasSpec.ofLabel R (.abvR 1 1) rfl))
    | 6 => exact VSpec.ofHS (hh.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))
    | 7 => exact VSpec.ofHS (hh.mul (HasSpec.ofLabel R (.cR 0) rfl)).neg
    | 8 => exact VSpec.ofHS ((hh.mul (HasSpec.ofLabel R (.cR 1) rfl)).sub (HasSpec.ofLabel R (.rel1 0) rfl))
    | 9 => exact VSpec.ofHS ((hh.mul (HasSpec.ofLabel R (.cR 2) rfl)).sub (HasSpec.ofLabel R (.rel1 1) rfl))
    | 10 => exact VSpec.ofHS ((hh.mul (HasSpec.ofLabel R (.cR 3) rfl)).sub (HasSpec.ofLabel R (.rel1 2) rfl))
    | 0 | _ + 11 => exact VSpec.zero
  | p1r =>
    match cn with
    | 3 => exact D.inf.p0.h₀_spec.neg
    | 4 => exact D.zero.p1.h₀_spec
    | 7 => exact VSpec.ofHS (HasSpec.ofLabel R (.rel1S 0) rfl).neg
    | 8 => exact VSpec.ofHS (HasSpec.ofLabel R (.rel1S 1) rfl)
    | 9 => exact VSpec.ofHS (HasSpec.ofLabel R (.rel1S 2) rfl)
    | 10 => exact VSpec.ofHS (HasSpec.ofLabel R (.rel1S 3) rfl)
    | 0 | 1 | 2 | 5 | 6 | _ + 11 => exact VSpec.zero
  | _ => simp [PredIdx.vert] at hp

private lemma sum_p1Gen {M : Type*} [AddCommMonoid M] (f : P1Gen → M) :
    ∑ q : P1Gen, f q = f ⟨.p1r, rfl⟩ + f ⟨.p1x, rfl⟩ + f ⟨.p1y, rfl⟩ := by
  let e : Fin 3 ≃ P1Gen :=
    { toFun := fun | 0 => ⟨.p1r, rfl⟩ | 1 => ⟨.p1x, rfl⟩ | 2 => ⟨.p1y, rfl⟩
      invFun := fun ⟨x, _⟩ ↦ match x with | .p1r => 0 | .p1x => 1 | _ => 2
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x <;> first | rfl | simp [PredIdx.vert] at hx }
  rw [← e.sum_comp f, Fin.sum_univ_three]; rfl

set_option maxHeartbeats 800000 in
private lemma pVal_predH1_r0_eq (p : P1Gen) (r : R0Idx) :
    pVal R (predH1 R D H) p.1 r.1 = match p.1, r.1 with
      | .p1x, .r0a 0 => p1V R (pa0 R) | .p1x, .r0a 1 => p1V R (pa1 R)
      | .p1x, .r0b 0 => p1V R (pb1 R)
      | .p1y, .r0a 1 => p1V R (pa0 R)
      | .p1y, .r0b 0 => p1V R (pb0 R) | .p1y, .r0b 1 => p1V R (pb1 R)
      | .p1r, .r0a 0 => p1V R (spa0 R) | .p1r, .r0a 1 => -p1V R (spa1 R)
      | .p1r, .r0b 0 => -p1V R (spb1 R) | .p1r, .r0b 1 => -p1V R (spb2 R)
      | .p1x, .r0q k => predH1Qx R D H k
      | .p1y, .r0q k => predH1Qy R D H k
      | .p1r, .r0q k => predH1Qr R D H k
      | .p1x, .r0qr k => predH1RRx R D H k
      | .p1y, .r0qr k => predH1RRy R D H k
      | .p1r, .r0qr k => predH1RRr R D H k
      | _, _ => 0 := by
  have he : ∀ (u v : Fin 8) (d : ℤ) (x : (vAlg R).A), VSpec R u v d x → eV R u * x * eV R v = x :=
    fun _ _ _ x hx ↦ by rw [hx.left, hx.right]
  have hs := predH1_mem R D H
  rcases p with ⟨p, hp⟩; rcases r with ⟨r, hr⟩
  have h1 : ∀ a b : PredIdx, p1PredData R D |> fun _ ↦ True := fun _ _ ↦ trivial
  unfold predH1 mkP1Mat
  simp only [pVal_add, Finset.sum_apply, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle,
    pVal_sum, PredIdx.base, mul_neg, neg_mul]
  cases p with
  | p1x | p1y | p1r =>
    cases r with
    | r0a k | r0b k | r0qr k =>
      fin_cases k <;> simp only [reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero, zero_add,
        mul_zero, zero_mul, and_self, true_and, Fin.isValue, Fin.reduceEq, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
        PredIdx.r0a.injEq, PredIdx.r0b.injEq,
        PredIdx.r0q.injEq, PredIdx.r0qr.injEq, predH1RRx, predH1RRy, predH1RRr] <;>
      first | rfl |
        exact he _ _ _ _ (VSpec.ofC0 (c0_pa0 R)) | exact he _ _ _ _ (VSpec.ofC0 (c0_pa1 R)) |
        exact he _ _ _ _ (VSpec.ofC0 (c0_pb0 R)) | exact he _ _ _ _ (VSpec.ofC0 (c0_pb1 R)) |
        exact he _ _ _ _ (VSpec.ofHS (hs_spa0 R)) | exact congrArg Neg.neg (he _ _ _ _ (VSpec.ofHS (hs_spa1 R))) |
        exact congrArg Neg.neg (he _ _ _ _ (VSpec.ofHS (hs_spb1 R))) | exact congrArg Neg.neg (he _ _ _ _ (VSpec.ofHS (hs_spb2 R))) |
        exact he _ _ _ _ H.qp0.w₁_spec | exact he _ _ _ _ H.qpInf.w₁_spec.neg | exact congrArg Neg.neg (he _ _ _ _ H.qpInf.w₁_spec) |
        exact he _ _ _ _ ((VSpec.ofHS (hs_qp12 R)).sub (D.zero.p1.h₁_spec.mul (VSpec.ofHS ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl))))) |
        exact he _ _ _ _ ((VSpec.ofHS (hs_qp12 R)).sub (D.inf.p0.h₁_spec.mul (VSpec.ofHS ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl))))) |
        exact he _ _ _ _ (H.qp0.w₀_spec.sub (D.inf.p0.h₀_spec.mul (VSpec.ofHS ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl))))) |
        exact he _ _ _ _ (H.qpInf.w₀_spec.add (D.zero.p1.h₀_spec.mul (VSpec.ofHS ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl)))))
    | r0c k =>
      fin_cases k <;> simp only [reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero, zero_add]
    | r0q k =>
      fin_cases k <;> simp only [reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero, zero_add,
        mul_zero, zero_mul, and_self, true_and, Fin.isValue, Fin.reduceEq, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
        PredIdx.r0q.injEq, predH1Qx, predH1Qy, predH1Qr] <;>
      first | exact he _ _ _ _ H.qp0.k₁_spec | exact he _ _ _ _ H.qpInf.k₁_spec |
        exact he _ _ _ _ ((VSpec.ofHS (hs_qpK1 R)).sub (D.zero.p1.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 0))))) |
        exact he _ _ _ _ ((VSpec.ofHS (hs_qpK2 R)).sub (D.zero.p1.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 1))))) |
        exact he _ _ _ _ ((VSpec.ofHS (hs_qpK1 R)).sub (D.inf.p0.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 1))))) |
        exact he _ _ _ _ ((VSpec.ofHS (hs_qpK2 R)).sub (D.inf.p0.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2))))) |
        exact he _ _ _ _ (H.qp0.k₀_spec.neg.sub (D.inf.p0.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 1))))) |
        exact he _ _ _ _ (((VSpec.ofHS (hs_qpS R)).add (D.zero.p1.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 0))))).sub
          (D.inf.p0.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2))))) |
        exact he _ _ _ _ (H.qpInf.k₀_spec.add (D.zero.p1.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 1)))))
    | _ => simp [PredIdx.vert] at hr
  | _ => simp [PredIdx.vert] at hp

private lemma hDiff1_alpha_d (p : P1Gen) :
    (∑ q : P1Gen, (predP1Data R D).δ p q * hDiff1Alpha R q) +
      (((predP1Data R D).deg p).negOnePow : ℤ) • (vAlg R).d (hDiff1Alpha R p) = 0 := by
  rw [sum_p1Gen]
  rcases p with ⟨p, hp⟩
  cases p with
  | p1x =>
    simp only [predP1Data, subBy, p1PredData, p1PredDelta, hDiff1Alpha, PredIdx.deg,
      zero_mul, add_zero, np_0_j, one_zsmul, (VClosed0.ofC0 ((c0_h1 R).mul (c0_xR R))).closed]
  | p1y =>
    simp only [predP1Data, subBy, p1PredData, p1PredDelta, hDiff1Alpha, PredIdx.deg,
      zero_mul, add_zero, np_0_j, one_zsmul, (VClosed0.ofC0 ((c0_h1 R).mul (c0_yR R))).closed]
  | p1r =>
    simp only [predP1Data, subBy, p1PredData, p1PredDelta, hDiff1Alpha, PredIdx.deg,
      zero_mul, zero_add, np_1_j, neg_one_zsmul, p1V_d, ah0, dp_pA, p1LabelBoundary,
      p1V_sub, p1V_neg, p1V_mul, neg_mul, mul_assoc]
    abel
  | _ => simp [PredIdx.vert] at hp

set_option maxHeartbeats 800000 in
private lemma hDiff1_e_d (p : P1Gen) (c : Fin 12) (h1 : 1 ≤ c.1) (h2 : c.1 ≤ 10) :
    (∑ q : P1Gen, (predP1Data R D).δ p q * hDiff1E R D q c) +
      (((predP1Data R D).deg p).negOnePow : ℤ) • (vAlg R).d (hDiff1E R D p c) =
      (∑ r : R0Idx, pVal R (predH1 R D H) p.1 r.1 * predJ1Cocycle R r c) -
        hDiff1Alpha R p * p1V R (tri2_0In R c.1) := by
  have hx1 : ∑ r : R0Idx, pVal R (predH1 R D H) p.1 r.1 * predJ1Cocycle R r c =
      match c.1 with
      | 1 => pVal R (predH1 R D H) p.1 (.r0a 0)
      | 2 => pVal R (predH1 R D H) p.1 (.r0a 1)
      | 5 => pVal R (predH1 R D H) p.1 (.r0b 0)
      | 6 => pVal R (predH1 R D H) p.1 (.r0b 1)
      | _ => 0 := by
    have hs : ∀ (a : PredIdx) (ha : a.vert = 2) (hb : a.base = 4), (∀ r : R0Idx, r.1 ≠ a → predJ1Cocycle R r c = 0) →
        predJ1Cocycle R ⟨a, ha⟩ c = eV R 4 →
        ∑ r : R0Idx, pVal R (predH1 R D H) p.1 r.1 * predJ1Cocycle R r c =
          pVal R (predH1 R D H) p.1 a := fun a ha hb hne heq ↦ by
      rw [sum_r0Idx_single ⟨a, ha⟩ _ fun r hr ↦ by rw [hne r hr, mul_zero], heq, ← hb]
      exact ((predH1 R D H).cut p.1 a).2
    rcases c with ⟨cn, hcn⟩
    interval_cases cn
    · exact hs (.r0a 0) rfl rfl (fun ⟨r, hr⟩ h ↦ by cases r with | r0a k => (fin_cases k <;> first | exact absurd rfl h | rfl) | r0b k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => rfl) rfl
    · exact hs (.r0a 1) rfl rfl (fun ⟨r, hr⟩ h ↦ by cases r with | r0a k => (fin_cases k <;> first | exact absurd rfl h | rfl) | r0b k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => rfl) rfl
    · exact Finset.sum_eq_zero fun ⟨r, hr⟩ _ ↦ by
        cases r with | r0a k | r0b k | r0qr k => fin_cases k <;> exact mul_zero _ | r0c k | r0q k => fin_cases k <;> exact mul_zero _ | _ => simp [PredIdx.vert] at hr
    · exact Finset.sum_eq_zero fun ⟨r, hr⟩ _ ↦ by
        cases r with | r0a k | r0b k | r0qr k => fin_cases k <;> exact mul_zero _ | r0c k | r0q k => fin_cases k <;> exact mul_zero _ | _ => simp [PredIdx.vert] at hr
    · exact hs (.r0b 0) rfl rfl (fun ⟨r, hr⟩ h ↦ by cases r with | r0b k => (fin_cases k <;> first | exact absurd rfl h | rfl) | r0a k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => rfl) rfl
    · exact hs (.r0b 1) rfl rfl (fun ⟨r, hr⟩ h ↦ by cases r with | r0b k => (fin_cases k <;> first | exact absurd rfl h | rfl) | r0a k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => rfl) rfl
    · exact (hs (.r0c 0) rfl rfl (fun ⟨r, hr⟩ h ↦ by cases r with | r0c k => (fin_cases k <;> first | exact absurd rfl h | rfl) | r0a k | r0b k | r0qr k => (fin_cases k <;> rfl) | r0q k => (fin_cases k <;> rfl) | _ => rfl) rfl).trans
        (by rw [pVal_predH1_r0_eq R D H p ⟨.r0c 0, rfl⟩]; rcases p with ⟨p, hp⟩; cases p <;> rfl)
    · exact (hs (.r0c 1) rfl rfl (fun ⟨r, hr⟩ h ↦ by cases r with | r0c k => (fin_cases k <;> first | exact absurd rfl h | rfl) | r0a k | r0b k | r0qr k => (fin_cases k <;> rfl) | r0q k => (fin_cases k <;> rfl) | _ => rfl) rfl).trans
        (by rw [pVal_predH1_r0_eq R D H p ⟨.r0c 1, rfl⟩]; rcases p with ⟨p, hp⟩; cases p <;> rfl)
    · exact (hs (.r0c 2) rfl rfl (fun ⟨r, hr⟩ h ↦ by cases r with | r0c k => (fin_cases k <;> first | exact absurd rfl h | rfl) | r0a k | r0b k | r0qr k => (fin_cases k <;> rfl) | r0q k => (fin_cases k <;> rfl) | _ => rfl) rfl).trans
        (by rw [pVal_predH1_r0_eq R D H p ⟨.r0c 2, rfl⟩]; rcases p with ⟨p, hp⟩; cases p <;> rfl)
    · exact Finset.sum_eq_zero fun ⟨r, hr⟩ _ ↦ by
        cases r with | r0a k | r0b k | r0qr k => fin_cases k <;> exact mul_zero _ | r0c k | r0q k => fin_cases k <;> exact mul_zero _ | _ => simp [PredIdx.vert] at hr
  rw [sum_p1Gen, hx1]
  have hh := c0_h1 (withPin := true) R
  have hd_h : ∀ (l : P1Label) (hl : l.isPin = false),
      (vAlg R).d (p1V R (ah1 R * pA R l hl)) = p1V R (ah1 R * p1LabelBoundary R l) := fun l hl ↦ by
    rw [p1V_d, dp_c0_m R hh, dp_pA]
  have hd_nh : ∀ (l : P1Label) (hl : l.isPin = false),
      (vAlg R).d (p1V R (-(ah1 R * pA R l hl))) = p1V R (-(ah1 R * p1LabelBoundary R l)) := fun l hl ↦ by
    rw [p1V_d, map_neg, dp_c0_m R hh, dp_pA]
  have hd_nr : ∀ (l : P1Label) (hl : l.isPin = false),
      (vAlg R).d (p1V R (-(pA R l hl))) = p1V R (-(p1LabelBoundary R l)) := fun l hl ↦ by
    rw [p1V_d, map_neg, dp_pA]
  have hd_sub : ∀ (k : Fin 3),
      (vAlg R).d (p1V R (ah1 R * acR R k.succ.castSucc - ar1 R k)) =
        p1V R (ah1 R * p1LabelBoundary R (.cR k.succ.castSucc) - p1LabelBoundary R (.rel1 k)) := fun k ↦ by
    rw [p1V_d, map_sub, dp_c0_m R hh, dp_pA, dp_pA]
  rcases p with ⟨p, hp⟩; rcases c with ⟨cn, hcn⟩
  have hpx : p1PredDelta R D .p1x .p1r = 0 := rfl
  cases p with
  | p1x =>
    interval_cases cn <;>
      dsimp only [predP1Data, subBy, p1PredData, p1PredDelta, hDiff1E, hDiff1Alpha, tri2_0In, PredIdx.deg] <;>
      simp only [zero_mul, add_zero, np_0_j, one_zsmul, vd_zero, vd_neg, vd_sub,
        D.zero.p1.dh₁, vd_mul0_cl R (VClosed0.ofC0 hh).spec.mem (VClosed0.ofC0 hh).closed, p1V_d, map_neg, dp_c0_m R hh, dp_pA,
        pVal_predH1_r0_eq R D H ⟨.p1x, rfl⟩ ⟨.r0a 0, rfl⟩,
        pVal_predH1_r0_eq R D H ⟨.p1x, rfl⟩ ⟨.r0a 1, rfl⟩,
        pVal_predH1_r0_eq R D H ⟨.p1x, rfl⟩ ⟨.r0b 0, rfl⟩,
        pVal_predH1_r0_eq R D H ⟨.p1x, rfl⟩ ⟨.r0b 1, rfl⟩,
        aaR, abR, acR, ar1, pa0, pa1, pb0, pb1, p1LabelBoundary,
        p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_add, mul_sub, mul_neg, neg_mul, mul_assoc] <;> abel
  | p1y =>
    interval_cases cn <;>
      dsimp only [predP1Data, subBy, p1PredData, p1PredDelta, hDiff1E, hDiff1Alpha, tri2_0In, PredIdx.deg] <;>
      simp only [zero_mul, add_zero, np_0_j, one_zsmul, vd_zero, vd_neg, vd_sub,
        D.inf.p0.dh₁, vd_mul0_cl R (VClosed0.ofC0 hh).spec.mem (VClosed0.ofC0 hh).closed, p1V_d, map_neg, map_sub, dp_c0_m R hh, dp_pA,
        pVal_predH1_r0_eq R D H ⟨.p1y, rfl⟩ ⟨.r0a 0, rfl⟩,
        pVal_predH1_r0_eq R D H ⟨.p1y, rfl⟩ ⟨.r0a 1, rfl⟩,
        pVal_predH1_r0_eq R D H ⟨.p1y, rfl⟩ ⟨.r0b 0, rfl⟩,
        pVal_predH1_r0_eq R D H ⟨.p1y, rfl⟩ ⟨.r0b 1, rfl⟩,
        aaR, abR, acR, ar1, pa0, pa1, pb0, pb1, p1LabelBoundary,
        p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_add, mul_sub, mul_neg, neg_mul, mul_assoc] <;> abel
  | p1r =>
    interval_cases cn <;>
      dsimp only [predP1Data, subBy, p1PredData, p1PredDelta, hDiff1E, hDiff1Alpha, tri2_0In, PredIdx.deg] <;>
      simp only [zero_mul, zero_add, mul_zero, add_zero, np_1_j, neg_one_zsmul, vd_zero, vd_neg, vd_sub,
        D.zero.p1.dh₀, D.inf.p0.dh₀, p1V_d, map_neg, dp_pA,
        pVal_predH1_r0_eq R D H ⟨.p1r, rfl⟩ ⟨.r0a 0, rfl⟩,
        pVal_predH1_r0_eq R D H ⟨.p1r, rfl⟩ ⟨.r0a 1, rfl⟩,
        pVal_predH1_r0_eq R D H ⟨.p1r, rfl⟩ ⟨.r0b 0, rfl⟩,
        pVal_predH1_r0_eq R D H ⟨.p1r, rfl⟩ ⟨.r0b 1, rfl⟩,
        aaR, abR, acR, ar1, ah0, spa0, spa1, spa2, spb0, spb1, spb2, p1LabelBoundary,
        p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_add, mul_sub, mul_neg, neg_mul, mul_assoc] <;> abel
  | _ => simp [PredIdx.vert] at hp

set_option maxHeartbeats 400000 in
private lemma hDiff1_slot11 (p : P1Gen) :
    pVal R (predH1 R D H) p.1 (.r0q 1) = hDiff1Alpha R p * p1V R (ar2 R) +
      ∑ c : Fin 12, if 1 ≤ c.1 ∧ c.1 ≤ 10 then hDiff1E R D p c * p1V R (tri2_0Out R c.1) else 0 := by
  have h1 := pVal_predH1_r0_eq R D H p ⟨.r0q 1, rfl⟩
  dsimp only at h1; rw [h1]
  have hsum12 : ∀ g : Fin 12 → (vAlg R).A,
      ∑ c : Fin 12, g c = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 :=
    fun g ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
  rw [hsum12]
  simp only [fin12_val_j]
  rcases p with ⟨p, hp⟩
  cases p with
  | p1x =>
    simp only [predH1Qx, qpK1, hDiff1Alpha, hDiff1E, tri2_0Out, fin12_val_j, ↓reduceIte, Nat.reduceLeDiff,
      and_self, and_false, false_and, zero_mul, add_zero, zero_add, p1V_add, p1V_sub, p1V_neg,
      p1V_mul, mul_neg, neg_mul, neg_neg, mul_assoc]; abel
  | p1y =>
    simp only [predH1Qy, qpK2, hDiff1Alpha, hDiff1E, tri2_0Out, fin12_val_j, ↓reduceIte, Nat.reduceLeDiff,
      and_self, and_false, false_and, zero_mul, add_zero, zero_add, p1V_add, p1V_sub, p1V_neg,
      p1V_mul, sub_mul, mul_neg, neg_mul, neg_neg, mul_assoc]; abel
  | p1r =>
    simp only [predH1Qr, qpS, hDiff1Alpha, hDiff1E, tri2_0Out, fin12_val_j, ↓reduceIte, Nat.reduceLeDiff,
      and_self, and_false, false_and, zero_mul, add_zero, zero_add, p1V_add, p1V_sub, p1V_neg,
      p1V_mul, mul_neg, neg_mul, neg_neg, mul_assoc]; abel
  | _ => simp [PredIdx.vert] at hp

/-- Full `Tri2_0` homotopy rows comparing `predH1 * j₁` to `(ah1 * xR, ah1 * yR, ah0)`. -/
def hDiff1Row (p : P1Gen) (b : Fin 12) : (vAlg R).A :=
  tri2_0DiffRow R (fun q r ↦ pVal R (predH1 R D H) q.1 r.1) (hDiff1Alpha R) (hDiff1E R D) p b

def hDiff1X : (vAlg R).A := hDiff1Row R D H ⟨.p1x, rfl⟩ 0
def hDiff1Y : (vAlg R).A := hDiff1Row R D H ⟨.p1y, rfl⟩ 0
def hDiff1R : (vAlg R).A := hDiff1Row R D H ⟨.p1r, rfl⟩ 0

lemma hDiff1Row_spec (p : P1Gen) (b : Fin 12) :
    VSpec R p.1.base (p1VV R (.inl 7) b) (-2 + p1VDeg R (.inl 7) b - p.1.deg) (hDiff1Row R D H p b) :=
  tri2_0DiffRow_spec R (T := predP1Data R D) (hDiff1_phi_spec R D H)
    (hDiff1_alpha_spec R D) (hDiff1_e_spec R D) p b

lemma hDiff1X_spec : VSpec R 1 3 (-1) (hDiff1X R D H) :=
  (hDiff1Row_spec R D H ⟨.p1x, rfl⟩ 0).cast_deg (by change (-2 : ℤ) + 1 - 0 = -1; omega)

lemma hDiff1Y_spec : VSpec R 1 3 (-1) (hDiff1Y R D H) :=
  (hDiff1Row_spec R D H ⟨.p1y, rfl⟩ 0).cast_deg (by change (-2 : ℤ) + 1 - 0 = -1; omega)

lemma hDiff1R_spec : VSpec R 0 3 (-2) (hDiff1R R D H) :=
  (hDiff1Row_spec R D H ⟨.p1r, rfl⟩ 0).cast_deg (by change (-2 : ℤ) + 1 - 1 = -2; omega)

lemma hDiff1Row_d (p : P1Gen) (b : Fin 12) :
    (∑ q : P1Gen, p1PredDelta R D p.1 q.1 * hDiff1Row R D H q b) +
      ((p.1.deg).negOnePow : ℤ) • (vAlg R).d (hDiff1Row R D H p b) =
      tri2_0DiffCocycle R (fun q r ↦ pVal R (predH1 R D H) q.1 r.1) (hDiff1Alpha R) (hDiff1E R D) p b +
        ∑ c : Fin 12, hDiff1Row R D H p c * p1V R (tri2_0Del R c b) :=
  tri2_0DiffRow_d R D (T := predP1Data R D) (hDiff1_phi_spec R D H) (hDiff1_alpha_spec R D)
    (hDiff1_e_spec R D) (p1Gen_phi_d R D H) (hDiff1_alpha_d R D) (hDiff1_e_d R D H)
    (hDiff1_slot11 R D H) p b

lemma hDiff1X_d :
    (vAlg R).d (hDiff1X R D H) =
      (∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * predJ1 R r) - p1V R (ah1 R * xR R) := by
  have h := hDiff1Row_d R D H ⟨.p1x, rfl⟩ 0
  rw [sum_p1Gen] at h
  have hd0 : ∀ c : Fin 12, p1V R (tri2_0Del R c 0) = 0 := fun c ↦ by
    rw [show tri2_0Del R c 0 = 0 by
      change (if c.1 = 0 ∧ 0 = 11 then _ else if c.1 = 0 then tri2_0In R 0 else if 0 = 11 then _ else 0) = 0
      simp [tri2_0In], p1V_zero]
  simp only [p1PredDelta, PredIdx.deg, np_0_j, one_zsmul, zero_mul, add_zero, zero_add,
    hd0, mul_zero, Finset.sum_const_zero] at h
  exact h

lemma hDiff1Y_d :
    (vAlg R).d (hDiff1Y R D H) =
      (∑ r : R0Idx, pVal R (predH1 R D H) .p1y r.1 * predJ1 R r) - p1V R (ah1 R * yR R) := by
  have h := hDiff1Row_d R D H ⟨.p1y, rfl⟩ 0
  rw [sum_p1Gen] at h
  have hd0 : ∀ c : Fin 12, p1V R (tri2_0Del R c 0) = 0 := fun c ↦ by
    rw [show tri2_0Del R c 0 = 0 by
      change (if c.1 = 0 ∧ 0 = 11 then _ else if c.1 = 0 then tri2_0In R 0 else if 0 = 11 then _ else 0) = 0
      simp [tri2_0In], p1V_zero]
  simp only [p1PredDelta, PredIdx.deg, np_0_j, one_zsmul, zero_mul, add_zero, zero_add,
    hd0, mul_zero, Finset.sum_const_zero] at h
  exact h

lemma hDiff1R_d :
    (vAlg R).d (hDiff1R R D H) =
      p1V R (yP R) * hDiff1X R D H - p1V R (xP R) * hDiff1Y R D H -
        ((∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * predJ1 R r) - p1V R (ah0 R)) := by
  have h := hDiff1Row_d R D H ⟨.p1r, rfl⟩ 0
  rw [sum_p1Gen] at h
  have hd0 : ∀ c : Fin 12, p1V R (tri2_0Del R c 0) = 0 := fun c ↦ by
    rw [show tri2_0Del R c 0 = 0 by
      change (if c.1 = 0 ∧ 0 = 11 then _ else if c.1 = 0 then tri2_0In R 0 else if 0 = 11 then _ else 0) = 0
      simp [tri2_0In], p1V_zero]
  simp only [p1PredDelta, PredIdx.deg, np_1_j, neg_one_zsmul, zero_mul, zero_add, add_zero,
    neg_mul, hd0, mul_zero, Finset.sum_const_zero] at h
  have hfin : ∀ {G : Type} [AddCommGroup G] {a b d z : G},
      a + -b + -d = z → d = a - b - z := fun h' ↦ by rw [← h']; abel
  exact hfin h

end HDiff1

/-! ## Section 3: `eH0 : P₁ → R̃(-1)₀` and `hDiff0` via `Tri2_1` -/

section HDiff0

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)

/-- The canonical 1-generator `TwistCol.Data` at base `v` in degree `0`. -/
def unitCol (v : Fin 8) : Data (vAlg R) Unit where
  deg _ := 0
  f _ := eV R v
  f_mem _ := eV_mem R v
  f_idem _ := eV_idem R v
  f_d _ := eV_d R v
  δ _ _ := 0
  δ_mem _ _ := Submodule.zero_mem _
  δ_left _ _ := mul_zero _
  δ_right _ _ := zero_mul _
  mc _ _ := by simp [vd_zero]

/-- Degree-`0` chain map `eH0 : P₁ → R̃(-1)₀` (`(predH1 .p1x, predH1 .p1y, -predH0 .p0)`). -/
def eH0 (p : PredRm1Idx) : (vAlg R).A :=
  match p with
  | .r0x r => pVal R (predH1 R D H) .p1x r.1
  | .r0y r => pVal R (predH1 R D H) .p1y r.1
  | .r0r s => -pVal R (predH0 R D) .p0 s.1

lemma eH0_spec (p : PredRm1Idx) : VSpec R 1 p.base p.deg (eH0 R D H p) := by
  cases p with
  | r0x r => exact (hDiff1_phi_spec R D H ⟨.p1x, rfl⟩ r).cast_deg (by change r.1.deg - 0 = r.1.deg; omega)
  | r0y r => exact (hDiff1_phi_spec R D H ⟨.p1y, rfl⟩ r).cast_deg (by change r.1.deg - 0 = r.1.deg; omega)
  | r0r s =>
    refine ⟨by change eV R 1 * (-pVal R (predH0 R D) .p0 s.1) = _; rw [mul_neg]; exact congrArg Neg.neg ((predH0 R D).cut .p0 s.1).1,
      by change (-pVal R (predH0 R D) .p0 s.1) * eV R s.1.base = _; rw [neg_mul]; exact congrArg Neg.neg ((predH0 R D).cut .p0 s.1).2, Submodule.neg_mem _ ?_⟩
    have := predH0_mem R D .p0 s.1
    change pVal R (predH0 R D) .p0 s.1 ∈ (vAlg R).grading (-1 + s.1.deg - 0) at this
    rwa [show (-1 : ℤ) + s.1.deg - 0 = s.1.deg - 1 by omega] at this

lemma eH0_d (q : PredRm1Idx) :
    (vAlg R).d (eH0 R D H q) = ∑ p : PredRm1Idx, eH0 R D H p * predRm1Delta R D p q := by
  rw [sum_predRm1Idx]
  cases q with
  | r0x r =>
    simp only [predRm1Delta, mul_zero, Finset.sum_const_zero, add_zero]
    have h := p1Gen_phi_d R D H ⟨.p1x, rfl⟩ r
    rw [sum_p1Gen] at h
    simpa [predP1Data, subBy, p1PredData, p1PredDelta, PredIdx.deg, np_0_j, eH0] using h
  | r0y r =>
    simp only [predRm1Delta, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    have h := p1Gen_phi_d R D H ⟨.p1y, rfl⟩ r
    rw [sum_p1Gen] at h
    simpa [predP1Data, subBy, p1PredData, p1PredDelta, PredIdx.deg, np_0_j, eH0] using h
  | r0r s =>
    simp only [eH0, predRm1Delta, mul_neg, Finset.sum_neg_distrib, neg_neg, vd_neg]
    have h := congrArg (fun M ↦ pVal R M .p0 s.1) (pD_predH0 R D H)
    change TwistEnd.val (p1PredData R D) (TwistEnd.dLin (p1PredData R D) (predH0 R D)) .p0 s.1 =
      pVal R (predYP R D * predH1 R D H * predXR R D) .p0 s.1 -
      pVal R (predXP R D * predH1 R D H * predYR R D) .p0 s.1 at h
    rw [TwistEnd.val_dLin_homog (p1PredData R D) (predH0_mem R D) .p0 s.1,
      show sgn (p1PredData R D) .p0 = 1 from rfl, np_m1_j, one_zsmul, neg_one_zsmul, sub_neg_eq_add] at h
    have hL0 : ∑ i : PredIdx, (p1PredData R D).δ .p0 i * TwistEnd.val (p1PredData R D) (predH0 R D) i s.1 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [show (p1PredData R D).δ .p0 i = 0 from by cases i <;> rfl, zero_mul]
    have hR0 : ∑ i : PredIdx, TwistEnd.val (p1PredData R D) (predH0 R D) .p0 i * (p1PredData R D).δ i s.1 =
        ∑ t : R1Idx, pVal R (predH0 R D) .p0 t.1 * p1PredDelta R D t.1 s.1 :=
      sum_subtype_of_zero (fun i : PredIdx ↦ i.vert = 3)
        (fun i ↦ pVal R (predH0 R D) .p0 i * p1PredDelta R D i s.1) fun i hi ↦ by
          rw [p1PredDelta_vert R D i s.1 (s.2.symm ▸ hi), mul_zero]
    have hPY : pVal R (predYP R D * predH1 R D H * predXR R D) .p0 s.1 =
        ∑ r : R0Idx, pVal R (predH1 R D H) .p1y r.1 * pVal R (predXR R D) r.1 s.1 := by
      rw [mul_assoc]
      change ∑ a, pVal R (predYP R D) .p0 a * pVal R (predH1 R D H * predXR R D) a s.1 = _
      rw [Finset.sum_eq_single .p1y (fun a _ ha ↦ by
        unfold predYP; rw [val_pSingle, ite_eq_right (fun ⟨_, h'⟩ ↦ ha h'), zero_mul]) (by simp)]
      have he1 : pVal R (predYP R D) .p0 .p1y * pVal R (predH1 R D H * predXR R D) .p1y s.1 =
          pVal R (predH1 R D H * predXR R D) .p1y s.1 := by
        unfold predYP; rw [val_pSingle, ite_eq_left ⟨rfl, rfl⟩,
          show eV R PredIdx.p0.base * eV R 1 * eV R PredIdx.p1y.base = eV R 1 by
            change eV R 1 * eV R 1 * eV R 1 = eV R 1; rw [eV_idem, eV_idem]]
        exact ((predH1 R D H * predXR R D).cut .p1y s.1).1
      rw [he1]
      have hpy_z : ∀ r : PredIdx, r.vert ≠ 2 → pVal R (predXR R D) r s.1 = 0 := fun r hr ↦ by
        unfold predXR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]
        cases r <;> first | exact absurd rfl hr | simp only [reduceCtorEq, false_and, ↓reduceIte, add_zero, zero_add]
      exact sum_subtype_of_zero (fun r : PredIdx ↦ r.vert = 2)
        (fun r ↦ pVal R (predH1 R D H) .p1y r * pVal R (predXR R D) r s.1) fun r hr ↦ by
          rw [hpy_z r hr, mul_zero]
    have hPX : pVal R (predXP R D * predH1 R D H * predYR R D) .p0 s.1 =
        ∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * pVal R (predYR R D) r.1 s.1 := by
      rw [mul_assoc]
      change ∑ a, pVal R (predXP R D) .p0 a * pVal R (predH1 R D H * predYR R D) a s.1 = _
      rw [Finset.sum_eq_single .p1x (fun a _ ha ↦ by
        unfold predXP; rw [val_pSingle, ite_eq_right (fun ⟨_, h'⟩ ↦ ha h'), zero_mul]) (by simp)]
      have he1 : pVal R (predXP R D) .p0 .p1x * pVal R (predH1 R D H * predYR R D) .p1x s.1 =
          pVal R (predH1 R D H * predYR R D) .p1x s.1 := by
        unfold predXP; rw [val_pSingle, ite_eq_left ⟨rfl, rfl⟩,
          show eV R PredIdx.p0.base * eV R 1 * eV R PredIdx.p1x.base = eV R 1 by
            change eV R 1 * eV R 1 * eV R 1 = eV R 1; rw [eV_idem, eV_idem]]
        exact ((predH1 R D H * predYR R D).cut .p1x s.1).1
      rw [he1]
      have hpx_z : ∀ r : PredIdx, r.vert ≠ 2 → pVal R (predYR R D) r s.1 = 0 := fun r hr ↦ by
        unfold predYR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]
        cases r <;> first | exact absurd rfl hr | simp only [reduceCtorEq, false_and, ↓reduceIte, add_zero, zero_add]
      exact sum_subtype_of_zero (fun r : PredIdx ↦ r.vert = 2)
        (fun r ↦ pVal R (predH1 R D H) .p1x r * pVal R (predYR R D) r s.1) fun r hr ↦ by
          rw [hpx_z r hr, mul_zero]
    rw [hL0, zero_add, hR0, hPY, hPX] at h
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg]
    have hfin : ∀ {G : Type} [AddCommGroup G] {d s x y : G},
        d + s = y - x → -d = x + -y + s := by
      intro G _ d s x y h'
      have : d = y - x - s := eq_sub_of_add_eq h'; rw [this]; abel
    exact hfin h

/-- Target `Tri2_1` row `β₀` subtracting `(ah1, hDiff1Y, -hDiff1X, ...)` from `eH0 * predJ0Row`. -/
def hDiff0Beta (a : Fin 17) : (vAlg R).A :=
  match a.1 with
  | 0 => p1V R (ah1 R)
  | 1 => hDiff1Y R D H
  | 2 => -hDiff1X R D H
  | 16 => hDiff1Row R D H ⟨.p1y, rfl⟩ 11 * p1V R (xQ R) -
      hDiff1Row R D H ⟨.p1x, rfl⟩ 11 * p1V R (yQ R) +
      ∑ c : Fin 12, hDiff1Row R D H ⟨.p1x, rfl⟩ c * p1V R (tri2Corr16 R c.1)
  | k =>
      (if hm : 1 ≤ tri2In1Map k ∧ tri2In1Map k ≤ 10 then
        -hDiff1Row R D H ⟨.p1y, rfl⟩ ⟨tri2In1Map k, by omega⟩ else 0) +
      (if hn : 1 ≤ tri2In2Map k ∧ tri2In2Map k ≤ 10 then
        hDiff1Row R D H ⟨.p1x, rfl⟩ ⟨tri2In2Map k, by omega⟩ else 0)

def hDiff0Cocycle (_ : Unit) (a : Fin 17) : (vAlg R).A :=
  (∑ p : PredRm1Idx, eH0 R D H p * predJ0Row R D p a) - hDiff0Beta R D H a

/-- Explicit `Tri2_1` homotopy rows `y b` comparing `eH0 * (j₀, jY, jX)` to `(ah1, -hDiff1Y, hDiff1X)`. -/
def hDiff0Row (b : Fin 17) : (vAlg R).A :=
  -drinRowContract R (.inl 8) (hDiff0Cocycle R D H) PUnit.unit b

def hDiff0 : (vAlg R).A := hDiff0Row R D H 0
def hDiff0Y : (vAlg R).A := hDiff0Row R D H 1
def hDiff0X : (vAlg R).A := hDiff0Row R D H 2

private lemma hDiff1Row_mid_spec (p : P1Gen) (hp : p.1.deg = 0) (hb : p.1.base = 1)
    (c : Fin 12) (h1 : 1 ≤ c.1) (h2 : c.1 ≤ 10) :
    VSpec R 1 4 (-2) (hDiff1Row R D H p c) := by
  have hs := hDiff1Row_spec R D H p c
  rw [hb, p1VV_7_mid R c h1 h2, p1VDeg_7_mid R c h1 h2, hp] at hs
  exact hs.cast_deg (by ring)

private lemma hDiff0Cocycle_spec (_ : Unit) (a : Fin 17) :
    VSpec R 1 (p1VV R (.inl 8) a) (-1 + p1VDeg R (.inl 8) a - (unitCol R 1).deg PUnit.unit)
      (hDiff0Cocycle R D H PUnit.unit a) := by
  refine (vspec_sum_j R fun p ↦ ((eH0_spec R D H p).mul (predJ0Row_spec R D p a)).cast_deg (by change _ = -1 + p1VDeg R (.inl 8) a - 0; omega)).sub ?_
  have hyk := hDiff1Row_mid_spec R D H ⟨.p1y, rfl⟩ rfl rfl
  have hxk := hDiff1Row_mid_spec R D H ⟨.p1x, rfl⟩ rfl rfl
  have hcd : ∀ {s : Fin 8} {d1 d2 : ℤ} {x : (vAlg R).A}, VSpec R 1 s d1 x → d1 = d2 → VSpec R 1 s d2 x :=
    fun h e ↦ h.cast_deg e
  rcases a with ⟨an, han⟩
  interval_cases an <;>
    dsimp only [hDiff0Beta, tri2In1Map, tri2In2Map, p1VV, p1VDeg, p1TestsV, p1TestsU, p1TestTri2_1,
      mkP1Test, unitCol, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, or_self, or_true, true_or, and_self]
  · exact (VSpec.ofC0 (c0_h1 R)).cast_deg (by omega)
  · exact (hDiff1Y_spec R D H).cast_deg (by omega)
  · exact (hDiff1X_spec R D H).neg.cast_deg (by omega)
  · exact ((hyk 1 (by decide) (by decide)).neg.add VSpec.zero).cast_deg (by omega)
  · exact ((hyk 2 (by decide) (by decide)).neg.add (hxk 1 (by decide) (by decide))).cast_deg (by omega)
  · exact ((hyk 3 (by decide) (by decide)).neg.add (hxk 2 (by decide) (by decide))).cast_deg (by omega)
  · exact (VSpec.zero.add (hxk 3 (by decide) (by decide))).cast_deg (by omega)
  · exact ((hyk 4 (by decide) (by decide)).neg.add VSpec.zero).cast_deg (by omega)
  · exact ((hyk 5 (by decide) (by decide)).neg.add (hxk 4 (by decide) (by decide))).cast_deg (by omega)
  · exact ((hyk 6 (by decide) (by decide)).neg.add (hxk 5 (by decide) (by decide))).cast_deg (by omega)
  · exact (VSpec.zero.add (hxk 6 (by decide) (by decide))).cast_deg (by omega)
  · exact ((hyk 7 (by decide) (by decide)).neg.add VSpec.zero).cast_deg (by omega)
  · exact ((hyk 8 (by decide) (by decide)).neg.add (hxk 7 (by decide) (by decide))).cast_deg (by omega)
  · exact ((hyk 9 (by decide) (by decide)).neg.add (hxk 8 (by decide) (by decide))).cast_deg (by omega)
  · exact ((hyk 10 (by decide) (by decide)).neg.add (hxk 9 (by decide) (by decide))).cast_deg (by omega)
  · exact (VSpec.zero.add (hxk 10 (by decide) (by decide))).cast_deg (by omega)
  · have hy11 : VSpec R 1 6 (-3) (hDiff1Row R D H ⟨.p1y, rfl⟩ 11) :=
      (hDiff1Row_spec R D H ⟨.p1y, rfl⟩ 11).cast_deg (by change (-2 : ℤ) + (-1) - 0 = -3; omega)
    have hx11 : VSpec R 1 6 (-3) (hDiff1Row R D H ⟨.p1x, rfl⟩ 11) :=
      (hDiff1Row_spec R D H ⟨.p1x, rfl⟩ 11).cast_deg (by change (-2 : ℤ) + (-1) - 0 = -3; omega)
    refine (((hy11.mul (VSpec.ofC0 (c0_xQ R))).sub (hx11.mul (VSpec.ofC0 (c0_yQ R)))).add
      (vspec_sum_j (d := -3 + 0) R fun c ↦ by
        by_cases hc : 1 ≤ c.1 ∧ c.1 ≤ 10
        · exact ((hxk c hc.1 hc.2).mul (VSpec.ofHS (tri2Corr16_spec R c.1))).cast_deg (by omega)
        · have h0 : tri2Corr16 R c.1 = 0 := by rcases c with ⟨cn, hcn⟩; simp only [Fin.val_mk] at hc; interval_cases cn <;> first | rfl | omega
          rw [h0, p1V_zero, mul_zero]; exact VSpec.zero)).cast_deg (by omega)

private lemma predJ0Row_d_all (p : PredRm1Idx) (b : Fin 17) :
    (∑ q : PredRm1Idx, predRm1Delta R D p q * predJ0Row R D q b) +
      ((p.deg).negOnePow : ℤ) • (vAlg R).d (predJ0Row R D p b) =
      predJ0Cocycle R D p b - ∑ c : Fin 17, predJ0Row R D p c * p1V R (tri2_1Del R c b) := by
  have h := drinRowContract_eq (T := predRm1Data R D) (k := .inl 8) (q := 0)
    (predJ0Cocycle_spec R D) (predJ0Cocycle_d R D) p b
  rw [np_0_j, one_zsmul] at h
  exact eq_sub_of_add_eq' h.symm

set_option maxHeartbeats 800000 in
private lemma hDiff0Cocycle_d (_ : Unit) (c : Fin 17) :
    (∑ j : Unit, (unitCol R 1).δ PUnit.unit j * hDiff0Cocycle R D H j c) +
      (((unitCol R 1).deg PUnit.unit).negOnePow : ℤ) • (vAlg R).d (hDiff0Cocycle R D H PUnit.unit c) =
      ((-1 : ℤ).negOnePow : ℤ) • ∑ a : Fin 17, hDiff0Cocycle R D H PUnit.unit a *
        p1VDrinDelta R (.inl 8) a c := by
  let ψ0 : Fin 17 → (vAlg R).A := fun a ↦ ∑ p : PredRm1Idx, eH0 R D H p * predJ0Row R D p a
  have hdψ0 : (vAlg R).d (ψ0 c) =
      (∑ p : PredRm1Idx, eH0 R D H p * predJ0Cocycle R D p c) -
        ∑ a : Fin 17, ψ0 a * p1V R (tri2_1Del R a c) := by
    dsimp only [ψ0]; rw [map_sum]
    have hstep : ∀ p : PredRm1Idx, (vAlg R).d (eH0 R D H p * predJ0Row R D p c) =
        (∑ q : PredRm1Idx, eH0 R D H q * predRm1Delta R D q p * predJ0Row R D p c) +
          eH0 R D H p * (((p.deg).negOnePow : ℤ) • (vAlg R).d (predJ0Row R D p c)) := fun p ↦ by
      rw [DGA.leibniz_left (vAlg R) (eH0_spec R D H p).mem, eH0_d R D H p, Finset.sum_mul,
        ← mul_smul_comm]
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_add,
      predJ0Row_d_all R D, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]; simp_rw [Finset.sum_mul, mul_assoc]
  have hL : (∑ j : Unit, (unitCol R 1).δ PUnit.unit j * hDiff0Cocycle R D H j c) +
      (((unitCol R 1).deg PUnit.unit).negOnePow : ℤ) • (vAlg R).d (hDiff0Cocycle R D H PUnit.unit c) =
      (vAlg R).d (ψ0 c) - (vAlg R).d (hDiff0Beta R D H c) := by
    simp only [unitCol, zero_mul, Finset.sum_const_zero, zero_add, np_0_j, one_zsmul]
    exact vd_sub R _ _
  have hR : ((-1 : ℤ).negOnePow : ℤ) • ∑ a : Fin 17, hDiff0Cocycle R D H PUnit.unit a *
      p1VDrinDelta R (.inl 8) a c =
      (∑ a : Fin 17, hDiff0Beta R D H a * p1V R (tri2_1Del R a c)) -
        ∑ a : Fin 17, ψ0 a * p1V R (tri2_1Del R a c) := by
    rw [np_m1_j, neg_one_zsmul]
    change -(∑ a : Fin 17, (ψ0 a - hDiff0Beta R D H a) * p1V R (tri2_1Del R a c)) = _
    simp only [sub_mul, Finset.sum_sub_distrib, neg_sub]
  rw [hL, hdψ0, hR]
  suffices hβ : (vAlg R).d (hDiff0Beta R D H c) =
      (∑ p : PredRm1Idx, eH0 R D H p * predJ0Cocycle R D p c) -
        ∑ a : Fin 17, hDiff0Beta R D H a * p1V R (tri2_1Del R a c) by
    rw [hβ]; abel
  let hy := hDiff1Row R D H ⟨.p1y, rfl⟩
  let hx := hDiff1Row R D H ⟨.p1x, rfl⟩
  have hdy : ∀ m : Fin 12, 1 ≤ m.1 → m.1 ≤ 10 →
      (vAlg R).d (hy m) = (∑ r : R0Idx, pVal R (predH1 R D H) .p1y r.1 * predJ1Row R r m) -
        hDiff1E R D ⟨.p1y, rfl⟩ m + hDiff1Y R D H * p1V R (tri2_0In R m.1) := fun m h1 h2 ↦ by
    have h := hDiff1Row_d R D H ⟨.p1y, rfl⟩ m
    rw [sum_p1Gen] at h
    have hs : ∑ a : Fin 12, hy a * p1V R (tri2_0Del R a m) = hDiff1Y R D H * p1V R (tri2_0In R m.1) := by
      rw [Finset.sum_eq_single 0 (fun a _ ha ↦ by
        have ha0 : a.1 ≠ 0 := fun h' ↦ ha (Fin.ext h')
        have hm11 : m.1 ≠ 11 := by omega
        rw [show tri2_0Del R a m = 0 by change (if a.1 = 0 ∧ m.1 = 11 then _ else if a.1 = 0 then _ else if m.1 = 11 then _ else 0) = 0; simp [ha0, hm11], p1V_zero, mul_zero]) (by simp)]
      congr 2; change (if 0 = 0 ∧ m.1 = 11 then _ else if 0 = 0 then tri2_0In R m.1 else _) = _
      simp [show m.1 ≠ 11 by omega]
    have hm0 : m.1 ≠ 0 := by omega
    have hm11 : m.1 ≠ 11 := by omega
    simpa [p1PredDelta, PredIdx.deg, np_0_j, tri2_0DiffCocycle, hm0, hm11, hs, hy] using h
  have hdx : ∀ m : Fin 12, 1 ≤ m.1 → m.1 ≤ 10 →
      (vAlg R).d (hx m) = (∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * predJ1Row R r m) -
        hDiff1E R D ⟨.p1x, rfl⟩ m + hDiff1X R D H * p1V R (tri2_0In R m.1) := fun m h1 h2 ↦ by
    have h := hDiff1Row_d R D H ⟨.p1x, rfl⟩ m
    rw [sum_p1Gen] at h
    have hs : ∑ a : Fin 12, hx a * p1V R (tri2_0Del R a m) = hDiff1X R D H * p1V R (tri2_0In R m.1) := by
      rw [Finset.sum_eq_single 0 (fun a _ ha ↦ by
        have ha0 : a.1 ≠ 0 := fun h' ↦ ha (Fin.ext h')
        have hm11 : m.1 ≠ 11 := by omega
        rw [show tri2_0Del R a m = 0 by change (if a.1 = 0 ∧ m.1 = 11 then _ else if a.1 = 0 then _ else if m.1 = 11 then _ else 0) = 0; simp [ha0, hm11], p1V_zero, mul_zero]) (by simp)]
      congr 2; change (if 0 = 0 ∧ m.1 = 11 then _ else if 0 = 0 then tri2_0In R m.1 else _) = _
      simp [show m.1 ≠ 11 by omega]
    have hm0 : m.1 ≠ 0 := by omega
    have hm11 : m.1 ≠ 11 := by omega
    simpa [p1PredDelta, PredIdx.deg, np_0_j, tri2_0DiffCocycle, hm0, hm11, hs, hx] using h
  have hsum17 : ∀ g : Fin 17 → (vAlg R).A,
      ∑ a : Fin 17, g a = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 +
        g 11 + g 12 + g 13 + g 14 + g 15 + g 16 := fun g ↦ by
    simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
  have hr0r_zero : ∀ f : R1Idx → (vAlg R).A, f ⟨.r1a 2, rfl⟩ = 0 → f ⟨.r1b 0, rfl⟩ = 0 →
      ∑ s : R1Idx, eH0 R D H (.r0r s) * f s = 0 := fun f ha hb ↦
    Finset.sum_eq_zero fun s _ ↦ by
      by_cases hsa : s.1 = .r1a 2
      · rw [show s = ⟨.r1a 2, rfl⟩ from Subtype.ext hsa, ha, mul_zero]
      · by_cases hsb : s.1 = .r1b 0
        · rw [show s = ⟨.r1b 0, rfl⟩ from Subtype.ext hsb, hb, mul_zero]
        · have : pVal R (predH0 R D) .p0 s.1 = 0 := by
            unfold predH0; simp only [pVal_add, val_pSingle, hsa, hsb, and_false, ↓reduceIte, add_zero]
          simp [eH0, this]
  have hr0r_a2 : ∑ s : R1Idx, eH0 R D H (.r0r s) * (if s.1 = .r1a 2 then -eV R 4 else 0) = -D.inf.p0.h₁ := by
    rw [sum_r1Idx_single ⟨.r1a 2, rfl⟩ _ fun s hs ↦ by rw [ite_eq_right hs, mul_zero], ite_eq_left rfl]
    change (-pVal R (predH0 R D) .p0 (.r1a 2)) * (-eV R 4) = _
    rw [neg_mul_neg]; unfold predH0
    simp only [pVal_add, val_pSingle, reduceCtorEq, and_false, and_self, ↓reduceIte, add_zero,
      PredIdx.base, mul_neg, neg_mul, D.inf.p0.h₁_spec.left, D.inf.p0.h₁_spec.right]
  have hr0r_b0 : ∑ s : R1Idx, eH0 R D H (.r0r s) * (if s.1 = .r1b 0 then -eV R 4 else 0) = D.zero.p1.h₁ := by
    rw [sum_r1Idx_single ⟨.r1b 0, rfl⟩ _ fun s hs ↦ by rw [ite_eq_right hs, mul_zero], ite_eq_left rfl]
    change (-pVal R (predH0 R D) .p0 (.r1b 0)) * (-eV R 4) = _
    rw [neg_mul_neg]; unfold predH0
    simp only [pVal_add, val_pSingle, reduceCtorEq, and_false, and_self, ↓reduceIte, zero_add,
      PredIdx.base, D.zero.p1.h₁_spec.left, D.zero.p1.h₁_spec.right]
  by_cases hc16 : c = 16
  · subst hc16
    have hdy11 : (vAlg R).d (hy 11) =
        (∑ r : R0Idx, pVal R (predH1 R D H) .p1y r.1 * predJ1Row R r 11) +
          hDiff1Y R D H * p1V R (ar2 R) +
          ∑ m : Fin 12, hy m * (if 1 ≤ m.1 ∧ m.1 ≤ 10 then p1V R (tri2_0Out R m.1) else 0) := by
      have h := hDiff1Row_d R D H ⟨.p1y, rfl⟩ 11; rw [sum_p1Gen] at h
      have hs : ∑ m : Fin 12, hy m * p1V R (tri2_0Del R m 11) =
          hDiff1Y R D H * p1V R (ar2 R) +
          ∑ m : Fin 12, hy m * (if 1 ≤ m.1 ∧ m.1 ≤ 10 then p1V R (tri2_0Out R m.1) else 0) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun m : Fin 12 ↦ hy m * (if 1 ≤ m.1 ∧ m.1 ≤ 10 then p1V R (tri2_0Out R m.1) else 0)),
          ite_eq_right (by decide), mul_zero, zero_add]
        refine congrArg (hDiff1Y R D H * p1V R (ar2 R) + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
        refine congrArg (hy m.succ * ·) ?_
        have hmlt := m.isLt
        by_cases hm11 : m.succ.1 = 11
        · rw [ite_eq_right (by omega), show tri2_0Del R m.succ 11 = 0 by
            unfold tri2_0Del p1TestTri2_0 mkP1Test
            simp only [hm11, fin12_val_j, Nat.reduceEqDiff, false_and, ↓reduceIte, tri2_0Out], p1V_zero]
        · rw [ite_eq_left (by simp only [Fin.val_succ] at hm11 ⊢; omega)]
          exact congrArg (p1V R) (by
            unfold tri2_0Del p1TestTri2_0 mkP1Test
            simp only [show m.succ.1 ≠ 0 by simp only [Fin.val_succ]; omega, fin12_val_j, false_and, ↓reduceIte])
      simpa [p1PredDelta, PredIdx.deg, np_0_j, tri2_0DiffCocycle, fin12_val_j, hs, hy, add_assoc] using h
    have hdx11 : (vAlg R).d (hx 11) =
        (∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * predJ1Row R r 11) +
          hDiff1X R D H * p1V R (ar2 R) +
          ∑ m : Fin 12, hx m * (if 1 ≤ m.1 ∧ m.1 ≤ 10 then p1V R (tri2_0Out R m.1) else 0) := by
      have h := hDiff1Row_d R D H ⟨.p1x, rfl⟩ 11; rw [sum_p1Gen] at h
      have hs : ∑ m : Fin 12, hx m * p1V R (tri2_0Del R m 11) =
          hDiff1X R D H * p1V R (ar2 R) +
          ∑ m : Fin 12, hx m * (if 1 ≤ m.1 ∧ m.1 ≤ 10 then p1V R (tri2_0Out R m.1) else 0) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun m : Fin 12 ↦ hx m * (if 1 ≤ m.1 ∧ m.1 ≤ 10 then p1V R (tri2_0Out R m.1) else 0)),
          ite_eq_right (by decide), mul_zero, zero_add]
        refine congrArg (hDiff1X R D H * p1V R (ar2 R) + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
        refine congrArg (hx m.succ * ·) ?_
        have hmlt := m.isLt
        by_cases hm11 : m.succ.1 = 11
        · rw [ite_eq_right (by omega), show tri2_0Del R m.succ 11 = 0 by
            unfold tri2_0Del p1TestTri2_0 mkP1Test
            simp only [hm11, fin12_val_j, Nat.reduceEqDiff, false_and, ↓reduceIte, tri2_0Out], p1V_zero]
        · rw [ite_eq_left (by simp only [Fin.val_succ] at hm11 ⊢; omega)]
          exact congrArg (p1V R) (by
            unfold tri2_0Del p1TestTri2_0 mkP1Test
            simp only [show m.succ.1 ≠ 0 by simp only [Fin.val_succ]; omega, fin12_val_j, false_and, ↓reduceIte])
      simpa [p1PredDelta, PredIdx.deg, np_0_j, tri2_0DiffCocycle, fin12_val_j, hs, hx, add_assoc] using h
    have hqr1 : ∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * (if r.1 = .r0qr 1 then -eV R 7 else 0) =
        -(p1V R (qp12 R) - D.zero.p1.h₁ * p1V R (at_ R * aq1R R 0)) := by
      rw [sum_r0Idx_single ⟨.r0qr 1, rfl⟩ _ fun r hr ↦ by rw [ite_eq_right hr, mul_zero],
        ite_eq_left rfl, mul_neg]
      have h' := pVal_predH1_r0_eq R D H ⟨.p1x, rfl⟩ ⟨.r0qr 1, rfl⟩
      dsimp only [predH1RRx] at h'
      rw [h']; exact congrArg Neg.neg (((VSpec.ofHS (hs_qp12 R)).sub
        (D.zero.p1.h₁_spec.mul (VSpec.ofHS ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl))))).right)
    have hsum12 : ∀ g : Fin 12 → (vAlg R).A,
        ∑ m : Fin 12, g m = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 :=
      fun g ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
    have hterm : ∀ m : Fin 12, 1 ≤ m.1 → m.1 ≤ 10 →
        (vAlg R).d (hx m * p1V R (tri2Corr16 R m.1)) =
          (vAlg R).d (hx m) * p1V R (tri2Corr16 R m.1) + hx m * (vAlg R).d (p1V R (tri2Corr16 R m.1)) :=
      fun m h1 h2 ↦ by
        have hm := (hDiff1Row_mid_spec R D H ⟨.p1x, rfl⟩ rfl rfl m h1 h2).mem
        rw [DGA.leibniz_left (vAlg R) hm, show ((-2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul]
    have hd_corr : ∀ m : Fin 12, (vAlg R).d (p1V R (tri2Corr16 R m.1)) = p1V R (dP1 R (tri2Corr16 R m.1)) :=
      fun m ↦ p1V_d R _
    change (vAlg R).d (hy 11 * p1V R (xQ R) - hx 11 * p1V R (yQ R) +
      ∑ c : Fin 12, hx c * p1V R (tri2Corr16 R c.1)) = _
    have hr0r_16 : ∑ s : R1Idx, eH0 R D H (.r0r s) * predJ0Cocycle R D (.r0r s) 16 = 0 :=
      hr0r_zero (fun s ↦ predJ0Cocycle R D (.r0r s) 16) rfl rfl
    rw [vd_add, vd_sub,
      vd_mul_rcl R (hDiff1Row_spec R D H ⟨.p1y, rfl⟩ 11).mem (VClosed0.ofC0 (c0_xQ R)).closed,
      vd_mul_rcl R (hDiff1Row_spec R D H ⟨.p1x, rfl⟩ 11).mem (VClosed0.ofC0 (c0_yQ R)).closed,
      map_sum, sum_predRm1Idx, hr0r_16, add_zero, hsum17, hsum12]
    have hdy11' : (vAlg R).d (hDiff1Row R D H ⟨.p1y, rfl⟩ 11) = _ := hdy11
    have hdx11' : (vAlg R).d (hDiff1Row R D H ⟨.p1x, rfl⟩ 11) = _ := hdx11
    rw [hdy11', hdx11']
    simp only [
      hterm 1 (by decide) (by decide), hterm 2 (by decide) (by decide),
      hterm 4 (by decide) (by decide), hterm 5 (by decide) (by decide),
      hterm 7 (by decide) (by decide), hterm 8 (by decide) (by decide),
      hterm 9 (by decide) (by decide),
      hdx 1 (by decide) (by decide), hdx 2 (by decide) (by decide),
      hdx 4 (by decide) (by decide), hdx 5 (by decide) (by decide),
      hdx 7 (by decide) (by decide), hdx 8 (by decide) (by decide),
      hdx 9 (by decide) (by decide),
      hd_corr]
    have ht := c0_t (withPin := true) R
    simp only [predJ0Cocycle, eH0, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      hqr1, hsum12, hDiff0Beta, tri2In1Map, tri2In2Map, hDiff1E,
      tri2_1Del, tri2_1Out, tri2_1Corr2, tri2_0In, tri2_0Out, tri2Corr16, qp12,
      dp_c0_m R ht, map_neg, dp_pA, p1LabelBoundary,
      fin12_val_j, fin17_val_j, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
      Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, ↓reduceDIte, and_self, and_false, false_and, true_and,
      p1V_zero, p1V_add, p1V_sub, p1V_neg, p1V_mul, zero_mul, mul_zero, vd_zero,
      add_mul, sub_mul, mul_sub, neg_mul, neg_add, neg_neg, zero_add, add_zero,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    abel
  have hdy' : ∀ k : ℕ, (h1 : 1 ≤ k) → (h2 : k ≤ 10) →
      (vAlg R).d (hDiff1Row R D H ⟨.p1y, rfl⟩ ⟨k, by omega⟩) =
        (∑ r : R0Idx, pVal R (predH1 R D H) .p1y r.1 * predJ1Row R r ⟨k, by omega⟩) -
          hDiff1E R D ⟨.p1y, rfl⟩ ⟨k, by omega⟩ + hDiff1Y R D H * p1V R (tri2_0In R k) :=
      fun k h1 h2 ↦ hdy ⟨k, by omega⟩ h1 h2
  have hdx' : ∀ k : ℕ, (h1 : 1 ≤ k) → (h2 : k ≤ 10) →
      (vAlg R).d (hDiff1Row R D H ⟨.p1x, rfl⟩ ⟨k, by omega⟩) =
        (∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * predJ1Row R r ⟨k, by omega⟩) -
          hDiff1E R D ⟨.p1x, rfl⟩ ⟨k, by omega⟩ + hDiff1X R D H * p1V R (tri2_0In R k) :=
      fun k h1 h2 ↦ hdx ⟨k, by omega⟩ h1 h2
  have hr0r_a0 : ∑ s : R1Idx, eH0 R D H (.r0r s) * (if s.1 = .r1a 0 then -eV R 4 else 0) = 0 := hr0r_zero _ rfl rfl
  have hr0r_a1 : ∑ s : R1Idx, eH0 R D H (.r0r s) * (if s.1 = .r1a 1 then -eV R 4 else 0) = 0 := hr0r_zero _ rfl rfl
  have hr0r_b1 : ∑ s : R1Idx, eH0 R D H (.r0r s) * (if s.1 = .r1b 1 then -eV R 4 else 0) = 0 := hr0r_zero _ rfl rfl
  have hr0r_b2 : ∑ s : R1Idx, eH0 R D H (.r0r s) * (if s.1 = .r1b 2 then -eV R 4 else 0) = 0 := hr0r_zero _ rfl rfl
  have hr0r_c0 : ∑ s : R1Idx, eH0 R D H (.r0r s) * (if s.1 = .r1c 0 then -eV R 4 else 0) = 0 := hr0r_zero _ rfl rfl
  have hr0r_c1 : ∑ s : R1Idx, eH0 R D H (.r0r s) * (if s.1 = .r1c 1 then -eV R 4 else 0) = 0 := hr0r_zero _ rfl rfl
  have hr0r_c2 : ∑ s : R1Idx, eH0 R D H (.r0r s) * (if s.1 = .r1c 2 then -eV R 4 else 0) = 0 := hr0r_zero _ rfl rfl
  have hr0r_c3 : ∑ s : R1Idx, eH0 R D H (.r0r s) * (if s.1 = .r1c 3 then -eV R 4 else 0) = 0 := hr0r_zero _ rfl rfl
  have hdel3 : ∀ (cn : ℕ) (hcn : cn < 17), 3 ≤ cn → cn ≤ 15 →
      ∑ a : Fin 17, hDiff0Beta R D H a * p1V R (tri2_1Del R a ⟨cn, hcn⟩) =
        p1V R (ah1 R) * p1V R (tri2_1In0 R cn) + hDiff1Y R D H * p1V R (tri2_1In1 R cn) -
          hDiff1X R D H * p1V R (tri2_1In2 R cn) := by
    intro cn hcn h1 h2
    have h0 : ∀ a : Fin 17, a ≠ 0 → a ≠ 1 → a ≠ 2 →
        hDiff0Beta R D H a * p1V R (tri2_1Del R a ⟨cn, hcn⟩) = 0 := fun a h0' h1' h2' ↦ by
      have ha0 : a.1 ≠ 0 := fun h ↦ h0' (Fin.ext h)
      have ha1 : a.1 ≠ 1 := fun h ↦ h1' (Fin.ext h)
      have ha2 : a.1 ≠ 2 := fun h ↦ h2' (Fin.ext h)
      have hcn16 : cn ≠ 16 := by omega
      rw [show tri2_1Del R a ⟨cn, hcn⟩ = 0 by
        unfold tri2_1Del; simp only [Fin.val_mk, ha0, ha1, ha2, hcn16, false_and, and_false, ↓reduceIte],
        p1V_zero, mul_zero]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Finset.sum_eq_zero (fun a _ ↦ h0 a.succ.succ.succ
        (fun h ↦ by have := congrArg Fin.val h; simp [Fin.val_succ] at this)
        (fun h ↦ by have := congrArg Fin.val h; simp [Fin.val_succ] at this)
        (fun h ↦ by have := congrArg Fin.val h; simp [Fin.val_succ] at this)),
      add_zero]
    have hcn1 : cn ≠ 1 := by omega
    have hcn2 : cn ≠ 2 := by omega
    have hcn16 : cn ≠ 16 := by omega
    simp only [hDiff0Beta, tri2_1Del, Fin.isValue, Fin.val_zero, Fin.val_succ, Fin.val_mk,
      zero_add, Nat.reduceAdd,
      h1, h2, hcn1, hcn2, hcn16, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte,
      neg_mul, ← sub_eq_add_neg, add_sub_assoc]
  have hmid : ∀ (cn : ℕ) (hcn : cn < 17), 3 ≤ cn → cn ≤ 15 →
      (vAlg R).d (hDiff0Beta R D H ⟨cn, hcn⟩) =
        (∑ p : PredRm1Idx, eH0 R D H p * predJ0Cocycle R D p ⟨cn, hcn⟩) -
          ∑ a : Fin 17, hDiff0Beta R D H a * p1V R (tri2_1Del R a ⟨cn, hcn⟩) := by
    intro cn hcn h1 h2
    rw [hdel3 cn hcn h1 h2, sum_predRm1Idx]
    have hmid_y : ∀ (cn : ℕ) (hcn : cn < 17), 3 ≤ cn → cn ≤ 15 →
        (vAlg R).d (hDiff0Beta R D H ⟨cn, hcn⟩) =
        (if hm : 1 ≤ tri2In1Map cn ∧ tri2In1Map cn ≤ 10 then
          -((∑ r : R0Idx, pVal R (predH1 R D H) .p1y r.1 * predJ1Row R r ⟨tri2In1Map cn, by omega⟩) -
            hDiff1E R D ⟨.p1y, rfl⟩ ⟨tri2In1Map cn, by omega⟩ + hDiff1Y R D H * p1V R (tri2_0In R (tri2In1Map cn)))
         else 0) +
        (if hm : 1 ≤ tri2In2Map cn ∧ tri2In2Map cn ≤ 10 then
          (∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * predJ1Row R r ⟨tri2In2Map cn, by omega⟩) -
            hDiff1E R D ⟨.p1x, rfl⟩ ⟨tri2In2Map cn, by omega⟩ + hDiff1X R D H * p1V R (tri2_0In R (tri2In2Map cn))
         else 0) := by
      intro k hk hk1 hk2
      have hbd : hDiff0Beta R D H ⟨k, hk⟩ =
          (if hm : 1 ≤ tri2In1Map k ∧ tri2In1Map k ≤ 10 then -hy ⟨tri2In1Map k, by omega⟩ else 0) +
          (if hm : 1 ≤ tri2In2Map k ∧ tri2In2Map k ≤ 10 then hx ⟨tri2In2Map k, by omega⟩ else 0) := by
        interval_cases k <;> rfl
      rw [hbd, vd_add]
      congr 1
      · split_ifs with hm
        · rw [vd_neg, hdy ⟨tri2In1Map k, by omega⟩ hm.1 hm.2]
        · exact vd_zero R
      · split_ifs with hm
        · exact hdx ⟨tri2In2Map k, by omega⟩ hm.1 hm.2
        · exact vd_zero R
    have hsum_y : ∑ p : R0Idx, eH0 R D H (.r0y p) * predJ0Cocycle R D (.r0y p) ⟨cn, hcn⟩ =
        if hm : 1 ≤ tri2In1Map cn ∧ tri2In1Map cn ≤ 10 then
          -(∑ r : R0Idx, pVal R (predH1 R D H) .p1y r.1 * predJ1Row R r ⟨tri2In1Map cn, by omega⟩)
        else 0 := by
      interval_cases cn <;> first | exact Finset.sum_eq_zero fun _ _ ↦ mul_zero _ |
        (simp only [eH0, predJ0Cocycle, tri2In1Map, Fin.val_mk, mul_neg, Finset.sum_neg_distrib,
          Nat.reduceLeDiff, and_self, ↓reduceDIte]; rfl)
    have hsum_x : ∑ p : R0Idx, eH0 R D H (.r0x p) * predJ0Cocycle R D (.r0x p) ⟨cn, hcn⟩ =
        if hm : 1 ≤ tri2In2Map cn ∧ tri2In2Map cn ≤ 10 then
          ∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * predJ1Row R r ⟨tri2In2Map cn, by omega⟩
        else 0 := by
      interval_cases cn <;> first | exact Finset.sum_eq_zero fun _ _ ↦ mul_zero _ |
        (simp only [eH0, predJ0Cocycle, tri2In2Map, Fin.val_mk, Nat.reduceLeDiff, and_self, ↓reduceDIte]; rfl)
    have hsum_r : ∑ s : R1Idx, eH0 R D H (.r0r s) * predJ0Cocycle R D (.r0r s) ⟨cn, hcn⟩ =
        match cn with | 5 => -D.inf.p0.h₁ | 8 => D.zero.p1.h₁ | _ => 0 := by
      interval_cases cn
      · exact hr0r_a0
      · exact hr0r_a1
      · exact hr0r_a2
      · exact Finset.sum_eq_zero fun _ _ ↦ mul_zero _
      · exact Finset.sum_eq_zero fun _ _ ↦ mul_zero _
      · exact hr0r_b0
      · exact hr0r_b1
      · exact hr0r_b2
      · exact hr0r_c0
      · exact hr0r_c1
      · exact hr0r_c2
      · exact hr0r_c3
      · exact Finset.sum_eq_zero fun _ _ ↦ mul_zero _
    have hrem : (if hm : 1 ≤ tri2In1Map cn ∧ tri2In1Map cn ≤ 10 then hDiff1E R D ⟨.p1y, rfl⟩ ⟨tri2In1Map cn, by omega⟩ else 0) -
        (if hm : 1 ≤ tri2In2Map cn ∧ tri2In2Map cn ≤ 10 then hDiff1E R D ⟨.p1x, rfl⟩ ⟨tri2In2Map cn, by omega⟩ else 0) =
        (match cn with | 5 => -D.inf.p0.h₁ | 8 => D.zero.p1.h₁ | _ => 0) - p1V R (ah1 R) * p1V R (tri2_1In0 R cn) := by
      interval_cases cn <;> simp only [tri2In1Map, tri2In2Map, hDiff1E, tri2_1In0,
        Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceDIte, Fin.val_mk,
        p1V_zero, p1V_neg, p1V_sub, p1V_mul, mul_zero, mul_neg, neg_mul, sub_zero, zero_sub, neg_neg, mul_assoc] <;> abel
    have hiy : (if hm : 1 ≤ tri2In1Map cn ∧ tri2In1Map cn ≤ 10 then tri2_0In (withPin := true) R (tri2In1Map cn) else 0) =
        tri2_1In1 R cn := by interval_cases cn <;> rfl
    have hix : (if hm : 1 ≤ tri2In2Map cn ∧ tri2In2Map cn ≤ 10 then tri2_0In (withPin := true) R (tri2In2Map cn) else 0) =
        tri2_1In2 R cn := by interval_cases cn <;> rfl
    rw [hmid_y cn hcn h1 h2, hsum_x, hsum_y, hsum_r, ← hiy, ← hix]
    have hrem' := eq_add_of_sub_eq hrem.symm
    rw [hrem']
    have hcancel : ∀ {G : Type} [AddCommGroup G] (sy ey iy sx ex ix h : G),
        -(sy - ey + iy) + (sx - ex + ix) = sx + -sy + (ey - ex + h) - (h + iy - ix) :=
      fun _ _ _ _ _ _ _ ↦ by abel
    split_ifs
    · exact hcancel _ _ _ _ _ _ _
    · simpa only [p1V_zero, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using hcancel (G := (vAlg R).A) _ _ _ 0 0 0 _
    · simpa only [p1V_zero, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using hcancel (G := (vAlg R).A) 0 0 0 _ _ _ _
    · simpa only [p1V_zero, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using hcancel (G := (vAlg R).A) 0 0 0 0 0 0 _
  rcases c with ⟨cn, hcn⟩
  have hc16' : cn ≠ 16 := fun h ↦ hc16 (Fin.ext h)
  by_cases h3 : 3 ≤ cn
  · exact hmid cn hcn h3 (by omega)
  interval_cases cn
  · simp [hDiff0Beta, sum_predRm1Idx, predJ0Cocycle, hsum17, tri2_1Del,
      (VClosed0.ofC0 (c0_h1 R)).closed, p1V_zero]
  · simp only [hDiff0Beta, hDiff1Y_d, sum_predRm1Idx, eH0, predJ0Cocycle, hsum17, tri2_1Del,
      mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero, p1V_zero, p1V_mul,
      ↓reduceIte, fin17_val_j, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and,
      true_and, and_true]
  · simp only [hDiff0Beta, vd_neg, hDiff1X_d, sum_predRm1Idx, eH0, predJ0Cocycle, hsum17, tri2_1Del,
      mul_neg, Finset.sum_neg_distrib, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      p1V_zero, p1V_neg, p1V_mul, ↓reduceIte, fin17_val_j, Nat.reduceEqDiff, Nat.reduceLeDiff,
      and_self, and_false, false_and, true_and, and_true]
    abel

lemma hDiff0Row_spec (b : Fin 17) :
    VSpec R 1 (p1VV R (.inl 8) b) (-2 + p1VDeg R (.inl 8) b) (hDiff0Row R D H b) :=
  ((drinRowContract_spec (T := unitCol R 1) (k := .inl 8) (q := -1) (hDiff0Cocycle_spec R D H) () b).neg).cast_deg
    (by dsimp only [unitCol]; ring)

lemma hDiff0_spec : VSpec R 1 2 (-1) (hDiff0 R D H) :=
  ((drinRowContract_spec (T := unitCol R 1) (k := .inl 8) (q := -1) (hDiff0Cocycle_spec R D H) PUnit.unit ⟨0, show 0 < 17 by decide⟩).neg).cast_deg
    (by change (-1 : ℤ) - 1 + 1 - 0 = -1; omega)

lemma hDiff0Y_spec : VSpec R 1 3 (-2) (hDiff0Y R D H) :=
  ((drinRowContract_spec (T := unitCol R 1) (k := .inl 8) (q := -1) (hDiff0Cocycle_spec R D H) PUnit.unit ⟨1, show 1 < 17 by decide⟩).neg).cast_deg
    (by change (-1 : ℤ) - 1 + 0 - 0 = -2; omega)

lemma hDiff0X_spec : VSpec R 1 3 (-2) (hDiff0X R D H) :=
  ((drinRowContract_spec (T := unitCol R 1) (k := .inl 8) (q := -1) (hDiff0Cocycle_spec R D H) PUnit.unit ⟨2, show 2 < 17 by decide⟩).neg).cast_deg
    (by change (-1 : ℤ) - 1 + 0 - 0 = -2; omega)

lemma hDiff0Row_d (b : Fin 17) :
    (vAlg R).d (hDiff0Row R D H b) =
      hDiff0Cocycle R D H PUnit.unit b + ∑ c : Fin 17, hDiff0Row R D H c * p1V R (tri2_1Del R c b) := by
  have h := drinRowContract_eq (T := unitCol R 1) (k := .inl 8) (q := -1)
    (hDiff0Cocycle_spec R D H) (hDiff0Cocycle_d R D H) PUnit.unit b
  simp only [unitCol, zero_mul, Finset.sum_const_zero, zero_add, np_0_j, np_m1_j,
    one_zsmul, neg_one_zsmul] at h
  dsimp only [hDiff0Row]; simp only [vd_neg, neg_mul, Finset.sum_neg_distrib]
  have hfin : ∀ {G : Type} [AddCommGroup G] {x s d : G}, x = s + -d → -d = x + -s := fun h' ↦ by rw [h']; abel
  exact hfin h

lemma hDiff0_d :
    (vAlg R).d (hDiff0 R D H) =
      (∑ p : PredRm1Idx, eH0 R D H p * predJ0 R D p) - p1V R (ah1 R) := by
  have h := hDiff0Row_d R D H 0
  have hs : ∑ c : Fin 17, hDiff0Row R D H c * p1V R (tri2_1Del R c 0) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      rw [show tri2_1Del R c 0 = 0 by unfold tri2_1Del; simp only [Fin.isValue, Fin.val_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, false_and, and_false, ↓reduceIte], p1V_zero, mul_zero]
  rw [hs, add_zero] at h; exact h

lemma hDiff0Y_d :
    (vAlg R).d (hDiff0Y R D H) =
      (∑ p : PredRm1Idx, eH0 R D H p * predJY R D p) - hDiff1Y R D H + hDiff0 R D H * p1V R (yR R) := by
  have h := hDiff0Row_d R D H 1
  have hs : ∑ c : Fin 17, hDiff0Row R D H c * p1V R (tri2_1Del R c 1) = hDiff0 R D H * p1V R (yR R) := by
    rw [Finset.sum_eq_single 0 (fun c _ hc ↦ by
      rw [show tri2_1Del R c 1 = 0 by unfold tri2_1Del; simp [show c.1 ≠ 0 from fun h' ↦ hc (Fin.ext h')],
        p1V_zero, mul_zero]) (by simp)]
    rfl
  rw [hs] at h; exact h

lemma hDiff0X_d :
    (vAlg R).d (hDiff0X R D H) =
      (∑ p : PredRm1Idx, eH0 R D H p * predJX R D p) + hDiff1X R D H - hDiff0 R D H * p1V R (xR R) := by
  have h := hDiff0Row_d R D H 2
  have hs : ∑ c : Fin 17, hDiff0Row R D H c * p1V R (tri2_1Del R c 2) = -(hDiff0 R D H * p1V R (xR R)) := by
    rw [Finset.sum_eq_single 0 (fun c _ hc ↦ by
      rw [show tri2_1Del R c 2 = 0 by unfold tri2_1Del; simp [show c.1 ≠ 0 from fun h' ↦ hc (Fin.ext h')],
        p1V_zero, mul_zero]) (by simp)]
    change hDiff0 R D H * p1V R (-xR R) = _; rw [p1V_neg, mul_neg]
  rw [hs] at h; change _ = (_ - (-hDiff1X R D H)) + _ at h; rw [sub_neg_eq_add, ← sub_eq_add_neg] at h
  exact h

end HDiff0

/-! ## Section 4: `iotaDiff1 : predIota01 .p0 * j₁ ≈ aiota1` via `Tri2_0` -/

section IotaDiff1

variable (R : Type) [CommRing R] (D : PredData R) (I : PredIotaData R D)

def iotaDiff1E (_ : PUnit) (c : Fin 12) : (vAlg R).A :=
  match c.1 with
  | 2 => -D.inf.wSecond.h₁
  | 3 => -D.inf.wFirst.h₁
  | 4 => -D.zero.u.h₁
  | 6 => -D.inf.u.h₁
  | 9 => -(hc2Null R).h₁
  | 10 => -(hc3Null R D.inf.p0).h₁
  | _ => 0

lemma pVal_predIota01_r0 (r : R0Idx) :
    pVal R (predIota01 R D I) .p0 r.1 = match r.1 with
      | .r0a 0 => p1V R (w0 R) | .r0b 0 => p1V R (u1 R)
      | .r0c 0 => p1V R (c0i R) | .r0c 1 => p1V R (c1i R)
      | .r0q 1 => ioQ1 R D
      | .r0q 0 => eV R 1 * ioQ0 R D I * eV R 6
      | .r0q 2 => eV R 1 * ioQ2 R D I * eV R 6
      | .r0qr 0 => eV R 1 * ioR0 R D I * eV R 7
      | .r0qr 1 => eV R 1 * ioR1 R D I * eV R 7
      | _ => 0 := by
  have he : ∀ {v : Fin 8} {d : ℤ} {x : (vAlg R).A}, VSpec R 1 v d x → eV R 1 * x * eV R v = x :=
    fun hx ↦ by rw [hx.left, hx.right]
  have hioQ1 : VSpec R 1 6 (-1) (ioQ1 R D) := by
    have ht := (c0_t (withPin := true) R).spec
    unfold ioQ1 io1Kx2
    refine ((VSpec.ofHS ((c0_iota1 R).spec.mul (HasSpec.ofLabel R .rel2 rfl))).sub
      ((D.zero.u.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 0)))).cast_deg (by ring))).sub ?_
    refine ((((D.inf.wSecond.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 1)))).add
      (D.inf.wFirst.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2))))).add
      (D.inf.u.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 2))))).sub
      ((hc2Null R).h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aV R 2))))).sub
      ((hc3Null R D.inf.p0).h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aV R 3))))
  unfold predIota01
  simp only [pVal_add, val_pSingle, PredIdx.base, true_and]
  rcases r with ⟨r, hr⟩
  cases r with
  | r0a k | r0b k | r0qr k =>
    fin_cases k <;> simp only [reduceCtorEq, ↓reduceIte, add_zero, zero_add, Fin.isValue, Fin.reduceEq,
      PredIdx.r0a.injEq, PredIdx.r0b.injEq, PredIdx.r0qr.injEq, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
    first | rfl | exact he (VSpec.ofC0 (c0_w0 R)) | exact he (VSpec.ofC0 (c0_u1 R))
  | r0c k =>
    fin_cases k <;> simp only [reduceCtorEq, ↓reduceIte, add_zero, zero_add, Fin.isValue, Fin.reduceEq,
      PredIdx.r0c.injEq, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
    first | rfl | exact he (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 0))) | exact he (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 1)))
  | r0q k =>
    fin_cases k <;> simp only [reduceCtorEq, ↓reduceIte, add_zero, zero_add, Fin.isValue, Fin.reduceEq,
      PredIdx.r0q.injEq, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
    first | rfl | exact he hioQ1
  | _ => simp [PredIdx.vert] at hr

/-- Full `Tri2_0` homotopy rows comparing `predIota01 .p0 * j₁` to `aiota1`. -/
def iotaDiff1Row (b : Fin 12) : (vAlg R).A :=
  tri2_0DiffRow R (fun (_ : PUnit) r ↦ pVal R (predIota01 R D I) .p0 r.1)
    (fun _ ↦ p1V R (aiota1 R)) (iotaDiff1E R D) PUnit.unit b

def iotaDiff1 : (vAlg R).A := iotaDiff1Row R D I 0

private lemma iotaDiff1_phi_spec (_ : PUnit) (r : R0Idx) :
    VSpec R 1 r.1.base (r.1.deg - (unitCol R 1).deg PUnit.unit) (pVal R (predIota01 R D I) .p0 r.1) :=
  ⟨((predIota01 R D I).cut .p0 r.1).1, ((predIota01 R D I).cut .p0 r.1).2,
   by have := predIota01_mem R D I .p0 r.1
      change pVal R (predIota01 R D I) .p0 r.1 ∈ (vAlg R).grading (0 + r.1.deg - 0) at this
      rwa [show 0 + r.1.deg - 0 = r.1.deg - 0 by omega] at this⟩

private lemma iotaDiff1_e_spec (_ : PUnit) (c : Fin 12) (h1 : 1 ≤ c.1) (h2 : c.1 ≤ 10) :
    VSpec R 1 4 (-1 - (unitCol R 1).deg PUnit.unit) (iotaDiff1E R D PUnit.unit c) := by
  rcases c with ⟨cn, hcn⟩
  interval_cases cn <;> dsimp only [iotaDiff1E, unitCol]
  all_goals first | exact VSpec.zero | exact D.inf.wSecond.h₁_spec.neg |
    exact D.inf.wFirst.h₁_spec.neg | exact D.zero.u.h₁_spec.neg | exact D.inf.u.h₁_spec.neg |
    exact (hc2Null R).h₁_spec.neg | exact (hc3Null R D.inf.p0).h₁_spec.neg

private lemma iotaDiff1_phi_d (_ : PUnit) (r : R0Idx) :
    (∑ j : PUnit, (unitCol R 1).δ PUnit.unit j * pVal R (predIota01 R D I) .p0 r.1) +
      (((unitCol R 1).deg PUnit.unit).negOnePow : ℤ) • (vAlg R).d (pVal R (predIota01 R D I) .p0 r.1) =
      ∑ s : R0Idx, pVal R (predIota01 R D I) .p0 s.1 * p1PredDelta R D s.1 r.1 := by
  simp only [unitCol, zero_mul, Finset.sum_const_zero, zero_add, np_0_j, one_zsmul]
  have h := congrArg (fun M ↦ pVal R M .p0 r.1) (pD_predIota01 R D I)
  change TwistEnd.val (p1PredData R D) (TwistEnd.dLin (p1PredData R D) (predIota01 R D I)) .p0 r.1 = 0 at h
  rw [TwistEnd.val_dLin_homog (p1PredData R D) (predIota01_mem R D I) .p0 r.1,
    show sgn (p1PredData R D) .p0 = 1 from rfl, np_0_j] at h
  simp only [one_zsmul] at h
  have hL0 : ∑ q : PredIdx, (p1PredData R D).δ .p0 q * TwistEnd.val (p1PredData R D) (predIota01 R D I) q r.1 = 0 :=
    Finset.sum_eq_zero fun q _ ↦ by rw [show (p1PredData R D).δ .p0 q = 0 from by cases q <;> rfl, zero_mul]
  have hR0 : ∑ s : R0Idx, pVal R (predIota01 R D I) .p0 s.1 * p1PredDelta R D s.1 r.1 =
      ∑ s : PredIdx, pVal R (predIota01 R D I) .p0 s * p1PredDelta R D s r.1 :=
    (sum_subtype_of_zero (fun s : PredIdx ↦ s.vert = 2)
      (fun s ↦ pVal R (predIota01 R D I) .p0 s * p1PredDelta R D s r.1) fun s hs ↦ by
        rw [p1PredDelta_vert R D s r.1 (r.2.symm ▸ hs), mul_zero]).symm
  rw [hL0, zero_add] at h; rw [hR0]; exact sub_eq_zero.mp h

private lemma iotaDiff1_e_d (_ : PUnit) (c : Fin 12) (h1 : 1 ≤ c.1) (h2 : c.1 ≤ 10) :
    (∑ j : PUnit, (unitCol R 1).δ PUnit.unit j * iotaDiff1E R D j c) +
      (((unitCol R 1).deg PUnit.unit).negOnePow : ℤ) • (vAlg R).d (iotaDiff1E R D PUnit.unit c) =
      (∑ r : R0Idx, pVal R (predIota01 R D I) .p0 r.1 * predJ1Cocycle R r c) -
        p1V R (aiota1 R) * p1V R (tri2_0In R c.1) := by
  simp only [unitCol, zero_mul, Finset.sum_const_zero, zero_add, np_0_j, one_zsmul]
  have hs : ∀ (a : PredIdx) (ha : a.vert = 2), a.base = 4 →
      (∀ r : R0Idx, r.1 ≠ a → predJ1Cocycle R r c = 0) →
      predJ1Cocycle R ⟨a, ha⟩ c = eV R 4 →
      ∑ r : R0Idx, pVal R (predIota01 R D I) .p0 r.1 * predJ1Cocycle R r c =
        pVal R (predIota01 R D I) .p0 a := fun a ha hb hne heq ↦ by
    rw [sum_r0Idx_single ⟨a, ha⟩ _ fun r hr ↦ by rw [hne r hr, mul_zero], heq, ← hb]
    exact ((predIota01 R D I).cut .p0 a).2
  have hz : ∀ (h0 : ∀ r : R0Idx, predJ1Cocycle R r c = 0),
      ∑ r : R0Idx, pVal R (predIota01 R D I) .p0 r.1 * predJ1Cocycle R r c = 0 := fun h0 ↦
    Finset.sum_eq_zero fun r _ ↦ by rw [h0 r, mul_zero]
  rcases c with ⟨cn, hcn⟩
  interval_cases cn
  · rw [hs (.r0a 0) rfl rfl (fun ⟨r, _⟩ h ↦ by cases r with | r0a k => (fin_cases k <;> first | exact absurd rfl h | rfl) | r0b k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => rfl) rfl,
      show pVal R (predIota01 R D I) .p0 (.r0a 0) = p1V R (w0 R) from pVal_predIota01_r0 R D I ⟨.r0a 0, rfl⟩]
    simp [iotaDiff1E, vd_zero, tri2_0In, w0, p1V_mul]
  · rw [hs (.r0a 1) rfl rfl (fun ⟨r, _⟩ h ↦ by cases r with | r0a k => (fin_cases k <;> first | exact absurd rfl h | rfl) | r0b k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => rfl) rfl,
      show pVal R (predIota01 R D I) .p0 (.r0a 1) = 0 from pVal_predIota01_r0 R D I ⟨.r0a 1, rfl⟩]
    simp [iotaDiff1E, vd_neg, D.inf.wSecond.dh₁, tri2_0In, w1, p1V_mul]
  · rw [hz (fun ⟨r, hr⟩ ↦ by cases r with | r0a k | r0b k | r0qr k => fin_cases k <;> rfl | r0c k | r0q k => fin_cases k <;> rfl | _ => simp [PredIdx.vert] at hr)]
    simp [iotaDiff1E, vd_neg, D.inf.wFirst.dh₁, tri2_0In, w2, p1V_mul]
  · rw [hz (fun ⟨r, hr⟩ ↦ by cases r with | r0a k | r0b k | r0qr k => fin_cases k <;> rfl | r0c k | r0q k => fin_cases k <;> rfl | _ => simp [PredIdx.vert] at hr)]
    simp [iotaDiff1E, vd_neg, D.zero.u.dh₁, tri2_0In, u0, p1V_mul]
  · rw [hs (.r0b 0) rfl rfl (fun ⟨r, _⟩ h ↦ by cases r with | r0b k => (fin_cases k <;> first | exact absurd rfl h | rfl) | r0a k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => rfl) rfl,
      show pVal R (predIota01 R D I) .p0 (.r0b 0) = p1V R (u1 R) from pVal_predIota01_r0 R D I ⟨.r0b 0, rfl⟩]
    simp [iotaDiff1E, vd_zero, tri2_0In, u1, p1V_mul]
  · rw [hs (.r0b 1) rfl rfl (fun ⟨r, _⟩ h ↦ by cases r with | r0b k => (fin_cases k <;> first | exact absurd rfl h | rfl) | r0a k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => rfl) rfl,
      show pVal R (predIota01 R D I) .p0 (.r0b 1) = 0 from pVal_predIota01_r0 R D I ⟨.r0b 1, rfl⟩]
    simp [iotaDiff1E, vd_neg, D.inf.u.dh₁, tri2_0In, u2, p1V_mul]
  · rw [hs (.r0c 0) rfl rfl (fun ⟨r, _⟩ h ↦ by cases r with | r0c k => (fin_cases k <;> first | exact absurd rfl h | rfl) | r0a k | r0b k | r0qr k => (fin_cases k <;> rfl) | r0q k => (fin_cases k <;> rfl) | _ => rfl) rfl,
      show pVal R (predIota01 R D I) .p0 (.r0c 0) = p1V R (c0i R) from pVal_predIota01_r0 R D I ⟨.r0c 0, rfl⟩]
    simp [iotaDiff1E, vd_zero, tri2_0In, c0i, p1V_mul]
  · rw [hs (.r0c 1) rfl rfl (fun ⟨r, _⟩ h ↦ by cases r with | r0c k => (fin_cases k <;> first | exact absurd rfl h | rfl) | r0a k | r0b k | r0qr k => (fin_cases k <;> rfl) | r0q k => (fin_cases k <;> rfl) | _ => rfl) rfl,
      show pVal R (predIota01 R D I) .p0 (.r0c 1) = p1V R (c1i R) from pVal_predIota01_r0 R D I ⟨.r0c 1, rfl⟩]
    simp [iotaDiff1E, vd_zero, tri2_0In, c1i, p1V_mul]
  · rw [hs (.r0c 2) rfl rfl (fun ⟨r, _⟩ h ↦ by cases r with | r0c k => (fin_cases k <;> first | exact absurd rfl h | rfl) | r0a k | r0b k | r0qr k => (fin_cases k <;> rfl) | r0q k => (fin_cases k <;> rfl) | _ => rfl) rfl,
      show pVal R (predIota01 R D I) .p0 (.r0c 2) = 0 from pVal_predIota01_r0 R D I ⟨.r0c 2, rfl⟩]
    simp [iotaDiff1E, vd_neg, (hc2Null R).dh₁, tri2_0In, c2i, p1V_mul]
  · rw [hz (fun ⟨r, hr⟩ ↦ by cases r with | r0a k | r0b k | r0qr k => fin_cases k <;> rfl | r0c k | r0q k => fin_cases k <;> rfl | _ => simp [PredIdx.vert] at hr)]
    simp [iotaDiff1E, vd_neg, (hc3Null R D.inf.p0).dh₁, tri2_0In, c3i, p1V_mul]

private lemma iotaDiff1_slot11 (_ : PUnit) :
    pVal R (predIota01 R D I) .p0 (.r0q 1) = p1V R (aiota1 R) * p1V R (ar2 R) +
      ∑ c : Fin 12, if 1 ≤ c.1 ∧ c.1 ≤ 10 then iotaDiff1E R D PUnit.unit c * p1V R (tri2_0Out R c.1) else 0 := by
  have h1 : pVal R (predIota01 R D I) .p0 (.r0q 1) = ioQ1 R D := pVal_predIota01_r0 R D I ⟨.r0q 1, rfl⟩
  rw [h1]
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, Fin.val_castSucc, Fin.val_last,
    Fin.isValue, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
    ioQ1, io1Kx2, iotaDiff1E, tri2_0Out, ↓reduceIte, Nat.reduceLeDiff,
    and_self, and_false, false_and, zero_mul, add_zero, zero_add,
    p1V_neg, p1V_mul, mul_neg, neg_mul, neg_neg, mul_assoc]
  abel

lemma iotaDiff1Row_spec (b : Fin 12) :
    VSpec R 1 (p1VV R (.inl 7) b) (-2 + p1VDeg R (.inl 7) b) (iotaDiff1Row R D I b) :=
  (tri2_0DiffRow_spec R (T := unitCol R 1) (iotaDiff1_phi_spec R D I)
    (fun _ ↦ VSpec.ofC0 (c0_iota1 R)) (iotaDiff1_e_spec R D) PUnit.unit b).cast_deg (by dsimp only [unitCol]; ring)

lemma iotaDiff1Row_d (b : Fin 12) :
    (vAlg R).d (iotaDiff1Row R D I b) =
      tri2_0DiffCocycle R (fun (_ : PUnit) r ↦ pVal R (predIota01 R D I) .p0 r.1)
        (fun _ ↦ p1V R (aiota1 R)) (iotaDiff1E R D) PUnit.unit b +
        ∑ c : Fin 12, iotaDiff1Row R D I c * p1V R (tri2_0Del R c b) := by
  have h := tri2_0DiffRow_d R D (T := unitCol R 1) (iotaDiff1_phi_spec R D I)
    (fun _ ↦ VSpec.ofC0 (c0_iota1 R)) (iotaDiff1_e_spec R D)
    (iotaDiff1_phi_d R D I) (fun _ ↦ by simp [unitCol, (VClosed0.ofC0 (c0_iota1 R)).closed])
    (iotaDiff1_e_d R D I) (iotaDiff1_slot11 R D I) PUnit.unit b
  simp only [unitCol, zero_mul, Finset.sum_const_zero, zero_add, np_0_j, one_zsmul] at h
  exact h

lemma iotaDiff1_spec : VSpec R 1 3 (-1) (iotaDiff1 R D I) :=
  (tri2_0DiffRow_spec R (T := unitCol R 1) (iotaDiff1_phi_spec R D I)
    (fun _ ↦ VSpec.ofC0 (c0_iota1 R)) (iotaDiff1_e_spec R D) PUnit.unit 0).cast_deg (by change (-2 : ℤ) + 1 - 0 = -1; omega)

lemma iotaDiff1_d :
    (vAlg R).d (iotaDiff1 R D I) =
      (∑ r : R0Idx, pVal R (predIota01 R D I) .p0 r.1 * predJ1 R r) - p1V R (aiota1 R) := by
  have h := tri2_0DiffRow_d R D (T := unitCol R 1) (iotaDiff1_phi_spec R D I)
    (fun _ ↦ VSpec.ofC0 (c0_iota1 R)) (iotaDiff1_e_spec R D)
    (iotaDiff1_phi_d R D I) (fun _ ↦ by simp [unitCol, (VClosed0.ofC0 (c0_iota1 R)).closed])
    (iotaDiff1_e_d R D I) (iotaDiff1_slot11 R D I) PUnit.unit 0
  have hd0 : ∀ c : Fin 12, p1V R (tri2_0Del R c 0) = 0 := fun c ↦ by
    rw [show tri2_0Del R c 0 = 0 by
      change (if c.1 = 0 ∧ 0 = 11 then _ else if c.1 = 0 then tri2_0In R 0 else if 0 = 11 then _ else 0) = 0
      simp [tri2_0In], p1V_zero]
  simp only [unitCol, zero_mul, Finset.sum_const_zero, zero_add, np_0_j, one_zsmul,
    hd0, mul_zero, add_zero] at h
  exact h

end IotaDiff1

end IntegralARC.ProjectiveLine
