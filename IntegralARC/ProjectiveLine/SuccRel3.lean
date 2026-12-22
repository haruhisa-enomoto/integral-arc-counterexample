/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccTri
public import IntegralARC.ProjectiveLine.KronO2
public import IntegralARC.ProjectiveLine.SuccH

/-! # Existence of successor `ν'`, `ν'R`, `rel3'`, `rel3'S` (Construction 3.7 / Lemma 3.4)

Builds the 12-slot twisted complex `rel3Cx R withPin` encoding the equations for
`(ν' : Fin 3, ν'R : Fin 4, rel3' : Fin 2, rel3'S : Fin 3)` in `SMat (p1SuccData R withPin)`,
proves it is acyclic over `p1LocU R withPin` whenever `rel3C0` (6-vertex reduced `Tri1_0'`)
and `rel3C1` (8-vertex reduced `Tri1_1'`) are acyclic over `p1LocU R withPin` (using the
`12 × 12` unimodular inverse `isAcyclic_kronO2E3`, 2 Gaussian eliminations, and 2 splits),
and applies `exists_d_eq_right` to the `M'` cocycle to extract `(ν', ν'R, rel3', rel3'S)` over
`p1LocU R withPin`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

section InduceSlot

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}
  {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι) (n : ℕ) (v : ι → Fin n)

/-- General slot-level data of matrices in `TwistEnd.Mat T` satisfying a Maurer–Cartan equation. -/
structure SlotData (s : ℕ) where
  sv : Fin s → Fin n
  sd : Fin s → ℤ
  mat : Fin s → Fin s → TwistEnd.Mat T
  mem : ∀ a b, mat a b ∈ TwistEnd.gr T (sd b - sd a + 1)
  cut : ∀ a b j i, (v j ≠ sv a ∨ v i ≠ sv b) → TwistEnd.val T (mat a b) j i = 0
  mc : ∀ a c, ∑ b, mat a b * mat b c + ((sd a).negOnePow : ℤ) • TwistEnd.dLin T (mat a c) = 0

/-- Induce a `TwistCol.Data A` from a `SlotData` supported on `{ p : Fin s × ι // v p.2 = S.sv p.1 }`. -/
def induceSlot {s : ℕ} (S : SlotData T n v s)
    (hδ : ∀ j i, v j ≠ v i → T.δ j i = 0) :
    Data A { p : Fin s × ι // v p.2 = S.sv p.1 } where
  deg p := S.sd p.1.1 + T.deg p.1.2
  f p := T.f p.1.2
  f_mem p := T.f_mem p.1.2
  f_idem p := T.f_idem p.1.2
  f_d p := T.f_d p.1.2
  δ p q := (if p.1.1 = q.1.1 then ((S.sd p.1.1).negOnePow : ℤ) • T.δ p.1.2 q.1.2 else 0) +
    TwistEnd.val T (S.mat p.1.1 q.1.1) p.1.2 q.1.2
  δ_mem p q := by
    refine Submodule.add_mem _ ?_ ?_
    · split_ifs with h
      · have hm := zsmul_mem (T.δ_mem p.1.2 q.1.2) ((S.sd p.1.1).negOnePow : ℤ)
        rw [← h] at *; convert hm using 2; ring
      · exact Submodule.zero_mem _
    · have hm := S.mem p.1.1 q.1.1 p.1.2 q.1.2
      convert hm using 2; ring
  δ_left p q := by
    rw [mul_add, ((S.mat p.1.1 q.1.1).cut p.1.2 q.1.2).1]; congr 1
    split_ifs
    · rw [mul_smul_comm, T.δ_left]
    · exact mul_zero _
  δ_right p q := by
    rw [add_mul, ((S.mat p.1.1 q.1.1).cut p.1.2 q.1.2).2]; congr 1
    split_ifs
    · rw [smul_mul_assoc, T.δ_right]
    · exact zero_mul _
  mc p q := by
    rcases p with ⟨⟨a, j⟩, hj⟩; rcases q with ⟨⟨c, l⟩, hl⟩; dsimp only
    let entry (b : Fin s) (i : ι) : A.A :=
      ((if a = b then ((S.sd a).negOnePow : ℤ) • T.δ j i else 0) + TwistEnd.val T (S.mat a b) j i) *
      ((if b = c then ((S.sd b).negOnePow : ℤ) • T.δ i l else 0) + TwistEnd.val T (S.mat b c) i l)
    have hsum_full : ∑ r : { p : Fin s × ι // v p.2 = S.sv p.1 }, entry r.1.1 r.1.2 =
        ∑ r : Fin s × ι, entry r.1 r.2 := by
      symm
      exact sum_subtype_of_zero (fun r : Fin s × ι ↦ v r.2 = S.sv r.1) (fun r ↦ entry r.1 r.2) fun ⟨b, i⟩ hbi ↦ by
        dsimp only [entry]
        have h1 : (if a = b then ((S.sd a).negOnePow : ℤ) • T.δ j i else 0) = 0 := by
          split_ifs with hab
          · subst hab; rw [hδ j i (fun h ↦ hbi (h ▸ hj)), smul_zero]
          · rfl
        rw [h1, S.cut a b j i (Or.inr hbi), add_zero, zero_mul]
    change (∑ r : { p : Fin s × ι // v p.2 = S.sv p.1 }, entry r.1.1 r.1.2) +
      ((S.sd a + T.deg j).negOnePow : ℤ) • A.d _ = 0
    rw [hsum_full, Fintype.sum_prod_type]
    dsimp only [entry]
    simp only [add_mul, mul_add, Finset.sum_add_distrib, map_add, smul_add]
    have ht1 : ∑ b : Fin s, ∑ i : ι,
        (if a = b then ((S.sd a).negOnePow : ℤ) • T.δ j i else 0) *
        (if b = c then ((S.sd b).negOnePow : ℤ) • T.δ i l else 0) =
        if a = c then ∑ i : ι, T.δ j i * T.δ i l else 0 := by
      rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [ite_eq_right hb.symm, zero_mul]) (by simp)]
      by_cases hac : a = c
      · subst hac; rw [ite_eq_left rfl]
        refine Finset.sum_congr rfl fun i _ ↦ by
          simp only [↓reduceIte, smul_mul_smul_comm, ← Units.val_mul, Int.units_mul_self,
            Units.val_one, one_smul]
      · rw [ite_eq_right hac]
        refine Finset.sum_eq_zero fun i _ ↦ by rw [ite_eq_right hac, mul_zero]
    have ht2 : ∑ b : Fin s, ∑ i : ι,
        (if a = b then ((S.sd a).negOnePow : ℤ) • T.δ j i else 0) * TwistEnd.val T (S.mat b c) i l =
        ((S.sd a).negOnePow : ℤ) • ∑ i : ι, T.δ j i * TwistEnd.val T (S.mat a c) i l := by
      rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [ite_eq_right hb.symm, zero_mul]) (by simp), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [ite_eq_left rfl, smul_mul_assoc]
    have ht3 : ∑ b : Fin s, ∑ i : ι,
        TwistEnd.val T (S.mat a b) j i * (if b = c then ((S.sd b).negOnePow : ℤ) • T.δ i l else 0) =
        ((S.sd c).negOnePow : ℤ) • ∑ i : ι, TwistEnd.val T (S.mat a c) j i * T.δ i l := by
      rw [Finset.sum_eq_single c (fun b _ hb ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [ite_eq_right hb, mul_zero]) (by simp), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [ite_eq_left rfl, mul_smul_comm]
    have ht4 : ∑ b : Fin s, ∑ i : ι, TwistEnd.val T (S.mat a b) j i * TwistEnd.val T (S.mat b c) i l =
        -((S.sd a).negOnePow : ℤ) • TwistEnd.val T (TwistEnd.dLin T (S.mat a c)) j l := by
      have hmc := congrArg (fun M ↦ TwistEnd.val T M j l) (S.mc a c)
      rw [TwistEnd.val_add, TwistEnd.val_sum, TwistEnd.val_zsmul] at hmc
      have h0 : TwistEnd.val T 0 j l = 0 := rfl
      rw [h0] at hmc
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hmc
    have hd_mat := TwistEnd.val_dLin_homog T (S.mem a c) j l
    have hsgn_c : ((S.sd a).negOnePow : ℤ) * ((S.sd c - S.sd a + 1).negOnePow : ℤ) = -((S.sd c).negOnePow : ℤ) := by
      rw [← Units.val_mul, ← Int.negOnePow_add, show S.sd a + (S.sd c - S.sd a + 1) = S.sd c + 1 by ring,
        Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
    have ht4' : -((S.sd a).negOnePow : ℤ) • TwistEnd.val T (TwistEnd.dLin T (S.mat a c)) j l =
        -((S.sd a).negOnePow : ℤ) • (∑ i : ι, T.δ j i * TwistEnd.val T (S.mat a c) i l)
        - ((S.sd a + T.deg j).negOnePow : ℤ) • A.d (TwistEnd.val T (S.mat a c) j l)
        - ((S.sd c).negOnePow : ℤ) • (∑ i : ι, TwistEnd.val T (S.mat a c) j i * T.δ i l) := by
      have h1 : ((S.sd a).negOnePow : ℤ) • ((sgn T j : ℤ) • A.d (TwistEnd.val T (S.mat a c) j l)) =
          ((S.sd a + T.deg j).negOnePow : ℤ) • A.d (TwistEnd.val T (S.mat a c) j l) := by
        rw [smul_smul]; congr 1
        change ((S.sd a).negOnePow : ℤ) * ((T.deg j).negOnePow : ℤ) = _
        rw [← Units.val_mul, ← Int.negOnePow_add]
      have h2 : ((S.sd a).negOnePow : ℤ) • (((S.sd c - S.sd a + 1).negOnePow : ℤ) •
          ∑ i : ι, TwistEnd.val T (S.mat a c) j i * T.δ i l) =
          -((S.sd c).negOnePow : ℤ) • ∑ i : ι, TwistEnd.val T (S.mat a c) j i * T.δ i l := by
        rw [smul_smul, hsgn_c]
      rw [neg_smul, hd_mat, smul_sub, smul_add, h1, h2]
      rw [neg_smul, neg_smul]; abel
    have hd_δ : ((S.sd a + T.deg j).negOnePow : ℤ) •
        A.d (if a = c then ((S.sd a).negOnePow : ℤ) • T.δ j l else 0) =
        if a = c then ((T.deg j).negOnePow : ℤ) • A.d (T.δ j l) else 0 := by
      by_cases hac : a = c
      · subst hac; rw [ite_eq_left rfl, ite_eq_left rfl, map_zsmul A.d, smul_smul,
          Int.negOnePow_add, Units.val_mul, mul_right_comm, dSign_sq, one_mul]
      · rw [ite_eq_right hac, ite_eq_right hac, map_zero, smul_zero]
    rw [ht1, ht2, ht3, ht4, ht4', hd_δ, neg_smul]
    have ht1_d : (if a = c then ∑ i : ι, T.δ j i * T.δ i l else 0) +
        (if a = c then ((T.deg j).negOnePow : ℤ) • A.d (T.δ j l) else 0) = 0 := by
      by_cases hac : a = c
      · rw [ite_eq_left hac, ite_eq_left hac, T.mc j l]
      · rw [ite_eq_right hac, ite_eq_right hac, add_zero]
    have hfin : ∀ (u v w x y : A.A),
        u + w + (v + (-(v) - x - w)) + (y + x) = u + y := fun _ _ _ _ _ ↦ by abel
    rw [hfin, ht1_d]

end InduceSlot

section Rel3Cx

variable (R : Type) [CommRing R] {withPin : Bool}

lemma p1SuccDelta_eq_zero_of_vert_ne {j i : SuccIdx} (hne : j.vert ≠ i.vert) :
    p1SuccDelta R withPin j i = 0 := by
  unfold p1SuccDelta; split <;> first | rfl | exact absurd rfl hne

/-- The 12-slot `SlotData` over `p1SuccData R withPin` encoding `(ν', ν'R, rel3', rel3'S)`.
Slots: `0..2 = rel3S 0..2` (v=0, d=2), `3..4 = rel3 0..1` (v=1, d=1),
`5..8 = νR 0..3` (v=2, d=1), `9..11 = ν 0..2` (v=3, d=0). -/
def rel3SlotVert : Fin 12 → Fin 8
  | 0 | 1 | 2 => 0
  | 3 | 4 => 1
  | 5 | 6 | 7 | 8 => 2
  | 9 | 10 | 11 => 3

def rel3SlotDeg : Fin 12 → ℤ
  | 0 | 1 | 2 => 2
  | 3 | 4 | 5 | 6 | 7 | 8 => 1
  | 9 | 10 | 11 => 0

def rel3SlotMat (a b : Fin 12) : SMat (withPin := withPin) R :=
  match a.1, b.1 with
  | 0, 3 => -succYP R
  | 0, 5 => succXP R * succH1 R
  | 0, 9 => succH0 R
  | 1, 3 => -succXP R
  | 1, 4 => succYP R
  | 1, 6 => succXP R * succH1 R
  | 1, 10 => -succH0 R
  | 2, 4 => -succXP R
  | 2, 7 => succXP R * succH1 R
  | 2, 8 => succYP R * succH1 R
  | 2, 11 => -succH0 R
  | 3, 9 => succH1 R * succXR R
  | 4, 10 => succH1 R * succXR R
  | 5, 9 => succYR R
  | 6, 9 => succXR R
  | 6, 10 => -succYR R
  | 7, 10 => succXR R
  | 7, 11 => -succYR R
  | 8, 11 => succXR R
  | _, _ => 0

/-- Generic `sVal_cut` from `sIdem` left/right multiplication. -/
lemma sVal_eq_zero_of_idem {a b : Fin 8} {M : SMat (withPin := withPin) R}
    (hl : sIdem R a * M = M) (hr : M * sIdem R b = M)
    {j i : SuccIdx} (h : j.vert ≠ a ∨ i.vert ≠ b) :
    TwistEnd.val (p1SuccData R withPin) M j i = 0 := by
  have hm : M = sIdem R a * M * sIdem R b := by rw [hl, hr]
  rw [hm]
  change ∑ l, (∑ r, sVal R (sIdem R a) j r * sVal R M r l) * sVal R (sIdem R b) l i = 0
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [val_sIdem]
  split_ifs with hli
  · rcases hli with ⟨rfl, rfl⟩
    have hja := h.resolve_right (not_not.mpr rfl)
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun r _ ↦ ?_) _
    rw [val_sIdem, ite_eq_right (fun ⟨_, h1⟩ ↦ hja h1), zero_mul]
  · exact mul_zero _

/-- Helper: `sSingle` idempotent cut for `rel3SlotMat`. -/
lemma sIdem_mul_add {a : Fin 8} {M N : SMat (withPin := withPin) R}
    (h1 : sIdem R a * M = M) (h2 : sIdem R a * N = N) : sIdem R a * (M + N) = M + N := by
  rw [mul_add, h1, h2]

lemma add_mul_sIdem {b : Fin 8} {M N : SMat (withPin := withPin) R}
    (h1 : M * sIdem R b = M) (h2 : N * sIdem R b = N) : (M + N) * sIdem R b = M + N := by
  rw [add_mul, h1, h2]

lemma sSingle_idem_l {a : Fin 8} {u v : SuccIdx} (h : u.vert = a) (x : pathAlgebra R (P1V withPin)) :
    sIdem R a * sSingle R u v x = sSingle R u v x := by rw [sIdem_mul_sSingle_left, ite_eq_left h]

lemma sSingle_idem_r {b : Fin 8} {u v : SuccIdx} (h : v.vert = b) (x : pathAlgebra R (P1V withPin)) :
    sSingle R u v x * sIdem R b = sSingle R u v x := by rw [sSingle_mul_sIdem_right, ite_eq_left h]

set_option maxHeartbeats 800000 in
/-- `rel3SlotData` is a valid `SlotData` over `p1SuccData R withPin`. -/
def rel3SlotData (withPin : Bool) :
    SlotData (p1SuccData R withPin) 8 SuccIdx.vert 12 where
  sv := rel3SlotVert
  sd := rel3SlotDeg
  mat := rel3SlotMat R
  mem a b := by
    have hXPH1 : succXP (withPin := withPin) R * succH1 R ∈ TwistEnd.gr (p1SuccData R withPin) 0 := by
      simpa using SetLike.mul_mem_graded (succXP_mem R) (succH1_mem R)
    have hYPH1 : succYP (withPin := withPin) R * succH1 R ∈ TwistEnd.gr (p1SuccData R withPin) 0 := by
      simpa using SetLike.mul_mem_graded (succYP_mem R) (succH1_mem R)
    have hH1XR : succH1 (withPin := withPin) R * succXR R ∈ TwistEnd.gr (p1SuccData R withPin) 0 := by
      simpa using SetLike.mul_mem_graded (succH1_mem R) (succXR_mem R)
    unfold rel3SlotMat; split
    case h_20 => exact Submodule.zero_mem _
    case h_1 =>
      rw [show a = 0 from Fin.ext (by assumption), show b = 3 from Fin.ext (by assumption)]
      exact Submodule.neg_mem _ (succYP_mem R)
    case h_2 =>
      rw [show a = 0 from Fin.ext (by assumption), show b = 5 from Fin.ext (by assumption)]
      exact hXPH1
    case h_3 =>
      rw [show a = 0 from Fin.ext (by assumption), show b = 9 from Fin.ext (by assumption)]
      exact succH0_mem R
    case h_4 =>
      rw [show a = 1 from Fin.ext (by assumption), show b = 3 from Fin.ext (by assumption)]
      exact Submodule.neg_mem _ (succXP_mem R)
    case h_5 =>
      rw [show a = 1 from Fin.ext (by assumption), show b = 4 from Fin.ext (by assumption)]
      exact succYP_mem R
    case h_6 =>
      rw [show a = 1 from Fin.ext (by assumption), show b = 6 from Fin.ext (by assumption)]
      exact hXPH1
    case h_7 =>
      rw [show a = 1 from Fin.ext (by assumption), show b = 10 from Fin.ext (by assumption)]
      exact Submodule.neg_mem _ (succH0_mem R)
    case h_8 =>
      rw [show a = 2 from Fin.ext (by assumption), show b = 4 from Fin.ext (by assumption)]
      exact Submodule.neg_mem _ (succXP_mem R)
    case h_9 =>
      rw [show a = 2 from Fin.ext (by assumption), show b = 7 from Fin.ext (by assumption)]
      exact hXPH1
    case h_10 =>
      rw [show a = 2 from Fin.ext (by assumption), show b = 8 from Fin.ext (by assumption)]
      exact hYPH1
    case h_11 =>
      rw [show a = 2 from Fin.ext (by assumption), show b = 11 from Fin.ext (by assumption)]
      exact Submodule.neg_mem _ (succH0_mem R)
    case h_12 =>
      rw [show a = 3 from Fin.ext (by assumption), show b = 9 from Fin.ext (by assumption)]
      exact hH1XR
    case h_13 =>
      rw [show a = 4 from Fin.ext (by assumption), show b = 10 from Fin.ext (by assumption)]
      exact hH1XR
    case h_14 =>
      rw [show a = 5 from Fin.ext (by assumption), show b = 9 from Fin.ext (by assumption)]
      exact succYR_mem R
    case h_15 =>
      rw [show a = 6 from Fin.ext (by assumption), show b = 9 from Fin.ext (by assumption)]
      exact succXR_mem R
    case h_16 =>
      rw [show a = 6 from Fin.ext (by assumption), show b = 10 from Fin.ext (by assumption)]
      exact Submodule.neg_mem _ (succYR_mem R)
    case h_17 =>
      rw [show a = 7 from Fin.ext (by assumption), show b = 10 from Fin.ext (by assumption)]
      exact succXR_mem R
    case h_18 =>
      rw [show a = 7 from Fin.ext (by assumption), show b = 11 from Fin.ext (by assumption)]
      exact Submodule.neg_mem _ (succYR_mem R)
    case h_19 =>
      rw [show a = 8 from Fin.ext (by assumption), show b = 11 from Fin.ext (by assumption)]
      exact succXR_mem R
  cut a b j i h := by
    have hs1 : ∀ {u v j' i' : SuccIdx} {x : pathAlgebra R (P1V withPin)} {p q : Fin 8},
        u.vert = p → v.vert = q → (j'.vert ≠ p ∨ i'.vert ≠ q) → sVal R (sSingle R u v x) j' i' = 0 := by
      intro u v j' i' x p q hu hv hne; rw [val_sSingle]
      exact ite_eq_right fun ⟨hju, hiv⟩ ↦ by subst hju hiv; rcases hne with hne | hne <;> exact hne ‹_›
    have ha0 : ∀ {M N : SMat (withPin := withPin) R} {j' i' : SuccIdx}, sVal R M j' i' = 0 → sVal R N j' i' = 0 →
        sVal R (M + N) j' i' = 0 := fun h1 h2 ↦ by rw [sVal_add, h1, h2, add_zero]
    have hmul : ∀ {M N : SMat (withPin := withPin) R} {p q : Fin 8},
        (∀ r, j.vert ≠ p → sVal R M j r = 0) → (∀ r, i.vert ≠ q → sVal R N r i = 0) →
        (j.vert ≠ p ∨ i.vert ≠ q) → sVal R (M * N) j i = 0 := by
      intro M N p q hM hN hne
      change ∑ r, sVal R M j r * sVal R N r i = 0
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rcases hne with hj | hi
      · rw [hM r hj, zero_mul]
      · rw [hN r hi, mul_zero]
    have hXP : ∀ j' i', (j'.vert ≠ 0 ∨ i'.vert ≠ 1) → sVal (withPin := withPin) R (succXP R) j' i' = 0 :=
      fun _ _ h' ↦ hs1 (p := 0) (q := 1) rfl rfl h'
    have hYP : ∀ j' i', (j'.vert ≠ 0 ∨ i'.vert ≠ 1) → sVal (withPin := withPin) R (succYP R) j' i' = 0 :=
      fun _ _ h' ↦ hs1 (p := 0) (q := 1) rfl rfl h'
    have hXR : ∀ j' i', (j'.vert ≠ 2 ∨ i'.vert ≠ 3) → sVal (withPin := withPin) R (succXR R) j' i' = 0 := by
      intro j' i' h'; unfold succXR
      simp only [Fin.sum_univ_two, Fin.sum_univ_three]
      repeat' apply ha0
      all_goals exact hs1 (p := 2) (q := 3) rfl rfl h'
    have hYR : (j.vert ≠ 2 ∨ i.vert ≠ 3) → sVal (withPin := withPin) R (succYR R) j i = 0 := by
      intro h'; unfold succYR
      simp only [Fin.sum_univ_two, Fin.sum_univ_three]
      repeat' apply ha0
      all_goals exact hs1 (p := 2) (q := 3) rfl rfl h'
    have hH1 : ∀ j' i', (j'.vert ≠ 1 ∨ i'.vert ≠ 2) → sVal (withPin := withPin) R (succH1 R) j' i' = 0 := by
      intro j' i' h'; unfold succH1
      repeat' apply ha0
      all_goals exact hs1 (p := 1) (q := 2) rfl rfl h'
    have hH0 : (j.vert ≠ 0 ∨ i.vert ≠ 3) → sVal (withPin := withPin) R (succH0 R) j i = 0 := by
      intro h'; unfold succH0
      repeat' apply ha0
      all_goals exact hs1 (p := 0) (q := 3) rfl rfl h'
    unfold rel3SlotMat; split
    case h_20 => rfl
    all_goals
      rename_i ha hb
      have h12 : ∀ {x : Fin 12} {n : ℕ}, x.1 = n → (hn : n < 12 := by decide) → x = ⟨n, hn⟩ :=
        fun h _ ↦ Fin.ext h
      have ha' := h12 ha; have hb' := h12 hb
      simp only [ha', hb', rel3SlotVert] at h
      change sVal R _ j i = 0
      try (rw [sVal_neg, neg_eq_zero])
      first
        | exact hXR j i h
        | exact hYR h
        | exact hXP j i h
        | exact hYP j i h
        | exact hH0 h
        | exact hmul (fun r hj ↦ hXP j r (Or.inl hj)) (fun r hi ↦ hH1 r i (Or.inr hi)) h
        | exact hmul (fun r hj ↦ hYP j r (Or.inl hj)) (fun r hi ↦ hH1 r i (Or.inr hi)) h
        | exact hmul (fun r hj ↦ hH1 j r (Or.inl hj)) (fun r hi ↦ hXR r i (Or.inr hi)) h
  mc a c := by
    have hd_prod : ∀ {m : ℤ} (X Y : SMat (withPin := withPin) R),
        X ∈ TwistEnd.gr (p1SuccData R withPin) m → m = 0 → sD R X = 0 → sD R Y = 0 →
        sD R (X * Y) = 0 := fun X Y hX hm hdX hdY ↦ by
      subst hm
      have := DGA.leibniz_left (TwistEnd.dga (p1SuccData R withPin)) hX Y
      change sD R (X * Y) = sD R X * Y + ((0 : ℤ).negOnePow : ℤ) • (X * sD R Y) at this
      rw [this, hdX, hdY, zero_mul, mul_zero, smul_zero, add_zero]
    have hM0_r : ∀ b c : Fin 12, 9 ≤ b.1 → rel3SlotMat (withPin := withPin) R b c = 0 := fun b c hb ↦ by
      unfold rel3SlotMat; split <;> first | rfl | omega
    have hsum12 : ∀ (g : Fin 12 → SMat (withPin := withPin) R),
        ∑ b : Fin 12, g b = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 :=
      fun g ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
    have hM0_r2 : ∀ b c' : Fin 12, 3 ≤ b.1 → c'.1 < 9 →
        rel3SlotMat (withPin := withPin) R b c' = 0 := fun b c' hb hc' ↦ by
      unfold rel3SlotMat; split <;> first | rfl | omega
    have hsum : ∑ b : Fin 12, rel3SlotMat (withPin := withPin) R a b * rel3SlotMat R b c =
        if a = 0 ∧ c = 9 then -(succYP R * succH1 R * succXR R) + succXP R * succH1 R * succYR R
        else if a = 1 ∧ c = 10 then succYP R * succH1 R * succXR R - succXP R * succH1 R * succYR R
        else if a = 2 ∧ c = 11 then succYP R * succH1 R * succXR R - succXP R * succH1 R * succYR R
        else 0 := by
      by_cases hband : a.1 < 3 ∧ 9 ≤ c.1
      · rcases hband with ⟨ha, hc⟩
        have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> try omega <;> simp
        have hc' : c = 9 ∨ c = 10 ∨ c = 11 := by fin_cases c <;> try omega <;> simp
        rw [hsum12]
        rcases ha' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl
        · -- (0, 9)
          change (0 * 0 + 0 * 0 + 0 * 0 + (-succYP R) * (succH1 R * succXR R) + 0 * 0 +
            (succXP R * succH1 R) * succYR R + 0 * succXR R + 0 * 0 + 0 * 0 + succH0 R * 0 + 0 * 0 + 0 * 0) = _
          simp only [Fin.isValue, and_self, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, neg_mul, mul_assoc]
        · -- (0, 10)
          change (0 * 0 + 0 * 0 + 0 * 0 + (-succYP R) * 0 + 0 * (succH1 R * succXR R) +
            (succXP R * succH1 R) * 0 + 0 * (-succYR R) + 0 * succXR R + 0 * 0 + succH0 R * 0 + 0 * 0 + 0 * 0) = _
          simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero]
        · -- (0, 11)
          change (0 * 0 + 0 * 0 + 0 * 0 + (-succYP R) * 0 + 0 * 0 +
            (succXP R * succH1 R) * 0 + 0 * 0 + 0 * (-succYR R) + 0 * succXR R + succH0 R * 0 + 0 * 0 + 0 * 0) = _
          simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero]
        · -- (1, 9)
          change (0 * 0 + 0 * 0 + 0 * 0 + (-succXP R) * (succH1 R * succXR R) + succYP R * 0 +
            0 * succYR R + (succXP R * succH1 R) * succXR R + 0 * 0 + 0 * 0 + 0 * 0 + (-succH0 R) * 0 + 0 * 0) = _
          simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero,
            neg_mul, mul_assoc, neg_add_cancel]
        · -- (1, 10)
          change (0 * 0 + 0 * 0 + 0 * 0 + (-succXP R) * 0 + succYP R * (succH1 R * succXR R) +
            0 * 0 + (succXP R * succH1 R) * (-succYR R) + 0 * succXR R + 0 * 0 + 0 * 0 + (-succH0 R) * 0 + 0 * 0) = _
          simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, zero_mul, mul_zero, zero_add,
            add_zero, mul_neg, mul_assoc, sub_eq_add_neg]
        · -- (1, 11)
          change (0 * 0 + 0 * 0 + 0 * 0 + (-succXP R) * 0 + succYP R * 0 +
            0 * 0 + (succXP R * succH1 R) * 0 + 0 * (-succYR R) + 0 * succXR R + 0 * 0 + (-succH0 R) * 0 + 0 * 0) = _
          simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero]
        · -- (2, 9)
          change (0 * 0 + 0 * 0 + 0 * 0 + 0 * (succH1 R * succXR R) + (-succXP R) * 0 +
            0 * succYR R + 0 * succXR R + (succXP R * succH1 R) * 0 + (succYP R * succH1 R) * 0 + 0 * 0 + 0 * 0 + (-succH0 R) * 0) = _
          simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero]
        · -- (2, 10)
          change (0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + (-succXP R) * (succH1 R * succXR R) +
            0 * 0 + 0 * (-succYR R) + (succXP R * succH1 R) * succXR R + (succYP R * succH1 R) * 0 + 0 * 0 + 0 * 0 + (-succH0 R) * 0) = _
          simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero,
            neg_mul, mul_assoc, neg_add_cancel]
        · -- (2, 11)
          change (0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + (-succXP R) * 0 +
            0 * 0 + 0 * 0 + (succXP R * succH1 R) * (-succYR R) + (succYP R * succH1 R) * succXR R + 0 * 0 + 0 * 0 + (-succH0 R) * 0) = _
          simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, zero_mul, mul_zero, zero_add,
            add_zero, mul_neg, mul_assoc, sub_eq_add_neg]; exact add_comm _ _
      · have hs0 : ∑ b : Fin 12, rel3SlotMat (withPin := withPin) R a b * rel3SlotMat R b c = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by
            by_cases hb : 3 ≤ b.1
            · by_cases ha : a.1 < 3
              · rw [hM0_r2 b c hb (by omega), mul_zero]
              · have : rel3SlotMat (withPin := withPin) R a b * rel3SlotMat R b c = 0 := by
                  by_cases hb9 : 9 ≤ b.1
                  · rw [hM0_r b c hb9, mul_zero]
                  · have : rel3SlotMat (withPin := withPin) R a b = 0 := by
                      unfold rel3SlotMat; split <;> first | rfl | omega
                    rw [this, zero_mul]
                exact this
            · have : rel3SlotMat (withPin := withPin) R a b = 0 := by
                unfold rel3SlotMat; split <;> first | rfl | omega
              rw [this, zero_mul]
        rw [hs0]; split_ifs with h1 h2 h3
        · rcases h1 with ⟨rfl, rfl⟩; simp at hband
        · rcases h2 with ⟨rfl, rfl⟩; simp at hband
        · rcases h3 with ⟨rfl, rfl⟩; simp at hband
        · rfl
    rw [hsum]
    have hD0 : TwistEnd.dLin (p1SuccData R withPin) 0 = 0 := map_zero _
    have hD_neg : ∀ X, TwistEnd.dLin (p1SuccData R withPin) (-X) = -TwistEnd.dLin (p1SuccData R withPin) X :=
      map_neg _
    by_cases h09 : a = 0 ∧ c = 9
    · rcases h09 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [show rel3SlotMat (withPin := withPin) R 0 9 = succH0 R from rfl,
        show rel3SlotDeg 0 = 2 from rfl,
        show TwistEnd.dLin (p1SuccData R withPin) (succH0 R) = sD R (succH0 R) from rfl, sD_succH0,
        show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_smul]; abel
    by_cases h110 : a = 1 ∧ c = 10
    · rcases h110 with ⟨rfl, rfl⟩
      simp only [h09, ↓reduceIte, and_self]
      rw [show rel3SlotMat (withPin := withPin) R 1 10 = -succH0 R from rfl,
        show rel3SlotDeg 1 = 2 from rfl, hD_neg,
        show TwistEnd.dLin (p1SuccData R withPin) (succH0 R) = sD R (succH0 R) from rfl, sD_succH0,
        show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_smul]; abel
    by_cases h211 : a = 2 ∧ c = 11
    · rcases h211 with ⟨rfl, rfl⟩
      simp only [h09, h110, ↓reduceIte, and_self]
      rw [show rel3SlotMat (withPin := withPin) R 2 11 = -succH0 R from rfl,
        show rel3SlotDeg 2 = 2 from rfl, hD_neg,
        show TwistEnd.dLin (p1SuccData R withPin) (succH0 R) = sD R (succH0 R) from rfl, sD_succH0,
        show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_smul]; abel
    simp only [h09, h110, h211, ↓reduceIte, zero_add]
    have hd0 : sD (withPin := withPin) R (rel3SlotMat R a c) = 0 := by
      unfold rel3SlotMat; split
      case h_3 => exact absurd ⟨Fin.ext (by assumption), Fin.ext (by assumption)⟩ h09
      case h_7 => exact absurd ⟨Fin.ext (by assumption), Fin.ext (by assumption)⟩ h110
      case h_11 => exact absurd ⟨Fin.ext (by assumption), Fin.ext (by assumption)⟩ h211
      case h_20 => exact map_zero _
      case h_1 => rw [show sD R (-succYP R) = -sD R (succYP R) from hD_neg _, sD_succYP, neg_zero]
      case h_2 | h_6 | h_9 => exact hd_prod _ _ (succXP_mem R) rfl (sD_succXP R) (sD_succH1 R)
      case h_4 | h_8 => rw [show sD R (-succXP R) = -sD R (succXP R) from hD_neg _, sD_succXP, neg_zero]
      case h_5 => exact sD_succYP R
      case h_10 => exact hd_prod _ _ (succYP_mem R) rfl (sD_succYP R) (sD_succH1 R)
      case h_12 | h_13 => exact hd_prod _ _ (succH1_mem R) rfl (sD_succH1 R) (sD_succXR R)
      case h_14 => exact sD_succYR R
      case h_15 | h_17 | h_19 => exact sD_succXR R
      case h_16 | h_18 => rw [show sD R (-succYR R) = -sD R (succYR R) from hD_neg _, sD_succYR, neg_zero]
    rw [show TwistEnd.dLin (p1SuccData R withPin) (rel3SlotMat R a c) = sD R (rel3SlotMat R a c) from rfl,
      hd0, smul_zero]

def rel3C0Mat (withPin : Bool) (j i : Fin 6) : pathAlgebra R (P1V withPin) :=
  match j.1, i.1 with
  | 0, 1 => xP R * pa0 R
  | 0, 2 => xP R * pa1 R
  | 0, 3 => yP R * pb0 R
  | 0, 4 => yP R * pb1 R
  | 0, 5 => succH1_r0q R
  | 1, 5 => -(at_ R * aq0 R 1)
  | 2, 5 => -(at_ R * aq0 R 2)
  | 3, 5 => -(at_ R * aq1 R 0)
  | 4, 5 => -(at_ R * aq1 R 1)
  | _, _ => 0

/-- The 6-vertex reduced `Tri1_0'` complex (`p1 → r0a 0..1, r0b 0..1 → r0q`). -/
def rel3C0 (withPin : Bool) : Data (p1Alg R withPin) (Fin 6) :=
  mkP1Col 6 ![0, 4, 4, 4, 4, 6] ![2, 1, 1, 1, 1, 0] (rel3C0Mat R withPin)
    (fun j i ↦ by
      unfold rel3C0Mat; split
      case h_10 => exact HasSpec.zero R
      case h_1 => rw [show j = 0 from Fin.ext (by assumption), show i = 1 from Fin.ext (by assumption)]; exact ((c0_xP R).mul (c0_pa0 R)).spec
      case h_2 => rw [show j = 0 from Fin.ext (by assumption), show i = 2 from Fin.ext (by assumption)]; exact ((c0_xP R).mul (c0_pa1 R)).spec
      case h_3 => rw [show j = 0 from Fin.ext (by assumption), show i = 3 from Fin.ext (by assumption)]; exact ((c0_yP R).mul (c0_pb0 R)).spec
      case h_4 => rw [show j = 0 from Fin.ext (by assumption), show i = 4 from Fin.ext (by assumption)]; exact ((c0_yP R).mul (c0_pb1 R)).spec
      case h_5 => rw [show j = 0 from Fin.ext (by assumption), show i = 5 from Fin.ext (by assumption)]; exact hs_succH1_r0q R
      case h_6 => rw [show j = 1 from Fin.ext (by assumption), show i = 5 from Fin.ext (by assumption)]; exact ((c0_t R).mul (c0_aq0 R 1)).spec.neg
      case h_7 => rw [show j = 2 from Fin.ext (by assumption), show i = 5 from Fin.ext (by assumption)]; exact ((c0_t R).mul (c0_aq0 R 2)).spec.neg
      case h_8 => rw [show j = 3 from Fin.ext (by assumption), show i = 5 from Fin.ext (by assumption)]; exact ((c0_t R).mul (c0_aq1 R 0)).spec.neg
      case h_9 => rw [show j = 4 from Fin.ext (by assumption), show i = 5 from Fin.ext (by assumption)]; exact ((c0_t R).mul (c0_aq1 R 1)).spec.neg)
    (fun j l ↦ by
      have h0 : dP1 (withPin := withPin) R 0 = 0 := map_zero _
      by_cases hjl : j = 0 ∧ l = 5
      · rcases hjl with ⟨rfl, rfl⟩
        rw [Fin.sum_univ_six]
        simp only [rel3C0Mat, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl, show (5 : Fin 6).1 = 5 from rfl,
          zero_mul, mul_zero, zero_add, add_zero, dP1_succH1_r0q,
          Matrix.cons_val_zero, show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_smul, mul_neg, mul_assoc]
        abel
      · have hs : ∑ i : Fin 6, rel3C0Mat R withPin j i * rel3C0Mat R withPin i l = 0 := by
          have hz : ∀ (u v : Fin 6), (u.1 ≠ 0 ∧ v.1 ≠ 5) ∨ u.1 = 5 ∨ v.1 = 0 →
              rel3C0Mat R withPin u v = 0 := fun u v h ↦ by
            unfold rel3C0Mat; split <;> first | rfl | omega
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi0 : i.1 = 0
          · rw [hz j i (Or.inr (Or.inr hi0)), zero_mul]
          by_cases hi5 : i.1 = 5
          · rw [hz i l (Or.inr (Or.inl hi5)), mul_zero]
          by_cases hj0 : j.1 = 0
          · rw [hz i l (Or.inl ⟨hi0, fun h ↦ hjl ⟨Fin.ext hj0, Fin.ext h⟩⟩), mul_zero]
          · rw [hz j i (Or.inl ⟨hj0, hi5⟩), zero_mul]
        rw [hs, zero_add]
        have hd : dP1 (withPin := withPin) R (rel3C0Mat R withPin j l) = 0 := by
          unfold rel3C0Mat; split
          case h_5 => exact absurd ⟨Fin.ext (by assumption), Fin.ext (by assumption)⟩ hjl
          case h_10 => exact h0
          all_goals simp only [((c0_xP R).mul (c0_pa0 R)).closed, ((c0_xP R).mul (c0_pa1 R)).closed,
            ((c0_yP R).mul (c0_pb0 R)).closed, ((c0_yP R).mul (c0_pb1 R)).closed,
            map_neg, neg_zero, ((c0_t R).mul (c0_aq0 R 1)).closed, ((c0_t R).mul (c0_aq0 R 2)).closed,
            ((c0_t R).mul (c0_aq1 R 0)).closed, ((c0_t R).mul (c0_aq1 R 1)).closed]
        rw [hd, smul_zero])

def rel3C1Mat (withPin : Bool) (j i : Fin 8) : pathAlgebra R (P1V withPin) :=
  match j.1, i.1 with
  | 0, 1 => -(pa0 R)
  | 0, 2 => -(pa1 R)
  | 0, 5 => -(pb0 R)
  | 0, 6 => -(pb1 R)
  | 0, 7 => succH0_r1q_r R
  | 1, 7 => at_ R * aq0 R 0 * yQ R
  | 2, 7 => at_ R * aq0 R 1 * yQ R
  | 3, 7 => at_ R * aq0 R 2 * yQ R
  | 4, 7 => at_ R * aq1 R 0 * xQ R
  | 5, 7 => at_ R * aq1 R 1 * xQ R
  | 6, 7 => at_ R * aq1 R 2 * xQ R
  | _, _ => 0

/-- The 8-vertex reduced `Tri1_1'` complex (`p0r → r1a 0..2, r1b 0..2 → r1q`). -/
def rel3C1 (withPin : Bool) : Data (p1Alg R withPin) (Fin 8) :=
  mkP1Col 8 ![1, 4, 4, 4, 4, 4, 4, 7] ![1, 0, 0, 0, 0, 0, 0, -1] (rel3C1Mat R withPin)
    (fun j i ↦ by
      unfold rel3C1Mat; split
      case h_12 => exact HasSpec.zero R
      case h_1 => rw [show j = 0 from Fin.ext (by assumption), show i = 1 from Fin.ext (by assumption)]; exact (c0_pa0 R).spec.neg
      case h_2 => rw [show j = 0 from Fin.ext (by assumption), show i = 2 from Fin.ext (by assumption)]; exact (c0_pa1 R).spec.neg
      case h_3 => rw [show j = 0 from Fin.ext (by assumption), show i = 5 from Fin.ext (by assumption)]; exact (c0_pb0 R).spec.neg
      case h_4 => rw [show j = 0 from Fin.ext (by assumption), show i = 6 from Fin.ext (by assumption)]; exact (c0_pb1 R).spec.neg
      case h_5 => rw [show j = 0 from Fin.ext (by assumption), show i = 7 from Fin.ext (by assumption)]; exact hs_succH0_r1q_r R
      case h_6 => rw [show j = 1 from Fin.ext (by assumption), show i = 7 from Fin.ext (by assumption)]; exact (((c0_t R).mul (c0_aq0 R 0)).mul (c0_yQ R)).spec
      case h_7 => rw [show j = 2 from Fin.ext (by assumption), show i = 7 from Fin.ext (by assumption)]; exact (((c0_t R).mul (c0_aq0 R 1)).mul (c0_yQ R)).spec
      case h_8 => rw [show j = 3 from Fin.ext (by assumption), show i = 7 from Fin.ext (by assumption)]; exact (((c0_t R).mul (c0_aq0 R 2)).mul (c0_yQ R)).spec
      case h_9 => rw [show j = 4 from Fin.ext (by assumption), show i = 7 from Fin.ext (by assumption)]; exact (((c0_t R).mul (c0_aq1 R 0)).mul (c0_xQ R)).spec
      case h_10 => rw [show j = 5 from Fin.ext (by assumption), show i = 7 from Fin.ext (by assumption)]; exact (((c0_t R).mul (c0_aq1 R 1)).mul (c0_xQ R)).spec
      case h_11 => rw [show j = 6 from Fin.ext (by assumption), show i = 7 from Fin.ext (by assumption)]; exact (((c0_t R).mul (c0_aq1 R 2)).mul (c0_xQ R)).spec)
    (fun j l ↦ by
      have h0 : dP1 (withPin := withPin) R 0 = 0 := map_zero _
      by_cases hjl : j = 0 ∧ l = 7
      · rcases hjl with ⟨rfl, rfl⟩
        rw [Fin.sum_univ_eight]
        simp only [rel3C1Mat, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl,
          show (5 : Fin 8).1 = 5 from rfl, show (6 : Fin 8).1 = 6 from rfl,
          show (7 : Fin 8).1 = 7 from rfl,
          zero_mul, mul_zero, zero_add, add_zero, dP1_succH0_r1q_r,
          Matrix.cons_val_zero, show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul, neg_mul, mul_assoc]
        abel
      · have hs : ∑ i : Fin 8, rel3C1Mat R withPin j i * rel3C1Mat R withPin i l = 0 := by
          have hz : ∀ (u v : Fin 8), (u.1 ≠ 0 ∧ v.1 ≠ 7) ∨ u.1 = 7 ∨ v.1 = 0 →
              rel3C1Mat R withPin u v = 0 := fun u v h ↦ by
            unfold rel3C1Mat; split <;> first | rfl | omega
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi0 : i.1 = 0
          · rw [hz j i (Or.inr (Or.inr hi0)), zero_mul]
          by_cases hi7 : i.1 = 7
          · rw [hz i l (Or.inr (Or.inl hi7)), mul_zero]
          by_cases hj0 : j.1 = 0
          · rw [hz i l (Or.inl ⟨hi0, fun h ↦ hjl ⟨Fin.ext hj0, Fin.ext h⟩⟩), mul_zero]
          · rw [hz j i (Or.inl ⟨hj0, hi7⟩), zero_mul]
        rw [hs, zero_add]
        have hd : dP1 (withPin := withPin) R (rel3C1Mat R withPin j l) = 0 := by
          unfold rel3C1Mat; split
          case h_5 => exact absurd ⟨Fin.ext (by assumption), Fin.ext (by assumption)⟩ hjl
          case h_12 => exact h0
          all_goals simp only [map_neg, neg_zero, (c0_pa0 R).closed, (c0_pa1 R).closed,
            (c0_pb0 R).closed, (c0_pb1 R).closed,
            (((c0_t R).mul (c0_aq0 R 0)).mul (c0_yQ R)).closed,
            (((c0_t R).mul (c0_aq0 R 1)).mul (c0_yQ R)).closed,
            (((c0_t R).mul (c0_aq0 R 2)).mul (c0_yQ R)).closed,
            (((c0_t R).mul (c0_aq1 R 0)).mul (c0_xQ R)).closed,
            (((c0_t R).mul (c0_aq1 R 1)).mul (c0_xQ R)).closed,
            (((c0_t R).mul (c0_aq1 R 2)).mul (c0_xQ R)).closed]
        rw [hd, smul_zero])

/-- The induced 76-vertex `rel3Cx` twisted complex over `p1Alg R withPin`. -/
def rel3Cx (withPin : Bool) :
    Data (p1Alg R withPin) { p : Fin 12 × SuccIdx // p.2.vert = rel3SlotVert p.1 } :=
  induceSlot (p1SuccData R withPin) 8 SuccIdx.vert (rel3SlotData R withPin)
    (fun _ _ h ↦ p1SuccDelta_eq_zero_of_vert_ne R h)

/-- Restriction of a twisted complex `T` to a single slice `{ i // l i = c }` when `l` is
nondecreasing along `T.δ`. -/
def layerSlice {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}
    {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι) {m : ℕ} (l : ι → Fin m)
    (hmono : ∀ j i, l i < l j → T.δ j i = 0) (c : Fin m) :
    Data A { i : ι // l i = c } where
  deg p := T.deg p.1
  f p := T.f p.1
  f_mem p := T.f_mem p.1
  f_idem p := T.f_idem p.1
  f_d p := T.f_d p.1
  δ p q := T.δ p.1 q.1
  δ_mem p q := T.δ_mem p.1 q.1
  δ_left p q := T.δ_left p.1 q.1
  δ_right p q := T.δ_right p.1 q.1
  mc p q := by
    have hsum : ∑ i : { i : ι // l i = c }, T.δ p.1 i.1 * T.δ i.1 q.1 =
        ∑ i : ι, T.δ p.1 i * T.δ i q.1 := by
      symm
      exact sum_subtype_of_zero (fun i ↦ l i = c) (fun i ↦ T.δ p.1 i * T.δ i q.1) fun i hi ↦ by
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · rw [hmono p.1 i (by rw [p.2]; exact hlt), zero_mul]
        · rw [hmono i q.1 (by rw [q.2]; exact hgt), mul_zero]
    rw [hsum]; exact T.mc p.1 q.1

/-- If `l : ι → Fin m` is nondecreasing along `T.δ` and every `layerSlice` is acyclic, then `T` is
acyclic. -/
theorem isAcyclic_of_layers {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}
    {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι) {m : ℕ} (l : ι → Fin m)
    (hmono : ∀ j i, l i < l j → T.δ j i = 0)
    (hslice : ∀ c : Fin m, IsAcyclic (layerSlice T l hmono c)) :
    IsAcyclic T := by
  have hp : ∀ (r : ℕ) (j i : ι), (l i).1 < r → ¬ (l j).1 < r → T.δ j i = 0 :=
    fun r j i hi hj ↦ hmono j i (Fin.mk_lt_mk.mpr (by omega))
  have hprefix : ∀ (r : ℕ), r ≤ m → IsAcyclic (subBy T (fun i ↦ (l i).1 < r) (hp r)) := by
    intro r hr
    induction r with
    | zero =>
      haveI : IsEmpty { i : ι // (l i).1 < 0 } := ⟨fun ⟨_, h⟩ ↦ Nat.not_lt_zero _ h⟩
      exact isAcyclic_of_isEmpty _
    | succ r ih =>
      let T' := subBy T (fun i ↦ (l i).1 < r + 1) (hp (r + 1))
      have hp' : ∀ j i : { i : ι // (l i).1 < r + 1 },
          (l i.1).1 < r → ¬ (l j.1).1 < r → T'.δ j i = 0 :=
        fun j i hi hj ↦ hp r j.1 i.1 hi hj
      refine isAcyclic_of_split T' (fun i ↦ (l i.1).1 < r) hp' ?_ ?_
      · let eSub : { p : { i : ι // (l i).1 < r + 1 } // (l p.1).1 < r } ≃
            { i : ι // (l i).1 < r } :=
          { toFun := fun p ↦ ⟨p.1.1, p.2⟩
            invFun := fun i ↦ ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, i.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
          (isAcyclic_reindex eSub (ih (Nat.le_of_succ_le hr)))
      · let c : Fin m := ⟨r, hr⟩
        let eQuot : { p : { i : ι // (l i).1 < r + 1 } // ¬ (l p.1).1 < r } ≃
            { i : ι // l i = c } :=
          { toFun := fun p ↦ ⟨p.1.1, Fin.ext (by have h1 := p.1.2; have h2 := p.2; dsimp only [c]; omega)⟩
            invFun := fun i ↦ ⟨⟨i.1, by simp [i.2, c]⟩, by simp [i.2, c]⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
          (isAcyclic_reindex eQuot (hslice c))
  let eAll : ι ≃ { i : ι // (l i).1 < m } :=
    { toFun := fun i ↦ ⟨i, (l i).2⟩
      invFun := fun i ↦ i.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (isAcyclic_reindex eAll (hprefix m le_rfl))

/-- Index type of `rel3Cx`. -/
abbrev Rel3Idx := { p : Fin 12 × SuccIdx // p.2.vert = rel3SlotVert p.1 }

/-- 4-layer topological filtration of `rel3Cx`:
`0`: `r0c/r1c` (24 verts, `kronO2E3`),
`1`: `(0..2, p0x), (2, p0y), (5..8, r0a/b/q)` (24 verts, `4 × rel3C0`),
`2`: `(0..1, p0y), (3..4, p1)` (4 verts, `pairMatch`),
`3`: `(0..2, p0r), (9..11, r1a/b/q)` (24 verts, `3 × rel3C1`). -/
@[reducible] def rel3Layer : Fin 12 × SuccIdx → Fin 4
  | (_, .r0c _) | (_, .r1c _) => 0
  | (0, .p0y) | (1, .p0y) | (3, .p1) | (4, .p1) => 2
  | (_, .p0r) | (_, .r1a _) | (_, .r1b _) | (_, .r1q) => 3
  | _ => 1

lemma sVal_succXP_eq (j i : SuccIdx) :
    sVal (withPin := withPin) R (succXP R) j i = if j = .p0x ∧ i = .p1 then eP1 R 0 else 0 := by
  unfold succXP; rw [val_sSingle_spec R (a := .p0x) (b := .p1) (hs_eP1 R 0)]

lemma sVal_succYP_eq (j i : SuccIdx) :
    sVal (withPin := withPin) R (succYP R) j i = if j = .p0y ∧ i = .p1 then eP1 R 0 else 0 := by
  unfold succYP; rw [val_sSingle_spec R (a := .p0y) (b := .p1) (hs_eP1 R 0)]

lemma sVal_succH1_eq (j i : SuccIdx) :
    sVal (withPin := withPin) R (succH1 R) j i =
      if j = .p1 then
        match i with
        | .r0a 0 => xP R * pa0 R
        | .r0a 1 => xP R * pa1 R
        | .r0b 0 => yP R * pb0 R
        | .r0b 1 => yP R * pb1 R
        | .r0q => succH1_r0q R
        | _ => 0
      else 0 := by
  unfold succH1
  simp only [sVal_add, val_sSingle_spec R (a := .p1) (b := .r0a 0) ((c0_xP R).mul (c0_pa0 R)).spec,
    val_sSingle_spec R (a := .p1) (b := .r0a 1) ((c0_xP R).mul (c0_pa1 R)).spec,
    val_sSingle_spec R (a := .p1) (b := .r0b 0) ((c0_yP R).mul (c0_pb0 R)).spec,
    val_sSingle_spec R (a := .p1) (b := .r0b 1) ((c0_yP R).mul (c0_pb1 R)).spec,
    val_sSingle_spec R (a := .p1) (b := .r0q) (hs_succH1_r0q R)]
  cases j <;> cases i with
  | r0a k | r0b k => fin_cases k <;> simp
  | _ => simp

lemma sVal_succXP_H1_eq (j i : SuccIdx) :
    sVal (withPin := withPin) R (succXP R * succH1 R) j i =
      if j = .p0x then sVal R (succH1 R) .p1 i else 0 := by
  change ∑ l : SuccIdx, sVal R (succXP R) j l * sVal R (succH1 R) l i = _
  rw [Finset.sum_eq_single .p1 (fun l _ hl ↦ by
    rw [sVal_succXP_eq, ite_eq_right (fun ⟨_, h⟩ ↦ hl h), zero_mul]) (by simp), sVal_succXP_eq]
  by_cases hj : j = .p0x
  · subst hj; simp only [and_self, ↓reduceIte]; exact ((succH1 R).cut .p1 i).1
  · simp only [hj, false_and, ↓reduceIte, zero_mul]

lemma sVal_succYP_H1_eq (j i : SuccIdx) :
    sVal (withPin := withPin) R (succYP R * succH1 R) j i =
      if j = .p0y then sVal R (succH1 R) .p1 i else 0 := by
  change ∑ l : SuccIdx, sVal R (succYP R) j l * sVal R (succH1 R) l i = _
  rw [Finset.sum_eq_single .p1 (fun l _ hl ↦ by
    rw [sVal_succYP_eq, ite_eq_right (fun ⟨_, h⟩ ↦ hl h), zero_mul]) (by simp), sVal_succYP_eq]
  by_cases hj : j = .p0y
  · subst hj; simp only [and_self, ↓reduceIte]; exact ((succH1 R).cut .p1 i).1
  · simp only [hj, false_and, ↓reduceIte, zero_mul]

lemma sVal_succXR_r0c (k : Fin 3) (l : Fin 4) :
    sVal (withPin := withPin) R (succXR R) (.r0c k) (.r1c l) =
      if l = k.castSucc then eP1 R 4 else 0 := by
  unfold succXR
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, sVal_add, val_sSingle,
    reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero, zero_add,
    SuccIdx.r0c.injEq, SuccIdx.r1c.injEq, SuccIdx.base, eP1_idem]
  fin_cases k <;> fin_cases l <;> simp

lemma sVal_succYR_r0c (k : Fin 3) (l : Fin 4) :
    sVal (withPin := withPin) R (succYR R) (.r0c k) (.r1c l) =
      if l = k.succ then eP1 R 4 else 0 := by
  unfold succYR
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, sVal_add, val_sSingle,
    reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero, zero_add,
    SuccIdx.r0c.injEq, SuccIdx.r1c.injEq, SuccIdx.base, eP1_idem]
  fin_cases k <;> fin_cases l <;> simp

lemma sVal_succXR_eq_zero_of_r1c_not_r0c {j i : SuccIdx}
    (hi : ∃ l, i = .r1c l) (hj : ∀ k, j ≠ .r0c k) :
    sVal (withPin := withPin) R (succXR R) j i = 0 := by
  rcases hi with ⟨l, rfl⟩
  unfold succXR
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, sVal_add, val_sSingle,
    reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero, zero_add]
  simp only [hj 0, hj 1, hj 2, false_and, ↓reduceIte, add_zero]

lemma sVal_succYR_eq_zero_of_r1c_not_r0c {j i : SuccIdx}
    (hi : ∃ l, i = .r1c l) (hj : ∀ k, j ≠ .r0c k) :
    sVal (withPin := withPin) R (succYR R) j i = 0 := by
  rcases hi with ⟨l, rfl⟩
  unfold succYR
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, sVal_add, val_sSingle,
    reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero, zero_add]
  simp only [hj 0, hj 1, hj 2, false_and, ↓reduceIte, add_zero]

lemma sVal_succH0_p0r (i : SuccIdx) :
    sVal (withPin := withPin) R (succH0 R) .p0r i =
      match i with
      | .r1a 0 => -pa0 R
      | .r1a 1 => -pa1 R
      | .r1b 1 => -pb0 R
      | .r1b 2 => -pb1 R
      | .r1q => succH0_r1q_r R
      | _ => 0 := by
  unfold succH0
  simp only [sVal_add,
    val_sSingle_spec R (a := .p0x) (b := .r1a 0) (hs_spa0 R),
    val_sSingle_spec R (a := .p0r) (b := .r1a 0) (c0_pa0 R).spec.neg,
    val_sSingle_spec R (a := .p0x) (b := .r1a 1) (hs_spa1 R).neg,
    val_sSingle_spec R (a := .p0r) (b := .r1a 1) (c0_pa1 R).spec.neg,
    val_sSingle_spec R (a := .p0x) (b := .r1a 2) (hs_spa2 R).neg,
    val_sSingle_spec R (a := .p0y) (b := .r1b 0) (hs_spb0 R),
    val_sSingle_spec R (a := .p0y) (b := .r1b 1) (hs_spb1 R).neg,
    val_sSingle_spec R (a := .p0r) (b := .r1b 1) (c0_pb0 R).spec.neg,
    val_sSingle_spec R (a := .p0y) (b := .r1b 2) (hs_spb2 R).neg,
    val_sSingle_spec R (a := .p0r) (b := .r1b 2) (c0_pb1 R).spec.neg,
    val_sSingle_spec R (a := .p0r) (b := .r1q) (hs_succH0_r1q_r R),
    val_sSingle_spec R (a := .p0y) (b := .r1q) (hs_succH0_r1q_y R),
    reduceCtorEq, false_and, true_and, ↓reduceIte, add_zero, zero_add]
  cases i with
  | r1a k | r1b k => fin_cases k <;> simp
  | _ => simp

lemma sVal_succH0_eq_zero_of_r1c (j : SuccIdx) (l : Fin 4) :
    sVal (withPin := withPin) R (succH0 R) j (.r1c l) = 0 := by
  unfold succH0
  simp only [sVal_add, val_sSingle, reduceCtorEq, and_false, ↓reduceIte, add_zero]

set_option maxHeartbeats 400000 in
lemma rel3Cx_layer_mono (p q : Rel3Idx) (h : rel3Layer q.1 < rel3Layer p.1) :
    (rel3Cx R withPin).δ p q = 0 := by
  rcases p with ⟨⟨a, j⟩, hj⟩; rcases q with ⟨⟨b, i⟩, hi⟩
  change (if a = b then _ else 0) + sVal R (rel3SlotMat R a b) j i = 0
  have h1 : (if a = b then ((rel3SlotDeg a).negOnePow : ℤ) • p1SuccDelta R withPin j i else 0) = 0 := by
    split_ifs with hab
    · subst hab
      have hd : p1SuccDelta R withPin j i = 0 := by
        unfold p1SuccDelta; split <;> try rfl
        all_goals fin_cases a <;> simp [rel3Layer] at h
      rw [hd, smul_zero]
    · rfl
  have h2 : sVal (withPin := withPin) R (rel3SlotMat R a b) j i = 0 := by
    have hlayer_r1 : ∀ (x : Fin 12 × SuccIdx),
        (match i with | .r1a _ | .r1b _ | .r1q => True | _ => False) →
        ¬ (rel3Layer (b, i) < rel3Layer x) := by
      intro x hi'; cases i <;> try exact hi'.elim
      all_goals exact not_lt.mpr (Fin.le_last _)
    unfold rel3SlotMat; split
    case h_20 => rfl
    case h_1 =>
      rw [sVal_neg, sVal_succYP_eq]; split_ifs with hji
      · rcases hji with ⟨rfl, rfl⟩
        have ha : a = 0 := Fin.ext (by assumption); have hb : b = 3 := Fin.ext (by assumption)
        subst ha hb; simp [rel3Layer] at h
      · exact neg_zero
    case h_4 =>
      rw [sVal_neg, sVal_succXP_eq]; split_ifs with hji
      · rcases hji with ⟨rfl, rfl⟩
        have ha : a = 1 := Fin.ext (by assumption); have hb : b = 3 := Fin.ext (by assumption)
        subst ha hb; simp [rel3Layer] at h
      · exact neg_zero
    case h_8 =>
      rw [sVal_neg, sVal_succXP_eq]; split_ifs with hji
      · rcases hji with ⟨rfl, rfl⟩
        have ha : a = 2 := Fin.ext (by assumption); have hb : b = 4 := Fin.ext (by assumption)
        subst ha hb; simp [rel3Layer] at h
      · exact neg_zero
    case h_5 =>
      rw [sVal_succYP_eq]; split_ifs with hji
      · rcases hji with ⟨rfl, rfl⟩
        have ha : a = 1 := Fin.ext (by assumption); have hb : b = 4 := Fin.ext (by assumption)
        subst ha hb; simp [rel3Layer] at h
      · rfl
    case h_2 | h_6 | h_9 =>
      rw [sVal_succXP_H1_eq]; split_ifs with hj'
      · subst hj'
        rename_i _ _ ha hb
        have h12 : ∀ {x : Fin 12} {n : ℕ}, x.1 = n → (hn : n < 12 := by decide) → x = ⟨n, hn⟩ := fun h _ ↦ Fin.ext h
        have ha' := h12 ha; have hb' := h12 hb; subst ha' hb'
        rw [sVal_succH1_eq]; cases i with
        | r0a _ | r0b _ | r0q => simp [rel3Layer] at h
        | _ => simp
      · rfl
    case h_10 =>
      rw [sVal_succYP_H1_eq]; split_ifs with hj'
      · subst hj'
        have ha' : a = 2 := Fin.ext (by assumption); have hb' : b = 8 := Fin.ext (by assumption); subst ha' hb'
        rw [sVal_succH1_eq]; cases i with
        | r0a _ | r0b _ | r0q => simp [rel3Layer] at h
        | _ => simp
      · rfl
    case h_3 | h_7 | h_11 =>
      rename_i _ _ ha hb
      have h12 : ∀ {x : Fin 12} {n : ℕ}, x.1 = n → (hn : n < 12 := by decide) → x = ⟨n, hn⟩ := fun h _ ↦ Fin.ext h
      have hb' := h12 hb; subst hb'
      cases i with
      | r1c l => simp only [sVal_neg, sVal_succH0_eq_zero_of_r1c, neg_zero]
      | r1a _ | r1b _ | r1q => exact absurd h (hlayer_r1 _ trivial)
      | _ => simp [SuccIdx.vert, rel3SlotVert] at hi
    case h_12 | h_13 =>
      rename_i _ _ ha hb
      have h12 : ∀ {x : Fin 12} {n : ℕ}, x.1 = n → (hn : n < 12 := by decide) → x = ⟨n, hn⟩ := fun h _ ↦ Fin.ext h
      have hb' := h12 hb; subst hb'
      cases i with
      | r1c l =>
        change ∑ r : SuccIdx, sVal R (succH1 R) j r * sVal R (succXR R) r (.r1c l) = 0
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr : ∃ k, r = .r0c k
        · rcases hr with ⟨k, rfl⟩; rw [sVal_succH1_eq]; simp
        · push_neg at hr; rw [sVal_succXR_eq_zero_of_r1c_not_r0c R ⟨l, rfl⟩ hr, mul_zero]
      | r1a _ | r1b _ | r1q => exact absurd h (hlayer_r1 _ trivial)
      | _ => simp [SuccIdx.vert, rel3SlotVert] at hi
    case h_14 =>
      rename_i _ _ ha hb
      have h12 : ∀ {x : Fin 12} {n : ℕ}, x.1 = n → (hn : n < 12 := by decide) → x = ⟨n, hn⟩ := fun h _ ↦ Fin.ext h
      have hb' := h12 hb; subst hb'
      cases i with
      | r1c l =>
        by_cases hjc : ∃ k, j = .r0c k
        · rcases hjc with ⟨k, rfl⟩; simp [rel3Layer] at h
        · exact sVal_succYR_eq_zero_of_r1c_not_r0c R ⟨l, rfl⟩ (by push_neg at hjc; exact hjc)
      | r1a _ | r1b _ | r1q => exact absurd h (hlayer_r1 _ trivial)
      | _ => simp [SuccIdx.vert, rel3SlotVert] at hi
    case h_15 | h_17 | h_19 =>
      rename_i _ _ ha hb
      have h12 : ∀ {x : Fin 12} {n : ℕ}, x.1 = n → (hn : n < 12 := by decide) → x = ⟨n, hn⟩ := fun h _ ↦ Fin.ext h
      have hb' := h12 hb; subst hb'
      cases i with
      | r1c l =>
        by_cases hjc : ∃ k, j = .r0c k
        · rcases hjc with ⟨k, rfl⟩; simp [rel3Layer] at h
        · exact sVal_succXR_eq_zero_of_r1c_not_r0c R ⟨l, rfl⟩ (by push_neg at hjc; exact hjc)
      | r1a _ | r1b _ | r1q => exact absurd h (hlayer_r1 _ trivial)
      | _ => simp [SuccIdx.vert, rel3SlotVert] at hi
    case h_16 | h_18 =>
      rename_i _ _ ha hb
      have h12 : ∀ {x : Fin 12} {n : ℕ}, x.1 = n → (hn : n < 12 := by decide) → x = ⟨n, hn⟩ := fun h _ ↦ Fin.ext h
      have hb' := h12 hb; subst hb'
      cases i with
      | r1c l =>
        by_cases hjc : ∃ k, j = .r0c k
        · rcases hjc with ⟨k, rfl⟩; simp [rel3Layer] at h
        · rw [sVal_neg, sVal_succYR_eq_zero_of_r1c_not_r0c R ⟨l, rfl⟩ (by push_neg at hjc; exact hjc), neg_zero]
      | r1a _ | r1b _ | r1q => exact absurd h (hlayer_r1 _ trivial)
      | _ => simp [SuccIdx.vert, rel3SlotVert] at hi
  exact (congrArg₂ (· + ·) h1 h2).trans (add_zero _)

private lemma rel3Layer_eq_zero {p : Rel3Idx} (h : rel3Layer p.1 = 0) :
    (∃ k, p.1.2 = .r0c k) ∨ (∃ k, p.1.2 = .r1c k) := by
  rcases p with ⟨⟨a, j⟩, _⟩
  cases j with
  | r0c k => exact Or.inl ⟨k, rfl⟩
  | r1c k => exact Or.inr ⟨k, rfl⟩
  | p0y | p1 => fin_cases a <;> simp [rel3Layer] at h
  | _ => simp [rel3Layer] at h

private lemma rel3Layer_eq_three {p : Rel3Idx} (h : rel3Layer p.1 = 3) :
    p.1.2 = .p0r ∨ (∃ k, p.1.2 = .r1a k) ∨ (∃ k, p.1.2 = .r1b k) ∨ p.1.2 = .r1q := by
  rcases p with ⟨⟨a, j⟩, _⟩
  cases j with
  | p0r => exact Or.inl rfl
  | r1a k => exact Or.inr (Or.inl ⟨k, rfl⟩)
  | r1b k => exact Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))
  | r1q => exact Or.inr (Or.inr (Or.inr rfl))
  | p0y | p1 => fin_cases a <;> simp [rel3Layer] at h
  | _ => simp [rel3Layer] at h

private lemma kronO2E3Mat_block (r : Fin 4) (v : Fin 3) (k' : Fin 3) (m' : Fin 4) :
    kronO2E3Mat ⟨3 * r.1 + k'.1, by omega⟩ ⟨4 * v.1 + m'.1, by omega⟩ =
      match r.1, v.1 with
      | 0, 0 => if m' = k'.succ then 1 else 0
      | 1, 0 => if m' = k'.castSucc then 1 else 0
      | 1, 1 => if m' = k'.succ then -1 else 0
      | 2, 1 => if m' = k'.castSucc then 1 else 0
      | 2, 2 => if m' = k'.succ then -1 else 0
      | 3, 2 => if m' = k'.castSucc then 1 else 0
      | _, _ => 0 := by revert r v k' m'; decide

private def rel3LayerFn (p : Rel3Idx) : Fin 4 := rel3Layer p.1

private lemma rel3LayerFn_mono {withPin : Bool} (j i : Rel3Idx)
    (h : rel3LayerFn i < rel3LayerFn j) :
    (push (p1LocUHom R withPin) (rel3Cx R withPin)).δ j i = 0 := by
  change (p1LocUHom R withPin).toAlgebraHom ((rel3Cx R withPin).δ j i) = 0
  rw [rel3Cx_layer_mono R j i h, map_zero]

private def rel3L0Bwd : Fin 12 ⊕ Fin 12 → { p : Rel3Idx // rel3LayerFn p = 0 }
  | .inl r => ⟨⟨⟨⟨5 + r.1 / 3, by omega⟩, .r0c ⟨r.1 % 3, by omega⟩⟩, by fin_cases r <;> rfl⟩, rfl⟩
  | .inr v => ⟨⟨⟨⟨9 + v.1 / 4, by omega⟩, .r1c ⟨v.1 % 4, by omega⟩⟩, by fin_cases v <;> rfl⟩, rfl⟩

private lemma rel3Vert0_bounds {a : Fin 12} (h : rel3SlotVert a = 0) : a.1 < 3 := by
  fin_cases a <;> simp [rel3SlotVert] at h ⊢

private lemma rel3Vert2_bounds {a : Fin 12} (h : rel3SlotVert a = 2) : 5 ≤ a.1 ∧ a.1 ≤ 8 := by
  fin_cases a <;> simp [rel3SlotVert] at h ⊢

private lemma rel3Vert3_bounds {a : Fin 12} (h : rel3SlotVert a = 3) : 9 ≤ a.1 := by
  fin_cases a <;> simp [rel3SlotVert] at h ⊢

private def rel3L0Equiv : { p : Rel3Idx // rel3LayerFn p = 0 } ≃ Fin 12 ⊕ Fin 12 where
  toFun := fun ⟨⟨⟨a, j⟩, hj⟩, hl⟩ ↦
    match j, hj, hl with
    | .r0c k, hj, _ => .inl ⟨3 * (a.1 - 5) + k.1, by have := rel3Vert2_bounds (a := a) hj.symm; omega⟩
    | .r1c k, hj, _ => .inr ⟨4 * (a.1 - 9) + k.1, by have := rel3Vert3_bounds (a := a) hj.symm; omega⟩
    | .p0x, _, hl | .p0r, _, hl | .r0a _, _, hl | .r0b _, _, hl | .r0q, _, hl
    | .r1a _, _, hl | .r1b _, _, hl | .r1q, _, hl | .e, _, hl | .h, _, hl
    | .q0, _, hl | .q1r, _, hl | .q1x, _, hl | .q1y, _, hl => absurd hl (by simp [rel3LayerFn, rel3Layer])
    | .p0y, _, hl | .p1, _, hl => absurd hl (by fin_cases a <;> simp [rel3LayerFn, rel3Layer])
  invFun := rel3L0Bwd
  left_inv := fun ⟨⟨⟨a, j⟩, hj⟩, hl⟩ ↦ by
    cases j with
    | r0c k =>
      have ha := rel3Vert2_bounds (a := a) hj.symm
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · apply Fin.ext; dsimp [rel3L0Bwd]; omega
      · dsimp [rel3L0Bwd]; congr 1; apply Fin.ext; dsimp; omega
    | r1c k =>
      have ha := rel3Vert3_bounds (a := a) hj.symm
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · apply Fin.ext; dsimp [rel3L0Bwd]; omega
      · dsimp [rel3L0Bwd]; congr 1; apply Fin.ext; dsimp; omega
    | p0y | p1 => exact absurd hl (by fin_cases a <;> simp [rel3LayerFn, rel3Layer])
    | _ => exact absurd hl (by simp [rel3LayerFn, rel3Layer])
  right_inv := fun x ↦ by
    rcases x with r | v
    · apply Sum.inl.inj_iff.mpr; apply Fin.ext; dsimp [rel3L0Bwd]; omega
    · apply Sum.inr.inj_iff.mpr; apply Fin.ext; dsimp [rel3L0Bwd]; omega

set_option maxHeartbeats 400000 in
private lemma rel3Layer0_acyc (withPin : Bool) :
    IsAcyclic (layerSlice (push (p1LocUHom R withPin) (rel3Cx R withPin))
      rel3LayerFn (rel3LayerFn_mono R) 0) := by
  let f := p1LocUHom R withPin
  let fA := f.toAlgebraHom
  have hfA_zero : fA (0 : pathAlgebra R (P1V withPin)) = 0 := fA.map_zero
  have hfA_zsmul : ∀ (z : ℤ) (x : pathAlgebra R (P1V withPin)), fA (z • x) = z • fA x :=
    fun z x ↦ map_zsmul fA z x
  have hK := isAcyclic_kronO2E3 (A := p1LocU R withPin) (p1U R (eP1 R 4))
    (f.map_grading 0 _ (eP1_mem R 4))
    ((fA.map_mul (eP1 R 4) (eP1 R 4)).symm.trans (congrArg fA (eP1_idem R 4)))
    ((f.map_d (eP1 R 4)).symm.trans ((congrArg fA (eP1_d R 4)).trans fA.map_zero))
    1
  have hsub : IsAcyclic (reindex (layerSlice (push f (rel3Cx R withPin))
      rel3LayerFn (rel3LayerFn_mono R) 0) rel3L0Equiv.symm) := by
    refine isAcyclic_of_congr (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_) hK
    · rcases x with r | v
      · fin_cases r <;> rfl
      · fin_cases v <;> rfl
    · rcases x with r | v <;> rfl
    · have hite : ∀ {P : Prop} [Decidable P] (z : ℤ),
          (if P then z else 0) • eP1 (withPin := withPin) R 4 =
            if P then z • eP1 R 4 else 0 := by intro P _ z; split_ifs <;> simp
      have hite1 : ∀ {P : Prop} [Decidable P],
          (if P then (1 : ℤ) else 0) • eP1 (withPin := withPin) R 4 =
            if P then eP1 R 4 else 0 := by intro P _; split_ifs <;> simp
      have hitem1 : ∀ {P : Prop} [Decidable P],
          (if P then (-1 : ℤ) else 0) • eP1 (withPin := withPin) R 4 =
            -(if P then eP1 R 4 else 0) := by intro P _; split_ifs <;> simp
      rcases x with r | v <;> rcases y with r' | v'
      · change 0 = fA ((if _ then _ else 0) + sVal R (rel3SlotMat R ⟨5 + r.1 / 3, _⟩ ⟨5 + r'.1 / 3, _⟩)
          (.r0c ⟨r.1 % 3, _⟩) (.r0c ⟨r'.1 % 3, _⟩))
        have hM : rel3SlotMat (withPin := withPin) R ⟨5 + r.1 / 3, by omega⟩ ⟨5 + r'.1 / 3, by omega⟩ = 0 := by
          unfold rel3SlotMat; split <;> first | rfl | (dsimp only at *; omega)
        have h00 : (if (⟨5 + r.1 / 3, by omega⟩ : Fin 12) = ⟨5 + r'.1 / 3, by omega⟩ then
              ((rel3SlotDeg ⟨5 + r.1 / 3, by omega⟩).negOnePow : ℤ) •
                p1SuccDelta R withPin (.r0c ⟨r.1 % 3, by omega⟩) (.r0c ⟨r'.1 % 3, by omega⟩) else 0) +
            sVal R (rel3SlotMat R ⟨5 + r.1 / 3, by omega⟩ ⟨5 + r'.1 / 3, by omega⟩)
              (.r0c ⟨r.1 % 3, by omega⟩) (.r0c ⟨r'.1 % 3, by omega⟩) = (0 : pathAlgebra R (P1V withPin)) := by
          rw [hM, show p1SuccDelta R withPin (.r0c ⟨r.1 % 3, by omega⟩) (.r0c ⟨r'.1 % 3, by omega⟩) = 0 from rfl,
            smul_zero, ite_self]
          exact add_zero (0 : pathAlgebra R (P1V withPin))
        exact hfA_zero.symm.trans (congrArg fA h00).symm
      · change kronO2E3Mat r v' • fA (eP1 R 4) = fA ((if (⟨5 + r.1 / 3, by omega⟩ : Fin 12) = ⟨9 + v'.1 / 4, by omega⟩ then
            ((rel3SlotDeg ⟨5 + r.1 / 3, by omega⟩).negOnePow : ℤ) •
              p1SuccDelta R withPin (.r0c ⟨r.1 % 3, by omega⟩) (.r1c ⟨v'.1 % 4, by omega⟩) else 0) +
          sVal R (rel3SlotMat R ⟨5 + r.1 / 3, by omega⟩ ⟨9 + v'.1 / 4, by omega⟩)
            (.r0c ⟨r.1 % 3, by omega⟩) (.r1c ⟨v'.1 % 4, by omega⟩))
        refine (hfA_zsmul _ _).symm.trans (congrArg fA ?_)
        have hne : (⟨5 + r.1 / 3, by omega⟩ : Fin 12) ≠ ⟨9 + v'.1 / 4, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hne]
        refine Eq.trans ?_ (zero_add (sVal (withPin := withPin) R
          (rel3SlotMat R ⟨5 + r.1 / 3, by omega⟩ ⟨9 + v'.1 / 4, by omega⟩)
          (.r0c ⟨r.1 % 3, by omega⟩) (.r1c ⟨v'.1 % 4, by omega⟩))).symm
        let rq : Fin 4 := ⟨r.1 / 3, by omega⟩
        let rk : Fin 3 := ⟨r.1 % 3, by omega⟩
        let vq : Fin 3 := ⟨v'.1 / 4, by omega⟩
        let vk : Fin 4 := ⟨v'.1 % 4, by omega⟩
        have hr_eq : r = ⟨3 * rq.1 + rk.1, by omega⟩ := Fin.ext (by dsimp [rq, rk]; omega)
        have hv_eq : v' = ⟨4 * vq.1 + vk.1, by omega⟩ := Fin.ext (by dsimp [vq, vk]; omega)
        rw [show kronO2E3Mat r v' = kronO2E3Mat ⟨3 * rq.1 + rk.1, by omega⟩ ⟨4 * vq.1 + vk.1, by omega⟩
              from congrArg₂ kronO2E3Mat hr_eq hv_eq, kronO2E3Mat_block rq vq rk vk]
        have hblock : ∀ (rq' : Fin 4) (vq' : Fin 3),
            (match rq'.1, vq'.1 with
              | 0, 0 => if vk = rk.succ then (1 : ℤ) else 0
              | 1, 0 => if vk = rk.castSucc then 1 else 0
              | 1, 1 => if vk = rk.succ then -1 else 0
              | 2, 1 => if vk = rk.castSucc then 1 else 0
              | 2, 2 => if vk = rk.succ then -1 else 0
              | 3, 2 => if vk = rk.castSucc then 1 else 0
              | _, _ => 0) • eP1 (withPin := withPin) R 4 =
            sVal R (rel3SlotMat R ⟨5 + rq'.1, by omega⟩ ⟨9 + vq'.1, by omega⟩) (.r0c rk) (.r1c vk) := by
          intro rq' vq'; fin_cases rq' <;> fin_cases vq'
          · exact hite1.trans (sVal_succYR_r0c R rk vk).symm
          · exact zero_smul ℤ _
          · exact zero_smul ℤ _
          · exact hite1.trans (sVal_succXR_r0c R rk vk).symm
          · exact hitem1.trans ((sVal_neg _ _ _ _).trans (congrArg Neg.neg (sVal_succYR_r0c R rk vk))).symm
          · exact zero_smul ℤ _
          · exact zero_smul ℤ _
          · exact hite1.trans (sVal_succXR_r0c R rk vk).symm
          · exact hitem1.trans ((sVal_neg _ _ _ _).trans (congrArg Neg.neg (sVal_succYR_r0c R rk vk))).symm
          · exact zero_smul ℤ _
          · exact zero_smul ℤ _
          · exact hite1.trans (sVal_succXR_r0c R rk vk).symm
        exact hblock rq vq
      · have hM : rel3SlotMat (withPin := withPin) R ⟨9 + v.1 / 4, by omega⟩ ⟨5 + r'.1 / 3, by omega⟩ = 0 := by
          unfold rel3SlotMat; split <;> first | rfl | (dsimp only at *; omega)
        have h00 : (if (⟨9 + v.1 / 4, by omega⟩ : Fin 12) = ⟨5 + r'.1 / 3, by omega⟩ then
              ((rel3SlotDeg ⟨9 + v.1 / 4, by omega⟩).negOnePow : ℤ) •
                p1SuccDelta R withPin (.r1c ⟨v.1 % 4, by omega⟩) (.r0c ⟨r'.1 % 3, by omega⟩) else 0) +
            sVal R (rel3SlotMat R ⟨9 + v.1 / 4, by omega⟩ ⟨5 + r'.1 / 3, by omega⟩)
              (.r1c ⟨v.1 % 4, by omega⟩) (.r0c ⟨r'.1 % 3, by omega⟩) = (0 : pathAlgebra R (P1V withPin)) := by
          rw [hM, show p1SuccDelta R withPin (.r1c ⟨v.1 % 4, by omega⟩) (.r0c ⟨r'.1 % 3, by omega⟩) = 0 from rfl,
            smul_zero, ite_self]
          exact add_zero (0 : pathAlgebra R (P1V withPin))
        exact hfA_zero.symm.trans (congrArg fA h00).symm
      · have hM : rel3SlotMat (withPin := withPin) R ⟨9 + v.1 / 4, by omega⟩ ⟨9 + v'.1 / 4, by omega⟩ = 0 := by
          unfold rel3SlotMat; split <;> first | rfl | (dsimp only at *; omega)
        have h00 : (if (⟨9 + v.1 / 4, by omega⟩ : Fin 12) = ⟨9 + v'.1 / 4, by omega⟩ then
              ((rel3SlotDeg ⟨9 + v.1 / 4, by omega⟩).negOnePow : ℤ) •
                p1SuccDelta R withPin (.r1c ⟨v.1 % 4, by omega⟩) (.r1c ⟨v'.1 % 4, by omega⟩) else 0) +
            sVal R (rel3SlotMat R ⟨9 + v.1 / 4, by omega⟩ ⟨9 + v'.1 / 4, by omega⟩)
              (.r1c ⟨v.1 % 4, by omega⟩) (.r1c ⟨v'.1 % 4, by omega⟩) = (0 : pathAlgebra R (P1V withPin)) := by
          rw [hM, show p1SuccDelta R withPin (.r1c ⟨v.1 % 4, by omega⟩) (.r1c ⟨v'.1 % 4, by omega⟩) = 0 from rfl,
            smul_zero, ite_self]
          exact add_zero (0 : pathAlgebra R (P1V withPin))
        exact hfA_zero.symm.trans (congrArg fA h00).symm
  exact isAcyclic_of_congr
    (fun p ↦ by simp [reindex, f]) (fun p ↦ by simp [reindex, f]) (fun p q ↦ by simp [reindex, f])
    (isAcyclic_reindex rel3L0Equiv hsub)

private def rel3L1Bwd : (Σ _ : Fin 4, Fin 6) → { p : Rel3Idx // rel3LayerFn p = 1 }
  | ⟨⟨0, _⟩, 0⟩ => ⟨⟨(0, .p0x), rfl⟩, rfl⟩
  | ⟨⟨1, _⟩, 0⟩ => ⟨⟨(1, .p0x), rfl⟩, rfl⟩
  | ⟨⟨2, _⟩, 0⟩ => ⟨⟨(2, .p0x), rfl⟩, rfl⟩
  | ⟨⟨3, _⟩, 0⟩ => ⟨⟨(2, .p0y), rfl⟩, rfl⟩
  | ⟨⟨_ + 4, h⟩, 0⟩ => absurd h (by omega)
  | ⟨c, 1⟩ => ⟨⟨(⟨5 + c.1, by omega⟩, .r0a 0), by fin_cases c <;> rfl⟩, by fin_cases c <;> rfl⟩
  | ⟨c, 2⟩ => ⟨⟨(⟨5 + c.1, by omega⟩, .r0a 1), by fin_cases c <;> rfl⟩, by fin_cases c <;> rfl⟩
  | ⟨c, 3⟩ => ⟨⟨(⟨5 + c.1, by omega⟩, .r0b 0), by fin_cases c <;> rfl⟩, by fin_cases c <;> rfl⟩
  | ⟨c, 4⟩ => ⟨⟨(⟨5 + c.1, by omega⟩, .r0b 1), by fin_cases c <;> rfl⟩, by fin_cases c <;> rfl⟩
  | ⟨c, 5⟩ => ⟨⟨(⟨5 + c.1, by omega⟩, .r0q), by fin_cases c <;> rfl⟩, by fin_cases c <;> rfl⟩

private def rel3L1Equiv : { p : Rel3Idx // rel3LayerFn p = 1 } ≃ (Σ _ : Fin 4, Fin 6) where
  toFun := fun ⟨⟨⟨a, j⟩, hj⟩, hl⟩ ↦
    match j, hj, hl with
    | .p0x, hj, _ => ⟨⟨a.1, by have := rel3Vert0_bounds (a := a) hj.symm; omega⟩, 0⟩
    | .p0y, _, _ => ⟨3, 0⟩
    | .r0a k, hj, _ => ⟨⟨a.1 - 5, by have := rel3Vert2_bounds (a := a) hj.symm; omega⟩, ⟨1 + k.1, by omega⟩⟩
    | .r0b k, hj, _ => ⟨⟨a.1 - 5, by have := rel3Vert2_bounds (a := a) hj.symm; omega⟩, ⟨3 + k.1, by omega⟩⟩
    | .r0q, hj, _ => ⟨⟨a.1 - 5, by have := rel3Vert2_bounds (a := a) hj.symm; omega⟩, 5⟩
    | .p0r, _, hl | .r0c _, _, hl | .r1a _, _, hl | .r1b _, _, hl | .r1c _, _, hl | .r1q, _, hl =>
        absurd hl (by simp [rel3LayerFn, rel3Layer])
    | .e, hj, _ | .h, hj, _ | .q0, hj, _ | .q1r, hj, _ | .q1x, hj, _ | .q1y, hj, _ =>
        absurd hj (by fin_cases a <;> simp [SuccIdx.vert, rel3SlotVert])
    | .p1, hj, hl =>
        absurd rfl (by
          exfalso
          fin_cases a <;> first
            | (simp [SuccIdx.vert, rel3SlotVert] at hj; done)
            | (simp [rel3LayerFn, rel3Layer] at hl; done) : (True ≠ True))
  invFun := rel3L1Bwd
  left_inv := fun ⟨⟨⟨a, j⟩, hj⟩, hl⟩ ↦ by
    cases j with
    | p0x | p0y => fin_cases a <;> first | rfl | (simp [SuccIdx.vert, rel3SlotVert] at hj; done) | (simp [rel3LayerFn, rel3Layer] at hl; done)
    | r0q => fin_cases a <;> first | rfl | (simp [SuccIdx.vert, rel3SlotVert] at hj; done)
    | r0a k | r0b k => fin_cases a <;> (try (simp [SuccIdx.vert, rel3SlotVert] at hj; done)) <;> fin_cases k <;> rfl
    | p1 => fin_cases a <;> first | (simp [SuccIdx.vert, rel3SlotVert] at hj; done) | (simp [rel3LayerFn, rel3Layer] at hl; done)
    | e | h | q0 | q1r | q1x | q1y => fin_cases a <;> simp [SuccIdx.vert, rel3SlotVert] at hj
    | _ => exact absurd hl (by simp [rel3LayerFn, rel3Layer])
  right_inv := fun ⟨c, idx⟩ ↦ by fin_cases c <;> fin_cases idx <;> rfl

set_option maxHeartbeats 400000 in
private lemma rel3Layer1_acyc (withPin : Bool)
    (hC0 : IsAcyclic (push (p1LocUHom R withPin) (rel3C0 R withPin))) :
    IsAcyclic (layerSlice (push (p1LocUHom R withPin) (rel3Cx R withPin))
      rel3LayerFn (rel3LayerFn_mono R) 1) := by
  let f := p1LocUHom R withPin
  let fA := f.toAlgebraHom
  have hfA_zero : fA (0 : pathAlgebra R (P1V withPin)) = 0 := fA.map_zero
  have hsub : IsAcyclic (reindex (layerSlice (push f (rel3Cx R withPin))
      rel3LayerFn (rel3LayerFn_mono R) 1) rel3L1Equiv.symm) := by
    refine isAcyclic_of_congr (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_)
      (isAcyclic_sigmaCol (fun _ : Fin 4 ↦ hC0))
    · rcases x with ⟨c, idx⟩; fin_cases c <;> fin_cases idx <;> rfl
    · rcases x with ⟨c, idx⟩; fin_cases c <;> fin_cases idx <;> rfl
    · rcases x with ⟨cx, ix⟩; rcases y with ⟨cy, iy⟩
      by_cases hix : ix = 0
      · subst hix
        by_cases hiy : iy = 0
        · subst hiy
          have h00 : (if (rel3L1Bwd ⟨cx, 0⟩).1.1.1 = (rel3L1Bwd ⟨cy, 0⟩).1.1.1 then
                ((rel3SlotDeg (rel3L1Bwd ⟨cx, 0⟩).1.1.1).negOnePow : ℤ) •
                  p1SuccDelta R withPin (rel3L1Bwd ⟨cx, 0⟩).1.1.2 (rel3L1Bwd ⟨cy, 0⟩).1.1.2 else 0) +
              sVal R (rel3SlotMat R (rel3L1Bwd ⟨cx, 0⟩).1.1.1 (rel3L1Bwd ⟨cy, 0⟩).1.1.1)
                (rel3L1Bwd ⟨cx, 0⟩).1.1.2 (rel3L1Bwd ⟨cy, 0⟩).1.1.2 = (0 : pathAlgebra R (P1V withPin)) := by
            have hM : rel3SlotMat (withPin := withPin) R (rel3L1Bwd ⟨cx, 0⟩).1.1.1 (rel3L1Bwd ⟨cy, 0⟩).1.1.1 = 0 := by
              fin_cases cx <;> fin_cases cy <;> rfl
            have hd : p1SuccDelta R withPin (rel3L1Bwd ⟨cx, 0⟩).1.1.2 (rel3L1Bwd ⟨cy, 0⟩).1.1.2 = 0 := by
              fin_cases cx <;> fin_cases cy <;> rfl
            rw [hM, hd, smul_zero, ite_self]; exact add_zero (0 : pathAlgebra R (P1V withPin))
          have hL : (sigmaCol (fun _ : Fin 4 ↦ push f (rel3C0 R withPin))).δ ⟨cx, 0⟩ ⟨cy, 0⟩ = 0 := by
            by_cases h : cx = cy
            · subst h; exact (dif_pos rfl).trans hfA_zero
            · exact dif_neg h
          exact hL.trans (hfA_zero.symm.trans (congrArg fA h00).symm)
        · have hcx_slot : (rel3L1Bwd ⟨cx, 0⟩).1.1.1 ≠ (rel3L1Bwd ⟨cy, iy⟩).1.1.1 := by
            fin_cases cx <;> fin_cases cy <;> fin_cases iy <;> (try exact absurd rfl hiy) <;> decide
          by_cases hxy : cx = cy
          · subst hxy
            have hcore : rel3C0Mat (withPin := withPin) R 0 iy =
                sVal R (rel3SlotMat R (rel3L1Bwd ⟨cx, 0⟩).1.1.1 (rel3L1Bwd ⟨cx, iy⟩).1.1.1)
                  (rel3L1Bwd ⟨cx, 0⟩).1.1.2 (rel3L1Bwd ⟨cx, iy⟩).1.1.2 := by
              have hxp : ∀ i, sVal (withPin := withPin) R (succXP R * succH1 R) .p0x i =
                  sVal R (succH1 R) .p1 i := fun i ↦ (sVal_succXP_H1_eq R .p0x i).trans (ite_eq_left rfl)
              have hyp : ∀ i, sVal (withPin := withPin) R (succYP R * succH1 R) .p0y i =
                  sVal R (succH1 R) .p1 i := fun i ↦ (sVal_succYP_H1_eq R .p0y i).trans (ite_eq_left rfl)
              let h1_val : SuccIdx → pathAlgebra R (P1V withPin)
                | .r0a 0 => xP R * pa0 R
                | .r0a 1 => xP R * pa1 R
                | .r0b 0 => yP R * pb0 R
                | .r0b 1 => yP R * pb1 R
                | .r0q => succH1_r0q R
                | _ => 0
              have hh1 : ∀ (x : pathAlgebra R (P1V withPin)) (i : SuccIdx),
                  x = h1_val i → x = sVal R (succH1 R) .p1 i := fun x i h ↦
                h.trans ((ite_eq_left rfl).symm.trans (sVal_succH1_eq R .p1 i).symm)
              by_cases hcx3 : cx = 3
              · subst hcx3
                rw [show sVal (withPin := withPin) R (rel3SlotMat R (rel3L1Bwd ⟨3, 0⟩).1.1.1
                    (rel3L1Bwd ⟨3, iy⟩).1.1.1) (rel3L1Bwd ⟨3, 0⟩).1.1.2 (rel3L1Bwd ⟨3, iy⟩).1.1.2 =
                    sVal R (succYP R * succH1 R) .p0y (rel3L1Bwd ⟨3, iy⟩).1.1.2 by
                      fin_cases iy <;> (try exact absurd rfl hiy) <;> rfl, hyp]
                exact hh1 _ _ (by fin_cases iy <;> (try exact absurd rfl hiy) <;> rfl)
              · rw [show sVal (withPin := withPin) R (rel3SlotMat R (rel3L1Bwd ⟨cx, 0⟩).1.1.1
                    (rel3L1Bwd ⟨cx, iy⟩).1.1.1) (rel3L1Bwd ⟨cx, 0⟩).1.1.2 (rel3L1Bwd ⟨cx, iy⟩).1.1.2 =
                    sVal R (succXP R * succH1 R) .p0x (rel3L1Bwd ⟨cx, iy⟩).1.1.2 by
                      fin_cases cx <;> (try exact absurd rfl hcx3) <;>
                        fin_cases iy <;> (try exact absurd rfl hiy) <;> rfl, hxp]
                exact hh1 _ _ (by fin_cases cx <;> (try exact absurd rfl hcx3) <;>
                  fin_cases iy <;> (try exact absurd rfl hiy) <;> rfl)
            refine (dite_eq_left rfl : (sigmaCol (fun _ : Fin 4 ↦ push f (rel3C0 R withPin))).δ ⟨cx, 0⟩ ⟨cx, iy⟩ =
              fA (rel3C0Mat R withPin 0 iy)).trans (congrArg fA (show rel3C0Mat R withPin 0 iy =
                (if (rel3L1Bwd ⟨cx, 0⟩).1.1.1 = (rel3L1Bwd ⟨cx, iy⟩).1.1.1 then
                    ((rel3SlotDeg (rel3L1Bwd ⟨cx, 0⟩).1.1.1).negOnePow : ℤ) •
                      p1SuccDelta R withPin (rel3L1Bwd ⟨cx, 0⟩).1.1.2 (rel3L1Bwd ⟨cx, iy⟩).1.1.2 else 0) +
                  sVal R (rel3SlotMat R (rel3L1Bwd ⟨cx, 0⟩).1.1.1 (rel3L1Bwd ⟨cx, iy⟩).1.1.1)
                    (rel3L1Bwd ⟨cx, 0⟩).1.1.2 (rel3L1Bwd ⟨cx, iy⟩).1.1.2 by
              rw [ite_eq_right hcx_slot]
              exact hcore.trans (zero_add (M := pathAlgebra R (P1V withPin)) _).symm))
          · have hM0 : (if (rel3L1Bwd ⟨cx, 0⟩).1.1.1 = (rel3L1Bwd ⟨cy, iy⟩).1.1.1 then
                  ((rel3SlotDeg (rel3L1Bwd ⟨cx, 0⟩).1.1.1).negOnePow : ℤ) •
                    p1SuccDelta R withPin (rel3L1Bwd ⟨cx, 0⟩).1.1.2 (rel3L1Bwd ⟨cy, iy⟩).1.1.2 else 0) +
                sVal R (rel3SlotMat R (rel3L1Bwd ⟨cx, 0⟩).1.1.1 (rel3L1Bwd ⟨cy, iy⟩).1.1.1)
                  (rel3L1Bwd ⟨cx, 0⟩).1.1.2 (rel3L1Bwd ⟨cy, iy⟩).1.1.2 = (0 : pathAlgebra R (P1V withPin)) := by
              have hi0 : (rel3L1Bwd ⟨cy, iy⟩).1.1.1 = ⟨5 + cy.1, by omega⟩ := by
                fin_cases cy <;> fin_cases iy <;> (try exact absurd rfl hiy) <;> rfl
              rw [ite_eq_right hcx_slot, hi0]
              refine (zero_add (M := pathAlgebra R (P1V withPin)) _).trans ?_
              have hxy_s : (cx = 2 ∧ cy = 3) ∨ (cx = 3 ∧ cy = 2) ∨
                  rel3SlotMat (withPin := withPin) R (rel3L1Bwd ⟨cx, 0⟩).1.1.1 ⟨5 + cy.1, by omega⟩ = 0 := by
                fin_cases cx <;> fin_cases cy <;> (try exact absurd rfl hxy) <;>
                  first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl⟩) | exact Or.inr (Or.inr rfl)
              rcases hxy_s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hMz
              · exact (sVal_succYP_H1_eq R .p0x _).trans (ite_eq_right (by decide))
              · exact (sVal_succXP_H1_eq R .p0y _).trans (ite_eq_right (by decide))
              · rw [hMz]; rfl
            exact (dif_neg hxy :
              (sigmaCol (fun _ : Fin 4 ↦ push f (rel3C0 R withPin))).δ ⟨cx, 0⟩ ⟨cy, iy⟩ = 0).trans
              (hfA_zero.symm.trans (congrArg fA hM0).symm)
      · have hix_slot : (rel3L1Bwd ⟨cx, ix⟩).1.1.1 = ⟨5 + cx.1, by omega⟩ := by
          fin_cases cx <;> fin_cases ix <;> (try exact absurd rfl hix) <;> rfl
        by_cases hxy : cx = cy
        · subst hxy
          refine (dif_pos rfl : (sigmaCol (fun _ : Fin 4 ↦ push f (rel3C0 R withPin))).δ ⟨cx, ix⟩ ⟨cx, iy⟩ =
            fA (rel3C0Mat R withPin ix iy)).trans (congrArg fA (show rel3C0Mat R withPin ix iy =
              (if (rel3L1Bwd ⟨cx, ix⟩).1.1.1 = (rel3L1Bwd ⟨cx, iy⟩).1.1.1 then
                  ((rel3SlotDeg (rel3L1Bwd ⟨cx, ix⟩).1.1.1).negOnePow : ℤ) •
                    p1SuccDelta R withPin (rel3L1Bwd ⟨cx, ix⟩).1.1.2 (rel3L1Bwd ⟨cx, iy⟩).1.1.2 else 0) +
                sVal R (rel3SlotMat R (rel3L1Bwd ⟨cx, ix⟩).1.1.1 (rel3L1Bwd ⟨cx, iy⟩).1.1.1)
                  (rel3L1Bwd ⟨cx, ix⟩).1.1.2 (rel3L1Bwd ⟨cx, iy⟩).1.1.2 by
            have hM0 : rel3SlotMat (withPin := withPin) R (rel3L1Bwd ⟨cx, ix⟩).1.1.1 (rel3L1Bwd ⟨cx, iy⟩).1.1.1 = 0 := by
              have hy_le : (rel3L1Bwd ⟨cx, iy⟩).1.1.1.1 < 9 := by fin_cases cx <;> fin_cases iy <;> decide
              rw [hix_slot]; unfold rel3SlotMat; split <;> first | rfl | (dsimp only at *; omega)
            rw [hM0, show sVal (withPin := withPin) R (0 : SMat R) _ _ = 0 from rfl]
            refine Eq.trans ?_ (add_zero (M := pathAlgebra R (P1V withPin)) _).symm
            by_cases hiy : iy = 0
            · subst hiy
              have hne : (rel3L1Bwd ⟨cx, ix⟩).1.1.1 ≠ (rel3L1Bwd ⟨cx, 0⟩).1.1.1 := by
                fin_cases cx <;> fin_cases ix <;> (try exact absurd rfl hix) <;> decide
              rw [ite_eq_right hne]; fin_cases ix <;> rfl
            · have heq : (rel3L1Bwd ⟨cx, ix⟩).1.1.1 = (rel3L1Bwd ⟨cx, iy⟩).1.1.1 := by
                rw [hix_slot]; fin_cases cx <;> fin_cases iy <;> (try exact absurd rfl hiy) <;> rfl
              rw [ite_eq_left heq, hix_slot,
                show ((rel3SlotDeg ⟨5 + cx.1, by omega⟩).negOnePow : ℤ) = -1 by fin_cases cx <;> rfl,
                neg_one_zsmul]
              have h2x : (rel3L1Bwd ⟨cx, ix⟩).1.1.2 = (rel3L1Bwd ⟨0, ix⟩).1.1.2 := by
                fin_cases cx <;> fin_cases ix <;> (try exact absurd rfl hix) <;> rfl
              have h2y : (rel3L1Bwd ⟨cx, iy⟩).1.1.2 = (rel3L1Bwd ⟨0, iy⟩).1.1.2 := by
                fin_cases cx <;> fin_cases iy <;> (try exact absurd rfl hiy) <;> rfl
              rw [h2x, h2y]
              fin_cases ix <;> (try exact absurd rfl hix) <;> fin_cases iy <;> (try exact absurd rfl hiy) <;>
                first | rfl | (simp only [rel3C0Mat, rel3L1Bwd, p1SuccDelta, neg_zero, neg_neg])))
        · have hne : (rel3L1Bwd ⟨cx, ix⟩).1.1.1 ≠ (rel3L1Bwd ⟨cy, iy⟩).1.1.1 := by
            have hy_eq : (rel3L1Bwd ⟨cy, iy⟩).1.1.1.1 =
                if iy = 0 then (if cy = 3 then 2 else cy.1) else 5 + cy.1 := by
              fin_cases cy <;> fin_cases iy <;> rfl
            intro h; have := congrArg Fin.val h; rw [hix_slot] at this; dsimp only at this
            rw [hy_eq] at this
            split_ifs at this <;> first | omega | exact hxy (Fin.ext (by omega))
          have hM0 : rel3SlotMat (withPin := withPin) R (rel3L1Bwd ⟨cx, ix⟩).1.1.1
              (rel3L1Bwd ⟨cy, iy⟩).1.1.1 = 0 := by
            have hy_le : (rel3L1Bwd ⟨cy, iy⟩).1.1.1.1 < 9 := by fin_cases cy <;> fin_cases iy <;> decide
            rw [hix_slot]; unfold rel3SlotMat; split <;> first | rfl | (dsimp only at *; omega)
          exact (dif_neg hxy :
            (sigmaCol (fun _ : Fin 4 ↦ push f (rel3C0 R withPin))).δ ⟨cx, ix⟩ ⟨cy, iy⟩ = 0).trans
            (hfA_zero.symm.trans (congrArg fA (by
              show (if (rel3L1Bwd ⟨cx, ix⟩).1.1.1 = (rel3L1Bwd ⟨cy, iy⟩).1.1.1 then
                  ((rel3SlotDeg (rel3L1Bwd ⟨cx, ix⟩).1.1.1).negOnePow : ℤ) •
                    p1SuccDelta R withPin (rel3L1Bwd ⟨cx, ix⟩).1.1.2 (rel3L1Bwd ⟨cy, iy⟩).1.1.2 else 0) +
                sVal R (rel3SlotMat R (rel3L1Bwd ⟨cx, ix⟩).1.1.1 (rel3L1Bwd ⟨cy, iy⟩).1.1.1)
                  (rel3L1Bwd ⟨cx, ix⟩).1.1.2 (rel3L1Bwd ⟨cy, iy⟩).1.1.2 = (0 : pathAlgebra R (P1V withPin))
              rw [ite_eq_right hne, hM0]; exact add_zero (0 : pathAlgebra R (P1V withPin)))).symm)
  exact isAcyclic_of_congr
    (fun p ↦ by simp [reindex, f]) (fun p ↦ by simp [reindex, f]) (fun p q ↦ by simp [reindex, f])
    (isAcyclic_reindex rel3L1Equiv hsub)

private def rel3L2Bwd : Fin 2 ⊕ Fin 2 → { p : Rel3Idx // rel3LayerFn p = 2 }
  | .inl 0 => ⟨⟨(0, .p0y), rfl⟩, rfl⟩
  | .inl 1 => ⟨⟨(1, .p0y), rfl⟩, rfl⟩
  | .inr 0 => ⟨⟨(3, .p1), rfl⟩, rfl⟩
  | .inr 1 => ⟨⟨(4, .p1), rfl⟩, rfl⟩

private def rel3L2Equiv : { p : Rel3Idx // rel3LayerFn p = 2 } ≃ Fin 2 ⊕ Fin 2 where
  toFun p :=
    if p.1.1 = (0, .p0y) then .inl 0
    else if p.1.1 = (1, .p0y) then .inl 1
    else if p.1.1 = (3, .p1) then .inr 0
    else .inr 1
  invFun := rel3L2Bwd
  left_inv := fun ⟨⟨⟨a, j⟩, hj⟩, hl⟩ ↦ by
    cases j with
    | p0y | p1 => fin_cases a <;> first | rfl | (simp [SuccIdx.vert, rel3SlotVert] at hj; done) | (simp [rel3LayerFn, rel3Layer] at hl; done)
    | _ => exact absurd hl (by simp [rel3LayerFn, rel3Layer])
  right_inv := fun x ↦ by
    rcases x with r | v
    · fin_cases r <;> rfl
    · fin_cases v <;> rfl

set_option maxHeartbeats 200000 in
private lemma rel3Layer2_acyc (withPin : Bool) :
    IsAcyclic (layerSlice (push (p1LocUHom R withPin) (rel3Cx R withPin))
      rel3LayerFn (rel3LayerFn_mono R) 2) := by
  let f := p1LocUHom R withPin
  let fA := f.toAlgebraHom
  have hP2 : IsAcyclic (reindex (layerSlice (push f (rel3Cx R withPin))
      rel3LayerFn (rel3LayerFn_mono R) 2) rel3L2Equiv.symm) :=
    isAcyclic_pairMatch _ (fun r : Fin 2 ↦ if r = 0 then -1 else 1)
      (fun r ↦ by fin_cases r <;> rfl)
      (fun r ↦ by fin_cases r <;> rfl)
      (fun r v ↦ by
        fin_cases r <;> fin_cases v <;>
          exact (congrArg fA (show (0 : pathAlgebra R (P1V withPin)) + 0 = 0 from add_zero 0)).trans fA.map_zero)
      (fun r v ↦ by
        fin_cases r <;> fin_cases v
        · exact (congrArg fA (show (0 : pathAlgebra R (P1V withPin)) + sVal R (-succYP R) .p0y .p1 = -eP1 R 0 by
            rw [sVal_neg, sVal_succYP_eq]; exact zero_add (-eP1 R 0))).trans
            ((map_neg fA (eP1 R 0)).trans (show -fA (eP1 R 0) = ((-1 : ℤˣ) : ℤ) • fA (eP1 R 0) by
              rw [Units.val_neg, Units.val_one, neg_one_zsmul]))
        · exact (congrArg fA (show (0 : pathAlgebra R (P1V withPin)) + 0 = 0 from add_zero 0)).trans fA.map_zero
        · exact (congrArg fA (show (0 : pathAlgebra R (P1V withPin)) + sVal R (-succXP R) .p0y .p1 = 0 by
            rw [sVal_neg, sVal_succXP_eq]; simp only [reduceCtorEq, false_and, ↓reduceIte, neg_zero]; exact add_zero 0)).trans fA.map_zero
        · exact (congrArg fA (show (0 : pathAlgebra R (P1V withPin)) + sVal R (succYP R) .p0y .p1 = eP1 R 0 by
            rw [sVal_succYP_eq]; exact zero_add (eP1 R 0))).trans
            (show fA (eP1 R 0) = ((1 : ℤˣ) : ℤ) • fA (eP1 R 0) by rw [Units.val_one, one_smul]))
  exact isAcyclic_of_congr
    (fun p ↦ by simp [reindex, f]) (fun p ↦ by simp [reindex, f]) (fun p q ↦ by simp [reindex, f])
    (isAcyclic_reindex rel3L2Equiv hP2)

private def rel3L3Bwd : (Σ _ : Fin 3, Fin 8) → { p : Rel3Idx // rel3LayerFn p = 3 }
  | ⟨c, 0⟩ => ⟨⟨(⟨c.1, by omega⟩, .p0r), by fin_cases c <;> rfl⟩, rfl⟩
  | ⟨c, 1⟩ => ⟨⟨(⟨9 + c.1, by omega⟩, .r1a 0), by fin_cases c <;> rfl⟩, rfl⟩
  | ⟨c, 2⟩ => ⟨⟨(⟨9 + c.1, by omega⟩, .r1a 1), by fin_cases c <;> rfl⟩, rfl⟩
  | ⟨c, 3⟩ => ⟨⟨(⟨9 + c.1, by omega⟩, .r1a 2), by fin_cases c <;> rfl⟩, rfl⟩
  | ⟨c, 4⟩ => ⟨⟨(⟨9 + c.1, by omega⟩, .r1b 0), by fin_cases c <;> rfl⟩, rfl⟩
  | ⟨c, 5⟩ => ⟨⟨(⟨9 + c.1, by omega⟩, .r1b 1), by fin_cases c <;> rfl⟩, rfl⟩
  | ⟨c, 6⟩ => ⟨⟨(⟨9 + c.1, by omega⟩, .r1b 2), by fin_cases c <;> rfl⟩, rfl⟩
  | ⟨c, 7⟩ => ⟨⟨(⟨9 + c.1, by omega⟩, .r1q), by fin_cases c <;> rfl⟩, rfl⟩

private def rel3L3Equiv : { p : Rel3Idx // rel3LayerFn p = 3 } ≃ (Σ _ : Fin 3, Fin 8) where
  toFun := fun ⟨⟨⟨a, j⟩, hj⟩, hl⟩ ↦
    match j, hj, hl with
    | .p0r, hj, _ => ⟨⟨a.1, by have := rel3Vert0_bounds (a := a) hj.symm; omega⟩, 0⟩
    | .r1a k, hj, _ => ⟨⟨a.1 - 9, by have := rel3Vert3_bounds (a := a) hj.symm; omega⟩, ⟨1 + k.1, by omega⟩⟩
    | .r1b k, hj, _ => ⟨⟨a.1 - 9, by have := rel3Vert3_bounds (a := a) hj.symm; omega⟩, ⟨4 + k.1, by omega⟩⟩
    | .r1q, hj, _ => ⟨⟨a.1 - 9, by have := rel3Vert3_bounds (a := a) hj.symm; omega⟩, 7⟩
    | .p0x, _, hl | .r0a _, _, hl | .r0b _, _, hl | .r0c _, _, hl | .r0q, _, hl
    | .r1c _, _, hl | .e, _, hl | .h, _, hl | .q0, _, hl | .q1r, _, hl
    | .q1x, _, hl | .q1y, _, hl => absurd hl (by simp [rel3LayerFn, rel3Layer])
    | .p0y, _, hl | .p1, _, hl => absurd hl (by fin_cases a <;> simp [rel3LayerFn, rel3Layer])
  invFun := rel3L3Bwd
  left_inv := fun ⟨⟨⟨a, j⟩, hj⟩, hl⟩ ↦ by
    cases j with
    | p0r | r1q => fin_cases a <;> first | rfl | (simp [SuccIdx.vert, rel3SlotVert] at hj; done)
    | r1a k | r1b k => fin_cases a <;> (try (simp [SuccIdx.vert, rel3SlotVert] at hj; done)) <;> fin_cases k <;> rfl
    | p0y | p1 => exact absurd hl (by fin_cases a <;> simp [rel3LayerFn, rel3Layer])
    | _ => exact absurd hl (by simp [rel3LayerFn, rel3Layer])
  right_inv := fun ⟨c, idx⟩ ↦ by fin_cases c <;> fin_cases idx <;> rfl

set_option maxHeartbeats 400000 in
private lemma rel3Layer3_acyc (withPin : Bool)
    (hC1 : IsAcyclic (push (p1LocUHom R withPin) (rel3C1 R withPin))) :
    IsAcyclic (layerSlice (push (p1LocUHom R withPin) (rel3Cx R withPin))
      rel3LayerFn (rel3LayerFn_mono R) 3) := by
  let f := p1LocUHom R withPin
  let fA := f.toAlgebraHom
  have hfA_zero : fA (0 : pathAlgebra R (P1V withPin)) = 0 := fA.map_zero
  have hfA_neg : ∀ x : pathAlgebra R (P1V withPin), fA (-x) = -fA x := fun x ↦ map_neg fA x
  let sgn3 : (Σ _ : Fin 3, Fin 8) → ℤˣ := fun ⟨c, idx⟩ ↦ if c ≠ 0 ∧ idx = 0 then -1 else 1
  let T3 := changeSign (sigmaCol (fun _ : Fin 3 ↦ push f (rel3C1 R withPin))) sgn3
  have hsub : IsAcyclic (reindex (layerSlice (push f (rel3Cx R withPin))
      rel3LayerFn (rel3LayerFn_mono R) 3) rel3L3Equiv.symm) := by
    refine isAcyclic_of_congr (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_)
      (isAcyclic_changeSign sgn3 (isAcyclic_sigmaCol (fun _ : Fin 3 ↦ hC1)))
    · rcases x with ⟨c, idx⟩; fin_cases c <;> fin_cases idx <;> rfl
    · rcases x with ⟨c, idx⟩; fin_cases c <;> fin_cases idx <;> rfl
    · rcases x with ⟨cx, ix⟩; rcases y with ⟨cy, iy⟩
      by_cases hxy : cx = cy
      · subst hxy
        by_cases hix : ix = 0
        · subst hix
          have hsgn : ((sgn3 ⟨cx, 0⟩ * sgn3 ⟨cx, iy⟩ : ℤˣ) : ℤ) • fA (rel3C1Mat R withPin 0 iy) =
              fA (if cx = 0 then rel3C1Mat R withPin 0 iy else -(rel3C1Mat R withPin 0 iy)) := by
            by_cases hiy0 : iy = 0
            · subst hiy0
              rw [show rel3C1Mat (withPin := withPin) R 0 0 = 0 from rfl, hfA_zero, smul_zero]
              symm
              by_cases hcx : cx = 0
              · exact (congrArg fA (show (if cx = 0 then (0 : pathAlgebra R (P1V withPin)) else -0) = 0 from ite_eq_left hcx)).trans hfA_zero
              · exact (congrArg fA (show (if cx = 0 then (0 : pathAlgebra R (P1V withPin)) else -0) = 0 from (ite_eq_right hcx).trans neg_zero)).trans hfA_zero
            · have hs2 : sgn3 ⟨cx, iy⟩ = 1 := ite_eq_right (fun ⟨_, h⟩ ↦ hiy0 h)
              rw [hs2, mul_one]
              fin_cases cx
              · simp [sgn3]
              · dsimp only; rw [show sgn3 ⟨⟨1, by omega⟩, 0⟩ = -1 from rfl]; simp [hfA_neg]
              · dsimp only; rw [show sgn3 ⟨⟨2, by omega⟩, 0⟩ = -1 from rfl]; simp [hfA_neg]
          refine (show T3.δ ⟨cx, 0⟩ ⟨cx, iy⟩ = _ from by
            change ((sgn3 ⟨cx, 0⟩ * sgn3 ⟨cx, iy⟩ : ℤˣ) : ℤ) •
              (sigmaCol (fun _ : Fin 3 ↦ push f (rel3C1 R withPin))).δ ⟨cx, 0⟩ ⟨cx, iy⟩ = _
            dsimp only [sigmaCol]; rw [dite_eq_left rfl]; exact hsgn).trans (congrArg fA ?_)
          change (if cx = 0 then rel3C1Mat R withPin 0 iy else -rel3C1Mat R withPin 0 iy) =
            (if (rel3L3Bwd ⟨cx, 0⟩).1.1.1 = (rel3L3Bwd ⟨cx, iy⟩).1.1.1 then
                ((rel3SlotDeg (rel3L3Bwd ⟨cx, 0⟩).1.1.1).negOnePow : ℤ) •
                  p1SuccDelta R withPin (rel3L3Bwd ⟨cx, 0⟩).1.1.2 (rel3L3Bwd ⟨cx, iy⟩).1.1.2 else 0) +
              sVal R (rel3SlotMat R (rel3L3Bwd ⟨cx, 0⟩).1.1.1 (rel3L3Bwd ⟨cx, iy⟩).1.1.1)
                (rel3L3Bwd ⟨cx, 0⟩).1.1.2 (rel3L3Bwd ⟨cx, iy⟩).1.1.2
          by_cases hiy0 : iy = 0
          · subst hiy0
            rw [show rel3C1Mat (withPin := withPin) R 0 0 = 0 from rfl,
              show (if cx = 0 then (0 : pathAlgebra R (P1V withPin)) else -0) = 0 by rw [neg_zero, ite_self],
              show p1SuccDelta R withPin (rel3L3Bwd ⟨cx, 0⟩).1.1.2 (rel3L3Bwd ⟨cx, 0⟩).1.1.2 = 0 by fin_cases cx <;> rfl,
              show rel3SlotMat (withPin := withPin) R (rel3L3Bwd ⟨cx, 0⟩).1.1.1 (rel3L3Bwd ⟨cx, 0⟩).1.1.1 = 0 by fin_cases cx <;> rfl,
              smul_zero, ite_self]
            exact (add_zero (0 : pathAlgebra R (P1V withPin))).symm
          · have hne : (rel3L3Bwd ⟨cx, 0⟩).1.1.1 ≠ (rel3L3Bwd ⟨cx, iy⟩).1.1.1 := by
              fin_cases cx <;> fin_cases iy <;> (try exact absurd rfl hiy0) <;> decide
            rw [ite_eq_right hne]
            refine Eq.trans ?_ (zero_add (M := pathAlgebra R (P1V withPin)) _).symm
            have h2 : (rel3L3Bwd ⟨cx, iy⟩).1.1.2 = (rel3L3Bwd ⟨0, iy⟩).1.1.2 := by
              fin_cases cx <;> fin_cases iy <;> rfl
            have hM : sVal (withPin := withPin) R
                (rel3SlotMat R (rel3L3Bwd ⟨cx, 0⟩).1.1.1 (rel3L3Bwd ⟨cx, iy⟩).1.1.1) .p0r (rel3L3Bwd ⟨0, iy⟩).1.1.2 =
                if cx = 0 then sVal R (succH0 R) .p0r (rel3L3Bwd ⟨0, iy⟩).1.1.2
                else -sVal R (succH0 R) .p0r (rel3L3Bwd ⟨0, iy⟩).1.1.2 := by
              fin_cases cx <;> fin_cases iy <;> (try exact absurd rfl hiy0) <;>
                first | rfl | exact sVal_neg _ _ _ _
            rw [show (rel3L3Bwd ⟨cx, 0⟩).1.1.2 = .p0r by fin_cases cx <;> rfl, h2, hM]
            have h1 : rel3C1Mat (withPin := withPin) R 0 iy = sVal R (succH0 R) .p0r (rel3L3Bwd ⟨0, iy⟩).1.1.2 := by
              rw [sVal_succH0_p0r]; fin_cases iy <;> (try exact absurd rfl hiy0) <;> rfl
            rw [h1]
        · by_cases hiy : iy = 7
          · subst hiy
            have hL : T3.δ ⟨cx, ix⟩ ⟨cx, 7⟩ = fA (rel3C1Mat R withPin ix 7) := by
              change ((sgn3 ⟨cx, ix⟩ * sgn3 ⟨cx, 7⟩ : ℤˣ) : ℤ) •
                (sigmaCol (fun _ : Fin 3 ↦ push f (rel3C1 R withPin))).δ ⟨cx, ix⟩ ⟨cx, 7⟩ = _
              dsimp only [sigmaCol]; rw [dite_eq_left rfl]; simp [sgn3, hix]; rfl
            refine hL.trans (congrArg fA ?_)
            have hM0 : rel3SlotMat (withPin := withPin) R (rel3L3Bwd ⟨cx, ix⟩).1.1.1 (rel3L3Bwd ⟨cx, 7⟩).1.1.1 = 0 := by
              fin_cases cx <;> fin_cases ix <;> (try exact absurd rfl hix) <;> rfl
            have heq : (rel3L3Bwd ⟨cx, ix⟩).1.1.1 = (rel3L3Bwd ⟨cx, 7⟩).1.1.1 := by
              fin_cases cx <;> fin_cases ix <;> (try exact absurd rfl hix) <;> rfl
            show rel3C1Mat R withPin ix 7 =
              (if (rel3L3Bwd ⟨cx, ix⟩).1.1.1 = (rel3L3Bwd ⟨cx, 7⟩).1.1.1 then
                  ((rel3SlotDeg (rel3L3Bwd ⟨cx, ix⟩).1.1.1).negOnePow : ℤ) •
                    p1SuccDelta R withPin (rel3L3Bwd ⟨cx, ix⟩).1.1.2 (rel3L3Bwd ⟨cx, 7⟩).1.1.2 else 0) +
                sVal R (rel3SlotMat R (rel3L3Bwd ⟨cx, ix⟩).1.1.1 (rel3L3Bwd ⟨cx, 7⟩).1.1.1)
                  (rel3L3Bwd ⟨cx, ix⟩).1.1.2 (rel3L3Bwd ⟨cx, 7⟩).1.1.2
            rw [hM0, ite_eq_left heq, show sVal (withPin := withPin) R (0 : SMat R) _ _ = 0 from rfl]
            refine Eq.trans ?_ (add_zero (M := pathAlgebra R (P1V withPin)) _).symm
            rw [show ((rel3SlotDeg (rel3L3Bwd ⟨cx, ix⟩).1.1.1).negOnePow : ℤ) = 1 by
                fin_cases cx <;> fin_cases ix <;> (try exact absurd rfl hix) <;> rfl,
              one_smul,
              show (rel3L3Bwd ⟨cx, 7⟩).1.1.2 = .r1q by fin_cases cx <;> rfl,
              show (rel3L3Bwd ⟨cx, ix⟩).1.1.2 = (rel3L3Bwd ⟨0, ix⟩).1.1.2 by fin_cases cx <;> fin_cases ix <;> rfl]
            fin_cases ix <;> (try exact absurd rfl hix) <;> rfl
          · have hL : T3.δ ⟨cx, ix⟩ ⟨cx, iy⟩ = 0 := by
              have h0 : rel3C1Mat (withPin := withPin) R ix iy = 0 := by
                fin_cases ix <;> (try exact absurd rfl hix) <;> fin_cases iy <;> (try exact absurd rfl hiy) <;> rfl
              change ((sgn3 ⟨cx, ix⟩ * sgn3 ⟨cx, iy⟩ : ℤˣ) : ℤ) •
                (sigmaCol (fun _ : Fin 3 ↦ push f (rel3C1 R withPin))).δ ⟨cx, ix⟩ ⟨cx, iy⟩ = 0
              dsimp only [sigmaCol]; rw [dite_eq_left rfl]
              change ((sgn3 ⟨cx, ix⟩ * sgn3 ⟨cx, iy⟩ : ℤˣ) : ℤ) • fA (rel3C1Mat R withPin ix iy) = 0
              rw [h0, hfA_zero, smul_zero]
            have hM0 : rel3SlotMat (withPin := withPin) R (rel3L3Bwd ⟨cx, ix⟩).1.1.1
                (rel3L3Bwd ⟨cx, iy⟩).1.1.1 = 0 := by
              have hx9 : 9 ≤ (rel3L3Bwd ⟨cx, ix⟩).1.1.1.1 := by fin_cases cx <;> fin_cases ix <;> (try exact absurd rfl hix) <;> decide
              unfold rel3SlotMat; split <;> first | rfl | (dsimp only at *; omega)
            have hd0 : p1SuccDelta R withPin (rel3L3Bwd ⟨cx, ix⟩).1.1.2
                (rel3L3Bwd ⟨cx, iy⟩).1.1.2 = 0 := by
              have hx2 : (rel3L3Bwd ⟨cx, ix⟩).1.1.2 = (rel3L3Bwd ⟨0, ix⟩).1.1.2 := by
                fin_cases cx <;> fin_cases ix <;> rfl
              have hy2 : (rel3L3Bwd ⟨cx, iy⟩).1.1.2 = (rel3L3Bwd ⟨0, iy⟩).1.1.2 := by
                fin_cases cx <;> fin_cases iy <;> rfl
              rw [hx2, hy2]
              fin_cases ix <;> (try exact absurd rfl hix) <;> fin_cases iy <;> (try exact absurd rfl hiy) <;> rfl
            exact hL.trans (hfA_zero.symm.trans (congrArg fA (show
              (if (rel3L3Bwd ⟨cx, ix⟩).1.1.1 = (rel3L3Bwd ⟨cx, iy⟩).1.1.1 then
                  ((rel3SlotDeg (rel3L3Bwd ⟨cx, ix⟩).1.1.1).negOnePow : ℤ) •
                    p1SuccDelta R withPin (rel3L3Bwd ⟨cx, ix⟩).1.1.2 (rel3L3Bwd ⟨cx, iy⟩).1.1.2 else 0) +
                sVal R (rel3SlotMat R (rel3L3Bwd ⟨cx, ix⟩).1.1.1 (rel3L3Bwd ⟨cx, iy⟩).1.1.1)
                  (rel3L3Bwd ⟨cx, ix⟩).1.1.2 (rel3L3Bwd ⟨cx, iy⟩).1.1.2 = (0 : pathAlgebra R (P1V withPin)) by
              rw [hM0, hd0, smul_zero, ite_self]; exact add_zero (0 : pathAlgebra R (P1V withPin)))).symm)
      · have hslot_x : (rel3L3Bwd ⟨cx, ix⟩).1.1.1.1 = if ix = 0 then cx.1 else 9 + cx.1 := by
          fin_cases cx <;> fin_cases ix <;> rfl
        have hslot_y : (rel3L3Bwd ⟨cy, iy⟩).1.1.1.1 = if iy = 0 then cy.1 else 9 + cy.1 := by
          fin_cases cy <;> fin_cases iy <;> rfl
        have hne : (rel3L3Bwd ⟨cx, ix⟩).1.1.1 ≠ (rel3L3Bwd ⟨cy, iy⟩).1.1.1 := fun h ↦ hxy <| Fin.ext <| by
          have := congrArg Fin.val h; rw [hslot_x, hslot_y] at this; split_ifs at this <;> omega
        have hM0 : rel3SlotMat (withPin := withPin) R (rel3L3Bwd ⟨cx, ix⟩).1.1.1
            (rel3L3Bwd ⟨cy, iy⟩).1.1.1 = 0 := by
          unfold rel3SlotMat
          split
          all_goals first
            | rfl
            | (rename_i hx hy; rw [hslot_x] at hx; rw [hslot_y] at hy; split_ifs at hx hy <;>
                first | omega | exact absurd (Fin.ext (by omega)) hxy)
        have hL : T3.δ ⟨cx, ix⟩ ⟨cy, iy⟩ = 0 := by
          change ((sgn3 ⟨cx, ix⟩ * sgn3 ⟨cy, iy⟩ : ℤˣ) : ℤ) •
            (sigmaCol (fun _ : Fin 3 ↦ push f (rel3C1 R withPin))).δ ⟨cx, ix⟩ ⟨cy, iy⟩ = 0
          dsimp only [sigmaCol]; rw [dite_eq_right hxy, smul_zero]
        exact hL.trans (hfA_zero.symm.trans (congrArg fA (show
          (if (rel3L3Bwd ⟨cx, ix⟩).1.1.1 = (rel3L3Bwd ⟨cy, iy⟩).1.1.1 then
              ((rel3SlotDeg (rel3L3Bwd ⟨cx, ix⟩).1.1.1).negOnePow : ℤ) •
                p1SuccDelta R withPin (rel3L3Bwd ⟨cx, ix⟩).1.1.2 (rel3L3Bwd ⟨cy, iy⟩).1.1.2 else 0) +
            sVal R (rel3SlotMat R (rel3L3Bwd ⟨cx, ix⟩).1.1.1 (rel3L3Bwd ⟨cy, iy⟩).1.1.1)
              (rel3L3Bwd ⟨cx, ix⟩).1.1.2 (rel3L3Bwd ⟨cy, iy⟩).1.1.2 = (0 : pathAlgebra R (P1V withPin)) by
          rw [ite_eq_right hne, hM0]; exact add_zero (0 : pathAlgebra R (P1V withPin)))).symm)
  exact isAcyclic_of_congr
    (fun p ↦ by simp [reindex, f]) (fun p ↦ by simp [reindex, f]) (fun p q ↦ by simp [reindex, f])
    (isAcyclic_reindex rel3L3Equiv hsub)

/-- `rel3Cx` pushed forward to `p1LocU R withPin` is acyclic whenever `rel3C0` and `rel3C1` are. -/
theorem rel3Cx_isAcyclic (withPin : Bool)
    (hC0 : IsAcyclic (push (p1LocUHom R withPin) (rel3C0 R withPin)))
    (hC1 : IsAcyclic (push (p1LocUHom R withPin) (rel3C1 R withPin))) :
    IsAcyclic (push (p1LocUHom R withPin) (rel3Cx R withPin)) := by
  refine isAcyclic_of_layers _ rel3LayerFn (rel3LayerFn_mono R) fun c ↦ ?_
  fin_cases c
  · exact rel3Layer0_acyc R withPin
  · exact rel3Layer1_acyc R withPin hC0
  · exact rel3Layer2_acyc R withPin
  · exact rel3Layer3_acyc R withPin hC1

/-- Existence of successor `(ν', ν'R, rel3', rel3'S)` over `p1LocU R withPin` whenever `rel3C0` and
`rel3C1` are acyclic over `p1LocU R withPin`. -/
abbrev SMatU (R : Type) [CommRing R] (withPin : Bool) := TwistEnd.Mat (p1SuccDataU R withPin)

abbrev sToUHom (R : Type) [CommRing R] {withPin : Bool} :
    (TwistEnd.dga (p1SuccData R withPin)).Hom (TwistEnd.dga (p1SuccDataU R withPin)) :=
  twistEndMapHom (p1LocUHom R withPin) (p1SuccData R withPin)

abbrev uOf (R : Type) [CommRing R] {withPin : Bool} (M : SMat (withPin := withPin) R) :
    SMatU R withPin :=
  (sToUHom R).toAlgebraHom M

abbrev sDU (R : Type) [CommRing R] {withPin : Bool} (M : SMatU R withPin) : SMatU R withPin :=
  TwistEnd.dLin (p1SuccDataU R withPin) M

/-- Package of `(ν', ν'R, rel3', rel3'S)` matrices in `SMatU R withPin` satisfying all idempotent
cuts, degrees, and `p1LabelBoundary` equations for `abv 2`, `abvR 2`, `rel3`, and `rel3S`. -/
structure SuccNuRel3Data (R : Type) [CommRing R] (withPin : Bool) where
  nu : Fin 3 → SMatU R withPin
  nuR : Fin 4 → SMatU R withPin
  rel3 : Fin 2 → SMatU R withPin
  rel3S : Fin 3 → SMatU R withPin
  nu_mem : ∀ k, nu k ∈ TwistEnd.gr (p1SuccDataU R withPin) 0
  nuR_mem : ∀ k, nuR k ∈ TwistEnd.gr (p1SuccDataU R withPin) (-1)
  rel3_mem : ∀ k, rel3 k ∈ TwistEnd.gr (p1SuccDataU R withPin) (-1)
  rel3S_mem : ∀ k, rel3S k ∈ TwistEnd.gr (p1SuccDataU R withPin) (-2)
  nu_cut : ∀ k, uOf R (sIdem R 3) * nu k = nu k ∧ nu k * uOf R (sIdem R 4) = nu k
  nuR_cut : ∀ k, uOf R (sIdem R 2) * nuR k = nuR k ∧ nuR k * uOf R (sIdem R 4) = nuR k
  rel3_cut : ∀ k, uOf R (sIdem R 1) * rel3 k = rel3 k ∧ rel3 k * uOf R (sIdem R 4) = rel3 k
  rel3S_cut : ∀ k, uOf R (sIdem R 0) * rel3S k = rel3S k ∧ rel3S k * uOf R (sIdem R 4) = rel3S k
  d_nu : ∀ k, sDU R (nu k) = 0
  d_nuR0 : sDU R (nuR 0) = uOf R (succYR R) * nu 0
  d_nuR1 : sDU R (nuR 1) = uOf R (succXR R) * nu 0 - uOf R (succYR R) * nu 1
  d_nuR2 : sDU R (nuR 2) = uOf R (succXR R) * nu 1 - uOf R (succYR R) * nu 2
  d_nuR3 : sDU R (nuR 3) = uOf R (succXR R) * nu 2
  d_rel3_0 : sDU R (rel3 0) = uOf R (succH1 R) * uOf R (succXR R) * nu 0 - uOf R (succM R)
  d_rel3_1 : sDU R (rel3 1) = uOf R (succH1 R) * uOf R (succXR R) * nu 1
  d_rel3S_0 : sDU R (rel3S 0) = uOf R (succYP R) * rel3 0 -
    (uOf R (succH0 R) * nu 0 + uOf R (succXP R) * uOf R (succH1 R) * nuR 0 - uOf R (succMR R false))
  d_rel3S_1 : sDU R (rel3S 1) = uOf R (succXP R) * rel3 0 - uOf R (succYP R) * rel3 1 -
    (-(uOf R (succH0 R) * nu 1) + uOf R (succXP R) * uOf R (succH1 R) * nuR 1 - uOf R (succMR R true))
  d_rel3S_2 : sDU R (rel3S 2) = uOf R (succXP R) * rel3 1 -
    (-(uOf R (succH0 R) * nu 2) + uOf R (succXP R) * uOf R (succH1 R) * nuR 2 +
      uOf R (succYP R) * uOf R (succH1 R) * nuR 3)

set_option maxHeartbeats 400000 in
theorem exists_succNuRel3 (withPin : Bool)
    (hC0 : IsAcyclic (push (p1LocUHom R withPin) (rel3C0 R withPin)))
    (hC1 : IsAcyclic (push (p1LocUHom R withPin) (rel3C1 R withPin))) :
    Nonempty (SuccNuRel3Data R withPin) := by
  let f := p1LocUHom R withPin
  let T := push f (rel3Cx R withPin)
  let Xmat : Fin 12 → SMat (withPin := withPin) R := fun a ↦
    match a.1 with
    | 0 => succMR R false
    | 1 => succMR R true
    | 3 => succM R
    | _ => 0
  have hX_cut : ∀ a j i, (j.vert ≠ rel3SlotVert a ∨ i ≠ .e) → sVal R (Xmat a) j i = 0 := by
    intro a j i h
    dsimp only [Xmat]; split
    case h_4 => rfl
    case h_1 =>
      rw [show a = 0 from Fin.ext (by assumption)] at h
      unfold succMR; simp only [sVal_add, val_sSingle]; split_ifs <;>
        first | rfl | exact add_zero _ | (rcases h with h | h <;> simp_all [SuccIdx.vert, rel3SlotVert])
    case h_2 =>
      rw [show a = 1 from Fin.ext (by assumption)] at h
      unfold succMR; rw [val_sSingle]; split_ifs <;>
        first | rfl | (rcases h with h | h <;> simp_all [SuccIdx.vert, rel3SlotVert])
    case h_3 =>
      rw [show a = 3 from Fin.ext (by assumption)] at h
      unfold succM; rw [val_sSingle]; split_ifs <;>
        first | rfl | (rcases h with h | h <;> simp_all [SuccIdx.vert, rel3SlotVert])
  have hX_mem : ∀ a, Xmat a ∈ TwistEnd.gr (p1SuccData R withPin) (1 - rel3SlotDeg a) := by
    intro a; fin_cases a
    all_goals dsimp only [Xmat, rel3SlotDeg]
    all_goals first | exact Submodule.zero_mem _ | exact succMR_mem R _ | exact succM_mem R
  have hf_mul : ∀ x y : pathAlgebra R (P1V withPin),
      f.toAlgebraHom (x * y) = f.toAlgebraHom x * f.toAlgebraHom y := fun x y ↦ f.toAlgebraHom.map_mul x y
  have hf_add : ∀ x y : pathAlgebra R (P1V withPin),
      f.toAlgebraHom (x + y) = f.toAlgebraHom x + f.toAlgebraHom y := fun x y ↦ f.toAlgebraHom.map_add x y
  have hf_zero : f.toAlgebraHom (0 : pathAlgebra R (P1V withPin)) = 0 := f.toAlgebraHom.map_zero
  have hf_zsmul : ∀ (z : ℤ) (x : pathAlgebra R (P1V withPin)),
      f.toAlgebraHom (z • x) = z • f.toAlgebraHom x := fun z x ↦ map_zsmul f.toAlgebraHom z x
  have hX_e_left : ∀ p : Rel3Idx, T.f p * f.toAlgebraHom (sVal R (Xmat p.1.1) p.1.2 .e) =
      f.toAlgebraHom (sVal R (Xmat p.1.1) p.1.2 .e) := fun p ↦
    (hf_mul _ _).symm.trans (congrArg f.toAlgebraHom ((Xmat p.1.1).cut p.1.2 .e).1)
  let xM : (module T).M := (⟨fun p ↦ f.toAlgebraHom (sVal R (Xmat p.1.1) p.1.2 .e), hX_e_left⟩ : sub T)
  have hxM_mem : xM ∈ (module T).grading (0 + 1) := fun p ↦ by
    have hm := hX_mem p.1.1 p.1.2 .e
    have hd : 1 - rel3SlotDeg p.1.1 + SuccIdx.deg .e - p.1.2.deg = 0 + 1 - T.deg p := by
      change 1 - rel3SlotDeg p.1.1 + 0 - p.1.2.deg = 1 - (rel3SlotDeg p.1.1 + p.1.2.deg); omega
    rw [← hd]; exact f.map_grading _ _ hm
  have hdxM : (module T).d xM = 0 := by
    refine ent_ext T (funext fun ⟨⟨a, j⟩, hj⟩ ↦ ?_)
    rw [ent_d]
    have hsum : ∑ q : Rel3Idx, T.δ ⟨⟨a, j⟩, hj⟩ q * ent T xM q =
        f.toAlgebraHom (∑ b : Fin 12, sVal R (rel3SlotMat R a b * Xmat b) j .e +
          ((rel3SlotDeg a).negOnePow : ℤ) • ∑ i : SuccIdx, p1SuccDelta R withPin j i * sVal R (Xmat a) i .e) := by
      have hfull : ∑ q : Rel3Idx, ((if a = q.1.1 then ((rel3SlotDeg a).negOnePow : ℤ) •
            p1SuccDelta R withPin j q.1.2 else 0) + sVal R (rel3SlotMat R a q.1.1) j q.1.2) *
            sVal R (Xmat q.1.1) q.1.2 .e =
          ∑ q : Fin 12 × SuccIdx, ((if a = q.1 then ((rel3SlotDeg a).negOnePow : ℤ) •
            p1SuccDelta R withPin j q.2 else 0) + sVal R (rel3SlotMat R a q.1) j q.2) *
            sVal R (Xmat q.1) q.2 .e := by
        symm
        exact sum_subtype_of_zero (fun q : Fin 12 × SuccIdx ↦ q.2.vert = rel3SlotVert q.1) _
          fun ⟨b, i⟩ hbi ↦ by rw [hX_cut b i .e (Or.inl hbi), mul_zero]
      have hmap : ∑ q : Rel3Idx, T.δ ⟨⟨a, j⟩, hj⟩ q * ent T xM q =
          f.toAlgebraHom (∑ q : Rel3Idx, ((if a = q.1.1 then ((rel3SlotDeg a).negOnePow : ℤ) •
            p1SuccDelta R withPin j q.1.2 else 0) + sVal R (rel3SlotMat R a q.1.1) j q.1.2) *
            sVal R (Xmat q.1.1) q.1.2 .e) := by
        rw [map_sum f.toAlgebraHom]; refine Finset.sum_congr rfl fun q _ ↦ (hf_mul _ _).symm
      rw [hmap]
      refine congrArg f.toAlgebraHom (hfull.trans ?_)
      rw [Fintype.sum_prod_type]
      simp only [add_mul, Finset.sum_add_distrib, Finset.smul_sum]
      rw [add_comm]; congr 1
      rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [ite_eq_right hb.symm, zero_mul]) (by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [ite_eq_left rfl, smul_mul_assoc]
    rw [hsum]
    have hd_term : sgn T ⟨⟨a, j⟩, hj⟩ • (p1LocU R withPin).d (ent T xM ⟨⟨a, j⟩, hj⟩) =
        f.toAlgebraHom (((rel3SlotDeg a).negOnePow : ℤ) •
          ((j.deg.negOnePow : ℤ) • dP1 R (sVal R (Xmat a) j .e))) := by
      change ((rel3SlotDeg a + j.deg).negOnePow : ℤ) • (p1LocU R withPin).d (f.toAlgebraHom (sVal R (Xmat a) j .e)) = _
      rw [← f.map_d]
      refine (hf_zsmul _ _).symm.trans (congrArg f.toAlgebraHom ?_)
      rw [smul_smul, Int.negOnePow_add, Units.val_mul]; rfl
    rw [hd_term]
    refine (hf_add _ _).symm.trans ((congrArg f.toAlgebraHom ?_).trans hf_zero)
    have hdX : sVal R (sD R (Xmat a)) j .e =
        ∑ i : SuccIdx, p1SuccDelta R withPin j i * sVal R (Xmat a) i .e +
          (j.deg.negOnePow : ℤ) • dP1 R (sVal R (Xmat a) j .e) := by
      have h := TwistEnd.val_dLin_homog (p1SuccData R withPin) (hX_mem a) j .e
      have h0 : ∑ i : SuccIdx, TwistEnd.val (p1SuccData R withPin) (Xmat a) j i * (p1SuccData R withPin).δ i .e = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i = .e
        · subst hi; rw [show (p1SuccData R withPin).δ .e .e = 0 from rfl, mul_zero]
        · have h0i : TwistEnd.val (p1SuccData R withPin) (Xmat a) j i = 0 := hX_cut a j i (Or.inr hi)
          rw [h0i, zero_mul]
      rw [h0, smul_zero, sub_zero] at h; exact h
    have hadd_eq : (∑ b : Fin 12, sVal (withPin := withPin) R (rel3SlotMat R a b * Xmat b) j .e +
        ((rel3SlotDeg a).negOnePow : ℤ) • ∑ i : SuccIdx, p1SuccDelta R withPin j i * sVal R (Xmat a) i .e) +
        ((rel3SlotDeg a).negOnePow : ℤ) • ((j.deg.negOnePow : ℤ) • dP1 R (sVal R (Xmat a) j .e)) =
        ∑ b : Fin 12, sVal R (rel3SlotMat R a b * Xmat b) j .e +
        ((rel3SlotDeg a).negOnePow : ℤ) • sVal R (sD R (Xmat a)) j .e := by
      rw [add_assoc (G := pathAlgebra R (P1V withPin)), ← smul_add, ← hdX]
    refine hadd_eq.trans ?_
    have hmc : ∑ b : Fin 12, rel3SlotMat (withPin := withPin) R a b * Xmat b +
        ((rel3SlotDeg a).negOnePow : ℤ) • sD R (Xmat a) = 0 := by
      have hs : ∑ b : Fin 12, rel3SlotMat (withPin := withPin) R a b * Xmat b =
          rel3SlotMat R a 3 * succM R := by
        refine Finset.sum_eq_single 3 (fun b _ hb ↦ ?_) (by simp)
        by_cases hb3 : b.1 = 3
        · exact absurd (Fin.ext hb3) hb
        by_cases hb0 : b.1 < 3
        · have : rel3SlotMat (withPin := withPin) R a b = 0 := by unfold rel3SlotMat; split <;> first | rfl | omega
          rw [this, zero_mul]
        · have : Xmat b = 0 := by dsimp only [Xmat]; split <;> first | rfl | omega
          rw [this, mul_zero]
      rw [hs]
      by_cases ha0 : a = 0
      · subst ha0
        change (-succYP R) * succM R + ((2 : ℤ).negOnePow : ℤ) • sD R (succMR R false) = 0
        rw [sD_succMR_false, show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_smul, neg_mul, neg_add_cancel]
      by_cases ha1 : a = 1
      · subst ha1
        change (-succXP R) * succM R + ((2 : ℤ).negOnePow : ℤ) • sD R (succMR R true) = 0
        rw [sD_succMR_true, show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_smul, neg_mul, neg_add_cancel]
      by_cases ha3 : a = 3
      · subst ha3
        change 0 * succM R + ((1 : ℤ).negOnePow : ℤ) • sD R (succM R) = 0
        rw [sD_succM, zero_mul, smul_zero, add_zero]
      have hM : rel3SlotMat (withPin := withPin) R a 3 = 0 := by
        have hne0 : a.1 ≠ 0 := fun h ↦ ha0 (Fin.ext h)
        have hne1 : a.1 ≠ 1 := fun h ↦ ha1 (Fin.ext h)
        unfold rel3SlotMat; split <;> first | rfl | omega
      have hX : Xmat a = 0 := by
        have hne0 : a.1 ≠ 0 := fun h ↦ ha0 (Fin.ext h)
        have hne1 : a.1 ≠ 1 := fun h ↦ ha1 (Fin.ext h)
        have hne3 : a.1 ≠ 3 := fun h ↦ ha3 (Fin.ext h)
        dsimp only [Xmat]; split <;> first | rfl | omega
      rw [hM, hX, zero_mul, show sD R 0 = 0 from map_zero _, smul_zero, add_zero]
    exact (congrArg (fun M ↦ sVal R M j .e) hmc).trans rfl
  have hxM_e : ∀ p : Rel3Idx, ent T xM p * p1U R (eP1 R 4) = ent T xM p := fun p ↦
    (hf_mul _ _).symm.trans (congrArg f.toAlgebraHom ((Xmat p.1.1).cut p.1.2 .e).2)
  obtain ⟨y, hy_mem, hdy, hye⟩ := exists_d_eq_right (rel3Cx_isAcyclic R withPin hC0 hC1)
    (f.map_grading 0 _ (eP1_mem R 4))
    ((hf_mul _ _).symm.trans (congrArg f.toAlgebraHom (eP1_idem R 4)))
    ((f.map_d _).symm.trans ((congrArg f.toAlgebraHom (eP1_d R 4)).trans hf_zero))
    hxM_mem hdxM hxM_e
  let Y : Fin 12 → SMatU R withPin := fun a ↦
    ⟨Matrix.of fun j i ↦ if h : i = .e ∧ j.vert = rel3SlotVert a then ent T y ⟨(a, j), h.2⟩ else 0,
      fun j i ↦ by
        dsimp only [Matrix.of_apply]
        split_ifs with h
        · rcases h with ⟨rfl, hj⟩
          exact ⟨f_ent T y ⟨(a, j), hj⟩, hye ⟨(a, j), hj⟩⟩
        · exact ⟨mul_zero _, zero_mul _⟩⟩
  have hY_mem : ∀ a, Y a ∈ TwistEnd.gr (p1SuccDataU R withPin) (-rel3SlotDeg a) := fun a j i ↦ by
    change (if h : i = .e ∧ j.vert = rel3SlotVert a then ent T y ⟨(a, j), h.2⟩ else 0) ∈ _
    split_ifs with h
    · rcases h with ⟨rfl, hj⟩
      have hm := (mem_grading_iff T).mp hy_mem ⟨(a, j), hj⟩
      rwa [show -rel3SlotDeg a + (p1SuccDataU R withPin).deg .e - (p1SuccDataU R withPin).deg j =
        0 - T.deg ⟨(a, j), hj⟩ by change -rel3SlotDeg a + 0 - j.deg = 0 - (rel3SlotDeg a + j.deg); omega]
    · exact Submodule.zero_mem _
  have hY_cut : ∀ a, uOf R (sIdem R (rel3SlotVert a)) * Y a = Y a ∧ Y a * uOf R (sIdem R 4) = Y a := by
    intro a; constructor
    · refine TwistEnd.ext _ fun j i ↦ ?_
      change ∑ r : SuccIdx, f.toAlgebraHom (sVal R (sIdem R (rel3SlotVert a)) j r) *
        TwistEnd.val _ (Y a) r i = TwistEnd.val _ (Y a) j i
      rw [Finset.sum_eq_single j (fun r _ hr ↦ by
        rw [val_sIdem, ite_eq_right (fun ⟨h, _⟩ ↦ hr h.symm), hf_zero, zero_mul]) (by simp), val_sIdem]
      by_cases h : i = .e ∧ j.vert = rel3SlotVert a
      · rcases h with ⟨rfl, hj⟩
        simp only [true_and, hj, ↓reduceIte]
        exact ((Y a).cut j .e).1
      · have hY0 : TwistEnd.val (p1SuccDataU R withPin) (Y a) j i = 0 := dite_eq_right h
        rw [hY0, mul_zero]
    · refine TwistEnd.ext _ fun j i ↦ ?_
      change ∑ r : SuccIdx, TwistEnd.val _ (Y a) j r *
        f.toAlgebraHom (sVal R (sIdem R 4) r i) = TwistEnd.val _ (Y a) j i
      rw [Finset.sum_eq_single i (fun r _ hr ↦ by
        rw [val_sIdem, ite_eq_right (fun ⟨h, _⟩ ↦ hr h), hf_zero, mul_zero]) (by simp), val_sIdem]
      by_cases h : i = .e ∧ j.vert = rel3SlotVert a
      · rcases h with ⟨rfl, hj⟩
        simp only [true_and, SuccIdx.vert, ↓reduceIte]
        exact ((Y a).cut j .e).2
      · have hY0 : TwistEnd.val (p1SuccDataU R withPin) (Y a) j i = 0 := dite_eq_right h
        rw [hY0, zero_mul]
  have hdY : ∀ a : Fin 12,
      sDU R (Y a) = ((rel3SlotDeg a).negOnePow : ℤ) •
        (uOf R (Xmat a) - ∑ b : Fin 12, uOf R (rel3SlotMat R a b) * Y b) := by
    intro a
    refine TwistEnd.ext _ fun j l ↦ ?_
    have h0_l : ∀ (h : ¬ (l = .e ∧ j.vert = rel3SlotVert a)),
        TwistEnd.val _ (sDU R (Y a)) j l = 0 := fun h ↦ by
      rw [TwistEnd.val_dLin_homog _ (hY_mem a) j l]
      have s1 : ∑ i : SuccIdx, (p1SuccDataU R withPin).δ j i * TwistEnd.val _ (Y a) i l = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases h1 : l = .e ∧ i.vert = rel3SlotVert a
        · have hjv : j.vert ≠ rel3SlotVert a := fun hv ↦ h ⟨h1.1, hv⟩
          have hd0 : (p1SuccDataU R withPin).δ j i = 0 := by
            change f.toAlgebraHom (p1SuccDelta R withPin j i) = 0
            rw [p1SuccDelta_eq_zero_of_vert_ne R (fun hv ↦ hjv (hv.trans h1.2)), hf_zero]
          rw [hd0, zero_mul]
        · change _ * (if h' : l = .e ∧ i.vert = rel3SlotVert a then _ else 0) = 0
          rw [dite_eq_right h1, mul_zero]
      have s2 : TwistEnd.val _ (Y a) j l = 0 := dite_eq_right h
      have s3 : ∑ i : SuccIdx, TwistEnd.val _ (Y a) j i * (p1SuccDataU R withPin).δ i l = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i = .e
        · subst hi
          have hd0 : (p1SuccDataU R withPin).δ .e l = 0 := by
            change f.toAlgebraHom (p1SuccDelta R withPin .e l) = 0
            rw [show p1SuccDelta R withPin .e l = 0 from rfl, hf_zero]
          rw [hd0, mul_zero]
        · change (if h' : i = .e ∧ j.vert = rel3SlotVert a then _ else 0) * _ = 0
          rw [dite_eq_right (fun ⟨he, _⟩ ↦ hi he), zero_mul]
      rw [s1, s2, s3, map_zero, smul_zero, smul_zero, add_zero, sub_zero]
    have h0_r : ∀ (h : ¬ (l = .e ∧ j.vert = rel3SlotVert a)),
        TwistEnd.val _ (uOf R (Xmat a) - ∑ b : Fin 12, uOf R (rel3SlotMat R a b) * Y b) j l = 0 := fun h ↦ by
      rw [show TwistEnd.val _ (uOf R (Xmat a) - ∑ b : Fin 12, uOf R (rel3SlotMat R a b) * Y b) j l =
        TwistEnd.val _ (uOf R (Xmat a)) j l - TwistEnd.val _ (∑ b : Fin 12, uOf R (rel3SlotMat R a b) * Y b) j l from rfl,
        TwistEnd.val_sum]
      have hx0 : TwistEnd.val _ (uOf R (Xmat a)) j l = 0 := by
        change f.toAlgebraHom (sVal R (Xmat a) j l) = 0
        rw [hX_cut a j l (by tauto), hf_zero]
      have hs0 : ∑ b : Fin 12, TwistEnd.val _ (uOf R (rel3SlotMat R a b) * Y b) j l = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        change ∑ i : SuccIdx, f.toAlgebraHom (sVal R (rel3SlotMat R a b) j i) * TwistEnd.val _ (Y b) i l = 0
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hl : l = .e ∧ i.vert = rel3SlotVert b
        · have hjv : j.vert ≠ rel3SlotVert a := fun hv ↦ h ⟨hl.1, hv⟩
          have hcut : sVal (withPin := withPin) R (rel3SlotMat R a b) j i = 0 :=
            (rel3SlotData R withPin).cut a b j i (Or.inl hjv)
          rw [hcut, hf_zero, zero_mul]
        · change _ * (if h' : l = .e ∧ i.vert = rel3SlotVert b then _ else 0) = 0
          rw [dite_eq_right hl, mul_zero]
      rw [hx0, hs0, sub_zero]
    by_cases h : l = .e ∧ j.vert = rel3SlotVert a
    · rcases h with ⟨rfl, hj⟩
      have heq := congrArg (fun z ↦ ent T z ⟨(a, j), hj⟩) hdy
      rw [ent_d] at heq
      have hLHS : TwistEnd.val _ (sDU R (Y a)) j .e =
          ∑ i : SuccIdx, f.toAlgebraHom (p1SuccDelta R withPin j i) * TwistEnd.val _ (Y a) i .e +
            (j.deg.negOnePow : ℤ) • (p1LocU R withPin).d (ent T y ⟨(a, j), hj⟩) := by
        rw [TwistEnd.val_dLin_homog _ (hY_mem a) j .e]
        have s3 : ∑ i : SuccIdx, TwistEnd.val _ (Y a) j i * (p1SuccDataU R withPin).δ i .e = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi : i = .e
          · subst hi; change _ * f.toAlgebraHom (p1SuccDelta R withPin .e .e) = 0
            rw [show p1SuccDelta R withPin .e .e = 0 from rfl, hf_zero, mul_zero]
          · change (if h' : i = .e ∧ j.vert = rel3SlotVert a then _ else 0) * _ = 0
            rw [dite_eq_right (fun ⟨he, _⟩ ↦ hi he), zero_mul]
        rw [s3, smul_zero, sub_zero]
        refine congrArg₂ (· + ·) rfl (congrArg _ (congrArg (p1LocU R withPin).d ?_))
        exact dite_eq_left (⟨rfl, hj⟩ : SuccIdx.e = .e ∧ j.vert = rel3SlotVert a)
      have hfull : ∑ q : Rel3Idx, T.δ ⟨(a, j), hj⟩ q * ent T y q =
          ((rel3SlotDeg a).negOnePow : ℤ) •
            (∑ i : SuccIdx, f.toAlgebraHom (p1SuccDelta R withPin j i) * TwistEnd.val _ (Y a) i .e) +
          ∑ b : Fin 12, TwistEnd.val _ (uOf R (rel3SlotMat R a b) * Y b) j .e := by
        let g (q : Fin 12 × SuccIdx) : (p1LocU R withPin).A :=
          (f.toAlgebraHom (if a = q.1 then ((rel3SlotDeg a).negOnePow : ℤ) • p1SuccDelta R withPin j q.2 else 0) +
            f.toAlgebraHom (sVal R (rel3SlotMat R a q.1) j q.2)) *
          TwistEnd.val _ (Y q.1) q.2 .e
        have h1 : ∑ q : Rel3Idx, T.δ ⟨(a, j), hj⟩ q * ent T y q = ∑ q : Rel3Idx, g q.1 := by
          refine Finset.sum_congr rfl fun ⟨⟨b, i⟩, hi⟩ _ ↦ ?_
          dsimp only [g]
          refine congrArg₂ (· * ·) (hf_add _ _) ?_
          change ent T y ⟨(b, i), hi⟩ = if h' : SuccIdx.e = .e ∧ i.vert = rel3SlotVert b then ent T y ⟨(b, i), h'.2⟩ else 0
          rw [dite_eq_left (⟨rfl, hi⟩ : SuccIdx.e = .e ∧ i.vert = rel3SlotVert b)]
        have h2 : ∑ q : Rel3Idx, g q.1 = ∑ q : Fin 12 × SuccIdx, g q := by
          symm; exact sum_subtype_of_zero (fun q : Fin 12 × SuccIdx ↦ q.2.vert = rel3SlotVert q.1) g
            fun ⟨b, i⟩ hbi ↦ by
              dsimp only [g]
              rw [show TwistEnd.val _ (Y b) i .e = 0 from dite_eq_right (fun ⟨_, h⟩ ↦ hbi h), mul_zero]
        rw [h1, h2, Fintype.sum_prod_type]
        dsimp only [g]
        simp only [add_mul, Finset.sum_add_distrib]
        refine congrArg₂ (· + ·) ?_ rfl
        rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun i _ ↦ by
          refine (congrArg (· * _) ((congrArg f.toAlgebraHom ?_).trans hf_zero)).trans (zero_mul _)
          exact ite_eq_right hb.symm) (by simp), Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by
          refine (congrArg (· * _) ((congrArg f.toAlgebraHom ?_).trans (hf_zsmul _ _))).trans (smul_mul_assoc _ _ _)
          exact ite_eq_left rfl
      rw [hfull] at heq
      have hsgn : ((rel3SlotDeg a).negOnePow : ℤ) • TwistEnd.val _ (sDU R (Y a)) j .e +
          ∑ b : Fin 12, TwistEnd.val _ (uOf R (rel3SlotMat R a b) * Y b) j .e =
          f.toAlgebraHom (sVal R (Xmat a) j .e) := by
        rw [hLHS, smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
        rw [add_right_comm]; exact heq
      rw [TwistEnd.val_zsmul,
        show TwistEnd.val _ (uOf R (Xmat a) - ∑ b : Fin 12, uOf R (rel3SlotMat R a b) * Y b) j .e =
          TwistEnd.val _ (uOf R (Xmat a)) j .e - TwistEnd.val _ (∑ b : Fin 12, uOf R (rel3SlotMat R a b) * Y b) j .e from rfl,
        TwistEnd.val_sum]
      have hsq : ((rel3SlotDeg a).negOnePow : ℤ) * ((rel3SlotDeg a).negOnePow : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      have := congrArg (fun z ↦ ((rel3SlotDeg a).negOnePow : ℤ) • z)
        (eq_sub_of_add_eq hsgn)
      rwa [smul_smul, hsq, one_smul] at this
    · rw [h0_l h, TwistEnd.val_zsmul, h0_r h, smul_zero]
  have hsum12U : ∀ (g : Fin 12 → SMatU R withPin),
      ∑ b : Fin 12, g b = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 :=
    fun g ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
  have hu0 : uOf (withPin := withPin) R 0 = 0 := map_zero _
  have hu_neg : ∀ M : SMat (withPin := withPin) R, uOf R (-M) = -uOf R M := map_neg _
  have hu_mul : ∀ M N : SMat (withPin := withPin) R, uOf R (M * N) = uOf R M * uOf R N := map_mul _
  refine ⟨fun k ↦ Y ⟨9 + k.1, by omega⟩, fun k ↦ Y ⟨5 + k.1, by omega⟩,
    fun k ↦ Y ⟨3 + k.1, by omega⟩, fun k ↦ Y ⟨k.1, by omega⟩,
    fun k ↦ by fin_cases k; exact hY_mem 9; exact hY_mem 10; exact hY_mem 11,
    fun k ↦ by fin_cases k; exact hY_mem 5; exact hY_mem 6; exact hY_mem 7; exact hY_mem 8,
    fun k ↦ by fin_cases k; exact hY_mem 3; exact hY_mem 4,
    fun k ↦ by fin_cases k; exact hY_mem 0; exact hY_mem 1; exact hY_mem 2,
    fun k ↦ by fin_cases k; exact hY_cut 9; exact hY_cut 10; exact hY_cut 11,
    fun k ↦ by fin_cases k; exact hY_cut 5; exact hY_cut 6; exact hY_cut 7; exact hY_cut 8,
    fun k ↦ by fin_cases k; exact hY_cut 3; exact hY_cut 4,
    fun k ↦ by fin_cases k; exact hY_cut 0; exact hY_cut 1; exact hY_cut 2,
    fun k ↦ by
      have h9 : sDU R (Y 9) = 0 := by
        rw [hdY 9, hsum12U]; change ((0 : ℤ).negOnePow : ℤ) • (uOf R 0 - _) = 0
        simp only [rel3SlotMat, hu0, zero_mul, add_zero, sub_zero, smul_zero]
      have h10 : sDU R (Y 10) = 0 := by
        rw [hdY 10, hsum12U]; change ((0 : ℤ).negOnePow : ℤ) • (uOf R 0 - _) = 0
        simp only [rel3SlotMat, hu0, zero_mul, add_zero, sub_zero, smul_zero]
      have h11 : sDU R (Y 11) = 0 := by
        rw [hdY 11, hsum12U]; change ((0 : ℤ).negOnePow : ℤ) • (uOf R 0 - _) = 0
        simp only [rel3SlotMat, hu0, zero_mul, add_zero, sub_zero, smul_zero]
      fin_cases k; exact h9; exact h10; exact h11,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- d_nuR0
    change sDU R (Y 5) = _; rw [hdY 5, hsum12U]
    change ((1 : ℤ).negOnePow : ℤ) • (uOf R 0 - (uOf R 0 * Y 0 + uOf R 0 * Y 1 + uOf R 0 * Y 2 +
      uOf R 0 * Y 3 + uOf R 0 * Y 4 + uOf R 0 * Y 5 + uOf R 0 * Y 6 + uOf R 0 * Y 7 +
      uOf R 0 * Y 8 + uOf R (succYR R) * Y 9 + uOf R 0 * Y 10 + uOf R 0 * Y 11)) = uOf R (succYR R) * Y 9
    simp only [hu0, zero_mul, zero_add, add_zero, zero_sub, show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl,
      neg_one_zsmul, neg_neg]
  · -- d_nuR1
    change sDU R (Y 6) = _; rw [hdY 6, hsum12U]
    change ((1 : ℤ).negOnePow : ℤ) • (uOf R 0 - (uOf R 0 * Y 0 + uOf R 0 * Y 1 + uOf R 0 * Y 2 +
      uOf R 0 * Y 3 + uOf R 0 * Y 4 + uOf R 0 * Y 5 + uOf R 0 * Y 6 + uOf R 0 * Y 7 +
      uOf R 0 * Y 8 + uOf R (succXR R) * Y 9 + uOf R (-succYR R) * Y 10 + uOf R 0 * Y 11)) =
      uOf R (succXR R) * Y 9 - uOf R (succYR R) * Y 10
    simp only [hu0, hu_neg, zero_mul, neg_mul, zero_add, add_zero, zero_sub,
      show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul, neg_neg, sub_eq_add_neg]
  · -- d_nuR2
    change sDU R (Y 7) = _; rw [hdY 7, hsum12U]
    change ((1 : ℤ).negOnePow : ℤ) • (uOf R 0 - (uOf R 0 * Y 0 + uOf R 0 * Y 1 + uOf R 0 * Y 2 +
      uOf R 0 * Y 3 + uOf R 0 * Y 4 + uOf R 0 * Y 5 + uOf R 0 * Y 6 + uOf R 0 * Y 7 +
      uOf R 0 * Y 8 + uOf R 0 * Y 9 + uOf R (succXR R) * Y 10 + uOf R (-succYR R) * Y 11)) =
      uOf R (succXR R) * Y 10 - uOf R (succYR R) * Y 11
    simp only [hu0, hu_neg, zero_mul, neg_mul, zero_add, add_zero, zero_sub,
      show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul, neg_neg, sub_eq_add_neg]
  · -- d_nuR3
    change sDU R (Y 8) = _; rw [hdY 8, hsum12U]
    change ((1 : ℤ).negOnePow : ℤ) • (uOf R 0 - (uOf R 0 * Y 0 + uOf R 0 * Y 1 + uOf R 0 * Y 2 +
      uOf R 0 * Y 3 + uOf R 0 * Y 4 + uOf R 0 * Y 5 + uOf R 0 * Y 6 + uOf R 0 * Y 7 +
      uOf R 0 * Y 8 + uOf R 0 * Y 9 + uOf R 0 * Y 10 + uOf R (succXR R) * Y 11)) = uOf R (succXR R) * Y 11
    simp only [hu0, zero_mul, zero_add, add_zero, zero_sub, show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl,
      neg_one_zsmul, neg_neg]
  · -- d_rel3_0
    change sDU R (Y 3) = _; rw [hdY 3, hsum12U]
    change ((1 : ℤ).negOnePow : ℤ) • (uOf R (succM R) - (uOf R 0 * Y 0 + uOf R 0 * Y 1 + uOf R 0 * Y 2 +
      uOf R 0 * Y 3 + uOf R 0 * Y 4 + uOf R 0 * Y 5 + uOf R 0 * Y 6 + uOf R 0 * Y 7 +
      uOf R 0 * Y 8 + uOf R (succH1 R * succXR R) * Y 9 + uOf R 0 * Y 10 + uOf R 0 * Y 11)) =
      uOf R (succH1 R) * uOf R (succXR R) * Y 9 - uOf R (succM R)
    simp only [hu0, hu_mul, zero_mul, zero_add, add_zero, show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl,
      neg_one_zsmul, neg_sub]
  · -- d_rel3_1
    change sDU R (Y 4) = _; rw [hdY 4, hsum12U]
    change ((1 : ℤ).negOnePow : ℤ) • (uOf R 0 - (uOf R 0 * Y 0 + uOf R 0 * Y 1 + uOf R 0 * Y 2 +
      uOf R 0 * Y 3 + uOf R 0 * Y 4 + uOf R 0 * Y 5 + uOf R 0 * Y 6 + uOf R 0 * Y 7 +
      uOf R 0 * Y 8 + uOf R 0 * Y 9 + uOf R (succH1 R * succXR R) * Y 10 + uOf R 0 * Y 11)) =
      uOf R (succH1 R) * uOf R (succXR R) * Y 10
    simp only [hu0, hu_mul, zero_mul, zero_add, add_zero, zero_sub,
      show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul, neg_neg]
  · -- d_rel3S_0
    have h4 : ∀ {G : Type} [AddCommGroup G] (a b c d : G), a - (-b + c + d) = b - (d + c - a) :=
      fun _ _ _ _ ↦ by abel
    change sDU R (Y 0) = _; rw [hdY 0, hsum12U]
    change ((2 : ℤ).negOnePow : ℤ) • (uOf R (succMR R false) - (uOf R 0 * Y 0 + uOf R 0 * Y 1 + uOf R 0 * Y 2 +
      uOf R (-succYP R) * Y 3 + uOf R 0 * Y 4 + uOf R (succXP R * succH1 R) * Y 5 + uOf R 0 * Y 6 +
      uOf R 0 * Y 7 + uOf R 0 * Y 8 + uOf R (succH0 R) * Y 9 + uOf R 0 * Y 10 + uOf R 0 * Y 11)) =
      uOf R (succYP R) * Y 3 - (uOf R (succH0 R) * Y 9 + uOf R (succXP R) * uOf R (succH1 R) * Y 5 - uOf R (succMR R false))
    simp only [hu0, hu_neg, hu_mul, zero_mul, neg_mul, zero_add, add_zero,
      show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_smul]; exact h4 _ _ _ _
  · -- d_rel3S_1
    have h5 : ∀ {G : Type} [AddCommGroup G] (a b c d e : G), a - (-b + c + d + -e) = b - c - (-e + d - a) :=
      fun _ _ _ _ _ ↦ by abel
    change sDU R (Y 1) = _; rw [hdY 1, hsum12U]
    change ((2 : ℤ).negOnePow : ℤ) • (uOf R (succMR R true) - (uOf R 0 * Y 0 + uOf R 0 * Y 1 + uOf R 0 * Y 2 +
      uOf R (-succXP R) * Y 3 + uOf R (succYP R) * Y 4 + uOf R 0 * Y 5 + uOf R (succXP R * succH1 R) * Y 6 +
      uOf R 0 * Y 7 + uOf R 0 * Y 8 + uOf R 0 * Y 9 + uOf R (-succH0 R) * Y 10 + uOf R 0 * Y 11)) =
      uOf R (succXP R) * Y 3 - uOf R (succYP R) * Y 4 -
        (-(uOf R (succH0 R) * Y 10) + uOf R (succXP R) * uOf R (succH1 R) * Y 6 - uOf R (succMR R true))
    simp only [hu0, hu_neg, hu_mul, zero_mul, neg_mul, zero_add, add_zero,
      show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_smul]; exact h5 _ _ _ _ _
  · -- d_rel3S_2
    have h4 : ∀ {G : Type} [AddCommGroup G] (a b c d : G), 0 - (-a + b + c + -d) = a - (-d + b + c) :=
      fun _ _ _ _ ↦ by abel
    change sDU R (Y 2) = _; rw [hdY 2, hsum12U]
    change ((2 : ℤ).negOnePow : ℤ) • (uOf R 0 - (uOf R 0 * Y 0 + uOf R 0 * Y 1 + uOf R 0 * Y 2 +
      uOf R 0 * Y 3 + uOf R (-succXP R) * Y 4 + uOf R 0 * Y 5 + uOf R 0 * Y 6 +
      uOf R (succXP R * succH1 R) * Y 7 + uOf R (succYP R * succH1 R) * Y 8 + uOf R 0 * Y 9 +
      uOf R 0 * Y 10 + uOf R (-succH0 R) * Y 11)) =
      uOf R (succXP R) * Y 4 - (-(uOf R (succH0 R) * Y 11) + uOf R (succXP R) * uOf R (succH1 R) * Y 7 +
        uOf R (succYP R) * uOf R (succH1 R) * Y 8)
    simp only [hu0, hu_neg, hu_mul, zero_mul, neg_mul, zero_add, add_zero,
      show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_smul]; exact h4 _ _ _ _

end Rel3Cx

end IntegralARC.ProjectiveLine
