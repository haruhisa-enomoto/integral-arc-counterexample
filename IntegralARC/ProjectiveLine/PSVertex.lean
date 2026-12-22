/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PSRows

/-! # The projections for `P ⊗ S` at the vertices -/

@[expose] public noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.LetterSys IntegralARC.Tables IntegralARC.WordPoly
open scoped BigOperators

variable (R : Type) [CommRing R] in
lemma rhoU_lab' {k : ℕ} (hk : k < 120) : rhoU R (8 + k) = p1U R (labE R k) := by
  rw [rhoU_labE R _ (by omega), labE_lab k hk, ← lrho_id (p1LocUHom R true) (8 + k) (by omega)]

lemma rU10 (R : Type) [CommRing R] : rhoU R 10 = p1U R (yR R) := rhoU_lab' R (k := 2) (by omega)
lemma rU11 (R : Type) [CommRing R] : rhoU R 11 = p1U R (xR R) := rhoU_lab' R (k := 3) (by omega)
lemma rU12 (R : Type) [CommRing R] : rhoU R 12 = p1U R (yQ R) := rhoU_lab' R (k := 4) (by omega)
lemma rU13 (R : Type) [CommRing R] : rhoU R 13 = p1U R (xQ R) := rhoU_lab' R (k := 5) (by omega)
lemma rU22 (R : Type) [CommRing R] : rhoU R 22 = p1U R (aa R 0) := rhoU_lab' R (k := 14) (by omega)
lemma rU23 (R : Type) [CommRing R] : rhoU R 23 = p1U R (aa R 1) := rhoU_lab' R (k := 15) (by omega)
lemma rU24 (R : Type) [CommRing R] : rhoU R 24 = p1U R (aa R 2) := rhoU_lab' R (k := 16) (by omega)
lemma rU25 (R : Type) [CommRing R] : rhoU R 25 = p1U R (ab R 0) := rhoU_lab' R (k := 17) (by omega)
lemma rU26 (R : Type) [CommRing R] : rhoU R 26 = p1U R (ab R 1) := rhoU_lab' R (k := 18) (by omega)
lemma rU27 (R : Type) [CommRing R] : rhoU R 27 = p1U R (ab R 2) := rhoU_lab' R (k := 19) (by omega)
lemma rU31 (R : Type) [CommRing R] : rhoU R 31 = p1U R (aaR R 0) := rhoU_lab' R (k := 23) (by omega)
lemma rU32 (R : Type) [CommRing R] : rhoU R 32 = p1U R (aaR R 1) := rhoU_lab' R (k := 24) (by omega)
lemma rU33 (R : Type) [CommRing R] : rhoU R 33 = p1U R (aaR R 2) := rhoU_lab' R (k := 25) (by omega)
lemma rU34 (R : Type) [CommRing R] : rhoU R 34 = p1U R (aaR R 3) := rhoU_lab' R (k := 26) (by omega)
lemma rU35 (R : Type) [CommRing R] : rhoU R 35 = p1U R (abR R 0) := rhoU_lab' R (k := 27) (by omega)
lemma rU36 (R : Type) [CommRing R] : rhoU R 36 = p1U R (abR R 1) := rhoU_lab' R (k := 28) (by omega)
lemma rU37 (R : Type) [CommRing R] : rhoU R 37 = p1U R (abR R 2) := rhoU_lab' R (k := 29) (by omega)
lemma rU38 (R : Type) [CommRing R] : rhoU R 38 = p1U R (abR R 3) := rhoU_lab' R (k := 30) (by omega)
lemma rU43 (R : Type) [CommRing R] : rhoU R 43 = p1U R (ac R 0) := rhoU_lab' R (k := 35) (by omega)
lemma rU44 (R : Type) [CommRing R] : rhoU R 44 = p1U R (ac R 1) := rhoU_lab' R (k := 36) (by omega)
lemma rU45 (R : Type) [CommRing R] : rhoU R 45 = p1U R (ac R 2) := rhoU_lab' R (k := 37) (by omega)
lemma rU46 (R : Type) [CommRing R] : rhoU R 46 = p1U R (ac R 3) := rhoU_lab' R (k := 38) (by omega)
lemma rU47 (R : Type) [CommRing R] : rhoU R 47 = p1U R (acR R 0) := rhoU_lab' R (k := 39) (by omega)
lemma rU48 (R : Type) [CommRing R] : rhoU R 48 = p1U R (acR R 1) := rhoU_lab' R (k := 40) (by omega)
lemma rU49 (R : Type) [CommRing R] : rhoU R 49 = p1U R (acR R 2) := rhoU_lab' R (k := 41) (by omega)
lemma rU50 (R : Type) [CommRing R] : rhoU R 50 = p1U R (acR R 3) := rhoU_lab' R (k := 42) (by omega)
lemma rU51 (R : Type) [CommRing R] : rhoU R 51 = p1U R (acR R 4) := rhoU_lab' R (k := 43) (by omega)
lemma rU58 (R : Type) [CommRing R] : rhoU R 58 = p1U R (at_ R) := rhoU_lab' R (k := 50) (by omega)
lemma rU60 (R : Type) [CommRing R] : rhoU R 60 = p1U R (aq0 R 0) := rhoU_lab' R (k := 52) (by omega)
lemma rU61 (R : Type) [CommRing R] : rhoU R 61 = p1U R (aq0 R 1) := rhoU_lab' R (k := 53) (by omega)
lemma rU62 (R : Type) [CommRing R] : rhoU R 62 = p1U R (aq0 R 2) := rhoU_lab' R (k := 54) (by omega)
lemma rU63 (R : Type) [CommRing R] : rhoU R 63 = p1U R (aq1 R 0) := rhoU_lab' R (k := 55) (by omega)
lemma rU64 (R : Type) [CommRing R] : rhoU R 64 = p1U R (aq1 R 1) := rhoU_lab' R (k := 56) (by omega)
lemma rU65 (R : Type) [CommRing R] : rhoU R 65 = p1U R (aq1 R 2) := rhoU_lab' R (k := 57) (by omega)
lemma rU66 (R : Type) [CommRing R] : rhoU R 66 = p1U R (aq0R R 0) := rhoU_lab' R (k := 58) (by omega)
lemma rU67 (R : Type) [CommRing R] : rhoU R 67 = p1U R (aq0R R 1) := rhoU_lab' R (k := 59) (by omega)
lemma rU68 (R : Type) [CommRing R] : rhoU R 68 = p1U R (aq1R R 0) := rhoU_lab' R (k := 60) (by omega)
lemma rU69 (R : Type) [CommRing R] : rhoU R 69 = p1U R (aq1R R 1) := rhoU_lab' R (k := 61) (by omega)
lemma rU70 (R : Type) [CommRing R] : rhoU R 70 = p1U R (aV R 0) := rhoU_lab' R (k := 62) (by omega)
lemma rU71 (R : Type) [CommRing R] : rhoU R 71 = p1U R (aV R 1) := rhoU_lab' R (k := 63) (by omega)
lemma rU72 (R : Type) [CommRing R] : rhoU R 72 = p1U R (aV R 2) := rhoU_lab' R (k := 64) (by omega)
lemma rU73 (R : Type) [CommRing R] : rhoU R 73 = p1U R (aV R 3) := rhoU_lab' R (k := 65) (by omega)
lemma rU78 (R : Type) [CommRing R] : rhoU R 78 = p1U R (aVR R 0) := rhoU_lab' R (k := 70) (by omega)
lemma rU79 (R : Type) [CommRing R] : rhoU R 79 = p1U R (aVR R 1) := rhoU_lab' R (k := 71) (by omega)
lemma rU80 (R : Type) [CommRing R] : rhoU R 80 = p1U R (aVR R 2) := rhoU_lab' R (k := 72) (by omega)
lemma rU91 (R : Type) [CommRing R] : rhoU R 91 = p1U R (ar2 R) := rhoU_lab' R (k := 83) (by omega)
lemma rU92 (R : Type) [CommRing R] : rhoU R 92 = p1U R (pA R .rel2S rfl) := rhoU_lab' R (k := 84) (by omega)

lemma D1721 : PSL.S.D 1721 = [(-1, [60, 1674]), (1, [1672, 280]), (1, [1714, 663])] := by decide +kernel
lemma D1783 : PSL.S.D 1783 = [(-1, [70, 1674]), (1, [1672, 282]), (1, [1776, 663])] := by decide +kernel
lemma D1893 : PSL.S.D 1893 = [(1, [65, 1674]), (1, [1672, 284]), (1, [1886, 664])] := by decide +kernel

lemma pi2_4 : SRow.ent (PSO.π 2) 4 = [(1, [11, 22, 1671])] := by decide +kernel
lemma pi2_5 : SRow.ent (PSO.π 2) 5 = [(1, [11, 23, 1671])] := by decide +kernel
lemma pi2_6 : SRow.ent (PSO.π 2) 6 = [(1, [11, 25, 1671])] := by decide +kernel
lemma pi2_7 : SRow.ent (PSO.π 2) 7 = [(1, [11, 26, 1671])] := by decide +kernel
lemma pi2_8 : SRow.ent (PSO.π 2) 8 = [(1, [11, 43, 1671])] := by decide +kernel
lemma pi2_9 : SRow.ent (PSO.π 2) 9 = [(1, [11, 44, 1671])] := by decide +kernel
lemma pi2_10 : SRow.ent (PSO.π 2) 10 = [(1, [11, 45, 1671])] := by decide +kernel
lemma pi2_11 : SRow.ent (PSO.π 2) 11 = [(1, [11, 22, 58, 1714]), (-1, [11, 43, 58, 1776]), (1, [11, 91, 13, 1673]), (1, [11, 23, 58, 66, 1673]), (-1, [11, 44, 58, 78, 1673]), (-1, [11, 45, 58, 79, 1673]), (-1, [34, 58, 62, 13, 1673]), (-1, [38, 58, 65, 13, 1673]), (1, [51, 58, 73, 13, 1673])] := by decide +kernel
lemma pi2_12 : SRow.ent (PSO.π 2) 12 = [(1, [10, 91, 13, 1673]), (1, [10, 23, 58, 66, 1673]), (1, [10, 24, 58, 67, 1673]), (-1, [10, 44, 58, 78, 1673]), (-1, [10, 45, 58, 79, 1673]), (-1, [10, 46, 58, 80, 1673]), (-1, [31, 58, 60, 13, 1673]), (1, [32, 58, 60, 12, 1673]), (1, [33, 58, 61, 12, 1673]), (-1, [35, 58, 63, 13, 1673]), (1, [36, 58, 64, 13, 1673]), (1, [37, 58, 65, 13, 1673]), (1, [47, 58, 70, 13, 1673]), (-1, [48, 58, 70, 12, 1673]), (-1, [49, 58, 71, 12, 1673]), (-1, [50, 58, 72, 12, 1673])] := by decide +kernel
lemma pi2_13 : SRow.ent (PSO.π 2) 13 = [(1, [10, 91, 12, 1673]), (1, [11, 26, 58, 1886]), (-1, [11, 25, 58, 69, 1673]), (-1, [31, 58, 60, 12, 1673]), (1, [32, 58, 61, 12, 1673]), (1, [33, 58, 62, 12, 1673]), (-1, [35, 58, 63, 12, 1673]), (1, [36, 58, 64, 12, 1673]), (1, [37, 58, 65, 12, 1673]), (1, [47, 58, 70, 12, 1673]), (-1, [48, 58, 71, 12, 1673]), (-1, [49, 58, 72, 12, 1673]), (-1, [50, 58, 73, 12, 1673])] := by decide +kernel
lemma pi2_14 : SRow.ent (PSO.π 2) 14 = [(1, [92, 1675]), (-1, [11, 91, 1674]), (-1, [11, 22, 58, 1721]), (1, [11, 43, 58, 1783]), (-1, [32, 58, 66, 1675]), (-1, [33, 58, 67, 1675]), (1, [34, 58, 62, 1674]), (1, [38, 58, 65, 1674]), (1, [48, 58, 78, 1675]), (1, [49, 58, 79, 1675]), (1, [50, 58, 80, 1675]), (-1, [51, 58, 73, 1674])] := by decide +kernel
lemma pi2_15 : SRow.ent (PSO.π 2) 15 = [(-1, [10, 91, 1674]), (1, [11, 26, 58, 1893]), (1, [31, 58, 60, 1674]), (-1, [32, 58, 61, 1674]), (1, [32, 58, 66, 1676]), (-1, [33, 58, 62, 1674]), (1, [33, 58, 67, 1676]), (1, [35, 58, 63, 1674]), (-1, [36, 58, 64, 1674]), (-1, [37, 58, 65, 1674]), (-1, [47, 58, 70, 1674]), (1, [48, 58, 71, 1674]), (-1, [48, 58, 78, 1676]), (1, [49, 58, 72, 1674]), (-1, [49, 58, 79, 1676]), (1, [50, 58, 73, 1674]), (-1, [50, 58, 80, 1676])] := by decide +kernel
lemma pi3_16 : SRow.ent (PSO.π 3) 16 = [(1, [22, 1671])] := by decide +kernel
lemma pi3_17 : SRow.ent (PSO.π 3) 17 = [(1, [23, 1671])] := by decide +kernel
lemma pi3_18 : SRow.ent (PSO.π 3) 18 = [(1, [24, 1671])] := by decide +kernel
lemma pi3_19 : SRow.ent (PSO.π 3) 19 = [(1, [25, 1671])] := by decide +kernel
lemma pi3_20 : SRow.ent (PSO.π 3) 20 = [(1, [26, 1671])] := by decide +kernel
lemma pi3_21 : SRow.ent (PSO.π 3) 21 = [(1, [27, 1671])] := by decide +kernel
lemma pi3_22 : SRow.ent (PSO.π 3) 22 = [(1, [43, 1671])] := by decide +kernel
lemma pi3_23 : SRow.ent (PSO.π 3) 23 = [(1, [44, 1671])] := by decide +kernel
lemma pi3_24 : SRow.ent (PSO.π 3) 24 = [(1, [45, 1671])] := by decide +kernel
lemma pi3_25 : SRow.ent (PSO.π 3) 25 = [(1, [46, 1671])] := by decide +kernel
lemma pi3_26 : SRow.ent (PSO.π 3) 26 = [(1, [22, 58, 1714]), (-1, [43, 58, 1776]), (1, [91, 13, 1673]), (1, [23, 58, 66, 1673]), (1, [24, 58, 67, 1673]), (-1, [44, 58, 78, 1673]), (-1, [45, 58, 79, 1673]), (-1, [46, 58, 80, 1673])] := by decide +kernel
lemma pi3_27 : SRow.ent (PSO.π 3) 27 = [(1, [27, 58, 1886]), (1, [91, 12, 1673]), (-1, [25, 58, 68, 1673]), (-1, [26, 58, 69, 1673])] := by decide +kernel
lemma pi3_28 : SRow.ent (PSO.π 3) 28 = [(-1, [91, 1674]), (-1, [22, 58, 1721]), (1, [27, 58, 1893]), (1, [43, 58, 1783])] := by decide +kernel

variable {R : Type} [CommRing R] {Q : PredStrict R} {ρ : ℕ → (PointAlg.alg (uS R)).A} (L : PSLetters Q ρ)

/-- An entry of a letter. -/
abbrev lrow (ρ : ℕ → (PointAlg.alg (uS R)).A) (a : ℕ) (i : SuccIdx) : (uAlg R).A := PointAlg.row (uS R) (ρ a) i

include L

lemma lrow_mul_yQ (a : ℕ) (i : SuccIdx) (hi : i ≠ .q1y) : PointAlg.row (uS R) (ρ a * ρ 663) i = 0 := by
  rw [show (663 : ℕ) = 255 + 408 from rfl, ρV L (by omega)]
  refine (PointAlg.row_mul_blk _ _ _ _).trans (Finset.sum_eq_zero fun c _ ↦ ?_)
  exact (congrArg (_ * ·) (yQ_col c i hi)).trans (mul_zero _)

lemma lrow_mul_xQ (a : ℕ) (i : SuccIdx) (hi : i ≠ .q1x) : PointAlg.row (uS R) (ρ a * ρ 664) i = 0 := by
  rw [show (664 : ℕ) = 255 + 409 from rfl, ρV L (by omega)]
  refine (PointAlg.row_mul_blk _ _ _ _).trans (Finset.sum_eq_zero fun c _ ↦ ?_)
  exact (congrArg (_ * ·) (xQ_col c i hi)).trans (mul_zero _)

omit L in
lemma sum_delta_q1r (f : SuccIdx → (uAlg R).A) : ∑ c, f c * (uS R).δ c .q1r = 0 :=
  Finset.sum_eq_zero fun c _ ↦ by
    change f c * p1U R (p1SuccDelta R true c .q1r) = 0
    cases c <;> simp [p1SuccDelta, p1u_zero]

omit L in
lemma sum_delta_q1x (f : SuccIdx → (uAlg R).A) : ∑ c, f c * (uS R).δ c .q1x = f .q1r * p1U R (yQ R) := by
  rw [Finset.sum_eq_single .q1r (fun c _ hc ↦ ?_) (by simp)]
  · rfl
  · change f c * p1U R (p1SuccDelta R true c .q1x) = 0
    cases c <;> simp [p1SuccDelta, p1u_zero] at hc ⊢

omit L in
lemma sum_delta_q1y (f : SuccIdx → (uAlg R).A) : ∑ c, f c * (uS R).δ c .q1y = -(f .q1r * p1U R (xQ R)) := by
  rw [Finset.sum_eq_single .q1r (fun c _ hc ↦ ?_) (by simp)]
  · change f .q1r * p1U R (-xQ R) = _
    rw [p1u_neg, mul_neg]
  · change f c * p1U R (p1SuccDelta R true c .q1y) = 0
    cases c <;> simp [p1SuccDelta, p1u_zero] at hc ⊢

/-- The differential of a divided letter. -/
lemma lrow_d_div {a a' u c₂ : ℕ} {n : ℤ} (ha : a < 2187) (hu : u < 255) {c c₃ : ℕ} (hc : c < 1393)
    (hD : PSL.S.D a = [(n, [u, 1674]), (1, [1672, c₂]), (1, [a', c₃])]) (hc₂ : c₂ = 255 + c) (hdeg : PSL.S.deg a = -2)
    (i : SuccIdx) (h0 : PointAlg.row (uS R) (ρ a' * ρ c₃) i = 0) :
    (uAlg R).d (lrow ρ a i) = n • (rhoU R u * if i = .q1r then eU R 6 else 0) + succVal R (rhoV Q c) .h i +
      ∑ c : SuccIdx, lrow ρ a c * (uS R).δ c i := by
  rw [row_letter_d L ha i, hdeg, hD, show ((-2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul]
  congr 1
  simp only [eval_cons, eval_nil, evalW_cons, evalW_nil, mul_one, add_zero, one_zsmul, PointAlg.row_add,
    PointAlg.row_zsmul]
  rw [h0, add_zero, ρU L hu, PointAlg.row_pt_mul, hc₂, show (1672 : ℕ) = 1648 + (24 : Fin 29) from rfl,
    row_cell_blk L 24 hc, show (1674 : ℕ) = 1648 + (26 : Fin 29) from rfl, ρcell L]
  rfl

lemma lrow_spec {a : ℕ} (ha : a < 2187) (hl : PSL.S.l a = 5) (hd : PSL.S.deg a = -2) (i : SuccIdx) {r : Fin 8} {m : ℤ}
    (hb : i.base = r) (hm : -2 + i.deg = m) : USpec R 5 r m (lrow ρ a i) := by
  have h := row_letter_spec L ha 5 hl i
  rw [hd, hb, hm] at h
  exact h

/-- The comparison homotopies, read off from the letters. -/
def psCmp : PredSuccDivCompare R Q.W.D where
  kq0 := lrow ρ 1721 .q1r
  kq0_spec := lrow_spec L (by omega) (by decide +kernel) (by decide +kernel) .q1r rfl rfl
  d_kq0 := by
    rw [lrow_d_div L (c := 25) (by omega) (by omega) (by omega) D1721 rfl (by decide +kernel) _ (lrow_mul_yQ L _ _ (by decide)),
      sum_delta_q1r, ite_eq_left rfl, neg_one_zsmul, add_zero]
    have e : rhoU R 60 * eU R 6 = p1U R (aq0 R 0) := by rw [rU60]; exact (USpec.ofC0 (c0_aq0 R 0)).right
    rw [e, neg_add_eq_sub]; rfl
  lq0 := lrow ρ 1721 .q1x
  lq0_spec := lrow_spec L (by omega) (by decide +kernel) (by decide +kernel) .q1x rfl rfl
  d_lq0 := by
    rw [lrow_d_div L (c := 25) (by omega) (by omega) (by omega) D1721 rfl (by decide +kernel) _ (lrow_mul_yQ L _ _ (by decide)),
      sum_delta_q1x, ite_eq_right (by decide), mul_zero, smul_zero, zero_add]; rfl
  kq1 := -lrow ρ 1893 .q1r
  kq1_spec := (lrow_spec L (by omega) (by decide +kernel) (by decide +kernel) .q1r rfl rfl).neg
  d_kq1 := by
    rw [map_neg, lrow_d_div L (c := 29) (by omega) (by omega) (by omega) D1893 rfl (by decide +kernel) _ (lrow_mul_xQ L _ _ (by decide)),
      sum_delta_q1r, ite_eq_left rfl, one_zsmul, add_zero]
    have e : rhoU R 65 * eU R 6 = p1U R (aq1 R 2) := by rw [rU65]; exact (USpec.ofC0 (c0_aq1 R 2)).right
    rw [e, neg_add, add_comm, ← sub_eq_add_neg]; rfl
  lq1 := -lrow ρ 1893 .q1y
  lq1_spec := (lrow_spec L (by omega) (by decide +kernel) (by decide +kernel) .q1y rfl rfl).neg
  d_lq1 := by
    rw [map_neg, lrow_d_div L (c := 29) (by omega) (by omega) (by omega) D1893 rfl (by decide +kernel) _ (lrow_mul_xQ L _ _ (by decide)),
      sum_delta_q1y, ite_eq_right (by decide), mul_zero, smul_zero, zero_add, neg_mul, neg_add, neg_neg, sub_neg_eq_add]; rfl
  kv := lrow ρ 1783 .q1r
  kv_spec := lrow_spec L (by omega) (by decide +kernel) (by decide +kernel) .q1r rfl rfl
  d_kv := by
    rw [lrow_d_div L (c := 27) (by omega) (by omega) (by omega) D1783 rfl (by decide +kernel) _ (lrow_mul_yQ L _ _ (by decide)),
      sum_delta_q1r, ite_eq_left rfl, neg_one_zsmul, add_zero]
    have e : rhoU R 70 * eU R 6 = p1U R (aV R 0) := by rw [rU70]; exact (USpec.ofC0 (c0_aV R 0)).right
    rw [e, neg_add_eq_sub]; rfl
  lv := lrow ρ 1783 .q1x
  lv_spec := lrow_spec L (by omega) (by decide +kernel) (by decide +kernel) .q1x rfl rfl
  d_lv := by
    rw [lrow_d_div L (c := 27) (by omega) (by omega) (by omega) D1783 rfl (by decide +kernel) _ (lrow_mul_yQ L _ _ (by decide)),
      sum_delta_q1x, ite_eq_right (by decide), mul_zero, smul_zero, zero_add]; rfl

/-! ### The projections as closed rows -/

/-- The projection at the vertex `v`. -/
def psPiE (hπ : ∀ v < 8, PSO.piOK v = true) (v : Fin 8) : MapData (psVertSub R Q.W.D v) (idemUData R v) where
  φ _ g := psRow ρ (PSO.π v) g.1
  mem _ g := by
    have h := hπ v v.2
    simp only [PSO.piOK, Bool.and_eq_true] at h
    have h1 := (psRow_spec L h.1 g.1).1
    rw [zero_add] at h1
    change _ ∈ (uAlg R).grading ((psData R Q.W.D).deg g.1 - 0)
    rwa [sub_zero]
  left _ g := by
    have h := hπ v v.2
    simp only [PSO.piOK, Bool.and_eq_true] at h
    exact (psRow_spec L h.1 g.1).2.1
  right _ g := by
    have h := hπ v v.2
    simp only [PSO.piOK, Bool.and_eq_true] at h
    exact (psRow_spec L h.1 g.1).2.2.1
  chain _ g := by
    have h := hπ v v.2
    simp only [PSO.piOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    have h1 := OData.chain_π (hdiag := psHdiag Q) L.good (psEvC Q L.old) (psCellSpec Q L.old) v v v h.1
      (fun b hb ↦ eval_zeroX L.good L.val (h.2 b hb)) g.1
    have h2 := sum_subtype_of_zero (fun g' : PSIdx ↦ g'.vert = v)
      (fun g' ↦ psRow ρ (PSO.π v) g' * (psData R Q.W.D).δ g' g.1) (fun g' hg' ↦ by
        rw [(psRow_spec L h.1 g').2.2.2 hg', zero_mul])
    rw [Fintype.sum_unique]
    refine (congrArg₂ (· + ·) (zero_mul _) ?_).trans ((zero_add _).trans (h1.trans h2))
    change ((0 : ℤ).negOnePow : ℤ) • _ = _
    rw [Int.negOnePow_zero, Units.val_one, one_zsmul]
    rfl

/-! ### Values -/

omit L in
lemma psRow_at (r : SRow) (k : Fin 35) (a : SuccIdx) (h : a.vert = (pCell k).base) {p : Poly} (hp : SRow.ent r k = p) :
    psRow ρ r ⟨(pCell k, a), h⟩ = PointAlg.row (uS R) (eval ρ p) a := by
  subst hp
  exact congrArg (fun c : Fin 35 ↦ PointAlg.row (uS R) (eval ρ (SRow.ent r c)) a) (pCell.symm_apply_apply k)

omit L in
lemma row_eval_cons (c : ℤ) (w : Word) (p : Poly) (a : SuccIdx) : PointAlg.row (uS R) (eval ρ ((c, w) :: p)) a =
    c • PointAlg.row (uS R) (evalW ρ w) a + PointAlg.row (uS R) (eval ρ p) a := rfl

omit L in
lemma row_eval_nil (a : SuccIdx) : PointAlg.row (uS R) (eval ρ []) a = 0 := rfl

lemma row_evalW_cons {u : ℕ} (h : u < 255) (v : ℕ) (w : Word) (a : SuccIdx) :
    PointAlg.row (uS R) (evalW ρ (u :: v :: w)) a = rhoU R u * PointAlg.row (uS R) (evalW ρ (v :: w)) a := by
  rw [evalW_cons, ρU L h, PointAlg.row_pt_mul]

omit L in
lemma row_evalW_single (u : ℕ) (a : SuccIdx) : PointAlg.row (uS R) (evalW ρ [u]) a = lrow ρ u a := by
  rw [evalW_cons, evalW_nil, mul_one]

lemma lcell (k : Fin 29) (a : SuccIdx) : lrow ρ (1648 + k) a = if a = sCell k then eU R (sCell k).base else 0 := by
  rw [lrow, ρcell L]; rfl

lemma lcell23 (a : SuccIdx) : lrow ρ 1671 a = if a = .e then eU R 4 else 0 := lcell L 23 a
lemma lcell24 (a : SuccIdx) : lrow ρ 1672 a = if a = .h then eU R 5 else 0 := lcell L 24 a
lemma lcell25 (a : SuccIdx) : lrow ρ 1673 a = if a = .q0 then eU R 7 else 0 := lcell L 25 a
lemma lcell26 (a : SuccIdx) : lrow ρ 1674 a = if a = .q1r then eU R 6 else 0 := lcell L 26 a
lemma lcell27 (a : SuccIdx) : lrow ρ 1675 a = if a = .q1x then eU R 7 else 0 := lcell L 27 a
lemma lcell28 (a : SuccIdx) : lrow ρ 1676 a = if a = .q1y then eU R 7 else 0 := lcell L 28 a

section Units

omit L
variable (R)
lemma raa (k) : p1U R (aa R k) * eU R 4 = p1U R (aa R k) := (USpec.ofC0 (c0_aa R k)).right
lemma rab (k) : p1U R (ab R k) * eU R 4 = p1U R (ab R k) := (USpec.ofC0 (c0_ab R k)).right
lemma rac (k) : p1U R (ac R k) * eU R 4 = p1U R (ac R k) := (USpec.ofC0 (c0_ac R k)).right
lemma rar2 : p1U R (ar2 R) * eU R 6 = p1U R (ar2 R) := (USpec.ofHS (HasSpec.ofLabel R .rel2 rfl)).right
lemma rrel2S : p1U R (pA R .rel2S rfl) * eU R 7 = p1U R (pA R .rel2S rfl) := (USpec.ofHS (HasSpec.ofLabel R .rel2S rfl)).right
lemma raq0 (k) : p1U R (aq0 R k) * eU R 6 = p1U R (aq0 R k) := (USpec.ofC0 (c0_aq0 R k)).right
lemma raq1 (k) : p1U R (aq1 R k) * eU R 6 = p1U R (aq1 R k) := (USpec.ofC0 (c0_aq1 R k)).right
lemma raV (k) : p1U R (aV R k) * eU R 6 = p1U R (aV R k) := (USpec.ofC0 (c0_aV R k)).right
lemma raq0R (k) : p1U R (aq0R R k) * eU R 7 = p1U R (aq0R R k) := (USpec.ofHS (HasSpec.ofLabel R (.qR 0 k) rfl)).right
lemma raq1R (k) : p1U R (aq1R R k) * eU R 7 = p1U R (aq1R R k) := (USpec.ofHS (HasSpec.ofLabel R (.qR 1 k) rfl)).right
lemma raVR (k) : p1U R (aVR R k) * eU R 7 = p1U R (aVR R k) := (USpec.ofHS (HasSpec.ofLabel R (.vzR 0 k) rfl)).right

end Units

/-- Evaluate an explicit row at a cell. -/
macro "row_tac" L:ident : tactic => `(tactic| simp only [row_eval_cons, row_eval_nil, row_evalW_cons $L, row_evalW_single,
    Nat.reduceLT, lcell23 $L, lcell24 $L, lcell25 $L, lcell26 $L, lcell27 $L, lcell28 $L, rU10, rU11, rU12, rU13, rU22, rU23, rU24, rU25, rU26,
    rU27, rU31, rU32, rU33, rU34, rU35, rU36, rU37, rU38, rU43, rU44, rU45, rU46, rU47, rU48, rU49, rU50, rU51, rU58, rU60,
    rU61, rU62, rU63, rU64, rU65, rU66, rU67, rU68, rU69, rU70, rU71, rU72, rU73, rU78, rU79, rU80, rU91, rU92,
    ite_true, ite_false, reduceCtorEq, mul_zero, smul_zero, zero_add, add_zero, raa, rab, rac, rar2, rrel2S, raq0, raq1, raV, raq0R, raq1R,
    raVR, one_zsmul, neg_one_zsmul])

variable (hπ : ∀ v < 8, PSO.piOK v = true)

/-! ### The vertex `3` -/

lemma psPiE3_a (k : Fin 3) : (psPiE L hπ 3).φ () (ps3Equiv (.a k)) = psPi3Val R Q.W.D (psCmp L) (.a k) := by
  change _ = p1U R (aa R k)
  fin_cases k
  · refine (psRow_at _ 16 _ _ pi3_16).trans ?_
    row_tac L
    exact rfl
  · refine (psRow_at _ 17 _ _ pi3_17).trans ?_
    row_tac L
    exact rfl
  · refine (psRow_at _ 18 _ _ pi3_18).trans ?_
    row_tac L
    exact rfl

lemma psPiE3_b (k : Fin 3) : (psPiE L hπ 3).φ () (ps3Equiv (.b k)) = psPi3Val R Q.W.D (psCmp L) (.b k) := by
  change _ = p1U R (ab R k)
  fin_cases k
  · refine (psRow_at _ 19 _ _ pi3_19).trans ?_
    row_tac L
    exact rfl
  · refine (psRow_at _ 20 _ _ pi3_20).trans ?_
    row_tac L
    exact rfl
  · refine (psRow_at _ 21 _ _ pi3_21).trans ?_
    row_tac L
    exact rfl

lemma psPiE3_c (k : Fin 4) : (psPiE L hπ 3).φ () (ps3Equiv (.c k)) = psPi3Val R Q.W.D (psCmp L) (.c k) := by
  change _ = p1U R (ac R k)
  fin_cases k
  · refine (psRow_at _ 22 _ _ pi3_22).trans ?_
    row_tac L
    exact rfl
  · refine (psRow_at _ 23 _ _ pi3_23).trans ?_
    row_tac L
    exact rfl
  · refine (psRow_at _ 24 _ _ pi3_24).trans ?_
    row_tac L
    exact rfl
  · refine (psRow_at _ 25 _ _ pi3_25).trans ?_
    row_tac L
    exact rfl

lemma psPiE3_qr : (psPiE L hπ 3).φ () (ps3Equiv .qr) = psPi3Val R Q.W.D (psCmp L) .qr := by
  refine (psRow_at _ 28 _ _ pi3_28).trans ?_
  row_tac L
  change _ = -p1U R (ar2 R) - p1U R (aa R 0 * at_ R) * lrow ρ 1721 .q1r - p1U R (ab R 2 * at_ R) * (-lrow ρ 1893 .q1r) +
    p1U R (ac R 0 * at_ R) * lrow ρ 1783 .q1r
  simp only [p1u_mul, mul_neg, mul_assoc]
  abel

omit L in
lemma ps3_sum_tail (f : PS3Idx → (uAlg R).A) (h : ∀ i, i ≠ .qx → i ≠ .qy → f i = 0) : ∑ i, f i = f .qx + f .qy := by
  change (ps3All.map f).sum = _
  simp [ps3All, h]

omit L in
lemma ps3_tail_x (D : PredData R) (l : PS3Idx) (hx : l ≠ .qx) (hy : l ≠ .qy) :
    (psVertSub R D 3).δ (ps3Equiv .qx) (ps3Equiv l) = if l = .qry then -eU R 7 else 0 := by
  cases l
  case qx => exact absurd rfl hx
  case qy => exact absurd rfl hy
  all_goals
    dsimp only [psVertSub, subData, ps3Equiv, Equiv.coe_fn_mk, ps3ToSub]
    rw [ps_δ_ne_b R D (by simp)]
    simp [p1PredDelta, succVal_zero, succVal_neg, succVal_of_sMat succHom_yQ, val_sSingle, p1u_zero]

omit L in
lemma ps3_tail_y (D : PredData R) (l : PS3Idx) (hx : l ≠ .qx) (hy : l ≠ .qy) :
    (psVertSub R D 3).δ (ps3Equiv .qy) (ps3Equiv l) = if l = .qrx then eU R 7 else 0 := by
  cases l
  case qx => exact absurd rfl hx
  case qy => exact absurd rfl hy
  all_goals
    dsimp only [psVertSub, subData, ps3Equiv, Equiv.coe_fn_mk, ps3ToSub]
    rw [ps_δ_ne_b R D (by simp)]
    simp [p1PredDelta, succVal_zero, succVal_of_sMat succHom_xQ, val_sSingle, p1u_zero]

/-- The homotopy between the two projections at the vertex `3`. -/
def psH3 (E : PS3Idx → (uAlg R).A) : PS3Idx → (uAlg R).A
  | .qx => E .qry
  | .qy => -E .qrx
  | _ => 0

theorem psPiE3_acyclic : IsAcyclic (cone (psPiE L hπ 3)) := by
  let F := psPi3 R Q.W.D (psCmp L)
  let G := psPiE L hπ 3
  let E : PS3Idx → (uAlg R).A := fun i ↦ G.φ () (ps3Equiv i) - F.φ () (ps3Equiv i)
  have hF : ∀ i, F.φ () (ps3Equiv i) = psPi3Val R Q.W.D (psCmp L) i := fun i ↦
    congrArg (psPi3Val R Q.W.D (psCmp L)) (ps3Equiv.symm_apply_apply i)
  have hEm : ∀ i, E i ∈ (uAlg R).grading ((psVertSub R Q.W.D 3).deg (ps3Equiv i)) := fun i ↦ by
    have h := Submodule.sub_mem _ (G.mem () (ps3Equiv i)) (F.mem () (ps3Equiv i))
    rwa [show (idemUData R 3).deg () = 0 from rfl, sub_zero] at h
  have hEl : ∀ i, (idemUData R 3).f () * E i = E i := fun i ↦ by simp only [E, mul_sub, G.left, F.left]
  have hEr : ∀ i, E i * (psVertSub R Q.W.D 3).f (ps3Equiv i) = E i := fun i ↦ by simp only [E, sub_mul, G.right, F.right]
  refine isAcyclic_cone_of_tails (fun _ _ ↦ rfl) rfl F G (fun g ↦ ps3Equiv.symm g = .qx ∨ ps3Equiv.symm g = .qy)
    (fun g ↦ psH3 E (ps3Equiv.symm g)) (fun g ↦ ?_) (fun g ↦ ?_) (fun g ↦ ?_) (fun g hg ↦ ?_) (fun g hg ↦ ?_) (fun g hg ↦ ?_)
    (psPi3_acyclic R Q.W.D (psCmp L))
  all_goals obtain ⟨i, rfl⟩ := ps3Equiv.surjective g
  all_goals simp only [Equiv.symm_apply_apply] at *
  · cases i
    case qx => exact hEm .qry
    case qy => exact Submodule.neg_mem _ (hEm .qrx)
    all_goals exact Submodule.zero_mem _
  · cases i
    case qx => exact hEl .qry
    case qy => exact (mul_neg _ _).trans (congrArg _ (hEl .qrx))
    all_goals exact mul_zero _
  · cases i
    case qx => exact hEr .qry
    case qy => exact (neg_mul _ _).trans (congrArg _ (hEr .qrx))
    all_goals exact zero_mul _
  · obtain ⟨h1, h2⟩ := not_or.mp hg
    rw [← Equiv.sum_comp ps3Equiv]
    simp only [Equiv.symm_apply_apply]
    rw [ps3_sum_tail _ (fun i h3 h4 ↦ by cases i <;> first | exact absurd rfl h3 | exact absurd rfl h4 | exact zero_mul _),
      ps3_tail_x Q.W.D i h1 h2, ps3_tail_y Q.W.D i h1 h2]
    change E i = -(E .qry * _ + -E .qrx * _)
    cases i
    case qx => exact absurd rfl h1
    case qy => exact absurd rfl h2
    case qrx =>
      have h := hEr .qrx
      change E .qrx * eU R 7 = _ at h
      simp [h]
    case qry =>
      have h := hEr .qry
      change E .qry * eU R 7 = _ at h
      simp [h]
    case a k => simpa [E, hF, sub_eq_zero] using psPiE3_a L hπ k
    case b k => simpa [E, hF, sub_eq_zero] using psPiE3_b L hπ k
    case c k => simpa [E, hF, sub_eq_zero] using psPiE3_c L hπ k
    case qr => simpa [E, hF, sub_eq_zero] using psPiE3_qr L hπ
  · cases i <;> first | exact absurd (.inl rfl) hg | exact absurd (.inr rfl) hg | rfl
  · rcases hg with rfl | rfl
    · refine ⟨ps3Equiv .qry, by simp, ⟨-eU R 7, ?_⟩, fun g h3 h4 ↦ ?_⟩
      · rw [ps3_tail_x _ _ (by decide) (by decide), ite_eq_left rfl, neg_mul_neg]; exact (USpec.eU 7).left
      · obtain ⟨i, rfl⟩ := ps3Equiv.surjective g
        simp only [Equiv.symm_apply_apply] at h3
        rcases h3 with rfl | rfl
        · exact absurd rfl h4
        · rw [ps3_tail_y _ _ (by decide) (by decide)]; rfl
    · refine ⟨ps3Equiv .qrx, by simp, ⟨eU R 7, ?_⟩, fun g h3 h4 ↦ ?_⟩
      · rw [ps3_tail_y _ _ (by decide) (by decide), ite_eq_left rfl]; exact (USpec.eU 7).left
      · obtain ⟨i, rfl⟩ := ps3Equiv.surjective g
        simp only [Equiv.symm_apply_apply] at h3
        rcases h3 with rfl | rfl
        · rw [ps3_tail_x _ _ (by decide) (by decide)]; rfl
        · exact absurd rfl h4

/-! ### The vertex `2` -/

lemma psPiE2_a (k : Fin 2) : (psPiE L hπ 2).φ () (ps2Equiv (.a k)) = psPi2Val R Q.W.D (psCmp L) (.a k) := by
  change _ = p1U R (xR R * aa R k.castSucc)
  fin_cases k
  · refine (psRow_at _ 4 _ _ pi2_4).trans ?_
    row_tac L
    exact (p1u_mul _ _).symm
  · refine (psRow_at _ 5 _ _ pi2_5).trans ?_
    row_tac L
    exact (p1u_mul _ _).symm

lemma psPiE2_b (k : Fin 2) : (psPiE L hπ 2).φ () (ps2Equiv (.b k)) = psPi2Val R Q.W.D (psCmp L) (.b k) := by
  change _ = p1U R (xR R * ab R k.castSucc)
  fin_cases k
  · refine (psRow_at _ 6 _ _ pi2_6).trans ?_
    row_tac L
    exact (p1u_mul _ _).symm
  · refine (psRow_at _ 7 _ _ pi2_7).trans ?_
    row_tac L
    exact (p1u_mul _ _).symm

lemma psPiE2_c (k : Fin 3) : (psPiE L hπ 2).φ () (ps2Equiv (.c k)) = psPi2Val R Q.W.D (psCmp L) (.c k) := by
  change _ = p1U R (xR R * ac R k.castSucc)
  fin_cases k
  · refine (psRow_at _ 8 _ _ pi2_8).trans ?_
    row_tac L
    exact (p1u_mul _ _).symm
  · refine (psRow_at _ 9 _ _ pi2_9).trans ?_
    row_tac L
    exact (p1u_mul _ _).symm
  · refine (psRow_at _ 10 _ _ pi2_10).trans ?_
    row_tac L
    exact (p1u_mul _ _).symm

lemma psPiE2_qr0 : (psPiE L hπ 2).φ () (ps2Equiv (.qr 0)) = psPi2Val R Q.W.D (psCmp L) (.qr 0) := by
  refine (psRow_at _ 14 _ _ pi2_14).trans ?_
  row_tac L
  change _ = -p1U R (psPi2Raw R .qx) - p1U R (xR R * aa R 0 * at_ R) * lrow ρ 1721 .q1r +
      p1U R (xR R * ac R 0 * at_ R) * lrow ρ 1783 .q1r
  simp only [psPi2Raw, p1u_mul, p1u_add, p1u_sub, mul_assoc]
  abel

lemma psPiE2_qr1 : (psPiE L hπ 2).φ () (ps2Equiv (.qr 1)) = psPi2Val R Q.W.D (psCmp L) (.qr 1) := by
  refine (psRow_at _ 15 _ _ pi2_15).trans ?_
  row_tac L
  change _ = -p1U R (psPi2Raw R .qy) - p1U R (xR R * ab R 1 * at_ R) * (-lrow ρ 1893 .q1r)
  simp only [psPi2Raw, p1u_mul, p1u_add, p1u_sub, mul_assoc, mul_neg]
  abel

lemma psPiE2_tail : (psPiE L hπ 2).φ () (ps2Equiv (.qrx 0)) + (psPiE L hπ 2).φ () (ps2Equiv (.qry 1)) =
    psPi2Val R Q.W.D (psCmp L) (.qry 1) := by
  refine (congrArg₂ (· + ·) (psRow_at _ 14 _ _ pi2_14) (psRow_at _ 15 _ _ pi2_15)).trans ?_
  row_tac L
  change _ = p1U R (pA R .rel2S rfl) - p1U R (xR R * aa R 0 * at_ R) * lrow ρ 1721 .q1x -
      p1U R (xR R * ab R 1 * at_ R) * (-lrow ρ 1893 .q1y) + p1U R (xR R * ac R 0 * at_ R) * lrow ρ 1783 .q1x
  simp only [p1u_mul, mul_assoc, mul_neg]
  abel

omit L in
lemma ps2_sum_tail (f : PS2Idx → (uAlg R).A) (h : ∀ i, (∀ j, i ≠ .q j) → f i = 0) : ∑ i, f i = f (.q 0) + f (.q 1) + f (.q 2) := by
  change (ps2All.map f).sum = _
  simp [ps2All, h, add_assoc]

/-- The entries of the differential from the cells `q`. -/
def ps2Tail (j : Fin 3) (l : PS2Idx) : ℤ :=
  match j, l with
  | 0, .qry 0 => -1
  | 1, .qrx 0 => 1
  | 1, .qry 1 => -1
  | 2, .qrx 1 => 1
  | _, _ => 0

omit L in
lemma ps2_tail (D : PredData R) (j : Fin 3) (l : PS2Idx) (hl : ∀ j, l ≠ .q j) :
    (psVertSub R D 2).δ (ps2Equiv (.q j)) (ps2Equiv l) = ps2Tail j l • eU R 7 := by
  cases l with
  | q k => exact absurd rfl (hl k)
  | a k | b k | c k | qr k | qrx k | qry k =>
    fin_cases j <;> fin_cases k
    all_goals
      dsimp only [psVertSub, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, ps2Tail, succVal_zero, succVal_neg, succVal_of_sMat succHom_xQ, succVal_of_sMat succHom_yQ, val_sSingle,
        p1u_zero]

/-- The homotopy between the two projections at the vertex `2`. -/
def psH2 (E : PS2Idx → (uAlg R).A) : PS2Idx → (uAlg R).A
  | .q 0 => E (.qry 0)
  | .q 1 => -E (.qrx 0)
  | .q 2 => -E (.qrx 1)
  | _ => 0

theorem psPiE2_acyclic : IsAcyclic (cone (psPiE L hπ 2)) := by
  let F := psPi2 R Q.W.D (psCmp L)
  let G := psPiE L hπ 2
  let E : PS2Idx → (uAlg R).A := fun i ↦ G.φ () (ps2Equiv i) - F.φ () (ps2Equiv i)
  have hF : ∀ i, F.φ () (ps2Equiv i) = psPi2Val R Q.W.D (psCmp L) i := fun i ↦
    congrArg (psPi2Val R Q.W.D (psCmp L)) (ps2Equiv.symm_apply_apply i)
  have hEm : ∀ i, E i ∈ (uAlg R).grading ((psVertSub R Q.W.D 2).deg (ps2Equiv i)) := fun i ↦ by
    have h := Submodule.sub_mem _ (G.mem () (ps2Equiv i)) (F.mem () (ps2Equiv i))
    rwa [show (idemUData R 2).deg () = 0 from rfl, sub_zero] at h
  have hEl : ∀ i, (idemUData R 2).f () * E i = E i := fun i ↦ by simp only [E, mul_sub, G.left, F.left]
  have hEr : ∀ i, E i * (psVertSub R Q.W.D 2).f (ps2Equiv i) = E i := fun i ↦ by simp only [E, sub_mul, G.right, F.right]
  refine isAcyclic_cone_of_tails (fun _ _ ↦ rfl) rfl F G (fun g ↦ ∃ j, ps2Equiv.symm g = .q j)
    (fun g ↦ psH2 E (ps2Equiv.symm g)) (fun g ↦ ?_) (fun g ↦ ?_) (fun g ↦ ?_) (fun g hg ↦ ?_) (fun g hg ↦ ?_) (fun g hg ↦ ?_)
    (psPi2_acyclic R Q.W.D (psCmp L))
  all_goals obtain ⟨i, rfl⟩ := ps2Equiv.surjective g
  all_goals simp only [Equiv.symm_apply_apply] at *
  · cases i
    case q j =>
      fin_cases j
      · exact hEm (.qry 0)
      · exact Submodule.neg_mem _ (hEm (.qrx 0))
      · exact Submodule.neg_mem _ (hEm (.qrx 1))
    all_goals exact Submodule.zero_mem _
  · cases i
    case q j =>
      fin_cases j
      · exact hEl (.qry 0)
      · exact (mul_neg _ _).trans (congrArg _ (hEl (.qrx 0)))
      · exact (mul_neg _ _).trans (congrArg _ (hEl (.qrx 1)))
    all_goals exact mul_zero _
  · cases i
    case q j =>
      fin_cases j
      · exact hEr (.qry 0)
      · exact (neg_mul _ _).trans (congrArg _ (hEr (.qrx 0)))
      · exact (neg_mul _ _).trans (congrArg _ (hEr (.qrx 1)))
    all_goals exact zero_mul _
  · have hl : ∀ j, i ≠ .q j := fun j h ↦ hg ⟨j, h⟩
    rw [← Equiv.sum_comp ps2Equiv]
    simp only [Equiv.symm_apply_apply]
    rw [ps2_sum_tail _ (fun i h3 ↦ by cases i <;> first | exact absurd rfl (h3 _) | exact zero_mul _),
      ps2_tail _ _ _ hl, ps2_tail _ _ _ hl, ps2_tail _ _ _ hl]
    change E i = -(E (.qry 0) * _ + -E (.qrx 0) * _ + -E (.qrx 1) * _)
    have hx : ∀ k, E (.qrx k) * eU R 7 = E (.qrx k) := fun k ↦ hEr (.qrx k)
    have hy : ∀ k, E (.qry k) * eU R 7 = E (.qry k) := fun k ↦ hEr (.qry k)
    cases i
    case q j => exact absurd rfl (hl j)
    case qrx k => fin_cases k <;> simp [ps2Tail, hx]
    case qry k =>
      fin_cases k
      · simp [ps2Tail, hy]
      · have h5 : E (.qry 1) = -E (.qrx 0) := by
          have h := psPiE2_tail L hπ
          simp only [E, hF]
          rw [← h, show psPi2Val R Q.W.D (psCmp L) (.qrx 0) = 0 from rfl]
          change _ - (_ + _) = -(_ - 0)
          abel
        simp [ps2Tail, hx, h5]
    case a k => simpa [E, hF, sub_eq_zero, ps2Tail] using psPiE2_a L hπ k
    case b k => simpa [E, hF, sub_eq_zero, ps2Tail] using psPiE2_b L hπ k
    case c k => simpa [E, hF, sub_eq_zero, ps2Tail] using psPiE2_c L hπ k
    case qr k =>
      fin_cases k
      · simpa [E, hF, sub_eq_zero, ps2Tail] using psPiE2_qr0 L hπ
      · simpa [E, hF, sub_eq_zero, ps2Tail] using psPiE2_qr1 L hπ
  · cases i <;> first | exact absurd ⟨_, rfl⟩ hg | rfl
  · obtain ⟨j, rfl⟩ := hg
    have key : ∀ (b : PS2Idx) (c : ℤ), (∀ k, b ≠ .q k) → c * c = 1 → ps2Tail j b = c → (∀ k, k ≠ j → ps2Tail k b = 0) →
        ∃ b' : { g : PSIdx // g.vert = 2 }, (¬ ∃ j, ps2Equiv.symm b' = .q j) ∧
          (∃ u, (psVertSub R Q.W.D 2).δ (ps2Equiv (.q j)) b' * u = (psVertSub R Q.W.D 2).f (ps2Equiv (.q j))) ∧
          ∀ g, (∃ j, ps2Equiv.symm g = .q j) → g ≠ ps2Equiv (.q j) → (psVertSub R Q.W.D 2).δ g b' = 0 := fun b c hb hc hj hk ↦ by
      refine ⟨ps2Equiv b, fun ⟨k, h⟩ ↦ hb k ((ps2Equiv.symm_apply_apply b).symm.trans h), ⟨c • eU R 7, ?_⟩, fun g ⟨k, h⟩ h4 ↦ ?_⟩
      · rw [ps2_tail _ _ _ hb, hj, smul_mul_smul_comm, hc, one_zsmul]
        exact (USpec.eU 7).left
      · obtain rfl : g = ps2Equiv (.q k) := (ps2Equiv.symm_apply_eq.mp h)
        rw [ps2_tail _ _ _ hb, hk k (fun h5 ↦ h4 (by rw [h5])), zero_smul]
    fin_cases j
    · exact key (.qry 0) (-1) (by simp) rfl rfl (by decide)
    · exact key (.qrx 0) 1 (by simp) rfl rfl (by decide)
    · exact key (.qrx 1) 1 (by simp) rfl rfl (by decide)

end IntegralARC.ProjectiveLine
