/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredModel
public import IntegralARC.ProjectiveLine.PredDiv

/-! # Predecessor 2-cell division homotopies, `h̃`, `rel4̃`, and compatibility (Prop. 3.9, Step 4)

Over `vAlg R := p1LocV R true`:
1. Coherence 2-cells `tHom2` (`d tHom2 = tHomR * t - t * tHomL`) and `gHom2`, the `PQWitness`
   structure for nullhomotopies of `P|_p → Q|_q` 2-cocycles (`PQNullAt R sP sQ 0 0 0`), and full
   2-cell cancellation lemmas `cone3_cancel_full`, `cone3_cancel_modQ_full`,
   `cone3_cancel_modQ_T_full`, `fork3_cancel_PQ_full`, `fork3_cancel_PQ_T_full`,
   `fork3_cancel_PQ_G_full`.
2. Compatible predecessor division data `PredHData R D` (2-cell witnesses for `qp|_0` and `qp|_∞`)
   and `PredRel4Data R D` (2-cell witnesses for `rel4|_0` and `rel4|_∞`), together with existence
   `exists_predHRData R` refining `PredData R`.
3. Explicit `predH1`, `predH0` (2-entry!) in `PMat R D`, their grading memberships, and exact
   `pD` equations (`pD predH1 = 0`, `pD predH0 = predYP * predH1 * predXR - predXP * predH1 * predYR`,
   and identification of `p̃₀, p̃₁, sp̃₀, sp̃₁` with `predPa0/1, predPb0/1, predSpa0..2, predSpb0..2`,
   while `rel1 = 0, rel1S = 0` hold strictly).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

/-! ## Section 1: Coherence 2-cells `tHom2`, `gHom2` and `PQWitness` cancellation -/

section TwoCells

variable (R : Type) [CommRing R]

private lemma np0'' : ((Int.negOnePow 0 : ℤˣ) : ℤ) = 1 := by decide
private lemma np1'' : ((Int.negOnePow 1 : ℤˣ) : ℤ) = -1 := by decide
private lemma npm1'' : ((Int.negOnePow (-1) : ℤˣ) : ℤ) = -1 := by decide
private lemma npm2'' : ((Int.negOnePow (-2) : ℤˣ) : ℤ) = 1 := by decide

/-- Coherence 2-cell for `t` invertibility (`h 0 1` in `p1TestTInv`): `d tHom2 = tHomR * t - t * tHomL`. -/
def tHom2 : (vAlg R).A := hVCast R (.inl 0) (s := 2) rfl 0 1

lemma tHom2_spec : VSpec R 4 5 (-2) (tHom2 R) :=
  hV_spec R (.inl 0) (Fin.cast rfl (0 : Fin 2)) (Fin.cast rfl (1 : Fin 2))

lemma tHom2_d : (vAlg R).d (tHom2 R) = tHomR R * p1V R (at_ R) - p1V R (at_ R) * tHomL R := by
  have h := hV_d_cast R (.inl 0) (s := 2) rfl ![4, 5] ![0, -1]
    (fun j i ↦ match j.1, i.1 with | 0, 1 => p1V R (at_ R) | _, _ => 0)
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R) 0 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
  change (vAlg R).d (tHom2 R) = _ at h
  rw [h]; unfold tHomR tHomL
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [h01, ↓reduceIte, Matrix.cons_val_zero, Fin.val_zero, Fin.val_one,
    zero_mul, mul_zero, add_zero, zero_add, np0'', one_zsmul, neg_mul]
  abel

/-- Coherence 2-cell for `g` invertibility: `d gHom2 = gHomR * g - g * gHomL`. -/
def gHom2 : (vAlg R).A :=
  tHom2 R - tHomR R * p1V R (aEta R) - p1V R (aEta R) * tHomL R -
    p1V R (aEta R) * tInv R * p1V R (aEta R)

lemma gHom2_spec : VSpec R 4 5 (-2) (gHom2 R) :=
  (((tHom2_spec R).sub ((tHomR_spec R).mul (VSpec.ofHS (hs_aEta R)))).sub
    ((VSpec.ofHS (hs_aEta R)).mul (tHomL_spec R))).sub
    ((((VSpec.ofHS (hs_aEta R)).mul (tInv_spec R)).mul (VSpec.ofHS (hs_aEta R))).cast_deg (by ring))

lemma gHom2_d : (vAlg R).d (gHom2 R) = gHomR R * p1V R (ag R) - p1V R (ag R) * gHomL R := by
  have heta : VSpec R 4 5 (-1) (p1V R (aEta R)) := VSpec.ofHS (hs_aEta R)
  have heti : VSpec R 4 4 (-1) (p1V R (aEta R) * tInv R) :=
    (heta.mul (tInv_spec R)).cast_deg (by ring)
  unfold gHom2 gHomR gHomL
  simp only [vd_sub]
  rw [tHom2_d, vd_mul_m1 R (tHomR_spec R).mem, t_mul_tInv, p1V_d_eta,
    vd_mul_m1 R heta.mem, p1V_d_eta, tInv_mul_t,
    vd_mul_m1 R heti.mem, vd_mul_rcl R heta.mem (tInv_d R), p1V_d_eta]
  simp only [sub_mul, mul_sub, add_mul, mul_add, heta.left, heta.right, mul_assoc]
  abel

/-- A 2-cell nullhomotopy `(k₁, k₀, w₁, w₀)` of a `P|_p → Q|_q` 2-cocycle `(b₁, b₀, c₁, c₀)`
satisfying `d b₁ = 0`, `d b₀ = sP * b₁`, `d c₁ = b₁ * sQ`, `d c₀ = b₀ * sQ - sP * c₁`. -/
structure PQWitness (sP sQ : (vAlg R).A) (b₁ b₀ c₁ c₀ : (vAlg R).A) : Type where
  k₁ : (vAlg R).A
  k₀ : (vAlg R).A
  w₁ : (vAlg R).A
  w₀ : (vAlg R).A
  k₁_spec : VSpec R 1 6 (-1) k₁
  k₀_spec : VSpec R 0 6 (-2) k₀
  w₁_spec : VSpec R 1 7 (-2) w₁
  w₀_spec : VSpec R 0 7 (-3) w₀
  dk₁ : (vAlg R).d k₁ = b₁
  dk₀ : (vAlg R).d k₀ = b₀ - sP * k₁
  dw₁ : (vAlg R).d w₁ = c₁ - k₁ * sQ
  dw₀ : (vAlg R).d w₀ = c₀ - k₀ * sQ + sP * w₁

variable {R}

def PQWitness.congr {sP sQ b₁ b₀ c₁ c₀ b₁' b₀' c₁' c₀' : (vAlg R).A}
    (h : PQWitness R sP sQ b₁ b₀ c₁ c₀)
    (hb₁ : b₁ = b₁') (hb₀ : b₀ = b₀') (hc₁ : c₁ = c₁') (hc₀ : c₀ = c₀') :
    PQWitness R sP sQ b₁' b₀' c₁' c₀' where
  k₁ := h.k₁; k₀ := h.k₀; w₁ := h.w₁; w₀ := h.w₀
  k₁_spec := h.k₁_spec; k₀_spec := h.k₀_spec; w₁_spec := h.w₁_spec; w₀_spec := h.w₀_spec
  dk₁ := hb₁ ▸ h.dk₁; dk₀ := hb₀ ▸ h.dk₀; dw₁ := hc₁ ▸ h.dw₁; dw₀ := hc₀ ▸ h.dw₀

def PQWitness.add {sP sQ b₁ b₀ c₁ c₀ b₁' b₀' c₁' c₀' : (vAlg R).A}
    (h : PQWitness R sP sQ b₁ b₀ c₁ c₀) (h' : PQWitness R sP sQ b₁' b₀' c₁' c₀') :
    PQWitness R sP sQ (b₁ + b₁') (b₀ + b₀') (c₁ + c₁') (c₀ + c₀') where
  k₁ := h.k₁ + h'.k₁; k₀ := h.k₀ + h'.k₀; w₁ := h.w₁ + h'.w₁; w₀ := h.w₀ + h'.w₀
  k₁_spec := h.k₁_spec.add h'.k₁_spec; k₀_spec := h.k₀_spec.add h'.k₀_spec
  w₁_spec := h.w₁_spec.add h'.w₁_spec; w₀_spec := h.w₀_spec.add h'.w₀_spec
  dk₁ := by rw [vd_add, h.dk₁, h'.dk₁]
  dk₀ := by rw [vd_add, h.dk₀, h'.dk₀, mul_add]; abel
  dw₁ := by rw [vd_add, h.dw₁, h'.dw₁, add_mul]; abel
  dw₀ := by rw [vd_add, h.dw₀, h'.dw₀, add_mul, mul_add]; abel

/-- Full `cone3_cancel` returning also the 2-cell homotopies `(z₁, z₀)`. -/
theorem cone3_cancel_full {k : Fin 10 ⊕ Fin 2} {sP f₁ f₀ : pathAlgebra R (P1V true)}
    (hk : IsCone3Test R k sP f₁ f₀) {r : Fin 8} {m : ℤ} {a c₁ c₀ : (vAlg R).A}
    (ha : VSpec R 4 r m a) (hc₁ : VSpec R 1 r (m - 1) c₁) (hc₀ : VSpec R 0 r (m - 2) c₀)
    (hda : (vAlg R).d a = 0) (hdc₁ : (vAlg R).d c₁ = p1V R f₁ * a)
    (hdc₀ : (vAlg R).d c₀ = p1V R f₀ * a - p1V R sP * c₁) :
    ∃ (w z₁ z₀ : (vAlg R).A),
      VSpec R 4 r (m - 1) w ∧ VSpec R 1 r (m - 2) z₁ ∧ VSpec R 0 r (m - 3) z₀ ∧
      (vAlg R).d w = a ∧
      (vAlg R).d z₁ = c₁ - p1V R f₁ * w ∧
      (vAlg R).d z₀ = c₀ + p1V R f₀ * w + p1V R sP * z₁ := by
  let x : Fin 3 → (vAlg R).A := fun i ↦ match i.1 with | 0 => c₀ | 1 => -c₁ | _ => a
  obtain ⟨y, hy, hdy⟩ := p1V_col_contract R k hk.size ![0, 1, 4] ![1, 0, -1]
    (fun j i ↦ match j.1, i.1 with | 0, 1 => p1V R sP | 1, 2 => p1V R f₁ | 0, 2 => p1V R f₀ | _, _ => 0)
    hk.v hk.deg hk.δ (r := r) (q := m - 1) x
    (fun b ↦ by
      fin_cases b
      · exact hc₀.cast_deg (by dsimp; ring)
      · exact hc₁.neg.cast_deg (by dsimp; ring)
      · exact ha.cast_deg (by dsimp; ring))
    (fun b ↦ by
      fin_cases b
      · rw [Fin.sum_univ_three]
        change 0 * c₀ + p1V R sP * (-c₁) + p1V R f₀ * a + ((1 : ℤ).negOnePow : ℤ) • (vAlg R).d c₀ = 0
        rw [zero_mul, zero_add, hdc₀, np1'' , neg_one_zsmul, mul_neg]; abel
      · rw [Fin.sum_univ_three]
        change 0 * c₀ + 0 * (-c₁) + p1V R f₁ * a + ((0 : ℤ).negOnePow : ℤ) • (vAlg R).d (-c₁) = 0
        rw [zero_mul, zero_add, zero_mul, zero_add, vd_neg, hdc₁, np0'', one_zsmul]; abel
      · rw [Fin.sum_univ_three]
        change 0 * c₀ + 0 * (-c₁) + 0 * a + ((-1 : ℤ).negOnePow : ℤ) • (vAlg R).d a = 0
        rw [zero_mul, zero_add, zero_mul, zero_add, zero_mul, zero_add, hda, smul_zero])
  have h0 := hdy 0; have h1 := hdy 1; have h2 := hdy 2
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, x,
    zero_mul, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg,
    Units.val_neg, Units.val_one, one_zsmul, neg_one_zsmul] at h0 h1 h2
  refine ⟨-y 2, -y 1, -y 0,
    (hy 2).neg.cast_deg (by dsimp; ring), (hy 1).neg.cast_deg (by dsimp; ring),
    (hy 0).neg.cast_deg (by dsimp; ring),
    by rw [vd_neg]; exact h2,
    by rw [vd_neg, mul_neg, sub_neg_eq_add]
       have h1' : (vAlg R).d (y 1) = -c₁ - p1V R f₁ * y 2 := by rw [← h1]; abel
       rw [h1']; abel,
    by rw [vd_neg, mul_neg, mul_neg]
       have h0' : (vAlg R).d (y 0) = p1V R sP * y 1 + p1V R f₀ * y 2 - c₀ := by rw [← h0]; abel
       rw [h0']; abel⟩

/-- Full `cone3_cancel_modQ` returning a `QNullAt` together with its `PQWitness` comparison. -/
theorem cone3_cancel_modQ_full {k : Fin 10 ⊕ Fin 2} {sP f₁ f₀ : pathAlgebra R (P1V true)}
    (hk : IsCone3Test R k sP f₁ f₀) {sQ a : (vAlg R).A} (hsQ : VClosed0 R 6 7 sQ)
    (ha : VSpec R 4 7 0 a) (hda : (vAlg R).d a = 0)
    (h : PQNullAt R (p1V R sP) sQ 0 (p1V R f₁ * a) (p1V R f₀ * a)) :
    Nonempty (Σ' q : QNullAt R 4 sQ 0 a,
      PQWitness R (p1V R sP) sQ
        (h.b₁ + p1V R f₁ * q.h₆) (h.b₀ + p1V R f₀ * q.h₆)
        (h.c₁ - p1V R f₁ * q.h₇) (h.c₀ + p1V R f₀ * q.h₇)) := by
  obtain ⟨z₂, z₁, z₀, hz₂, hz₁, hz₀, hdz₂, hb₁, hb₀⟩ :=
    cone3_factor hk h.b₁_spec h.b₀_spec h.db₁ h.db₀
  obtain ⟨w, w₁, w₀, hw, hw₁, hw₀, hdw, hdw₁, hdw₀⟩ := cone3_cancel_full hk
    (a := a + z₂ * sQ) (c₁ := h.c₁ - z₁ * sQ) (c₀ := h.c₀ - z₀ * sQ)
    (ha.add ((hz₂.mul hsQ.spec).cast_deg (by ring)))
    (h.c₁_spec.sub ((hz₁.mul hsQ.spec).cast_deg (by ring)))
    (h.c₀_spec.sub ((hz₀.mul hsQ.spec).cast_deg (by ring)))
    (by rw [vd_add, hda, vd_mul_rcl R hz₂.mem hsQ.closed, hdz₂, zero_mul, add_zero])
    (by rw [vd_sub, h.dc₁, vd_mul_rcl R hz₁.mem hsQ.closed, hb₁, mul_add, add_mul, mul_assoc]; abel)
    (by rw [vd_sub, h.dc₀, vd_mul_rcl R hz₀.mem hsQ.closed, hb₀, mul_add, add_mul, add_mul,
          mul_sub, mul_assoc, mul_assoc]; abel)
  let q : QNullAt R 4 sQ 0 a :=
    ⟨-z₂, w, hz₂.neg, hw, by rw [vd_neg, hdz₂, neg_zero], by rw [hdw, neg_mul, sub_neg_eq_add]⟩
  refine ⟨⟨q, ⟨z₁, z₀, w₁, w₀, hz₁, hz₀, hw₁, hw₀, ?_, ?_, ?_, ?_⟩⟩⟩
  · change (vAlg R).d z₁ = h.b₁ + p1V R f₁ * (-z₂); rw [hb₁, mul_neg]; abel
  · change (vAlg R).d z₀ = h.b₀ + p1V R f₀ * (-z₂) - p1V R sP * z₁; rw [hb₀, mul_neg]; abel
  · change (vAlg R).d w₁ = h.c₁ - p1V R f₁ * w - z₁ * sQ; rw [hdw₁]; abel
  · change (vAlg R).d w₀ = h.c₀ + p1V R f₀ * w - z₀ * sQ + p1V R sP * w₁; rw [hdw₀]; abel

/-- Full `cone3_cancel_modQ` followed by left `t`-cancellation via `tHomR` and `tHom2`. -/
theorem cone3_cancel_modQ_T_full {k : Fin 10 ⊕ Fin 2} {sP f₁ f₀ : pathAlgebra R (P1V true)}
    (hk : IsCone3Test R k sP f₁ f₀) {sQ x : (vAlg R).A}
    (hf₁ : VClosed0 R 1 4 (p1V R f₁)) (hf₀ : VSpec R 0 4 (-1) (p1V R f₀))
    (hdf₀ : (vAlg R).d (p1V R f₀) = p1V R sP * p1V R f₁)
    (hsQ : VClosed0 R 6 7 sQ) (hx : VSpec R 5 7 0 x) (hdx : (vAlg R).d x = 0)
    (h : PQNullAt R (p1V R sP) sQ 0
      (p1V R f₁ * (p1V R (at_ R) * x)) (p1V R f₀ * (p1V R (at_ R) * x))) :
    Nonempty (Σ' q : QNullAt R 5 sQ 0 x,
      PQWitness R (p1V R sP) sQ
        (h.b₁ + p1V R f₁ * (p1V R (at_ R) * q.h₆))
        (h.b₀ + p1V R f₀ * (p1V R (at_ R) * q.h₆))
        (h.c₁ - p1V R f₁ * (p1V R (at_ R) * q.h₇))
        (h.c₀ + p1V R f₀ * (p1V R (at_ R) * q.h₇))) := by
  have ht : VClosed0 R 4 5 (p1V R (at_ R)) := VClosed0.ofC0 (c0_t (withPin := true) R)
  obtain ⟨⟨q4, W⟩⟩ := cone3_cancel_modQ_full hk hsQ (ht.spec.mul hx)
    (vd_mul_cl R ht.spec.mem ht.closed hdx) h
  let q : QNullAt R 5 sQ 0 x := q4.cancelT hx hdx
  -- `δq6 := tHomR * q4.h₆` has `d(δq6) = t * q.h₆ - q4.h₆`
  -- `δq7 := tHomR * q4.h₇ + tHom2 * x` has `d(δq7) = t * q.h₇ - q4.h₇ + δq6 * sQ`
  let dq6 : (vAlg R).A := tHomR R * q4.h₆
  let dq7 : (vAlg R).A := tHomR R * q4.h₇ + tHom2 R * x
  have hdq6_s : VSpec R 4 6 (-1) dq6 := ((tHomR_spec R).mul q4.h₆_spec).cast_deg (by ring)
  have hdq7_s : VSpec R 4 7 (-2) dq7 :=
    ((tHomR_spec R).mul q4.h₇_spec).add (((tHom2_spec R).mul hx).cast_deg (by ring))
  have hdq6 : (vAlg R).d dq6 = p1V R (at_ R) * q.h₆ - q4.h₆ := by
    dsimp only [dq6, q, QNullAt.cancelT]
    rw [vd_mul_rcl R (tHomR_spec R).mem q4.dh₆, t_mul_tInv, sub_mul, q4.h₆_spec.left, mul_assoc]
  have hdq7 : (vAlg R).d dq7 = p1V R (at_ R) * q.h₇ - q4.h₇ + dq6 * sQ := by
    dsimp only [dq7, dq6, q, QNullAt.cancelT]
    rw [vd_add, vd_mul_m1 R (tHomR_spec R).mem, t_mul_tInv, q4.dh₇,
      vd_mul_rcl R (tHom2_spec R).mem hdx, tHom2_d]
    simp only [sub_mul, mul_sub, q4.h₇_spec.left, mul_assoc]; abel
  refine ⟨⟨q, ⟨W.k₁ + p1V R f₁ * dq6, W.k₀ - p1V R f₀ * dq6,
    W.w₁ - p1V R f₁ * dq7, W.w₀ - p1V R f₀ * dq7,
    W.k₁_spec.add ((hf₁.spec.mul hdq6_s).cast_deg (by ring)),
    W.k₀_spec.sub ((hf₀.mul hdq6_s).cast_deg (by ring)),
    W.w₁_spec.sub ((hf₁.spec.mul hdq7_s).cast_deg (by ring)),
    W.w₀_spec.sub ((hf₀.mul hdq7_s).cast_deg (by ring)), ?_, ?_, ?_, ?_⟩⟩⟩
  · rw [vd_add, W.dk₁, vd_mul0_cl R hf₁.spec.mem hf₁.closed, hdq6, mul_sub]; abel
  · rw [vd_sub, W.dk₀, vd_mul_m1 R hf₀.mem, hdf₀, hdq6, mul_add, mul_sub, mul_assoc]; abel
  · rw [vd_sub, W.dw₁, vd_mul0_cl R hf₁.spec.mem hf₁.closed, hdq7]
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel
  · rw [vd_sub, W.dw₀, vd_mul_m1 R hf₀.mem, hdf₀, hdq7]
    simp only [mul_add, mul_sub, sub_mul, add_mul, mul_assoc]; abel

/-- Full `fork3_cancel_PQ` returning `(pH, pQ, w₁, w₀)` with exact 2-cell equations. -/
theorem fork3_cancel_PQ_full {k : Fin 10 ⊕ Fin 2} {fQ sQ : pathAlgebra R (P1V true)}
    (hk : IsFork3Test R k fQ sQ) {sP a₁ a₀ : (vAlg R).A} (hsP : VClosed0 R 0 1 sP)
    (ha₁ : VSpec R 1 5 0 a₁) (ha₀ : VSpec R 0 5 (-1) a₀)
    (hda₁ : (vAlg R).d a₁ = 0) (hda₀ : (vAlg R).d a₀ = sP * a₁)
    (h : PQNullAt R sP (p1V R sQ) 0 (a₁ * p1V R fQ) (a₀ * p1V R fQ)) :
    Nonempty (Σ' pH : PNullAt R 5 sP 0 a₁ a₀,
      PQWitness R sP (p1V R sQ) h.b₁ h.b₀
        (h.c₁ - pH.h₁ * p1V R fQ) (h.c₀ - pH.h₀ * p1V R fQ)) := by
  obtain ⟨u₁, v₁, w₁, hu₁, hv₁, hw₁, hdu₁, hdv₁, hc₁⟩ :=
    fork3_cancel_row hk ha₁ h.b₁_spec h.c₁_spec hda₁ h.db₁ h.dc₁
  obtain ⟨u₀, v₀, w₀, hu₀, hv₀, hw₀, hdu₀, hdv₀, hc₀⟩ :=
    fork3_cancel_row hk (q := -1)
      (ha₀.sub ((hsP.spec.mul hu₁).cast_deg (by ring)))
      (h.b₀_spec.sub ((hsP.spec.mul hv₁).cast_deg (by ring)))
      ((h.c₀_spec.add ((hsP.spec.mul hw₁).cast_deg (by ring))).cast_deg (by ring))
      (by rw [vd_sub, hda₀, vd_mul0_cl R hsP.spec.mem hsP.closed, hdu₁, sub_self])
      (by rw [vd_sub, h.db₀, vd_mul0_cl R hsP.spec.mem hsP.closed, hdv₁, sub_self])
      (by rw [vd_add, h.dc₀, vd_mul0_cl R hsP.spec.mem hsP.closed, hc₁,
            sub_mul, sub_mul, mul_add, mul_add, mul_assoc, mul_assoc]; abel)
  refine ⟨⟨⟨u₁, u₀, hu₁, hu₀.cast_deg (by ring), hdu₁, hdu₀⟩,
    ⟨v₁, v₀, w₁, w₀, hv₁, hv₀.cast_deg (by ring), hw₁, hw₀.cast_deg (by ring),
      hdv₁, hdv₀, by change (vAlg R).d w₁ = _; have : h.c₁ = _ := hc₁; rw [this]; abel,
      by change (vAlg R).d w₀ = _; have : h.c₀ + sP * w₁ = _ := hc₀;
         have h' : (vAlg R).d w₀ = (h.c₀ + sP * w₁) - u₀ * p1V R fQ - v₀ * p1V R sQ := by rw [this]; abel
         rw [h']; abel⟩⟩⟩

/-- Generic right-inverse cancellation `PNullAt` lifting a `fork3_cancel_PQ_full` witness. -/
theorem fork3_cancel_PQ_right_full {sP fQ sQ x₁ x₀ z inv hom hom2 b₁ b₀ c₁ c₀ : (vAlg R).A}
    {r : Fin 8} (hz : VClosed0 R r 5 z) (hfQ : VClosed0 R 5 7 fQ)
    (hx₁ : VSpec R 1 r 0 x₁) (hx₀ : VSpec R 0 r (-1) x₀)
    (hdx₁ : (vAlg R).d x₁ = 0) (hdx₀ : (vAlg R).d x₀ = sP * x₁)
    (hinv : VClosed0 R 5 r inv)
    (hhomL : VSpec R 5 5 (-1) hom) (hdhomL : (vAlg R).d hom = inv * z - eV R 5)
    {homR : (vAlg R).A} (hhomR : VSpec R r r (-1) homR) (hdhomR : (vAlg R).d homR = z * inv - eV R r)
    (hhom2 : VSpec R r 5 (-2) hom2) (hdhom2 : (vAlg R).d hom2 = homR * z - z * hom)
    (p5 : PNullAt R 5 sP 0 (x₁ * z) (x₀ * z))
    (W : PQWitness R sP sQ b₁ b₀ (c₁ - p5.h₁ * fQ) (c₀ - p5.h₀ * fQ)) :
    let p : PNullAt R r sP 0 x₁ x₀ := p5.cancelRight hx₁ hx₀ hdx₁ hdx₀ hinv hhomR hdhomR
    Nonempty (PQWitness R sP sQ b₁ b₀ (c₁ - p.h₁ * (z * fQ)) (c₀ - p.h₀ * (z * fQ))) := by
  intro p
  let dp1 : (vAlg R).A := p5.h₁ * hom + x₁ * hom2
  let dp0 : (vAlg R).A := -(p5.h₀ * hom) + x₀ * hom2
  have hdp1_s : VSpec R 1 5 (-2) dp1 :=
    (p5.h₁_spec.mul hhomL).add ((hx₁.mul hhom2).cast_deg (by ring))
  have hdp0_s : VSpec R 0 5 (-3) dp0 :=
    (p5.h₀_spec.mul hhomL).neg.add ((hx₀.mul hhom2).cast_deg (by ring))
  have hdp1 : (vAlg R).d dp1 = p5.h₁ - p.h₁ * z := by
    dsimp only [dp1, p, PNullAt.cancelRight]
    rw [np0'', one_zsmul, vd_add, vd_mul_m1 R p5.h₁_spec.mem, p5.dh₁, hdhomL,
      vd_mul0_cl R hx₁.mem hdx₁, hdhom2]
    simp only [mul_sub, sub_mul, p5.h₁_spec.right, mul_assoc]; abel
  have hdp0 : (vAlg R).d dp0 = p5.h₀ - p.h₀ * z + sP * dp1 := by
    dsimp only [dp0, dp1, p, PNullAt.cancelRight]
    rw [np0'', one_zsmul, vd_add, vd_neg, vd_mul_m2 R p5.h₀_spec.mem, p5.dh₀, hdhomL,
      vd_mul_m1 R hx₀.mem, hdx₀, hdhom2]
    simp only [mul_sub, sub_mul, mul_add, add_mul, p5.h₀_spec.right, mul_assoc]; abel
  refine ⟨⟨W.k₁, W.k₀, W.w₁ + dp1 * fQ, W.w₀ + dp0 * fQ,
    W.k₁_spec, W.k₀_spec,
    W.w₁_spec.add ((hdp1_s.mul hfQ.spec).cast_deg (by ring)),
    W.w₀_spec.add ((hdp0_s.mul hfQ.spec).cast_deg (by ring)),
    W.dk₁, W.dk₀, ?_, ?_⟩⟩
  · rw [vd_add, W.dw₁, vd_mul_rcl R hdp1_s.mem hfQ.closed, hdp1, sub_mul, mul_assoc]; abel
  · rw [vd_add, W.dw₀, vd_mul_rcl R hdp0_s.mem hfQ.closed, hdp0]
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel

end TwoCells

/-! ## Section 2: `PredHData`, `PredRel4Data`, and existence `exists_predHRData` -/

section HRData

variable (R : Type) [CommRing R]

/-- Compatible 2-cell witnesses for `qp|_0` and `qp|_∞` (needed for `predH1, predH0`). -/
structure PredHData (D : PredData R) : Type where
  qp0 : PQWitness R (p1V R (yP R)) (p1V R (yQ R))
    ((qpZero_pq R).b₁ + p1V R (pa0 R) * (p1V R (at_ R) * D.zero.q0.h₆))
    ((qpZero_pq R).b₀ + p1V R (spa0 R) * (p1V R (at_ R) * D.zero.q0.h₆))
    ((qpZero_pq R).c₁ - D.zero.p1.h₁ * p1V R (at_ R * aq1 R 0 * xQ R) -
      p1V R (pa0 R) * (p1V R (at_ R) * D.zero.q0.h₇))
    ((qpZero_pq R).c₀ - D.zero.p1.h₀ * p1V R (at_ R * aq1 R 0 * xQ R) +
      p1V R (spa0 R) * (p1V R (at_ R) * D.zero.q0.h₇))
  qpInf : PQWitness R (p1V R (xP R)) (p1V R (xQ R))
    ((qpInf_pq R).b₁ + p1V R (pb1 R) * (p1V R (at_ R) * D.inf.q1.h₆))
    ((qpInf_pq R).b₀ + p1V R (spb2 R) * (p1V R (at_ R) * D.inf.q1.h₆))
    ((qpInf_pq R).c₁ - D.inf.p0.h₁ * p1V R (at_ R * aq0 R 2 * yQ R) -
      p1V R (pb1 R) * (p1V R (at_ R) * D.inf.q1.h₇))
    ((qpInf_pq R).c₀ - D.inf.p0.h₀ * p1V R (at_ R * aq0 R 2 * yQ R) +
      p1V R (spb2 R) * (p1V R (at_ R) * D.inf.q1.h₇))

/-- Compatible 2-cell witnesses for `rel4|_0` and `rel4|_∞` (needed for `predRel4*`). -/
structure PredRel4Data (D : PredData R) : Type where
  r40 : PQWitness R (p1V R (yP R)) (p1V R (yQ R))
    ((-(rel4Zero_pq R).b₁ - p1V R (aM R) * (p1V R (at_ R) * D.zero.q0.h₆)) +
      p1V R (pa0 R) * (p1V R (at_ R) * D.zero.v.h₆))
    ((-(rel4Zero_pq R).b₀ - p1V R (aMR R false) * (p1V R (at_ R) * D.zero.q0.h₆)) +
      p1V R (spa0 R) * (p1V R (at_ R) * D.zero.v.h₆))
    ((-(rel4Zero_pq R).c₁ + p1V R (aM R) * (p1V R (at_ R) * D.zero.q0.h₇) +
        D.zero.n.h₁ * p1V R (at_ R * aq1 R 0 * xQ R) +
        D.zero.p1.h₁ * p1V R (at_ R * aZ R 0 * xQ R)) -
      p1V R (pa0 R) * (p1V R (at_ R) * D.zero.v.h₇))
    ((-(rel4Zero_pq R).c₀ - p1V R (aMR R false) * (p1V R (at_ R) * D.zero.q0.h₇) +
        D.zero.n.h₀ * p1V R (at_ R * aq1 R 0 * xQ R) +
        D.zero.p1.h₀ * p1V R (at_ R * aZ R 0 * xQ R)) +
      p1V R (spa0 R) * (p1V R (at_ R) * D.zero.v.h₇))
  r4Inf : PQWitness R (p1V R (xP R)) (p1V R (xQ R))
    (((rel4Inf_pq R).b₁ + p1V R (aN R) * (p1V R (at_ R) * D.inf.q1.h₆)) +
      p1V R (pb1 R) * (p1V R (at_ R) * D.inf.z.h₆))
    (((rel4Inf_pq R).b₀ + p1V R (aNR R true) * (p1V R (at_ R) * D.inf.q1.h₆)) +
      p1V R (spb2 R) * (p1V R (at_ R) * D.inf.z.h₆))
    (((rel4Inf_pq R).c₁ - D.inf.m.h₁ * p1V R (at_ R * aq0 R 2 * yQ R) -
        p1V R (aN R) * (p1V R (at_ R) * D.inf.q1.h₇) +
        D.inf.p0.h₁ * p1V R (at_ R * aV R 3 * yQ R)) -
      p1V R (pb1 R) * (p1V R (at_ R) * D.inf.z.h₇))
    (((rel4Inf_pq R).c₀ - D.inf.m.h₀ * p1V R (at_ R * aq0 R 2 * yQ R) +
        p1V R (aNR R true) * (p1V R (at_ R) * D.inf.q1.h₇) +
        D.inf.p0.h₀ * p1V R (at_ R * aV R 3 * yQ R)) +
      p1V R (spb2 R) * (p1V R (at_ R) * D.inf.z.h₇))

set_option maxHeartbeats 800000 in
/-- Existence of compatible `(D, H, R4)` by updating `D.zero.q0, D.zero.v, D.inf.q1, D.inf.z`
from any `D₀ : PredData R` via `cone3_cancel_modQ_T_full`. -/
theorem exists_predHRData :
    Nonempty (Σ' D : PredData R, PredHData R D × PredRel4Data R D) := by
  obtain ⟨D₀⟩ := exists_predData R
  have ht := VClosed0.ofC0 (c0_t (withPin := true) R)
  have hyQ := VClosed0.ofC0 (c0_yQ (withPin := true) R)
  have hxQ := VClosed0.ofC0 (c0_xQ (withPin := true) R)
  have hpa0 := VClosed0.ofC0 (c0_pa0 (withPin := true) R)
  have hspa0 : VSpec R 0 4 (-1) (p1V R (spa0 R)) := VSpec.ofHS (hs_spa0 R)
  have hd_spa0 : (vAlg R).d (p1V R (spa0 R)) = p1V R (yP R) * p1V R (pa0 R) := by
    rw [p1V_d, dP1_spa0, p1V_mul]
  have hpb1 := VClosed0.ofC0 (c0_pb1 (withPin := true) R)
  have hspb2 : VSpec R 0 4 (-1) (p1V R (spb2 R)) := VSpec.ofHS (hs_spb2 R)
  have hd_spb2 : (vAlg R).d (p1V R (spb2 R)) = p1V R (xP R) * p1V R (pb1 R) := by
    rw [p1V_d, dP1_spb2, p1V_mul]
  have htq1_0 : VClosed0 R 4 7 (p1V R (at_ R * aq1 R 0 * xQ R)) :=
    VClosed0.ofC0 (((c0_t (withPin := true) R).mul (c0_aq1 R 0)).mul (c0_xQ R))
  have htq0_2 : VClosed0 R 4 7 (p1V R (at_ R * aq0 R 2 * yQ R)) :=
    VClosed0.ofC0 (((c0_t (withPin := true) R).mul (c0_aq0 R 2)).mul (c0_yQ R))
  have hq0_0x : VClosed0 R 5 7 (p1V R (aq0 R 0 * xQ R)) :=
    VClosed0.ofC0 ((c0_aq0 (withPin := true) R 0).mul (c0_xQ R))
  have hq1_2y : VClosed0 R 5 7 (p1V R (aq1 R 2 * yQ R)) :=
    VClosed0.ofC0 ((c0_aq1 (withPin := true) R 2).mul (c0_yQ R))
  -- 1. `q0` at `0` from `qpZero_pq - D₀.zero.p1 * (t q1₀ xQ)`
  let hqp0_pq : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (pa0 R) * (p1V R (at_ R) * p1V R (aq0 R 0 * xQ R)))
      (p1V R (spa0 R) * (p1V R (at_ R) * p1V R (aq0 R 0 * xQ R))) :=
    ((qpZero_pq R).sub (D₀.zero.p1.ofPNull htq1_0)).congr
      (by simp only [add_mul, p1V_add, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, p1V_add, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hq0, Wqp0⟩⟩ := cone3_cancel_modQ_T_full (isCone3_p0Zero R)
    hpa0 hspa0 hd_spa0 hyQ hq0_0x.spec hq0_0x.closed hqp0_pq
  -- 2. `q1` at `∞` from `qpInf_pq - D₀.inf.p0 * (t q0₂ yQ)`
  let hqpI_pq : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (pb1 R) * (p1V R (at_ R) * p1V R (aq1 R 2 * yQ R)))
      (p1V R (spb2 R) * (p1V R (at_ R) * p1V R (aq1 R 2 * yQ R))) :=
    ((qpInf_pq R).sub (D₀.inf.p0.ofPNull htq0_2)).congr
      (by simp only [add_mul, p1V_add, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, p1V_add, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hq1, WqpI⟩⟩ := cone3_cancel_modQ_T_full (isCone3_p1Inf R)
    hpb1 hspb2 hd_spb2 hxQ hq1_2y.spec hq1_2y.closed hqpI_pq
  -- 3. `v` at `0` from `rel4Zero_pq` with updated `hq0`
  have hMt : VSpec R 1 5 0 (p1V R (aM R) * p1V R (at_ R)) :=
    (VSpec.ofC0 (c0_aM R)).mul ht.spec
  have hMRt : VSpec R 0 5 (-1) (p1V R (aMR R false) * p1V R (at_ R)) :=
    (VSpec.ofHS (HasSpec.ofLabel R (.mnR 0 false) rfl)).mul ht.spec
  let hM_q0 : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (aM R) * p1V R (at_ R) * p1V R (aq0 R 0 * xQ R))
      (p1V R (aMR R false) * p1V R (at_ R) * p1V R (aq0 R 0 * xQ R)) :=
    PQNullAt.ofQNull hMt hMRt
      (vd_mul_cl R (VSpec.ofC0 (c0_aM R)).mem (VClosed0.ofC0 (c0_aM R)).closed ht.closed)
      (by rw [vd_mul_rcl R (VSpec.ofHS (HasSpec.ofLabel R (.mnR 0 false) rfl)).mem ht.closed,
            p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_mul, mul_assoc]) hq0
  have hV0x := VClosed0.ofC0 ((c0_aV (withPin := true) R 0).mul (c0_xQ R))
  have htZ0 : VClosed0 R 4 7 (p1V R (at_ R * aZ R 0 * xQ R)) :=
    VClosed0.ofC0 (((c0_t (withPin := true) R).mul (c0_aZ R 0)).mul (c0_xQ R))
  let hV_pq : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (pa0 R) * (p1V R (at_ R) * p1V R (aV R 0 * xQ R)))
      (p1V R (spa0 R) * (p1V R (at_ R) * p1V R (aV R 0 * xQ R))) :=
    ((((rel4Zero_pq R).sub hM_q0).sub (D₀.zero.n.ofPNull htq1_0)).sub
      (D₀.zero.p1.ofPNull htZ0)).neg.congr
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hv, Wr40⟩⟩ := cone3_cancel_modQ_T_full (isCone3_p0Zero R)
    hpa0 hspa0 hd_spa0 hyQ hV0x.spec hV0x.closed hV_pq
  -- 4. `z` at `∞` from `rel4Inf_pq` with updated `hq1`
  have hNt : VSpec R 1 5 0 (p1V R (aN R) * p1V R (at_ R)) :=
    (VSpec.ofC0 (c0_aN R)).mul ht.spec
  have hNRt : VSpec R 0 5 (-1) (p1V R (aNR R true) * p1V R (at_ R)) :=
    (VSpec.ofHS (HasSpec.ofLabel R (.mnR 1 true) rfl)).mul ht.spec
  let hN_q1 : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (aN R) * p1V R (at_ R) * p1V R (aq1 R 2 * yQ R))
      (p1V R (aNR R true) * p1V R (at_ R) * p1V R (aq1 R 2 * yQ R)) :=
    PQNullAt.ofQNull hNt hNRt
      (vd_mul_cl R (VSpec.ofC0 (c0_aN R)).mem (VClosed0.ofC0 (c0_aN R)).closed ht.closed)
      (by rw [vd_mul_rcl R (VSpec.ofHS (HasSpec.ofLabel R (.mnR 1 true) rfl)).mem ht.closed,
            p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_mul, mul_assoc]) hq1
  have hZ3y := VClosed0.ofC0 ((c0_aZ (withPin := true) R 3).mul (c0_yQ R))
  have htV3 : VClosed0 R 4 7 (p1V R (at_ R * aV R 3 * yQ R)) :=
    VClosed0.ofC0 (((c0_t (withPin := true) R).mul (c0_aV R 3)).mul (c0_yQ R))
  let hZ_pq : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (pb1 R) * (p1V R (at_ R) * p1V R (aZ R 3 * yQ R)))
      (p1V R (spb2 R) * (p1V R (at_ R) * p1V R (aZ R 3 * yQ R))) :=
    ((((rel4Inf_pq R).sub (D₀.inf.m.ofPNull htq0_2)).sub hN_q1).add
      (D₀.inf.p0.ofPNull htV3)).congr
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hz, Wr4I⟩⟩ := cone3_cancel_modQ_T_full (isCone3_p1Inf R)
    hpb1 hspb2 hd_spb2 hxQ hZ3y.spec hZ3y.closed hZ_pq
  let D : PredData R :=
    ⟨⟨D₀.zero.p1, hq0, D₀.zero.u, D₀.zero.n, hv⟩,
     ⟨D₀.inf.p0, hq1, D₀.inf.u, D₀.inf.wFirst, D₀.inf.wSecond, D₀.inf.m, hz⟩⟩
  have ob1 : ∀ {sP sQ a₁ a₀ : (vAlg R).A} (p : PNullAt R 4 sP 0 a₁ a₀) {f : (vAlg R).A}
      (hf : VClosed0 R 4 7 f), (p.ofPNull (sQ := sQ) hf).b₁ = 0 := by intros; rfl
  have ob0 : ∀ {sP sQ a₁ a₀ : (vAlg R).A} (p : PNullAt R 4 sP 0 a₁ a₀) {f : (vAlg R).A}
      (hf : VClosed0 R 4 7 f), (p.ofPNull (sQ := sQ) hf).b₀ = 0 := by intros; rfl
  have oc1 : ∀ {sP sQ a₁ a₀ : (vAlg R).A} (p : PNullAt R 4 sP 0 a₁ a₀) {f : (vAlg R).A}
      (hf : VClosed0 R 4 7 f), (p.ofPNull (sQ := sQ) hf).c₁ = p.h₁ * f := by intros; rfl
  have oc0 : ∀ {sP sQ a₁ a₀ : (vAlg R).A} (p : PNullAt R 4 sP 0 a₁ a₀) {f : (vAlg R).A}
      (hf : VClosed0 R 4 7 f), (p.ofPNull (sQ := sQ) hf).c₀ = p.h₀ * f := by intros; rfl
  refine ⟨⟨D, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · exact Wqp0.congr
      (by dsimp only [hqp0_pq, PQNullAt.congr, PQNullAt.sub, D]; rw [ob1]; abel)
      (by dsimp only [hqp0_pq, PQNullAt.congr, PQNullAt.sub, D]; rw [ob0]; abel) rfl rfl
  · exact WqpI.congr
      (by dsimp only [hqpI_pq, PQNullAt.congr, PQNullAt.sub, D]; rw [ob1]; abel)
      (by dsimp only [hqpI_pq, PQNullAt.congr, PQNullAt.sub, D]; rw [ob0]; abel) rfl rfl
  · exact Wr40.congr
      (by dsimp only [hV_pq, hM_q0, PQNullAt.congr, PQNullAt.neg, PQNullAt.sub, PQNullAt.ofQNull, D]; rw [ob1, ob1]; simp only [neg_sub, sub_neg_eq_add, mul_assoc]; abel)
      (by dsimp only [hV_pq, hM_q0, PQNullAt.congr, PQNullAt.neg, PQNullAt.sub, PQNullAt.ofQNull, D]; rw [ob0, ob0]; simp only [neg_sub, sub_neg_eq_add, mul_assoc]; abel)
      (by dsimp only [hV_pq, hM_q0, PQNullAt.congr, PQNullAt.neg, PQNullAt.sub, PQNullAt.ofQNull, D]; rw [oc1, oc1]; simp only [neg_sub, sub_neg_eq_add, mul_assoc]; abel)
      (by dsimp only [hV_pq, hM_q0, PQNullAt.congr, PQNullAt.neg, PQNullAt.sub, PQNullAt.ofQNull, D]; rw [oc0, oc0]; simp only [neg_sub, sub_neg_eq_add, mul_assoc]; abel)
  · exact Wr4I.congr
      (by dsimp only [hZ_pq, hN_q1, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofQNull, D]; rw [ob1, ob1]; simp only [sub_zero, add_zero, sub_neg_eq_add, mul_assoc])
      (by dsimp only [hZ_pq, hN_q1, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofQNull, D]; rw [ob0, ob0]; simp only [sub_zero, add_zero, sub_neg_eq_add, mul_assoc])
      (by dsimp only [hZ_pq, hN_q1, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofQNull, D]; rw [oc1, oc1]; simp only [sub_neg_eq_add, mul_assoc])
      (by dsimp only [hZ_pq, hN_q1, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofQNull, D]; rw [oc0, oc0]; simp only [sub_neg_eq_add, mul_assoc])

end HRData

/-! ## Section 3: Explicit `qp` path-algebra homotopy `qp12` and `predH1, predH0` -/

section PredH

variable (R : Type) [CommRing R]

/-- Explicit boundary-shift homotopy between `qpK1` and `qpK2` at `7 ⟶ 1` (deg `-2`):
`d(qp12) = qpK2 * xQ - qpK1 * yQ - (pa0 * t * q0R 0 + pa1 * t * q0R 1 + pb0 * t * q1R 0 + pb1 * t * q1R 1)`. -/
def qp12 : PA R :=
  ah1 R * pA R .rel2S rfl +
  ar1 R 0 * at_ R * aVR R 0 + ar1 R 1 * at_ R * aVR R 1 + ar1 R 2 * at_ R * aVR R 2

lemma hs_qp12 : HasSpec (withPin := true) R 1 7 (-2) (qp12 R) := by
  have hh := (c0_h1 (withPin := true) R).spec
  have ht := (c0_t (withPin := true) R).spec
  exact (((hh.mul (HasSpec.ofLabel R .rel2S rfl)).add
    (((HasSpec.ofLabel R (.rel1 0) rfl).mul ht).mul (HasSpec.ofLabel R (.vzR 0 0) rfl))).add
    (((HasSpec.ofLabel R (.rel1 1) rfl).mul ht).mul (HasSpec.ofLabel R (.vzR 0 1) rfl))).add
    (((HasSpec.ofLabel R (.rel1 2) rfl).mul ht).mul (HasSpec.ofLabel R (.vzR 0 2) rfl))

lemma d_qp12 : dP1 (withPin := true) R (qp12 R) =
    qpK2 R * xQ R - qpK1 R * yQ R +
    pa0 R * at_ R * aq0R R 0 + pa1 R * at_ R * aq0R R 1 +
    pb0 R * at_ R * aq1R R 0 + pb1 R * at_ R * aq1R R 1 := by
  have ht := c0_t (withPin := true) R
  unfold qp12 qpK2 qpK1
  simp only [map_add]
  rw [dp_c0_m R (c0_h1 R),
    dp_m1_c0_m R (HasSpec.ofLabel R (.rel1 0) rfl) ht,
    dp_m1_c0_m R (HasSpec.ofLabel R (.rel1 1) rfl) ht,
    dp_m1_c0_m R (HasSpec.ofLabel R (.rel1 2) rfl) ht]
  simp only [dP1_pA, p1LabelBoundary, tele3, tele4, pa0, pa1, pb0, pb1,
    mul_add, mul_sub, mul_neg, add_mul, sub_mul, neg_mul, mul_assoc]
  abel

/-- Explicit `p1r`-level homotopy between `qpK1` and `qpK2` at `6 ⟶ 0` (deg `-2`). -/
def qpS : PA R :=
  ah0 R * ar2 R +
  pA R (.rel1S 0) rfl * at_ R * aV R 0 - pA R (.rel1S 1) rfl * at_ R * aV R 1 -
  pA R (.rel1S 2) rfl * at_ R * aV R 2 - pA R (.rel1S 3) rfl * at_ R * aV R 3

lemma hs_qpS : HasSpec (withPin := true) R 0 6 (-2) (qpS R) := by
  have ht := (c0_t (withPin := true) R).spec
  exact ((((HasSpec.ofLabel R .h0 rfl).mul (HasSpec.ofLabel R .rel2 rfl)).add
    (((HasSpec.ofLabel R (.rel1S 0) rfl).mul ht).mul (c0_aV R 0).spec)).sub
    (((HasSpec.ofLabel R (.rel1S 1) rfl).mul ht).mul (c0_aV R 1).spec)).sub
    (((HasSpec.ofLabel R (.rel1S 2) rfl).mul ht).mul (c0_aV R 2).spec) |>.sub
    (((HasSpec.ofLabel R (.rel1S 3) rfl).mul ht).mul (c0_aV R 3).spec)

set_option maxHeartbeats 800000 in
lemma d_qpS : dP1 (withPin := true) R (qpS R) =
    yP R * qpK1 R - xP R * qpK2 R -
    spa0 R * at_ R * aq0 R 0 + spa1 R * at_ R * aq0 R 1 + spa2 R * at_ R * aq0 R 2 -
    spb0 R * at_ R * aq1 R 0 + spb1 R * at_ R * aq1 R 1 + spb2 R * at_ R * aq1 R 2 := by
  have ht := c0_t (withPin := true) R
  have hmc0 : ∀ {d : ℤ} {x y : PA R}, HasSpec (withPin := true) R 0 4 d x →
      Closed0 (withPin := true) R 5 6 y → dP1 R (x * at_ R * y) = dP1 R x * at_ R * y :=
    fun hx hy ↦ by rw [dp_m_c0 R (hx.mul ht.spec) hy.closed, dp_m_c0 R hx ht.closed]
  unfold qpS qpK1 qpK2
  simp only [map_add, map_sub]
  rw [dp_m1 R (HasSpec.ofLabel R .h0 rfl),
    hmc0 (HasSpec.ofLabel R (.rel1S 0) rfl) (c0_aV R 0),
    hmc0 (HasSpec.ofLabel R (.rel1S 1) rfl) (c0_aV R 1),
    hmc0 (HasSpec.ofLabel R (.rel1S 2) rfl) (c0_aV R 2),
    hmc0 (HasSpec.ofLabel R (.rel1S 3) rfl) (c0_aV R 3)]
  simp only [dP1_pA, p1LabelBoundary, dot3, dot4, spa0, spa1, spa2, spb0, spb1, spb2, ah0,
    mul_add, mul_sub, mul_neg, add_mul, sub_mul, neg_mul, mul_assoc]
  abel

/-- `r0q` (`Fin 3`) components `(hqx, hqy, hqr)` of `predH1`. -/
def predH1Qx (D : PredData R) (H : PredHData R D) : Fin 3 → (vAlg R).A
  | 0 => H.qp0.k₁
  | 1 => p1V R (qpK1 R) - D.zero.p1.h₁ * p1V R (at_ R * aq1 R 0)
  | 2 => p1V R (qpK2 R) - D.zero.p1.h₁ * p1V R (at_ R * aq1 R 1)

def predH1Qy (D : PredData R) (H : PredHData R D) : Fin 3 → (vAlg R).A
  | 0 => p1V R (qpK1 R) - D.inf.p0.h₁ * p1V R (at_ R * aq0 R 1)
  | 1 => p1V R (qpK2 R) - D.inf.p0.h₁ * p1V R (at_ R * aq0 R 2)
  | 2 => H.qpInf.k₁

def predH1Qr (D : PredData R) (H : PredHData R D) : Fin 3 → (vAlg R).A
  | 0 => -H.qp0.k₀ - D.inf.p0.h₀ * p1V R (at_ R * aq0 R 1)
  | 1 => p1V R (qpS R) + D.zero.p1.h₀ * p1V R (at_ R * aq1 R 0) -
      D.inf.p0.h₀ * p1V R (at_ R * aq0 R 2)
  | 2 => H.qpInf.k₀ + D.zero.p1.h₀ * p1V R (at_ R * aq1 R 1)

/-- `r0qr` (`Fin 2`) components `(hrrx, hrry, hrrr)` of `predH1`. -/
def predH1RRx (D : PredData R) (H : PredHData R D) : Fin 2 → (vAlg R).A
  | 0 => H.qp0.w₁
  | 1 => p1V R (qp12 R) - D.zero.p1.h₁ * p1V R (at_ R * aq1R R 0)

def predH1RRy (D : PredData R) (H : PredHData R D) : Fin 2 → (vAlg R).A
  | 0 => p1V R (qp12 R) - D.inf.p0.h₁ * p1V R (at_ R * aq0R R 1)
  | 1 => -H.qpInf.w₁

def predH1RRr (D : PredData R) (H : PredHData R D) : Fin 2 → (vAlg R).A
  | 0 => H.qp0.w₀ - D.inf.p0.h₀ * p1V R (at_ R * aq0R R 1)
  | 1 => H.qpInf.w₀ + D.zero.p1.h₀ * p1V R (at_ R * aq1R R 0)

/-- The predecessor map `h̃₁ : P(1)₁ → R̃₀` (`2 ⟶ 1`, deg `0`). -/
def predH1 (D : PredData R) (H : PredHData R D) : PMat R D :=
  mkP1Mat R D (.r0a 0) (p1V R (pa0 R)) 0 (p1V R (spa0 R)) +
  mkP1Mat R D (.r0a 1) (p1V R (pa1 R)) (p1V R (pa0 R)) (-p1V R (spa1 R)) +
  mkP1Mat R D (.r0b 0) (p1V R (pb1 R)) (p1V R (pb0 R)) (-p1V R (spb1 R)) +
  mkP1Mat R D (.r0b 1) 0 (p1V R (pb1 R)) (-p1V R (spb2 R)) +
  (∑ j : Fin 3, mkP1Mat R D (.r0q j) (predH1Qx R D H j) (predH1Qy R D H j) (predH1Qr R D H j)) +
  (∑ j : Fin 2, mkP1Mat R D (.r0qr j) (predH1RRx R D H j) (predH1RRy R D H j) (predH1RRr R D H j))

/-- The predecessor homotopy `h̃₀ : P(1)₀ → R̃₁` (`3 ⟶ 0`, deg `-1`): only 2 nonzero entries! -/
def predH0 (D : PredData R) : PMat R D :=
  pSingle R .p0 (.r1a 2) (-D.inf.p0.h₁) + pSingle R .p0 (.r1b 0) D.zero.p1.h₁

lemma predH1_mem (D : PredData R) (H : PredHData R D) :
    predH1 R D H ∈ TwistEnd.gr (p1PredData R D) 0 := by
  have ht := (c0_t (withPin := true) R).spec
  have hm := fun (b : PredIdx) (fx fy s : (vAlg R).A)
      (hfx : VSpec R 1 b.base b.deg fx) (hfy : VSpec R 1 b.base b.deg fy)
      (hs : VSpec R 0 b.base (b.deg - 1) s) ↦
    Submodule.add_mem _ (Submodule.add_mem _
      (pSingle_mem_spec R (D := D) (a := .p1x) (b := b) (m := 0) hfx (by simp))
      (pSingle_mem_spec R (D := D) (a := .p1y) (b := b) (m := 0) hfy (by simp)))
      (pSingle_mem_spec R (D := D) (a := .p1r) (b := b) (m := 0) hs (by simp))
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_
  · exact hm _ _ _ _ (VSpec.ofC0 (c0_pa0 R)) VSpec.zero (VSpec.ofHS (hs_spa0 R))
  · exact hm _ _ _ _ (VSpec.ofC0 (c0_pa1 R)) (VSpec.ofC0 (c0_pa0 R)) (VSpec.ofHS (hs_spa1 R)).neg
  · exact hm _ _ _ _ (VSpec.ofC0 (c0_pb1 R)) (VSpec.ofC0 (c0_pb0 R)) (VSpec.ofHS (hs_spb1 R)).neg
  · exact hm _ _ _ _ VSpec.zero (VSpec.ofC0 (c0_pb1 R)) (VSpec.ofHS (hs_spb2 R)).neg
  · refine Submodule.sum_mem _ fun j _ ↦ ?_
    fin_cases j <;> refine hm _ _ _ _ ?_ ?_ ?_
    · exact H.qp0.k₁_spec
    · exact (VSpec.ofHS (hs_qpK1 R)).sub ((D.inf.p0.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 1)))).cast_deg (by ring))
    · exact H.qp0.k₀_spec.neg.sub ((D.inf.p0.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 1)))).cast_deg (by ring))
    · exact (VSpec.ofHS (hs_qpK1 R)).sub ((D.zero.p1.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 0)))).cast_deg (by ring))
    · exact (VSpec.ofHS (hs_qpK2 R)).sub ((D.inf.p0.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2)))).cast_deg (by ring))
    · exact ((VSpec.ofHS (hs_qpS R)).add ((D.zero.p1.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 0)))).cast_deg (by ring))).sub
        ((D.inf.p0.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2)))).cast_deg (by ring))
    · exact (VSpec.ofHS (hs_qpK2 R)).sub ((D.zero.p1.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 1)))).cast_deg (by ring))
    · exact H.qpInf.k₁_spec
    · exact H.qpInf.k₀_spec.add ((D.zero.p1.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 1)))).cast_deg (by ring))
  · refine Submodule.sum_mem _ fun j _ ↦ ?_
    fin_cases j <;> refine hm _ _ _ _ ?_ ?_ ?_
    · exact H.qp0.w₁_spec
    · exact (VSpec.ofHS (hs_qp12 R)).sub ((D.inf.p0.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 0 1) rfl)))).cast_deg (by ring))
    · exact H.qp0.w₀_spec.sub ((D.inf.p0.h₀_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 0 1) rfl)))).cast_deg (by ring))
    · exact (VSpec.ofHS (hs_qp12 R)).sub ((D.zero.p1.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 1 0) rfl)))).cast_deg (by ring))
    · exact H.qpInf.w₁_spec.neg
    · exact H.qpInf.w₀_spec.add ((D.zero.p1.h₀_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 1 0) rfl)))).cast_deg (by ring))

lemma predH0_mem (D : PredData R) : predH0 R D ∈ TwistEnd.gr (p1PredData R D) (-1) :=
  Submodule.add_mem _ (pSingle_mem_spec R D.inf.p0.h₁_spec.neg) (pSingle_mem_spec R D.zero.p1.h₁_spec)

lemma pD_predH0 (D : PredData R) (H : PredHData R D) :
    pD R (predH0 R D) = predYP R D * predH1 R D H * predXR R D - predXP R D * predH1 R D H * predYR R D := by
  have ht : VSpec R 4 5 0 (p1V R (at_ R)) := VSpec.ofC0 (c0_t (withPin := true) R)
  have hp0 := D.inf.p0.h₁_spec
  have hp1 := D.zero.p1.h₁_spec
  have hL : pD R (predH0 R D) =
      pSingle R .p0 (.r1a 2) (-p1V R (pa1 R)) +
      pSingle R .p0 (.r1b 0) (p1V R (pb0 R)) +
      pSingle R .p0 .r1qx (D.zero.p1.h₁ * p1V R (at_ R * aq1 R 0) - D.inf.p0.h₁ * p1V R (at_ R * aq0 R 1)) +
      pSingle R .p0 .r1qy (D.zero.p1.h₁ * p1V R (at_ R * aq1 R 1) - D.inf.p0.h₁ * p1V R (at_ R * aq0 R 2)) +
      pSingle R .p0 .r1qr (D.zero.p1.h₁ * p1V R (at_ R * aq1R R 0) - D.inf.p0.h₁ * p1V R (at_ R * aq0R R 1)) := by
    unfold predH0; rw [pD_add, dLin_pSingle R (a := .p0) (b := .r1a 2) hp0.neg,
      dLin_pSingle R (a := .p0) (b := .r1b 0) hp1,
      pSingle_deltaL_zero R (p1PredDelta_in_wt0 R D .p0 rfl),
      pSingle_deltaL_zero R (p1PredDelta_in_wt0 R D .p0 rfl),
      zero_add, zero_add, vd_neg, D.inf.p0.dh₁, D.zero.p1.dh₁]
    have hsumR : ∀ (b : PredIdx) (hb : b = .r1a 2 ∨ b = .r1b 0) (x : (vAlg R).A),
        ∑ l : PredIdx, pSingle R (D := D) .p0 l (x * p1PredDelta R D b l) =
          pSingle R .p0 .r1qx (x * p1PredDelta R D b .r1qx) +
          pSingle R .p0 .r1qy (x * p1PredDelta R D b .r1qy) +
          pSingle R .p0 .r1qr (x * p1PredDelta R D b .r1qr) := by
      intro b hb x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ .r1qx),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ .r1qy⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ .r1qr⟩⟩)]
      have hrest : ∑ l ∈ ((Finset.univ.erase .r1qx).erase .r1qy).erase .r1qr,
          pSingle R (D := D) .p0 l (x * p1PredDelta R D b l) = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
          have h0 : p1PredDelta R D b l = 0 := by
            by_cases hlv : l.vert = 3
            · rcases hb with rfl | rfl <;> cases l with
              | r1qx => exact absurd rfl hl.2.2
              | r1qy => exact absurd rfl hl.2.1
              | r1qr => exact absurd rfl hl.1
              | r1a _ | r1b _ | r1c _ => exact p1PredDelta_in_wt0 R D _ rfl _
              | _ => simp [PredIdx.vert] at hlv
            · exact p1PredDelta_vert R D b l (by rcases hb with rfl | rfl <;> exact fun h ↦ hlv h.symm)
          rw [h0, mul_zero, pSingle_zero]
      rw [hrest, add_zero, add_assoc]
    rw [hsumR _ (Or.inl rfl), hsumR _ (Or.inr rfl)]
    dsimp [PredIdx.deg, p1PredDelta, predQ0, predQ1]
    rw [show ((-1 : ℤ).negOnePow : ℤ) = -1 from npm1'']
    simp only [one_zsmul, neg_one_zsmul, sub_neg_eq_add, mul_neg, neg_mul, neg_neg,
      ← p1V_mul, pSingle_sub, pSingle_neg, mul_assoc]
    abel
  rw [hL]
  refine pVal_ext R fun j l ↦ ?_
  have hmk : ∀ (s : PredIdx) (fx fy sr : (vAlg R).A),
      predYP R D * mkP1Mat R D s fx fy sr = pSingle R .p0 s fy ∧
      predXP R D * mkP1Mat R D s fx fy sr = pSingle R .p0 s fx := fun s fx fy sr ↦ by
    constructor
    · unfold predYP mkP1Mat; simp only [mul_add, pSingle_mul]; simp only [reduceCtorEq, ↓reduceIte,
        zero_add, add_zero, PredIdx.base, eV_idem]
      exact pVal_ext R fun u v ↦ by
        simp only [val_pSingle, PredIdx.base]
        split_ifs <;> first | rfl | (rw [← mul_assoc (eV R 1), eV_idem, mul_assoc])
    · unfold predXP mkP1Mat; simp only [mul_add, pSingle_mul]; simp only [reduceCtorEq, ↓reduceIte,
        add_zero, PredIdx.base, eV_idem]
      exact pVal_ext R fun u v ↦ by
        simp only [val_pSingle, PredIdx.base]
        split_ifs <;> first | rfl | (rw [← mul_assoc (eV R 1), eV_idem, mul_assoc])
  have hyH : predYP R D * predH1 R D H =
      pSingle R .p0 (.r0a 1) (p1V R (pa0 R)) +
      pSingle R .p0 (.r0b 0) (p1V R (pb0 R)) +
      pSingle R .p0 (.r0b 1) (p1V R (pb1 R)) +
      pSingle R .p0 (.r0q 0) (predH1Qy R D H 0) +
      pSingle R .p0 (.r0q 1) (predH1Qy R D H 1) +
      pSingle R .p0 (.r0q 2) (predH1Qy R D H 2) +
      pSingle R .p0 (.r0qr 0) (predH1RRy R D H 0) +
      pSingle R .p0 (.r0qr 1) (predH1RRy R D H 1) := by
    unfold predH1
    simp only [mul_add, Fin.sum_univ_three, Fin.sum_univ_two, (hmk _ _ _ _).1, pSingle_zero]
    abel
  have hxH : predXP R D * predH1 R D H =
      pSingle R .p0 (.r0a 0) (p1V R (pa0 R)) +
      pSingle R .p0 (.r0a 1) (p1V R (pa1 R)) +
      pSingle R .p0 (.r0b 0) (p1V R (pb1 R)) +
      pSingle R .p0 (.r0q 0) (predH1Qx R D H 0) +
      pSingle R .p0 (.r0q 1) (predH1Qx R D H 1) +
      pSingle R .p0 (.r0q 2) (predH1Qx R D H 2) +
      pSingle R .p0 (.r0qr 0) (predH1RRx R D H 0) +
      pSingle R .p0 (.r0qr 1) (predH1RRx R D H 1) := by
    unfold predH1
    simp only [mul_add, Fin.sum_univ_three, Fin.sum_univ_two, (hmk _ _ _ _).2, pSingle_zero]
    abel
  have hrhs : predYP R D * predH1 R D H * predXR R D - predXP R D * predH1 R D H * predYR R D =
      pSingle R .p0 (.r1a 2) (-p1V R (pa1 R)) +
      pSingle R .p0 (.r1b 0) (p1V R (pb0 R)) +
      pSingle R .p0 .r1qx (predH1Qy R D H 0 - predH1Qx R D H 1) +
      pSingle R .p0 .r1qy (predH1Qy R D H 1 - predH1Qx R D H 2) +
      pSingle R .p0 .r1qr (predH1RRy R D H 0 - predH1RRx R D H 1) := by
    let xM : PredIdx → Option PredIdx
      | .r0a k => some (.r1a k.castSucc) | .r0b k => some (.r1b k.castSucc)
      | .r0c k => some (.r1c k.castSucc) | .r0q 0 => some .r1qx
      | .r0q 1 => some .r1qy | .r0qr 0 => some .r1qr | _ => none
    let yM : PredIdx → Option PredIdx
      | .r0a k => some (.r1a k.succ) | .r0b k => some (.r1b k.succ)
      | .r0c k => some (.r1c k.succ) | .r0q 1 => some .r1qx
      | .r0q 2 => some .r1qy | .r0qr 1 => some .r1qr | _ => none
    have heR : ∀ (b : PredIdx) (v : Fin 8) (x : (vAlg R).A), b.base = v →
        pSingle R (D := D) .p0 b (x * eV R v) = pSingle R .p0 b x := fun b v x hb ↦
      pVal_ext R fun u w ↦ by
        simp only [val_pSingle, hb]; split_ifs <;> first | rfl | simp [mul_assoc, eV_idem]
    have hmulX : ∀ (a : PredIdx) (x : (vAlg R).A),
        pSingle R (D := D) .p0 a x * predXR R D = match xM a with
          | some b => pSingle R .p0 b x | none => 0 := fun a x ↦ by
      unfold predXR
      simp only [mul_add, Fin.sum_univ_two, Fin.sum_univ_three, pSingle_mul, PredIdx.base,
        mul_assoc, eV_idem]
      cases a with
      | r0a k | r0b k | r0c k | r0q k | r0qr k =>
        fin_cases k <;> simp [xM, Fin.castSucc, eV_idem, heR]
      | _ => simp [xM]
    have hmulY : ∀ (a : PredIdx) (x : (vAlg R).A),
        pSingle R (D := D) .p0 a x * predYR R D = match yM a with
          | some b => pSingle R .p0 b x | none => 0 := fun a x ↦ by
      unfold predYR
      simp only [mul_add, Fin.sum_univ_two, Fin.sum_univ_three, pSingle_mul, PredIdx.base,
        mul_assoc, eV_idem]
      cases a with
      | r0a k | r0b k | r0c k | r0q k | r0qr k =>
        fin_cases k <;> simp [yM, Fin.succ, eV_idem, heR]
      | _ => simp [yM]
    rw [hyH, hxH]
    simp only [add_mul, hmulX, hmulY, xM, yM, pSingle_sub, pSingle_neg, add_zero,
      Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    abel
  rw [hrhs]
  have c1 : p1V R (qpK1 R) - D.inf.p0.h₁ * p1V R (at_ R * aq0 R 1) -
      (p1V R (qpK1 R) - D.zero.p1.h₁ * p1V R (at_ R * aq1 R 0)) =
      D.zero.p1.h₁ * p1V R (at_ R * aq1 R 0) - D.inf.p0.h₁ * p1V R (at_ R * aq0 R 1) := by abel
  have c2 : p1V R (qpK2 R) - D.inf.p0.h₁ * p1V R (at_ R * aq0 R 2) -
      (p1V R (qpK2 R) - D.zero.p1.h₁ * p1V R (at_ R * aq1 R 1)) =
      D.zero.p1.h₁ * p1V R (at_ R * aq1 R 1) - D.inf.p0.h₁ * p1V R (at_ R * aq0 R 2) := by abel
  have c3 : p1V R (qp12 R) - D.inf.p0.h₁ * p1V R (at_ R * aq0R R 1) -
      (p1V R (qp12 R) - D.zero.p1.h₁ * p1V R (at_ R * aq1R R 0)) =
      D.zero.p1.h₁ * p1V R (at_ R * aq1R R 0) - D.inf.p0.h₁ * p1V R (at_ R * aq0R R 1) := by abel
  dsimp only [predH1Qy, predH1Qx, predH1RRy, predH1RRx]
  rw [c1, c2, c3]

/-- Strictly vanishing `rel1` and `rel1S` (`c̃ k ∘ h̃₁ = 0`, `c̃ k ∘ h̃₀ = 0`). -/
lemma predH1_mul_predC (D : PredData R) (H : PredHData R D) (k : Fin 4) :
    predH1 R D H * predXR R D * predC R D k = 0 ∧
    predH1 R D H * predYR R D * predC R D k = 0 := by
  have hmk0 : ∀ (s : PredIdx) (fx fy sr : (vAlg R).A) (r : Fin 3),
      s ≠ .r0c r → mkP1Mat R D s fx fy sr * pSingle R (.r0c r) .e (eV R 4) = 0 := by
    intro s fx fy sr r hne
    unfold mkP1Mat; simp only [add_mul, pSingle_mul_ne R hne, add_zero]
  have hfin : ∀ (k : Fin 4) (M : PMat R D),
      (M = 0 ∨ ∃ r : Fin 3, M = pSingle R (.r0c r) .e (eV R 4)) →
      predH1 R D H * M = 0 := by
    intro _ M hM
    rcases hM with rfl | ⟨r, rfl⟩
    · exact mul_zero _
    · unfold predH1
      simp only [add_mul, Fin.sum_univ_three, Fin.sum_univ_two]
      rw [hmk0 (.r0a 0) _ _ _ r (by simp), hmk0 (.r0a 1) _ _ _ r (by simp),
        hmk0 (.r0b 0) _ _ _ r (by simp), hmk0 (.r0b 1) _ _ _ r (by simp),
        hmk0 (.r0q 0) _ _ _ r (by simp), hmk0 (.r0q 1) _ _ _ r (by simp),
        hmk0 (.r0q 2) _ _ _ r (by simp), hmk0 (.r0qr 0) _ _ _ r (by simp),
        hmk0 (.r0qr 1) _ _ _ r (by simp)]
      simp
  constructor
  · rw [mul_assoc]
    fin_cases k
    · exact hfin 0 _ (Or.inr ⟨0, predXR_mul_predC R D 0⟩)
    · exact hfin 1 _ (Or.inr ⟨1, predXR_mul_predC R D 1⟩)
    · exact hfin 2 _ (Or.inr ⟨2, predXR_mul_predC R D 2⟩)
    · exact hfin 3 _ (Or.inl (predXR_mul_predC3 R D))
  · rw [mul_assoc]
    fin_cases k
    · exact hfin 0 _ (Or.inl (predYR_mul_predC0 R D))
    · exact hfin 1 _ (Or.inr ⟨0, predYR_mul_predC R D 0⟩)
    · exact hfin 2 _ (Or.inr ⟨1, predYR_mul_predC R D 1⟩)
    · exact hfin 3 _ (Or.inr ⟨2, predYR_mul_predC R D 2⟩)

lemma predH0_mul_predC (D : PredData R) (k : Fin 4) : predH0 R D * predC R D k = 0 := by
  unfold predH0 predC; simp only [add_mul, pSingle_mul, reduceCtorEq, ↓reduceIte, add_zero]

lemma predH1_mul_predPa (D : PredData R) (H : PredHData R D) :
    predH1 R D H * predXR R D * predA R D 0 = predPa0 R D ∧
    predH1 R D H * predXR R D * predA R D 1 = predPa1 R D ∧
    predH1 R D H * predXR R D * predB R D 0 = predPb0 R D ∧
    predH1 R D H * predXR R D * predB R D 1 = predPb1 R D := by
  have hhit : ∀ (s : PredIdx) (fx fy sr : (vAlg R).A) (hs : s.base = 4)
      (hfx : VSpec R 1 4 0 fx) (hfy : VSpec R 1 4 0 fy) (hsr : VSpec R 0 4 (-1) sr),
      mkP1Mat R D s fx fy sr * pSingle R s .e (eV R 4) = mkP1Mat R D .e fx fy sr := by
    intro s fx fy sr hs hfx hfy hsr
    unfold mkP1Mat; simp only [add_mul, pSingle_mul, ↓reduceIte, hs, hfx.right, hfy.right, hsr.right]
  have hmiss : ∀ (s t : PredIdx) (fx fy sr : (vAlg R).A), s ≠ t →
      mkP1Mat R D s fx fy sr * pSingle R t .e (eV R 4) = 0 := by
    intro s t fx fy sr h; unfold mkP1Mat; simp only [add_mul, pSingle_mul_ne R h, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change predH1 R D H * predXR R D * predA R D (0 : Fin 2).castSucc = _
    rw [mul_assoc, predXR_mul_predA R D 0]; unfold predH1 predPa0
    simp only [add_mul, Fin.sum_univ_three, Fin.sum_univ_two]
    rw [hhit (.r0a 0) _ _ _ rfl (VSpec.ofC0 (c0_pa0 R)) VSpec.zero (VSpec.ofHS (hs_spa0 R)),
      hmiss (.r0a 1) (.r0a 0) _ _ _ (by decide), hmiss (.r0b 0) (.r0a 0) _ _ _ (by decide),
      hmiss (.r0b 1) (.r0a 0) _ _ _ (by decide), hmiss (.r0q 0) (.r0a 0) _ _ _ (by decide),
      hmiss (.r0q 1) (.r0a 0) _ _ _ (by decide), hmiss (.r0q 2) (.r0a 0) _ _ _ (by decide),
      hmiss (.r0qr 0) (.r0a 0) _ _ _ (by decide), hmiss (.r0qr 1) (.r0a 0) _ _ _ (by decide)]
    simp
  · change predH1 R D H * predXR R D * predA R D (1 : Fin 2).castSucc = _
    rw [mul_assoc, predXR_mul_predA R D 1]; unfold predH1 predPa1
    simp only [add_mul, Fin.sum_univ_three, Fin.sum_univ_two]
    rw [hhit (.r0a 1) _ _ _ rfl (VSpec.ofC0 (c0_pa1 R)) (VSpec.ofC0 (c0_pa0 R)) (VSpec.ofHS (hs_spa1 R)).neg,
      hmiss (.r0a 0) (.r0a 1) _ _ _ (by decide), hmiss (.r0b 0) (.r0a 1) _ _ _ (by decide),
      hmiss (.r0b 1) (.r0a 1) _ _ _ (by decide), hmiss (.r0q 0) (.r0a 1) _ _ _ (by decide),
      hmiss (.r0q 1) (.r0a 1) _ _ _ (by decide), hmiss (.r0q 2) (.r0a 1) _ _ _ (by decide),
      hmiss (.r0qr 0) (.r0a 1) _ _ _ (by decide), hmiss (.r0qr 1) (.r0a 1) _ _ _ (by decide)]
    simp
  · change predH1 R D H * predXR R D * predB R D (0 : Fin 2).castSucc = _
    rw [mul_assoc, predXR_mul_predB R D 0]; unfold predH1 predPb0
    simp only [add_mul, Fin.sum_univ_three, Fin.sum_univ_two]
    rw [hhit (.r0b 0) _ _ _ rfl (VSpec.ofC0 (c0_pb1 R)) (VSpec.ofC0 (c0_pb0 R)) (VSpec.ofHS (hs_spb1 R)).neg,
      hmiss (.r0b 1) (.r0b 0) _ _ _ (by decide), hmiss (.r0a 0) (.r0b 0) _ _ _ (by decide),
      hmiss (.r0a 1) (.r0b 0) _ _ _ (by decide), hmiss (.r0q 0) (.r0b 0) _ _ _ (by decide),
      hmiss (.r0q 1) (.r0b 0) _ _ _ (by decide), hmiss (.r0q 2) (.r0b 0) _ _ _ (by decide),
      hmiss (.r0qr 0) (.r0b 0) _ _ _ (by decide), hmiss (.r0qr 1) (.r0b 0) _ _ _ (by decide)]
    simp
  · change predH1 R D H * predXR R D * predB R D (1 : Fin 2).castSucc = _
    rw [mul_assoc, predXR_mul_predB R D 1]; unfold predH1 predPb1
    simp only [add_mul, Fin.sum_univ_three, Fin.sum_univ_two]
    rw [hhit (.r0b 1) _ _ _ rfl VSpec.zero (VSpec.ofC0 (c0_pb1 R)) (VSpec.ofHS (hs_spb2 R)).neg,
      hmiss (.r0b 0) (.r0b 1) _ _ _ (by decide), hmiss (.r0a 0) (.r0b 1) _ _ _ (by decide),
      hmiss (.r0a 1) (.r0b 1) _ _ _ (by decide), hmiss (.r0q 0) (.r0b 1) _ _ _ (by decide),
      hmiss (.r0q 1) (.r0b 1) _ _ _ (by decide), hmiss (.r0q 2) (.r0b 1) _ _ _ (by decide),
      hmiss (.r0qr 0) (.r0b 1) _ _ _ (by decide), hmiss (.r0qr 1) (.r0b 1) _ _ _ (by decide)]
    simp

lemma predH0_mul_predSpa (D : PredData R) :
    predH0 R D * predA R D 0 = predSpa0 R D ∧
    -(predH0 R D * predA R D 1) = predSpa1 R D ∧
    -(predH0 R D * predA R D 2) = predSpa2 R D ∧
    predH0 R D * predB R D 0 = predSpb0 R D ∧
    -(predH0 R D * predB R D 1) = predSpb1 R D ∧
    -(predH0 R D * predB R D 2) = predSpb2 R D := by
  have hp0 := D.inf.p0.h₁_spec
  have hp1 := D.zero.p1.h₁_spec
  unfold predH0 predA predB predSpa0 predSpa1 predSpa2 predSpb0 predSpb1 predSpb2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [add_mul, pSingle_mul, hp0.right, hp1.right, pSingle_neg]

/-- Entry evaluation of `predH1 R D H` for `j ∈ {.p1x, .p1y, .p1r}`. -/
private lemma val_predH1_x (D : PredData R) (H : PredHData R D) (l : PredIdx) :
    pVal R (predH1 R D H) .p1x l = match l with
      | .r0a 0 => p1V R (pa0 R) | .r0a 1 => p1V R (pa1 R)
      | .r0b 0 => p1V R (pb1 R) | .r0b 1 => 0
      | .r0q k => predH1Qx R D H k | .r0qr k => predH1RRx R D H k | _ => 0 := by
  have ht := (c0_t (withPin := true) R).spec
  unfold predH1 mkP1Mat
  have hpa0 : VSpec R 1 4 0 (p1V R (pa0 R)) := VSpec.ofC0 (c0_pa0 R)
  have hpa1 : VSpec R 1 4 0 (p1V R (pa1 R)) := VSpec.ofC0 (c0_pa1 R)
  have hpb1 : VSpec R 1 4 0 (p1V R (pb1 R)) := VSpec.ofC0 (c0_pb1 R)
  simp only [pVal_add, pVal_sum, Fin.sum_univ_three, Fin.sum_univ_two, val_pSingle,
    reduceCtorEq, false_and, ↓reduceIte, add_zero, zero_add, true_and, PredIdx.base,
    hpa0.left, hpa0.right, hpa1.left, hpa1.right, hpb1.left, hpb1.right, mul_zero, zero_mul]
  have hx : ∀ k : Fin 3, VSpec R 1 6 (-1) (predH1Qx R D H k) := fun k ↦ by
    fin_cases k
    · exact H.qp0.k₁_spec
    · exact (VSpec.ofHS (hs_qpK1 R)).sub ((D.zero.p1.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 0)))).cast_deg (by ring))
    · exact (VSpec.ofHS (hs_qpK2 R)).sub ((D.zero.p1.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 1)))).cast_deg (by ring))
  have hrr : ∀ k : Fin 2, VSpec R 1 7 (-2) (predH1RRx R D H k) := fun k ↦ by
    fin_cases k
    · exact H.qp0.w₁_spec
    · exact (VSpec.ofHS (hs_qp12 R)).sub ((D.zero.p1.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 1 0) rfl)))).cast_deg (by ring))
  simp only [(hx _).left, (hx _).right, (hrr _).left, (hrr _).right]
  cases l with
  | r0a k | r0b k | r0qr k => fin_cases k <;> simp
  | r0q k => fin_cases k <;> simp
  | _ => simp

private lemma val_predH1_y (D : PredData R) (H : PredHData R D) (l : PredIdx) :
    pVal R (predH1 R D H) .p1y l = match l with
      | .r0a 0 => 0 | .r0a 1 => p1V R (pa0 R)
      | .r0b 0 => p1V R (pb0 R) | .r0b 1 => p1V R (pb1 R)
      | .r0q k => predH1Qy R D H k | .r0qr k => predH1RRy R D H k | _ => 0 := by
  have ht := (c0_t (withPin := true) R).spec
  unfold predH1 mkP1Mat
  have hpa0 : VSpec R 1 4 0 (p1V R (pa0 R)) := VSpec.ofC0 (c0_pa0 R)
  have hpb0 : VSpec R 1 4 0 (p1V R (pb0 R)) := VSpec.ofC0 (c0_pb0 R)
  have hpb1 : VSpec R 1 4 0 (p1V R (pb1 R)) := VSpec.ofC0 (c0_pb1 R)
  simp only [pVal_add, pVal_sum, Fin.sum_univ_three, Fin.sum_univ_two, val_pSingle,
    reduceCtorEq, false_and, ↓reduceIte, add_zero, zero_add, true_and, PredIdx.base,
    hpa0.left, hpa0.right, hpb0.left, hpb0.right, hpb1.left, hpb1.right, mul_zero, zero_mul]
  have hy : ∀ k : Fin 3, VSpec R 1 6 (-1) (predH1Qy R D H k) := fun k ↦ by
    fin_cases k
    · exact (VSpec.ofHS (hs_qpK1 R)).sub ((D.inf.p0.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 1)))).cast_deg (by ring))
    · exact (VSpec.ofHS (hs_qpK2 R)).sub ((D.inf.p0.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2)))).cast_deg (by ring))
    · exact H.qpInf.k₁_spec
  have hrr : ∀ k : Fin 2, VSpec R 1 7 (-2) (predH1RRy R D H k) := fun k ↦ by
    fin_cases k
    · exact (VSpec.ofHS (hs_qp12 R)).sub ((D.inf.p0.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 0 1) rfl)))).cast_deg (by ring))
    · exact H.qpInf.w₁_spec.neg
  simp only [(hy _).left, (hy _).right, (hrr _).left, (hrr _).right]
  cases l with
  | r0a k | r0b k | r0qr k => fin_cases k <;> simp
  | r0q k => fin_cases k <;> simp
  | _ => simp

private lemma val_predH1_r (D : PredData R) (H : PredHData R D) (l : PredIdx) :
    pVal R (predH1 R D H) .p1r l = match l with
      | .r0a 0 => p1V R (spa0 R) | .r0a 1 => -p1V R (spa1 R)
      | .r0b 0 => -p1V R (spb1 R) | .r0b 1 => -p1V R (spb2 R)
      | .r0q k => predH1Qr R D H k | .r0qr k => predH1RRr R D H k | _ => 0 := by
  have ht := (c0_t (withPin := true) R).spec
  unfold predH1 mkP1Mat
  have hspa0 : VSpec R 0 4 (-1) (p1V R (spa0 R)) := VSpec.ofHS (hs_spa0 R)
  have hspa1 : VSpec R 0 4 (-1) (-p1V R (spa1 R)) := (VSpec.ofHS (hs_spa1 R)).neg
  have hspb1 : VSpec R 0 4 (-1) (-p1V R (spb1 R)) := (VSpec.ofHS (hs_spb1 R)).neg
  have hspb2 : VSpec R 0 4 (-1) (-p1V R (spb2 R)) := (VSpec.ofHS (hs_spb2 R)).neg
  simp only [pVal_add, pVal_sum, Fin.sum_univ_three, Fin.sum_univ_two, val_pSingle,
    reduceCtorEq, false_and, ↓reduceIte, add_zero, zero_add, true_and, PredIdx.base,
    hspa0.left, hspa0.right, hspa1.left, hspa1.right, hspb1.left, hspb1.right,
    hspb2.left, hspb2.right]
  have hr : ∀ k : Fin 3, VSpec R 0 6 (-2) (predH1Qr R D H k) := fun k ↦ by
    fin_cases k
    · exact H.qp0.k₀_spec.neg.sub ((D.inf.p0.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 1)))).cast_deg (by ring))
    · exact ((VSpec.ofHS (hs_qpS R)).add ((D.zero.p1.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 0)))).cast_deg (by ring))).sub
        ((D.inf.p0.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2)))).cast_deg (by ring))
    · exact H.qpInf.k₀_spec.add ((D.zero.p1.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 1)))).cast_deg (by ring))
  have hrr : ∀ k : Fin 2, VSpec R 0 7 (-3) (predH1RRr R D H k) := fun k ↦ by
    fin_cases k
    · exact H.qp0.w₀_spec.sub ((D.inf.p0.h₀_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 0 1) rfl)))).cast_deg (by ring))
    · exact H.qpInf.w₀_spec.add ((D.zero.p1.h₀_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 1 0) rfl)))).cast_deg (by ring))
  simp only [(hr _).left, (hr _).right, (hrr _).left, (hrr _).right]
  cases l with
  | r0a k | r0b k | r0qr k => fin_cases k <;> simp
  | r0q k => fin_cases k <;> simp
  | _ => simp

private lemma val_predH1_zero (D : PredData R) (H : PredHData R D) (j l : PredIdx)
    (h : j.vert ≠ 1 ∨ l.vert ≠ 2) : pVal R (predH1 R D H) j l = 0 := by
  have hmk : ∀ (s : PredIdx) (fx fy sr : (vAlg R).A), s.vert = 2 →
      pVal R (mkP1Mat R D s fx fy sr) j l = 0 := fun s fx fy sr hs ↦ by
    unfold mkP1Mat; rw [pVal_add, pVal_add, val_pSingle, val_pSingle, val_pSingle]
    have h1 : ∀ a : PredIdx, a.vert = 1 → ¬ (j = a ∧ l = s) := fun a ha ⟨hj, hl⟩ ↦ by
      rcases h with h | h <;> exact h (by simp [hj, hl, ha, hs])
    simp [h1 .p1x rfl, h1 .p1y rfl, h1 .p1r rfl]
  unfold predH1
  simp only [pVal_add, pVal_sum, Fin.sum_univ_three, Fin.sum_univ_two, hmk, PredIdx.vert, add_zero]

set_option maxHeartbeats 800000 in
/-- `pD (predH1 R D H) = 0`. -/
lemma pD_predH1 (D : PredData R) (H : PredHData R D) : pD R (predH1 R D H) = 0 := by
  refine pVal_ext R fun j l ↦ ?_
  rw [val_pD_homog R (predH1_mem R D H) j l, np0'', one_zsmul]
  change _ = 0
  by_cases hjl : j.vert = 1 ∧ l.vert = 2
  · have hsumR_ab : ∀ (j0 : PredIdx) (r : Fin 3),
        ∑ i : PredIdx, pVal R (predH1 R D H) j0 i * p1PredDelta R D i (.r0q r) =
          pVal R (predH1 R D H) j0 (.r0a 0) * p1PredDelta R D (.r0a 0) (.r0q r) +
          pVal R (predH1 R D H) j0 (.r0a 1) * p1PredDelta R D (.r0a 1) (.r0q r) +
          pVal R (predH1 R D H) j0 (.r0b 0) * p1PredDelta R D (.r0b 0) (.r0q r) +
          pVal R (predH1 R D H) j0 (.r0b 1) * p1PredDelta R D (.r0b 1) (.r0q r) := by
      intro j0 r
      have h0 : ∀ i : PredIdx, i ∉ ({.r0a 0, .r0a 1, .r0b 0, .r0b 1} : Finset PredIdx) →
          pVal R (predH1 R D H) j0 i * p1PredDelta R D i (.r0q r) = 0 := by
        intro i hi
        by_cases hiv : i.vert = 2
        · cases i with
          | r0a k | r0b k => fin_cases k <;> simp at hi
          | r0c k =>
            have hc : pVal R (predH1 R D H) j0 (.r0c k) = 0 := by
              by_cases hjv : j0.vert = 1
              · cases j0 <;> first | (simp [val_predH1_x, val_predH1_y, val_predH1_r]) | simp [PredIdx.vert] at hjv
              · exact val_predH1_zero R D H j0 (.r0c k) (Or.inl hjv)
            rw [hc, zero_mul]
          | r0q k =>
            have hwt : p1PredDelta R D (.r0q k) (.r0q r) = 0 := by
              by_contra hne; have := p1PredDelta_wt R D (.r0q k) (.r0q r) hne; simp [PredIdx.wt] at this
            rw [hwt, mul_zero]
          | r0qr k =>
            have hwt : p1PredDelta R D (.r0qr k) (.r0q r) = 0 := by
              by_contra hne; have := p1PredDelta_wt R D (.r0qr k) (.r0q r) hne; simp [PredIdx.wt] at this
            rw [hwt, mul_zero]
          | _ => simp [PredIdx.vert] at hiv
        · rw [val_predH1_zero R D H j0 i (Or.inr hiv), zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ ({.r0a 0, .r0a 1, .r0b 0, .r0b 1} : Finset PredIdx))
        (fun i _ hi ↦ h0 i hi)]
      simp [Finset.sum_insert, add_assoc]
    have hsumR_r : ∀ (j0 : PredIdx) (r : Fin 2),
        ∑ i : PredIdx, pVal R (predH1 R D H) j0 i * p1PredDelta R D i (.r0qr r) =
          pVal R (predH1 R D H) j0 (.r0a 0) * p1PredDelta R D (.r0a 0) (.r0qr r) +
          pVal R (predH1 R D H) j0 (.r0a 1) * p1PredDelta R D (.r0a 1) (.r0qr r) +
          pVal R (predH1 R D H) j0 (.r0b 0) * p1PredDelta R D (.r0b 0) (.r0qr r) +
          pVal R (predH1 R D H) j0 (.r0b 1) * p1PredDelta R D (.r0b 1) (.r0qr r) +
          pVal R (predH1 R D H) j0 (.r0q 0) * p1PredDelta R D (.r0q 0) (.r0qr r) +
          pVal R (predH1 R D H) j0 (.r0q 1) * p1PredDelta R D (.r0q 1) (.r0qr r) +
          pVal R (predH1 R D H) j0 (.r0q 2) * p1PredDelta R D (.r0q 2) (.r0qr r) := by
      intro j0 r
      let S : Finset PredIdx := {.r0a 0, .r0a 1, .r0b 0, .r0b 1, .r0q 0, .r0q 1, .r0q 2}
      have h0 : ∀ i : PredIdx, i ∉ S →
          pVal R (predH1 R D H) j0 i * p1PredDelta R D i (.r0qr r) = 0 := by
        intro i hi
        by_cases hiv : i.vert = 2
        · cases i with
          | r0a k | r0b k | r0q k => fin_cases k <;> simp [S] at hi
          | r0c k =>
            have hc : pVal R (predH1 R D H) j0 (.r0c k) = 0 := by
              by_cases hjv : j0.vert = 1
              · cases j0 <;> first | (simp [val_predH1_x, val_predH1_y, val_predH1_r]) | simp [PredIdx.vert] at hjv
              · exact val_predH1_zero R D H j0 (.r0c k) (Or.inl hjv)
            rw [hc, zero_mul]
          | r0qr k =>
            have hwt : p1PredDelta R D (.r0qr k) (.r0qr r) = 0 := by
              by_contra hne; have := p1PredDelta_wt R D (.r0qr k) (.r0qr r) hne; simp [PredIdx.wt] at this
            rw [hwt, mul_zero]
          | _ => simp [PredIdx.vert] at hiv
        · rw [val_predH1_zero R D H j0 i (Or.inr hiv), zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ h0 i hi)]
      simp [S, Finset.sum_insert, add_assoc]
    have hsumL_r : ∑ i : PredIdx, p1PredDelta R D .p1r i * pVal R (predH1 R D H) i l =
        p1V R (yP R) * pVal R (predH1 R D H) .p1x l - p1V R (xP R) * pVal R (predH1 R D H) .p1y l := by
      rw [Finset.sum_eq_add .p1x .p1y (by decide) _ (by simp) (by simp)]
      · change p1V R (yP R) * _ + (-p1V R (xP R)) * _ = _; rw [neg_mul]; abel
      · intro i _ hi
        by_cases hiv : i.vert = 1
        · cases i with
          | p1x => exact absurd rfl hi.1
          | p1y => exact absurd rfl hi.2
          | p1r => rw [show p1PredDelta R D .p1r .p1r = 0 from rfl, zero_mul]
          | _ => simp [PredIdx.vert] at hiv
        · rw [val_predH1_zero R D H i l (Or.inl hiv), mul_zero]
    have hsumL_0 : ∀ j0 : PredIdx, j0 = .p1x ∨ j0 = .p1y →
        ∑ i : PredIdx, p1PredDelta R D j0 i * pVal R (predH1 R D H) i l = 0 := by
      intro j0 hj0; exact Finset.sum_eq_zero fun i _ ↦ by
        rcases hj0 with rfl | rfl <;> rw [p1PredDelta_out_zero R D _ (by simp), zero_mul]
    have hsumR_0 : ∀ (j0 l0 : PredIdx), l0.wt = 0 →
        ∑ i : PredIdx, pVal R (predH1 R D H) j0 i * p1PredDelta R D i l0 = 0 := fun j0 l0 hl0 ↦
      Finset.sum_eq_zero fun i _ ↦ by rw [p1PredDelta_in_wt0 R D l0 hl0, mul_zero]
    have ht0 : VClosed0 R 4 5 (p1V R (at_ R)) := VClosed0.ofC0 (c0_t R)
    have hqp0_b0 : (qpZero_pq R).b₀ = p1V R (xP R * qpK1 R - spa1 R * at_ R * aq0 R 0 -
        spb1 R * at_ R * aq1 R 0 - spa2 R * at_ R * aq0 R 1 - spb2 R * at_ R * aq1 R 1) := rfl
    have hqpI_b0 : (qpInf_pq R).b₀ = p1V R (yP R * qpK2 R - spa0 R * at_ R * aq0 R 1 -
        spb0 R * at_ R * aq1 R 1 + spa1 R * at_ R * aq0 R 2 + spb1 R * at_ R * aq1 R 2) := rfl
    have hqp0_c1 : (qpZero_pq R).c₁ = p1V R (qpK1 R * xQ R + pa1 R * at_ R * aq0R R 0 +
        pb1 R * at_ R * aq1R R 0) := rfl
    have hqpI_c1 : (qpInf_pq R).c₁ = p1V R (qpK2 R * yQ R - pa0 R * at_ R * aq0R R 1 -
        pb0 R * at_ R * aq1R R 1) := rfl
    have hqp0_c0 : (qpZero_pq R).c₀ = p1V R (-(qpS R * xQ R) - xP R * qp12 R +
        spa1 R * at_ R * aq0R R 0 + spa2 R * at_ R * aq0R R 1 +
        spb1 R * at_ R * aq1R R 0 + spb2 R * at_ R * aq1R R 1) := by
      change p1V R _ = p1V R _; congr 1
      unfold qpS qp12; simp only [add_mul, sub_mul, mul_add, neg_sub, mul_assoc]; abel
    have hqpI_c0 : (qpInf_pq R).c₀ = p1V R (qpS R * yQ R + yP R * qp12 R -
        spa0 R * at_ R * aq0R R 0 + spa1 R * at_ R * aq0R R 1 -
        spb0 R * at_ R * aq1R R 0 + spb1 R * at_ R * aq1R R 1) := by
      change p1V R _ = p1V R _; congr 1
      unfold qpS qp12; simp only [add_mul, sub_mul, mul_add, mul_assoc]; abel
    cases j with
    | p1x =>
      rw [hsumL_0 .p1x (Or.inl rfl), zero_add, np0'', one_zsmul]
      cases l with
      | r0a k =>
        rw [hsumR_0 _ _ rfl, sub_zero, val_predH1_x]
        fin_cases k
        · exact (VClosed0.ofC0 (c0_pa0 R)).closed
        · exact (VClosed0.ofC0 (c0_pa1 R)).closed
      | r0b k =>
        rw [hsumR_0 _ _ rfl, sub_zero, val_predH1_x]
        fin_cases k
        · exact (VClosed0.ofC0 (c0_pb1 R)).closed
        · exact vd_zero R
      | r0c k => rw [hsumR_0 _ _ rfl, sub_zero, val_predH1_x, vd_zero]
      | r0q k =>
        rw [hsumR_ab, val_predH1_x, val_predH1_x, val_predH1_x, val_predH1_x, val_predH1_x]
        fin_cases k
        · change (vAlg R).d H.qp0.k₁ - _ = 0
          rw [H.qp0.dk₁]; dsimp [qpZero_pq, PQNullAt.ofPath, p1PredDelta, qR0S, predQ0, predQ1]
          simp only [p1V_add, p1V_mul, zero_mul, add_zero, mul_assoc]; abel
        · change (vAlg R).d (p1V R (qpK1 R) - D.zero.p1.h₁ * p1V R (at_ R * aq1 R 0)) - _ = 0
          rw [vd_sub, p1V_d, d_qpK1, vd_mul_rcl R D.zero.p1.h₁_spec.mem
            (VClosed0.ofC0 ((c0_t R).mul (c0_aq1 R 0))).closed, D.zero.p1.dh₁]
          dsimp [p1PredDelta, qR0S, predQ0, predQ1]
          simp only [p1V_add, p1V_mul, zero_mul, add_zero, mul_assoc]; abel
        · change (vAlg R).d (p1V R (qpK2 R) - D.zero.p1.h₁ * p1V R (at_ R * aq1 R 1)) - _ = 0
          rw [vd_sub, p1V_d, d_qpK2, vd_mul_rcl R D.zero.p1.h₁_spec.mem
            (VClosed0.ofC0 ((c0_t R).mul (c0_aq1 R 1))).closed, D.zero.p1.dh₁]
          dsimp [p1PredDelta, qR0S, predQ0, predQ1]
          simp only [p1V_add, p1V_mul, zero_mul, add_zero, mul_assoc]; abel
      | r0qr k =>
        rw [hsumR_r]; simp only [val_predH1_x]
        fin_cases k
        · change (vAlg R).d H.qp0.w₁ - _ = 0
          rw [H.qp0.dw₁]
          dsimp [predH1Qx, p1PredDelta, qR0R, predQ0, predQ1]
          generalize H.qp0.k₁ = _k1; rw [hqp0_c1]
          simp only [p1V_add, p1V_mul, mul_neg, neg_neg, zero_mul, mul_zero, add_zero, sub_mul,
            mul_assoc]; abel
        · change (vAlg R).d (p1V R (qp12 R) - D.zero.p1.h₁ * p1V R (at_ R * aq1R R 0)) - _ = 0
          rw [vd_sub, p1V_d, d_qp12, vd_mul_m1 R D.zero.p1.h₁_spec.mem, D.zero.p1.dh₁,
            p1V_d, dp_c0_m R (c0_t R), dp_pA]
          dsimp [predH1Qx, p1PredDelta, qR0R, predQ0, predQ1, p1LabelBoundary]
          simp only [p1V_add, p1V_sub, p1V_mul, mul_neg, neg_neg, zero_mul, mul_zero, add_zero,
            mul_sub, sub_mul, mul_assoc]; abel
      | _ => simp [PredIdx.vert] at hjl
    | p1y =>
      rw [hsumL_0 .p1y (Or.inr rfl), zero_add, np0'', one_zsmul]
      cases l with
      | r0a k =>
        rw [hsumR_0 _ _ rfl, sub_zero, val_predH1_y]
        fin_cases k
        · exact vd_zero R
        · exact (VClosed0.ofC0 (c0_pa0 R)).closed
      | r0b k =>
        rw [hsumR_0 _ _ rfl, sub_zero, val_predH1_y]
        fin_cases k
        · exact (VClosed0.ofC0 (c0_pb0 R)).closed
        · exact (VClosed0.ofC0 (c0_pb1 R)).closed
      | r0c k => rw [hsumR_0 _ _ rfl, sub_zero, val_predH1_y, vd_zero]
      | r0q k =>
        rw [hsumR_ab]; simp only [val_predH1_y]
        fin_cases k
        · change (vAlg R).d (p1V R (qpK1 R) - D.inf.p0.h₁ * p1V R (at_ R * aq0 R 1)) - _ = 0
          rw [vd_sub, p1V_d, d_qpK1, vd_mul_rcl R D.inf.p0.h₁_spec.mem
            (VClosed0.ofC0 ((c0_t R).mul (c0_aq0 R 1))).closed, D.inf.p0.dh₁]
          dsimp [p1PredDelta, qR0S, predQ0, predQ1]
          simp only [p1V_add, p1V_mul, zero_mul, zero_add, mul_assoc]; abel
        · change (vAlg R).d (p1V R (qpK2 R) - D.inf.p0.h₁ * p1V R (at_ R * aq0 R 2)) - _ = 0
          rw [vd_sub, p1V_d, d_qpK2, vd_mul_rcl R D.inf.p0.h₁_spec.mem
            (VClosed0.ofC0 ((c0_t R).mul (c0_aq0 R 2))).closed, D.inf.p0.dh₁]
          dsimp [p1PredDelta, qR0S, predQ0, predQ1]
          simp only [p1V_add, p1V_mul, zero_mul, zero_add, mul_assoc]; abel
        · change (vAlg R).d H.qpInf.k₁ - _ = 0
          rw [H.qpInf.dk₁]; dsimp [qpInf_pq, PQNullAt.ofPath, p1PredDelta, qR0S, predQ0, predQ1]
          simp only [p1V_add, p1V_mul, zero_mul, zero_add, mul_assoc]; abel
      | r0qr k =>
        rw [hsumR_r]; simp only [val_predH1_y]
        fin_cases k
        · change (vAlg R).d (p1V R (qp12 R) - D.inf.p0.h₁ * p1V R (at_ R * aq0R R 1)) - _ = 0
          rw [vd_sub, p1V_d, d_qp12, vd_mul_m1 R D.inf.p0.h₁_spec.mem, D.inf.p0.dh₁,
            p1V_d, dp_c0_m R (c0_t R), dp_pA]
          dsimp [predH1Qy, p1PredDelta, qR0R, predQ0, predQ1, p1LabelBoundary]
          simp only [p1V_add, p1V_sub, p1V_mul, mul_neg, neg_neg, zero_mul, mul_zero, add_zero,
            mul_sub, sub_mul, mul_assoc]; abel
        · change (vAlg R).d (-H.qpInf.w₁) - _ = 0
          rw [vd_neg, H.qpInf.dw₁]
          dsimp [predH1Qy, p1PredDelta, qR0R, predQ0, predQ1]
          generalize H.qpInf.k₁ = _k1; rw [hqpI_c1]
          simp only [p1V_sub, p1V_mul, mul_neg, neg_neg, zero_mul, mul_zero, zero_add, add_zero,
            sub_mul, mul_assoc]; abel
      | _ => simp [PredIdx.vert] at hjl
    | p1r =>
      rw [hsumL_r, show PredIdx.p1r.deg = 1 from rfl, np1'', neg_one_zsmul]
      cases l with
      | r0a k =>
        rw [hsumR_0 _ _ rfl, sub_zero, val_predH1_x, val_predH1_y, val_predH1_r]
        fin_cases k
        · change p1V R (yP R) * p1V R (pa0 R) - p1V R (xP R) * 0 + -(vAlg R).d (p1V R (spa0 R)) = 0
          rw [p1V_d, dP1_spa0]; simp [p1V_mul]
        · change p1V R (yP R) * p1V R (pa1 R) - p1V R (xP R) * p1V R (pa0 R) + -(vAlg R).d (-p1V R (spa1 R)) = 0
          rw [vd_neg, p1V_d, dP1_spa1]; simp only [p1V_sub, p1V_mul]; abel
      | r0b k =>
        rw [hsumR_0 _ _ rfl, sub_zero, val_predH1_x, val_predH1_y, val_predH1_r]
        fin_cases k
        · change p1V R (yP R) * p1V R (pb1 R) - p1V R (xP R) * p1V R (pb0 R) + -(vAlg R).d (-p1V R (spb1 R)) = 0
          rw [vd_neg, p1V_d, dP1_spb1]; simp only [p1V_sub, p1V_mul]; abel
        · change p1V R (yP R) * 0 - p1V R (xP R) * p1V R (pb1 R) + -(vAlg R).d (-p1V R (spb2 R)) = 0
          rw [vd_neg, p1V_d, dP1_spb2]; simp only [p1V_mul, mul_zero]; abel
      | r0c k => rw [hsumR_0 _ _ rfl, sub_zero, val_predH1_x, val_predH1_y, val_predH1_r, vd_zero]; simp
      | r0q k =>
        rw [hsumR_ab]; simp only [val_predH1_x, val_predH1_y, val_predH1_r]
        fin_cases k
        · dsimp [predH1Qx, predH1Qy, predH1Qr, p1PredDelta, qR0S, predQ0, predQ1]
          rw [vd_sub, vd_neg, H.qp0.dk₀, vd_mul_rcl R D.inf.p0.h₀_spec.mem
            (VClosed0.ofC0 ((c0_t R).mul (c0_aq0 R 1))).closed, D.inf.p0.dh₀]
          generalize H.qp0.k₁ = _k1; rw [hqp0_b0]
          simp only [p1V_sub, p1V_mul, neg_mul, mul_sub, sub_mul, mul_assoc]; abel
        · dsimp [predH1Qx, predH1Qy, predH1Qr, p1PredDelta, qR0S, predQ0, predQ1]
          rw [vd_sub, vd_add, p1V_d, d_qpS,
            vd_mul_rcl R D.zero.p1.h₀_spec.mem (VClosed0.ofC0 ((c0_t R).mul (c0_aq1 R 0))).closed, D.zero.p1.dh₀,
            vd_mul_rcl R D.inf.p0.h₀_spec.mem (VClosed0.ofC0 ((c0_t R).mul (c0_aq0 R 2))).closed, D.inf.p0.dh₀]
          simp only [p1V_add, p1V_sub, p1V_mul, neg_mul, mul_sub, sub_mul, mul_assoc]; abel
        · dsimp [predH1Qx, predH1Qy, predH1Qr, p1PredDelta, qR0S, predQ0, predQ1]
          rw [vd_add, H.qpInf.dk₀,
            vd_mul_rcl R D.zero.p1.h₀_spec.mem (VClosed0.ofC0 ((c0_t R).mul (c0_aq1 R 1))).closed, D.zero.p1.dh₀]
          generalize H.qpInf.k₁ = _k1; rw [hqpI_b0]
          simp only [p1V_add, p1V_sub, p1V_mul, neg_mul, mul_sub, sub_mul, mul_assoc]; abel
      | r0qr k =>
        rw [hsumR_r]; simp only [val_predH1_x, val_predH1_y, val_predH1_r]
        fin_cases k
        · dsimp [predH1RRx, predH1RRy, predH1RRr, predH1Qr, p1PredDelta, qR0R, predQ0, predQ1]
          rw [vd_sub, H.qp0.dw₀, vd_mul_m2 R D.inf.p0.h₀_spec.mem, D.inf.p0.dh₀,
            p1V_d, dp_c0_m R (c0_t R), dp_pA]
          generalize H.qp0.k₀ = _k0; generalize H.qp0.w₁ = _w1; rw [hqp0_c0]
          simp only [p1LabelBoundary, p1V_add, p1V_sub, p1V_neg, p1V_mul, neg_mul, mul_neg,
            neg_neg, add_mul, sub_mul, mul_sub, mul_zero, add_zero, mul_assoc]; abel
        · dsimp [predH1RRx, predH1RRy, predH1RRr, predH1Qr, p1PredDelta, qR0R, predQ0, predQ1]
          rw [vd_add, H.qpInf.dw₀, vd_mul_m2 R D.zero.p1.h₀_spec.mem, D.zero.p1.dh₀,
            p1V_d, dp_c0_m R (c0_t R), dp_pA]
          generalize H.qpInf.k₀ = _k0; generalize H.qpInf.w₁ = _w1; rw [hqpI_c0]
          simp only [p1LabelBoundary, p1V_add, p1V_sub, p1V_mul, neg_mul, mul_neg,
            neg_neg, add_mul, sub_mul, mul_sub, mul_zero, mul_assoc]; abel
      | _ => simp [PredIdx.vert] at hjl
    | _ => simp [PredIdx.vert] at hjl
  · have hjl' : j.vert ≠ 1 ∨ l.vert ≠ 2 := by
      by_cases h1 : j.vert = 1
      · exact Or.inr fun h2 ↦ hjl ⟨h1, h2⟩
      · exact Or.inl h1
    have hL : ∑ i : PredIdx, p1PredDelta R D j i * pVal R (predH1 R D H) i l = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rcases hjl' with hj | hl
        · by_cases hi : i.vert = 1
          · rw [p1PredDelta_vert R D j i (fun h ↦ hj (h.trans hi)), zero_mul]
          · rw [val_predH1_zero R D H i l (Or.inl hi), mul_zero]
        · rw [val_predH1_zero R D H i l (Or.inr hl), mul_zero]
    have hR : ∑ i : PredIdx, pVal R (predH1 R D H) j i * p1PredDelta R D i l = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rcases hjl' with hj | hl
        · rw [val_predH1_zero R D H j i (Or.inl hj), zero_mul]
        · by_cases hi : i.vert = 2
          · rw [p1PredDelta_vert R D i l (fun h ↦ hl (h.symm.trans hi)), mul_zero]
          · rw [val_predH1_zero R D H j i (Or.inr hi), zero_mul]
    rw [hL, hR, val_predH1_zero R D H j l hjl', vd_zero, smul_zero, add_zero, sub_self]

end PredH

/-! ## Section 4: Relation 4 (`q̃ t α̃ = β̃ t p̃`) — only `predRel4` is nonzero; `4S = 4U = 4W = 0` -/

section PredRel4

variable (R : Type) [CommRing R]

def r4X (D : PredData R) (R4 : PredRel4Data R D) : Fin 4 → (vAlg R).A
  | 0 => -R4.r40.k₁
  | 1 => p1V R (ar4 R 0) - D.zero.n.h₁ * p1V R (at_ R * aq1 R 0) - D.zero.p1.h₁ * p1V R (at_ R * aZ R 0)
  | 2 => p1V R (ar4 R 1) - D.zero.n.h₁ * p1V R (at_ R * aq1 R 1) - D.zero.p1.h₁ * p1V R (at_ R * aZ R 1)
  | 3 => p1V R (ar4 R 2) - D.zero.n.h₁ * p1V R (at_ R * aq1 R 2) - D.zero.p1.h₁ * p1V R (at_ R * aZ R 2)

def r4Y (D : PredData R) (R4 : PredRel4Data R D) : Fin 4 → (vAlg R).A
  | 0 => p1V R (ar4 R 0) - D.inf.m.h₁ * p1V R (at_ R * aq0 R 0) + D.inf.p0.h₁ * p1V R (at_ R * aV R 1)
  | 1 => p1V R (ar4 R 1) - D.inf.m.h₁ * p1V R (at_ R * aq0 R 1) + D.inf.p0.h₁ * p1V R (at_ R * aV R 2)
  | 2 => p1V R (ar4 R 2) - D.inf.m.h₁ * p1V R (at_ R * aq0 R 2) + D.inf.p0.h₁ * p1V R (at_ R * aV R 3)
  | 3 => R4.r4Inf.k₁

def r4R (D : PredData R) (R4 : PredRel4Data R D) : Fin 4 → (vAlg R).A
  | 0 => R4.r40.k₀ - D.inf.m.h₀ * p1V R (at_ R * aq0 R 0) + D.inf.p0.h₀ * p1V R (at_ R * aV R 1)
  | 1 => p1V R (ar4U R 0) + D.zero.n.h₀ * p1V R (at_ R * aq1 R 0) + D.zero.p1.h₀ * p1V R (at_ R * aZ R 0) -
      D.inf.m.h₀ * p1V R (at_ R * aq0 R 1) + D.inf.p0.h₀ * p1V R (at_ R * aV R 2)
  | 2 => p1V R (ar4U R 1) + D.zero.n.h₀ * p1V R (at_ R * aq1 R 1) + D.zero.p1.h₀ * p1V R (at_ R * aZ R 1) -
      D.inf.m.h₀ * p1V R (at_ R * aq0 R 2) + D.inf.p0.h₀ * p1V R (at_ R * aV R 3)
  | 3 => R4.r4Inf.k₀ + D.zero.n.h₀ * p1V R (at_ R * aq1 R 2) + D.zero.p1.h₀ * p1V R (at_ R * aZ R 2)

def r4XR (D : PredData R) (R4 : PredRel4Data R D) : Fin 3 → (vAlg R).A
  | 0 => -R4.r40.w₁
  | 1 => -p1V R (ar4S R 0) - D.zero.n.h₁ * p1V R (at_ R * aq1R R 0) - D.zero.p1.h₁ * p1V R (at_ R * aZR R 0)
  | 2 => -p1V R (ar4S R 1) - D.zero.n.h₁ * p1V R (at_ R * aq1R R 1) - D.zero.p1.h₁ * p1V R (at_ R * aZR R 1)

def r4YR (D : PredData R) (R4 : PredRel4Data R D) : Fin 3 → (vAlg R).A
  | 0 => -p1V R (ar4S R 0) - D.inf.m.h₁ * p1V R (at_ R * aq0R R 0) + D.inf.p0.h₁ * p1V R (at_ R * aVR R 1)
  | 1 => -p1V R (ar4S R 1) - D.inf.m.h₁ * p1V R (at_ R * aq0R R 1) + D.inf.p0.h₁ * p1V R (at_ R * aVR R 2)
  | 2 => -R4.r4Inf.w₁

def r4RR (D : PredData R) (R4 : PredRel4Data R D) : Fin 3 → (vAlg R).A
  | 0 => -R4.r40.w₀ - D.inf.m.h₀ * p1V R (at_ R * aq0R R 0) + D.inf.p0.h₀ * p1V R (at_ R * aVR R 1)
  | 1 => p1V R (pA R .rel4W rfl) + D.zero.n.h₀ * p1V R (at_ R * aq1R R 0) + D.zero.p1.h₀ * p1V R (at_ R * aZR R 0) -
      D.inf.m.h₀ * p1V R (at_ R * aq0R R 1) + D.inf.p0.h₀ * p1V R (at_ R * aVR R 2)
  | 2 => R4.r4Inf.w₀ + D.zero.n.h₀ * p1V R (at_ R * aq1R R 1) + D.zero.p1.h₀ * p1V R (at_ R * aZR R 1)

/-- The predecessor relation-4 homotopy `rel4̃ k` (`k : Fin 3`, `6 ⟶ 1`, deg `-1`). -/
def predRel4 (D : PredData R) (R4 : PredRel4Data R D) (k : Fin 3) : PMat R D :=
  mkP1Mat R D .q0x (r4X R D R4 k.castSucc) (r4Y R D R4 k.castSucc) (r4R R D R4 k.castSucc) +
  mkP1Mat R D .q0y (r4X R D R4 k.succ) (r4Y R D R4 k.succ) (r4R R D R4 k.succ) +
  mkP1Mat R D .q0r (r4XR R D R4 k) (r4YR R D R4 k) (r4RR R D R4 k)

/-- Target `lhs4̃ k` for the predecessor model (`k : Fin 3`, `6 ⟶ 1`, deg `0`). -/
def predLhs4 (D : PredData R) (k : Fin 3) : PMat R D :=
  (predM R D * predT R D * predQ0Mat R D k + predN R D * predT R D * predQ1Mat R D k) -
  (predPa0 R D * predT R D * predVMat R D k.castSucc + predPa1 R D * predT R D * predVMat R D k.succ) +
  (predPb0 R D * predT R D * predZMat R D k.castSucc + predPb1 R D * predT R D * predZMat R D k.succ)

/-- Target `corrU4̃ k` for the predecessor model (`k : Fin 2`, `6 ⟶ 0`, deg `-1`). -/
def predCorrU4 (D : PredData R) (k : Fin 2) : PMat R D :=
  (predMR R D false * predT R D * predQ0Mat R D k.castSucc - predMR R D true * predT R D * predQ0Mat R D k.succ +
    predNR R D false * predT R D * predQ1Mat R D k.castSucc - predNR R D true * predT R D * predQ1Mat R D k.succ) -
  (predSpa0 R D * predT R D * predVMat R D k.castSucc.castSucc -
    predSpa1 R D * predT R D * predVMat R D k.castSucc.succ -
    predSpa2 R D * predT R D * predVMat R D k.succ.succ) +
  (predSpb0 R D * predT R D * predZMat R D k.castSucc.castSucc -
    predSpb1 R D * predT R D * predZMat R D k.castSucc.succ -
    predSpb2 R D * predT R D * predZMat R D k.succ.succ)

private lemma r4X_spec (D : PredData R) (R4 : PredRel4Data R D) (j : Fin 4) :
    VSpec R 1 6 (-1) (r4X R D R4 j) := by
  fin_cases j
  · exact R4.r40.k₁_spec.neg
  · exact ((VSpec.ofHS (HasSpec.ofLabel R (.rel4 0) rfl)).sub ((D.zero.n.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 0)))).cast_deg (by ring))).sub
      ((D.zero.p1.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aZ R 0)))).cast_deg (by ring))
  · exact ((VSpec.ofHS (HasSpec.ofLabel R (.rel4 1) rfl)).sub ((D.zero.n.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 1)))).cast_deg (by ring))).sub
      ((D.zero.p1.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aZ R 1)))).cast_deg (by ring))
  · exact ((VSpec.ofHS (HasSpec.ofLabel R (.rel4 2) rfl)).sub ((D.zero.n.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 2)))).cast_deg (by ring))).sub
      ((D.zero.p1.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aZ R 2)))).cast_deg (by ring))

private lemma r4Y_spec (D : PredData R) (R4 : PredRel4Data R D) (j : Fin 4) :
    VSpec R 1 6 (-1) (r4Y R D R4 j) := by
  fin_cases j
  · exact ((VSpec.ofHS (HasSpec.ofLabel R (.rel4 0) rfl)).sub ((D.inf.m.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 0)))).cast_deg (by ring))).add
      ((D.inf.p0.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aV R 1)))).cast_deg (by ring))
  · exact ((VSpec.ofHS (HasSpec.ofLabel R (.rel4 1) rfl)).sub ((D.inf.m.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 1)))).cast_deg (by ring))).add
      ((D.inf.p0.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aV R 2)))).cast_deg (by ring))
  · exact ((VSpec.ofHS (HasSpec.ofLabel R (.rel4 2) rfl)).sub ((D.inf.m.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2)))).cast_deg (by ring))).add
      ((D.inf.p0.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aV R 3)))).cast_deg (by ring))
  · exact R4.r4Inf.k₁_spec

private lemma r4R_spec (D : PredData R) (R4 : PredRel4Data R D) (j : Fin 4) :
    VSpec R 0 6 (-2) (r4R R D R4 j) := by
  fin_cases j
  · exact (R4.r40.k₀_spec.sub ((D.inf.m.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 0)))).cast_deg (by ring))).add
      ((D.inf.p0.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aV R 1)))).cast_deg (by ring))
  · exact ((((VSpec.ofHS (HasSpec.ofLabel R (.rel4U 0) rfl)).add ((D.zero.n.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 0)))).cast_deg (by ring))).add
      ((D.zero.p1.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aZ R 0)))).cast_deg (by ring))).sub
      ((D.inf.m.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 1)))).cast_deg (by ring))).add
      ((D.inf.p0.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aV R 2)))).cast_deg (by ring))
  · exact ((((VSpec.ofHS (HasSpec.ofLabel R (.rel4U 1) rfl)).add ((D.zero.n.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 1)))).cast_deg (by ring))).add
      ((D.zero.p1.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aZ R 1)))).cast_deg (by ring))).sub
      ((D.inf.m.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2)))).cast_deg (by ring))).add
      ((D.inf.p0.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aV R 3)))).cast_deg (by ring))
  · exact (R4.r4Inf.k₀_spec.add ((D.zero.n.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 2)))).cast_deg (by ring))).add
      ((D.zero.p1.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aZ R 2)))).cast_deg (by ring))

private lemma r4XR_spec (D : PredData R) (R4 : PredRel4Data R D) (k : Fin 3) :
    VSpec R 1 7 (-2) (r4XR R D R4 k) := by
  have ht := (c0_t (withPin := true) R).spec
  fin_cases k
  · exact R4.r40.w₁_spec.neg
  · exact ((VSpec.ofHS (HasSpec.ofLabel R (.rel4S 0) rfl)).neg.sub ((D.zero.n.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 1 0) rfl)))).cast_deg (by ring))).sub
      ((D.zero.p1.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.vzR 1 0) rfl)))).cast_deg (by ring))
  · exact ((VSpec.ofHS (HasSpec.ofLabel R (.rel4S 1) rfl)).neg.sub ((D.zero.n.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 1 1) rfl)))).cast_deg (by ring))).sub
      ((D.zero.p1.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.vzR 1 1) rfl)))).cast_deg (by ring))

private lemma r4YR_spec (D : PredData R) (R4 : PredRel4Data R D) (k : Fin 3) :
    VSpec R 1 7 (-2) (r4YR R D R4 k) := by
  have ht := (c0_t (withPin := true) R).spec
  fin_cases k
  · exact ((VSpec.ofHS (HasSpec.ofLabel R (.rel4S 0) rfl)).neg.sub ((D.inf.m.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 0 0) rfl)))).cast_deg (by ring))).add
      ((D.inf.p0.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.vzR 0 1) rfl)))).cast_deg (by ring))
  · exact ((VSpec.ofHS (HasSpec.ofLabel R (.rel4S 1) rfl)).neg.sub ((D.inf.m.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 0 1) rfl)))).cast_deg (by ring))).add
      ((D.inf.p0.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.vzR 0 2) rfl)))).cast_deg (by ring))
  · exact R4.r4Inf.w₁_spec.neg

private lemma r4RR_spec (D : PredData R) (R4 : PredRel4Data R D) (k : Fin 3) :
    VSpec R 0 7 (-3) (r4RR R D R4 k) := by
  have ht := (c0_t (withPin := true) R).spec
  fin_cases k
  · exact (R4.r40.w₀_spec.neg.sub ((D.inf.m.h₀_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 0 0) rfl)))).cast_deg (by ring))).add
      ((D.inf.p0.h₀_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.vzR 0 1) rfl)))).cast_deg (by ring))
  · exact ((((VSpec.ofHS (HasSpec.ofLabel R .rel4W rfl)).add ((D.zero.n.h₀_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 1 0) rfl)))).cast_deg (by ring))).add
      ((D.zero.p1.h₀_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.vzR 1 0) rfl)))).cast_deg (by ring))).sub
      ((D.inf.m.h₀_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 0 1) rfl)))).cast_deg (by ring))).add
      ((D.inf.p0.h₀_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.vzR 0 2) rfl)))).cast_deg (by ring))
  · exact (R4.r4Inf.w₀_spec.add ((D.zero.n.h₀_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 1 1) rfl)))).cast_deg (by ring))).add
      ((D.zero.p1.h₀_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.vzR 1 1) rfl)))).cast_deg (by ring))

lemma predRel4_mem (D : PredData R) (R4 : PredRel4Data R D) (k : Fin 3) :
    predRel4 R D R4 k ∈ TwistEnd.gr (p1PredData R D) (-1) := by
  have hm : ∀ (s : PredIdx) (fx fy sr : (vAlg R).A),
      VSpec R 1 s.base (-1 + s.deg) fx → VSpec R 1 s.base (-1 + s.deg) fy →
      VSpec R 0 s.base (-1 + s.deg - 1) sr →
      mkP1Mat R D s fx fy sr ∈ TwistEnd.gr (p1PredData R D) (-1) := fun s fx fy sr hx hy hr ↦
    Submodule.add_mem _ (Submodule.add_mem _
      (pSingle_mem_spec R (D := D) (a := .p1x) (b := s) (m := -1) hx (by simp))
      (pSingle_mem_spec R (D := D) (a := .p1y) (b := s) (m := -1) hy (by simp)))
      (pSingle_mem_spec R (D := D) (a := .p1r) (b := s) (m := -1) hr (by simp [PredIdx.deg]))
  exact Submodule.add_mem _ (Submodule.add_mem _
    (hm .q0x _ _ _ ((r4X_spec R D R4 _).cast_deg (by decide)) ((r4Y_spec R D R4 _).cast_deg (by decide)) ((r4R_spec R D R4 _).cast_deg (by decide)))
    (hm .q0y _ _ _ ((r4X_spec R D R4 _).cast_deg (by decide)) ((r4Y_spec R D R4 _).cast_deg (by decide)) ((r4R_spec R D R4 _).cast_deg (by decide))))
    (hm .q0r _ _ _ ((r4XR_spec R D R4 _).cast_deg (by decide)) ((r4YR_spec R D R4 _).cast_deg (by decide)) ((r4RR_spec R D R4 _).cast_deg (by decide)))

private lemma val_mkP1_t_mkQ (D : PredData R) {fx fy sr : (vAlg R).A} {f : PredQIdx → (vAlg R).A}
    (hfx : VSpec R 1 4 0 fx) (hfy : VSpec R 1 4 0 fy) (hsr : VSpec R 0 4 (-1) sr)
    (hf : VSpec R 5 6 0 (f .q0x) ∧ VSpec R 5 6 0 (f .q0y) ∧ VSpec R 5 7 (-1) (f .q0r))
    (j l : PredIdx) :
    pVal R (mkP1Mat R D .e fx fy sr * predT R D * mkQMat R D f) j l =
      (match j with | .p1x => fx | .p1y => fy | .p1r => sr | _ => 0) * p1V R (at_ R) *
      (match l with | .q0x => f .q0x | .q0y => f .q0y | .q0r => -f .q0r | _ => 0) := by
  have ht : VSpec R 4 5 0 (p1V R (at_ R)) := VSpec.ofC0 (c0_t (withPin := true) R)
  have h1 : ∀ (a b : PredIdx) (x y : (vAlg R).A) (va vb : Fin 8) (qa qb : ℤ),
      a.base = va → b.base = vb → VSpec R va 4 qa x → VSpec R 5 vb qb y →
      pVal R (pSingle R (D := D) a .e x * predT R D * pSingle R .h b y) j l =
        if j = a ∧ l = b then x * p1V R (at_ R) * y else 0 := fun a b x y va vb _ _ ha hb hx hy ↦ by
    unfold predT
    rw [pSingle_mul, ite_eq_left rfl, hx.right, pSingle_mul, ite_eq_left rfl,
      mul_assoc (x * p1V R (at_ R)), show eV R PredIdx.h.base * y = y from hy.left,
      val_pSingle, ha, hb, ← mul_assoc, ← mul_assoc, hx.left, mul_assoc, mul_assoc,
      hy.right, ← mul_assoc]
  unfold mkP1Mat mkQMat
  simp only [add_mul, mul_add, pVal_add,
    h1 .p1x .q0x _ _ 1 6 0 0 rfl rfl hfx hf.1,
    h1 .p1x .q0y _ _ 1 6 0 0 rfl rfl hfx hf.2.1,
    h1 .p1x .q0r _ _ 1 7 0 (-1) rfl rfl hfx hf.2.2.neg,
    h1 .p1y .q0x _ _ 1 6 0 0 rfl rfl hfy hf.1,
    h1 .p1y .q0y _ _ 1 6 0 0 rfl rfl hfy hf.2.1,
    h1 .p1y .q0r _ _ 1 7 0 (-1) rfl rfl hfy hf.2.2.neg,
    h1 .p1r .q0x _ _ 0 6 (-1) 0 rfl rfl hsr hf.1,
    h1 .p1r .q0y _ _ 0 6 (-1) 0 rfl rfl hsr hf.2.1,
    h1 .p1r .q0r _ _ 0 7 (-1) (-1) rfl rfl hsr hf.2.2.neg]
  cases j with
  | p1x => cases l <;> simp
  | p1y => cases l <;> simp
  | p1r => cases l <;> simp
  | _ => simp

private lemma val_predRel4 (D : PredData R) (R4 : PredRel4Data R D) (k : Fin 3) (j l : PredIdx) :
    pVal R (predRel4 R D R4 k) j l = match j, l with
      | .p1x, .q0x => r4X R D R4 k.castSucc | .p1y, .q0x => r4Y R D R4 k.castSucc | .p1r, .q0x => r4R R D R4 k.castSucc
      | .p1x, .q0y => r4X R D R4 k.succ | .p1y, .q0y => r4Y R D R4 k.succ | .p1r, .q0y => r4R R D R4 k.succ
      | .p1x, .q0r => r4XR R D R4 k | .p1y, .q0r => r4YR R D R4 k | .p1r, .q0r => r4RR R D R4 k
      | _, _ => 0 := by
  unfold predRel4 mkP1Mat
  have hx := r4X_spec R D R4; have hy := r4Y_spec R D R4; have hr := r4R_spec R D R4
  have hxr := r4XR_spec R D R4; have hyr := r4YR_spec R D R4; have hrr := r4RR_spec R D R4
  simp only [pVal_add, val_pSingle, PredIdx.base,
    (hx _).left, (hx _).right, (hy _).left, (hy _).right, (hr _).left, (hr _).right,
    (hxr _).left, (hxr _).right, (hyr _).left, (hyr _).right, (hrr _).left, (hrr _).right]
  cases j with
  | p1x => cases l <;> simp
  | p1y => cases l <;> simp
  | p1r => cases l <;> simp
  | _ => simp

/-- `rel4S̃ k = 0` strictly: `predRel4 k * predYQ - predRel4 (k+1) * predXQ = 0`. -/
lemma predRel4S_eq (D : PredData R) (R4 : PredRel4Data R D) (k : Fin 2) :
    predRel4 R D R4 k.castSucc * predYQ R D - predRel4 R D R4 k.succ * predXQ R D = 0 := by
  have h : ∀ (M : PMat R D) (q : PredIdx), q.base = 6 → (∀ j, pVal R M j q * eV R 6 = pVal R M j q) →
      ∀ j l, pVal R (M * pSingle R (D := D) q .q1 (eV R 6)) j l = if l = .q1 then pVal R M j q else 0 :=
    fun M q hq hR j l ↦ by
      change ∑ i : PredIdx, pVal R M j i * pVal R (pSingle R (D := D) q .q1 (eV R 6)) i l = _
      rw [Finset.sum_eq_single q (fun i _ hi ↦ by rw [val_pSingle, ite_eq_right (fun h ↦ hi h.1), mul_zero]) (by simp),
        val_pSingle, hq, show PredIdx.q1.base = 6 from rfl, eV_idem, eV_idem]
      by_cases hl : l = .q1
      · subst hl; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, hR j]
      · rw [ite_eq_right (fun h ↦ hl h.2), ite_eq_right hl, mul_zero]
  refine sub_eq_zero.mpr (pVal_ext R fun j l ↦ ?_)
  unfold predYQ predXQ
  rw [h (predRel4 R D R4 k.castSucc) .q0y rfl (fun j ↦ by
        rw [val_predRel4]; cases j with
        | p1x => exact (r4X_spec R D R4 _).right | p1y => exact (r4Y_spec R D R4 _).right
        | p1r => exact (r4R_spec R D R4 _).right | _ => exact zero_mul _),
    h (predRel4 R D R4 k.succ) .q0x rfl (fun j ↦ by
        rw [val_predRel4]; cases j with
        | p1x => exact (r4X_spec R D R4 _).right | p1y => exact (r4Y_spec R D R4 _).right
        | p1r => exact (r4R_spec R D R4 _).right | _ => exact zero_mul _)]
  by_cases hl : l = .q1
  · subst hl; simp only [↓reduceIte, val_predRel4]
    cases j with
    | p1x | p1y | p1r => fin_cases k <;> rfl
    | _ => rfl
  · rw [ite_eq_right hl, ite_eq_right hl]

/-- `rel4Ũ k = 0` strictly: `predYP * predRel4 k - predXP * predRel4 (k+1) - predCorrU4 k = 0`. -/
lemma predRel4U_eq (D : PredData R) (R4 : PredRel4Data R D) (k : Fin 2) :
    predYP R D * predRel4 R D R4 k.castSucc - predXP R D * predRel4 R D R4 k.succ - predCorrU4 R D k = 0 := by
  have ht : VSpec R 4 5 0 (p1V R (at_ R)) := VSpec.ofC0 (c0_t (withPin := true) R)
  have hmul : ∀ (s : (vAlg R).A) (q : ℤ) (hs : VSpec R 1 4 q s) (f : PredQIdx → (vAlg R).A)
      (hf : VSpec R 5 6 0 (f .q0x) ∧ VSpec R 5 6 0 (f .q0y) ∧ VSpec R 5 7 (-1) (f .q0r)),
      pSingle R (D := D) .p0 .e s * predT R D * mkQMat R D f =
        pSingle R .p0 .q0x (s * (p1V R (at_ R) * f .q0x)) +
        pSingle R .p0 .q0y (s * (p1V R (at_ R) * f .q0y)) +
        pSingle R .p0 .q0r (-(s * (p1V R (at_ R) * f .q0r))) := fun s q hs f hf ↦ by
    unfold predT mkQMat
    simp only [mul_add, pSingle_mul, PredIdx.base, ↓reduceIte, hs.right, ht.right, mul_neg, mul_assoc]
  have hL : ∀ (M : PMat R D) (p : PredIdx), p.base = 1 → (∀ l, eV R 1 * pVal R M p l = pVal R M p l) →
      ∀ j l, pVal R (pSingle R (D := D) .p0 p (eV R 1) * M) j l = if j = .p0 then pVal R M p l else 0 :=
    fun M p hp hLp j l ↦ by
      change ∑ i : PredIdx, pVal R (pSingle R (D := D) .p0 p (eV R 1)) j i * pVal R M i l = _
      rw [Finset.sum_eq_single p (fun i _ hi ↦ by simp [val_pSingle, hi]) (by simp),
        val_pSingle, hp, PredIdx.base, eV_idem, eV_idem]
      by_cases hj : j = .p0
      · subst hj; simp [hLp l]
      · simp [hj]
  refine sub_eq_zero.mpr (pVal_ext R fun j l ↦ ?_)
  rw [pVal_sub]
  unfold predYP predXP predCorrU4 predMR predNR predSpa0 predSpa1 predSpa2 predSpb0 predSpb1 predSpb2
    predQ0Mat predQ1Mat predVMat predZMat
  simp only [zero_mul, sub_zero, zero_sub, neg_zero]
  rw [hmul _ _ D.inf.m.h₁_spec _ (predQ0_spec R D.zero _),
    hmul _ _ D.zero.n.h₁_spec _ (predQ1_spec R D.inf _),
    hmul _ _ D.inf.p0.h₁_spec _ (predV_spec R D.zero _),
    hmul _ _ D.zero.p1.h₁_spec _ (predZ_spec R D.inf _)]
  rw [hL _ .p1y rfl (fun l ↦ by rw [val_predRel4]; cases l <;> simp [(r4Y_spec R D R4 _).left, (r4YR_spec R D R4 _).left]),
    hL _ .p1x rfl (fun l ↦ by rw [val_predRel4]; cases l <;> simp [(r4X_spec R D R4 _).left, (r4XR_spec R D R4 _).left])]
  by_cases hj : j = .p0
  · subst hj
    simp only [↓reduceIte, val_predRel4, pVal_add, pVal_sub, pVal_neg, val_pSingle, PredIdx.base,
      true_and, reduceCtorEq, false_and, add_zero, zero_add]
    have hl : ∀ (s : (vAlg R).A) (q : ℤ) (hs : VSpec R 1 4 q s) (f : (vAlg R).A) (v : Fin 8) (qf : ℤ)
        (hf : VSpec R 5 v qf f), eV R 1 * (s * (p1V R (at_ R) * f)) * eV R v = s * (p1V R (at_ R) * f) :=
      fun s _ hs f v _ hf ↦ by rw [← mul_assoc, hs.left, mul_assoc, mul_assoc, hf.right]
    have hln : ∀ (s : (vAlg R).A) (q : ℤ) (hs : VSpec R 1 4 q s) (f : (vAlg R).A) (v : Fin 8) (qf : ℤ)
        (hf : VSpec R 5 v qf f), eV R 1 * -(s * (p1V R (at_ R) * f)) * eV R v = -(s * (p1V R (at_ R) * f)) :=
      fun s _ hs f v _ hf ↦ by rw [mul_neg, neg_mul, hl s _ hs f v _ hf]
    fin_cases k <;> (cases l with
      | q0x =>
        rw [hl _ _ D.inf.m.h₁_spec _ 6 0 (predQ0_spec R D.zero _).1,
          hl _ _ D.zero.n.h₁_spec _ 6 0 (predQ1_spec R D.inf _).1,
          hl _ _ D.inf.p0.h₁_spec _ 6 0 (predV_spec R D.zero _).1,
          hl _ _ D.zero.p1.h₁_spec _ 6 0 (predZ_spec R D.inf _).1]
        dsimp [r4X, r4Y, predQ0, predQ1, predV, predZ]; simp only [p1V_mul]; abel
      | q0y =>
        rw [hl _ _ D.inf.m.h₁_spec _ 6 0 (predQ0_spec R D.zero _).2.1,
          hl _ _ D.zero.n.h₁_spec _ 6 0 (predQ1_spec R D.inf _).2.1,
          hl _ _ D.inf.p0.h₁_spec _ 6 0 (predV_spec R D.zero _).2.1,
          hl _ _ D.zero.p1.h₁_spec _ 6 0 (predZ_spec R D.inf _).2.1]
        dsimp [r4X, r4Y, predQ0, predQ1, predV, predZ]; simp only [p1V_mul]; abel
      | q0r =>
        rw [hln _ _ D.inf.m.h₁_spec _ 7 (-1) (predQ0_spec R D.zero _).2.2,
          hln _ _ D.zero.n.h₁_spec _ 7 (-1) (predQ1_spec R D.inf _).2.2,
          hln _ _ D.inf.p0.h₁_spec _ 7 (-1) (predV_spec R D.zero _).2.2,
          hln _ _ D.zero.p1.h₁_spec _ 7 (-1) (predZ_spec R D.inf _).2.2]
        dsimp [r4XR, r4YR, predQ0, predQ1, predV, predZ]; simp only [mul_neg, neg_neg, p1V_mul]; abel
      | _ => simp)
  · simp [hj, pVal_add, pVal_sub, pVal_neg, val_pSingle]

set_option maxHeartbeats 800000 in
/-- `pD (predRel4 R D R4 k) = predLhs4 R D k`. -/
lemma pD_predRel4 (D : PredData R) (R4 : PredRel4Data R D) (k : Fin 3) :
    pD R (predRel4 R D R4 k) = predLhs4 R D k := by
  have ht := (c0_t (withPin := true) R).spec
  refine pVal_ext R fun j l ↦ ?_
  rw [val_pD_homog R (predRel4_mem R D R4 k) j l, npm1'', neg_one_zsmul, sub_neg_eq_add]
  have hsL : ∑ i : PredIdx, p1PredDelta R D j i * pVal R (predRel4 R D R4 k) i l =
      if j = .p1r then p1V R (yP R) * pVal R (predRel4 R D R4 k) .p1x l -
        p1V R (xP R) * pVal R (predRel4 R D R4 k) .p1y l else 0 := by
    by_cases hj : j = .p1r
    · subst hj; rw [ite_eq_left rfl, Finset.sum_eq_add .p1x .p1y (by decide) _ (by simp) (by simp)]
      · change p1V R (yP R) * _ + (-p1V R (xP R)) * _ = _; rw [neg_mul]; abel
      · intro i _ hi; rw [val_predRel4]; cases i <;> first | exact absurd rfl hi.1 | exact absurd rfl hi.2 | simp [p1PredDelta]
    · rw [ite_eq_right hj]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [val_predRel4]; cases i with
        | p1x => rw [show p1PredDelta R D j .p1x = 0 by
            by_cases hv : j.vert = 1
            · cases j <;> first | exact absurd rfl hj | rfl | simp [PredIdx.vert] at hv
            · exact p1PredDelta_vert R D j .p1x hv, zero_mul]
        | p1y => rw [show p1PredDelta R D j .p1y = 0 by
            by_cases hv : j.vert = 1
            · cases j <;> first | exact absurd rfl hj | rfl | simp [PredIdx.vert] at hv
            · exact p1PredDelta_vert R D j .p1y hv, zero_mul]
        | p1r => rw [p1PredDelta_in_wt0 R D .p1r rfl, zero_mul]
        | _ => simp
  have hsR : ∀ j0 : PredIdx, ∑ i : PredIdx, pVal R (predRel4 R D R4 k) j0 i * p1PredDelta R D i l =
      if l = .q0r then pVal R (predRel4 R D R4 k) j0 .q0x * p1V R (yQ R) -
        pVal R (predRel4 R D R4 k) j0 .q0y * p1V R (xQ R) else 0 := fun j0 ↦ by
    clear hsL
    by_cases hl : l = .q0r
    · subst hl; rw [ite_eq_left rfl, Finset.sum_eq_add .q0x .q0y (by decide) _ (by simp) (by simp)]
      · change _ * p1V R (yQ R) + _ * (-p1V R (xQ R)) = _; rw [mul_neg]; abel
      · intro i _ hi; rw [val_predRel4]; cases i <;> first | exact absurd rfl hi.1 | exact absurd rfl hi.2 | simp [p1PredDelta]
    · rw [ite_eq_right hl]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [val_predRel4]; cases i with
        | q0x => rw [show p1PredDelta R D .q0x l = 0 by cases l <;> first | exact absurd rfl hl | rfl, mul_zero]
        | q0y => rw [show p1PredDelta R D .q0y l = 0 by cases l <;> first | exact absurd rfl hl | rfl, mul_zero]
        | q0r => rw [p1PredDelta_out_zero R D .q0r (by simp), mul_zero]
        | _ => simp
  have hdx : ∀ r : Fin 4, (vAlg R).d (r4X R D R4 r) = match r with
      | 0 => p1V R (aM R * at_ R) * D.zero.q0.h₆ - p1V R (pa0 R * at_ R) * D.zero.v.h₆ -
          p1V R (pa1 R * at_ R * aV R 0) + p1V R (pb1 R * at_ R * aZ R 0)
      | 1 => p1V R (aM R * at_ R * aq0 R 0 - pa0 R * at_ R * aV R 0 - pa1 R * at_ R * aV R 1 + pb1 R * at_ R * aZ R 1)
      | 2 => p1V R (aM R * at_ R * aq0 R 1 - pa0 R * at_ R * aV R 1 - pa1 R * at_ R * aV R 2 + pb1 R * at_ R * aZ R 2)
      | 3 => p1V R (aM R * at_ R * aq0 R 2 - pa0 R * at_ R * aV R 2 - pa1 R * at_ R * aV R 3 + pb1 R * at_ R * aZ R 3) := fun r ↦ by
    fin_cases r
    · change (vAlg R).d (-R4.r40.k₁) = _; rw [vd_neg, R4.r40.dk₁]
      dsimp [rel4Zero_pq, PQNullAt.ofPath]; simp only [p1V_add, p1V_neg, p1V_mul, mul_assoc]; abel
    all_goals
      change (vAlg R).d (p1V R (ar4 R _) - D.zero.n.h₁ * p1V R (at_ R * aq1 R _) - D.zero.p1.h₁ * p1V R (at_ R * aZ R _)) = _
      rw [vd_sub, vd_sub, p1V_d, dp_pA,
        vd_mul_rcl R D.zero.n.h₁_spec.mem (VClosed0.ofC0 ((c0_t R).mul (c0_aq1 R _))).closed, D.zero.n.dh₁,
        vd_mul_rcl R D.zero.p1.h₁_spec.mem (VClosed0.ofC0 ((c0_t R).mul (c0_aZ R _))).closed, D.zero.p1.dh₁]
      simp only [p1LabelBoundary, lhs4, Fin.castSucc_zero, Fin.castSucc_one,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).castSucc = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
        p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel
  have hdy : ∀ r : Fin 4, (vAlg R).d (r4Y R D R4 r) = match r with
      | 0 => p1V R (aN R * at_ R * aq1 R 0 - pa0 R * at_ R * aV R 0 + pb0 R * at_ R * aZ R 0 + pb1 R * at_ R * aZ R 1)
      | 1 => p1V R (aN R * at_ R * aq1 R 1 - pa0 R * at_ R * aV R 1 + pb0 R * at_ R * aZ R 1 + pb1 R * at_ R * aZ R 2)
      | 2 => p1V R (aN R * at_ R * aq1 R 2 - pa0 R * at_ R * aV R 2 + pb0 R * at_ R * aZ R 2 + pb1 R * at_ R * aZ R 3)
      | 3 => p1V R (aN R * at_ R) * D.inf.q1.h₆ - p1V R (pa0 R * at_ R * aV R 3) +
          p1V R (pb0 R * at_ R * aZ R 3) + p1V R (pb1 R * at_ R) * D.inf.z.h₆ := fun r ↦ by
    fin_cases r
    case «3» =>
      change (vAlg R).d R4.r4Inf.k₁ = _; rw [R4.r4Inf.dk₁]
      dsimp [rel4Inf_pq, PQNullAt.ofPath]; simp only [p1V_add, p1V_neg, p1V_mul, mul_assoc]; abel
    all_goals
      change (vAlg R).d (p1V R (ar4 R _) - D.inf.m.h₁ * p1V R (at_ R * aq0 R _) + D.inf.p0.h₁ * p1V R (at_ R * aV R _)) = _
      rw [vd_add, vd_sub, p1V_d, dp_pA,
        vd_mul_rcl R D.inf.m.h₁_spec.mem (VClosed0.ofC0 ((c0_t R).mul (c0_aq0 R _))).closed, D.inf.m.dh₁,
        vd_mul_rcl R D.inf.p0.h₁_spec.mem (VClosed0.ofC0 ((c0_t R).mul (c0_aV R _))).closed, D.inf.p0.dh₁]
      simp only [p1LabelBoundary, lhs4, Fin.castSucc_zero, Fin.castSucc_one,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).castSucc = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
        p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel
  have hdr : ∀ r : Fin 4, p1V R (yP R) * r4X R D R4 r - p1V R (xP R) * r4Y R D R4 r - (vAlg R).d (r4R R D R4 r) = match r with
      | 0 => p1V R (aMR R false * at_ R) * D.zero.q0.h₆ - p1V R (aNR R true * at_ R * aq1 R 0) -
          p1V R (spa0 R * at_ R) * D.zero.v.h₆ + p1V R (spa1 R * at_ R * aV R 0) -
          p1V R (spb1 R * at_ R * aZ R 0) - p1V R (spb2 R * at_ R * aZ R 1)
      | 1 => p1V R (aMR R false * at_ R * aq0 R 0 - aNR R true * at_ R * aq1 R 1 -
          spa0 R * at_ R * aV R 0 + spa1 R * at_ R * aV R 1 - spb1 R * at_ R * aZ R 1 - spb2 R * at_ R * aZ R 2)
      | 2 => p1V R (aMR R false * at_ R * aq0 R 1 - aNR R true * at_ R * aq1 R 2 -
          spa0 R * at_ R * aV R 1 + spa1 R * at_ R * aV R 2 - spb1 R * at_ R * aZ R 2 - spb2 R * at_ R * aZ R 3)
      | 3 => p1V R (aMR R false * at_ R * aq0 R 2) - p1V R (aNR R true * at_ R) * D.inf.q1.h₆ -
          p1V R (spa0 R * at_ R * aV R 2) + p1V R (spa1 R * at_ R * aV R 3) -
          p1V R (spb1 R * at_ R * aZ R 3) - p1V R (spb2 R * at_ R) * D.inf.z.h₆ := fun r ↦ by
    fin_cases r
    · dsimp [r4X, r4Y, r4R]
      rw [vd_add, vd_sub, R4.r40.dk₀,
        vd_mul_rcl R D.inf.m.h₀_spec.mem (VClosed0.ofC0 ((c0_t R).mul (c0_aq0 R 0))).closed, D.inf.m.dh₀,
        vd_mul_rcl R D.inf.p0.h₀_spec.mem (VClosed0.ofC0 ((c0_t R).mul (c0_aV R 1))).closed, D.inf.p0.dh₀]
      dsimp [rel4Zero_pq, PQNullAt.ofPath]
      simp only [p1V_add, p1V_sub, p1V_mul, mul_add, mul_sub, mul_neg, sub_mul, mul_assoc]; abel
    case «1» | «2» =>
      dsimp [r4X, r4Y, r4R]
      rw [vd_add, vd_sub, vd_add, vd_add, p1V_d, dp_pA,
        vd_mul_rcl R D.zero.n.h₀_spec.mem (VClosed0.ofC0 ((c0_t R).mul (c0_aq1 R _))).closed, D.zero.n.dh₀,
        vd_mul_rcl R D.zero.p1.h₀_spec.mem (VClosed0.ofC0 ((c0_t R).mul (c0_aZ R _))).closed, D.zero.p1.dh₀,
        vd_mul_rcl R D.inf.m.h₀_spec.mem (VClosed0.ofC0 ((c0_t R).mul (c0_aq0 R _))).closed, D.inf.m.dh₀,
        vd_mul_rcl R D.inf.p0.h₀_spec.mem (VClosed0.ofC0 ((c0_t R).mul (c0_aV R _))).closed, D.inf.p0.dh₀]
      simp only [p1LabelBoundary, corrU4, Fin.castSucc_zero, Fin.castSucc_one,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).castSucc = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
        p1V_add, p1V_sub, p1V_mul, mul_add, mul_sub, sub_mul, mul_assoc]; abel
    case «3» =>
      dsimp [r4X, r4Y, r4R]
      rw [vd_add, vd_add, R4.r4Inf.dk₀,
        vd_mul_rcl R D.zero.n.h₀_spec.mem (VClosed0.ofC0 ((c0_t R).mul (c0_aq1 R 2))).closed, D.zero.n.dh₀,
        vd_mul_rcl R D.zero.p1.h₀_spec.mem (VClosed0.ofC0 ((c0_t R).mul (c0_aZ R 2))).closed, D.zero.p1.dh₀]
      dsimp [rel4Inf_pq, PQNullAt.ofPath]
      simp only [p1V_add, p1V_sub, p1V_mul, mul_sub, sub_mul, mul_assoc]; abel
  have hdxr : ∀ r : Fin 3, (vAlg R).d (r4XR R D R4 r) + r4X R D R4 r.castSucc * p1V R (yQ R) - r4X R D R4 r.succ * p1V R (xQ R) = match r with
      | 0 => -(p1V R (aM R * at_ R) * D.zero.q0.h₇) + p1V R (pa0 R * at_ R) * D.zero.v.h₇ -
          p1V R (pa1 R * at_ R * aVR R 0) + p1V R (pb1 R * at_ R * aZR R 0)
      | 1 => p1V R (aM R * at_ R * aq0R R 0 - pa0 R * at_ R * aVR R 0 - pa1 R * at_ R * aVR R 1 + pb1 R * at_ R * aZR R 1)
      | 2 => p1V R (aM R * at_ R * aq0R R 1 - pa0 R * at_ R * aVR R 1 - pa1 R * at_ R * aVR R 2 + pb1 R * at_ R * aZR R 2) := fun r ↦ by
    fin_cases r
    · dsimp [r4XR, r4X]; rw [vd_neg, R4.r40.dw₁]
      dsimp [rel4Zero_pq, PQNullAt.ofPath]
      simp only [p1V_add, p1V_sub, p1V_mul, sub_mul, neg_mul, mul_assoc]; abel
    all_goals
      dsimp [r4XR, r4X]
      rw [vd_sub, vd_sub, vd_neg, p1V_d, dp_pA,
        vd_mul_m1 R D.zero.n.h₁_spec.mem, D.zero.n.dh₁, p1V_d, dp_c0_m R (c0_t R), dp_pA,
        vd_mul_m1 R D.zero.p1.h₁_spec.mem, D.zero.p1.dh₁, p1V_d, dp_c0_m R (c0_t R), dp_pA]
      simp only [p1LabelBoundary, corrS4, Fin.castSucc_zero, Fin.castSucc_one,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).castSucc = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
        p1V_add, p1V_sub, p1V_mul, sub_mul, mul_sub, mul_assoc]; abel
  have hdyr : ∀ r : Fin 3, (vAlg R).d (r4YR R D R4 r) + r4Y R D R4 r.castSucc * p1V R (yQ R) - r4Y R D R4 r.succ * p1V R (xQ R) = match r with
      | 0 => p1V R (aN R * at_ R * aq1R R 0 - pa0 R * at_ R * aVR R 0 + pb0 R * at_ R * aZR R 0 + pb1 R * at_ R * aZR R 1)
      | 1 => p1V R (aN R * at_ R * aq1R R 1 - pa0 R * at_ R * aVR R 1 + pb0 R * at_ R * aZR R 1 + pb1 R * at_ R * aZR R 2)
      | 2 => p1V R (aN R * at_ R) * D.inf.q1.h₇ - p1V R (pa0 R * at_ R * aVR R 2) +
          p1V R (pb0 R * at_ R * aZR R 2) + p1V R (pb1 R * at_ R) * D.inf.z.h₇ := fun r ↦ by
    fin_cases r
    case «2» =>
      dsimp [r4YR, r4Y]; rw [vd_neg, R4.r4Inf.dw₁]
      dsimp [rel4Inf_pq, PQNullAt.ofPath]
      simp only [p1V_add, p1V_sub, p1V_mul, add_mul, sub_mul, mul_assoc]; abel
    all_goals
      dsimp [r4YR, r4Y]
      rw [vd_add, vd_sub, vd_neg, p1V_d, dp_pA,
        vd_mul_m1 R D.inf.m.h₁_spec.mem, D.inf.m.dh₁, p1V_d, dp_c0_m R (c0_t R), dp_pA,
        vd_mul_m1 R D.inf.p0.h₁_spec.mem, D.inf.p0.dh₁, p1V_d, dp_c0_m R (c0_t R), dp_pA]
      simp only [p1LabelBoundary, corrS4, Fin.castSucc_zero, Fin.castSucc_one,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).castSucc = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
        p1V_add, p1V_sub, p1V_mul, add_mul, sub_mul, mul_sub, mul_assoc]; abel
  have hdrr : ∀ r : Fin 3, p1V R (yP R) * r4XR R D R4 r - p1V R (xP R) * r4YR R D R4 r - (vAlg R).d (r4RR R D R4 r) +
      r4R R D R4 r.castSucc * p1V R (yQ R) - r4R R D R4 r.succ * p1V R (xQ R) = match r with
      | 0 => -(p1V R (aMR R false * at_ R) * D.zero.q0.h₇) - p1V R (aNR R true * at_ R * aq1R R 0) +
          p1V R (spa0 R * at_ R) * D.zero.v.h₇ + p1V R (spa1 R * at_ R * aVR R 0) -
          p1V R (spb1 R * at_ R * aZR R 0) - p1V R (spb2 R * at_ R * aZR R 1)
      | 1 => p1V R (aMR R false * at_ R * aq0R R 0 - aNR R true * at_ R * aq1R R 1 -
          spa0 R * at_ R * aVR R 0 + spa1 R * at_ R * aVR R 1 - spb1 R * at_ R * aZR R 1 - spb2 R * at_ R * aZR R 2)
      | 2 => p1V R (aMR R false * at_ R * aq0R R 1) - p1V R (aNR R true * at_ R) * D.inf.q1.h₇ -
          p1V R (spa0 R * at_ R * aVR R 1) + p1V R (spa1 R * at_ R * aVR R 2) -
          p1V R (spb1 R * at_ R * aZR R 2) - p1V R (spb2 R * at_ R) * D.inf.z.h₇ := fun r ↦ by
    fin_cases r
    · dsimp [r4XR, r4YR, r4RR, r4R]
      rw [vd_add, vd_sub, vd_neg, R4.r40.dw₀,
        vd_mul_m2 R D.inf.m.h₀_spec.mem, D.inf.m.dh₀, p1V_d, dp_c0_m R (c0_t R), dp_pA,
        vd_mul_m2 R D.inf.p0.h₀_spec.mem, D.inf.p0.dh₀, p1V_d, dp_c0_m R (c0_t R), dp_pA]
      dsimp [rel4Zero_pq, PQNullAt.ofPath]
      simp only [p1LabelBoundary, p1V_add, p1V_sub, p1V_mul, mul_add, mul_sub, mul_neg,
        add_mul, sub_mul, mul_assoc]; abel
    · dsimp [r4XR, r4YR, r4RR, r4R]
      rw [vd_add, vd_sub, vd_add, vd_add, p1V_d, dp_pA,
        vd_mul_m2 R D.zero.n.h₀_spec.mem, D.zero.n.dh₀, p1V_d, dp_c0_m R (c0_t R), dp_pA,
        vd_mul_m2 R D.zero.p1.h₀_spec.mem, D.zero.p1.dh₀, p1V_d, dp_c0_m R (c0_t R), dp_pA,
        vd_mul_m2 R D.inf.m.h₀_spec.mem, D.inf.m.dh₀, p1V_d, dp_c0_m R (c0_t R), dp_pA,
        vd_mul_m2 R D.inf.p0.h₀_spec.mem, D.inf.p0.dh₀, p1V_d, dp_c0_m R (c0_t R), dp_pA]
      simp only [p1LabelBoundary, corrW4, p1V_add, p1V_sub, p1V_mul, mul_add, mul_sub, mul_neg,
        add_mul, sub_mul, mul_assoc]; abel
    · dsimp [r4XR, r4YR, r4RR, r4R]
      rw [vd_add, vd_add, R4.r4Inf.dw₀,
        vd_mul_m2 R D.zero.n.h₀_spec.mem, D.zero.n.dh₀, p1V_d, dp_c0_m R (c0_t R), dp_pA,
        vd_mul_m2 R D.zero.p1.h₀_spec.mem, D.zero.p1.dh₀, p1V_d, dp_c0_m R (c0_t R), dp_pA]
      dsimp [rel4Inf_pq, PQNullAt.ofPath]
      simp only [p1LabelBoundary, p1V_add, p1V_sub, p1V_mul, mul_sub, mul_neg,
        add_mul, sub_mul, mul_assoc]; abel
  rw [hsL, hsR j]
  unfold predLhs4 predM predN predPa0 predPa1 predPb0 predPb1 predQ0Mat predQ1Mat predVMat predZMat
  rw [pVal_add, pVal_sub, pVal_add, pVal_add, pVal_add,
    val_mkP1_t_mkQ R D (VSpec.ofC0 (c0_aM R)) VSpec.zero (VSpec.ofHS (HasSpec.ofLabel R (.mnR 0 false) rfl)) (predQ0_spec R D.zero k),
    val_mkP1_t_mkQ R D VSpec.zero (VSpec.ofC0 (c0_aN R)) (VSpec.ofHS (HasSpec.ofLabel R (.mnR 1 true) rfl)).neg (predQ1_spec R D.inf k),
    val_mkP1_t_mkQ R D (VSpec.ofC0 (c0_pa0 R)) VSpec.zero (VSpec.ofHS (hs_spa0 R)) (predV_spec R D.zero k.castSucc),
    val_mkP1_t_mkQ R D (VSpec.ofC0 (c0_pa1 R)) (VSpec.ofC0 (c0_pa0 R)) (VSpec.ofHS (hs_spa1 R)).neg (predV_spec R D.zero k.succ),
    val_mkP1_t_mkQ R D (VSpec.ofC0 (c0_pb1 R)) (VSpec.ofC0 (c0_pb0 R)) (VSpec.ofHS (hs_spb1 R)).neg (predZ_spec R D.inf k.castSucc),
    val_mkP1_t_mkQ R D VSpec.zero (VSpec.ofC0 (c0_pb1 R)) (VSpec.ofHS (hs_spb2 R)).neg (predZ_spec R D.inf k.succ)]
  by_cases hjl : j.vert = 1 ∧ l.vert = 6
  · rcases hjl with ⟨hj, hl⟩
    cases j with
    | p1r =>
      cases l with
      | q0x =>
        simp only [val_predRel4, PredIdx.deg, np1'', neg_one_zsmul, ↓reduceIte, reduceCtorEq,
          zero_add, add_zero, zero_mul, mul_zero, sub_zero]
        rw [← sub_eq_add_neg, hdr]; fin_cases k <;> (dsimp [predQ0, predQ1, predV, predZ]; simp only [p1V_add, p1V_sub, p1V_mul, neg_mul, mul_assoc]; abel)
      | q0y =>
        simp only [val_predRel4, PredIdx.deg, np1'', neg_one_zsmul, ↓reduceIte, reduceCtorEq,
          zero_add, add_zero, zero_mul, mul_zero, sub_zero]
        rw [← sub_eq_add_neg, hdr]; fin_cases k <;> (dsimp [predQ0, predQ1, predV, predZ]; simp only [p1V_add, p1V_sub, p1V_mul, neg_mul, mul_assoc]; abel)
      | q0r =>
        simp only [val_predRel4, PredIdx.deg, np1'', neg_one_zsmul, ↓reduceIte, reduceCtorEq,
          zero_add, add_zero, zero_mul, mul_zero, sub_zero]
        rw [← sub_eq_add_neg, ← add_sub_assoc, hdrr]; fin_cases k <;> (dsimp [predQ0, predQ1, predV, predZ]; simp only [p1V_add, p1V_sub, p1V_mul, mul_neg, neg_mul, neg_neg, mul_assoc]; abel)
      | _ => simp [PredIdx.vert] at hl
    | p1x =>
      cases l with
      | q0x =>
        simp only [val_predRel4, PredIdx.deg, np0'', one_zsmul, ↓reduceIte, reduceCtorEq,
          zero_add, add_zero, zero_mul, mul_zero, sub_zero]
        rw [hdx]; fin_cases k <;> (dsimp [predQ0, predQ1, predV, predZ]; simp only [p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      | q0y =>
        simp only [val_predRel4, PredIdx.deg, np0'', one_zsmul, ↓reduceIte, reduceCtorEq,
          zero_add, add_zero, zero_mul, mul_zero, sub_zero]
        rw [hdx]; fin_cases k <;> (dsimp [predQ0, predQ1, predV, predZ]; simp only [p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      | q0r =>
        simp only [val_predRel4, PredIdx.deg, np0'', one_zsmul, ↓reduceIte, reduceCtorEq,
          zero_add, add_zero, zero_mul, mul_zero, sub_zero]
        rw [← add_sub_assoc, hdxr]; fin_cases k <;> (dsimp [predQ0, predQ1, predV, predZ]; simp only [p1V_add, p1V_sub, p1V_mul, mul_neg, neg_neg, mul_assoc]; abel)
      | _ => simp [PredIdx.vert] at hl
    | p1y =>
      cases l with
      | q0x =>
        simp only [val_predRel4, PredIdx.deg, np0'', one_zsmul, ↓reduceIte, reduceCtorEq,
          zero_add, add_zero, zero_mul, mul_zero, sub_zero]
        rw [hdy]; fin_cases k <;> (dsimp [predQ0, predQ1, predV, predZ]; simp only [p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      | q0y =>
        simp only [val_predRel4, PredIdx.deg, np0'', one_zsmul, ↓reduceIte, reduceCtorEq,
          zero_add, add_zero, zero_mul, mul_zero, sub_zero]
        rw [hdy]; fin_cases k <;> (dsimp [predQ0, predQ1, predV, predZ]; simp only [p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      | q0r =>
        simp only [val_predRel4, PredIdx.deg, np0'', one_zsmul, ↓reduceIte, reduceCtorEq,
          zero_add, add_zero, zero_mul, mul_zero, sub_zero]
        rw [← add_sub_assoc, hdyr]; fin_cases k <;> (dsimp [predQ0, predQ1, predV, predZ]; simp only [p1V_add, p1V_sub, p1V_mul, mul_neg, neg_neg, mul_assoc]; abel)
      | _ => simp [PredIdx.vert] at hl
    | _ => simp [PredIdx.vert] at hj
  · have hjl' : j.vert ≠ 1 ∨ l.vert ≠ 6 := by
      by_cases h1 : j.vert = 1
      · exact Or.inr fun h2 ↦ hjl ⟨h1, h2⟩
      · exact Or.inl h1
    rcases hjl' with hj | hl
    · have hne : ∀ s : PredIdx, s.vert = 1 → j ≠ s := fun s hs h ↦ hj (h ▸ hs)
      have hv0 : ∀ x, pVal R (predRel4 R D R4 k) j x = 0 := fun x ↦ by
        rw [val_predRel4]; cases j with
        | p1r | p1x | p1y => simp [PredIdx.vert] at hj
        | _ => rfl
      rw [hv0 l, hv0 .q0x, hv0 .q0y, ite_eq_right (hne .p1r rfl), vd_zero, smul_zero, add_zero]
      simp only [zero_mul, sub_self, ite_self, add_zero]
      cases j with
      | p1r | p1x | p1y => simp [PredIdx.vert] at hj
      | _ => simp
    · have hne : ∀ s : PredIdx, s.vert = 6 → l ≠ s := fun s hs h ↦ hl (h ▸ hs)
      have hv0 : ∀ x, pVal R (predRel4 R D R4 k) x l = 0 := fun x ↦ by
        rw [val_predRel4]; cases x with
        | p1r | p1x | p1y => cases l with | q0x | q0y | q0r => simp [PredIdx.vert] at hl | _ => rfl
        | _ => rfl
      rw [hv0 j, hv0 .p1x, hv0 .p1y, ite_eq_right (hne .q0r rfl), vd_zero, smul_zero, add_zero]
      simp only [mul_zero, sub_self, ite_self, add_zero]
      cases l with
      | q0x | q0y | q0r => simp [PredIdx.vert] at hl
      | _ => simp

/-- `rel4W̃ = 0` strictly (since `rel4S̃ = rel4Ũ = 0` and `qR̃ = vzR̃ = 0`). -/
lemma predRel4W_eq (D : PredData R) :
    (0 : PMat R D) * predYQ R D - 0 * predXQ R D - predYP R D * 0 + predXP R D * 0 - 0 = 0 := by
  simp

end PredRel4

end IntegralARC.ProjectiveLine
