/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredNuCmp

/-! # Factorization of `ν` at the double point over `∞`

`PredNuInfData` writes the last coefficient `ν₂` as `c₃ · D` up to homotopy. Here we treat the next
coefficient: `ν₁` is homotopic to `c₂ · D + c₃ · D₁ + b₂ · D₂`, compatibly with the homotopy
`νR₂` (`PredNuDblData`). The term `b₂ · D₂` comes from `ν h = X M`, where `D₂ = M p₁⁻¹` is
obtained from the test that `p₁` is invertible at `∞`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

variable (R : Type) [CommRing R]

private lemma np_0_c : ((0 : ℤ).negOnePow : ℤ) = 1 := rfl
private lemma np_1_c : ((1 : ℤ).negOnePow : ℤ) = -1 := rfl
private lemma np_m1_c : ((-1 : ℤ).negOnePow : ℤ) = -1 := rfl
private lemma np_m2_c : ((-2 : ℤ).negOnePow : ℤ) = 1 := rfl

/-- Factorization of `(ν₁, νR₂)` through `(b, c)` at the double point over `∞`. -/
structure PredNuDblData (U : PredNuInfData R) : Type where
  D1 : (vAlg R).A
  D2 : (vAlg R).A
  L1 : (vAlg R).A
  LR : (vAlg R).A
  D1_spec : VSpec R 4 4 0 D1
  D2_spec : VSpec R 4 4 0 D2
  L1_spec : VSpec R 3 4 (-1) L1
  LR_spec : VSpec R 2 4 (-2) LR
  d_D1 : (vAlg R).d D1 = 0
  d_D2 : (vAlg R).d D2 = 0
  d_L1 : (vAlg R).d L1 = p1V R (av R 1) - p1V R (ab R 2) * D2 - p1V R (ac R 2) * U.dInf -
    p1V R (ac R 3) * D1
  d_LR : (vAlg R).d LR = p1V R (avR R 2) - p1V R (abR R 3) * D2 - p1V R (acR R 3) * U.dInf -
    p1V R (acR R 4) * D1 - p1V R (xR R) * L1 + p1V R (yR R) * U.lam3

/-- `M` factors through `p₁` at `∞`, with the homotopy for `X · M`. -/
private theorem exists_mInfFactor : ∃ D2 m1 m0 : (vAlg R).A,
    VSpec R 4 4 0 D2 ∧ VSpec R 1 4 (-1) m1 ∧ VSpec R 0 4 (-2) m0 ∧ (vAlg R).d D2 = 0 ∧
    (vAlg R).d m1 = p1V R (aM R) - p1V R (pb1 R) * D2 ∧
    (vAlg R).d m0 = p1V R (xP R) * m1 + p1V R (spb2 R) * D2 - p1V R (aMR R true) := by
  let δ (j i : Fin 3) : (vAlg R).A := match j.1, i.1 with
    | 0, 1 => p1V R (xP R) | 1, 2 => p1V R (pb1 R) | 0, 2 => p1V R (spb2 R) | _, _ => 0
  let x : Fin 3 → (vAlg R).A := fun i ↦ match i.1 with
    | 0 => p1V R (aMR R true) | 1 => p1V R (aM R) | _ => 0
  obtain ⟨y, hy, hdy⟩ := p1V_col_contract R (.inl 2) (s := 3) rfl ![0, 1, 4] ![1, 0, -1] δ
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R)
    (r := 4) (q := 0) x
    (fun b ↦ by
      fin_cases b <;> dsimp [x]
      · exact (VSpec.ofHS (HasSpec.ofLabel R (.mnR 0 true) rfl)).cast_deg (by decide)
      · exact (VSpec.ofHS (HasSpec.ofLabel R (.mn 0) rfl)).cast_deg (by decide)
      · exact VSpec.zero)
    (fun b ↦ by
      fin_cases b <;> rw [Fin.sum_univ_three] <;> dsimp [δ, x, Fin.isValue]
      · simp only [zero_mul, mul_zero, add_zero, zero_add, np_1_c, neg_one_zsmul, p1V_d, dp_pA,
          p1LabelBoundary, p1V_mul]; abel
      · simp only [zero_mul, mul_zero, add_zero, p1V_d, dp_pA, p1LabelBoundary, p1V_zero, smul_zero]
      · simp only [zero_mul, add_zero, vd_zero, smul_zero])
  have h0 := hdy 0; have h1 := hdy 1; have h2 := hdy 2
  rw [Fin.sum_univ_three] at h0 h1 h2
  dsimp [δ, x, Fin.isValue] at h0 h1 h2
  simp only [zero_mul, zero_add, np_1_c, np_0_c, np_m1_c, one_zsmul, neg_one_zsmul] at h0 h1 h2
  refine ⟨y 2, y 1, y 0, (hy 2).cast_deg (by decide), (hy 1).cast_deg (by decide),
    (hy 0).cast_deg (by decide), neg_eq_zero.mp h2, ?_, ?_⟩
  · rw [← h1]; abel
  · rw [← h0]; abel

set_option maxHeartbeats 1600000 in
/-- `ν₁` factors through `(b₂, c₂, c₃)` at the double point over `∞`. -/
theorem exists_predNuDblData (U : PredNuInfData R) : Nonempty (PredNuDblData R U) := by
  obtain ⟨D2, m1, m0, hD2, hm1, hm0, dD2, dm1, dm0⟩ := exists_mInfFactor R
  let δ6 (j i : Fin 8) : (vAlg R).A := match j.1, i.1 with
    | 0, 1 => p1V R (yP R) | 0, 2 => p1V R (-(xP R))
    | 1, 3 => p1V R (ah1 R * xR R) | 2, 3 => p1V R (ah1 R * yR R) | 0, 3 => p1V R (ah0 R)
    | 3, 4 => p1V R (ac R 0) | 3, 5 => p1V R (ac R 1) | 3, 6 => p1V R (ac R 2) | 3, 7 => p1V R (ac R 3)
    | 1, 4 => p1V R (-(tri1Alpha R 0)) | 1, 5 => p1V R (-(tri1Alpha R 1))
    | 1, 6 => p1V R (-(tri1Alpha R 2)) | 1, 7 => p1V R (-(tri1Alpha R 3))
    | 2, 4 => p1V R (-(tri1Beta R 0)) | 2, 5 => p1V R (-(tri1Beta R 1))
    | 2, 6 => p1V R (-(tri1Beta R 2)) | 2, 7 => p1V R (-(tri1Beta R 3))
    | 0, 4 => p1V R (tri1Gamma R 0) | 0, 5 => p1V R (tri1Gamma R 1)
    | 0, 6 => p1V R (tri1Gamma R 2) | 0, 7 => p1V R (tri1Gamma R 3)
    | _, _ => 0
  let x6 : Fin 8 → (vAlg R).A := fun i ↦ match i.1 with
    | 0 => p1V R (pA R (.rel3S 1) rfl) + m0
    | 1 => p1V R (ah1 R * abR R 3) * D2 - p1V R (ar3 R 1)
    | 2 => -(p1V R (ar3 R 0 - ah1 R * avR R 1) + p1V R (ah1 R * abR R 2) * D2 + m1)
    | 3 => p1V R (av R 1) - p1V R (ab R 2) * D2
    | _ => 0
  have hb2 : VSpec R 3 4 0 (p1V R (ab R 2)) := VSpec.ofC0 (c0_ab R 2)
  have hhR3 : VSpec R 1 4 (-1) (p1V R (ah1 R * abR R 3)) :=
    VSpec.ofHS ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl))
  have hhR2 : VSpec R 1 4 (-1) (p1V R (ah1 R * abR R 2)) :=
    VSpec.ofHS ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))
  have hdR3 : (vAlg R).d (p1V R (ah1 R * abR R 3)) = p1V R (ah1 R * xR R) * p1V R (ab R 2) := by
    rw [p1V_d, dp_c0_m R (c0_h1 R), dp_pA]
    simp only [p1LabelBoundary, p1V_mul, mul_assoc]
  have hdR2 : (vAlg R).d (p1V R (ah1 R * abR R 2)) =
      p1V R (pb1 R) - p1V R (ah1 R * yR R) * p1V R (ab R 2) := by
    rw [p1V_d, dp_c0_m R (c0_h1 R), dp_pA]
    simp only [p1LabelBoundary, pb1, p1V_mul, p1V_sub, mul_sub, mul_assoc]
  have hdx1 : (vAlg R).d (p1V R (ar3 R 1)) = p1V R (ah1 R * xR R) * p1V R (av R 1) := by
    simp only [p1V_d, dp_pA, p1LabelBoundary, p1V_mul, mul_assoc]
  have hdx2 : (vAlg R).d (p1V R (ar3 R 0 - ah1 R * avR R 1)) =
      p1V R (ah1 R * yR R) * p1V R (av R 1) - p1V R (aM R) := by
    rw [p1V_d, map_sub, dp_c0_m R (c0_h1 R), dp_pA, dp_pA]
    simp only [p1LabelBoundary, p1V_mul, p1V_sub, mul_sub, mul_assoc]; abel
  have hdS : (vAlg R).d (p1V R (pA R (.rel3S 1) rfl)) =
      p1V R (xP R) * p1V R (ar3 R 0 - ah1 R * avR R 1) - p1V R (yP R) * p1V R (ar3 R 1) +
        p1V R (ah0 R) * p1V R (av R 1) + p1V R (aMR R true) := by
    simp only [p1V_d, dp_pA, p1LabelBoundary, p1V_mul, p1V_sub, p1V_add, p1V_neg, mul_sub,
      mul_assoc]; abel
  have hspb : p1V R (spb2 R) = -(p1V R (ah0 R) * p1V R (ab R 2)) +
      p1V R (xP R) * p1V R (ah1 R * abR R 2) + p1V R (yP R) * p1V R (ah1 R * abR R 3) := by
    simp only [spb2, p1V_mul, p1V_add, p1V_neg, mul_assoc]
  obtain ⟨y, hy, hdy⟩ := p1V_col_contract R (.inl 6) (s := 8) rfl
    ![0, 1, 1, 3, 4, 4, 4, 4] ![1, 0, 0, -1, -2, -2, -2, -2] δ6
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R)
    (r := 4) (q := -1) x6
    (fun b ↦ by
      fin_cases b <;> dsimp [x6]
      · exact ((VSpec.ofHS (HasSpec.ofLabel R (.rel3S 1) rfl)).add hm0).cast_deg (by decide)
      · exact (((hhR3.mul hD2).cast_deg (by decide)).sub
          (VSpec.ofHS (HasSpec.ofLabel R (.rel3 1) rfl))).cast_deg (by decide)
      · exact ((((VSpec.ofHS ((HasSpec.ofLabel R (.rel3 0) rfl).sub
          ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 2 1) rfl)))).add
          ((hhR2.mul hD2).cast_deg (by decide))).add hm1).neg).cast_deg (by decide)
      · exact ((VSpec.ofC0 (c0_av R 1)).sub ((hb2.mul hD2).cast_deg (by decide))).cast_deg (by decide)
      all_goals exact VSpec.zero)
    (fun b ↦ by
      fin_cases b <;> rw [Fin.sum_univ_eight] <;> dsimp [δ6, x6, Fin.isValue]
      · simp only [zero_mul, mul_zero, add_zero, zero_add, np_1_c, neg_one_zsmul, vd_add, hdS, dm0,
          hspb, p1V_neg, neg_mul, mul_neg, mul_add, mul_sub, add_mul, mul_assoc]; abel
      · simp only [zero_mul, mul_zero, add_zero, zero_add, np_0_c, one_zsmul, vd_sub,
          vd_mul_rcl R hhR3.mem dD2, hdR3, hdx1, mul_sub, mul_assoc]; abel
      · simp only [zero_mul, mul_zero, add_zero, zero_add, np_0_c, one_zsmul, vd_neg, vd_add,
          vd_mul_rcl R hhR2.mem dD2, hdR2, hdx2, dm1, mul_sub, sub_mul, mul_assoc]; abel
      · simp only [zero_mul, mul_zero, add_zero, zero_add, vd_sub, vd_mul_rcl R hb2.mem dD2, p1V_d,
          (c0_av R 1).closed, (c0_ab R 2).closed, p1V_zero, sub_zero, smul_zero]
      all_goals simp only [zero_mul, add_zero, vd_zero, smul_zero])
  have hy4d : (vAlg R).d (y 4) = 0 := by have := hdy 4; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this; simpa only [zero_mul, add_zero, zero_add, np_m2_c, one_zsmul] using this
  have hy5d : (vAlg R).d (y 5) = 0 := by have := hdy 5; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this; simpa only [zero_mul, add_zero, zero_add, np_m2_c, one_zsmul] using this
  have hy6d : (vAlg R).d (y 6) = 0 := by have := hdy 6; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this; simpa only [zero_mul, add_zero, zero_add, np_m2_c, one_zsmul] using this
  have hy7d : (vAlg R).d (y 7) = 0 := by have := hdy 7; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this; simpa only [zero_mul, add_zero, zero_add, np_m2_c, one_zsmul] using this
  have hy3e : p1V R (ac R 0) * y 4 + p1V R (ac R 1) * y 5 + p1V R (ac R 2) * y 6 +
      p1V R (ac R 3) * y 7 + -((vAlg R).d (y 3)) = p1V R (av R 1) - p1V R (ab R 2) * D2 := by
    have := hdy 3; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this
    simpa only [zero_mul, add_zero, zero_add, np_m1_c, neg_one_zsmul] using this
  have hy1e : (vAlg R).d (y 1) = p1V R (ah1 R * abR R 3) * D2 - p1V R (ar3 R 1) -
      p1V R (ah1 R * xR R) * y 3 +
      p1V R (ar1 R 0) * y 4 + p1V R (ar1 R 1) * y 5 + p1V R (ar1 R 2) * y 6 +
      p1V R (ah1 R * acR R 4) * y 7 := by
    have := hdy 1; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this
    simp only [tri1Alpha, zero_mul, add_zero, zero_add, np_0_c, one_zsmul, p1V_neg, neg_mul] at this
    rw [← this]; abel
  have hy7s : VSpec R 4 4 0 (y 7) := (hy 7).cast_deg (by decide)
  have hy6s : VSpec R 4 4 0 (y 6) := (hy 6).cast_deg (by decide)
  have hy3s : VSpec R 3 4 (-1) (y 3) := (hy 3).cast_deg (by decide)
  have hy1s : VSpec R 1 4 (-2) (y 1) := (hy 1).cast_deg (by decide)
  have hbR3 : VSpec R 2 4 (-1) (p1V R (abR R 3)) := VSpec.ofHS (HasSpec.ofLabel R (.abvR 1 3) rfl)
  have hcR3 : VSpec R 2 4 (-1) (p1V R (acR R 3)) := VSpec.ofHS (HasSpec.ofLabel R (.cR 3) rfl)
  have hcR4 : VSpec R 2 4 (-1) (p1V R (acR R 4)) := VSpec.ofHS (HasSpec.ofLabel R (.cR 4) rfl)
  have hvR2 : VSpec R 2 4 (-1) (p1V R (avR R 2)) := VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 2) rfl)
  let δ5 (j i : Fin 5) : (vAlg R).A := match j.1, i.1 with
    | 0, 1 => p1V R (ah1 R)
    | 1, 2 => p1V R (xR R * ac R 0) | 1, 3 => p1V R (xR R * ac R 1) | 1, 4 => p1V R (xR R * ac R 2)
    | 0, 2 => p1V R (ar1 R 0) | 0, 3 => p1V R (ar1 R 1) | 0, 4 => p1V R (ar1 R 2)
    | _, _ => 0
  let s1 := -(p1V R (avR R 2) - p1V R (abR R 3) * D2 + p1V R (yR R) * U.lam3 -
    p1V R (acR R 4) * y 7 + p1V R (xR R) * y 3 - p1V R (acR R 3) * U.dInf)
  let x5 : Fin 5 → (vAlg R).A := fun i ↦ match i.1 with
    | 0 => y 1 + U.mu2 | 1 => s1 | 2 => y 4 | 3 => y 5 | _ => y 6 - U.dInf
  obtain ⟨w, hw, hdw⟩ := p1V_col_contract R (.inl 5) (s := 5) rfl
    ![1, 2, 4, 4, 4] ![1, 0, -1, -1, -1] δ5
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R)
    (r := 4) (q := -1) x5
    (fun b ↦ by
      fin_cases b <;> dsimp [x5]
      · exact (hy1s.add U.mu2_spec).cast_deg (by decide)
      · exact ((((((hvR2.sub ((hbR3.mul hD2).cast_deg (by decide))).add
          (((VSpec.ofC0 (c0_yR R)).mul U.lam3_spec).cast_deg (by decide))).sub
          ((hcR4.mul hy7s).cast_deg (by decide))).add
          (((VSpec.ofC0 (c0_xR R)).mul hy3s).cast_deg (by decide))).sub
          ((hcR3.mul U.dInf_spec).cast_deg (by decide))).neg).cast_deg (by decide)
      · exact (hy 4).cast_deg (by decide)
      · exact (hy 5).cast_deg (by decide)
      · exact (hy6s.sub U.dInf_spec).cast_deg (by decide))
    (fun b ↦ by
      fin_cases b <;> rw [Fin.sum_univ_five] <;> dsimp [δ5, x5, Fin.isValue]
      · simp only [zero_mul, add_zero, zero_add, np_1_c, neg_one_zsmul, s1, tri1Beta, vd_add,
          U.d_mu2, hy1e, p1V_sub, p1V_mul, mul_neg, mul_add, mul_sub, sub_mul, mul_assoc]; abel
      · simp only [zero_mul, add_zero, zero_add, np_0_c, one_zsmul, s1, vd_neg, vd_add, vd_sub,
          vd_mul_rcl R hcR4.mem hy7d, vd_mul_rcl R hcR3.mem U.d_dInf, vd_mul_rcl R hbR3.mem dD2,
          vd_mul0_cl R (VSpec.ofC0 (c0_xR R)).mem (VClosed0.ofC0 (c0_xR R)).closed,
          vd_mul0_cl R (VSpec.ofC0 (c0_yR R)).mem (VClosed0.ofC0 (c0_yR R)).closed,
          U.d_lam3, p1V_d, dp_pA, p1LabelBoundary, p1V_sub, p1V_mul]
        have h := congrArg (p1V R (xR R) * ·) hy3e
        simp only [mul_add, mul_sub, mul_neg, sub_mul, mul_assoc] at h ⊢
        have h' := sub_eq_zero.mpr h
        rw [← h']; abel
      · simp only [zero_mul, add_zero, zero_add, hy4d, smul_zero]
      · simp only [zero_mul, add_zero, zero_add, hy5d, smul_zero]
      · simp only [zero_mul, add_zero, zero_add, vd_sub, hy6d, U.d_dInf, sub_zero, smul_zero])
  have hw2d : (vAlg R).d (w 2) = -y 4 := by
    have := hdw 2; rw [Fin.sum_univ_five] at this; dsimp [δ5, x5, Fin.isValue] at this
    simp only [zero_mul, add_zero, zero_add, np_m1_c, neg_one_zsmul] at this; exact neg_eq_iff_eq_neg.mp this
  have hw3d : (vAlg R).d (w 3) = -y 5 := by
    have := hdw 3; rw [Fin.sum_univ_five] at this; dsimp [δ5, x5, Fin.isValue] at this
    simp only [zero_mul, add_zero, zero_add, np_m1_c, neg_one_zsmul] at this; exact neg_eq_iff_eq_neg.mp this
  have hw4d : (vAlg R).d (w 4) = -(y 6 - U.dInf) := by
    have := hdw 4; rw [Fin.sum_univ_five] at this; dsimp [δ5, x5, Fin.isValue] at this
    simp only [zero_mul, add_zero, zero_add, np_m1_c, neg_one_zsmul] at this; exact neg_eq_iff_eq_neg.mp this
  have hw1e : p1V R (xR R * ac R 0) * w 2 + p1V R (xR R * ac R 1) * w 3 +
      p1V R (xR R * ac R 2) * w 4 + (vAlg R).d (w 1) = s1 := by
    have := hdw 1; rw [Fin.sum_univ_five] at this; dsimp [δ5, x5, Fin.isValue] at this
    simpa only [zero_mul, add_zero, zero_add, np_0_c, one_zsmul] using this
  have hw1s : VSpec R 2 4 (-2) (w 1) := (hw 1).cast_deg (by decide)
  have hw2s : VSpec R 4 4 (-1) (w 2) := (hw 2).cast_deg (by decide)
  have hw3s : VSpec R 4 4 (-1) (w 3) := (hw 3).cast_deg (by decide)
  have hw4s : VSpec R 4 4 (-1) (w 4) := (hw 4).cast_deg (by decide)
  refine ⟨⟨y 7, D2, -(p1V R (ac R 0) * w 2 + p1V R (ac R 1) * w 3 + p1V R (ac R 2) * w 4 + y 3), -w 1,
    hy7s, hD2, (((((VSpec.ofC0 (c0_ac R 0)).mul hw2s).add ((VSpec.ofC0 (c0_ac R 1)).mul hw3s)).add
      ((VSpec.ofC0 (c0_ac R 2)).mul hw4s)).add hy3s).neg, hw1s.neg, hy7d, dD2, ?_, ?_⟩⟩
  · simp only [vd_neg, vd_add,
      vd_mul0_cl R (VSpec.ofC0 (c0_ac R _)).mem (VClosed0.ofC0 (c0_ac R _)).closed, hw2d, hw3d, hw4d,
      mul_neg, mul_sub]
    rw [← hy3e]; abel
  · rw [vd_neg]
    have h1 : p1V R (avR R 2) = -s1 + p1V R (abR R 3) * D2 - p1V R (yR R) * U.lam3 +
        p1V R (acR R 4) * y 7 - p1V R (xR R) * y 3 + p1V R (acR R 3) * U.dInf := by
      dsimp only [s1]; abel
    rw [h1, ← hw1e]; simp only [p1V_mul, mul_neg, mul_add, mul_assoc]; abel

end IntegralARC.ProjectiveLine
