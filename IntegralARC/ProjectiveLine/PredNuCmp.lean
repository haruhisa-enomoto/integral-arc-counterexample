/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredRel3
public import IntegralARC.ProjectiveLine.PredNuMap
public import IntegralARC.ProjectiveLine.PredNuJ

/-! # Comparison homotopy `γ : X ∘ ν̃ ≈ j^* ν` (Proposition 3.9, Step 4)

Given `N : PredNuRel3Data R D H` over `vAlg R := p1LocV R true`, constructs a degree-`-1` chain
homotopy `γ = (g1, g0)` on `R̃(-1)` comparing `X ∘ ν̃` to `j^* ν` (via `predJ1, predJ0, predJY,
predJX` from `PredNuMap.lean`) with exact normalization at `∞` (`g1 2 = K(11)` and `g0 3 = K(8)`
strictly, with zero remainder):
1. `PredNuInfData`: exposes `(dInf, lam3, lam2, mu2, mu0)` from `Tri1_1` (`inl 6`) and `Tri1_0`
   (`inl 5`) (extending the private `nuInf_factor_cInf` in `PredDiv.lean`).
2. `PredP1Idx` (6 generators) and `p1Rel3Cx_acyclic`: acyclicity of the 12-slot complex on
   `P ⊕ P(1)` via a `base = 0` (`3 × 3` diagonal) / `base = 1` (`6 × 6` unimodular) split.
3. `CmpAbqIdx`, `h1Map`, `eH0Cone_acyclic`, and `predCmpAbqCx_acyclic`: acyclicity of `cone(eH0)`
   (factoring `eH0` through `P(2)(-1)₀`) and of the `abq`-quotient 12-slot complex.
4. `PredGammaData` and `exists_predGamma`: builds the cocycle `z = F - G`, shifts slots `8, 11`
   by `K(8), K(11)` so `z'(8) = 0, z'(11) = 0`, solves on `abq`, gauges `y_abq(11) = 0` and
   `y_abq(8) = 0` via `h2Cone_v2_acyclic` and `eH0Cone_acyclic`, and solves the `c`-subcomplex
   (`E(3)(-1)`) in closed form with `y_c(8) = 0, y_c(11) = 0`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open DifferentialGradedModule hiding shift cone
open scoped BigOperators

/-! ## Section 1: Extended `∞`-factorization `PredNuInfData` (`Tri1_1` + `Tri1_0`) -/

section NuInf

variable (R : Type) [CommRing R]

private lemma np_0_c : ((0 : ℤ).negOnePow : ℤ) = 1 := rfl
private lemma np_1_c : ((1 : ℤ).negOnePow : ℤ) = -1 := rfl
private lemma np_m1_c : ((-1 : ℤ).negOnePow : ℤ) = -1 := rfl
private lemma np_m2_c : ((-2 : ℤ).negOnePow : ℤ) = 1 := rfl

private lemma vd_mul_c {m : ℤ} {x y : (vAlg R).A} (hx : x ∈ (vAlg R).grading m) :
    (vAlg R).d (x * y) = (vAlg R).d x * y + (m.negOnePow : ℤ) • (x * (vAlg R).d y) :=
  DGA.leibniz_left (vAlg R) hx y

/-- Full `∞`-factorization of `ν|_∞` through `c|_∞` from `Tri1_1` and `Tri1_0`, including the
`P₁` and `P₀` compatibility fillers `mu2` and `mu0`. -/
structure PredNuInfData : Type where
  dInf : (vAlg R).A
  lam3 : (vAlg R).A
  lam2 : (vAlg R).A
  mu2 : (vAlg R).A
  mu0 : (vAlg R).A
  dInf_spec : VSpec R 4 4 0 dInf
  lam3_spec : VSpec R 3 4 (-1) lam3
  lam2_spec : VSpec R 2 4 (-2) lam2
  mu2_spec : VSpec R 1 4 (-2) mu2
  mu0_spec : VSpec R 0 4 (-3) mu0
  d_dInf : (vAlg R).d dInf = 0
  d_lam3 : (vAlg R).d lam3 = p1V R (av R 2) - p1V R (ac R 3) * dInf
  d_lam2 : (vAlg R).d lam2 = p1V R (avR R 3) - p1V R (acR R 4) * dInf - p1V R (xR R) * lam3
  d_mu2 : (vAlg R).d mu2 = p1V R (ar3 R 1 - ah1 R * avR R 2) -
    p1V R (ah1 R * yR R) * lam3 - p1V R (tri1Beta R 3) * dInf
  d_mu0 : (vAlg R).d mu0 = p1V R (pA R (.rel3S 2) rfl) - p1V R (xP R) * mu2 +
    p1V R (yP R * ah1 R) * lam2 + p1V R (ah0 R) * lam3 - p1V R (tri1Gamma R 3) * dInf

set_option maxHeartbeats 800000 in
/-- Existence of `PredNuInfData R` in `vAlg R := p1LocV R true`. -/
theorem exists_predNuInfData : Nonempty (PredNuInfData R) := by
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
    | 0 => p1V R (pA R (.rel3S 2) rfl)
    | 1 => p1V R (-(ah1 R * avR R 3))
    | 2 => p1V R (-(ar3 R 1 - ah1 R * avR R 2))
    | 3 => p1V R (av R 2)
    | _ => 0
  obtain ⟨y, hy, hdy⟩ := p1V_col_contract R (.inl 6) (s := 8) rfl
    ![0, 1, 1, 3, 4, 4, 4, 4] ![1, 0, 0, -1, -2, -2, -2, -2] δ6
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R)
    (r := 4) (q := -1) x6
    (fun b ↦ by
      fin_cases b <;> dsimp [x6]
      · exact (VSpec.ofHS (HasSpec.ofLabel R (.rel3S 2) rfl)).cast_deg (by decide)
      · exact (VSpec.ofHS ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 2 3) rfl)).neg).cast_deg (by decide)
      · exact (VSpec.ofHS ((HasSpec.ofLabel R (.rel3 1) rfl).sub ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 2 2) rfl))).neg).cast_deg (by decide)
      · exact (VSpec.ofC0 (c0_av R 2)).cast_deg (by decide)
      all_goals exact VSpec.zero)
    (fun b ↦ by
      fin_cases b <;> rw [Fin.sum_univ_eight] <;> dsimp [δ6, x6, Fin.isValue]
      · simp only [zero_mul, mul_zero, add_zero, zero_add, np_1_c, neg_one_zsmul, p1V_d, dp_pA,
          p1LabelBoundary, p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_add, mul_sub, mul_neg, neg_mul, mul_assoc]; abel
      · simp only [zero_mul, mul_zero, add_zero, zero_add, np_0_c, one_zsmul]
        rw [p1V_d, map_neg, dp_c0_m R (c0_h1 R), dp_pA]
        simp only [p1LabelBoundary, p1V_neg, p1V_mul, mul_neg, mul_assoc]; abel
      · simp only [zero_mul, mul_zero, add_zero, zero_add, np_0_c, one_zsmul]
        rw [p1V_d, map_neg, map_sub, dp_pA, dp_c0_m R (c0_h1 R), dp_pA]
        simp only [p1LabelBoundary, p1V_sub, p1V_neg, p1V_mul, mul_sub, mul_neg, mul_assoc]; abel
      · simp only [zero_mul, mul_zero, add_zero, zero_add, p1V_d, (c0_av R 2).closed, p1V_zero, smul_zero]
      all_goals simp only [zero_mul, add_zero, vd_zero, smul_zero])
  have hy4d : (vAlg R).d (y 4) = 0 := by have := hdy 4; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this; simpa only [zero_mul, add_zero, zero_add, np_m2_c, one_zsmul] using this
  have hy5d : (vAlg R).d (y 5) = 0 := by have := hdy 5; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this; simpa only [zero_mul, add_zero, zero_add, np_m2_c, one_zsmul] using this
  have hy6d : (vAlg R).d (y 6) = 0 := by have := hdy 6; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this; simpa only [zero_mul, add_zero, zero_add, np_m2_c, one_zsmul] using this
  have hy7d : (vAlg R).d (y 7) = 0 := by have := hdy 7; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this; simpa only [zero_mul, add_zero, zero_add, np_m2_c, one_zsmul] using this
  have hy3e : p1V R (ac R 0) * y 4 + p1V R (ac R 1) * y 5 + p1V R (ac R 2) * y 6 +
      p1V R (ac R 3) * y 7 + -((vAlg R).d (y 3)) = p1V R (av R 2) := by
    have := hdy 3; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this
    simpa only [zero_mul, add_zero, zero_add, np_m1_c, neg_one_zsmul] using this
  have hy2e : (vAlg R).d (y 2) = -(p1V R (ar3 R 1 - ah1 R * avR R 2)) - p1V R (ah1 R * yR R) * y 3 +
      p1V R (tri1Beta R 0) * y 4 + p1V R (tri1Beta R 1) * y 5 + p1V R (tri1Beta R 2) * y 6 +
      p1V R (tri1Beta R 3) * y 7 := by
    have := hdy 2; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this
    simp only [zero_mul, add_zero, zero_add, np_0_c, one_zsmul, p1V_neg, neg_mul] at this
    rw [← this]; abel
  have hy1e : (vAlg R).d (y 1) = -(p1V R (ah1 R * avR R 3)) - p1V R (ah1 R * xR R) * y 3 +
      p1V R (ar1 R 0) * y 4 + p1V R (ar1 R 1) * y 5 + p1V R (ar1 R 2) * y 6 +
      p1V R (ah1 R * acR R 4) * y 7 := by
    have := hdy 1; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this
    simp only [tri1Alpha, zero_mul, add_zero, zero_add, np_0_c, one_zsmul, p1V_neg, neg_mul] at this
    rw [← this]; abel
  have hy0e : (vAlg R).d (y 0) = p1V R (yP R) * y 1 - p1V R (xP R) * y 2 + p1V R (ah0 R) * y 3 +
      p1V R (tri1Gamma R 0) * y 4 + p1V R (tri1Gamma R 1) * y 5 + p1V R (tri1Gamma R 2) * y 6 +
      p1V R (tri1Gamma R 3) * y 7 - p1V R (pA R (.rel3S 2) rfl) := by
    have := hdy 0; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this
    simp only [zero_mul, add_zero, zero_add, np_1_c, neg_one_zsmul, p1V_neg, neg_mul] at this
    rw [← this]; abel
  have hy7s : VSpec R 4 4 0 (y 7) := (hy 7).cast_deg (by decide)
  have hy3s : VSpec R 3 4 (-1) (y 3) := (hy 3).cast_deg (by decide)
  have hy2s : VSpec R 1 4 (-2) (y 2) := (hy 2).cast_deg (by decide)
  have hy0s : VSpec R 0 4 (-3) (y 0) := (hy 0).cast_deg (by decide)
  let δ5 (j i : Fin 5) : (vAlg R).A := match j.1, i.1 with
    | 0, 1 => p1V R (ah1 R)
    | 1, 2 => p1V R (xR R * ac R 0) | 1, 3 => p1V R (xR R * ac R 1) | 1, 4 => p1V R (xR R * ac R 2)
    | 0, 2 => p1V R (ar1 R 0) | 0, 3 => p1V R (ar1 R 1) | 0, 4 => p1V R (ar1 R 2)
    | _, _ => 0
  let s1 := -(p1V R (avR R 3) - p1V R (acR R 4) * y 7 + p1V R (xR R) * y 3)
  let x5 : Fin 5 → (vAlg R).A := fun i ↦ match i.1 with
    | 0 => y 1 | 1 => s1 | 2 => y 4 | 3 => y 5 | _ => y 6
  obtain ⟨w, hw, hdw⟩ := p1V_col_contract R (.inl 5) (s := 5) rfl
    ![1, 2, 4, 4, 4] ![1, 0, -1, -1, -1] δ5
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R)
    (r := 4) (q := -1) x5
    (fun b ↦ by
      fin_cases b <;> dsimp [x5]
      · exact (hy 1).cast_deg (by decide)
      · exact (((VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 3) rfl)).sub
          ((VSpec.ofHS (HasSpec.ofLabel R (.cR 4) rfl)).mul hy7s |>.cast_deg (by decide))).add
          ((VSpec.ofC0 (c0_xR R)).mul hy3s |>.cast_deg (by decide))).neg
      · exact (hy 4).cast_deg (by decide)
      · exact (hy 5).cast_deg (by decide)
      · exact (hy 6).cast_deg (by decide))
    (fun b ↦ by
      fin_cases b <;> rw [Fin.sum_univ_five] <;> dsimp [δ5, x5, Fin.isValue]
      · simp only [zero_mul, add_zero, zero_add, neg_one_zsmul, s1, mul_neg, mul_add, mul_sub, hy1e,
          p1V_mul, mul_assoc]; abel
      · simp only [zero_mul, add_zero, zero_add, np_0_c, one_zsmul, s1, vd_neg, vd_add, vd_sub,
          vd_mul_rcl R (VSpec.ofHS (HasSpec.ofLabel R (.cR 4) rfl)).mem hy7d,
          vd_mul0_cl R (VSpec.ofC0 (c0_xR R)).mem (VClosed0.ofC0 (c0_xR R)).closed,
          p1V_d, dp_pA, p1LabelBoundary, p1V_mul]
        have h := congrArg (p1V R (xR R) * ·) hy3e
        simp only [mul_add, mul_neg, mul_assoc] at h ⊢
        rw [← h]; abel
      · simp only [zero_mul, add_zero, zero_add, hy4d, smul_zero]
      · simp only [zero_mul, add_zero, zero_add, hy5d, smul_zero]
      · simp only [zero_mul, add_zero, zero_add, hy6d, smul_zero])
  have hw2d : (vAlg R).d (w 2) = -y 4 := by
    have := hdw 2; rw [Fin.sum_univ_five] at this; dsimp [δ5, x5, Fin.isValue] at this
    simp only [zero_mul, add_zero, zero_add, np_m1_c, neg_one_zsmul] at this; exact neg_eq_iff_eq_neg.mp this
  have hw3d : (vAlg R).d (w 3) = -y 5 := by
    have := hdw 3; rw [Fin.sum_univ_five] at this; dsimp [δ5, x5, Fin.isValue] at this
    simp only [zero_mul, add_zero, zero_add, np_m1_c, neg_one_zsmul] at this; exact neg_eq_iff_eq_neg.mp this
  have hw4d : (vAlg R).d (w 4) = -y 6 := by
    have := hdw 4; rw [Fin.sum_univ_five] at this; dsimp [δ5, x5, Fin.isValue] at this
    simp only [zero_mul, add_zero, zero_add, np_m1_c, neg_one_zsmul] at this; exact neg_eq_iff_eq_neg.mp this
  have hw1e : p1V R (xR R * ac R 0) * w 2 + p1V R (xR R * ac R 1) * w 3 +
      p1V R (xR R * ac R 2) * w 4 + (vAlg R).d (w 1) = s1 := by
    have := hdw 1; rw [Fin.sum_univ_five] at this; dsimp [δ5, x5, Fin.isValue] at this
    simpa only [zero_mul, add_zero, zero_add, np_0_c, one_zsmul] using this
  have hw0e : (vAlg R).d (w 0) = p1V R (ah1 R) * w 1 + p1V R (ar1 R 0) * w 2 +
      p1V R (ar1 R 1) * w 3 + p1V R (ar1 R 2) * w 4 - y 1 := by
    have := hdw 0; rw [Fin.sum_univ_five] at this; dsimp [δ5, x5, Fin.isValue] at this
    simp only [zero_mul, add_zero, zero_add, np_1_c, neg_one_zsmul] at this; rw [← this]; abel
  have hw0s : VSpec R 1 4 (-3) (w 0) := (hw 0).cast_deg (by decide)
  have hw1s : VSpec R 2 4 (-2) (w 1) := (hw 1).cast_deg (by decide)
  have hw2s : VSpec R 4 4 (-1) (w 2) := (hw 2).cast_deg (by decide)
  have hw3s : VSpec R 4 4 (-1) (w 3) := (hw 3).cast_deg (by decide)
  have hw4s : VSpec R 4 4 (-1) (w 4) := (hw 4).cast_deg (by decide)
  have hdb : ∀ k : Fin 4, (vAlg R).d (p1V R (tri1Beta R k)) = p1V R (ah1 R * yR R) * p1V R (ac R k) := by
    intro k; fin_cases k <;> simp only [tri1Beta, Fin.isValue, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
      p1V_d, map_sub, dp_pA, dp_c0_m R (c0_h1 R),
      vd_mul0_cl R (VClosed0.ofC0 (c0_h1 R)).spec.mem (VClosed0.ofC0 (c0_h1 R)).closed,
      p1LabelBoundary, p1V_sub, p1V_mul, mul_sub, mul_assoc] <;> try abel
  have hdg : ∀ k : Fin 3, (vAlg R).d (p1V R (tri1Gamma R k.castSucc)) =
      -(p1V R (yP R) * p1V R (ar1 R k)) + p1V R (xP R) * p1V R (tri1Beta R k.castSucc) +
        p1V R (ah0 R) * p1V R (ac R k.castSucc) := by
    intro k; fin_cases k <;> simp only [tri1Gamma, tri1Beta, Fin.isValue, Fin.mk_zero, Fin.mk_one,
      Fin.reduceFinMk, Fin.castSucc_zero, Fin.castSucc_one,
      show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl, p1V_d, map_neg, dp_pA, p1LabelBoundary,
      p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_add, mul_sub, mul_neg, neg_mul, neg_neg, mul_assoc] <;> try abel
  have hbs : ∀ k : Fin 4, VSpec R 1 4 (-1) (p1V R (tri1Beta R k)) := fun k ↦ by
    fin_cases k <;> simp only [tri1Beta, Fin.isValue]
    · exact VSpec.ofHS ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 0) rfl))
    · exact VSpec.ofHS ((HasSpec.ofLabel R (.rel1 0) rfl).sub ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 1) rfl)))
    · exact VSpec.ofHS ((HasSpec.ofLabel R (.rel1 1) rfl).sub ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 2) rfl)))
    · exact VSpec.ofHS ((HasSpec.ofLabel R (.rel1 2) rfl).sub ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 3) rfl)))
  have hgs : ∀ k : Fin 4, VSpec R 0 4 (-2) (p1V R (tri1Gamma R k)) := fun k ↦ by
    fin_cases k <;> simp only [tri1Gamma, Fin.isValue] <;> first
      | exact VSpec.ofHS (HasSpec.ofLabel R (.rel1S _) rfl).neg
      | exact VSpec.ofHS (HasSpec.ofLabel R (.rel1S _) rfl)
  let lam3 := -(p1V R (ac R 0) * w 2 + p1V R (ac R 1) * w 3 + p1V R (ac R 2) * w 4 + y 3)
  let mu2 := -(y 2 - p1V R (tri1Beta R 0) * w 2 - p1V R (tri1Beta R 1) * w 3 - p1V R (tri1Beta R 2) * w 4)
  let mu0 := -(y 0 + p1V R (yP R) * w 0 + p1V R (tri1Gamma R 0) * w 2 +
    p1V R (tri1Gamma R 1) * w 3 + p1V R (tri1Gamma R 2) * w 4)
  refine ⟨⟨y 7, lam3, -w 1, mu2, mu0, hy7s,
    (((((VSpec.ofC0 (c0_ac R 0)).mul hw2s).add ((VSpec.ofC0 (c0_ac R 1)).mul hw3s)).add
      ((VSpec.ofC0 (c0_ac R 2)).mul hw4s)).add hy3s).neg,
    hw1s.neg,
    (((hy2s.sub ((hbs 0).mul hw2s)).sub ((hbs 1).mul hw3s)).sub ((hbs 2).mul hw4s)).neg,
    ((((hy0s.add ((VSpec.ofC0 (c0_yP R)).mul hw0s)).add ((hgs 0).mul hw2s)).add
      ((hgs 1).mul hw3s)).add ((hgs 2).mul hw4s)).neg,
    hy7d, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only [lam3]; simp only [vd_neg, vd_add,
      vd_mul0_cl R (VSpec.ofC0 (c0_ac R _)).mem (VClosed0.ofC0 (c0_ac R _)).closed, hw2d, hw3d, hw4d, mul_neg]
    rw [← hy3e]; abel
  · dsimp only [lam3]; rw [vd_neg]
    have h1 : p1V R (avR R 3) = p1V R (acR R 4) * y 7 - p1V R (xR R) * y 3 - s1 := by dsimp only [s1]; abel
    rw [h1, ← hw1e]; simp only [p1V_mul, mul_neg, mul_add, mul_assoc]; abel
  · dsimp only [mu2, lam3]
    simp only [vd_neg, vd_sub, hy2e, vd_mul_c R (hbs _).mem, hdb, hw2d, hw3d, hw4d, np_m1_c,
      neg_one_zsmul, mul_neg, neg_neg, mul_add, mul_assoc]; abel
  · dsimp only [mu0, mu2, lam3]
    have hg0 := hdg 0; have hg1 := hdg 1; have hg2 := hdg 2
    simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at hg0 hg1 hg2
    simp only [vd_neg, vd_add, hy0e, vd_mul0_cl R (VSpec.ofC0 (c0_yP R)).mem (VClosed0.ofC0 (c0_yP R)).closed,
      hw0e, vd_mul_c R (hgs _).mem, hg0, hg1, hg2, hw2d, hw3d, hw4d, np_m2_c, one_zsmul,
      p1V_mul, mul_neg, neg_mul, mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel

end NuInf

/-! ## Section 2: Generic `cone` composition acyclicity and 6-gen model `p1Rel3Cx` -/

section P1Model

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}

/-- If `cone F` and `cone G` are acyclic for composable `MapData` `F : T₂ → T₁`, `G : T₃ → T₂`,
then `cone (F ∘ G)` is acyclic. -/
lemma isAcyclic_cone_comp {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    {T₁ : Data A ι₁} {T₂ : Data A ι₂} {T₃ : Data A ι₃}
    (F : MapData T₂ T₁) (G : MapData T₃ T₂)
    (hF : IsAcyclic (cone F)) (hG : IsAcyclic (cone G)) :
    IsAcyclic (cone (show MapData T₃ T₁ from
      { φ := fun a c ↦ ∑ b : ι₂, F.φ a b * G.φ b c
        mem := fun a c ↦ Submodule.sum_mem _ fun b _ ↦ by
          have hm := SetLike.mul_mem_graded (F.mem a b) (G.mem b c)
          rwa [show T₂.deg b - T₁.deg a + (T₃.deg c - T₂.deg b) = T₃.deg c - T₁.deg a by ring] at hm
        left := fun a c ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by rw [← mul_assoc, F.left]
        right := fun a c ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by rw [mul_assoc, G.right]
        chain := fun a c ↦ by
          have hd : ∀ b, (T₁.deg a).negOnePow • A.d (F.φ a b * G.φ b c) =
              ((T₁.deg a).negOnePow • A.d (F.φ a b)) * G.φ b c +
                F.φ a b * ((T₂.deg b).negOnePow • A.d (G.φ b c)) := fun b ↦ by
            rw [DGA.leibniz_left A (F.mem a b) (G.φ b c), Units.smul_def, Units.smul_def, Units.smul_def,
              smul_add, ← smul_mul_assoc, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
              show T₁.deg a + (T₂.deg b - T₁.deg a) = T₂.deg b by ring, mul_smul_comm]
          simp only [Units.smul_def, map_sum, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
          have hsum1 : (∑ i : ι₁, ∑ b : ι₂, T₁.δ a i * F.φ i b * G.φ b c) +
              (∑ b : ι₂, ((T₁.deg a).negOnePow : ℤ) • A.d (F.φ a b * G.φ b c)) =
              ∑ b : ι₂, ((∑ i : ι₁, T₁.δ a i * F.φ i b + ((T₁.deg a).negOnePow : ℤ) • A.d (F.φ a b)) * G.φ b c +
                F.φ a b * (((T₂.deg b).negOnePow : ℤ) • A.d (G.φ b c))) := by
            rw [Finset.sum_comm, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hdb := hd b; simp only [Units.smul_def] at hdb
            rw [hdb, add_mul, Finset.sum_mul, add_assoc]
          rw [hsum1]
          simp_rw [show ∀ b, ∑ i : ι₁, T₁.δ a i * F.φ i b + ((T₁.deg a).negOnePow : ℤ) • A.d (F.φ a b) =
              ∑ j : ι₂, F.φ a j * T₂.δ j b from fun b ↦ F.chain a b]
          simp only [Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b j ↦ F.φ a j * (T₂.δ j b * G.φ b c)),
            ← Finset.sum_add_distrib]
          simp_rw [← Finset.mul_sum, ← mul_add]
          rw [Finset.sum_congr rfl fun b _ ↦ congrArg (F.φ a b * ·) (show
            ∑ j : ι₂, T₂.δ b j * G.φ j c + ((T₂.deg b).negOnePow : ℤ) • A.d (G.φ b c) =
              ∑ j : ι₃, G.φ b j * T₃.δ j c from G.chain b c)]
          simp only [Finset.mul_sum, ← mul_assoc]
          exact Finset.sum_comm })) := by
  let GF : MapData T₃ T₁ :=
    { φ := fun a c ↦ ∑ b : ι₂, F.φ a b * G.φ b c
      mem := fun a c ↦ Submodule.sum_mem _ fun b _ ↦ by
        have hm := SetLike.mul_mem_graded (F.mem a b) (G.mem b c)
        rwa [show T₂.deg b - T₁.deg a + (T₃.deg c - T₂.deg b) = T₃.deg c - T₁.deg a by ring] at hm
      left := fun a c ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by rw [← mul_assoc, F.left]
      right := fun a c ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by rw [mul_assoc, G.right]
      chain := fun a c ↦ by
        have hd : ∀ b, ((T₁.deg a).negOnePow : ℤ) • A.d (F.φ a b * G.φ b c) =
            (((T₁.deg a).negOnePow : ℤ) • A.d (F.φ a b)) * G.φ b c +
              F.φ a b * (((T₂.deg b).negOnePow : ℤ) • A.d (G.φ b c)) := fun b ↦ by
          rw [DGA.leibniz_left A (F.mem a b) (G.φ b c), smul_add, ← smul_mul_assoc, smul_smul,
            ← Units.val_mul, ← Int.negOnePow_add,
            show T₁.deg a + (T₂.deg b - T₁.deg a) = T₂.deg b by ring, mul_smul_comm]
        simp only [map_sum, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
        have hsum1 : (∑ i : ι₁, ∑ b : ι₂, T₁.δ a i * F.φ i b * G.φ b c) +
            (∑ b : ι₂, ((T₁.deg a).negOnePow : ℤ) • A.d (F.φ a b * G.φ b c)) =
            ∑ b : ι₂, ((∑ i : ι₁, T₁.δ a i * F.φ i b + ((T₁.deg a).negOnePow : ℤ) • A.d (F.φ a b)) * G.φ b c +
              F.φ a b * (((T₂.deg b).negOnePow : ℤ) • A.d (G.φ b c))) := by
          rw [Finset.sum_comm, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hd b, add_mul, Finset.sum_mul, add_assoc]
        rw [hsum1]
        simp_rw [show ∀ b, ∑ i : ι₁, T₁.δ a i * F.φ i b + ((T₁.deg a).negOnePow : ℤ) • A.d (F.φ a b) =
            ∑ j : ι₂, F.φ a j * T₂.δ j b from fun b ↦ F.chain a b]
        simp only [Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b j ↦ F.φ a j * (T₂.δ j b * G.φ b c)),
          ← Finset.sum_add_distrib]
        simp_rw [← Finset.mul_sum, ← mul_add]
        rw [Finset.sum_congr rfl fun b _ ↦ congrArg (F.φ a b * ·) (show
          ∑ j : ι₂, T₂.δ b j * G.φ j c + ((T₂.deg b).negOnePow : ℤ) • A.d (G.φ b c) =
            ∑ j : ι₃, G.φ b j * T₃.δ j c from G.chain b c)]
        simp only [Finset.mul_sum, ← mul_assoc]
        exact Finset.sum_comm }
  let hMap : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      {S : Data A α} {U : Data A β} (M : MapData U S) {q : ℤ} (v : β → A.A),
      (∀ c, v c ∈ A.grading (q - (U.deg c - 1))) →
      ∀ a, (∑ i, S.δ a i * (∑ c, M.φ i c * v c)) + sgn S a • A.d (∑ c, M.φ a c * v c) =
        ∑ c, M.φ a c * ((∑ l, U.δ c l * v l) + sgn U c • A.d (v c)) := by
    intro α β _ _ _ _ S U M q v hv a
    have h1 : ∑ i, S.δ a i * (∑ c, M.φ i c * v c) = ∑ c, (∑ i, S.δ a i * M.φ i c) * v c := by
      simp only [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    have h2 : sgn S a • A.d (∑ c, M.φ a c * v c) =
        ∑ c, ((sgn S a • A.d (M.φ a c)) * v c + M.φ a c * (sgn U c • A.d (v c))) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [DGA.leibniz_left A (M.mem a c) (v c), smul_add, ← smul_mul_assoc, smul_smul]
      change _ + (((S.deg a).negOnePow : ℤ) * ((U.deg c - S.deg a).negOnePow : ℤ)) • _ = _
      rw [← Units.val_mul, ← Int.negOnePow_add, show S.deg a + (U.deg c - S.deg a) = U.deg c by ring,
        mul_smul_comm]
    rw [h1, h2, ← Finset.sum_add_distrib]
    simp_rw [← add_assoc, ← add_mul, show ∀ c, ∑ i, S.δ a i * M.φ i c + sgn S a • A.d (M.φ a c) =
      ∑ l, M.φ a l * U.δ l c from fun c ↦ M.chain a c]
    simp only [Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun c l ↦ M.φ a l * (U.δ l c * v c)),
      ← Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum, ← mul_add]
  have hsgn_m1 : ∀ {α : Type} [Fintype α] [DecidableEq α] (U : Data A α) (c : α),
      (((U.deg c - 1).negOnePow : ℤ)) = -sgn U c := fun U c ↦ by
    change _ = -((U.deg c).negOnePow : ℤ)
    rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let x₁ : ι₁ → A.A := fun a ↦ ent (cone GF) x (.inl a)
  let x₃ : ι₃ → A.A := fun c ↦ ent (cone GF) x (.inr c)
  have hx₁ : ∀ a, x₁ a ∈ A.grading (m + 1 - T₁.deg a) := fun a ↦ (mem_grading_iff _).mp hx (.inl a)
  have hx₃ : ∀ c, x₃ c ∈ A.grading (m + 1 - (T₃.deg c - 1)) := fun c ↦ (mem_grading_iff _).mp hx (.inr c)
  have hdx₁ : ∀ a, (∑ i, T₁.δ a i * x₁ i) + (∑ c, (∑ b, F.φ a b * G.φ b c) * x₃ c) +
      sgn T₁ a • A.d (x₁ a) = 0 := fun a ↦ by
    have h := congrArg (fun z ↦ ent (cone GF) z (.inl a)) hdx
    rw [ent_d, Fintype.sum_sum_type] at h; exact h
  have hdx₃ : ∀ c, (∑ l, T₃.δ c l * x₃ l) + sgn T₃ c • A.d (x₃ c) = 0 := fun c ↦ by
    have h := congrArg (fun z ↦ ent (cone GF) z (.inr c)) hdx
    rw [ent_d, Fintype.sum_sum_type] at h
    change (∑ _ : ι₁, (0 : A.A) * _) + (∑ l, (-T₃.δ c l) * x₃ l) +
      ((T₃.deg c - 1).negOnePow : ℤ) • A.d (x₃ c) = 0 at h
    simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib,
      hsgn_m1 T₃ c, neg_smul, ← neg_add, neg_eq_zero] at h; exact h
  let uF : (module (cone F)).M := (⟨fun
    | .inl a => x₁ a
    | .inr b => ∑ c, G.φ b c * x₃ c, fun
    | .inl a => f_ent (cone GF) x (.inl a)
    | .inr b => by dsimp only [cone, Sum.elim_inr]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by rw [← mul_assoc, G.left]⟩ : sub (cone F))
  obtain ⟨yF, hyF, hdyF⟩ := exists_d_eq_of_acyclic hF m uF ((mem_grading_iff _).mpr
    (fun
      | .inl a => hx₁ a
      | .inr b => Submodule.sum_mem _ fun c _ ↦ by
          have hm := SetLike.mul_mem_graded (G.mem b c) (hx₃ c)
          rwa [show T₃.deg c - T₂.deg b + (m + 1 - (T₃.deg c - 1)) = m + 1 - (T₂.deg b - 1) by ring] at hm))
    (ent_ext _ (funext fun p ↦ by
      rw [ent_d, Fintype.sum_sum_type]
      cases p with
      | inl a =>
        have h := hdx₁ a
        change (∑ a₁, T₁.δ a a₁ * x₁ a₁) + (∑ b, F.φ a b * ∑ c, G.φ b c * x₃ c) +
          sgn T₁ a • A.d (x₁ a) = 0
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc] at h ⊢
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b c ↦ F.φ a b * (G.φ b c * x₃ c))]
        exact h
      | inr b =>
        change (∑ _ : ι₁, (0 : A.A) * _) + (∑ l, (-T₂.δ b l) * ∑ c, G.φ l c * x₃ c) +
          ((T₂.deg b - 1).negOnePow : ℤ) • A.d (∑ c, G.φ b c * x₃ c) = 0
        simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib,
          hsgn_m1 T₂ b, neg_smul, ← neg_add, neg_eq_zero]
        rw [hMap G x₃ hx₃ b]
        exact Finset.sum_eq_zero fun c _ ↦ by rw [hdx₃ c, mul_zero]))
  let y₁ : ι₁ → A.A := fun a ↦ ent (cone F) yF (.inl a)
  let y₂ : ι₂ → A.A := fun b ↦ ent (cone F) yF (.inr b)
  let uG : (module (cone G)).M := (⟨fun
    | .inl b => y₂ b
    | .inr c => x₃ c, fun
    | .inl b => f_ent (cone F) yF (.inr b)
    | .inr c => f_ent (cone GF) x (.inr c)⟩ : sub (cone G))
  obtain ⟨zG, hzG, hdzG⟩ := exists_d_eq_of_acyclic hG m uG ((mem_grading_iff _).mpr
    (fun
      | .inl b => by
          have hm : y₂ b ∈ A.grading (m - (T₂.deg b - 1)) := (mem_grading_iff _).mp hyF (.inr b)
          rwa [show m - (T₂.deg b - 1) = m + 1 - T₂.deg b by ring] at hm
      | .inr c => hx₃ c))
    (ent_ext _ (funext fun p ↦ by
      rw [ent_d, Fintype.sum_sum_type]
      cases p with
      | inl b =>
        have h := congrArg (fun z ↦ ent (cone F) z (.inr b)) hdyF
        rw [ent_d, Fintype.sum_sum_type] at h
        change (∑ _ : ι₁, (0 : A.A) * _) + (∑ l, (-T₂.δ b l) * y₂ l) +
          ((T₂.deg b - 1).negOnePow : ℤ) • A.d (y₂ b) = ∑ c, G.φ b c * x₃ c at h
        change (∑ l, T₂.δ b l * y₂ l) + (∑ c, G.φ b c * x₃ c) + sgn T₂ b • A.d (y₂ b) = 0
        simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib,
          hsgn_m1 T₂ b, neg_smul, ← neg_add] at h
        exact (fun {M : Type} [AddCommGroup M] {p q r : M} (h' : -(p + q) = r) ↦ (by
          rw [← h']; abel : p + r + q = 0)) h
      | inr c =>
        change (∑ _ : ι₂, (0 : A.A) * _) + (∑ l, (-T₃.δ c l) * x₃ l) +
          ((T₃.deg c - 1).negOnePow : ℤ) • A.d (x₃ c) = 0
        simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib,
          hsgn_m1 T₃ c, neg_smul, ← neg_add, neg_eq_zero, hdx₃ c]))
  let z₂ : ι₂ → A.A := fun b ↦ ent (cone G) zG (.inl b)
  let z₃ : ι₃ → A.A := fun c ↦ ent (cone G) zG (.inr c)
  have hz₂ : ∀ b, z₂ b ∈ A.grading (m - 1 - (T₂.deg b - 1)) := fun b ↦ by
    have hm : z₂ b ∈ A.grading (m - T₂.deg b) := (mem_grading_iff _).mp hzG (.inl b)
    rwa [show m - T₂.deg b = m - 1 - (T₂.deg b - 1) by ring] at hm
  refine ⟨(⟨fun
    | .inl a => y₁ a + ∑ b, F.φ a b * z₂ b
    | .inr c => z₃ c, fun
    | .inl a => by
        dsimp only [cone, Sum.elim_inl]
        rw [mul_add, show T₁.f a * y₁ a = y₁ a from f_ent (cone F) yF (.inl a), Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun b _ ↦ by rw [← mul_assoc, F.left]
    | .inr c => f_ent (cone G) zG (.inr c)⟩ : sub (cone GF)),
    (mem_grading_iff _).mpr (fun
      | .inl a => Submodule.add_mem _ ((mem_grading_iff _).mp hyF (.inl a))
          (Submodule.sum_mem _ fun b _ ↦ by
            have hm := SetLike.mul_mem_graded (F.mem a b) (show z₂ b ∈ A.grading (m - T₂.deg b) from (mem_grading_iff _).mp hzG (.inl b))
            rwa [show T₂.deg b - T₁.deg a + (m - T₂.deg b) = m - T₁.deg a by ring] at hm)
      | .inr c => (mem_grading_iff _).mp hzG (.inr c)),
    ent_ext _ (funext fun p ↦ by
      change (∑ r : ι₁ ⊕ ι₃, (cone GF).δ p r * _) + sgn (cone GF) p • A.d _ = ent (cone GF) x p
      rw [Fintype.sum_sum_type]
      cases p with
      | inl a =>
        have h1 := congrArg (fun z ↦ ent (cone F) z (.inl a)) hdyF
        rw [ent_d, Fintype.sum_sum_type] at h1
        have h2 : ∀ b, (∑ l, T₂.δ b l * z₂ l) + sgn T₂ b • A.d (z₂ b) = y₂ b - ∑ c, G.φ b c * z₃ c := fun b ↦ by
          have hb := congrArg (fun z ↦ ent (cone G) z (.inl b)) hdzG
          rw [ent_d, Fintype.sum_sum_type] at hb
          change (∑ l, T₂.δ b l * z₂ l) + (∑ c, G.φ b c * z₃ c) + sgn T₂ b • A.d (z₂ b) = y₂ b at hb
          exact (fun {M : Type} [AddCommGroup M] {p q r s : M} (h' : p + q + r = s) ↦ (by
            rw [← h']; abel : p + r = s - q)) hb
        have hF := hMap F z₂ hz₂ a
        simp_rw [h2, mul_sub, Finset.sum_sub_distrib] at hF
        change (∑ i, T₁.δ a i * (y₁ i + ∑ b, F.φ i b * z₂ b)) +
          (∑ c, (∑ b, F.φ a b * G.φ b c) * z₃ c) +
          sgn T₁ a • A.d (y₁ a + ∑ b, F.φ a b * z₂ b) = x₁ a
        simp only [mul_add, Finset.sum_add_distrib, map_add, smul_add, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        have hcomm : ∑ c, ∑ b, F.φ a b * (G.φ b c * z₃ c) = ∑ b, ∑ c, F.φ a b * (G.φ b c * z₃ c) :=
          Finset.sum_comm
        simp only [Finset.mul_sum, mul_assoc] at hF
        change (∑ i, T₁.δ a i * y₁ i) + (∑ b, F.φ a b * y₂ b) + sgn T₁ a • A.d (y₁ a) = x₁ a at h1
        rw [hcomm, ← h1]
        have hfin : ∀ {M : Type} [AddCommGroup M] {a₁ a₂ b₁ b₂ c₁ c₂ : M},
            a₂ + c₂ = b₁ - b₂ → (a₁ + a₂) + b₂ + (c₁ + c₂) = a₁ + b₁ + c₁ := by
          intro M _ a₁ a₂ b₁ b₂ c₁ c₂ h'
          have : a₂ = b₁ - b₂ - c₂ := eq_sub_of_add_eq h'; rw [this]; abel
        exact hfin hF
      | inr c =>
        have h := congrArg (fun z ↦ ent (cone G) z (.inr c)) hdzG
        rw [ent_d, Fintype.sum_sum_type] at h
        change (∑ _ : ι₂, (0 : A.A) * _) + (∑ l, (-T₃.δ c l) * z₃ l) + ((T₃.deg c - 1).negOnePow : ℤ) • A.d (z₃ c) = x₃ c at h
        change (∑ _ : ι₁, (0 : A.A) * _) + (∑ l, (-T₃.δ c l) * z₃ l) + ((T₃.deg c - 1).negOnePow : ℤ) • A.d (z₃ c) = x₃ c
        simpa only [zero_mul, Finset.sum_const_zero, zero_add] using h)⟩

end P1Model

section P1Rel3

variable (R : Type) [CommRing R]

/-- 6 generators of the untwisted model `P ⊕ P(1)`. -/
inductive PredP1Idx : Type
  | p0 | p1 | q0 | q1r | q1x | q1y
  deriving DecidableEq

namespace PredP1Idx

def all : List PredP1Idx := [.p0, .p1, .q0, .q1r, .q1x, .q1y]

theorem mem_all (i : PredP1Idx) : i ∈ all := by cases i <;> decide

instance : Fintype PredP1Idx := Fintype.ofList all mem_all

@[reducible] def vert : PredP1Idx → Fin 8
  | .p0 => 0 | .p1 => 1 | .q0 => 2 | _ => 3

@[reducible] def base : PredP1Idx → Fin 8
  | .p0 | .q1r => 0 | _ => 1

@[reducible] def deg : PredP1Idx → ℤ
  | .q1r => 1 | _ => 0

end PredP1Idx

def p1CmpDelta : PredP1Idx → PredP1Idx → (vAlg R).A
  | .q1r, .q1x => p1V R (yP R)
  | .q1r, .q1y => -p1V R (xP R)
  | _, _ => 0

lemma p1CmpDelta_spec (j i : PredP1Idx) :
    VSpec R j.base i.base (i.deg - j.deg + 1) (p1CmpDelta R j i) := by
  cases j <;> cases i <;> first
    | exact VSpec.zero | exact VSpec.ofC0 (c0_yP R) | exact (VSpec.ofC0 (c0_xP R)).neg

def p1CmpData : Data (vAlg R) PredP1Idx where
  deg := PredP1Idx.deg
  f i := eV R i.base
  f_mem i := eV_mem R i.base
  f_idem i := eV_idem R i.base
  f_d i := eV_d R i.base
  δ := p1CmpDelta R
  δ_mem j i := (p1CmpDelta_spec R j i).mem
  δ_left j i := (p1CmpDelta_spec R j i).left
  δ_right j i := (p1CmpDelta_spec R j i).right
  mc j l := by
    have hm : ∀ i : PredP1Idx, p1CmpDelta R j i * p1CmpDelta R i l = 0 := fun i ↦ by
      cases j <;> cases i <;> cases l <;> first | exact zero_mul _ | exact mul_zero _
    have hd : (vAlg R).d (p1CmpDelta R j l) = 0 := by
      cases j <;> cases l <;> simp [p1CmpDelta, vd_zero, vd_neg, p1V_d,
        (c0_xP (withPin := true) R).closed, (c0_yP (withPin := true) R).closed, p1V_zero]
    change (∑ i, _) + _ = 0; simp [hm, hd]

lemma p1CmpDelta_vert (j i : PredP1Idx) (h : j.vert ≠ i.vert) : (p1CmpData R).δ j i = 0 := by
  cases j <;> cases i <;> first | rfl | exact absurd rfl h

def p1S (a b : PredP1Idx) (x : (vAlg R).A) : TwistEnd.Mat (p1CmpData R) :=
  TwistEnd.single (p1CmpData R) a b x

lemma p1S_mem {a b : PredP1Idx} {m d : ℤ} {x : (vAlg R).A}
    (hx : VSpec R a.base b.base d x) (hd : d = m + b.deg - a.deg) :
    p1S R a b x ∈ TwistEnd.gr (p1CmpData R) m := by
  have hm := TwistEnd.single_mem (p1CmpData R) a b (hd ▸ hx.mem)
  exact (show m + b.deg - a.deg - b.deg + a.deg = m by ring) ▸ hm

lemma p1S_val (a b j i : PredP1Idx) (x : (vAlg R).A) :
    TwistEnd.val (p1CmpData R) (p1S R a b x) j i =
      if j = a ∧ i = b then eV R a.base * x * eV R b.base else 0 := rfl

def p1XP : TwistEnd.Mat (p1CmpData R) := p1S R .p0 .p1 (p1V R (xP R))
def p1YP : TwistEnd.Mat (p1CmpData R) := p1S R .p0 .p1 (p1V R (yP R))
def p1XR : TwistEnd.Mat (p1CmpData R) := p1S R .q0 .q1x (eV R 1)
def p1YR : TwistEnd.Mat (p1CmpData R) := p1S R .q0 .q1y (eV R 1)
def p1H1 : TwistEnd.Mat (p1CmpData R) := p1S R .p1 .q0 (eV R 1)
def p1H0 : TwistEnd.Mat (p1CmpData R) := p1S R .p0 .q1r (eV R 0)

def p1Rel3SlotData : SlotData (p1CmpData R) 8 PredP1Idx.vert 12 :=
  mkRel3SlotData R PredP1Idx.vert (p1XP R) (p1YP R) (p1XR R) (p1YR R) (p1H1 R) (p1H0 R)
    (p1S_mem R (VSpec.ofC0 (c0_xP R)) rfl) (p1S_mem R (VSpec.ofC0 (c0_yP R)) rfl)
    (p1S_mem R (eV_spec R 1) rfl) (p1S_mem R (eV_spec R 1) rfl)
    (p1S_mem R (eV_spec R 1) rfl) (p1S_mem R (eV_spec R 0) rfl)
    (TwistEnd.ext _ fun j l ↦ by
      have hxpl : eV R 0 * p1V R (xP R) = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).left
      have hxpr : p1V R (xP R) * eV R 1 = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).right
      rw [show TwistEnd.val (p1CmpData R) 0 j l = 0 from rfl,
        TwistEnd.val_dLin_homog _ (show p1XP R ∈ TwistEnd.gr (p1CmpData R) 0 from p1S_mem R (VSpec.ofC0 (c0_xP R)) rfl)]
      cases j <;> cases l <;>
        simp [p1XP, p1S_val, p1CmpData, p1CmpDelta, PredP1Idx.base, vd_zero,
          hxpl, hxpr, p1V_d, (c0_xP (withPin := true) R).closed, p1V_zero])
    (TwistEnd.ext _ fun j l ↦ by
      have hypl : eV R 0 * p1V R (yP R) = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).left
      have hypr : p1V R (yP R) * eV R 1 = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).right
      rw [show TwistEnd.val (p1CmpData R) 0 j l = 0 from rfl,
        TwistEnd.val_dLin_homog _ (show p1YP R ∈ TwistEnd.gr (p1CmpData R) 0 from p1S_mem R (VSpec.ofC0 (c0_yP R)) rfl)]
      cases j <;> cases l <;>
        simp [p1YP, p1S_val, p1CmpData, p1CmpDelta, PredP1Idx.base, vd_zero,
          hypl, hypr, p1V_d, (c0_yP (withPin := true) R).closed, p1V_zero])
    (TwistEnd.ext _ fun j l ↦ by
      rw [show TwistEnd.val (p1CmpData R) 0 j l = 0 from rfl,
        TwistEnd.val_dLin_homog _ (show p1XR R ∈ TwistEnd.gr (p1CmpData R) 0 from p1S_mem R (eV_spec R 1) rfl)]
      cases j <;> cases l <;>
        simp [p1XR, p1S_val, p1CmpData, p1CmpDelta, PredP1Idx.base, vd_zero, eV_idem, eV_d])
    (TwistEnd.ext _ fun j l ↦ by
      rw [show TwistEnd.val (p1CmpData R) 0 j l = 0 from rfl,
        TwistEnd.val_dLin_homog _ (show p1YR R ∈ TwistEnd.gr (p1CmpData R) 0 from p1S_mem R (eV_spec R 1) rfl)]
      cases j <;> cases l <;>
        simp [p1YR, p1S_val, p1CmpData, p1CmpDelta, PredP1Idx.base, vd_zero, eV_idem, eV_d])
    (TwistEnd.ext _ fun j l ↦ by
      rw [show TwistEnd.val (p1CmpData R) 0 j l = 0 from rfl,
        TwistEnd.val_dLin_homog _ (show p1H1 R ∈ TwistEnd.gr (p1CmpData R) 0 from p1S_mem R (eV_spec R 1) rfl)]
      cases j <;> cases l <;>
        simp [p1H1, p1S_val, p1CmpData, p1CmpDelta, PredP1Idx.base, vd_zero, eV_idem, eV_d])
    (TwistEnd.ext _ fun j l ↦ by
      rw [TwistEnd.val_dLin_homog _ (show p1H0 R ∈ TwistEnd.gr (p1CmpData R) (-1) from p1S_mem R (eV_spec R 0) rfl)]
      have hm1 : TwistEnd.val (p1CmpData R) (p1YP R * p1H1 R * p1XR R) j l =
          if j = .p0 ∧ l = .q1x then p1V R (yP R) else 0 := by
        change ∑ b : PredP1Idx, (∑ a : PredP1Idx, TwistEnd.val _ (p1YP R) j a * TwistEnd.val _ (p1H1 R) a b) *
          TwistEnd.val _ (p1XR R) b l = _
        have hypl : eV R 0 * p1V R (yP R) = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).left
        have hypr : p1V R (yP R) * eV R 1 = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).right
        cases j <;> cases l <;> simp [p1YP, p1H1, p1XR, p1S_val, PredP1Idx.base, eV_idem, hypl, hypr]
      have hm2 : TwistEnd.val (p1CmpData R) (p1XP R * p1H1 R * p1YR R) j l =
          if j = .p0 ∧ l = .q1y then p1V R (xP R) else 0 := by
        change ∑ b : PredP1Idx, (∑ a : PredP1Idx, TwistEnd.val _ (p1XP R) j a * TwistEnd.val _ (p1H1 R) a b) *
          TwistEnd.val _ (p1YR R) b l = _
        have hxpl : eV R 0 * p1V R (xP R) = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).left
        have hxpr : p1V R (xP R) * eV R 1 = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).right
        cases j <;> cases l <;> simp [p1XP, p1H1, p1YR, p1S_val, PredP1Idx.base, eV_idem, hxpl, hxpr]
      change _ = TwistEnd.val _ (p1YP R * p1H1 R * p1XR R) j l - TwistEnd.val _ (p1XP R * p1H1 R * p1YR R) j l
      rw [hm1, hm2]
      have hxpl : eV R 0 * p1V R (xP R) = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).left
      have hypl : eV R 0 * p1V R (yP R) = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).left
      cases j <;> cases l <;> simp [p1H0, p1S_val, p1CmpData, p1CmpDelta, PredP1Idx.base, PredP1Idx.deg,
        eV_idem, eV_d, vd_zero, np_m1_c, hxpl, hypl])
    (fun j i h ↦ by rw [p1XP, p1S_val]; exact ite_eq_right fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact h.elim (· rfl) (· rfl))
    (fun j i h ↦ by rw [p1YP, p1S_val]; exact ite_eq_right fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact h.elim (· rfl) (· rfl))
    (fun j i h ↦ by rw [p1XR, p1S_val]; exact ite_eq_right fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact h.elim (· rfl) (· rfl))
    (fun j i h ↦ by rw [p1YR, p1S_val]; exact ite_eq_right fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact h.elim (· rfl) (· rfl))
    (fun j i h ↦ by rw [p1H1, p1S_val]; exact ite_eq_right fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact h.elim (· rfl) (· rfl))
    (fun j i h ↦ by rw [p1H0, p1S_val]; exact ite_eq_right fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact h.elim (· rfl) (· rfl))

private def p1D3Mat (r c : Fin 3) : ℤ :=
  match r.1, c.1 with | 0, 0 => 1 | 1, 1 => -1 | 2, 2 => -1 | _, _ => 0

private def p1M6Mat (r c : Fin 6) : ℤ :=
  match r.1, c.1 with
  | 0, 0 => 1 | 1, 2 => 1 | 2, 1 => 1
  | 3, 0 => 1 | 3, 3 => -1 | 4, 2 => 1 | 4, 5 => -1 | 5, 4 => 1
  | _, _ => 0

private def p1M6Inv (r c : Fin 6) : ℤ :=
  match r.1, c.1 with
  | 0, 0 => 1 | 1, 2 => 1 | 2, 1 => 1
  | 3, 0 => 1 | 3, 3 => -1 | 4, 5 => 1 | 5, 1 => 1 | 5, 4 => -1
  | _, _ => 0

set_option maxHeartbeats 1600000 in
/-- The 18-generator 12-slot complex on `P ⊕ P(1)` is acyclic. -/
theorem p1Rel3Cx_acyclic :
    IsAcyclic (induceSlot (p1CmpData R) 8 PredP1Idx.vert (p1Rel3SlotData R) (p1CmpDelta_vert R)) := by
  let T := induceSlot (p1CmpData R) 8 PredP1Idx.vert (p1Rel3SlotData R) (p1CmpDelta_vert R)
  have hval : ∀ (a b : Fin 12) (u v : PredP1Idx),
      TwistEnd.val (p1CmpData R) ((p1Rel3SlotData R).mat a b) u v =
      match a.1, b.1 with
      | 0, 3 => if u = .p0 ∧ v = .p1 then -p1V R (yP R) else 0
      | 1, 3 => if u = .p0 ∧ v = .p1 then -p1V R (xP R) else 0
      | 1, 4 => if u = .p0 ∧ v = .p1 then p1V R (yP R) else 0
      | 2, 4 => if u = .p0 ∧ v = .p1 then -p1V R (xP R) else 0
      | 0, 5 | 1, 6 | 2, 7 => if u = .p0 ∧ v = .q0 then p1V R (xP R) else 0
      | 2, 8 => if u = .p0 ∧ v = .q0 then p1V R (yP R) else 0
      | 0, 9 => if u = .p0 ∧ v = .q1r then eV R 0 else 0
      | 1, 10 | 2, 11 => if u = .p0 ∧ v = .q1r then -eV R 0 else 0
      | 3, 9 | 4, 10 | 6, 9 | 7, 10 | 8, 11 =>
          if (if a.1 ≤ 4 then u = .p1 else u = .q0) ∧ v = .q1x then eV R 1 else 0
      | 5, 9 => if u = .q0 ∧ v = .q1y then eV R 1 else 0
      | 6, 10 | 7, 11 => if u = .q0 ∧ v = .q1y then -eV R 1 else 0
      | _, _ => 0 := by
    intro a b u v
    have hmul : ∀ (x y : TwistEnd.Mat (p1CmpData R)),
        TwistEnd.val (p1CmpData R) (x * y) u v =
          ∑ w : PredP1Idx, TwistEnd.val _ x u w * TwistEnd.val _ y w v := fun _ _ ↦ rfl
    have hneg : ∀ (x : TwistEnd.Mat (p1CmpData R)),
        TwistEnd.val (p1CmpData R) (-x) u v = -TwistEnd.val (p1CmpData R) x u v := fun _ ↦ rfl
    change TwistEnd.val (p1CmpData R) (mkRel3SlotMat R _ _ _ _ _ _ a b) u v = _
    rcases a with ⟨an, han⟩; rcases b with ⟨bn, hbn⟩
    unfold mkRel3SlotMat; dsimp only
    have hxpl : eV R 0 * p1V R (xP R) = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).left
    have hxpr : p1V R (xP R) * eV R 1 = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).right
    have hypl : eV R 0 * p1V R (yP R) = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).left
    have hypr : p1V R (yP R) * eV R 1 = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).right
    interval_cases an <;> interval_cases bn <;> (try dsimp only) <;>
      first | rfl | (simp only [hneg, hmul, p1XP, p1YP, p1XR, p1YR, p1H1, p1H0, p1S_val, PredP1Idx.base, eV_idem, hxpl, hxpr, hypl, hypr] <;> cases u <;> cases v <;> simp [eV_idem, hxpl, hxpr, hypl, hypr])
  have hp : ∀ p q : { p : Fin 12 × PredP1Idx // p.2.vert = (p1Rel3SlotData R).sv p.1 },
      q.1.2.base = 0 → ¬ p.1.2.base = 0 → T.δ p q = 0 := by
    rintro ⟨⟨a, u⟩, hu⟩ ⟨⟨b, v⟩, hv⟩ hqb hpb
    change (if a = b then _ else 0) + TwistEnd.val (p1CmpData R) ((p1Rel3SlotData R).mat a b) u v = 0
    have hd : p1CmpDelta R u v = 0 := by cases u <;> cases v <;> first | rfl | exact absurd rfl hpb | exact absurd hqb (by decide)
    rw [show (p1CmpData R).δ u v = 0 from hd, smul_zero, ite_self, zero_add, hval]
    have hu' : u ≠ .p0 := fun h ↦ by cases h; exact hpb rfl
    have hv' : v ≠ .q1x ∧ v ≠ .q1y := ⟨fun h ↦ by cases h; simp [PredP1Idx.base] at hqb, fun h ↦ by cases h; simp [PredP1Idx.base] at hqb⟩
    split <;> simp [hu', hv'.1, hv'.2]
  refine isAcyclic_of_split T (fun p ↦ p.1.2.base = 0) hp ?_ ?_
  · let mk0 : Fin 3 ⊕ Fin 3 → { p : Fin 12 × PredP1Idx // p.2.vert = (p1Rel3SlotData R).sv p.1 }
      | .inl 0 => ⟨(0, .p0), rfl⟩ | .inl 1 => ⟨(1, .p0), rfl⟩ | .inl 2 => ⟨(2, .p0), rfl⟩
      | .inr 0 => ⟨(9, .q1r), rfl⟩ | .inr 1 => ⟨(10, .q1r), rfl⟩ | .inr 2 => ⟨(11, .q1r), rfl⟩
    let e0 : Fin 3 ⊕ Fin 3 ≃ { p : { p : Fin 12 × PredP1Idx // p.2.vert = (p1Rel3SlotData R).sv p.1 } // p.1.2.base = 0 } :=
      { toFun := fun x ↦ ⟨mk0 x, by rcases x with k | k <;> fin_cases k <;> rfl⟩
        invFun := fun ⟨⟨⟨a, u⟩, _⟩, _⟩ ↦ match a.1, u with
          | 0, .p0 => .inl 0 | 1, .p0 => .inl 1 | 2, .p0 => .inl 2
          | 9, .q1r => .inr 0 | 10, .q1r => .inr 1 | _, _ => .inr 2
        left_inv := fun x ↦ by rcases x with k | k <;> fin_cases k <;> rfl
        right_inv := fun ⟨⟨⟨a, u⟩, hu⟩, hb⟩ ↦ by
          rcases a with ⟨an, han⟩
          cases u with
          | p0 => interval_cases an <;> first
              | exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext rfl) rfl))
              | (exfalso; simp [PredP1Idx.vert, p1Rel3SlotData, mkRel3SlotData, rel3SlotVert] at hu)
          | q1r => interval_cases an <;> first
              | exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext rfl) rfl))
              | (exfalso; simp [PredP1Idx.vert, p1Rel3SlotData, mkRel3SlotData, rel3SlotVert] at hu)
          | _ => cases hb }
    have hf12 : (0 : Fin 12).1 = 0 ∧ (1 : Fin 12).1 = 1 ∧ (2 : Fin 12).1 = 2 ∧ (3 : Fin 12).1 = 3 ∧
      (4 : Fin 12).1 = 4 ∧ (5 : Fin 12).1 = 5 ∧ (6 : Fin 12).1 = 6 ∧ (7 : Fin 12).1 = 7 ∧
      (8 : Fin 12).1 = 8 ∧ (9 : Fin 12).1 = 9 ∧ (10 : Fin 12).1 = 10 ∧ (11 : Fin 12).1 = 11 := by decide
    have he0d : ∀ u v : PredP1Idx, u.base = 0 → v.base = 0 → p1CmpDelta R u v = 0 := fun u v hu hv ↦ by
      cases u <;> cases v <;> first | rfl | exact absurd hu (by decide) | exact absurd hv (by decide)
    exact isAcyclic_of_reindex_p e0 (isAcyclic_of_congr
      (T₁ := intMatCol (eV R 0) (eV_mem R 0) (eV_idem R 0) (eV_d R 0) 2 p1D3Mat)
      (fun | .inl k => by fin_cases k <;> rfl | .inr k => by fin_cases k <;> rfl)
      (fun | .inl k => by fin_cases k <;> rfl | .inr k => by fin_cases k <;> rfl)
      (fun x y ↦ by
        change _ = (if _ then _ else 0) + TwistEnd.val (p1CmpData R) ((p1Rel3SlotData R).mat (e0 x).1.1.1 (e0 y).1.1.1) (e0 x).1.1.2 (e0 y).1.1.2
        rw [show (p1CmpData R).δ (e0 x).1.1.2 (e0 y).1.1.2 = 0 from he0d _ _ (e0 x).2 (e0 y).2,
          smul_zero, ite_self, zero_add, hval]
        rcases x with r | r <;> rcases y with c | c <;> fin_cases r <;> fin_cases c <;>
          simp only [intMatCol, p1D3Mat, e0, mk0, Equiv.coe_fn_mk, hf12, Fin.isValue,
            Fin.val_zero, Fin.val_one, Fin.val_two, Fin.mk_zero, Fin.mk_one,
            ↓reduceIte, reduceCtorEq, and_self, and_false, false_and, zero_zsmul, one_zsmul, neg_one_zsmul])
      (isAcyclic_of_intMatInv (eV R 0) (eV_mem R 0) (eV_idem R 0) (eV_d R 0) 2 p1D3Mat p1D3Mat
        (by decide) (by decide)))
  · let mk1 : Fin 6 ⊕ Fin 6 → { p : Fin 12 × PredP1Idx // p.2.vert = (p1Rel3SlotData R).sv p.1 }
      | .inl 0 => ⟨(3, .p1), rfl⟩ | .inl 1 => ⟨(4, .p1), rfl⟩
      | .inl 2 => ⟨(5, .q0), rfl⟩ | .inl 3 => ⟨(6, .q0), rfl⟩
      | .inl 4 => ⟨(7, .q0), rfl⟩ | .inl 5 => ⟨(8, .q0), rfl⟩
      | .inr 0 => ⟨(9, .q1x), rfl⟩ | .inr 1 => ⟨(9, .q1y), rfl⟩
      | .inr 2 => ⟨(10, .q1x), rfl⟩ | .inr 3 => ⟨(10, .q1y), rfl⟩
      | .inr 4 => ⟨(11, .q1x), rfl⟩ | .inr 5 => ⟨(11, .q1y), rfl⟩
    let e1 : Fin 6 ⊕ Fin 6 ≃ { p : { p : Fin 12 × PredP1Idx // p.2.vert = (p1Rel3SlotData R).sv p.1 } // ¬ p.1.2.base = 0 } :=
      { toFun := fun x ↦ ⟨mk1 x, by rcases x with k | k <;> fin_cases k <;> (dsimp only [mk1, PredP1Idx.base]; intro h; cases h)⟩
        invFun := fun ⟨⟨⟨a, u⟩, _⟩, _⟩ ↦ match a.1, u with
          | 3, .p1 => .inl 0 | 4, .p1 => .inl 1 | 5, .q0 => .inl 2
          | 6, .q0 => .inl 3 | 7, .q0 => .inl 4 | 8, .q0 => .inl 5
          | 9, .q1x => .inr 0 | 9, .q1y => .inr 1 | 10, .q1x => .inr 2
          | 10, .q1y => .inr 3 | 11, .q1x => .inr 4 | _, _ => .inr 5
        left_inv := fun x ↦ by rcases x with k | k <;> fin_cases k <;> rfl
        right_inv := fun ⟨⟨⟨a, u⟩, hu⟩, hb⟩ ↦ by
          rcases a with ⟨an, han⟩
          cases u <;> (try exact absurd rfl hb) <;> interval_cases an <;>
            first | exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext rfl) rfl)) | (simp [PredP1Idx.vert, p1Rel3SlotData, mkRel3SlotData, rel3SlotVert] at hu) }
    have hd0 : ∀ u v : PredP1Idx, u.base ≠ 0 → v.base ≠ 0 → p1CmpDelta R u v = 0 := fun u v hu hv ↦ by
      cases u <;> cases v <;> first | rfl | exact absurd rfl hu | exact absurd rfl hv
    have hf12 : (0 : Fin 12).1 = 0 ∧ (1 : Fin 12).1 = 1 ∧ (2 : Fin 12).1 = 2 ∧ (3 : Fin 12).1 = 3 ∧
      (4 : Fin 12).1 = 4 ∧ (5 : Fin 12).1 = 5 ∧ (6 : Fin 12).1 = 6 ∧ (7 : Fin 12).1 = 7 ∧
      (8 : Fin 12).1 = 8 ∧ (9 : Fin 12).1 = 9 ∧ (10 : Fin 12).1 = 10 ∧ (11 : Fin 12).1 = 11 := by decide
    have htri : ∀ (a b : Fin 12) (u v : PredP1Idx),
        (3 ≤ a.1 ∧ b.1 ≤ 8) ∨ 9 ≤ a.1 →
        TwistEnd.val (p1CmpData R) ((p1Rel3SlotData R).mat a b) u v = 0 := fun a b u v h ↦ by
      rw [hval]; rcases a with ⟨an, _⟩; rcases b with ⟨bn, _⟩
      dsimp only at h ⊢
      interval_cases an <;> interval_cases bn <;> first | omega | rfl
    have he1_lo : ∀ r : Fin 6, 3 ≤ (e1 (.inl r)).1.1.1.1 ∧ (e1 (.inl r)).1.1.1.1 ≤ 8 := fun r ↦ by
      fin_cases r <;> dsimp only [e1, mk1, Equiv.coe_fn_mk] <;> simp only [hf12] <;> omega
    have he1_hi : ∀ r : Fin 6, 9 ≤ (e1 (.inr r)).1.1.1.1 := fun r ↦ by
      fin_cases r <;> dsimp only [e1, mk1, Equiv.coe_fn_mk] <;> simp only [hf12] <;> omega
    exact isAcyclic_of_reindex_p e1 (isAcyclic_of_congr
      (T₁ := intMatCol (eV R 1) (eV_mem R 1) (eV_idem R 1) (eV_d R 1) 1 p1M6Mat)
      (fun | .inl k => by fin_cases k <;> rfl | .inr k => by fin_cases k <;> rfl)
      (fun | .inl k => by fin_cases k <;> rfl | .inr k => by fin_cases k <;> rfl)
      (fun x y ↦ by
        change _ = (if _ then _ else 0) + TwistEnd.val (p1CmpData R) ((p1Rel3SlotData R).mat (e1 x).1.1.1 (e1 y).1.1.1) (e1 x).1.1.2 (e1 y).1.1.2
        rw [show (p1CmpData R).δ (e1 x).1.1.2 (e1 y).1.1.2 = 0 from hd0 _ _ (e1 x).2 (e1 y).2,
          smul_zero, ite_self, zero_add]
        rcases x with r | r <;> rcases y with c | c
        · rw [htri _ _ _ _ (Or.inl ⟨(he1_lo r).1, (he1_lo c).2⟩)]; rfl
        · rw [hval]; fin_cases r <;> fin_cases c <;>
            simp only [intMatCol, p1M6Mat, e1, mk1, Equiv.coe_fn_mk, hf12, Fin.isValue, Fin.val_zero,
              Fin.val_one, Fin.val_two, Fin.val_mk, Fin.mk_zero, Fin.mk_one, Nat.reduceLeDiff, ↓reduceIte,
              reduceCtorEq, and_self, and_false, false_and, zero_zsmul, one_zsmul, neg_one_zsmul]
        · rw [htri _ _ _ _ (Or.inr (he1_hi r))]; rfl
        · rw [htri _ _ _ _ (Or.inr (he1_hi r))]; rfl)
      (isAcyclic_of_intMatInv (eV R 1) (eV_mem R 1) (eV_idem R 1) (eV_d R 1) 1 p1M6Mat p1M6Inv
        (by decide) (by decide)))

end P1Rel3

/-! ## Section 3: `eH0Cone_acyclic` and `predCmpAbqCx_acyclic` -/

section CmpAbq

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)

abbrev AbqR0 := { i : AbqIdx // i.1.vert = 2 }
abbrev AbqR1 := { j : AbqIdx // j.1.vert = 3 }
abbrev Rm1AbqIdx := AbqR0 ⊕ AbqR0 ⊕ AbqR1

instance : DecidableEq AbqIdx := Subtype.instDecidableEq
instance : DecidableEq AbqR0 := Subtype.instDecidableEq
instance : DecidableEq AbqR1 := Subtype.instDecidableEq
instance : DecidableEq Rm1AbqIdx := instDecidableEqSum

lemma pVal_predH1_noC (j i : PredIdx) (hi : isCIdx i = true) :
    pVal R (predH1 R D H) j i = 0 := by
  by_cases hj : j.vert = 1
  · have hje : j = .p1r ∨ j = .p1x ∨ j = .p1y := by
      cases j <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | simp [PredIdx.vert] at hj
    rw [pVal_predH1_eq R j hje i]
    cases i <;> (try simp [isCIdx] at hi) <;> rcases hje with rfl | rfl | rfl <;> rfl
  · exact pVal_predH1_cut R j i (Or.inl hj)

private lemma h2Phi_mul_XR (a : { a : P2Idx // a.vert = 2 }) (j : AbqR1) :
    ∑ i : AbqR0, h2Phi R D H a.1 i.1 * pVal R (predXR R D) i.1.1 j.1.1 =
      match a.1 with
      | .q0r => h2Phi R D H .q1rx j.1
      | .q0x => h2Phi R D H .q1xx j.1
      | .q0y => h2Phi R D H .q1yx j.1
      | _ => 0 := by
  have step : ∀ (u : PredIdx),
      ∑ i : AbqR0, pVal R (predH1 R D H) u i.1.1 * pVal R (predXR R D) i.1.1 j.1.1 =
        pVal R (predH1 R D H * predXR R D) u j.1.1 := fun u ↦ by
    change _ = ∑ i : PredIdx, pVal R (predH1 R D H) u i * pVal R (predXR R D) i j.1.1
    rw [show ∑ i : PredIdx, pVal R (predH1 R D H) u i * pVal R (predXR R D) i j.1.1 =
        ∑ i : AbqIdx, pVal R (predH1 R D H) u i.1 * pVal R (predXR R D) i.1 j.1.1 from
      sum_subtype_of_zero _ _ fun i hi ↦ by
        rw [pVal_predH1_noC R D H u i (by simpa using hi), zero_mul]]
    exact (sum_subtype_of_zero (fun i : AbqIdx ↦ i.1.vert = 2)
      (fun i ↦ pVal R (predH1 R D H) u i.1 * pVal R (predXR R D) i.1 j.1.1) fun i hi ↦ by
        rw [pVal_predH1_cut R u i.1 (Or.inr hi), zero_mul]).symm
  rcases a with ⟨a, ha⟩
  cases a with
  | q0r => exact step .p1r | q0x => exact step .p1x | q0y => exact step .p1y
  | _ => exact absurd ha (by decide)

private lemma h2Phi_mul_YR (a : { a : P2Idx // a.vert = 2 }) (j : AbqR1) :
    ∑ i : AbqR0, h2Phi R D H a.1 i.1 * pVal R (predYR R D) i.1.1 j.1.1 =
      match a.1 with
      | .q0r => h2Phi R D H .q1ry j.1
      | .q0x => h2Phi R D H .q1xy j.1
      | .q0y => h2Phi R D H .q1yy j.1
      | _ => 0 := by
  have step : ∀ (u : PredIdx),
      ∑ i : AbqR0, pVal R (predH1 R D H) u i.1.1 * pVal R (predYR R D) i.1.1 j.1.1 =
        pVal R (predH1 R D H * predYR R D) u j.1.1 := fun u ↦ by
    change _ = ∑ i : PredIdx, pVal R (predH1 R D H) u i * pVal R (predYR R D) i j.1.1
    rw [show ∑ i : PredIdx, pVal R (predH1 R D H) u i * pVal R (predYR R D) i j.1.1 =
        ∑ i : AbqIdx, pVal R (predH1 R D H) u i.1 * pVal R (predYR R D) i.1 j.1.1 from
      sum_subtype_of_zero _ _ fun i hi ↦ by
        rw [pVal_predH1_noC R D H u i (by simpa using hi), zero_mul]]
    exact (sum_subtype_of_zero (fun i : AbqIdx ↦ i.1.vert = 2)
      (fun i ↦ pVal R (predH1 R D H) u i.1 * pVal R (predYR R D) i.1 j.1.1) fun i hi ↦ by
        rw [pVal_predH1_cut R u i.1 (Or.inr hi), zero_mul]).symm
  rcases a with ⟨a, ha⟩
  cases a with
  | q0r => exact step .p1r | q0x => exact step .p1x | q0y => exact step .p1y
  | _ => exact absurd ha (by decide)

/-- Embed `AbqR0` into `R0Idx`. -/
@[reducible] def abqR0ToR0 (i : AbqR0) : R0Idx := ⟨i.1.1, i.2⟩
/-- Embed `AbqR1` into `R1Idx`. -/
@[reducible] def abqR1ToR1 (j : AbqR1) : R1Idx := ⟨j.1.1, j.2⟩
/-- Embed `Rm1AbqIdx` into `PredRm1Idx`. -/
@[reducible] def rm1AbqToRm1 : Rm1AbqIdx → PredRm1Idx
  | .inl i => .r0x (abqR0ToR0 i)
  | .inr (.inl i) => .r0y (abqR0ToR0 i)
  | .inr (.inr j) => .r0r (abqR1ToR1 j)

/-- Predicate selecting the `c`-generators inside `PredRm1Idx`. -/
@[reducible] def isCRm1 : PredRm1Idx → Bool
  | .r0x i | .r0y i => isCIdx i.1
  | .r0r j => isCIdx j.1

lemma isCRm1_hp (p q : PredRm1Idx) (hq : isCRm1 q = true) (hp : ¬ isCRm1 p = true) :
    predRm1Delta R D p q = 0 := by
  cases p with
  | r0x i => cases q with
    | r0x l => exact isCIdx_hp R D i.1 l.1 hq hp
    | r0y _ => rfl
    | r0r j =>
      rw [predRm1Delta, pVal_predYR_r0_r1]
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      cases j with
      | r1c m => cases i with
        | r0c _ => exact absurd rfl hp
        | r0a k | r0b k | r0qr k => fin_cases k <;> fin_cases m <;> rfl
        | r0q k => fin_cases k <;> fin_cases m <;> rfl
        | _ => simp [PredIdx.vert] at hi
      | r0c _ => simp [PredIdx.vert] at hj
      | _ => cases hq
  | r0y i => cases q with
    | r0x _ => rfl
    | r0y l => exact isCIdx_hp R D i.1 l.1 hq hp
    | r0r j =>
      rw [predRm1Delta, pVal_predXR_r0_r1]
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      cases j with
      | r1c m => cases i with
        | r0c _ => exact absurd rfl hp
        | r0a k | r0b k | r0qr k => fin_cases k <;> fin_cases m <;> exact neg_zero
        | r0q k => fin_cases k <;> fin_cases m <;> exact neg_zero
        | _ => simp [PredIdx.vert] at hi
      | r0c _ => simp [PredIdx.vert] at hj
      | _ => cases hq
  | r0r j => cases q with
    | r0r l => rw [show predRm1Delta R D (.r0r j) (.r0r l) = -(p1PredData R D).δ j.1 l.1 from rfl, isCIdx_hp R D j.1 l.1 hq hp, neg_zero]
    | _ => rfl

/-- `R̃(-1)₀_{abq}` twisted complex. -/
def rm1AbqData : Data (vAlg R) Rm1AbqIdx where
  deg p := (rm1AbqToRm1 p).deg
  f p := eV R (rm1AbqToRm1 p).base
  f_mem p := eV_mem R _
  f_idem p := eV_idem R _
  f_d p := eV_d R _
  δ p q := predRm1Delta R D (rm1AbqToRm1 p) (rm1AbqToRm1 q)
  δ_mem p q := (predRm1Data R D).δ_mem _ _
  δ_left p q := (predRm1Data R D).δ_left _ _
  δ_right p q := (predRm1Data R D).δ_right _ _
  mc p q := by
    have hp : ¬ isCRm1 (rm1AbqToRm1 p) = true := by rcases p with i | i | i <;> exact i.1.2
    have hfull : ∑ r : Rm1AbqIdx, predRm1Delta R D (rm1AbqToRm1 p) (rm1AbqToRm1 r) *
          predRm1Delta R D (rm1AbqToRm1 r) (rm1AbqToRm1 q) =
        ∑ r : PredRm1Idx, predRm1Delta R D (rm1AbqToRm1 p) r * predRm1Delta R D r (rm1AbqToRm1 q) := by
      have hsub := sum_subtype_of_zero (fun r : PredRm1Idx ↦ ¬ isCRm1 r = true)
        (fun r ↦ predRm1Delta R D (rm1AbqToRm1 p) r * predRm1Delta R D r (rm1AbqToRm1 q))
        fun r hr ↦ by rw [isCRm1_hp R D _ r (by simpa using hr) hp, zero_mul]
      rw [hsub]
      let e : Rm1AbqIdx ≃ { r : PredRm1Idx // ¬ isCRm1 r = true } :=
        { toFun := fun r ↦ ⟨rm1AbqToRm1 r, by rcases r with i | i | i <;> exact i.1.2⟩
          invFun := fun
            | ⟨.r0x ⟨i, hi⟩, h⟩ => .inl ⟨⟨i, h⟩, hi⟩
            | ⟨.r0y ⟨i, hi⟩, h⟩ => .inr (.inl ⟨⟨i, h⟩, hi⟩)
            | ⟨.r0r ⟨j, hj⟩, h⟩ => .inr (.inr ⟨⟨j, h⟩, hj⟩)
          left_inv := fun | .inl ⟨⟨_, _⟩, _⟩ | .inr (.inl ⟨⟨_, _⟩, _⟩) | .inr (.inr ⟨⟨_, _⟩, _⟩) => rfl
          right_inv := fun | ⟨.r0x ⟨_, _⟩, _⟩ | ⟨.r0y ⟨_, _⟩, _⟩ | ⟨.r0r ⟨_, _⟩, _⟩ => rfl }
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    change (∑ r : Rm1AbqIdx, _) + _ = 0
    rw [hfull]; exact (predRm1Data R D).mc _ _

abbrev P2V2 := { a : P2Idx // a.vert = 2 }
private abbrev P2V3 := { b : P2Idx // b.vert = 3 }
private abbrev P2m1Idx := P2V2 ⊕ P2V2 ⊕ P2V3

instance : DecidableEq P2V2 := Subtype.instDecidableEq
private instance : DecidableEq P2V3 := Subtype.instDecidableEq

private def p2XRVal (a : P2Idx) (b : P2Idx) : (vAlg R).A :=
  match a, b with
  | .q0r, .q1rx => eV R 0 | .q0x, .q1xx | .q0y, .q1yx => eV R 1 | _, _ => 0

private def p2YRVal (a : P2Idx) (b : P2Idx) : (vAlg R).A :=
  match a, b with
  | .q0r, .q1ry => eV R 0 | .q0x, .q1xy | .q0y, .q1yy => eV R 1 | _, _ => 0

private def p2m1Base : P2m1Idx → Fin 8
  | .inl a | .inr (.inl a) => a.1.base | .inr (.inr b) => b.1.base

private def p2m1Deg : P2m1Idx → ℤ
  | .inl a | .inr (.inl a) => a.1.deg | .inr (.inr b) => b.1.deg - 1

private def p2m1Delta : P2m1Idx → P2m1Idx → (vAlg R).A
  | .inl a₁, .inl a₂ | .inr (.inl a₁), .inr (.inl a₂) => p2Delta R a₁.1 a₂.1
  | .inl a, .inr (.inr b) => p2YRVal R a.1 b.1
  | .inr (.inl a), .inr (.inr b) => -p2XRVal R a.1 b.1
  | .inr (.inr b₁), .inr (.inr b₂) => -p2Delta R b₁.1 b₂.1
  | _, _ => 0

private def p2m1Data : Data (vAlg R) P2m1Idx where
  deg := p2m1Deg
  f p := eV R (p2m1Base p)
  f_mem p := eV_mem R _
  f_idem p := eV_idem R _
  f_d p := eV_d R _
  δ := p2m1Delta R
  δ_mem p q := by
    have h0 : ∀ {d : ℤ}, (0 : (vAlg R).A) ∈ (vAlg R).grading d := fun {_} ↦ Submodule.zero_mem _
    have hev : ∀ (u : Fin 8) (d : ℤ), d = 0 → eV R u ∈ (vAlg R).grading d := fun u _ h ↦ h ▸ eV_mem R u
    have hnev : ∀ (u : Fin 8) (d : ℤ), d = 0 → -eV R u ∈ (vAlg R).grading d := fun u _ h ↦ h ▸ Submodule.neg_mem _ (eV_mem R u)
    rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases q with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
    all_goals dsimp only [p2m1Delta, p2m1Deg]
    · exact (p2Delta_spec R p q).mem
    · exact h0
    · cases p <;> (try exact absurd hp (by decide)) <;> cases q <;> (try exact absurd hq (by decide)) <;>
        (dsimp only [p2YRVal, P2Idx.deg]; first | exact h0 | exact hev _ _ (by omega))
    · exact h0
    · exact (p2Delta_spec R p q).mem
    · cases p <;> (try exact absurd hp (by decide)) <;> cases q <;> (try exact absurd hq (by decide)) <;>
        (dsimp only [p2XRVal, P2Idx.deg]; first | exact h0 | (rw [neg_zero]; exact h0) | exact hnev _ _ (by omega))
    · exact h0
    · exact h0
    · exact (show q.deg - p.deg + 1 = q.deg - 1 - (p.deg - 1) + 1 by omega) ▸
        Submodule.neg_mem _ (p2Delta_spec R p q).mem
  δ_left p q := by
    rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases q with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
    all_goals dsimp only [p2m1Delta, p2m1Base]
    · exact (p2Delta_spec R p q).left
    · exact mul_zero _
    · cases p <;> (try exact absurd hp (by decide)) <;> cases q <;> (try exact absurd hq (by decide)) <;>
        (dsimp only [p2YRVal, P2Idx.base]; first | exact mul_zero _ | exact eV_idem R _)
    · exact mul_zero _
    · exact (p2Delta_spec R p q).left
    · cases p <;> (try exact absurd hp (by decide)) <;> cases q <;> (try exact absurd hq (by decide)) <;>
        (dsimp only [p2XRVal, P2Idx.base]; first | exact mul_zero _ | (rw [neg_zero]; exact mul_zero _) | (rw [mul_neg, eV_idem]))
    · exact mul_zero _
    · exact mul_zero _
    · rw [mul_neg]; exact congrArg Neg.neg (p2Delta_spec R p q).left
  δ_right p q := by
    rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases q with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
    all_goals dsimp only [p2m1Delta, p2m1Base]
    · exact (p2Delta_spec R p q).right
    · exact zero_mul _
    · cases p <;> (try exact absurd hp (by decide)) <;> cases q <;> (try exact absurd hq (by decide)) <;>
        (dsimp only [p2YRVal, P2Idx.base]; first | exact zero_mul _ | exact eV_idem R _)
    · exact zero_mul _
    · exact (p2Delta_spec R p q).right
    · cases p <;> (try exact absurd hp (by decide)) <;> cases q <;> (try exact absurd hq (by decide)) <;>
        (dsimp only [p2XRVal, P2Idx.base]; first | exact zero_mul _ | (rw [neg_zero]; exact zero_mul _) | (rw [neg_mul, eV_idem]))
    · exact zero_mul _
    · exact zero_mul _
    · rw [neg_mul]; exact congrArg Neg.neg (p2Delta_spec R p q).right
  mc p q := by
    have hd : (vAlg R).d (p2m1Delta R p q) = 0 := by
      rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases q with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ <;>
        cases p <;> (try simp [P2Idx.vert] at hp) <;> cases q <;> (try simp [P2Idx.vert] at hq) <;>
        simp [p2m1Delta, p2Delta, p2XRVal, p2YRVal, vd_zero, vd_neg, eV_d, p1V_d,
          (c0_xP (withPin := true) R).closed, (c0_yP (withPin := true) R).closed, p1V_zero]
    change (∑ r : P2m1Idx, p2m1Delta R p r * p2m1Delta R r q) + _ • (vAlg R).d (p2m1Delta R p q) = 0
    rw [hd, smul_zero, add_zero, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hsv2 : ∀ f : P2V2 → (vAlg R).A, ∑ a : P2V2, f a = f ⟨.q0r, rfl⟩ + f ⟨.q0x, rfl⟩ + f ⟨.q0y, rfl⟩ := fun f ↦ by
      let e : Fin 3 ≃ P2V2 :=
        { toFun := fun | 0 => ⟨.q0r, rfl⟩ | 1 => ⟨.q0x, rfl⟩ | 2 => ⟨.q0y, rfl⟩
          invFun := fun | ⟨.q0r, _⟩ => 0 | ⟨.q0x, _⟩ => 1 | _ => 2
          left_inv := fun k ↦ by fin_cases k <;> rfl
          right_inv := fun ⟨a, ha⟩ ↦ by cases a <;> first | rfl | simp [P2Idx.vert] at ha }
      rw [← Fintype.sum_equiv e (fun k ↦ f (e k)) f (fun _ ↦ rfl), Fin.sum_univ_three]; rfl
    have hsv3 : ∀ f : P2V3 → (vAlg R).A, ∑ b : P2V3, f b = f ⟨.q1p0, rfl⟩ + f ⟨.q1rx, rfl⟩ + f ⟨.q1xx, rfl⟩ +
        f ⟨.q1yx, rfl⟩ + f ⟨.q1ry, rfl⟩ + f ⟨.q1xy, rfl⟩ + f ⟨.q1yy, rfl⟩ := fun f ↦ by
      let e : Fin 7 ≃ P2V3 :=
        { toFun := fun | 0 => ⟨.q1p0, rfl⟩ | 1 => ⟨.q1rx, rfl⟩ | 2 => ⟨.q1xx, rfl⟩ | 3 => ⟨.q1yx, rfl⟩
                       | 4 => ⟨.q1ry, rfl⟩ | 5 => ⟨.q1xy, rfl⟩ | 6 => ⟨.q1yy, rfl⟩
          invFun := fun | ⟨.q1p0, _⟩ => 0 | ⟨.q1rx, _⟩ => 1 | ⟨.q1xx, _⟩ => 2 | ⟨.q1yx, _⟩ => 3
                        | ⟨.q1ry, _⟩ => 4 | ⟨.q1xy, _⟩ => 5 | _ => 6
          left_inv := fun k ↦ by fin_cases k <;> rfl
          right_inv := fun ⟨b, hb⟩ ↦ by cases b <;> first | rfl | simp [P2Idx.vert] at hb }
      rw [← Fintype.sum_equiv e (fun k ↦ f (e k)) f (fun _ ↦ rfl), Fin.sum_univ_seven]; rfl
    rw [hsv2, hsv2, hsv3]
    have hxpl : eV R 0 * p1V R (xP R) = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).left
    have hxpr : p1V R (xP R) * eV R 1 = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).right
    have hypl : eV R 0 * p1V R (yP R) = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).left
    have hypr : p1V R (yP R) * eV R 1 = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).right
    rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases q with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ <;>
      cases p <;> (try simp [P2Idx.vert] at hp) <;> cases q <;> (try simp [P2Idx.vert] at hq) <;>
      simp [p2m1Delta, p2Delta, p2XRVal, p2YRVal, hxpl, hxpr, hypl, hypr]

/-- The map `g₁ : P₁ → P(2)(-1)₀` (`q0 ↦ (q0x, q0y, -q1p0)`). -/
private def p1ToP2m1Map : MapData (p2m1Data R) (unitCol R 1) where
  φ _ q := match q with
    | .inl ⟨.q0x, _⟩ | .inr (.inl ⟨.q0y, _⟩) => eV R 1
    | .inr (.inr ⟨.q1p0, _⟩) => -eV R 1
    | _ => 0
  mem _ q := by
    rcases q with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ <;> cases q <;> (try simp [P2Idx.vert] at hq) <;>
      first | exact eV_mem R 1 | exact Submodule.neg_mem _ (eV_mem R 1) | exact Submodule.zero_mem _
  left _ q := by
    rcases q with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ <;> cases q <;> (try simp [P2Idx.vert] at hq) <;>
      first | exact eV_idem R 1 | exact (eV_spec R 1).neg.left | exact mul_zero _
  right _ q := by
    rcases q with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ <;> cases q <;> (try simp [P2Idx.vert] at hq) <;>
      first | exact eV_idem R 1 | exact (eV_spec R 1).neg.right | exact zero_mul _
  chain u q := by
    cases u
    rw [Fintype.sum_unique, show (unitCol R 1).δ () () = 0 from rfl, zero_mul, zero_add,
      show sgn (unitCol R 1) () = 1 from rfl, one_zsmul]
    have hd : (vAlg R).d (match q with
        | .inl ⟨.q0x, _⟩ | .inr (.inl ⟨.q0y, _⟩) => eV R 1 | .inr (.inr ⟨.q1p0, _⟩) => -eV R 1 | _ => 0) = 0 := by
      rcases q with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ <;> cases q <;> (try simp [P2Idx.vert] at hq) <;>
        simp [eV_d, vd_neg, vd_zero]
    rw [hd, eq_comm, Fintype.sum_sum_type, Fintype.sum_sum_type]
    let e2 : Fin 3 ≃ P2V2 :=
      { toFun := fun | 0 => ⟨.q0r, rfl⟩ | 1 => ⟨.q0x, rfl⟩ | 2 => ⟨.q0y, rfl⟩
        invFun := fun | ⟨.q0r, _⟩ => 0 | ⟨.q0x, _⟩ => 1 | _ => 2
        left_inv := fun k ↦ by fin_cases k <;> rfl
        right_inv := fun ⟨a, ha⟩ ↦ by cases a <;> first | rfl | simp [P2Idx.vert] at ha }
    let e3 : Fin 7 ≃ P2V3 :=
      { toFun := fun | 0 => ⟨.q1p0, rfl⟩ | 1 => ⟨.q1rx, rfl⟩ | 2 => ⟨.q1xx, rfl⟩ | 3 => ⟨.q1yx, rfl⟩
                     | 4 => ⟨.q1ry, rfl⟩ | 5 => ⟨.q1xy, rfl⟩ | 6 => ⟨.q1yy, rfl⟩
        invFun := fun | ⟨.q1p0, _⟩ => 0 | ⟨.q1rx, _⟩ => 1 | ⟨.q1xx, _⟩ => 2 | ⟨.q1yx, _⟩ => 3
                      | ⟨.q1ry, _⟩ => 4 | ⟨.q1xy, _⟩ => 5 | _ => 6
        left_inv := fun k ↦ by fin_cases k <;> rfl
        right_inv := fun ⟨b, hb⟩ ↦ by cases b <;> first | rfl | simp [P2Idx.vert] at hb }
    rw [← Fintype.sum_equiv e2 _ _ (fun _ ↦ rfl), ← Fintype.sum_equiv e2 _ _ (fun _ ↦ rfl),
        ← Fintype.sum_equiv e3 _ _ (fun _ ↦ rfl), Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_seven]
    have hxpl : eV R 0 * p1V R (xP R) = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).left
    have hypl : eV R 0 * p1V R (yP R) = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).left
    rcases q with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ <;> cases q <;> (try simp [P2Idx.vert] at hq) <;>
      simp [e2, e3, p2m1Data, p2m1Delta, p2Delta, p2XRVal, p2YRVal, eV_idem, hxpl, hypl]

private lemma cone_p1ToP2m1_acyclic : IsAcyclic (cone (p1ToP2m1Map R)) := by
  let C := cone (p1ToP2m1Map R)
  let isB0 : PUnit ⊕ P2m1Idx → Bool
    | .inr (.inl ⟨.q0r, _⟩) | .inr (.inr (.inl ⟨.q0r, _⟩))
    | .inr (.inr (.inr ⟨.q1rx, _⟩)) | .inr (.inr (.inr ⟨.q1ry, _⟩)) => true
    | _ => false
  have hp : ∀ p q, isB0 q = true → ¬ isB0 p = true → C.δ p q = 0 := by
    intro p q hqb hpb
    have hq_ok : q = .inr (.inl ⟨.q0r, rfl⟩) ∨ q = .inr (.inr (.inl ⟨.q0r, rfl⟩)) ∨
        q = .inr (.inr (.inr ⟨.q1rx, rfl⟩)) ∨ q = .inr (.inr (.inr ⟨.q1ry, rfl⟩)) := by
      rcases q with ⟨⟩ | ⟨q, _⟩ | ⟨q, _⟩ | ⟨q, _⟩
      · exact absurd hqb (by simp [isB0])
      · cases q <;> first | exact Or.inl rfl | exact absurd hqb (by simp [isB0])
      · cases q <;> first | exact Or.inr (Or.inl rfl) | exact absurd hqb (by simp [isB0])
      · cases q <;> first | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | exact absurd hqb (by simp [isB0])
    rcases hq_ok with rfl | rfl | rfl | rfl <;>
      rcases p with ⟨⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩
    all_goals first
      | rfl | exact neg_zero
      | (cases p <;> (try exact absurd hp (by decide)) <;>
          first | (dsimp only [C, cone, p2m1Data, p2m1Delta, p2Delta, p2XRVal, p2YRVal]; simp only [neg_zero]) | (exfalso; exact hpb rfl))
  refine isAcyclic_of_split C (fun p ↦ isB0 p = true) hp ?_ ?_
  · let M2 : Fin 2 → Fin 2 → ℤ := fun r c ↦ match r.1, c.1 with | 0, 0 => -1 | 1, 1 => 1 | _, _ => 0
    let e0 : Fin 2 ⊕ Fin 2 ≃ { p // isB0 p = true } :=
      { toFun := fun
          | .inl 0 => ⟨.inr (.inl ⟨.q0r, rfl⟩), rfl⟩
          | .inl 1 => ⟨.inr (.inr (.inl ⟨.q0r, rfl⟩)), rfl⟩
          | .inr 0 => ⟨.inr (.inr (.inr ⟨.q1ry, rfl⟩)), rfl⟩
          | .inr 1 => ⟨.inr (.inr (.inr ⟨.q1rx, rfl⟩)), rfl⟩
        invFun := fun
          | ⟨.inr (.inl ⟨.q0r, _⟩), _⟩ => .inl 0
          | ⟨.inr (.inr (.inl ⟨.q0r, _⟩)), _⟩ => .inl 1
          | ⟨.inr (.inr (.inr ⟨.q1ry, _⟩)), _⟩ => .inr 0
          | _ => .inr 1
        left_inv := fun x ↦ by rcases x with k | k <;> fin_cases k <;> rfl
        right_inv := fun x ↦ by
          rcases x with ⟨⟨⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩, hb⟩
          · cases hb
          all_goals cases p <;> first | rfl | cases hb }
    exact isAcyclic_of_reindex_p e0 (isAcyclic_of_congr
      (T₁ := intMatCol (eV R 0) (eV_mem R 0) (eV_idem R 0) (eV_d R 0) 0 M2)
      (fun | .inl k => by fin_cases k <;> rfl | .inr k => by fin_cases k <;> rfl)
      (fun | .inl k => by fin_cases k <;> rfl | .inr k => by fin_cases k <;> rfl)
      (fun x y ↦ by
        rcases x with r | r <;> rcases y with c | c <;> fin_cases r <;> fin_cases c <;>
          simp [intMatCol, M2, e0, reindex, subBy, C, cone, p2m1Data, p2m1Delta, p2Delta, p2XRVal, p2YRVal])
      (isAcyclic_of_intMatInv (eV R 0) (eV_mem R 0) (eV_idem R 0) (eV_d R 0) 0 M2 M2
        (by decide) (by decide)))
  · let mk1 : (Fin 4 ⊕ Fin 4) ⊕ (Unit ⊕ Unit) → PUnit ⊕ P2m1Idx
      | .inl (.inl 0) => .inr (.inl ⟨.q0x, rfl⟩) | .inl (.inl 1) => .inr (.inl ⟨.q0y, rfl⟩)
      | .inl (.inl 2) => .inr (.inr (.inl ⟨.q0x, rfl⟩)) | .inl (.inl 3) => .inr (.inr (.inl ⟨.q0y, rfl⟩))
      | .inl (.inr 0) => .inr (.inr (.inr ⟨.q1xy, rfl⟩)) | .inl (.inr 1) => .inr (.inr (.inr ⟨.q1yy, rfl⟩))
      | .inl (.inr 2) => .inr (.inr (.inr ⟨.q1xx, rfl⟩)) | .inl (.inr 3) => .inr (.inr (.inr ⟨.q1yx, rfl⟩))
      | .inr (.inl ()) => .inl () | .inr (.inr ()) => .inr (.inr (.inr ⟨.q1p0, rfl⟩))
    let e1 : (Fin 4 ⊕ Fin 4) ⊕ (Unit ⊕ Unit) ≃ { p // ¬ isB0 p = true } :=
      { toFun := fun x ↦ ⟨mk1 x, by rcases x with (k | k) | (⟨⟩ | ⟨⟩) <;> first | (fin_cases k <;> simp [mk1, isB0]) | simp [mk1, isB0]⟩
        invFun := fun ⟨p, _⟩ ↦ match p with
          | .inr (.inl ⟨.q0x, _⟩) => .inl (.inl 0) | .inr (.inl ⟨.q0y, _⟩) => .inl (.inl 1)
          | .inr (.inr (.inl ⟨.q0x, _⟩)) => .inl (.inl 2) | .inr (.inr (.inl ⟨.q0y, _⟩)) => .inl (.inl 3)
          | .inr (.inr (.inr ⟨.q1xy, _⟩)) => .inl (.inr 0) | .inr (.inr (.inr ⟨.q1yy, _⟩)) => .inl (.inr 1)
          | .inr (.inr (.inr ⟨.q1xx, _⟩)) => .inl (.inr 2) | .inr (.inr (.inr ⟨.q1yx, _⟩)) => .inl (.inr 3)
          | .inl () => .inr (.inl ()) | _ => .inr (.inr ())
        left_inv := fun x ↦ by rcases x with (k | k) | (⟨⟩ | ⟨⟩) <;> first | (fin_cases k <;> rfl) | rfl
        right_inv := fun ⟨p, hb⟩ ↦ by
          rcases p with ⟨⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩
          · rfl
          all_goals cases p <;> (try simp [P2Idx.vert] at hp) <;> (try exact absurd rfl hb) <;> rfl }
    let M4 : Fin 4 → Fin 4 → ℤ := fun r c ↦ match r.1, c.1 with
      | 0, 0 | 1, 1 => -1 | 2, 2 | 3, 3 => 1 | _, _ => 0
    let Q := reindex (quotBy C (fun p ↦ isB0 p = true) hp) e1
    refine isAcyclic_of_reindex_p e1 ((isAcyclic_of_gaussian_unit Q (.inr (.inl ())) (.inr (.inr ()))
      (by decide) rfl rfl rfl
      (by dsimp only [Q, reindex, quotBy, e1, mk1, Equiv.coe_fn_mk, C, cone, p2m1Data, p2m1Delta, p2Delta]; simp only [neg_zero])
      rfl (-1) (by
        dsimp only [Q, reindex, quotBy, e1, mk1, Equiv.coe_fn_mk, C, cone, p1ToP2m1Map, unitCol, p2m1Data]
        exact (neg_one_zsmul (eV R 1)).symm)).mpr ?_)
    let e8 : Fin 4 ⊕ Fin 4 ≃ { x : (Fin 4 ⊕ Fin 4) ⊕ (Unit ⊕ Unit) // x ≠ .inr (.inl ()) ∧ x ≠ .inr (.inr ()) } :=
      { toFun := fun k ↦ ⟨.inl k, by simp, by simp⟩
        invFun := fun | ⟨.inl k, _⟩ => k | _ => .inl 0
        left_inv := fun _ ↦ rfl
        right_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr (.inl ()), h, _⟩ => nomatch h rfl | ⟨.inr (.inr ()), _, h⟩ => nomatch h rfl }
    exact isAcyclic_of_reindex_p e8 (isAcyclic_of_congr
      (T₁ := intMatCol (eV R 1) (eV_mem R 1) (eV_idem R 1) (eV_d R 1) (-1) M4)
      (fun | .inl k => by fin_cases k <;> rfl | .inr k => by fin_cases k <;> rfl)
      (fun | .inl k => by fin_cases k <;> rfl | .inr k => by fin_cases k <;> rfl)
      (fun x y ↦ by
        have hf4 : (0 : Fin 4).1 = 0 ∧ (1 : Fin 4).1 = 1 ∧ (2 : Fin 4).1 = 2 ∧ (3 : Fin 4).1 = 3 := by decide
        rcases x with r | r <;> rcases y with c | c <;> fin_cases r <;> fin_cases c <;>
          (dsimp only [intMatCol, M4, e8, Q, reindex, quotBy, e1, mk1, Equiv.coe_fn_mk, C, cone,
            p2m1Data, p2m1Delta, p2Delta, p2XRVal, p2YRVal, p1ToP2m1Map, gaussian];
           simp only [hf4, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
            Fin.mk_zero, Fin.mk_one, zero_zsmul, one_zsmul, neg_one_zsmul, mul_zero, zero_mul,
            sub_zero, zero_sub, neg_zero, neg_neg, np_m1_c, np_0_c, np_1_c, sgn, p2m1Deg, P2Idx.deg]))
      (isAcyclic_of_intMatInv (eV R 1) (eV_mem R 1) (eV_idem R 1) (eV_d R 1) (-1) M4 M4
        (by decide) (by decide)))

/-- The map `g₂ : P(2)(-1)₀ → R̃(-1)₀_{abq}` induced componentwise by `h2Phi`. -/
private def p2m1ToRm1Map : MapData (rm1AbqData R D) (p2m1Data R) where
  φ p q := match p, q with
    | .inl a, .inl i | .inr (.inl a), .inr (.inl i) => h2Phi R D H a.1 i.1
    | .inr (.inr b), .inr (.inr j) => h2Phi R D H b.1 j.1
    | _, _ => 0
  mem p q := by
    rcases p with a | a | b <;> rcases q with i | i | j <;> first
      | exact Submodule.zero_mem _
      | exact (h2Map R D H).mem _ _
      | (have hm := (h2Map R D H).mem b.1 j.1; dsimp only [p2m1Data, rm1AbqData, p2m1Deg, PredRm1Idx.deg, rm1AbqToRm1]; rwa [show j.1.1.deg - 1 - (b.1.deg - 1) = j.1.1.deg - b.1.deg by ring])
  left p q := by rcases p with a | a | b <;> rcases q with i | i | j <;> first | exact mul_zero _ | exact (h2Map R D H).left _ _
  right p q := by rcases p with a | a | b <;> rcases q with i | i | j <;> first | exact zero_mul _ | exact (h2Map R D H).right _ _
  chain p q := by
    have hch : ∀ {v : Fin 8} (x : { u : P2Idx // u.vert = v }) (y : { u : AbqIdx // u.1.vert = v }),
        (∑ u : { u : P2Idx // u.vert = v }, p2Delta R x.1 u.1 * h2Phi R D H u.1 y.1) +
          ((x.1.deg).negOnePow : ℤ) • (vAlg R).d (h2Phi R D H x.1 y.1) =
        ∑ w : { u : AbqIdx // u.1.vert = v }, h2Phi R D H x.1 w.1 * p1PredDelta R D w.1.1 y.1.1 :=
      fun x y ↦ (vertSliceMap (predAbqDelta_vert R D) (p2Delta_vert R) (h2Map R D H) (h2Phi_vert R D H) _).chain x y
    change (∑ r : P2m1Idx, _) + _ = ∑ s : Rm1AbqIdx, _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rcases p with a | a | b <;> rcases q with i | i | j <;>
      dsimp only [p2m1Data, p2m1Delta, p2m1Deg, rm1AbqData, predRm1Delta, rm1AbqToRm1, PredRm1Idx.deg]
    · simp only [zero_mul, mul_zero, Finset.sum_const_zero, add_zero]; exact hch a i
    · simp [vd_zero]
    · simp only [zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero, vd_zero, smul_zero]
      rw [h2Phi_mul_YR R D H a j]
      rcases a with ⟨a, ha⟩
      cases a with
      | q0r => rw [Finset.sum_eq_single ⟨.q1ry, rfl⟩ (fun b _ hb ↦ by rcases b with ⟨b, _⟩; cases b <;> first | exact zero_mul _ | exact absurd rfl hb) (by simp)]; exact (h2Map R D H).left _ _
      | q0x => rw [Finset.sum_eq_single ⟨.q1xy, rfl⟩ (fun b _ hb ↦ by rcases b with ⟨b, _⟩; cases b <;> first | exact zero_mul _ | exact absurd rfl hb) (by simp)]; exact (h2Map R D H).left _ _
      | q0y => rw [Finset.sum_eq_single ⟨.q1yy, rfl⟩ (fun b _ hb ↦ by rcases b with ⟨b, _⟩; cases b <;> first | exact zero_mul _ | exact absurd rfl hb) (by simp)]; exact (h2Map R D H).left _ _
      | _ => exact absurd ha (by decide)
    · simp [vd_zero]
    · simp only [zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero]; exact hch a i
    · simp only [zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero, vd_zero, smul_zero,
        neg_mul, mul_neg, Finset.sum_neg_distrib, neg_zero]
      congr 1; rw [h2Phi_mul_XR R D H a j]
      rcases a with ⟨a, ha⟩
      cases a with
      | q0r => rw [Finset.sum_eq_single ⟨.q1rx, rfl⟩ (fun b _ hb ↦ by rcases b with ⟨b, _⟩; cases b <;> first | exact zero_mul _ | exact absurd rfl hb) (by simp)]; exact (h2Map R D H).left _ _
      | q0x => rw [Finset.sum_eq_single ⟨.q1xx, rfl⟩ (fun b _ hb ↦ by rcases b with ⟨b, _⟩; cases b <;> first | exact zero_mul _ | exact absurd rfl hb) (by simp)]; exact (h2Map R D H).left _ _
      | q0y => rw [Finset.sum_eq_single ⟨.q1yx, rfl⟩ (fun b _ hb ↦ by rcases b with ⟨b, _⟩; cases b <;> first | exact zero_mul _ | exact absurd rfl hb) (by simp)]; exact (h2Map R D H).left _ _
      | _ => exact absurd ha (by decide)
    · simp [vd_zero]
    · simp [vd_zero]
    · have hsgn : ((b.1.deg - 1).negOnePow : ℤ) = -((b.1.deg).negOnePow : ℤ) := by
        rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
      simp only [zero_mul, mul_zero, Finset.sum_const_zero, zero_add, neg_mul, mul_neg,
        Finset.sum_neg_distrib, sgn, p2m1Deg, hsgn, neg_smul, ← neg_add, hch b j]

set_option maxHeartbeats 800000 in
private lemma cone_p2m1ToRm1_acyclic : IsAcyclic (cone (p2m1ToRm1Map R D H)) := by
  let C := cone (p2m1ToRm1Map R D H)
  let isXY : P2m1Idx ⊕ Rm1AbqIdx → Bool
    | .inl (.inr (.inr _)) | .inr (.inr (.inr _)) => false | _ => true
  refine isAcyclic_of_split C (fun p ↦ isXY p = true) (fun p q hq hp ↦ by
    rcases p with (_ | _ | _) | (_ | _ | _) <;> rcases q with (_ | _ | _) | (_ | _ | _) <;>
      first | rfl | exact neg_zero | simp [isXY] at hq hp) ?_ ?_
  · let eXY : (P2V2 ⊕ AbqR0) ⊕ (P2V2 ⊕ AbqR0) ≃ { p // isXY p = true } :=
      { toFun := fun
          | .inl (.inl a) => ⟨.inl (.inl a), rfl⟩ | .inl (.inr i) => ⟨.inr (.inl i), rfl⟩
          | .inr (.inl a) => ⟨.inl (.inr (.inl a)), rfl⟩ | .inr (.inr i) => ⟨.inr (.inr (.inl i)), rfl⟩
        invFun := fun
          | ⟨.inl (.inl a), _⟩ => .inl (.inl a) | ⟨.inr (.inl i), _⟩ => .inl (.inr i)
          | ⟨.inl (.inr (.inl a)), _⟩ => .inr (.inl a) | ⟨.inr (.inr (.inl i)), _⟩ => .inr (.inr i)
          | ⟨.inl (.inr (.inr _)), h⟩ | ⟨.inr (.inr (.inr _)), h⟩ => nomatch h
        left_inv := fun | .inl (.inl _) | .inl (.inr _) | .inr (.inl _) | .inr (.inr _) => rfl
        right_inv := fun | ⟨.inl (.inl _), _⟩ | ⟨.inr (.inl _), _⟩ | ⟨.inl (.inr (.inl _)), _⟩
                         | ⟨.inr (.inr (.inl _)), _⟩ => rfl
                         | ⟨.inl (.inr (.inr _)), h⟩ | ⟨.inr (.inr (.inr _)), h⟩ => nomatch h }
    refine isAcyclic_of_reindex_p eXY (isAcyclic_of_split _ (fun x ↦ x.isLeft = true) (fun p q hq hp ↦ by
      rcases p with (_ | _) | (_ | _) <;> rcases q with (_ | _) | (_ | _) <;>
        first | rfl | exact neg_zero | simp at hq hp) ?_ ?_)
    · exact isAcyclic_of_reindex_p
        { toFun := fun x ↦ ⟨.inl x, rfl⟩, invFun := fun | ⟨.inl x, _⟩ => x | ⟨.inr _, h⟩ => nomatch h
          left_inv := fun _ ↦ rfl, right_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, h⟩ => nomatch h }
        (isAcyclic_of_congr
          (T₁ := cone (vertSliceMap (predAbqDelta_vert R D) (p2Delta_vert R) (h2Map R D H) (h2Phi_vert R D H) 2))
          (fun | .inl _ | .inr _ => rfl) (fun | .inl _ | .inr _ => rfl)
          (fun x y ↦ by rcases x with _ | _ <;> rcases y with _ | _ <;> rfl)
          (h2Cone_v2_acyclic R D H))
    · exact isAcyclic_of_reindex_p
        { toFun := fun x ↦ ⟨.inr x, Bool.noConfusion⟩, invFun := fun | ⟨.inr x, _⟩ => x | ⟨.inl _, h⟩ => nomatch h rfl
          left_inv := fun _ ↦ rfl, right_inv := fun | ⟨.inr _, _⟩ => rfl | ⟨.inl _, h⟩ => nomatch h rfl }
        (isAcyclic_of_congr
          (T₁ := cone (vertSliceMap (predAbqDelta_vert R D) (p2Delta_vert R) (h2Map R D H) (h2Phi_vert R D H) 2))
          (fun | .inl _ | .inr _ => rfl) (fun | .inl _ | .inr _ => rfl)
          (fun x y ↦ by rcases x with _ | _ <;> rcases y with _ | _ <;> rfl)
          (h2Cone_v2_acyclic R D H))
  · let eR : P2V3 ⊕ AbqR1 ≃ { p // ¬ isXY p = true } :=
      { toFun := fun | .inl b => ⟨.inl (.inr (.inr b)), Bool.noConfusion⟩
                     | .inr j => ⟨.inr (.inr (.inr j)), Bool.noConfusion⟩
        invFun := fun | ⟨.inl (.inr (.inr b)), _⟩ => .inl b | ⟨.inr (.inr (.inr j)), _⟩ => .inr j
                      | ⟨.inl (.inl _), h⟩ | ⟨.inl (.inr (.inl _)), h⟩
                      | ⟨.inr (.inl _), h⟩ | ⟨.inr (.inr (.inl _)), h⟩ => nomatch h rfl
        left_inv := fun | .inl _ | .inr _ => rfl
        right_inv := fun | ⟨.inl (.inr (.inr _)), _⟩ | ⟨.inr (.inr (.inr _)), _⟩ => rfl
                         | ⟨.inl (.inl _), h⟩ | ⟨.inl (.inr (.inl _)), h⟩
                         | ⟨.inr (.inl _), h⟩ | ⟨.inr (.inr (.inl _)), h⟩ => nomatch h rfl }
    let ε : P2V3 ⊕ AbqR1 → ℤˣ := fun | .inl _ => -1 | .inr _ => 1
    exact isAcyclic_of_reindex_p eR (isAcyclic_of_congr
      (T₁ := changeSign (shift (cone (vertSliceMap (predAbqDelta_vert R D) (p2Delta_vert R)
        (h2Map R D H) (h2Phi_vert R D H) 3)) (-1)) ε)
      (fun | .inl _ => by dsimp only [changeSign, shift, cone, reindex, quotBy, subBy, eR, C, p2m1Data, p2m1Deg, vertSlice, p2Data, Equiv.coe_fn_mk, Sum.elim_inl]; omega
           | .inr _ => by dsimp only [changeSign, shift, cone, reindex, quotBy, subBy, eR, C, rm1AbqData, rm1AbqToRm1, vertSlice, predAbqData, p1PredData, PredRm1Idx.deg, Equiv.coe_fn_mk, Sum.elim_inr]; omega)
      (fun | .inl _ | .inr _ => rfl)
      (fun | .inl _, .inl _ => by simp [changeSign, shift, cone, reindex, quotBy, subBy, eR, C, p2m1Data, p2m1Delta, vertSlice, p2Data, ε, np_m1_c]
           | .inl _, .inr _ => by simp [changeSign, shift, cone, reindex, quotBy, subBy, eR, C, p2m1Data, p2m1ToRm1Map, vertSliceMap, vertSlice, h2Map, ε, np_m1_c]
           | .inr _, .inl _ => by simp [changeSign, shift, cone, reindex, quotBy, subBy, eR, C, ε, np_m1_c]
           | .inr _, .inr _ => by simp [changeSign, shift, cone, reindex, quotBy, subBy, eR, C, rm1AbqData, rm1AbqToRm1, predRm1Delta, vertSlice, predAbqData, p1PredData, ε, np_m1_c])
      (isAcyclic_changeSign ε (isAcyclic_shift (-1) (h2Cone_v3_acyclic R D H))))

set_option maxHeartbeats 800000 in
/-- The `MapData` `eH0 : P₁ → R̃(-1)₀_{abq}` and its acyclicity. -/
def eH0AbqMap : MapData (rm1AbqData R D) (unitCol R 1) where
  φ _ q := eH0 R D H (rm1AbqToRm1 q)
  mem _ q := by dsimp only [rm1AbqData, unitCol]; rw [sub_zero]; exact (eH0_spec R D H (rm1AbqToRm1 q)).mem
  left _ q := (eH0_spec R D H (rm1AbqToRm1 q)).left
  right _ q := (eH0_spec R D H (rm1AbqToRm1 q)).right
  chain _ q := by
    rw [Fintype.sum_unique, show (unitCol R 1).δ () () = 0 from rfl, zero_mul, zero_add,
      show sgn (unitCol R 1) _ = 1 from rfl, one_zsmul, eH0_d R D H (rm1AbqToRm1 q)]
    rcases q with i | i | j
    · rw [sum_predRm1Idx]
      simp only [Fintype.sum_sum_type, rm1AbqData, rm1AbqToRm1, predRm1Delta, mul_zero,
        Finset.sum_const_zero, add_zero]
      change ∑ p : R0Idx, pVal R (predH1 R D H) .p1x p.1 * p1PredDelta R D p.1 i.1.1 =
        ∑ p : AbqR0, pVal R (predH1 R D H) .p1x p.1.1 * p1PredDelta R D p.1.1 i.1.1
      rw [sum_subtype_of_zero (fun p : R0Idx ↦ ¬ isCIdx p.1 = true)
        (fun p : R0Idx ↦ pVal R (predH1 R D H) .p1x p.1 * p1PredDelta R D p.1 i.1.1) fun p hp ↦ by
        rw [pVal_predH1_noC R D H .p1x p.1 (by simpa using hp), zero_mul]]
      let eSwap : { p : R0Idx // ¬ isCIdx p.1 = true } ≃ AbqR0 :=
        { toFun := fun ⟨⟨p, hp⟩, h⟩ ↦ ⟨⟨p, h⟩, hp⟩
          invFun := fun ⟨⟨p, h⟩, hp⟩ ↦ ⟨⟨p, hp⟩, h⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact Fintype.sum_equiv eSwap _ _ (fun _ ↦ rfl)
    · rw [sum_predRm1Idx]
      simp only [Fintype.sum_sum_type, rm1AbqData, rm1AbqToRm1, predRm1Delta, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
      change ∑ p : R0Idx, pVal R (predH1 R D H) .p1y p.1 * p1PredDelta R D p.1 i.1.1 =
        ∑ p : AbqR0, pVal R (predH1 R D H) .p1y p.1.1 * p1PredDelta R D p.1.1 i.1.1
      rw [sum_subtype_of_zero (fun p : R0Idx ↦ ¬ isCIdx p.1 = true)
        (fun p : R0Idx ↦ pVal R (predH1 R D H) .p1y p.1 * p1PredDelta R D p.1 i.1.1) fun p hp ↦ by
        rw [pVal_predH1_noC R D H .p1y p.1 (by simpa using hp), zero_mul]]
      let eSwap : { p : R0Idx // ¬ isCIdx p.1 = true } ≃ AbqR0 :=
        { toFun := fun ⟨⟨p, hp⟩, h⟩ ↦ ⟨⟨p, h⟩, hp⟩
          invFun := fun ⟨⟨p, h⟩, hp⟩ ↦ ⟨⟨p, hp⟩, h⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact Fintype.sum_equiv eSwap _ _ (fun _ ↦ rfl)
    · rw [sum_predRm1Idx, add_assoc, Fintype.sum_sum_type, Fintype.sum_sum_type]
      dsimp only [rm1AbqData, rm1AbqToRm1, predRm1Delta]
      congr 1
      · change ∑ p : R0Idx, pVal R (predH1 R D H) .p1x p.1 * pVal R (predYR R D) p.1 j.1.1 =
          ∑ p : AbqR0, pVal R (predH1 R D H) .p1x p.1.1 * pVal R (predYR R D) p.1.1 j.1.1
        rw [sum_subtype_of_zero (fun p : R0Idx ↦ ¬ isCIdx p.1 = true)
          (fun p : R0Idx ↦ pVal R (predH1 R D H) .p1x p.1 * pVal R (predYR R D) p.1 j.1.1) fun p hp ↦ by
          rw [pVal_predH1_noC R D H .p1x p.1 (by simpa using hp), zero_mul]]
        let eSwap : { p : R0Idx // ¬ isCIdx p.1 = true } ≃ AbqR0 :=
          { toFun := fun ⟨⟨p, hp⟩, h⟩ ↦ ⟨⟨p, h⟩, hp⟩
            invFun := fun ⟨⟨p, h⟩, hp⟩ ↦ ⟨⟨p, hp⟩, h⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact Fintype.sum_equiv eSwap _ _ (fun _ ↦ rfl)
      · congr 1
        · change ∑ p : R0Idx, pVal R (predH1 R D H) .p1y p.1 * (-pVal R (predXR R D) p.1 j.1.1) =
            ∑ p : AbqR0, pVal R (predH1 R D H) .p1y p.1.1 * (-pVal R (predXR R D) p.1.1 j.1.1)
          rw [sum_subtype_of_zero (fun p : R0Idx ↦ ¬ isCIdx p.1 = true)
            (fun p : R0Idx ↦ pVal R (predH1 R D H) .p1y p.1 * (-pVal R (predXR R D) p.1 j.1.1)) fun p hp ↦ by
            rw [pVal_predH1_noC R D H .p1y p.1 (by simpa using hp), zero_mul]]
          let eSwap : { p : R0Idx // ¬ isCIdx p.1 = true } ≃ AbqR0 :=
            { toFun := fun ⟨⟨p, hp⟩, h⟩ ↦ ⟨⟨p, h⟩, hp⟩
              invFun := fun ⟨⟨p, h⟩, hp⟩ ↦ ⟨⟨p, hp⟩, h⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          exact Fintype.sum_equiv eSwap _ _ (fun _ ↦ rfl)
        · change ∑ p : R1Idx, (-pVal R (predH0 R D) .p0 p.1) * (-p1PredDelta R D p.1 j.1.1) =
            ∑ p : AbqR1, (-pVal R (predH0 R D) .p0 p.1.1) * (-p1PredDelta R D p.1.1 j.1.1)
          rw [sum_subtype_of_zero (fun p : R1Idx ↦ ¬ isCIdx p.1 = true)
            (fun p : R1Idx ↦ (-pVal R (predH0 R D) .p0 p.1) * (-p1PredDelta R D p.1 j.1.1)) fun p hp ↦ by
            rw [pVal_predH0_eq]; rcases p with ⟨p, _⟩; cases p <;> simp [isCIdx] at hp ⊢]
          let eSwap : { p : R1Idx // ¬ isCIdx p.1 = true } ≃ AbqR1 :=
            { toFun := fun ⟨⟨p, hp⟩, h⟩ ↦ ⟨⟨p, h⟩, hp⟩
              invFun := fun ⟨⟨p, h⟩, hp⟩ ↦ ⟨⟨p, hp⟩, h⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          exact Fintype.sum_equiv eSwap _ _ (fun _ ↦ rfl)

set_option maxHeartbeats 800000 in
/-- `eH0 : P₁ → R̃(-1)₀_{abq}` is a quasi-isomorphism (its cone is acyclic). -/
theorem eH0Cone_acyclic : IsAcyclic (cone (eH0AbqMap R D H)) := by
  suffices h : ∀ (M : MapData (rm1AbqData R D) (unitCol R 1)),
      (∀ a c, M.φ a c = ∑ b : P2m1Idx, (p1ToP2m1Map R).φ a b * (p2m1ToRm1Map R D H).φ b c) →
      IsAcyclic (cone M) → IsAcyclic (cone (eH0AbqMap R D H)) from
    h _ (fun _ _ ↦ rfl) (isAcyclic_cone_comp (p1ToP2m1Map R) (p2m1ToRm1Map R D H)
      (cone_p1ToP2m1_acyclic R) (cone_p2m1ToRm1_acyclic R D H))
  intro M hφ hM
  refine isAcyclic_of_congr (T₁ := cone M) (fun | .inl _ | .inr _ => rfl) (fun | .inl _ | .inr _ => rfl) ?_ hM
  rintro (⟨⟩ | p) (⟨⟩ | q) <;> first | rfl | (
    change M.φ () q = eH0 R D H (rm1AbqToRm1 q)
    rw [hφ, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rcases q with i | i | j
    · simp only [p2m1ToRm1Map, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single ⟨.q0x, rfl⟩ (fun b _ hb ↦ by rcases b with ⟨b, _⟩; cases b <;> first | exact zero_mul _ | exact absurd rfl hb) (by simp)]
      exact (h2Map R D H).left _ _
    · simp only [p2m1ToRm1Map, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single ⟨.q0y, rfl⟩ (fun b _ hb ↦ by rcases b with ⟨b, _⟩; cases b <;> first | exact zero_mul _ | exact absurd rfl hb) (by simp)]
      exact (h2Map R D H).left _ _
    · simp only [p2m1ToRm1Map, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single ⟨.q1p0, rfl⟩ (fun b _ hb ↦ by rcases b with ⟨b, _⟩; cases b <;> first | exact zero_mul _ | exact absurd rfl hb) (by simp)]
      change (-eV R 1) * pVal R (predH0 R D) .p0 j.1.1 = -pVal R (predH0 R D) .p0 j.1.1
      rw [neg_mul]; congr 1; exact (h2Map R D H).left .q1p0 j.1)

end CmpAbq

section CmpAbqSlot

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)

/-- Index type for `P ⊕ R̃(-1)_{abq}` (`v0 = P₀`, `v1 = P₁`, `v2 = R̃(-1)₀_{abq}`, `v3 = R̃₀_{abq}`). -/
abbrev CmpAbqIdx := Unit ⊕ Unit ⊕ Rm1AbqIdx ⊕ AbqR0

instance : DecidableEq CmpAbqIdx := instDecidableEqSum

@[reducible] def cmpAbqVert : CmpAbqIdx → Fin 8
  | .inl () => 0 | .inr (.inl ()) => 1 | .inr (.inr (.inl _)) => 2 | .inr (.inr (.inr _)) => 3

@[reducible] def cmpAbqBase : CmpAbqIdx → Fin 8
  | .inl () => 0 | .inr (.inl ()) => 1
  | .inr (.inr (.inl p)) => (rm1AbqToRm1 p).base
  | .inr (.inr (.inr i)) => i.1.1.base

@[reducible] def cmpAbqDeg : CmpAbqIdx → ℤ
  | .inl () | .inr (.inl ()) => 0
  | .inr (.inr (.inl p)) => (rm1AbqToRm1 p).deg
  | .inr (.inr (.inr i)) => i.1.1.deg

def cmpAbqDelta : CmpAbqIdx → CmpAbqIdx → (vAlg R).A
  | .inr (.inr (.inl p)), .inr (.inr (.inl q)) => (rm1AbqData R D).δ p q
  | .inr (.inr (.inr i)), .inr (.inr (.inr l)) => p1PredDelta R D i.1.1 l.1.1
  | _, _ => 0

def cmpAbqData : Data (vAlg R) CmpAbqIdx where
  deg := cmpAbqDeg
  f x := eV R (cmpAbqBase x)
  f_mem x := eV_mem R _
  f_idem x := eV_idem R _
  f_d x := eV_d R _
  δ := cmpAbqDelta R D
  δ_mem x y := by
    rcases x with ⟨⟩ | ⟨⟩ | p | i <;> rcases y with ⟨⟩ | ⟨⟩ | q | l <;> first
      | exact Submodule.zero_mem _
      | exact (rm1AbqData R D).δ_mem p q
      | exact (predAbqData R D).δ_mem i.1 l.1
  δ_left x y := by
    rcases x with ⟨⟩ | ⟨⟩ | p | i <;> rcases y with ⟨⟩ | ⟨⟩ | q | l <;> first
      | exact mul_zero _
      | exact (rm1AbqData R D).δ_left p q
      | exact (predAbqData R D).δ_left i.1 l.1
  δ_right x y := by
    rcases x with ⟨⟩ | ⟨⟩ | p | i <;> rcases y with ⟨⟩ | ⟨⟩ | q | l <;> first
      | exact zero_mul _
      | exact (rm1AbqData R D).δ_right p q
      | exact (predAbqData R D).δ_right i.1 l.1
  mc x y := by
    change (∑ z : CmpAbqIdx, _) + _ = 0
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rcases x with ⟨⟩ | ⟨⟩ | p | i <;> rcases y with ⟨⟩ | ⟨⟩ | q | l <;>
      simp only [cmpAbqDelta, cmpAbqDeg, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
        vd_zero, smul_zero, Fintype.sum_unique]
    · exact (rm1AbqData R D).mc p q
    · exact (vertSlice (predAbqData R D) (·.1.vert) (predAbqDelta_vert R D) 2).mc i l

lemma cmpAbqDelta_vert (x y : CmpAbqIdx) (h : cmpAbqVert x ≠ cmpAbqVert y) :
    (cmpAbqData R D).δ x y = 0 := by
  rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | exact absurd rfl h

def mkCmpMat (f : CmpAbqIdx → CmpAbqIdx → (vAlg R).A)
    (hl : ∀ x y, eV R (cmpAbqBase x) * f x y = f x y)
    (hr : ∀ x y, f x y * eV R (cmpAbqBase y) = f x y) :
    TwistEnd.Mat (cmpAbqData R D) :=
  ⟨f, fun x y ↦ ⟨hl x y, hr x y⟩⟩

def cmpAbqXP : TwistEnd.Mat (cmpAbqData R D) :=
  mkCmpMat R D (fun x y ↦ match x, y with | .inl (), .inr (.inl ()) => p1V R (xP R) | _, _ => 0)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      first | exact mul_zero _ | exact (VSpec.ofC0 (c0_xP R)).left)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      first | exact zero_mul _ | exact (VSpec.ofC0 (c0_xP R)).right)

def cmpAbqYP : TwistEnd.Mat (cmpAbqData R D) :=
  mkCmpMat R D (fun x y ↦ match x, y with | .inl (), .inr (.inl ()) => p1V R (yP R) | _, _ => 0)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      first | exact mul_zero _ | exact (VSpec.ofC0 (c0_yP R)).left)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      first | exact zero_mul _ | exact (VSpec.ofC0 (c0_yP R)).right)

def cmpAbqXR : TwistEnd.Mat (cmpAbqData R D) :=
  mkCmpMat R D (fun x y ↦ match x, y with
    | .inr (.inr (.inl (.inl i))), .inr (.inr (.inr l)) => if i = l then eV R i.1.1.base else 0 | _, _ => 0)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | (i | _ | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      (dsimp only; first | exact mul_zero _ | (split_ifs <;> first | exact eV_idem R _ | exact mul_zero _)))
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | (i | _ | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      (dsimp only; first | exact zero_mul _ | (split_ifs with h <;> first | (subst h; exact eV_idem R _) | exact zero_mul _)))

def cmpAbqYR : TwistEnd.Mat (cmpAbqData R D) :=
  mkCmpMat R D (fun x y ↦ match x, y with
    | .inr (.inr (.inl (.inr (.inl i)))), .inr (.inr (.inr l)) => if i = l then eV R i.1.1.base else 0 | _, _ => 0)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | (_ | i | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      (dsimp only; first | exact mul_zero _ | (split_ifs <;> first | exact eV_idem R _ | exact mul_zero _)))
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | (_ | i | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      (dsimp only; first | exact zero_mul _ | (split_ifs with h <;> first | (subst h; exact eV_idem R _) | exact zero_mul _)))

def cmpAbqH1 : TwistEnd.Mat (cmpAbqData R D) :=
  mkCmpMat R D (fun x y ↦ match x, y with
    | .inr (.inl ()), .inr (.inr (.inl p)) => eH0 R D H (rm1AbqToRm1 p) | _, _ => 0)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | p | _ <;>
      first | exact mul_zero _ | exact (eH0_spec R D H _).left)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | p | _ <;>
      first | exact zero_mul _ | exact (eH0_spec R D H _).right)

def cmpAbqH0 : TwistEnd.Mat (cmpAbqData R D) :=
  mkCmpMat R D (fun x y ↦ match x, y with
    | .inl (), .inr (.inr (.inr i)) => pVal R (predH1 R D H) .p1r i.1.1 | _, _ => 0)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | i <;>
      first | exact mul_zero _ | exact (h2Map R D H).left .q0r i.1)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | i <;>
      first | exact zero_mul _ | exact (h2Map R D H).right .q0r i.1)

set_option maxHeartbeats 800000 in
lemma cmpAbq_d_H0 :
    TwistEnd.dLin (cmpAbqData R D) (cmpAbqH0 R D H) =
      cmpAbqYP R D * cmpAbqH1 R D H * cmpAbqXR R D - cmpAbqXP R D * cmpAbqH1 R D H * cmpAbqYR R D := by
  have hm0 : cmpAbqH0 R D H ∈ TwistEnd.gr (cmpAbqData R D) (-1) := fun x y ↦ by
    rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | i <;> first
      | exact Submodule.zero_mem _
      | (have hm : pVal R (predH1 R D H) .p1r i.1.1 ∈ (vAlg R).grading (i.1.1.deg - 1) := (h2Map R D H).mem .q0r i.1; exact (show i.1.1.deg - 1 = -1 + i.1.1.deg - 0 by ring) ▸ hm)
  refine TwistEnd.ext _ fun x y ↦ ?_
  rw [TwistEnd.val_dLin_homog _ hm0 x y, show ((-1 : ℤ).negOnePow : ℤ) = -1 from np_m1_c]
  change (∑ z : CmpAbqIdx, (cmpAbqData R D).δ x z * (cmpAbqH0 R D H).mat z y) +
      sgn (cmpAbqData R D) x • (vAlg R).d ((cmpAbqH0 R D H).mat x y) -
      (-1 : ℤ) • (∑ z : CmpAbqIdx, (cmpAbqH0 R D H).mat x z * (cmpAbqData R D).δ z y) =
    (∑ w : CmpAbqIdx, (∑ z : CmpAbqIdx, (cmpAbqYP R D).mat x z * (cmpAbqH1 R D H).mat z w) * (cmpAbqXR R D).mat w y) -
    (∑ w : CmpAbqIdx, (∑ z : CmpAbqIdx, (cmpAbqXP R D).mat x z * (cmpAbqH1 R D H).mat z w) * (cmpAbqYR R D).mat w y)
  have hL0 : ∀ a b : CmpAbqIdx,
      a ≠ .inl () ∨ (match b with | .inr (.inr (.inr _)) => false | _ => true) = true →
      (∑ z : CmpAbqIdx, (cmpAbqData R D).δ a z * (cmpAbqH0 R D H).mat z b) +
        sgn (cmpAbqData R D) a • (vAlg R).d ((cmpAbqH0 R D H).mat a b) -
        (-1 : ℤ) • (∑ z : CmpAbqIdx, (cmpAbqH0 R D H).mat a z * (cmpAbqData R D).δ z b) =
      (∑ w : CmpAbqIdx, (∑ z : CmpAbqIdx, (cmpAbqYP R D).mat a z * (cmpAbqH1 R D H).mat z w) * (cmpAbqXR R D).mat w b) -
      (∑ w : CmpAbqIdx, (∑ z : CmpAbqIdx, (cmpAbqXP R D).mat a z * (cmpAbqH1 R D H).mat z w) * (cmpAbqYR R D).mat w b) := by
    intro a b hab
    have h1 : ∀ z, (cmpAbqData R D).δ a z * (cmpAbqH0 R D H).mat z b = 0 := fun z ↦ by
      rcases a with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases z with ⟨⟩ | ⟨⟩ | _ | _ <;> first | exact zero_mul _ | exact mul_zero _
    have h2 : (cmpAbqH0 R D H).mat a b = 0 := by
      rcases a with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases b with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | (rcases hab with h | h; exact absurd rfl h; exact Bool.noConfusion h)
    have h3 : ∀ z, (cmpAbqH0 R D H).mat a z * (cmpAbqData R D).δ z b = 0 := fun z ↦ by
      rcases a with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases z with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases b with ⟨⟩ | ⟨⟩ | _ | _ <;>
        first | exact zero_mul _ | exact mul_zero _ | (rcases hab with h | h; exact absurd rfl h; exact Bool.noConfusion h)
    have h4 : ∀ w, (∑ z : CmpAbqIdx, (cmpAbqYP R D).mat a z * (cmpAbqH1 R D H).mat z w) * (cmpAbqXR R D).mat w b = 0 := fun w ↦ by
      rcases a with ⟨⟩ | ⟨⟩ | _ | _
      · rcases b with ⟨⟩ | ⟨⟩ | _ | _
        · rcases w with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> exact mul_zero _
        · rcases w with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> exact mul_zero _
        · rcases w with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> exact mul_zero _
        · rcases hab with h | h; exact absurd rfl h; exact Bool.noConfusion h
      all_goals rw [Finset.sum_eq_zero (fun z _ ↦ by rcases z with ⟨⟩ | ⟨⟩ | _ | _ <;> exact zero_mul _), zero_mul]
    have h5 : ∀ w, (∑ z : CmpAbqIdx, (cmpAbqXP R D).mat a z * (cmpAbqH1 R D H).mat z w) * (cmpAbqYR R D).mat w b = 0 := fun w ↦ by
      rcases a with ⟨⟩ | ⟨⟩ | _ | _
      · rcases b with ⟨⟩ | ⟨⟩ | _ | _
        · rcases w with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> exact mul_zero _
        · rcases w with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> exact mul_zero _
        · rcases w with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> exact mul_zero _
        · rcases hab with h | h; exact absurd rfl h; exact Bool.noConfusion h
      all_goals rw [Finset.sum_eq_zero (fun z _ ↦ by rcases z with ⟨⟩ | ⟨⟩ | _ | _ <;> exact zero_mul _), zero_mul]
    simp only [Finset.sum_eq_zero (fun z _ ↦ h1 z), Finset.sum_eq_zero (fun z _ ↦ h3 z),
      Finset.sum_eq_zero (fun w _ ↦ h4 w), Finset.sum_eq_zero (fun w _ ↦ h5 w),
      h2, vd_zero, smul_zero, add_zero, sub_zero]
  rcases x with ⟨⟩ | ⟨⟩ | p | i
  · rcases y with ⟨⟩ | ⟨⟩ | q | l
    · exact hL0 _ _ (Or.inr rfl)
    · exact hL0 _ _ (Or.inr rfl)
    · exact hL0 _ _ (Or.inr rfl)
    · have hch := (vertSliceMap (predAbqDelta_vert R D) (p2Delta_vert R) (h2Map R D H) (h2Phi_vert R D H) 2).chain ⟨.q0r, rfl⟩ l
      let e2 : Fin 3 ≃ P2V2 :=
        { toFun := fun | 0 => ⟨.q0r, rfl⟩ | 1 => ⟨.q0x, rfl⟩ | 2 => ⟨.q0y, rfl⟩
          invFun := fun | ⟨.q0r, _⟩ => 0 | ⟨.q0x, _⟩ => 1 | _ => 2
          left_inv := fun k ↦ by fin_cases k <;> rfl
          right_inv := fun ⟨a, ha⟩ ↦ by cases a <;> first | rfl | simp [P2Idx.vert] at ha }
      change (∑ a : P2V2, p2Delta R .q0r a.1 * h2Phi R D H a.1 l.1) +
          ((1 : ℤ).negOnePow : ℤ) • (vAlg R).d (pVal R (predH1 R D H) .p1r l.1.1) =
        ∑ s : AbqR0, pVal R (predH1 R D H) .p1r s.1.1 * p1PredDelta R D s.1.1 l.1.1 at hch
      rw [← Fintype.sum_equiv e2 _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hch
      simp only [e2, Equiv.coe_fn_mk, p2Delta, h2Phi, zero_mul, zero_add, np_1_c, neg_one_zsmul, neg_mul] at hch
      rw [show (∑ z : CmpAbqIdx, (cmpAbqData R D).δ (.inl ()) z * (cmpAbqH0 R D H).mat z (.inr (.inr (.inr l)))) = 0 from
          Finset.sum_eq_zero fun z _ ↦ by rcases z with ⟨⟩ | ⟨⟩ | _ | _ <;> exact zero_mul _,
        show sgn (cmpAbqData R D) (.inl ()) = 1 from rfl, one_zsmul, zero_add,
        show (∑ z : CmpAbqIdx, (cmpAbqH0 R D H).mat (.inl ()) z * (cmpAbqData R D).δ z (.inr (.inr (.inr l)))) =
          ∑ s : AbqR0, pVal R (predH1 R D H) .p1r s.1.1 * p1PredDelta R D s.1.1 l.1.1 from by
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp only [Fintype.sum_unique, cmpAbqH0, mkCmpMat, cmpAbqData, cmpAbqDelta, zero_mul, Finset.sum_const_zero, zero_add],
        neg_one_zsmul, sub_neg_eq_add]
      have hR1 : (∑ w : CmpAbqIdx, (∑ z : CmpAbqIdx, (cmpAbqYP R D).mat (.inl ()) z * (cmpAbqH1 R D H).mat z w) * (cmpAbqXR R D).mat w (.inr (.inr (.inr l)))) =
          p1V R (yP R) * pVal R (predH1 R D H) .p1x l.1.1 := by
        rw [Finset.sum_eq_single (.inr (.inr (.inl (.inl l)))) (fun w _ hw ↦ by
          rcases w with ⟨⟩ | ⟨⟩ | (r | _ | _) | _ <;> first | exact mul_zero _ | (dsimp only [cmpAbqXR, mkCmpMat]; rw [ite_eq_right (fun h ↦ hw (by rw [h])), mul_zero])) (by simp),
          Finset.sum_eq_single (.inr (.inl ())) (fun z _ hz ↦ by
            rcases z with ⟨⟩ | ⟨⟩ | _ | _ <;> first | exact zero_mul _ | exact absurd rfl hz) (by simp)]
        dsimp only [cmpAbqYP, cmpAbqH1, cmpAbqXR, mkCmpMat, eH0, rm1AbqToRm1]
        rw [ite_eq_left rfl, mul_assoc]; exact congrArg (p1V R (yP R) * ·) ((h2Map R D H).right .q0x l.1)
      have hR2 : (∑ w : CmpAbqIdx, (∑ z : CmpAbqIdx, (cmpAbqXP R D).mat (.inl ()) z * (cmpAbqH1 R D H).mat z w) * (cmpAbqYR R D).mat w (.inr (.inr (.inr l)))) =
          p1V R (xP R) * pVal R (predH1 R D H) .p1y l.1.1 := by
        rw [Finset.sum_eq_single (.inr (.inr (.inl (.inr (.inl l))))) (fun w _ hw ↦ by
          rcases w with ⟨⟩ | ⟨⟩ | (_ | r | _) | _ <;> first | exact mul_zero _ | (dsimp only [cmpAbqYR, mkCmpMat]; rw [ite_eq_right (fun h ↦ hw (by rw [h])), mul_zero])) (by simp),
          Finset.sum_eq_single (.inr (.inl ())) (fun z _ hz ↦ by
            rcases z with ⟨⟩ | ⟨⟩ | _ | _ <;> first | exact zero_mul _ | exact absurd rfl hz) (by simp)]
        dsimp only [cmpAbqXP, cmpAbqH1, cmpAbqYR, mkCmpMat, eH0, rm1AbqToRm1]
        rw [ite_eq_left rfl, mul_assoc]; exact congrArg (p1V R (xP R) * ·) ((h2Map R D H).right .q0y l.1)
      rw [hR1, hR2]
      exact (fun {M : Type} [AddCommGroup M] {a b c d : M} (h' : a + -b + -c = d) ↦
        (by rw [← h']; abel : c + d = a - b)) hch
  · exact hL0 _ _ (Or.inl (by simp))
  · exact hL0 _ _ (Or.inl (by simp))
  · exact hL0 _ _ (Or.inl (by simp))

set_option maxHeartbeats 800000 in
/-- The 12-slot `rel3` data on `P ⊕ R̃(-1)_{abq}`. -/
def cmpAbqRel3SlotData : SlotData (cmpAbqData R D) 8 cmpAbqVert 12 :=
  mkRel3SlotData R cmpAbqVert (cmpAbqXP R D) (cmpAbqYP R D) (cmpAbqXR R D) (cmpAbqYR R D)
    (cmpAbqH1 R D H) (cmpAbqH0 R D H)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      first | exact Submodule.zero_mem _ | exact (VSpec.ofC0 (c0_xP R)).mem)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      first | exact Submodule.zero_mem _ | exact (VSpec.ofC0 (c0_yP R)).mem)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | (i | _ | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      first | exact Submodule.zero_mem _ | (dsimp only [TwistEnd.val, cmpAbqXR, mkCmpMat, cmpAbqData, cmpAbqDeg, rm1AbqToRm1]; split_ifs with h <;> first | (subst h; rw [zero_add, sub_self]; exact eV_mem R _) | exact Submodule.zero_mem _))
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | (_ | i | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      first | exact Submodule.zero_mem _ | (dsimp only [TwistEnd.val, cmpAbqYR, mkCmpMat, cmpAbqData, cmpAbqDeg, rm1AbqToRm1]; split_ifs with h <;> first | (subst h; rw [zero_add, sub_self]; exact eV_mem R _) | exact Submodule.zero_mem _))
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | p | _ <;>
      first | exact Submodule.zero_mem _ | (dsimp only [TwistEnd.val, cmpAbqH1, mkCmpMat, cmpAbqData, cmpAbqDeg]; rw [zero_add, sub_zero]; exact (eH0_spec R D H _).mem))
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | i <;>
      first | exact Submodule.zero_mem _ | (have hm : pVal R (predH1 R D H) .p1r i.1.1 ∈ (vAlg R).grading (i.1.1.deg - 1) := (h2Map R D H).mem .q0r i.1; exact (show i.1.1.deg - 1 = -1 + i.1.1.deg - 0 by ring) ▸ hm))
    (TwistEnd.ext _ fun x y ↦ by
      rw [TwistEnd.val_dLin_homog _ (show cmpAbqXP R D ∈ TwistEnd.gr _ 0 from fun x y ↦ by
        rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
          first | exact Submodule.zero_mem _ | exact (VSpec.ofC0 (c0_xP R)).mem)]
      change _ = 0
      rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
        simp only [Fintype.sum_sum_type, cmpAbqXP, mkCmpMat, cmpAbqData, cmpAbqDelta,
          TwistEnd.val, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, sub_zero,
          vd_zero, smul_zero, p1V_d, (c0_xP (withPin := true) R).closed, p1V_zero, Fintype.sum_unique])
    (TwistEnd.ext _ fun x y ↦ by
      rw [TwistEnd.val_dLin_homog _ (show cmpAbqYP R D ∈ TwistEnd.gr _ 0 from fun x y ↦ by
        rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
          first | exact Submodule.zero_mem _ | exact (VSpec.ofC0 (c0_yP R)).mem)]
      change _ = 0
      rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
        simp only [Fintype.sum_sum_type, cmpAbqYP, mkCmpMat, cmpAbqData, cmpAbqDelta,
          TwistEnd.val, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, sub_zero,
          vd_zero, smul_zero, p1V_d, (c0_yP (withPin := true) R).closed, p1V_zero, Fintype.sum_unique])
    (TwistEnd.ext _ fun x y ↦ by
      rw [TwistEnd.val_dLin_homog _ (show cmpAbqXR R D ∈ TwistEnd.gr _ 0 from fun x y ↦ by
        rcases x with ⟨⟩ | ⟨⟩ | (i | _ | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
          first | exact Submodule.zero_mem _ | (dsimp only [TwistEnd.val, cmpAbqXR, mkCmpMat, cmpAbqData, cmpAbqDeg, rm1AbqToRm1]; split_ifs with h <;> first | (subst h; rw [zero_add, sub_self]; exact eV_mem R _) | exact Submodule.zero_mem _))]
      change _ = 0
      rcases x with ⟨⟩ | ⟨⟩ | (i | _ | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, cmpAbqXR, mkCmpMat, cmpAbqData, cmpAbqDelta,
          rm1AbqData, predRm1Delta, rm1AbqToRm1, TwistEnd.val, zero_mul, mul_zero, Finset.sum_const_zero,
          add_zero, zero_add, sub_zero, vd_zero, smul_zero]
      rw [Finset.sum_eq_single l (fun a _ ha ↦ by rw [ite_eq_right ha, mul_zero]) (by simp),
          Finset.sum_eq_single i (fun a _ ha ↦ by rw [ite_eq_right ha.symm, zero_mul]) (by simp),
          ite_eq_left rfl, ite_eq_left rfl, show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul,
          (p1PredDelta_spec R D i.1.1 l.1.1).right, (p1PredDelta_spec R D i.1.1 l.1.1).left]
      split_ifs <;> simp [eV_d, vd_zero, sub_self])
    (TwistEnd.ext _ fun x y ↦ by
      rw [TwistEnd.val_dLin_homog _ (show cmpAbqYR R D ∈ TwistEnd.gr _ 0 from fun x y ↦ by
        rcases x with ⟨⟩ | ⟨⟩ | (_ | i | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
          first | exact Submodule.zero_mem _ | (dsimp only [TwistEnd.val, cmpAbqYR, mkCmpMat, cmpAbqData, cmpAbqDeg, rm1AbqToRm1]; split_ifs with h <;> first | (subst h; rw [zero_add, sub_self]; exact eV_mem R _) | exact Submodule.zero_mem _))]
      change _ = 0
      rcases x with ⟨⟩ | ⟨⟩ | (_ | i | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, cmpAbqYR, mkCmpMat, cmpAbqData, cmpAbqDelta,
          rm1AbqData, predRm1Delta, rm1AbqToRm1, TwistEnd.val, zero_mul, mul_zero, Finset.sum_const_zero,
          add_zero, zero_add, sub_zero, vd_zero, smul_zero]
      rw [Finset.sum_eq_single l (fun a _ ha ↦ by rw [ite_eq_right ha, mul_zero]) (by simp),
          Finset.sum_eq_single i (fun a _ ha ↦ by rw [ite_eq_right ha.symm, zero_mul]) (by simp),
          ite_eq_left rfl, ite_eq_left rfl, show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul,
          (p1PredDelta_spec R D i.1.1 l.1.1).right, (p1PredDelta_spec R D i.1.1 l.1.1).left]
      split_ifs <;> simp [eV_d, vd_zero, sub_self])
    (TwistEnd.ext _ fun x y ↦ by
      rw [TwistEnd.val_dLin_homog _ (show cmpAbqH1 R D H ∈ TwistEnd.gr _ 0 from fun x y ↦ by
        rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | p | _ <;>
          first | exact Submodule.zero_mem _ | (dsimp only [TwistEnd.val, cmpAbqH1, mkCmpMat, cmpAbqData, cmpAbqDeg]; rw [zero_add, sub_zero]; exact (eH0_spec R D H _).mem))]
      change _ = 0
      rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | q | _ <;>
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, cmpAbqH1, mkCmpMat, cmpAbqData, cmpAbqDelta,
          cmpAbqDeg, TwistEnd.val, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
          sub_zero, vd_zero, smul_zero, sgn, show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul]
      have hch := (eH0AbqMap R D H).chain () q
      rw [Fintype.sum_unique, show (unitCol R 1).δ () () = 0 from rfl, zero_mul, zero_add,
        show sgn (unitCol R 1) () = 1 from rfl, one_zsmul,
        Fintype.sum_sum_type, Fintype.sum_sum_type] at hch
      exact sub_eq_zero.mpr hch)
    (cmpAbq_d_H0 R D H)
    (fun x y h ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | exact h.elim (fun h1 ↦ absurd rfl h1) (fun h2 ↦ absurd rfl h2))
    (fun x y h ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | exact h.elim (fun h1 ↦ absurd rfl h1) (fun h2 ↦ absurd rfl h2))
    (fun x y h ↦ by rcases x with ⟨⟩ | ⟨⟩ | (i | _ | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;> first | rfl | exact h.elim (fun h1 ↦ absurd rfl h1) (fun h2 ↦ absurd rfl h2))
    (fun x y h ↦ by rcases x with ⟨⟩ | ⟨⟩ | (_ | i | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;> first | rfl | exact h.elim (fun h1 ↦ absurd rfl h1) (fun h2 ↦ absurd rfl h2))
    (fun x y h ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | exact h.elim (fun h1 ↦ absurd rfl h1) (fun h2 ↦ absurd rfl h2))
    (fun x y h ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | exact h.elim (fun h1 ↦ absurd rfl h1) (fun h2 ↦ absurd rfl h2))

def h1Phi (a : PredP1Idx) (x : CmpAbqIdx) : (vAlg R).A :=
  match a, x with
  | .p0, .inl () => eV R 0
  | .p1, .inr (.inl ()) => eV R 1
  | .q0, .inr (.inr (.inl p)) => eH0 R D H (rm1AbqToRm1 p)
  | .q1r, .inr (.inr (.inr i)) => pVal R (predH1 R D H) .p1r i.1.1
  | .q1x, .inr (.inr (.inr i)) => pVal R (predH1 R D H) .p1x i.1.1
  | .q1y, .inr (.inr (.inr i)) => pVal R (predH1 R D H) .p1y i.1.1
  | _, _ => 0

set_option maxHeartbeats 400000 in
def h1Map : MapData (cmpAbqData R D) (p1CmpData R) where
  φ := h1Phi R D H
  mem a x := by
    cases a with
    | p0 => rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> first | exact Submodule.zero_mem _ | exact eV_mem R 0
    | p1 => rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> first | exact Submodule.zero_mem _ | exact eV_mem R 1
    | q0 => rcases x with ⟨⟩ | ⟨⟩ | p | _ <;> first | exact Submodule.zero_mem _ | exact (show (rm1AbqToRm1 p).deg = (rm1AbqToRm1 p).deg - 0 by ring) ▸ (eH0_spec R D H _).mem
    | q1r => rcases x with ⟨⟩ | ⟨⟩ | _ | i <;> first | exact Submodule.zero_mem _ | exact (h2Map R D H).mem .q0r i.1
    | q1x => rcases x with ⟨⟩ | ⟨⟩ | _ | i <;> first | exact Submodule.zero_mem _ | exact (h2Map R D H).mem .q0x i.1
    | q1y => rcases x with ⟨⟩ | ⟨⟩ | _ | i <;> first | exact Submodule.zero_mem _ | exact (h2Map R D H).mem .q0y i.1
  left a x := by
    cases a with
    | p0 => rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> first | exact mul_zero _ | exact eV_idem R 0
    | p1 => rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> first | exact mul_zero _ | exact eV_idem R 1
    | q0 => rcases x with ⟨⟩ | ⟨⟩ | p | _ <;> first | exact mul_zero _ | exact (eH0_spec R D H (rm1AbqToRm1 p)).left
    | q1r => rcases x with ⟨⟩ | ⟨⟩ | _ | i <;> first | exact mul_zero _ | exact (h2Map R D H).left .q0r i.1
    | q1x => rcases x with ⟨⟩ | ⟨⟩ | _ | i <;> first | exact mul_zero _ | exact (h2Map R D H).left .q0x i.1
    | q1y => rcases x with ⟨⟩ | ⟨⟩ | _ | i <;> first | exact mul_zero _ | exact (h2Map R D H).left .q0y i.1
  right a x := by
    cases a with
    | p0 => rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> first | exact zero_mul _ | exact eV_idem R 0
    | p1 => rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> first | exact zero_mul _ | exact eV_idem R 1
    | q0 => rcases x with ⟨⟩ | ⟨⟩ | p | _ <;> first | exact zero_mul _ | exact (eH0_spec R D H (rm1AbqToRm1 p)).right
    | q1r => rcases x with ⟨⟩ | ⟨⟩ | _ | i <;> first | exact zero_mul _ | exact (h2Map R D H).right .q0r i.1
    | q1x => rcases x with ⟨⟩ | ⟨⟩ | _ | i <;> first | exact zero_mul _ | exact (h2Map R D H).right .q0x i.1
    | q1y => rcases x with ⟨⟩ | ⟨⟩ | _ | i <;> first | exact zero_mul _ | exact (h2Map R D H).right .q0y i.1
  chain a x := by
    change (∑ b : PredP1Idx, p1CmpDelta R a b * h1Phi R D H b x) +
        ((a.deg).negOnePow : ℤ) • (vAlg R).d (h1Phi R D H a x) =
      ∑ y : CmpAbqIdx, h1Phi R D H a y * cmpAbqDelta R D y x
    have hsum6 : ∀ f : PredP1Idx → (vAlg R).A, ∑ b : PredP1Idx, f b = f .p0 + f .p1 + f .q0 + f .q1r + f .q1x + f .q1y :=
      fun f ↦ by change PredP1Idx.all.toFinset.sum f = _; rw [List.sum_toFinset _ (by decide)]; simp [PredP1Idx.all, add_assoc]
    rw [hsum6, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    cases a <;> rcases x with ⟨⟩ | ⟨⟩ | q | l
    all_goals first
      | (simp only [p1CmpDelta, h1Phi, cmpAbqDelta, PredP1Idx.deg, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero, zero_add, vd_zero, eV_d, smul_zero]; done)
      | (simp only [p1CmpDelta, h1Phi, cmpAbqDelta, PredP1Idx.deg, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero, zero_add]
         have hch := (eH0AbqMap R D H).chain () q
         rw [Fintype.sum_unique, show (unitCol R 1).δ () () = 0 from rfl, zero_mul, zero_add] at hch
         exact hch)
      | (simp only [p1CmpDelta, h1Phi, cmpAbqDelta, PredP1Idx.deg, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero, zero_add]
         have hch := fun (u : P2V2) ↦ (vertSliceMap (predAbqDelta_vert R D) (p2Delta_vert R) (h2Map R D H) (h2Phi_vert R D H) 2).chain u l
         first
         | (have h := hch ⟨.q0r, rfl⟩; let e2 : Fin 3 ≃ P2V2 :=
              { toFun := fun | 0 => ⟨.q0r, rfl⟩ | 1 => ⟨.q0x, rfl⟩ | 2 => ⟨.q0y, rfl⟩
                invFun := fun | ⟨.q0r, _⟩ => 0 | ⟨.q0x, _⟩ => 1 | _ => 2
                left_inv := fun k ↦ by fin_cases k <;> rfl
                right_inv := fun ⟨u, hu⟩ ↦ by cases u <;> first | rfl | simp [P2Idx.vert] at hu }
            change (∑ u : P2V2, p2Delta R .q0r u.1 * h2Phi R D H u.1 l.1) + _ = _ at h
            rw [← Fintype.sum_equiv e2 _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at h
            simp only [e2, Equiv.coe_fn_mk, p2Delta, h2Phi, zero_mul, zero_add] at h
            exact h)
         | (have h := hch ⟨.q0x, rfl⟩; change (∑ u : P2V2, p2Delta R .q0x u.1 * h2Phi R D H u.1 l.1) + _ = _ at h
            rw [Finset.sum_eq_zero (fun u _ ↦ by rcases u with ⟨u, _⟩; cases u <;> exact zero_mul _), zero_add] at h; exact h)
         | (have h := hch ⟨.q0y, rfl⟩; change (∑ u : P2V2, p2Delta R .q0y u.1 * h2Phi R D H u.1 l.1) + _ = _ at h
            rw [Finset.sum_eq_zero (fun u _ ↦ by rcases u with ⟨u, _⟩; cases u <;> exact zero_mul _), zero_add] at h; exact h))

set_option maxHeartbeats 800000 in
/-- The 12-slot comparison complex on `P ⊕ R̃(-1)_{abq}` is acyclic. -/
theorem predCmpAbqCx_acyclic :
    IsAcyclic (induceSlot (cmpAbqData R D) 8 cmpAbqVert (cmpAbqRel3SlotData R D H) (cmpAbqDelta_vert R D)) := by
  have hv : ∀ j i, j.vert ≠ cmpAbqVert i → h1Phi R D H j i = 0 := fun j i h ↦ by
    cases j <;> rcases i with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | exact absurd rfl h
  have hsum6 : ∀ f : PredP1Idx → (vAlg R).A, ∑ b : PredP1Idx, f b = f .p0 + f .p1 + f .q0 + f .q1r + f .q1x + f .q1y :=
    fun f ↦ by change PredP1Idx.all.toFinset.sum f = _; rw [List.sum_toFinset _ (by decide)]; simp [PredP1Idx.all, add_assoc]
  have hmul : ∀ (A2 B2 : TwistEnd.Mat (p1CmpData R)) (A1 B1 : TwistEnd.Mat (cmpAbqData R D)),
      (∀ x y, ∑ i, TwistEnd.val _ A2 x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ A1 i y) →
      (∀ x y, ∑ i, TwistEnd.val _ B2 x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ B1 i y) →
      ∀ x y, ∑ i, TwistEnd.val _ (A2 * B2) x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ (A1 * B1) i y := by
    intro A2 B2 A1 B1 hA hB x y
    calc ∑ i, (∑ m, TwistEnd.val _ A2 x m * TwistEnd.val _ B2 m i) * h1Phi R D H i y
        = ∑ m, TwistEnd.val _ A2 x m * ∑ i, TwistEnd.val _ B2 m i * h1Phi R D H i y := by
            simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
      _ = ∑ i, (∑ m, TwistEnd.val _ A2 x m * h1Phi R D H m i) * TwistEnd.val _ B1 i y := by
            simp_rw [hB, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]; exact Finset.sum_comm
      _ = ∑ m, ∑ i, h1Phi R D H x m * (TwistEnd.val _ A1 m i * TwistEnd.val _ B1 i y) := by
            simp_rw [hA, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ = _ := by simp only [← Finset.mul_sum]; rfl
  have hneg : ∀ (A2 : TwistEnd.Mat (p1CmpData R)) (A1 : TwistEnd.Mat (cmpAbqData R D)) x y,
      (∑ i, TwistEnd.val _ A2 x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ A1 i y) →
      ∑ i, TwistEnd.val _ (-A2) x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ (-A1) i y := by
    intro A2 A1 x y h; change ∑ i, (-TwistEnd.val _ A2 x i) * _ = ∑ i, _ * (-TwistEnd.val _ A1 i y)
    simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, h]
  have hXP : ∀ x y, ∑ i, TwistEnd.val _ (p1XP R) x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ (cmpAbqXP R D) i y := fun x y ↦ by
    have hxpl : eV R 0 * p1V R (xP R) = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).left
    have hxpr : p1V R (xP R) * eV R 1 = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).right
    rw [hsum6, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    cases x <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      simp [p1XP, cmpAbqXP, p1S_val, mkCmpMat, h1Phi, TwistEnd.val, PredP1Idx.base, cmpAbqBase, hxpl, hxpr]
  have hYP : ∀ x y, ∑ i, TwistEnd.val _ (p1YP R) x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ (cmpAbqYP R D) i y := fun x y ↦ by
    have hypl : eV R 0 * p1V R (yP R) = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).left
    have hypr : p1V R (yP R) * eV R 1 = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).right
    rw [hsum6, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    cases x <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      simp [p1YP, cmpAbqYP, p1S_val, mkCmpMat, h1Phi, TwistEnd.val, PredP1Idx.base, cmpAbqBase, hypl, hypr]
  have hXR : ∀ x y, ∑ i, TwistEnd.val _ (p1XR R) x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ (cmpAbqXR R D) i y := fun x y ↦ by
    rw [hsum6, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    cases x <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      simp only [p1XR, cmpAbqXR, p1S_val, mkCmpMat, h1Phi, TwistEnd.val, PredP1Idx.base, eV_idem,
        reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_eq_single (.inl l) (fun r _ hr ↦ by rcases r with r | _ | _ <;> (dsimp only; first | (rw [ite_eq_right (fun h ↦ hr (by rw [h])), mul_zero]) | exact mul_zero _)) (by simp)]
    dsimp only [eH0, rm1AbqToRm1]; rw [ite_eq_left rfl]
    exact ((h2Map R D H).left .q0x l.1).trans ((h2Map R D H).right .q0x l.1).symm
  have hYR : ∀ x y, ∑ i, TwistEnd.val _ (p1YR R) x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ (cmpAbqYR R D) i y := fun x y ↦ by
    rw [hsum6, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    cases x <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      simp only [p1YR, cmpAbqYR, p1S_val, mkCmpMat, h1Phi, TwistEnd.val, PredP1Idx.base, eV_idem,
        reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_eq_single (.inr (.inl l)) (fun r _ hr ↦ by rcases r with _ | r | _ <;> (dsimp only; first | (rw [ite_eq_right (fun h ↦ hr (by rw [h])), mul_zero]) | exact mul_zero _)) (by simp)]
    dsimp only [eH0, rm1AbqToRm1]; rw [ite_eq_left rfl]
    exact ((h2Map R D H).left .q0y l.1).trans ((h2Map R D H).right .q0y l.1).symm
  have hH1 : ∀ x y, ∑ i, TwistEnd.val _ (p1H1 R) x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ (cmpAbqH1 R D H) i y := fun x y ↦ by
    rw [hsum6, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    cases x <;> rcases y with ⟨⟩ | ⟨⟩ | q | _ <;>
      simp only [p1H1, cmpAbqH1, p1S_val, mkCmpMat, h1Phi, TwistEnd.val, PredP1Idx.base, eV_idem,
        reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
  have hH0 : ∀ x y, ∑ i, TwistEnd.val _ (p1H0 R) x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ (cmpAbqH0 R D H) i y := fun x y ↦ by
    rw [hsum6, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    cases x <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      simp only [p1H0, cmpAbqH0, p1S_val, mkCmpMat, h1Phi, TwistEnd.val, PredP1Idx.base, eV_idem,
        reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
  refine isAcyclic_of_slotMap (cmpAbqRel3SlotData R D H) (p1Rel3SlotData R)
    (cmpAbqDelta_vert R D) (p1CmpDelta_vert R) rfl rfl
    (mkRel3SlotMat_tri R _ _ _ _ _ _) (mkRel3SlotMat_tri R _ _ _ _ _ _)
    (h1Map R D H) hv ?_ (p1Rel3Cx_acyclic R) ?_
  · intro a c j l _ _
    change ∑ i, TwistEnd.val _ (mkRel3SlotMat R _ _ _ _ _ _ a c) j i * h1Phi R D H i l =
      ∑ i, h1Phi R D H j i * TwistEnd.val _ (mkRel3SlotMat R _ _ _ _ _ _ a c) i l
    unfold mkRel3SlotMat; split
    case h_1 => exact hneg _ _ _ _ (hYP j l)
    case h_2 | h_6 | h_9 => exact hmul _ _ _ _ hXP hH1 j l
    case h_3 => exact hH0 j l
    case h_4 | h_8 => exact hneg _ _ _ _ (hXP j l)
    case h_5 => exact hYP j l
    case h_7 | h_11 => exact hneg _ _ _ _ (hH0 j l)
    case h_10 => exact hmul _ _ _ _ hYP hH1 j l
    case h_12 | h_13 => exact hmul _ _ _ _ hH1 hXR j l
    case h_14 => exact hYR j l
    case h_15 | h_17 | h_19 => exact hXR j l
    case h_16 | h_18 => exact hneg _ _ _ _ (hYR j l)
    case h_20 =>
      exact (Finset.sum_eq_zero fun _ _ ↦ zero_mul _).trans (Finset.sum_eq_zero fun _ _ ↦ mul_zero _).symm
  · have hv0 : IsAcyclic (cone (vertSliceMap (cmpAbqDelta_vert R D) (p1CmpDelta_vert R) (h1Map R D H) hv 0)) :=
      isAcyclic_of_reindex_p
        { toFun := fun | .inl () => .inl ⟨.p0, rfl⟩ | .inr () => .inr ⟨.inl (), rfl⟩
          invFun := fun | .inl _ => .inl () | .inr _ => .inr ()
          left_inv := fun | .inl () | .inr () => rfl
          right_inv := fun | .inl ⟨u, hu⟩ => by cases u <;> first | rfl | simp [PredP1Idx.vert] at hu
                           | .inr ⟨x, hx⟩ => by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | simp [cmpAbqVert] at hx }
        (isAcyclic_of_congr (fun | .inl () | .inr () => rfl) (fun | .inl () | .inr () => rfl)
          (fun | .inl (), .inl () | .inl (), .inr () | .inr (), .inl () | .inr (), .inr () => by simp [cone, reindex, vertSlice, vertSliceMap, subBy, unitCol, h1Map, h1Phi, cmpAbqData, cmpAbqDelta, p1CmpData, p1CmpDelta])
          (isAcyclic_cone_id (unitCol R 0)))
    have hv1 : IsAcyclic (cone (vertSliceMap (cmpAbqDelta_vert R D) (p1CmpDelta_vert R) (h1Map R D H) hv 1)) :=
      isAcyclic_of_reindex_p
        { toFun := fun | .inl () => .inl ⟨.p1, rfl⟩ | .inr () => .inr ⟨.inr (.inl ()), rfl⟩
          invFun := fun | .inl _ => .inl () | .inr _ => .inr ()
          left_inv := fun | .inl () | .inr () => rfl
          right_inv := fun | .inl ⟨u, hu⟩ => by cases u <;> first | rfl | simp [PredP1Idx.vert] at hu
                           | .inr ⟨x, hx⟩ => by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | simp [cmpAbqVert] at hx }
        (isAcyclic_of_congr (fun | .inl () | .inr () => rfl) (fun | .inl () | .inr () => rfl)
          (fun | .inl (), .inl () | .inl (), .inr () | .inr (), .inl () | .inr (), .inr () => by simp [cone, reindex, vertSlice, vertSliceMap, subBy, unitCol, h1Map, h1Phi, cmpAbqData, cmpAbqDelta, p1CmpData, p1CmpDelta])
          (isAcyclic_cone_id (unitCol R 1)))
    have hv2 : IsAcyclic (cone (vertSliceMap (cmpAbqDelta_vert R D) (p1CmpDelta_vert R) (h1Map R D H) hv 2)) :=
      isAcyclic_of_reindex_p
        { toFun := fun | .inl () => .inl ⟨.q0, rfl⟩ | .inr p => .inr ⟨.inr (.inr (.inl p)), rfl⟩
          invFun := fun | .inl _ => .inl () | .inr ⟨.inr (.inr (.inl p)), _⟩ => .inr p | _ => .inl ()
          left_inv := fun | .inl () | .inr _ => rfl
          right_inv := fun | .inl ⟨u, hu⟩ => by cases u <;> first | rfl | simp [PredP1Idx.vert] at hu
                           | .inr ⟨x, hx⟩ => by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | simp [cmpAbqVert] at hx }
        (isAcyclic_of_congr (fun | .inl () | .inr _ => rfl) (fun | .inl () | .inr _ => rfl)
          (fun | .inl (), .inl () | .inl (), .inr _ | .inr _, .inl () | .inr _, .inr _ => rfl)
          (eH0Cone_acyclic R D H))
    have hv3 : IsAcyclic (cone (vertSliceMap (cmpAbqDelta_vert R D) (p1CmpDelta_vert R) (h1Map R D H) hv 3)) :=
      isAcyclic_of_reindex_p
        { toFun := fun
            | .inl ⟨.q0r, _⟩ => .inl ⟨.q1r, rfl⟩ | .inl ⟨.q0x, _⟩ => .inl ⟨.q1x, rfl⟩ | .inl _ => .inl ⟨.q1y, rfl⟩
            | .inr i => .inr ⟨.inr (.inr (.inr i)), rfl⟩
          invFun := fun
            | .inl ⟨.q1r, _⟩ => .inl ⟨.q0r, rfl⟩ | .inl ⟨.q1x, _⟩ => .inl ⟨.q0x, rfl⟩ | .inl _ => .inl ⟨.q0y, rfl⟩
            | .inr ⟨.inr (.inr (.inr i)), _⟩ => .inr i | _ => .inl ⟨.q0r, rfl⟩
          left_inv := fun
            | .inl ⟨u, hu⟩ => by cases u <;> first | rfl | simp [P2Idx.vert] at hu
            | .inr _ => rfl
          right_inv := fun
            | .inl ⟨u, hu⟩ => by cases u <;> first | rfl | simp [PredP1Idx.vert] at hu
            | .inr ⟨x, hx⟩ => by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | simp [cmpAbqVert] at hx }
        (isAcyclic_of_congr
          (fun
            | .inl ⟨u, hu⟩ => by cases u <;> first | rfl | simp [P2Idx.vert] at hu
            | .inr _ => rfl)
          (fun
            | .inl ⟨u, hu⟩ => by cases u <;> first | rfl | simp [P2Idx.vert] at hu
            | .inr _ => rfl)
          (fun
            | .inl ⟨u, hu⟩, .inl ⟨w, hw⟩ => by cases u <;> (try simp [P2Idx.vert] at hu) <;> cases w <;> first | rfl | simp [P2Idx.vert] at hw
            | .inl ⟨u, hu⟩, .inr _ => by cases u <;> first | rfl | simp [P2Idx.vert] at hu
            | .inr _, .inl ⟨u, _⟩ => by cases u <;> rfl
            | .inr _, .inr _ => rfl)
          (h2Cone_v2_acyclic R D H))
    intro a; fin_cases a <;> first | exact hv0 | exact hv1 | exact hv2 | exact hv3

end CmpAbqSlot

end IntegralARC.ProjectiveLine
