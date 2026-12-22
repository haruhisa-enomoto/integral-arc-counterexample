/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredNuCmp
public import IntegralARC.ProjectiveLine.PredIotaData

/-! # Point-`∞` 2-cell coherence data for `rel6̃` and `rel6̃S` (Proposition 3.9, Step 4)

Rebuilds the point-`∞` compatible bundle alongside a fixed `U : PredNuInfData R` (keeping the
point-`0` bundle from `exists_predFullData` unchanged), exposing:
1. `cancelG_dp1`, `cancelG_dp0`: 2-cell coherence of `PNullAt.cancelG` (mirroring `cancelT_dp1/0`).
2. `hInf*` and `vInf_row` helpers (re-exposed from `PredDiv.lean`'s private section), plus
   `hInfKv_factor` relating `hInfKv` to `hInfKc * U.dInf` via `U.mu2, U.mu0`.
3. `PredRel6Data R D I U`: records the `ι|_∞` nullhomotopy `(z1_0, z1_1, z0_0, z0_1)`, the `rel6 2`
   and `rel6 1` `∞`-coherence `PNullAt`s `r6_2`, `r6_1`, and the `rel2|_∞` vs `z * rel2` 2-cell
   comparison `r2_diff` (from `fork3_cancel_PQ_m1`), together with `exists_predAllData`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

section Helpers

variable (R : Type) [CommRing R]

private lemma np0_r6 : ((Int.negOnePow 0 : ℤˣ) : ℤ) = 1 := rfl
private lemma npm1_r6 : ((Int.negOnePow (-1) : ℤˣ) : ℤ) = -1 := rfl

private lemma vd_mul_m3 {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading (-3)) (y : (vAlg R).A) :
    (vAlg R).d (x * y) = (vAlg R).d x * y - x * (vAlg R).d y := by
  rw [vd_mul R hx, show ((-3 : ℤ).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul, ← sub_eq_add_neg]

/-- Coherence 2-cell comparing `p5.h₁` and `(p5.cancelG ...).h₁ * g`. -/
def cancelG_dp1 {sP x₁ x₀ : (vAlg R).A}
    (p5 : PNullAt R 5 sP 0 (x₁ * p1V R (ag R)) (x₀ * p1V R (ag R))) : (vAlg R).A :=
  p5.h₁ * gHomL R + x₁ * gHom2 R

/-- Coherence 2-cell comparing `p5.h₀` and `(p5.cancelG ...).h₀ * g`. -/
def cancelG_dp0 {sP x₁ x₀ : (vAlg R).A}
    (p5 : PNullAt R 5 sP 0 (x₁ * p1V R (ag R)) (x₀ * p1V R (ag R))) : (vAlg R).A :=
  -(p5.h₀ * gHomL R) + x₀ * gHom2 R

lemma cancelG_dp1_spec {sP x₁ x₀ : (vAlg R).A} (hx₁ : VSpec R 1 4 0 x₁)
    (p5 : PNullAt R 5 sP 0 (x₁ * p1V R (ag R)) (x₀ * p1V R (ag R))) :
    VSpec R 1 5 (-2) (cancelG_dp1 R p5) :=
  (p5.h₁_spec.mul (gHomL_spec R)).add ((hx₁.mul (gHom2_spec R)).cast_deg (by ring))

lemma cancelG_dp0_spec {sP x₁ x₀ : (vAlg R).A} (hx₀ : VSpec R 0 4 (-1) x₀)
    (p5 : PNullAt R 5 sP 0 (x₁ * p1V R (ag R)) (x₀ * p1V R (ag R))) :
    VSpec R 0 5 (-3) (cancelG_dp0 R p5) :=
  (p5.h₀_spec.mul (gHomL_spec R)).neg.add ((hx₀.mul (gHom2_spec R)).cast_deg (by ring))

lemma cancelG_dp1_d {sP x₁ x₀ : (vAlg R).A}
    (hx₁ : VSpec R 1 4 0 x₁) (hx₀ : VSpec R 0 4 (-1) x₀)
    (hdx₁ : (vAlg R).d x₁ = 0) (hdx₀ : (vAlg R).d x₀ = sP * x₁)
    (p5 : PNullAt R 5 sP 0 (x₁ * p1V R (ag R)) (x₀ * p1V R (ag R))) :
    (vAlg R).d (cancelG_dp1 R p5) =
      p5.h₁ - (p5.cancelG hx₁ hx₀ hdx₁ hdx₀).h₁ * p1V R (ag R) := by
  dsimp only [cancelG_dp1, PNullAt.cancelG, PNullAt.cancelRight]
  rw [np0_r6, one_zsmul, vd_add, vd_mul_m1 R p5.h₁_spec.mem, p5.dh₁, tInv_mul_g,
    vd_mul0_cl R hx₁.mem hdx₁, gHom2_d]
  simp only [mul_sub, sub_mul, p5.h₁_spec.right, mul_assoc]; abel

lemma cancelG_dp0_d {sP x₁ x₀ : (vAlg R).A}
    (hx₁ : VSpec R 1 4 0 x₁) (hx₀ : VSpec R 0 4 (-1) x₀)
    (hdx₁ : (vAlg R).d x₁ = 0) (hdx₀ : (vAlg R).d x₀ = sP * x₁)
    (p5 : PNullAt R 5 sP 0 (x₁ * p1V R (ag R)) (x₀ * p1V R (ag R))) :
    (vAlg R).d (cancelG_dp0 R p5) =
      p5.h₀ - (p5.cancelG hx₁ hx₀ hdx₁ hdx₀).h₀ * p1V R (ag R) + sP * cancelG_dp1 R p5 := by
  dsimp only [cancelG_dp0, cancelG_dp1, PNullAt.cancelG, PNullAt.cancelRight]
  rw [np0_r6, one_zsmul, vd_add, vd_neg, vd_mul_m2 R p5.h₀_spec.mem, p5.dh₀, tInv_mul_g,
    vd_mul_m1 R hx₀.mem, hdx₀, gHom2_d]
  simp only [mul_sub, sub_mul, mul_add, add_mul, p5.h₀_spec.right, mul_assoc]; abel

/-- Two-step `mkFork3` witness at degree `m = -1`, preserving the `Q₁`-fillers `(w₁, w₀)`. -/
structure Fork3M1Witness (sP sQ fQ a₁ a₀ b₁ b₀ c₁ c₀ : (vAlg R).A) : Type where
  u₁ : (vAlg R).A
  u₀ : (vAlg R).A
  v₁ : (vAlg R).A
  v₀ : (vAlg R).A
  w₁ : (vAlg R).A
  w₀ : (vAlg R).A
  u₁_spec : VSpec R 1 5 (-2) u₁
  u₀_spec : VSpec R 0 5 (-3) u₀
  v₁_spec : VSpec R 1 6 (-2) v₁
  v₀_spec : VSpec R 0 6 (-3) v₀
  w₁_spec : VSpec R 1 7 (-3) w₁
  w₀_spec : VSpec R 0 7 (-4) w₀
  du₁ : (vAlg R).d u₁ = a₁
  du₀ : (vAlg R).d u₀ = a₀ - sP * u₁
  dv₁ : (vAlg R).d v₁ = b₁
  dv₀ : (vAlg R).d v₀ = b₀ - sP * v₁
  dw₁ : (vAlg R).d w₁ = c₁ - u₁ * fQ - v₁ * sQ
  dw₀ : (vAlg R).d w₀ = c₀ - u₀ * fQ - v₀ * sQ + sP * w₁

theorem fork3_cancel_PQ_m1 {k : Fin 10 ⊕ Fin 2} {fQ sQ : PA R}
    (hk : IsFork3Test R k fQ sQ) {sP a₁ a₀ : (vAlg R).A} (hsP : VClosed0 R 0 1 sP)
    (ha₁ : VSpec R 1 5 (-1) a₁) (ha₀ : VSpec R 0 5 (-2) a₀)
    (hda₁ : (vAlg R).d a₁ = 0) (hda₀ : (vAlg R).d a₀ = sP * a₁)
    (h : PQNullAt R sP (p1V R sQ) (-1) (a₁ * p1V R fQ) (a₀ * p1V R fQ)) :
    Nonempty (Fork3M1Witness R sP (p1V R sQ) (p1V R fQ) a₁ a₀ h.b₁ h.b₀ h.c₁ h.c₀) := by
  obtain ⟨u₁, v₁, w₁, hu₁, hv₁, hw₁, hdu₁, hdv₁, hc₁⟩ :=
    fork3_cancel_row hk ha₁ h.b₁_spec h.c₁_spec hda₁ h.db₁ h.dc₁
  obtain ⟨u₀, v₀, w₀, hu₀, hv₀, hw₀, hdu₀, hdv₀, hc₀⟩ :=
    fork3_cancel_row hk (q := -2)
      (ha₀.sub ((hsP.spec.mul hu₁).cast_deg (by ring)))
      (h.b₀_spec.sub ((hsP.spec.mul hv₁).cast_deg (by ring)))
      ((h.c₀_spec.add ((hsP.spec.mul hw₁).cast_deg (by ring))).cast_deg (by ring))
      (by rw [vd_sub, hda₀, vd_mul0_cl R hsP.spec.mem hsP.closed, hdu₁, sub_self])
      (by rw [vd_sub, h.db₀, vd_mul0_cl R hsP.spec.mem hsP.closed, hdv₁, sub_self])
      (by rw [vd_add, h.dc₀, vd_mul0_cl R hsP.spec.mem hsP.closed,
            show (vAlg R).d w₁ = h.c₁ - u₁ * p1V R fQ - v₁ * p1V R sQ by rw [hc₁]; abel,
            ]; simp only [sub_mul, mul_sub, mul_assoc]; abel)
  exact ⟨⟨u₁, u₀, v₁, v₀, w₁, w₀, hu₁, hu₀, hv₁, hv₀, hw₁, hw₀, hdu₁, hdu₀, hdv₁, hdv₀,
    by rw [hc₁]; abel,
    (fun {M : Type} [AddCommGroup M] {a b c d e : M} (h : a + b = c + d + e) ↦
      (by have h' := eq_sub_of_add_eq' h.symm; rw [h']; abel : e = a - c - d + b)) hc₀⟩⟩

private def p1InfH20' : (vAlg R).A := hVCast R (.inl 2) (s := 3) rfl 2 0
private def p1InfH21' : (vAlg R).A := hVCast R (.inl 2) (s := 3) rfl 2 1
private def p1InfH22' : (vAlg R).A := hVCast R (.inl 2) (s := 3) rfl 2 2

private lemma p1InfH20'_spec : VSpec R 4 0 1 (p1InfH20' R) :=
  hV_spec R (.inl 2) (Fin.cast rfl (2 : Fin 3)) (Fin.cast rfl (0 : Fin 3))
private lemma p1InfH21'_spec : VSpec R 4 1 0 (p1InfH21' R) :=
  hV_spec R (.inl 2) (Fin.cast rfl (2 : Fin 3)) (Fin.cast rfl (1 : Fin 3))
private lemma p1InfH22'_spec : VSpec R 4 4 (-1) (p1InfH22' R) :=
  hV_spec R (.inl 2) (Fin.cast rfl (2 : Fin 3)) (Fin.cast rfl (2 : Fin 3))

private lemma hV_d_p1Inf' (a b : Fin 3) :
    (vAlg R).d (hVCast R (.inl 2) (s := 3) rfl a b) =
      (if a = b then (((![1, 0, -1] : Fin 3 → ℤ) a).negOnePow : ℤ) • eV R ((![0, 1, 4] : Fin 3 → Fin 8) a) else 0) -
      (((![1, 0, -1] : Fin 3 → ℤ) a).negOnePow : ℤ) •
        ∑ c : Fin 3, (match a.1, c.1 with | 0, 1 => p1V R (xP R) | 1, 2 => p1V R (pb1 R) | 0, 2 => p1V R (spb2 R) | _, _ => 0) *
          hVCast R (.inl 2) (s := 3) rfl c b -
      (((![1, 0, -1] : Fin 3 → ℤ) a).negOnePow : ℤ) •
        ∑ c : Fin 3, hVCast R (.inl 2) (s := 3) rfl a c *
          (match c.1, b.1 with | 0, 1 => p1V R (xP R) | 1, 2 => p1V R (pb1 R) | 0, 2 => p1V R (spb2 R) | _, _ => 0) :=
  hV_d_cast R (.inl 2) rfl ![0, 1, 4] ![1, 0, -1] _
    (isCone3_p1Inf R).v (isCone3_p1Inf R).deg (isCone3_p1Inf R).δ a b

private lemma p1InfH20'_d : (vAlg R).d (p1InfH20' R) = 0 := by
  unfold p1InfH20'; rw [hV_d_p1Inf', Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    reduceCtorEq, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, smul_zero, sub_self]

private lemma p1InfH21'_d : (vAlg R).d (p1InfH21' R) = p1InfH20' R * p1V R (xP R) := by
  unfold p1InfH21' p1InfH20'; rw [hV_d_p1Inf', Fin.sum_univ_three, Fin.sum_univ_three]
  change 0 - ((-1 : ℤ).negOnePow : ℤ) • (0 * hVCast R (.inl 2) (s := 3) rfl 0 1 +
      0 * hVCast R (.inl 2) (s := 3) rfl 1 1 + 0 * hVCast R (.inl 2) (s := 3) rfl 2 1) -
    ((-1 : ℤ).negOnePow : ℤ) • (hVCast R (.inl 2) (s := 3) rfl 2 0 * p1V R (xP R) +
      hVCast R (.inl 2) (s := 3) rfl 2 1 * 0 + hVCast R (.inl 2) (s := 3) rfl 2 2 * 0) = _
  simp only [zero_mul, mul_zero, add_zero, smul_zero, sub_zero, zero_sub, npm1_r6, neg_one_zsmul, neg_neg]

private lemma p1InfH22'_d :
    (vAlg R).d (p1InfH22' R) =
      p1InfH20' R * p1V R (spb2 R) + p1InfH21' R * p1V R (pb1 R) - eV R 4 := by
  unfold p1InfH22' p1InfH21' p1InfH20'; rw [hV_d_p1Inf', Fin.sum_univ_three, Fin.sum_univ_three]
  change ((-1 : ℤ).negOnePow : ℤ) • eV R 4 -
    ((-1 : ℤ).negOnePow : ℤ) • (0 * hVCast R (.inl 2) (s := 3) rfl 0 2 +
      0 * hVCast R (.inl 2) (s := 3) rfl 1 2 + 0 * hVCast R (.inl 2) (s := 3) rfl 2 2) -
    ((-1 : ℤ).negOnePow : ℤ) • (hVCast R (.inl 2) (s := 3) rfl 2 0 * p1V R (spb2 R) +
      hVCast R (.inl 2) (s := 3) rfl 2 1 * p1V R (pb1 R) + hVCast R (.inl 2) (s := 3) rfl 2 2 * 0) = _
  simp only [zero_mul, mul_zero, add_zero, smul_zero, sub_zero, npm1_r6, neg_one_zsmul, sub_neg_eq_add]; abel

private def hInfJ2' : (vAlg R).A := p1InfH20' R * p1V R (yP R * ah1 R)
private def hInfJ3' : (vAlg R).A := p1InfH21' R * p1V R (ah1 R * yR R) - p1InfH20' R * p1V R (ah0 R)
private def hInfKb' : (vAlg R).A := p1InfH22' R - p1InfH21' R * p1V R (ah1 R * abR R 2)
private def hInfKc' : (vAlg R).A :=
  p1InfH21' R * p1V R (ar1 R 2 - ah1 R * acR R 3) + p1InfH20' R * p1V R (pA R (.rel1S 3) rfl)
private def hInfKv' : (vAlg R).A :=
  p1InfH21' R * p1V R (ar3 R 1 - ah1 R * avR R 2) + p1InfH20' R * p1V R (pA R (.rel3S 2) rfl)

private lemma hInfJ2'_spec : VSpec R 4 2 1 (hInfJ2' R) :=
  (p1InfH20'_spec R).mul (VSpec.ofC0 ((c0_yP R).mul (c0_h1 R)))
private lemma hInfJ3'_spec : VSpec R 4 3 0 (hInfJ3' R) :=
  ((p1InfH21'_spec R).mul (VSpec.ofC0 ((c0_h1 R).mul (c0_yR R)))).sub
    ((p1InfH20'_spec R).mul (VSpec.ofHS (HasSpec.ofLabel R .h0 rfl)) |>.cast_deg (by ring))
private lemma hInfKb'_spec : VSpec R 4 4 (-1) (hInfKb' R) :=
  (p1InfH22'_spec R).sub ((p1InfH21'_spec R).mul (VSpec.ofHS ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))))
private lemma hInfKc'_spec : VSpec R 4 4 (-1) (hInfKc' R) :=
  ((p1InfH21'_spec R).mul (VSpec.ofHS ((HasSpec.ofLabel R (.rel1 2) rfl).sub ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 3) rfl))))).add
    ((p1InfH20'_spec R).mul (VSpec.ofHS (HasSpec.ofLabel R (.rel1S 3) rfl)) |>.cast_deg (by ring))
private lemma hInfKv'_spec : VSpec R 4 4 (-1) (hInfKv' R) :=
  ((p1InfH21'_spec R).mul (VSpec.ofHS ((HasSpec.ofLabel R (.rel3 1) rfl).sub ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 2 2) rfl))))).add
    ((p1InfH20'_spec R).mul (VSpec.ofHS (HasSpec.ofLabel R (.rel3S 2) rfl)) |>.cast_deg (by ring))

private lemma hInfJ2'_d : (vAlg R).d (hInfJ2' R) = 0 := by
  unfold hInfJ2'
  rw [vd_mul_rcl R (p1InfH20'_spec R).mem (VClosed0.ofC0 ((c0_yP R).mul (c0_h1 R))).closed, p1InfH20'_d, zero_mul]

private lemma hInfJ3'_d : (vAlg R).d (hInfJ3' R) = hInfJ2' R * p1V R (xR R) := by
  unfold hInfJ3' hInfJ2'
  rw [vd_sub, vd_mul_rcl R (p1InfH21'_spec R).mem (VClosed0.ofC0 ((c0_h1 R).mul (c0_yR R))).closed,
    p1InfH21'_d, vd_mul_p1 R (p1InfH20'_spec R).mem, p1InfH20'_d, zero_mul, zero_sub, sub_neg_eq_add,
    p1V_d, dp_pA]
  simp only [p1LabelBoundary, p1V_sub, p1V_mul, mul_sub, mul_assoc]; abel

private lemma hInfKb'_d :
    (vAlg R).d (hInfKb' R) = hInfJ2' R * p1V R (abR R 3) + hInfJ3' R * p1V R (ab R 2) - eV R 4 := by
  unfold hInfKb' hInfJ2' hInfJ3'
  rw [vd_sub, p1InfH22'_d, vd_mul0 R (p1InfH21'_spec R).mem, p1InfH21'_d,
    p1V_d, dp_c0_m R (c0_h1 R), dp_pA]
  simp only [p1LabelBoundary, spb2, pb1, p1V_add, p1V_sub, p1V_neg, p1V_mul,
    mul_add, mul_sub, mul_neg, sub_mul, mul_assoc]; abel

private lemma hInfKc'_d :
    (vAlg R).d (hInfKc' R) = hInfJ2' R * p1V R (acR R 4) + hInfJ3' R * p1V R (ac R 3) := by
  unfold hInfKc' hInfJ2' hInfJ3'
  rw [vd_add, vd_mul0 R (p1InfH21'_spec R).mem, p1InfH21'_d, p1V_d, map_sub, dp_pA,
    dp_c0_m R (c0_h1 R), dp_pA, vd_mul_p1 R (p1InfH20'_spec R).mem, p1InfH20'_d,
    zero_mul, zero_sub, p1V_d, dp_pA]
  simp only [p1LabelBoundary, p1V_add, p1V_sub, p1V_neg, p1V_mul,
    mul_add, mul_sub, mul_neg, sub_mul, mul_assoc]; abel

private lemma hInfKv'_d :
    (vAlg R).d (hInfKv' R) = hInfJ2' R * p1V R (avR R 3) + hInfJ3' R * p1V R (av R 2) := by
  unfold hInfKv' hInfJ2' hInfJ3'
  rw [vd_add, vd_mul0 R (p1InfH21'_spec R).mem, p1InfH21'_d, p1V_d, map_sub, dp_pA,
    dp_c0_m R (c0_h1 R), dp_pA, vd_mul_p1 R (p1InfH20'_spec R).mem, p1InfH20'_d,
    zero_mul, zero_sub, p1V_d, dp_pA]
  simp only [p1LabelBoundary, p1V_add, p1V_sub, p1V_neg, p1V_mul,
    mul_add, mul_sub, mul_neg, sub_mul, mul_assoc]; abel

private def hInfMu (U : PredNuInfData R) : (vAlg R).A :=
  p1InfH21' R * U.mu2 - p1InfH20' R * U.mu0

private lemma hInfMu_spec (U : PredNuInfData R) : VSpec R 4 4 (-2) (hInfMu R U) :=
  ((p1InfH21'_spec R).mul U.mu2_spec |>.cast_deg (by ring)).sub
    ((p1InfH20'_spec R).mul U.mu0_spec |>.cast_deg (by ring))

private lemma hInfMu_d (U : PredNuInfData R) :
    (vAlg R).d (hInfMu R U) =
      hInfKv' R - hInfKc' R * U.dInf - hInfJ3' R * U.lam3 + hInfJ2' R * U.lam2 := by
  unfold hInfMu hInfKv' hInfKc' hInfJ3' hInfJ2'
  rw [vd_sub, vd_mul0 R (p1InfH21'_spec R).mem, p1InfH21'_d, U.d_mu2,
    vd_mul_p1 R (p1InfH20'_spec R).mem, p1InfH20'_d, zero_mul, zero_sub, sub_neg_eq_add, U.d_mu0]
  simp only [tri1Beta, tri1Gamma, mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel

private abbrev vInfF' : PA R := uInfF R + ac R 3 * at_ R * aq1 R 2 * yQ R
private abbrev vInfH' : PA R := uInfH R + acR R 4 * at_ R * aq1 R 2 * yQ R

private def vInfDel' (j i : Fin 5) : (vAlg R).A :=
  match j.1, i.1 with
  | 0, 1 => p1V R (xR R)
  | 1, 2 => p1V R (ab R 2 * at_ R)
  | 0, 2 => p1V R (abR R 3 * at_ R)
  | 1, 4 => p1V R (vInfF' R)
  | 0, 4 => p1V R (vInfH' R)
  | 3, 4 => p1V R (xQ R)
  | _, _ => 0

private theorem vInf_row' {l : Fin 8} (q : ℤ) (x : Fin 5 → (vAlg R).A)
    (hx : ∀ a, VSpec R l ((![2, 3, 5, 6, 7] : Fin 5 → Fin 8) a) (q + (![1, 0, -1, 0, -1] : Fin 5 → ℤ) a) (x a))
    (h0 : (vAlg R).d (x 0) = 0)
    (h1 : (vAlg R).d (x 1) = (q.negOnePow : ℤ) • (x 0 * p1V R (xR R)))
    (h2 : (vAlg R).d (x 2) = (q.negOnePow : ℤ) • (x 0 * p1V R (abR R 3 * at_ R) + x 1 * p1V R (ab R 2 * at_ R)))
    (h3 : (vAlg R).d (x 3) = 0)
    (h4 : (vAlg R).d (x 4) = (q.negOnePow : ℤ) • (x 0 * p1V R (vInfH' R) + x 1 * p1V R (vInfF' R) + x 3 * p1V R (xQ R))) :
    ∃ y : Fin 5 → (vAlg R).A,
      (∀ b, VSpec R l ((![2, 3, 5, 6, 7] : Fin 5 → Fin 8) b) (q - 1 + (![1, 0, -1, 0, -1] : Fin 5 → ℤ) b) (y b)) ∧
      x 0 = (q.negOnePow : ℤ) • (vAlg R).d (y 0) ∧
      x 1 = y 0 * p1V R (xR R) + (q.negOnePow : ℤ) • (vAlg R).d (y 1) ∧
      x 2 = y 0 * p1V R (abR R 3 * at_ R) + y 1 * p1V R (ab R 2 * at_ R) + (q.negOnePow : ℤ) • (vAlg R).d (y 2) ∧
      x 3 = (q.negOnePow : ℤ) • (vAlg R).d (y 3) ∧
      x 4 = y 0 * p1V R (vInfH' R) + y 1 * p1V R (vInfF' R) + y 3 * p1V R (xQ R) + (q.negOnePow : ℤ) • (vAlg R).d (y 4) := by
  obtain ⟨y, hy, hdy⟩ := p1V_row_contract R (.inr 0) (s := 5) rfl ![2, 3, 5, 6, 7] ![1, 0, -1, 0, -1]
    (vInfDel' R)
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R)
    (l := l) (q := q) x hx
    (fun c ↦ by
      fin_cases c <;> rw [Fin.sum_univ_five] <;> dsimp [vInfDel', Fin.isValue] <;>
        simp only [mul_zero, add_zero, zero_add, smul_zero, h0, h1, h2, h3, h4])
  refine ⟨y, hy, ?_, ?_, ?_, ?_, ?_⟩
  · have := hdy 0; rw [Fin.sum_univ_five] at this; dsimp [vInfDel', Fin.isValue] at this; simpa only [mul_zero, add_zero, zero_add] using this
  · have := hdy 1; rw [Fin.sum_univ_five] at this; dsimp [vInfDel', Fin.isValue] at this; simpa only [mul_zero, add_zero, zero_add] using this
  · have := hdy 2; rw [Fin.sum_univ_five] at this; dsimp [vInfDel', Fin.isValue] at this; simpa only [mul_zero, add_zero, zero_add] using this
  · have := hdy 3; rw [Fin.sum_univ_five] at this; dsimp [vInfDel', Fin.isValue] at this; simpa only [mul_zero, add_zero, zero_add] using this
  · have := hdy 4; rw [Fin.sum_univ_five] at this; dsimp [vInfDel', Fin.isValue] at this; simpa only [mul_zero, add_zero, zero_add] using this

private lemma hInf_vInf'_d :
    (vAlg R).d ((hInfKc' R + hInfKv' R) * p1V R (at_ R * aq0 R 2 * yQ R) -
      hInfKc' R * p1V R (at_ R * aV R 3 * yQ R) +
      hInfKc' R * p1V R (at_ R * aq1 R 2 * yQ R)) =
    hInfJ2' R * p1V R (vInfH' R) + hInfJ3' R * p1V R (vInfF' R) := by
  have hq0 := VClosed0.ofC0 (((c0_t (withPin := true) R).mul (c0_aq0 R 2)).mul (c0_yQ R))
  have hV := VClosed0.ofC0 (((c0_t (withPin := true) R).mul (c0_aV R 3)).mul (c0_yQ R))
  have hq1 := VClosed0.ofC0 (((c0_t (withPin := true) R).mul (c0_aq1 R 2)).mul (c0_yQ R))
  rw [vd_add, vd_sub,
    vd_mul_rcl R ((hInfKc'_spec R).add (hInfKv'_spec R)).mem hq0.closed,
    vd_mul_rcl R (hInfKc'_spec R).mem hV.closed,
    vd_mul_rcl R (hInfKc'_spec R).mem hq1.closed,
    vd_add, hInfKc'_d, hInfKv'_d]
  simp only [vInfH', vInfF', uInfH, uInfF, p1V_add, p1V_sub, p1V_mul,
    mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel

/-! ## Section 2: Path-algebra `rel2` decomposition for `iotaDiff00` / `r2_diff` -/

/-- `R₀ → Q₀` degree-`-1` chain representing `rel2|_∞` (`d rel2R2 = xR * rel2R3`). -/
def rel2R2 : PA R :=
  yR R * ar2 R -
    aaR R 0 * at_ R * aq0 R 0 + aaR R 1 * at_ R * aq0 R 1 + aaR R 2 * at_ R * aq0 R 2 -
    abR R 0 * at_ R * aq1 R 0 + abR R 1 * at_ R * aq1 R 1 + abR R 2 * at_ R * aq1 R 2 +
    acR R 0 * at_ R * aV R 0 - acR R 1 * at_ R * aV R 1 - acR R 2 * at_ R * aV R 2 -
    acR R 3 * at_ R * aV R 3

/-- `R₁ → Q₀` degree-`0` closed chain (`aiota1 * rel2R3 = rel2I_D1`). -/
def rel2R3 : PA R :=
  aa R 0 * at_ R * aq0 R 1 + aa R 1 * at_ R * aq0 R 2 +
    ab R 0 * at_ R * aq1 R 1 + ab R 1 * at_ R * aq1 R 2 -
    ac R 0 * at_ R * aV R 1 - ac R 1 * at_ R * aV R 2 - ac R 2 * at_ R * aV R 3

/-- `R₁ → Q₁` degree-`-1` chain (`aiota1 * rel2C3 = (rel2Inf_pq R).1.c₁`). -/
def rel2C3 : PA R :=
  ar2 R * yQ R -
    aa R 0 * at_ R * aq0R R 0 - aa R 1 * at_ R * aq0R R 1 -
    ab R 0 * at_ R * aq1R R 0 - ab R 1 * at_ R * aq1R R 1 +
    ac R 0 * at_ R * aVR R 0 + ac R 1 * at_ R * aVR R 1 + ac R 2 * at_ R * aVR R 2

lemma c0_rel2R3 : Closed0 (withPin := true) R 3 6 (rel2R3 R) := by
  have ht := c0_t (withPin := true) R
  exact ((((((c0_aa R 0).mul ht |>.mul (c0_aq0 R 1)).add ((c0_aa R 1).mul ht |>.mul (c0_aq0 R 2))).add
    ((c0_ab R 0).mul ht |>.mul (c0_aq1 R 1))).add ((c0_ab R 1).mul ht |>.mul (c0_aq1 R 2))).sub
    ((c0_ac R 0).mul ht |>.mul (c0_aV R 1))).sub ((c0_ac R 1).mul ht |>.mul (c0_aV R 2)) |>.sub
    ((c0_ac R 2).mul ht |>.mul (c0_aV R 3))

lemma hs_rel2R2 : HasSpec (withPin := true) R 2 6 (-1) (rel2R2 R) := by
  have ht := (c0_t (withPin := true) R).spec
  exact (((((((((((c0_yR R).spec.mul (HasSpec.ofLabel R .rel2 rfl)).sub
    ((HasSpec.ofLabel R (.abvR 0 0) rfl).mul ht |>.mul (c0_aq0 R 0).spec)).add
    ((HasSpec.ofLabel R (.abvR 0 1) rfl).mul ht |>.mul (c0_aq0 R 1).spec)).add
    ((HasSpec.ofLabel R (.abvR 0 2) rfl).mul ht |>.mul (c0_aq0 R 2).spec)).sub
    ((HasSpec.ofLabel R (.abvR 1 0) rfl).mul ht |>.mul (c0_aq1 R 0).spec)).add
    ((HasSpec.ofLabel R (.abvR 1 1) rfl).mul ht |>.mul (c0_aq1 R 1).spec)).add
    ((HasSpec.ofLabel R (.abvR 1 2) rfl).mul ht |>.mul (c0_aq1 R 2).spec)).add
    ((HasSpec.ofLabel R (.cR 0) rfl).mul ht |>.mul (c0_aV R 0).spec)).sub
    ((HasSpec.ofLabel R (.cR 1) rfl).mul ht |>.mul (c0_aV R 1).spec)).sub
    ((HasSpec.ofLabel R (.cR 2) rfl).mul ht |>.mul (c0_aV R 2).spec)).sub
    ((HasSpec.ofLabel R (.cR 3) rfl).mul ht |>.mul (c0_aV R 3).spec)

lemma hs_rel2C3 : HasSpec (withPin := true) R 3 7 (-1) (rel2C3 R) := by
  have ht := (c0_t (withPin := true) R).spec
  exact (((((((HasSpec.ofLabel R .rel2 rfl).mul (c0_yQ R).spec).sub
    (((c0_aa R 0).spec.mul ht).mul (HasSpec.ofLabel R (.qR 0 0) rfl))).sub
    (((c0_aa R 1).spec.mul ht).mul (HasSpec.ofLabel R (.qR 0 1) rfl))).sub
    (((c0_ab R 0).spec.mul ht).mul (HasSpec.ofLabel R (.qR 1 0) rfl))).sub
    (((c0_ab R 1).spec.mul ht).mul (HasSpec.ofLabel R (.qR 1 1) rfl))).add
    (((c0_ac R 0).spec.mul ht).mul (HasSpec.ofLabel R (.vzR 0 0) rfl))).add
    (((c0_ac R 1).spec.mul ht).mul (HasSpec.ofLabel R (.vzR 0 1) rfl)) |>.add
    (((c0_ac R 2).spec.mul ht).mul (HasSpec.ofLabel R (.vzR 0 2) rfl))

lemma d_rel2R2 : dP1 (withPin := true) R (rel2R2 R) = xR R * rel2R3 R := by
  have ht := c0_t (withPin := true) R
  have hterm : ∀ {a b : PA R}, HasSpec R 2 4 (-1) a → Closed0 R 5 6 b →
      dP1 (withPin := true) R (a * (at_ R * b)) = dP1 R a * at_ R * b := fun {a b} ha hb ↦ by
    rw [← mul_assoc, dp_m_c0 R (ha.mul ht.spec) hb.closed, dp_m_c0 R ha ht.closed]
  unfold rel2R2 rel2R3
  simp only [map_add, map_sub, dp_c0_m R (c0_yR R),
    hterm (HasSpec.ofLabel R (.abvR _ _) rfl) (c0_aq0 R _),
    hterm (HasSpec.ofLabel R (.abvR _ _) rfl) (c0_aq1 R _),
    hterm (HasSpec.ofLabel R (.cR _) rfl) (c0_aV R _),
    dp_pA, p1LabelBoundary, dot3, dot4, mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel

lemma d_rel2C3 :
    dP1 (withPin := true) R (rel2C3 R) =
      rel2R3 R * xQ R + (aa R 2 * at_ R * aq0 R 2 + ab R 2 * at_ R * aq1 R 2 - ac R 3 * at_ R * aV R 3) * yQ R := by
  have ht := c0_t (withPin := true) R
  have hterm : ∀ {a b : PA R}, Closed0 R 3 4 a →
      dP1 (withPin := true) R (a * (at_ R * b)) = a * (at_ R * dP1 R b) := fun {a b} ha ↦ by
    rw [dp_c0_m R ha, dp_c0_m R ht]
  unfold rel2C3 rel2R3
  simp only [map_add, map_sub, dp_m_c0 R (HasSpec.ofLabel R .rel2 rfl) (c0_yQ R).closed,
    hterm (c0_aa R _), hterm (c0_ab R _), hterm (c0_ac R _),
    dp_pA, p1LabelBoundary, dot3, dot4, mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel

lemma d_rel2S_decomp :
    dP1 (withPin := true) R (pA R .rel2S rfl) =
      rel2R2 R * xQ R - xR R * rel2C3 R +
        (aaR R 3 * at_ R * aq0 R 2 + abR R 3 * at_ R * aq1 R 2 - acR R 4 * at_ R * aV R 3) * yQ R := by
  rw [dp_pA]
  simp only [p1LabelBoundary, tele3, tele4, rel2R2, rel2C3, mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel

lemma aiota1_mul_rel2R3 : aiota1 (withPin := true) R * rel2R3 R = rel2I_D1 R := by
  simp only [rel2R3, rel2I_D1, mul_add, mul_sub, mul_assoc]

lemma aiota1_mul_rel2C3 : p1V R (aiota1 R * rel2C3 R) = (rel2Inf_pq R).1.c₁ := by
  change p1V R (aiota1 R * rel2C3 R) = p1V R _; congr 1
  simp only [rel2C3, mul_add, mul_sub, mul_assoc]

lemma rel2I_D0_decomp :
    rel2I_D0 R =
      dP1 R (aiotaR0 R * ar2 R) + aiota01 R * rel2R2 R - aiotaRX R * rel2R3 R := by
  have h : dP1 R (aiotaR0 R * ar2 R) = dP1 R (aiotaR0 R) * ar2 R +
      ((-1 : ℤ).negOnePow : ℤ) • (aiotaR0 R * dP1 R (ar2 R)) :=
    dP1_mul (withPin := true) R (HasSpec.ofLabel R .iotaR0 rfl).deg
  rw [h, npm1_r6, neg_one_zsmul, dp_pA, dp_pA]
  simp only [rel2I_D0, rel2R2, rel2R3, blk0, blkS, p1LabelBoundary, dot3, dot4,
    mul_add, mul_sub, mul_neg, add_mul, sub_mul, neg_mul, mul_assoc]; abel

lemma rel2Inf_c0_decomp :
    (rel2Inf_pq R).1.c₀ =
      p1V R (aiota01 R * pA R .rel2S rfl + aiotaRX R * rel2C3 R + aiotaR0 R * ar2 R * xQ R) := by
  change p1V R _ = p1V R _; congr 1
  simp only [rel2C3, mul_add, mul_sub, mul_assoc]; abel

end Helpers

/-! ## Section 3: `PredRel6Data` and `exists_predAllData` -/

section Rel6Data

variable (R : Type) [CommRing R]

/-- `rel6 2` point-`∞` coherence target (`l = 1`, deg `-1`). -/
def rel6Inf2_B1 (D : PredData R) (U : PredNuInfData R) : (vAlg R).A :=
  p1V R (ar6 R 2) - D.inf.wFirst.h₁ * p1V R (at_ R) + D.inf.p0.h₁ * p1V R (ag R) +
    ((hc3Null R D.inf.p0).h₁ * U.dInf + p1V R (aiota1 R) * U.lam3) * p1V R (at_ R)

/-- `rel6 2` point-`∞` coherence target (`l = 0`, deg `-2`, `d B0 = xP * B1`). -/
def rel6Inf2_B0 (D : PredData R) (U : PredNuInfData R) : (vAlg R).A :=
  p1V R (pA R (.rel6S 3) rfl) + D.inf.wFirst.h₀ * p1V R (at_ R) - D.inf.p0.h₀ * p1V R (ag R) -
    ((hc3Null R D.inf.p0).h₀ * U.dInf + p1V R (aiota01 R) * U.lam2 + p1V R (aiotaRX R) * U.lam3) * p1V R (at_ R)

/-- `v1i` nullhomotopy (`l = 1`, deg `-1`) from `PredDiv.lean`. -/
def hv1Inf_h1 (U : PredNuInfData R) (z1_0 z1_1 : (vAlg R).A) : (vAlg R).A :=
  (hc2Null R).h₁ * U.dInf - z1_1 * (p1V R (ac R 2) * U.dInf) - z1_0 * (p1V R (acR R 3) * U.dInf) +
    z1_0 * (p1V R (yR R) * U.lam3) + z1_0 * p1V R (avR R 2) + z1_1 * p1V R (av R 1)

/-- `v1i` nullhomotopy (`l = 0`, deg `-2`) from `PredDiv.lean`. -/
def hv1Inf_h0 (U : PredNuInfData R) (z0_0 z0_1 : (vAlg R).A) : (vAlg R).A :=
  (hc2Null R).h₀ * U.dInf + z0_1 * (p1V R (ac R 2) * U.dInf) + z0_0 * (p1V R (acR R 3) * U.dInf) -
    (z0_0 * p1V R (yR R) - p1V R (aiotaR0 R)) * U.lam3 + p1V R (aiota00 R) * U.lam2 -
    z0_1 * p1V R (av R 1) - z0_0 * p1V R (avR R 2)

/-- `rel6 1` point-`∞` coherence target (`l = 1`, deg `-1`). -/
def rel6Inf1_B1 (D : PredData R) (U : PredNuInfData R) (z1_0 z1_1 : (vAlg R).A) : (vAlg R).A :=
  p1V R (ar6 R 1) - D.inf.wSecond.h₁ * p1V R (at_ R) + hv1Inf_h1 R U z1_0 z1_1 * p1V R (at_ R) -
    D.inf.m.h₁ * p1V R (ag R)

/-- `rel6 1` point-`∞` coherence target (`l = 0`, deg `-2`, `d B0 = xP * B1`). -/
def rel6Inf1_B0 (D : PredData R) (U : PredNuInfData R) (z0_0 z0_1 : (vAlg R).A) : (vAlg R).A :=
  p1V R (pA R (.rel6S 2) rfl) + D.inf.wSecond.h₀ * p1V R (at_ R) - hv1Inf_h0 R U z0_0 z0_1 * p1V R (at_ R) +
    D.inf.m.h₀ * p1V R (ag R)

/-- Extra point-`∞` 2-cell coherence data required for `rel6̃` and `rel6̃S`. -/
structure PredRel6Data (D : PredData R) (I : PredIotaData R D) (U : PredNuInfData R) : Type where
  z1_0 : (vAlg R).A
  z1_1 : (vAlg R).A
  z0_0 : (vAlg R).A
  z0_1 : (vAlg R).A
  z1_0_spec : VSpec R 1 2 0 z1_0
  z1_1_spec : VSpec R 1 3 (-1) z1_1
  z0_0_spec : VSpec R 0 2 (-1) z0_0
  z0_1_spec : VSpec R 0 3 (-2) z0_1
  dz1_0 : (vAlg R).d z1_0 = 0
  dz1_1 : (vAlg R).d z1_1 = p1V R (aiota1 R) - z1_0 * p1V R (xR R)
  dz0_0 : (vAlg R).d z0_0 = p1V R (xP R) * z1_0 - p1V R (aiota01 R)
  dz0_1 : (vAlg R).d z0_1 = p1V R (xP R) * z1_1 + z0_0 * p1V R (xR R) + p1V R (aiotaRX R)
  /-- `r6_2`: kills `ar6 2 - wFirst.h₁ * t + p0.h₁ * g + ((hc3Null p0).h₁ * D + iota1 * lam3) * t`. -/
  r6_2 : PNullAt R 5 (p1V R (xP R)) (-1) (rel6Inf2_B1 R D U) (rel6Inf2_B0 R D U)
  /-- `r6_1`: kills `ar6 1 - wSecond.h₁ * t + hv1 * t - m.h₁ * g`. -/
  r6_1 : PNullAt R 5 (p1V R (xP R)) (-1) (rel6Inf1_B1 R D U z1_0 z1_1) (rel6Inf1_B0 R D U z0_0 z0_1)
  /-- `b2_diff`: compares `D.inf.u` against `z * b|_∞` (`u ≈ z1_0 * bR 3 + z1_1 * b 2`). -/
  b2_diff : PNullAt R 5 (p1V R (xP R)) (-1)
    ((D.inf.u.h₁ - z1_0 * p1V R (abR R 3) - z1_1 * p1V R (ab R 2)) * p1V R (at_ R))
    (-((D.inf.u.h₀ + z0_0 * p1V R (abR R 3) + z0_1 * p1V R (ab R 2)) * p1V R (at_ R)))
  /-- `c3_diff`: compares `hc3tNull D.inf.p0` against `z * c|_∞`. -/
  c3_diff : PNullAt R 5 (p1V R (xP R)) (-1)
    ((hc3tNull R D.inf.p0).h₁ - (z1_0 * p1V R (acR R 4) + z1_1 * p1V R (ac R 3)) * p1V R (at_ R))
    (-((hc3tNull R D.inf.p0).h₀ + (z0_0 * p1V R (acR R 4) + z0_1 * p1V R (ac R 3)) * p1V R (at_ R)))
  /-- `r2_diff`: compares `I.r2I` against `z * rel2` (`a₁ = (wFirst - z*a)*t`, `b₁ = r2I.k₁ - z*rel2R`). -/
  r2_diff : Fork3M1Witness R (p1V R (xP R)) (p1V R (xQ R)) (p1V R (aq0 R 2 * yQ R))
    ((D.inf.wFirst.h₁ - z1_0 * p1V R (aaR R 3) - z1_1 * p1V R (aa R 2)) * p1V R (at_ R))
    (-((D.inf.wFirst.h₀ + z0_0 * p1V R (aaR R 3) + z0_1 * p1V R (aa R 2)) * p1V R (at_ R)))
    (I.r2I.k₁ - (z1_0 * p1V R (rel2R2 R) + z1_1 * p1V R (rel2R3 R)))
    (-(I.r2I.k₀ - (-z0_0 * p1V R (rel2R2 R) - z0_1 * p1V R (rel2R3 R) + p1V R (aiotaR0 R * ar2 R))))
    (-(I.r2I.w₁ - (-z1_0 * p1V R (pA R .rel2S rfl) + z1_1 * p1V R (rel2C3 R)) +
      b2_diff.h₁ * p1V R (aq1 R 2 * yQ R) - c3_diff.h₁ * p1V R (aV R 3 * yQ R)))
    (I.r2I.w₀ - (-z0_0 * p1V R (pA R .rel2S rfl) + z0_1 * p1V R (rel2C3 R)) -
      b2_diff.h₀ * p1V R (aq1 R 2 * yQ R) + c3_diff.h₀ * p1V R (aV R 3 * yQ R))

private lemma pNull_congr_h₁' {r : Fin 8} {sP x₁ x₀ y₁ y₀ : (vAlg R).A} {m : ℤ}
    (p : PNullAt R r sP m x₁ x₀) (h₁ : x₁ = y₁) (h₀ : x₀ = y₀) : (p.congr h₁ h₀).h₁ = p.h₁ := by
  subst h₁; subst h₀; rfl

private lemma pNull_congr_h₀' {r : Fin 8} {sP x₁ x₀ y₁ y₀ : (vAlg R).A} {m : ℤ}
    (p : PNullAt R r sP m x₁ x₀) (h₁ : x₁ = y₁) (h₀ : x₀ = y₀) : (p.congr h₁ h₀).h₀ = p.h₀ := by
  subst h₁; subst h₀; rfl

set_option maxHeartbeats 3200000 in
/-- Existence of a fully compatible `(D, H, R4, I, R6)` tuple over `vAlg R := p1LocV R true`, for a
given factorization `U` of `ν` at infinity. -/
theorem exists_predAllData_of (U : PredNuInfData R) :
    Nonempty (Σ' D : PredData R,
      PredHData R D × PredRel4Data R D × (Σ' I : PredIotaData R D, PredRel6Data R D I U)) := by
  obtain ⟨⟨D₀, H₀, R4₀, I₀⟩⟩ := exists_predFullData R
  have hxP := VClosed0.ofC0 (c0_xP (withPin := true) R)
  have hxQ := VClosed0.ofC0 (c0_xQ (withPin := true) R)
  have hyQ := VClosed0.ofC0 (c0_yQ (withPin := true) R)
  have ht := VClosed0.ofC0 (c0_t (withPin := true) R)
  have hg := VClosed0.ofC0 (c0_g (withPin := true) R)
  have hpa1 := VClosed0.ofC0 (c0_pa1 (withPin := true) R)
  have hpb1 := VClosed0.ofC0 (c0_pb1 (withPin := true) R)
  have hspa2 := VSpec.ofHS (hs_spa2 (withPin := true) R)
  have hspb2 := VSpec.ofHS (hs_spb2 (withPin := true) R)
  have hd_spa2 : (vAlg R).d (p1V R (spa2 R)) = p1V R (xP R) * p1V R (pa1 R) := by rw [p1V_d, dP1_spa2, p1V_mul]
  have hd_spb2 : (vAlg R).d (p1V R (spb2 R)) = p1V R (xP R) * p1V R (pb1 R) := by rw [p1V_d, dP1_spb2, p1V_mul]
  have hq0_2y := VClosed0.ofC0 ((c0_aq0 (withPin := true) R 2).mul (c0_yQ R))
  have hq1_2y := VClosed0.ofC0 ((c0_aq1 (withPin := true) R 2).mul (c0_yQ R))
  have hV3y := VClosed0.ofC0 ((c0_aV (withPin := true) R 3).mul (c0_yQ R))
  have htq0_2 := VClosed0.ofC0 (((c0_t (withPin := true) R).mul (c0_aq0 R 2)).mul (c0_yQ R))
  have htq1_2 := VClosed0.ofC0 (((c0_t (withPin := true) R).mul (c0_aq1 R 2)).mul (c0_yQ R))
  have htV3 := VClosed0.ofC0 (((c0_t (withPin := true) R).mul (c0_aV R 3)).mul (c0_yQ R))
  have hZ3y := VClosed0.ofC0 ((c0_aZ (withPin := true) R 3).mul (c0_yQ R))
  have ob1 : ∀ {r : Fin 8} {sP sQ a₁ a₀ : (vAlg R).A} (p : PNullAt R r sP 0 a₁ a₀) {f : (vAlg R).A}
      (hf : VClosed0 R r 7 f), (p.ofPNull (sQ := sQ) hf).b₁ = 0 := by intros; rfl
  have ob0 : ∀ {r : Fin 8} {sP sQ a₁ a₀ : (vAlg R).A} (p : PNullAt R r sP 0 a₁ a₀) {f : (vAlg R).A}
      (hf : VClosed0 R r 7 f), (p.ofPNull (sQ := sQ) hf).b₀ = 0 := by intros; rfl
  have oc1 : ∀ {r : Fin 8} {sP sQ a₁ a₀ : (vAlg R).A} (p : PNullAt R r sP 0 a₁ a₀) {f : (vAlg R).A}
      (hf : VClosed0 R r 7 f), (p.ofPNull (sQ := sQ) hf).c₁ = p.h₁ * f := by intros; rfl
  have oc0 : ∀ {r : Fin 8} {sP sQ a₁ a₀ : (vAlg R).A} (p : PNullAt R r sP 0 a₁ a₀) {f : (vAlg R).A}
      (hf : VClosed0 R r 7 f), (p.ofPNull (sQ := sQ) hf).c₀ = p.h₀ * f := by intros; rfl
  -- Step 1: `hupa` (`Wr7I_raw`) from `rel7|_∞ - qp|_∞`.
  have psub_h : ∀ {r : Fin 8} {sP : (vAlg R).A} {m : ℤ} {a₁ a₀ b₁ b₀ : (vAlg R).A}
      (e₁ : a₁ = b₁) (e₀ : a₀ = b₀) (he : PNullAt R r sP m a₁ a₀ = PNullAt R r sP m b₁ b₀)
      (p : PNullAt R r sP m b₁ b₀), (he.mpr p).h₁ = p.h₁ ∧ (he.mpr p).h₀ = p.h₀ := by
    rintro r sP m a₁ a₀ _ _ rfl rfl he p; exact ⟨rfl, rfl⟩
  have psub1 : ∀ {r : Fin 8} {sP : (vAlg R).A} {m : ℤ} {x₁ x₀ y₁ y₀ : (vAlg R).A}
      (hx : PNullAt R r sP m x₁ x₀) (hy : PNullAt R r sP m y₁ y₀), (hx.sub hy).h₁ = hx.h₁ + -hy.h₁ :=
    fun hx hy ↦ (psub_h (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) _ (hx.add hy.neg)).1
  have psub0 : ∀ {r : Fin 8} {sP : (vAlg R).A} {m : ℤ} {x₁ x₀ y₁ y₀ : (vAlg R).A}
      (hx : PNullAt R r sP m x₁ x₀) (hy : PNullAt R r sP m y₁ y₀), (hx.sub hy).h₀ = hx.h₀ + -hy.h₀ :=
    fun hx hy ↦ (psub_h (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) _ (hx.add hy.neg)).2
  let heta_pb1 : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (pb1 R) * (p1V R (ag R - at_ R) * p1V R (aq1 R 2 * yQ R)))
      (p1V R (spb2 R) * (p1V R (ag R - at_ R) * p1V R (aq1 R 2 * yQ R))) :=
    PQNullAt.ofExactRight hpb1.spec hspb2 hpb1.closed hd_spb2
      ((VSpec.ofHS (hs_aEta R)).mul hq1_2y.spec |>.cast_deg (by ring))
      (by rw [vd_mul_rcl R (VSpec.ofHS (hs_aEta R)).mem hq1_2y.closed, p1V_d_eta, p1V_sub])
  let hu_pa_pq : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (u2 R - pa1 R) * p1V R (at_ R) * p1V R (aq0 R 2 * yQ R))
      (p1V R (su2 R - spa2 R) * p1V R (at_ R) * p1V R (aq0 R 2 * yQ R)) :=
    (((rel7Inf_pq R).sub (qpInf_pq R)).sub heta_pb1).congr
      (by simp only [add_mul, sub_mul, mul_sub, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, sub_mul, mul_sub, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hupa, Wr7I_raw⟩⟩ := fork3_cancel_PQ_T_full R (isFork3_q0Inf R) hxP
    (VSpec.ofC0 ((c0_u2 R).sub (c0_pa1 R))) (VSpec.ofHS ((hs_su2 R).sub (hs_spa2 R)))
    (VClosed0.ofC0 ((c0_u2 R).sub (c0_pa1 R))).closed
    (by rw [p1V_d, map_sub, d_su2, dP1_spa2, ← mul_sub, p1V_mul]) hq0_2y hu_pa_pq
  -- Step 2: Contract `ι|_∞ - pa1 * H_inf` via `vInf_row'` to get `y1, y0, hp0, z1_0, z1_1, z0_0, z0_1`.
  let hr5_3 : PNullAt R 5 (p1V R (xP R)) 0
      (p1V R (c3i R * at_ R - pa1 R * ag R)) (p1V R (sc3i R * at_ R - spa2 R * ag R)) :=
    ⟨p1V R (ar5 R 3), p1V R (-(pA R (.rel5S 3) rfl)),
     VSpec.ofHS (HasSpec.ofLabel R (.rel5 3) rfl), VSpec.ofHS (HasSpec.ofLabel R (.rel5S 3) rfl).neg,
     by rw [p1V_d, dp_pA]; rfl,
     by rw [p1V_d, map_neg, dp_pA]; simp only [p1LabelBoundary, sc3i, p1V_add, p1V_sub, p1V_neg, p1V_zsmul, p1V_mul, sub_mul, add_mul, neg_mul, mul_assoc]; abel⟩
  let hr6_2 : PNullAt R 5 (p1V R (xP R)) 0
      (p1V R (aiota1 R * (aa R 2 - av R 2) * at_ R - pa1 R * ag R))
      (p1V R ((sw2 R - (aiota01 R * avR R 3 - aiotaRX R * av R 2)) * at_ R - spa2 R * ag R)) :=
    ⟨p1V R (ar6 R 2), p1V R (-(pA R (.rel6S 3) rfl)),
     VSpec.ofHS (HasSpec.ofLabel R (.rel6 2) rfl), VSpec.ofHS (HasSpec.ofLabel R (.rel6S 3) rfl).neg,
     by rw [p1V_d, dp_pA]; rfl,
     by rw [p1V_d, map_neg, dp_pA]; simp only [p1LabelBoundary, sw2, p1V_add, p1V_sub, p1V_neg, p1V_zsmul, p1V_mul, mul_sub, sub_mul, add_mul, neg_mul, mul_assoc]; abel⟩
  let hr2 := (rel2Inf_pq R).1
  have hr2_b1 : hr2.b₁ = p1V R (rel2I_D1 R) := (rel2Inf_pq R).2.1
  have hr2_b0 : hr2.b₀ = p1V R (rel2I_D0 R) := (rel2Inf_pq R).2.2
  let heta_pa1 : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (pa1 R) * (p1V R (ag R - at_ R) * p1V R (aq1 R 2 * yQ R)))
      (p1V R (spa2 R) * (p1V R (ag R - at_ R) * p1V R (aq1 R 2 * yQ R))) :=
    PQNullAt.ofExactRight hpa1.spec hspa2 hpa1.closed hd_spa2
      ((VSpec.ofHS (hs_aEta R)).mul hq1_2y.spec |>.cast_deg (by ring))
      (by rw [vd_mul_rcl R (VSpec.ofHS (hs_aEta R)).mem hq1_2y.closed, p1V_d_eta, p1V_sub])
  let hiota_vInf : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (aiota1 R) * p1V R (vInfF' R))
      (p1V R (aiota01 R) * p1V R (vInfH' R) + p1V R (-(aiotaRX R)) * p1V R (vInfF' R)) :=
    ((((hr2.add ((hr5_3.sub hr6_2).ofPNull hq0_2y)).add (hr5_3.ofPNull hq1_2y)).sub
      (hupa.ofPNull htq1_2)).add heta_pa1).congr
      (by simp only [vInfF', uInfF, w2, u2, c3i, p1V_add, p1V_sub, p1V_mul,
            mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel)
      (by simp only [vInfH', vInfF', uInfH, uInfF, sw2, su2, sc3i, p1V_add, p1V_sub, p1V_neg, p1V_mul,
            mul_add, mul_sub, mul_neg, add_mul, sub_mul, neg_mul, mul_assoc]; abel)
  let kV : (vAlg R).A := (hInfKc' R + hInfKv' R) * p1V R (at_ R * aq0 R 2 * yQ R) -
    hInfKc' R * p1V R (at_ R * aV R 3 * yQ R) + hInfKc' R * p1V R (at_ R * aq1 R 2 * yQ R)
  have hkV_spec : VSpec R 4 7 (-1) kV :=
    (((hInfKc'_spec R).add (hInfKv'_spec R)).mul htq0_2.spec).sub ((hInfKc'_spec R).mul htV3.spec) |>.add
      ((hInfKc'_spec R).mul htq1_2.spec)
  let h1_0 : (vAlg R).A := -(p1V R (pa1 R) * hInfJ2' R)
  let h1_1 : (vAlg R).A := p1V R (aiota1 R) - p1V R (pa1 R) * hInfJ3' R
  let h1_2 : (vAlg R).A := hupa.h₁ * p1V R (at_ R) - p1V R (pa1 R) * (hInfKb' R * p1V R (at_ R))
  let h1_4 : (vAlg R).A := hiota_vInf.c₁ - p1V R (pa1 R) * kV
  let x1v : Fin 5 → (vAlg R).A := fun i ↦ match i.1 with
    | 0 => h1_0 | 1 => h1_1 | 2 => h1_2 | 3 => hiota_vInf.b₁ | _ => h1_4
  obtain ⟨y1, hy1, hy1_0, hy1_1, hy1_2, hy1_3, hy1_4⟩ := vInf_row' R (l := 1) 0 x1v
    (fun a ↦ by
      fin_cases a <;> dsimp [x1v, h1_0, h1_1, h1_2, h1_4]
      · exact (hpa1.spec.mul (hInfJ2'_spec R)).neg.cast_deg (by decide)
      · exact ((VSpec.ofC0 (c0_iota1 R)).sub (hpa1.spec.mul (hInfJ3'_spec R))).cast_deg (by decide)
      · exact (((hupa.h₁_spec.mul ht.spec).cast_deg (by decide)).sub
          (hpa1.spec.mul ((hInfKb'_spec R).mul ht.spec))).cast_deg (by decide)
      · exact hiota_vInf.b₁_spec.cast_deg (by decide)
      · exact (hiota_vInf.c₁_spec.sub (hpa1.spec.mul hkV_spec)).cast_deg (by decide))
    (by change (vAlg R).d (-(p1V R (pa1 R) * hInfJ2' R)) = 0
        rw [vd_neg, vd_mul_cl R hpa1.spec.mem hpa1.closed (hInfJ2'_d R), neg_zero])
    (by change (vAlg R).d h1_1 = (Int.negOnePow 0 : ℤ) • (h1_0 * p1V R (xR R))
        dsimp only [h1_1, h1_0]; rw [np0_r6, one_zsmul, vd_sub, (VClosed0.ofC0 (c0_iota1 R)).closed,
          vd_mul0_cl R hpa1.spec.mem hpa1.closed, hInfJ3'_d R, neg_mul, mul_assoc]; abel)
    (by change (vAlg R).d h1_2 = (Int.negOnePow 0 : ℤ) • (h1_0 * p1V R (abR R 3 * at_ R) + h1_1 * p1V R (ab R 2 * at_ R))
        dsimp only [h1_2, h1_0, h1_1]; rw [np0_r6, one_zsmul, vd_sub,
          vd_mul_rcl R hupa.h₁_spec.mem ht.closed, hupa.dh₁,
          vd_mul0_cl R hpa1.spec.mem hpa1.closed, vd_mul_rcl R (hInfKb'_spec R).mem ht.closed, hInfKb'_d]
        simp only [u2, p1V_sub, p1V_mul, mul_sub, mul_add, sub_mul, add_mul, neg_mul, mul_assoc]
        rw [show p1V R (pa1 R) * (eV R 4 * p1V R (at_ R)) = p1V R (pa1 R) * p1V R (at_ R) from congrArg _ ht.spec.left]; abel)
    hiota_vInf.db₁
    (by change (vAlg R).d h1_4 = (Int.negOnePow 0 : ℤ) • (h1_0 * p1V R (vInfH' R) + h1_1 * p1V R (vInfF' R) + hiota_vInf.b₁ * p1V R (xQ R))
        dsimp only [h1_4, h1_0, h1_1]; rw [np0_r6, one_zsmul, vd_sub, hiota_vInf.dc₁,
          vd_mul0_cl R hpa1.spec.mem hpa1.closed, hInf_vInf'_d R]
        simp only [mul_add, mul_sub, sub_mul, neg_mul, mul_assoc]; abel)
  rw [np0_r6, one_zsmul] at hy1_0 hy1_1 hy1_2 hy1_3 hy1_4
  change h1_0 = _ at hy1_0; change h1_1 = _ at hy1_1; change h1_2 = _ at hy1_2
  change hiota_vInf.b₁ = _ at hy1_3; change h1_4 = _ at hy1_4
  have hy1s0 : VSpec R 1 2 0 (y1 0) := (hy1 0).cast_deg (by decide)
  have hy1s1 : VSpec R 1 3 (-1) (y1 1) := (hy1 1).cast_deg (by decide)
  have hy1s2 : VSpec R 1 5 (-2) (y1 2) := (hy1 2).cast_deg (by decide)
  have hy1s3 : VSpec R 1 6 (-1) (y1 3) := (hy1 3).cast_deg (by decide)
  have hy1s4 : VSpec R 1 7 (-2) (y1 4) := (hy1 4).cast_deg (by decide)
  let h0_0 := p1V R (aiota01 R) - p1V R (spa2 R) * hInfJ2' R - p1V R (xP R) * y1 0
  let h0_1 := p1V R (-(aiotaRX R)) - p1V R (spa2 R) * hInfJ3' R - p1V R (xP R) * y1 1
  let h0_2 := -(hupa.h₀ * p1V R (at_ R) + p1V R (spa2 R) * (hInfKb' R * p1V R (at_ R)) + p1V R (xP R) * y1 2)
  let h0_3 := hiota_vInf.b₀ - p1V R (xP R) * y1 3
  let h0_4 := -(hiota_vInf.c₀ + p1V R (spa2 R) * kV + p1V R (xP R) * y1 4)
  let x0v : Fin 5 → (vAlg R).A := fun i ↦ match i.1 with
    | 0 => h0_0 | 1 => h0_1 | 2 => h0_2 | 3 => h0_3 | _ => h0_4
  obtain ⟨y0, hy0, hy0_0, hy0_1, hy0_2, hy0_3, hy0_4⟩ := vInf_row' R (l := 0) (-1) x0v
    (fun a ↦ by
      fin_cases a <;> dsimp [x0v, h0_0, h0_1, h0_2, h0_3, h0_4]
      · exact (((VSpec.ofC0 (c0_iota01 R)).sub ((hspa2.mul (hInfJ2'_spec R)).cast_deg (by decide))).sub (hxP.spec.mul hy1s0))
      · exact (((VSpec.ofHS (HasSpec.ofLabel R .iotaRX rfl).neg).sub (hspa2.mul (hInfJ3'_spec R))).sub (hxP.spec.mul hy1s1))
      · exact ((((hupa.h₀_spec.mul ht.spec).cast_deg (by decide)).add (hspa2.mul ((hInfKb'_spec R).mul ht.spec))).add (hxP.spec.mul hy1s2)).neg
      · exact (hiota_vInf.b₀_spec.sub (hxP.spec.mul hy1s3))
      · exact ((hiota_vInf.c₀_spec.add (hspa2.mul hkV_spec)).add (hxP.spec.mul hy1s4)).neg)
    (by change (vAlg R).d h0_0 = 0; dsimp only [h0_0]
        rw [vd_sub, vd_sub, (VClosed0.ofC0 (c0_iota01 R)).closed, vd_mul_rcl R hspa2.mem (hInfJ2'_d R), hd_spa2,
          vd_mul0_cl R hxP.spec.mem hxP.closed, ← hy1_0]; dsimp only [h1_0]; simp only [mul_neg, mul_assoc]; abel)
    (by change (vAlg R).d h0_1 = (Int.negOnePow (-1) : ℤ) • (h0_0 * p1V R (xR R)); dsimp only [h0_1, h0_0]
        rw [npm1_r6, neg_one_zsmul, vd_sub, vd_sub, p1V_d, map_neg, dp_pA, vd_mul_m1 R hspa2.mem, hd_spa2, hInfJ3'_d,
          vd_mul0_cl R hxP.spec.mem hxP.closed,
          show (vAlg R).d (y1 1) = h1_1 - y1 0 * p1V R (xR R) by rw [hy1_1]; abel]
        dsimp only [h1_1]; simp only [p1LabelBoundary, p1V_sub, p1V_neg, p1V_mul, mul_sub, sub_mul, mul_assoc]; abel)
    (by change (vAlg R).d h0_2 = (Int.negOnePow (-1) : ℤ) • (h0_0 * p1V R (abR R 3 * at_ R) + h0_1 * p1V R (ab R 2 * at_ R))
        dsimp only [h0_2, h0_0, h0_1]; rw [npm1_r6, neg_one_zsmul, vd_neg, vd_add, vd_add,
          vd_mul_rcl R hupa.h₀_spec.mem ht.closed, hupa.dh₀, vd_mul_m1 R hspa2.mem, hd_spa2,
          vd_mul_rcl R (hInfKb'_spec R).mem ht.closed, hInfKb'_d, vd_mul0_cl R hxP.spec.mem hxP.closed,
          show (vAlg R).d (y1 2) = h1_2 - y1 0 * p1V R (abR R 3 * at_ R) - y1 1 * p1V R (ab R 2 * at_ R) by rw [hy1_2]; abel]
        dsimp only [h1_2]; simp only [su2, p1V_sub, p1V_neg, p1V_mul, mul_add, mul_sub, add_mul, sub_mul, neg_mul, mul_assoc]
        rw [show p1V R (spa2 R) * (eV R 4 * p1V R (at_ R)) = p1V R (spa2 R) * p1V R (at_ R) from congrArg _ ht.spec.left]; abel)
    (by change (vAlg R).d h0_3 = 0; dsimp only [h0_3]
        rw [vd_sub, hiota_vInf.db₀, vd_mul0_cl R hxP.spec.mem hxP.closed, ← hy1_3]; abel)
    (by change (vAlg R).d h0_4 = (Int.negOnePow (-1) : ℤ) • (h0_0 * p1V R (vInfH' R) + h0_1 * p1V R (vInfF' R) + h0_3 * p1V R (xQ R))
        dsimp only [h0_4, h0_0, h0_1, h0_3]; rw [npm1_r6, neg_one_zsmul, vd_neg, vd_add, vd_add, hiota_vInf.dc₀,
          vd_mul_m1 R hspa2.mem, hd_spa2, hInf_vInf'_d R, vd_mul0_cl R hxP.spec.mem hxP.closed,
          show (vAlg R).d (y1 4) = h1_4 - y1 0 * p1V R (vInfH' R) - y1 1 * p1V R (vInfF' R) - y1 3 * p1V R (xQ R) by rw [hy1_4]; abel]
        dsimp only [h1_4]; simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel)
  rw [npm1_r6, neg_one_zsmul] at hy0_0 hy0_1 hy0_2 hy0_3 hy0_4
  change h0_0 = _ at hy0_0; change h0_1 = _ at hy0_1; change h0_2 = _ at hy0_2
  change h0_3 = _ at hy0_3; change h0_4 = _ at hy0_4
  have hy0s0 : VSpec R 0 2 (-1) (y0 0) := (hy0 0).cast_deg (by decide)
  have hy0s1 : VSpec R 0 3 (-2) (y0 1) := (hy0 1).cast_deg (by decide)
  have hy0s2 : VSpec R 0 5 (-3) (y0 2) := (hy0 2).cast_deg (by decide)
  have hy0s3 : VSpec R 0 6 (-2) (y0 3) := (hy0 3).cast_deg (by decide)
  have hy0s4 : VSpec R 0 7 (-3) (y0 4) := (hy0 4).cast_deg (by decide)
  have hdy1_0 : (vAlg R).d (y1 0) = -(p1V R (pa1 R) * hInfJ2' R) := hy1_0.symm
  have hdy1_1 : (vAlg R).d (y1 1) = p1V R (aiota1 R) - p1V R (pa1 R) * hInfJ3' R - y1 0 * p1V R (xR R) := by
    change _ = h1_1 - _; rw [hy1_1]; abel
  have hdy1_2 : (vAlg R).d (y1 2) = hupa.h₁ * p1V R (at_ R) - p1V R (pa1 R) * (hInfKb' R * p1V R (at_ R)) -
      y1 0 * p1V R (abR R 3 * at_ R) - y1 1 * p1V R (ab R 2 * at_ R) := by
    change _ = h1_2 - _ - _; rw [hy1_2]; abel
  have hdy1_3 : (vAlg R).d (y1 3) = hiota_vInf.b₁ := hy1_3.symm
  have hdy1_4 : (vAlg R).d (y1 4) = h1_4 - y1 0 * p1V R (vInfH' R) - y1 1 * p1V R (vInfF' R) - y1 3 * p1V R (xQ R) := by rw [hy1_4]; abel
  have hdy0_0 : (vAlg R).d (y0 0) = -(p1V R (aiota01 R) - p1V R (spa2 R) * hInfJ2' R - p1V R (xP R) * y1 0) :=
    neg_eq_iff_eq_neg.mp hy0_0.symm
  have hdy0_1 : (vAlg R).d (y0 1) = -(h0_1 - y0 0 * p1V R (xR R)) := by rw [hy0_1]; abel
  have hdy0_2 : (vAlg R).d (y0 2) = -(h0_2 - y0 0 * p1V R (abR R 3 * at_ R) - y0 1 * p1V R (ab R 2 * at_ R)) := by rw [hy0_2]; abel
  have hdy0_3 : (vAlg R).d (y0 3) = -(hiota_vInf.b₀ - p1V R (xP R) * y1 3) :=
    neg_eq_iff_eq_neg.mp hy0_3.symm
  have hdy0_4 : (vAlg R).d (y0 4) = -(h0_4 - y0 0 * p1V R (vInfH' R) - y0 1 * p1V R (vInfF' R) - y0 3 * p1V R (xQ R)) := by rw [hy0_4]; abel
  let w1g := (y1 0 * p1V R (acR R 4) + y1 1 * p1V R (ac R 3) + p1V R (pa1 R) * hInfKc' R) * p1V R (at_ R) - p1V R (ar5 R 3)
  let w0g := (-y0 0 * p1V R (acR R 4) - y0 1 * p1V R (ac R 3) - p1V R (spa2 R) * hInfKc' R) * p1V R (at_ R) + p1V R (pA R (.rel5S 3) rfl)
  have hm1_s : VSpec R 1 4 (-1) (y1 0 * p1V R (acR R 4) + y1 1 * p1V R (ac R 3) + p1V R (pa1 R) * hInfKc' R) :=
    ((hy1s0.mul (VSpec.ofHS (HasSpec.ofLabel R (.cR 4) rfl)) |>.cast_deg (by decide)).add
      (hy1s1.mul (VSpec.ofC0 (c0_ac R 3)) |>.cast_deg (by decide))).add
      (hpa1.spec.mul (hInfKc'_spec R) |>.cast_deg (by decide))
  have hm0_s : VSpec R 0 4 (-2) (-y0 0 * p1V R (acR R 4) - y0 1 * p1V R (ac R 3) - p1V R (spa2 R) * hInfKc' R) :=
    ((hy0s0.neg.mul (VSpec.ofHS (HasSpec.ofLabel R (.cR 4) rfl)) |>.cast_deg (by decide)).sub
      (hy0s1.mul (VSpec.ofC0 (c0_ac R 3)) |>.cast_deg (by decide))).sub
      (hspa2.mul (hInfKc'_spec R) |>.cast_deg (by decide))
  let hpa1g : PNullAt R 5 (p1V R (xP R)) 0 (p1V R (pa1 R) * p1V R (ag R)) (p1V R (spa2 R) * p1V R (ag R)) :=
    ⟨w1g, w0g, (hm1_s.mul ht.spec).sub (VSpec.ofHS (HasSpec.ofLabel R (.rel5 3) rfl)),
     (hm0_s.mul ht.spec).add (VSpec.ofHS (HasSpec.ofLabel R (.rel5S 3) rfl)),
     by dsimp only [w1g]
        rw [vd_sub, vd_mul_rcl R hm1_s.mem ht.closed, vd_add, vd_add, vd_mul0 R hy1s0.mem,
          vd_mul_rcl R hy1s1.mem (VClosed0.ofC0 (c0_ac R 3)).closed,
          vd_mul0_cl R hpa1.spec.mem hpa1.closed, hInfKc'_d, p1V_d, dp_pA, p1V_d, dp_pA, hdy1_0, hdy1_1]
        simp only [p1LabelBoundary, p1V_sub, p1V_mul, mul_add, add_mul, sub_mul, neg_mul, mul_assoc]; abel,
     by dsimp only [w0g, w1g]
        rw [vd_add, vd_mul_rcl R hm0_s.mem ht.closed, vd_sub, vd_sub, vd_mul_m1 R hy0s0.neg.mem, vd_neg,
          vd_mul_rcl R hy0s1.mem (VClosed0.ofC0 (c0_ac R 3)).closed,
          vd_mul_m1 R hspa2.mem, hd_spa2, hInfKc'_d, p1V_d, dp_pA, p1V_d, dp_pA, hdy0_0, hdy0_1]
        dsimp only [h0_1]
        simp only [p1LabelBoundary, p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_add, mul_sub,
          add_mul, sub_mul, neg_mul, mul_neg, mul_assoc]; abel⟩
  let hp0 := hpa1g.cancelG hpa1.spec hspa2 hpa1.closed hd_spa2
  let z1_0 := y1 0 + hp0.h₁ * hInfJ2' R
  let z1_1 := y1 1 + hp0.h₁ * hInfJ3' R
  let z0_0 := y0 0 - hp0.h₀ * hInfJ2' R
  let z0_1 := y0 1 - hp0.h₀ * hInfJ3' R
  have hz1_0_s : VSpec R 1 2 0 z1_0 := hy1s0.add ((hp0.h₁_spec.mul (hInfJ2'_spec R)).cast_deg (by decide))
  have hz1_1_s : VSpec R 1 3 (-1) z1_1 := hy1s1.add (hp0.h₁_spec.mul (hInfJ3'_spec R))
  have hz0_0_s : VSpec R 0 2 (-1) z0_0 := hy0s0.sub ((hp0.h₀_spec.mul (hInfJ2'_spec R)).cast_deg (by decide))
  have hz0_1_s : VSpec R 0 3 (-2) z0_1 := hy0s1.sub (hp0.h₀_spec.mul (hInfJ3'_spec R))
  have hdz1_0 : (vAlg R).d z1_0 = 0 := by
    dsimp only [z1_0]; rw [vd_add, vd_mul_rcl R hp0.h₁_spec.mem (hInfJ2'_d R), hp0.dh₁, hdy1_0]; abel
  have hdz1_1 : (vAlg R).d z1_1 = p1V R (aiota1 R) - z1_0 * p1V R (xR R) := by
    dsimp only [z1_0, z1_1]; rw [vd_add, vd_mul_m1 R hp0.h₁_spec.mem, hp0.dh₁, hInfJ3'_d, hdy1_1]
    simp only [add_mul, mul_assoc]; abel
  have hdz0_0 : (vAlg R).d z0_0 = p1V R (xP R) * z1_0 - p1V R (aiota01 R) := by
    dsimp only [z1_0, z0_0]; rw [vd_sub, vd_mul_rcl R hp0.h₀_spec.mem (hInfJ2'_d R), hp0.dh₀, hdy0_0]
    simp only [mul_add, sub_mul, mul_assoc]; abel
  have hdz0_1 : (vAlg R).d z0_1 = p1V R (xP R) * z1_1 + z0_0 * p1V R (xR R) + p1V R (aiotaRX R) := by
    dsimp only [z1_1, z0_0, z0_1]; rw [vd_sub, vd_mul_m2 R hp0.h₀_spec.mem, hp0.dh₀, hInfJ3'_d, hdy0_1]
    dsimp only [h0_1]; simp only [p1V_neg, mul_add, sub_mul, mul_assoc]; abel
  -- Step 3: `hq1, hu2, hw2, hw1` and `WqpI, Wr2I, Wr2IL, Wr7I` (matching `PredIotaData.exists_predInfFull`).
  let hqpI_pq : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (pb1 R) * (p1V R (at_ R) * p1V R (aq1 R 2 * yQ R)))
      (p1V R (spb2 R) * (p1V R (at_ R) * p1V R (aq1 R 2 * yQ R))) :=
    ((qpInf_pq R).sub (hp0.ofPNull htq0_2)).congr
      (by simp only [add_mul, p1V_add, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, p1V_add, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hq1, WqpI_raw⟩⟩ := cone3_cancel_modQ_T_full (isCone3_p1Inf R)
    hpb1 hspb2 hd_spb2 hxQ hq1_2y.spec hq1_2y.closed hqpI_pq
  let hu2 : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (u2 R)) (p1V R (su2 R)) :=
    (hupa.add hp0).congr (by rw [p1V_sub]; abel) (by rw [p1V_sub (x := su2 R)]; abel)
  have hu2_1 : hu2.h₁ = hupa.h₁ + hp0.h₁ := pNull_congr_h₁' R _ _ _
  have hu2_0 : hu2.h₀ = hupa.h₀ + hp0.h₀ := pNull_congr_h₀' R _ _ _
  let hw2_pq : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (w2 R) * p1V R (at_ R) * p1V R (aq0 R 2 * yQ R))
      (p1V R (sw2 R) * p1V R (at_ R) * p1V R (aq0 R 2 * yQ R)) :=
    ((hr2.sub (hu2.ofPNull htq1_2)).add ((hc3tNull R hp0).ofPNull hV3y)).congr
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hw2, Wr2I_raw⟩⟩ := fork3_cancel_PQ_T_full R (isFork3_q0Inf R) hxP
    (VSpec.ofC0 (c0_w2 R)) (VSpec.ofHS (hs_sw2 R))
    (VClosed0.ofC0 (c0_w2 R)).closed (by rw [p1V_d, d_sw2, p1V_mul]) hq0_2y hw2_pq
  let Wr2I : PQWitness R (p1V R (xP R)) (p1V R (xQ R))
      (p1V R (rel2I_D1 R)) (p1V R (rel2I_D0 R))
      ((rel2Inf_pq R).1.c₁ - hu2.h₁ * p1V R (at_ R * aq1 R 2 * yQ R) +
        (hc3tNull R hp0).h₁ * p1V R (aV R 3 * yQ R) - hw2.h₁ * p1V R (at_ R * aq0 R 2 * yQ R))
      ((rel2Inf_pq R).1.c₀ - hu2.h₀ * p1V R (at_ R * aq1 R 2 * yQ R) +
        (hc3tNull R hp0).h₀ * p1V R (aV R 3 * yQ R) - hw2.h₀ * p1V R (at_ R * aq0 R 2 * yQ R)) :=
    Wr2I_raw.congr
      (by dsimp only [hw2_pq, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PNullAt.ofPNull, PQNullAt.ofPNull]; rw [hr2_b1]; abel)
      (by dsimp only [hw2_pq, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PNullAt.ofPNull, PQNullAt.ofPNull]; rw [hr2_b0]; abel)
      (by dsimp only [hw2_pq, hr2, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PNullAt.ofPNull, PQNullAt.ofPNull]; simp only [p1V_mul, mul_assoc])
      (by dsimp only [hw2_pq, hr2, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PNullAt.ofPNull, PQNullAt.ofPNull]; simp only [p1V_mul, mul_assoc])
  let hD_null := Wr2I.toPNullB R
  let hu1_q1 : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (u1 R * at_ R) * p1V R (aq1 R 2 * yQ R))
      (p1V R (su1 R * at_ R) * p1V R (aq1 R 2 * yQ R)) :=
    PQNullAt.ofQNull (VSpec.ofC0 ((c0_u1 R).mul (c0_t R)))
      (VSpec.ofHS ((hs_su1 R).mul (c0_t R).spec))
      (VClosed0.ofC0 ((c0_u1 R).mul (c0_t R))).closed
      (by rw [p1V_d, dp_m_c0 R (hs_su1 R) (c0_t R).closed, d_su1, mul_assoc, p1V_mul]) hq1
  let hw1_pq : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (w1 R) * p1V R (at_ R) * p1V R (aq0 R 2 * yQ R))
      (p1V R (sw1 R) * p1V R (at_ R) * p1V R (aq0 R 2 * yQ R)) :=
    ((((rel2I_lin_path R).add (hD_null.ofPNull hyQ)).sub hu1_q1).add ((hc2tNull R).ofPNull hV3y)).congr
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hw1, Wr2IL_raw⟩⟩ := fork3_cancel_PQ_T_full R (isFork3_q0Inf R) hxP
    (VSpec.ofC0 (c0_w1 R)) (VSpec.ofHS (hs_sw1 R))
    (VClosed0.ofC0 (c0_w1 R)).closed (by rw [p1V_d, d_sw1, p1V_mul]) hq0_2y hw1_pq
  -- Step 4: `hv1_null`, `hm`, `hz`, `Wr4I_raw`, and `r6_1`.
  have hD0 : VClosed0 R 4 4 U.dInf := ⟨U.dInf_spec, U.d_dInf⟩
  have hc2D := (VClosed0.ofC0 (c0_ac (withPin := true) R 2)).mul hD0
  have hu0s : VSpec R 0 3 (-1) (z0_0 * p1V R (yR R) - p1V R (aiotaR0 R)) :=
    ((hz0_0_s.mul (VSpec.ofC0 (c0_yR R))).cast_deg (by ring)).sub (VSpec.ofHS (HasSpec.ofLabel R .iotaR0 rfl))
  let hv1_null : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (v1i R)) (p1V R (sv1i R)) :=
    ⟨hv1Inf_h1 R U z1_0 z1_1, hv1Inf_h0 R U z0_0 z0_1,
     ((((((hc2Null R).h₁_spec.mul U.dInf_spec).cast_deg (by ring)).sub
       ((hz1_1_s.mul hc2D.spec).cast_deg (by ring))).sub
       (hz1_0_s.mul (((VSpec.ofHS (HasSpec.ofLabel R (.cR 3) rfl)).mul U.dInf_spec).cast_deg (by ring)))).add
       (hz1_0_s.mul ((VSpec.ofC0 (c0_yR R)).mul U.lam3_spec))).add
       (hz1_0_s.mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 2) rfl))) |>.add
       ((hz1_1_s.mul (VSpec.ofC0 (c0_av R 1))).cast_deg (by ring)),
     ((((((hc2Null R).h₀_spec.mul U.dInf_spec).cast_deg (by ring)).add
       ((hz0_1_s.mul hc2D.spec).cast_deg (by ring))).add
       (hz0_0_s.mul (((VSpec.ofHS (HasSpec.ofLabel R (.cR 3) rfl)).mul U.dInf_spec).cast_deg (by ring)))).sub
       (hu0s.mul U.lam3_spec)).add (((VSpec.ofC0 (c0_iota00 R)).mul U.lam2_spec).cast_deg (by ring)) |>.sub
       ((hz0_1_s.mul (VSpec.ofC0 (c0_av R 1))).cast_deg (by ring)) |>.sub
       (hz0_0_s.mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 2) rfl))),
     by dsimp only [hv1Inf_h1]
        simp only [vd_add, vd_sub, vd_mul_rcl R (hc2Null R).h₁_spec.mem U.d_dInf, (hc2Null R).dh₁,
          vd_mul_rcl R hz1_1_s.mem hc2D.closed, vd_mul0_cl R hz1_0_s.mem hdz1_0,
          vd_mul_rcl R (VSpec.ofHS (HasSpec.ofLabel R (.cR 3) rfl)).mem U.d_dInf,
          vd_mul0_cl R (VSpec.ofC0 (c0_yR R)).mem (VClosed0.ofC0 (c0_yR R)).closed,
          vd_mul_rcl R hz1_1_s.mem (VClosed0.ofC0 (c0_av R 1)).closed,
          p1V_d, dp_pA, p1LabelBoundary, hdz1_1, U.d_lam3]
        simp only [v1i, c2i, p1V_sub, p1V_mul, mul_sub, sub_mul, mul_assoc]; abel,
     by dsimp only [hv1Inf_h0, hv1Inf_h1]
        simp only [vd_add, vd_sub, vd_mul_rcl R (hc2Null R).h₀_spec.mem U.d_dInf, (hc2Null R).dh₀,
          vd_mul_rcl R hz0_1_s.mem hc2D.closed, vd_mul_m1 R hz0_0_s.mem,
          vd_mul_rcl R (VSpec.ofHS (HasSpec.ofLabel R (.cR 3) rfl)).mem U.d_dInf,
          vd_mul_m1 R hu0s.mem, vd_mul_rcl R hz0_0_s.mem (VClosed0.ofC0 (c0_yR R)).closed,
          vd_mul0_cl R (VSpec.ofC0 (c0_iota00 R)).mem (VClosed0.ofC0 (c0_iota00 R)).closed,
          vd_mul_rcl R hz0_1_s.mem (VClosed0.ofC0 (c0_av R 1)).closed,
          p1V_d, dp_pA, p1LabelBoundary, hdz0_0, hdz0_1, U.d_lam3, U.d_lam2]
        simp only [sv1i, sc2i, p1V_zero, p1V_add, p1V_sub, p1V_neg, p1V_mul,
          zero_mul, mul_zero, mul_add, mul_sub, mul_neg, add_mul, sub_mul, neg_mul, mul_assoc]; abel⟩
  let hr6_1 : PNullAt R 5 (p1V R (xP R)) 0
      (p1V R ((w1 R - v1i R) * at_ R + aM R * ag R))
      (p1V R ((sw1 R - sv1i R) * at_ R + aMR R true * ag R)) :=
    ⟨p1V R (ar6 R 1), p1V R (-(pA R (.rel6S 2) rfl)),
     VSpec.ofHS (HasSpec.ofLabel R (.rel6 1) rfl), VSpec.ofHS (HasSpec.ofLabel R (.rel6S 2) rfl).neg,
     by rw [p1V_d, dp_pA]; simp only [p1LabelBoundary, w1, v1i, mul_sub, sub_mul, mul_assoc],
     by rw [p1V_d, map_neg, dp_pA]; simp only [p1LabelBoundary, sw1, sv1i, p1V_add, p1V_sub,
          p1V_neg, p1V_mul, mul_sub, add_mul, sub_mul, neg_mul, mul_assoc]; abel⟩
  have haM := VClosed0.ofC0 (c0_aM (withPin := true) R)
  have haMR := VSpec.ofHS (HasSpec.ofLabel (withPin := true) R (.mnR 0 true) rfl)
  have hd_aMR : (vAlg R).d (p1V R (aMR R true)) = p1V R (xP R) * p1V R (aM R) := by
    rw [p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_mul]
  let hm_raw : PNullAt R 5 (p1V R (xP R)) 0 (p1V R (aM R) * p1V R (ag R)) (p1V R (aMR R true) * p1V R (ag R)) :=
    ((hr6_1.sub (hw1.mulRight ht)).add (hv1_null.mulRight ht)).congr
      (by simp only [p1V_add, p1V_sub, p1V_mul, sub_mul]; abel)
      (by simp only [p1V_add, p1V_sub, p1V_mul, sub_mul]; abel)
  let hm := hm_raw.cancelG haM.spec haMR haM.closed hd_aMR
  let r6_1_w : PNullAt R 5 (p1V R (xP R)) (-1)
      (p1V R (ar6 R 1) - hw1.h₁ * p1V R (at_ R) + hv1Inf_h1 R U z1_0 z1_1 * p1V R (at_ R) - hm.h₁ * p1V R (ag R))
      (p1V R (pA R (.rel6S 2) rfl) + hw1.h₀ * p1V R (at_ R) - hv1Inf_h0 R U z0_0 z0_1 * p1V R (at_ R) + hm.h₀ * p1V R (ag R)) :=
    ⟨cancelG_dp1 R hm_raw, -(cancelG_dp0 R hm_raw),
     cancelG_dp1_spec R haM.spec hm_raw, (cancelG_dp0_spec R haMR hm_raw).neg,
     by rw [cancelG_dp1_d R haM.spec haMR haM.closed hd_aMR hm_raw]
        have : hm_raw.h₁ = p1V R (ar6 R 1) - hw1.h₁ * p1V R (at_ R) + hv1Inf_h1 R U z1_0 z1_1 * p1V R (at_ R) := by
          refine (pNull_congr_h₁' R _ _ _).trans ?_
          change (hr6_1.sub (hw1.mulRight ht)).h₁ + (hv1_null.mulRight ht).h₁ = _
          rw [psub1]; simp only [PNullAt.mulRight, hr6_1, hv1_null, sub_eq_add_neg]
        rw [this],
     by rw [vd_neg, cancelG_dp0_d R haM.spec haMR haM.closed hd_aMR hm_raw]
        have : hm_raw.h₀ = -(p1V R (pA R (.rel6S 2) rfl)) - hw1.h₀ * p1V R (at_ R) + hv1Inf_h0 R U z0_0 z0_1 * p1V R (at_ R) := by
          refine (pNull_congr_h₀' R _ _ _).trans ?_
          change (hr6_1.sub (hw1.mulRight ht)).h₀ + (hv1_null.mulRight ht).h₀ = _
          rw [psub0]; simp only [PNullAt.mulRight, hr6_1, hv1_null, p1V_neg, sub_eq_add_neg]
        rw [this]; abel⟩
  let hN_q1 : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (aN R) * p1V R (at_ R) * p1V R (aq1 R 2 * yQ R))
      (p1V R (aNR R true) * p1V R (at_ R) * p1V R (aq1 R 2 * yQ R)) :=
    PQNullAt.ofQNull ((VSpec.ofC0 (c0_aN R)).mul ht.spec)
      ((VSpec.ofHS (HasSpec.ofLabel R (.mnR 1 true) rfl)).mul ht.spec)
      (vd_mul_cl R (VSpec.ofC0 (c0_aN R)).mem (VClosed0.ofC0 (c0_aN R)).closed ht.closed)
      (by rw [vd_mul_rcl R (VSpec.ofHS (HasSpec.ofLabel R (.mnR 1 true) rfl)).mem ht.closed,
            p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_mul, mul_assoc]) hq1
  let hZ_pq : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (pb1 R) * (p1V R (at_ R) * p1V R (aZ R 3 * yQ R)))
      (p1V R (spb2 R) * (p1V R (at_ R) * p1V R (aZ R 3 * yQ R))) :=
    ((((rel4Inf_pq R).sub (hm.ofPNull htq0_2)).sub hN_q1).add (hp0.ofPNull htV3)).congr
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hz, Wr4I_raw⟩⟩ := cone3_cancel_modQ_T_full (isCone3_p1Inf R)
    hpb1 hspb2 hd_spb2 hxQ hZ3y.spec hZ3y.closed hZ_pq
  -- Step 5: `b2_diff` and `c3_diff`.
  have hgp1 := cancelG_dp1_d R hpa1.spec hspa2 hpa1.closed hd_spa2 hpa1g
  have hgp0 := cancelG_dp0_d R hpa1.spec hspa2 hpa1.closed hd_spa2 hpa1g
  have htp1 := cancelT_dp1_d R (VSpec.ofC0 (c0_c3i R)) (VSpec.ofHS (hs_sc3i R))
    (VClosed0.ofC0 (c0_c3i R)).closed (by rw [p1V_d, d_sc3i, p1V_mul]) (hc3tNull R hp0)
  have htp0 := cancelT_dp0_d R (VSpec.ofC0 (c0_c3i R)) (VSpec.ofHS (hs_sc3i R))
    (VClosed0.ofC0 (c0_c3i R)).closed (by rw [p1V_d, d_sc3i, p1V_mul]) (hc3tNull R hp0)
  let b2_d : PNullAt R 5 (p1V R (xP R)) (-1)
      ((hu2.h₁ - z1_0 * p1V R (abR R 3) - z1_1 * p1V R (ab R 2)) * p1V R (at_ R))
      (-((hu2.h₀ + z0_0 * p1V R (abR R 3) + z0_1 * p1V R (ab R 2)) * p1V R (at_ R))) :=
    ⟨y1 2 + hp0.h₁ * (hInfKb' R * p1V R (at_ R)),
     -(y0 2 - hp0.h₀ * (hInfKb' R * p1V R (at_ R))),
     hy1s2.add (hp0.h₁_spec.mul ((hInfKb'_spec R).mul ht.spec)),
     (hy0s2.sub (hp0.h₀_spec.mul ((hInfKb'_spec R).mul ht.spec))).neg,
     by rw [vd_add, hdy1_2, vd_mul_m1 R hp0.h₁_spec.mem, hp0.dh₁,
          vd_mul_rcl R (hInfKb'_spec R).mem ht.closed, hInfKb'_d, hu2_1]
        dsimp only [z1_0, z1_1]
        simp only [p1V_mul, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]
        rw [show hp0.h₁ * (eV R 4 * p1V R (at_ R)) = hp0.h₁ * p1V R (at_ R) from congrArg _ ht.spec.left]; abel,
     by rw [vd_neg, vd_sub, hdy0_2, vd_mul_m2 R hp0.h₀_spec.mem, hp0.dh₀,
          vd_mul_rcl R (hInfKb'_spec R).mem ht.closed, hInfKb'_d, hu2_0]
        dsimp only [h0_2, z0_0, z0_1]
        simp only [p1V_mul, add_mul, sub_mul, mul_add, mul_sub, mul_neg, neg_mul, mul_assoc]
        rw [show hp0.h₀ * (eV R 4 * p1V R (at_ R)) = hp0.h₀ * p1V R (at_ R) from congrArg _ ht.spec.left]; abel⟩
  let c3_d : PNullAt R 5 (p1V R (xP R)) (-1)
      ((hc3tNull R hp0).h₁ - (z1_0 * p1V R (acR R 4) + z1_1 * p1V R (ac R 3)) * p1V R (at_ R))
      (-((hc3tNull R hp0).h₀ + (z0_0 * p1V R (acR R 4) + z0_1 * p1V R (ac R 3)) * p1V R (at_ R))) :=
    ⟨-(cancelG_dp1 R hpa1g) + hp0.h₁ * (hInfKc' R * p1V R (at_ R)),
     cancelG_dp0 R hpa1g + hp0.h₀ * (hInfKc' R * p1V R (at_ R)),
     (cancelG_dp1_spec R hpa1.spec hpa1g).neg.add (hp0.h₁_spec.mul ((hInfKc'_spec R).mul ht.spec)),
     (cancelG_dp0_spec R hspa2 hpa1g).add (hp0.h₀_spec.mul ((hInfKc'_spec R).mul ht.spec)),
     by rw [vd_add, vd_neg, hgp1, vd_mul_m1 R hp0.h₁_spec.mem, hp0.dh₁,
          vd_mul_rcl R (hInfKc'_spec R).mem ht.closed, hInfKc'_d]
        have h1 : hpa1g.h₁ = w1g := rfl
        have h2 : (hc3tNull R hp0).h₁ = p1V R (ar5 R 3) + hp0.h₁ * p1V R (ag R) := rfl
        rw [h1, h2]; dsimp only [w1g, z1_0, z1_1]
        simp only [add_mul, sub_mul, mul_add, mul_sub, mul_assoc]; abel,
     by rw [vd_add, hgp0, vd_mul_m2 R hp0.h₀_spec.mem, hp0.dh₀,
          vd_mul_rcl R (hInfKc'_spec R).mem ht.closed, hInfKc'_d]
        have h1 : hpa1g.h₀ = w0g := rfl
        have h2 : (hc3tNull R hp0).h₀ = p1V R (-(pA R (.rel5S 3) rfl)) + hp0.h₀ * p1V R (ag R) := rfl
        rw [h1, h2]; dsimp only [w0g, z0_0, z0_1]
        simp only [p1V_neg, add_mul, sub_mul, mul_add, mul_sub, mul_neg, neg_mul, mul_assoc]; abel⟩
  -- Step 6: `r6_2` from `y1 4, y0 4` vs `Wr2I` + `hInfMu` + `fork3_cancel_PQ_m1`.
  let b1_r62 := p1V R (ar6 R 2) - hw2.h₁ * p1V R (at_ R) + hp0.h₁ * p1V R (ag R) +
    ((hc3Null R hp0).h₁ * U.dInf + p1V R (aiota1 R) * U.lam3) * p1V R (at_ R)
  let b0_r62 := p1V R (pA R (.rel6S 3) rfl) + hw2.h₀ * p1V R (at_ R) - hp0.h₀ * p1V R (ag R) -
    ((hc3Null R hp0).h₀ * U.dInf + p1V R (aiota01 R) * U.lam2 + p1V R (aiotaRX R) * U.lam3) * p1V R (at_ R)
  have hb1_t : VSpec R 1 4 (-1) ((hc3Null R hp0).h₁ * U.dInf + p1V R (aiota1 R) * U.lam3) :=
    ((hc3Null R hp0).h₁_spec.mul U.dInf_spec |>.cast_deg (by change (0 : ℤ) - 1 + 0 = -1; rfl)).add
      ((VSpec.ofC0 (c0_iota1 R)).mul U.lam3_spec |>.cast_deg (by change (0 : ℤ) + -1 = -1; rfl))
  have hb0_t : VSpec R 0 4 (-2) ((hc3Null R hp0).h₀ * U.dInf + p1V R (aiota01 R) * U.lam2 + p1V R (aiotaRX R) * U.lam3) :=
    (((hc3Null R hp0).h₀_spec.mul U.dInf_spec |>.cast_deg (by change (0 : ℤ) - 2 + 0 = -2; rfl)).add
      ((VSpec.ofC0 (c0_iota01 R)).mul U.lam2_spec |>.cast_deg (by change (0 : ℤ) + -2 = -2; rfl))).add
      ((VSpec.ofHS (HasSpec.ofLabel R .iotaRX rfl)).mul U.lam3_spec |>.cast_deg (by change (-1 : ℤ) + -1 = -2; rfl))
  have hb1_r62_s : VSpec R 1 5 (-1) b1_r62 :=
    (((VSpec.ofHS (HasSpec.ofLabel R (.rel6 2) rfl)).sub (hw2.h₁_spec.mul ht.spec)).add (hp0.h₁_spec.mul hg.spec)).add
      (hb1_t.mul ht.spec)
  have hb0_r62_s : VSpec R 0 5 (-2) b0_r62 :=
    (((VSpec.ofHS (HasSpec.ofLabel R (.rel6S 3) rfl)).add (hw2.h₀_spec.mul ht.spec)).sub (hp0.h₀_spec.mul hg.spec)).sub
      (hb0_t.mul ht.spec)
  let e1_mu' := y1 0 * U.lam2 - y1 1 * U.lam3 + p1V R (pa1 R) * hInfMu R U
  let e0_mu' := y0 0 * U.lam2 - y0 1 * U.lam3 + p1V R (spa2 R) * hInfMu R U
  have he1_mu'_s : VSpec R 1 4 (-2) e1_mu' :=
    ((hy1s0.mul U.lam2_spec |>.cast_deg (by ring)).sub (hy1s1.mul U.lam3_spec |>.cast_deg (by ring))).add
      (hpa1.spec.mul (hInfMu_spec R U) |>.cast_deg (by ring))
  have he0_mu'_s : VSpec R 0 4 (-3) e0_mu' :=
    ((hy0s0.mul U.lam2_spec |>.cast_deg (by ring)).sub (hy0s1.mul U.lam3_spec |>.cast_deg (by ring))).add
      (hspa2.mul (hInfMu_spec R U) |>.cast_deg (by ring))
  have hde1_mu' : (vAlg R).d e1_mu' =
      (y1 0 * p1V R (avR R 3) + y1 1 * p1V R (av R 2) + p1V R (pa1 R) * hInfKv' R) -
      (y1 0 * p1V R (acR R 4) + y1 1 * p1V R (ac R 3) + p1V R (pa1 R) * hInfKc' R) * U.dInf -
      p1V R (aiota1 R) * U.lam3 := by
    dsimp only [e1_mu']
    rw [vd_add, vd_sub, vd_mul0 R hy1s0.mem, hdy1_0, U.d_lam2,
      vd_mul_m1 R hy1s1.mem, hdy1_1, U.d_lam3,
      vd_mul0_cl R hpa1.spec.mem hpa1.closed, hInfMu_d R U]
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, mul_assoc]; abel
  have hde0_mu' : (vAlg R).d e0_mu' =
      -(y0 0 * p1V R (avR R 3) + y0 1 * p1V R (av R 2) + p1V R (spa2 R) * hInfKv' R) +
      (y0 0 * p1V R (acR R 4) + y0 1 * p1V R (ac R 3) + p1V R (spa2 R) * hInfKc' R) * U.dInf -
      p1V R (aiota01 R) * U.lam2 - p1V R (aiotaRX R) * U.lam3 + p1V R (xP R) * e1_mu' := by
    dsimp only [e0_mu', e1_mu']
    rw [vd_add, vd_sub, vd_mul_m1 R hy0s0.mem, hdy0_0, U.d_lam2,
      vd_mul_m2 R hy0s1.mem, hdy0_1, U.d_lam3,
      vd_mul_m1 R hspa2.mem, hd_spa2, hInfMu_d R U]
    dsimp only [h0_1]
    simp only [p1V_neg, mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, mul_assoc]; abel
  have hd_w1g_c3 : (vAlg R).d ((hc3Null R hp0).h₁ -
      (y1 0 * p1V R (acR R 4) + y1 1 * p1V R (ac R 3) + p1V R (pa1 R) * hInfKc' R)) = 0 := by
    rw [vd_sub, (hc3Null R hp0).dh₁, vd_add, vd_add, vd_mul0 R hy1s0.mem,
      vd_mul_rcl R hy1s1.mem (VClosed0.ofC0 (c0_ac R 3)).closed,
      vd_mul0_cl R hpa1.spec.mem hpa1.closed, hInfKc'_d, hdy1_0, hdy1_1, p1V_d, dp_pA]
    simp only [p1LabelBoundary, c3i, p1V_mul, mul_add, add_mul, sub_mul, mul_neg, neg_mul, mul_assoc]; abel
  -- Pull `cancelG_dp1 + cancelT_dp1` back across `t` via `tInv` / `tHomR`!
  let δc3_1 : (vAlg R).A := (hc3Null R hp0).h₁ -
    (y1 0 * p1V R (acR R 4) + y1 1 * p1V R (ac R 3) + p1V R (pa1 R) * hInfKc' R)
  let δc3_0 : (vAlg R).A := -((hc3Null R hp0).h₀ -
    (-y0 0 * p1V R (acR R 4) - y0 1 * p1V R (ac R 3) - p1V R (spa2 R) * hInfKc' R))
  have hδc3_1_s : VSpec R 1 4 (-1) δc3_1 := (hc3Null R hp0).h₁_spec.sub hm1_s
  have hδc3_0_s : VSpec R 0 4 (-2) δc3_0 := ((hc3Null R hp0).h₀_spec.sub hm0_s).neg
  have hd_δc3_0 : (vAlg R).d δc3_0 = p1V R (xP R) * δc3_1 := by
    dsimp only [δc3_0, δc3_1]
    rw [vd_neg, vd_sub, (hc3Null R hp0).dh₀, vd_sub, vd_sub, vd_mul_m1 R hy0s0.neg.mem, vd_neg,
      vd_mul_rcl R hy0s1.mem (VClosed0.ofC0 (c0_ac R 3)).closed,
      vd_mul_m1 R hspa2.mem, hd_spa2, hInfKc'_d, p1V_d, dp_pA, hdy0_0, hdy0_1]
    dsimp only [h0_1]
    simp only [p1LabelBoundary, sc3i, p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_add, mul_sub,
      add_mul, sub_mul, neg_mul, mul_neg, mul_assoc]; abel
  let δc3t_p : PNullAt R 5 (p1V R (xP R)) (-1) (δc3_1 * p1V R (at_ R)) (δc3_0 * p1V R (at_ R)) :=
    ⟨-(cancelT_dp1 R (hc3tNull R hp0)) - cancelG_dp1 R hpa1g,
     cancelT_dp0 R (hc3tNull R hp0) + cancelG_dp0 R hpa1g,
     (cancelT_dp1_spec R (VSpec.ofC0 (c0_c3i R)) _).neg.sub (cancelG_dp1_spec R hpa1.spec _),
     (cancelT_dp0_spec R (VSpec.ofHS (hs_sc3i R)) _).add (cancelG_dp0_spec R hspa2 _),
     by rw [vd_sub, vd_neg, htp1, hgp1]
        have h1 : (hc3tNull R hp0).h₁ = p1V R (ar5 R 3) + hp0.h₁ * p1V R (ag R) := rfl
        have h2 : hpa1g.h₁ = w1g := rfl
        rw [h1, h2, show hpa1g.cancelG hpa1.spec hspa2 hpa1.closed hd_spa2 = hp0 from rfl]
        dsimp only [δc3_1, hc3Null, w1g]
        simp only [sub_mul, add_mul, mul_add, mul_sub]; abel,
     by rw [vd_add, htp0, hgp0]
        have h1 : (hc3tNull R hp0).h₀ = p1V R (-(pA R (.rel5S 3) rfl)) + hp0.h₀ * p1V R (ag R) := rfl
        have h2 : hpa1g.h₀ = w0g := rfl
        rw [h1, h2, show hpa1g.cancelG hpa1.spec hspa2 hpa1.closed hd_spa2 = hp0 from rfl]
        dsimp only [δc3_0, hc3Null, w0g]; simp only [p1V_neg, neg_mul, mul_neg, sub_mul, add_mul, mul_sub, mul_add]; abel⟩
  let δc3_p := δc3t_p.cancelT hδc3_1_s hδc3_0_s hd_w1g_c3 hd_δc3_0
  let r62_c1 := -(y1 4 - Wr2I.w₁ + e1_mu' * p1V R (at_ R * aq0 R 2 * yQ R) -
    δc3_p.h₁ * (U.dInf * p1V R (at_ R * aq0 R 2 * yQ R)) +
    cancelG_dp1 R hpa1g * p1V R (aq0 R 2 * yQ R) -
    cancelG_dp1 R hpa1g * p1V R (aV R 3 * yQ R) +
    cancelG_dp1 R hpa1g * p1V R (aq1 R 2 * yQ R) -
    hp0.h₁ * p1V R (aEta R * aq1 R 2 * yQ R))
  let r62_c0 := y0 4 - Wr2I.w₀ + e0_mu' * p1V R (at_ R * aq0 R 2 * yQ R) +
    δc3_p.h₀ * (U.dInf * p1V R (at_ R * aq0 R 2 * yQ R)) +
    cancelG_dp0 R hpa1g * p1V R (aq0 R 2 * yQ R) -
    cancelG_dp0 R hpa1g * p1V R (aV R 3 * yQ R) +
    cancelG_dp0 R hpa1g * p1V R (aq1 R 2 * yQ R) +
    hp0.h₀ * p1V R (aEta R * aq1 R 2 * yQ R)
  have hr62_pq : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) (-1)
      (b1_r62 * p1V R (aq0 R 2 * yQ R)) (b0_r62 * p1V R (aq0 R 2 * yQ R)) := by
    have hD_tq0 : VClosed0 R 4 7 (U.dInf * p1V R (at_ R * aq0 R 2 * yQ R)) := hD0.mul htq0_2
    have hCG1_s := cancelG_dp1_spec R hpa1.spec hpa1g
    have hCG0_s := cancelG_dp0_spec R hspa2 hpa1g
    have h_eta_q1 : VSpec R 4 7 (-1) (p1V R (aEta R * aq1 R 2 * yQ R)) :=
      VSpec.ofHS (((hs_aEta R).mul (c0_aq1 R 2).spec).mul (c0_yQ R).spec)
    have hd_eta_q1 : (vAlg R).d (p1V R (aEta R * aq1 R 2 * yQ R)) =
        p1V R (ag R - at_ R) * p1V R (aq1 R 2 * yQ R) := by
      simp only [p1V_mul, mul_assoc]
      rw [vd_mul_rcl R (VSpec.ofHS (hs_aEta R)).mem (by rw [← p1V_mul]; exact hq1_2y.closed), p1V_d_eta, p1V_sub]
    refine ⟨y1 3 - Wr2I.k₁, y0 3 + Wr2I.k₀, r62_c1, r62_c0,
      hy1s3.sub Wr2I.k₁_spec, hy0s3.add Wr2I.k₀_spec,
      (((((((hy1s4.sub Wr2I.w₁_spec).add (he1_mu'_s.mul htq0_2.spec)).sub
        (δc3_p.h₁_spec.mul hD_tq0.spec)).add (hCG1_s.mul hq0_2y.spec)).sub
        (hCG1_s.mul hV3y.spec)).add (hCG1_s.mul hq1_2y.spec)).sub
        (hp0.h₁_spec.mul h_eta_q1)).neg,
      ((((((hy0s4.sub Wr2I.w₀_spec).add (he0_mu'_s.mul htq0_2.spec)).add
        (δc3_p.h₀_spec.mul hD_tq0.spec)).add (hCG0_s.mul hq0_2y.spec)).sub
        (hCG0_s.mul hV3y.spec)).add (hCG0_s.mul hq1_2y.spec)).add
        (hp0.h₀_spec.mul h_eta_q1),
      by rw [vd_sub, hdy1_3, Wr2I.dk₁]
         change hr2.b₁ + 0 + 0 - 0 + 0 - _ = 0; rw [hr2_b1]; abel,
      by rw [vd_add, hdy0_3, Wr2I.dk₀]
         change -(hr2.b₀ + 0 + 0 - 0 + 0 - _) + _ = _; rw [hr2_b0]; simp only [mul_sub]; abel,
      by dsimp only [r62_c1]
         rw [vd_neg, vd_sub, vd_add, vd_sub, vd_add, vd_sub, vd_add, vd_sub,
           hdy1_4, Wr2I.dw₁, vd_mul_rcl R he1_mu'_s.mem htq0_2.closed, hde1_mu',
           vd_mul_rcl R δc3_p.h₁_spec.mem hD_tq0.closed, δc3_p.dh₁,
           vd_mul_rcl R hCG1_s.mem hq0_2y.closed, vd_mul_rcl R hCG1_s.mem hV3y.closed,
           vd_mul_rcl R hCG1_s.mem hq1_2y.closed, hgp1,
           vd_mul_m1 R hp0.h₁_spec.mem, hp0.dh₁, hd_eta_q1]
         change _ = b1_r62 * _ + _
         dsimp only [b1_r62, h1_4, kV, δc3_1, w1g, hiota_vInf, hr5_3, hr6_2,
           heta_pa1, hr2, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofPNull,
           PNullAt.add, PNullAt.neg, PNullAt.ofPNull, PQNullAt.ofExactRight]
         simp only [psub1, hu2_1, vInfF', vInfH', uInfF, uInfH, p1V_add, p1V_sub, p1V_neg, p1V_mul,
           show hpa1g.h₁ = w1g from rfl,
           show (hc3tNull R hp0).h₁ = p1V R (ar5 R 3) + hp0.h₁ * p1V R (ag R) from rfl,
           show hpa1g.cancelG hpa1.spec hspa2 hpa1.closed hd_spa2 = hp0 from rfl]
         dsimp only [w1g, hc3Null]
         simp only [add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, mul_assoc]; abel,
      by dsimp only [r62_c0, r62_c1]
         rw [vd_add, vd_add, vd_sub, vd_add, vd_add, vd_add, vd_sub,
           hdy0_4, Wr2I.dw₀, vd_mul_rcl R he0_mu'_s.mem htq0_2.closed, hde0_mu',
           vd_mul_rcl R δc3_p.h₀_spec.mem hD_tq0.closed, δc3_p.dh₀,
           vd_mul_rcl R hCG0_s.mem hq0_2y.closed, vd_mul_rcl R hCG0_s.mem hV3y.closed,
           vd_mul_rcl R hCG0_s.mem hq1_2y.closed, hgp0,
           vd_mul_m2 R hp0.h₀_spec.mem, hp0.dh₀, hd_eta_q1]
         dsimp only [b0_r62, h0_4, h0_3, kV, δc3_0, w0g, hiota_vInf, hr5_3, hr6_2,
           heta_pa1, hr2, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofPNull,
           PNullAt.add, PNullAt.neg, PNullAt.ofPNull, PQNullAt.ofExactRight]
         simp only [psub0, hu2_0, vInfF', vInfH', uInfF, uInfH, p1V_add, p1V_sub, p1V_neg, p1V_mul,
           show hpa1g.h₀ = w0g from rfl,
           show (hc3tNull R hp0).h₀ = p1V R (-(pA R (.rel5S 3) rfl)) + hp0.h₀ * p1V R (ag R) from rfl,
           show hpa1g.cancelG hpa1.spec hspa2 hpa1.closed hd_spa2 = hp0 from rfl]
         dsimp only [w0g, hc3Null]
         simp only [p1V_neg, add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, mul_assoc]; abel⟩
  have hdb1_r62 : (vAlg R).d b1_r62 = 0 := by
    dsimp only [b1_r62]
    rw [vd_add, vd_add, vd_sub, p1V_d, dp_pA, vd_mul_rcl R hw2.h₁_spec.mem ht.closed, hw2.dh₁,
      vd_mul_rcl R hp0.h₁_spec.mem hg.closed, hp0.dh₁,
      vd_mul_rcl R hb1_t.mem ht.closed,
      vd_add, vd_mul_rcl R (hc3Null R hp0).h₁_spec.mem U.d_dInf, (hc3Null R hp0).dh₁,
      vd_mul0_cl R (VSpec.ofC0 (c0_iota1 R)).mem (VClosed0.ofC0 (c0_iota1 R)).closed, U.d_lam3]
    simp only [p1LabelBoundary, w2, c3i, p1V_add, p1V_sub, p1V_neg, p1V_mul,
      add_mul, sub_mul, mul_add, mul_sub, mul_assoc]; abel
  have hdb0_r62 : (vAlg R).d b0_r62 = p1V R (xP R) * b1_r62 := by
    dsimp only [b0_r62, b1_r62]
    rw [vd_sub, vd_sub, vd_add, p1V_d, dp_pA, vd_mul_rcl R hw2.h₀_spec.mem ht.closed, hw2.dh₀,
      vd_mul_rcl R hp0.h₀_spec.mem hg.closed, hp0.dh₀,
      vd_mul_rcl R hb0_t.mem ht.closed,
      vd_add, vd_add, vd_mul_rcl R (hc3Null R hp0).h₀_spec.mem U.d_dInf, (hc3Null R hp0).dh₀,
      vd_mul0_cl R (VSpec.ofC0 (c0_iota01 R)).mem (VClosed0.ofC0 (c0_iota01 R)).closed, U.d_lam2,
      vd_mul_m1 R (VSpec.ofHS (HasSpec.ofLabel R .iotaRX rfl)).mem, p1V_d, dp_pA, U.d_lam3]
    simp only [p1LabelBoundary, sw2, sc3i, p1V_add, p1V_sub, p1V_neg, p1V_mul,
      add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, mul_assoc]; abel
  obtain ⟨⟨r62_p, _⟩⟩ := fork3_cancel_PQ (isFork3_q0Inf R) hxP hb1_r62_s hb0_r62_s hdb1_r62 hdb0_r62 hr62_pq
  -- Step 7: `r2_diff` from `Wr2I` vs `z * rel2` + `fork3_cancel_PQ_m1`.
  let a1_r2d := (hw2.h₁ - z1_0 * p1V R (aaR R 3) - z1_1 * p1V R (aa R 2)) * p1V R (at_ R)
  let a0_r2d := -((hw2.h₀ + z0_0 * p1V R (aaR R 3) + z0_1 * p1V R (aa R 2)) * p1V R (at_ R))
  have ha1_r2d_s : VSpec R 1 5 (-1) a1_r2d :=
    ((hw2.h₁_spec.sub (hz1_0_s.mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 0 3) rfl)) |>.cast_deg (by ring))).sub
      (hz1_1_s.mul (VSpec.ofC0 (c0_aa R 2)) |>.cast_deg (by ring))).mul ht.spec
  have ha0_r2d_s : VSpec R 0 5 (-2) a0_r2d :=
    (((hw2.h₀_spec.add (hz0_0_s.mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 0 3) rfl)) |>.cast_deg (by ring))).add
      (hz0_1_s.mul (VSpec.ofC0 (c0_aa R 2)) |>.cast_deg (by ring))).mul ht.spec).neg
  let b1_r2d := Wr2I.k₁ - (z1_0 * p1V R (rel2R2 R) + z1_1 * p1V R (rel2R3 R))
  let b0_r2d := -(Wr2I.k₀ - (-z0_0 * p1V R (rel2R2 R) - z0_1 * p1V R (rel2R3 R) + p1V R (aiotaR0 R * ar2 R)))
  let c1_r2d := -(Wr2I.w₁ - (-z1_0 * p1V R (pA R .rel2S rfl) + z1_1 * p1V R (rel2C3 R)) +
    b2_d.h₁ * p1V R (aq1 R 2 * yQ R) - c3_d.h₁ * p1V R (aV R 3 * yQ R))
  let c0_r2d := Wr2I.w₀ - (-z0_0 * p1V R (pA R .rel2S rfl) + z0_1 * p1V R (rel2C3 R)) -
    b2_d.h₀ * p1V R (aq1 R 2 * yQ R) + c3_d.h₀ * p1V R (aV R 3 * yQ R)
  let hr2d_pq : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) (-1)
      (a1_r2d * p1V R (aq0 R 2 * yQ R)) (a0_r2d * p1V R (aq0 R 2 * yQ R)) :=
    ⟨b1_r2d, b0_r2d, c1_r2d, c0_r2d,
     Wr2I.k₁_spec.sub ((hz1_0_s.mul (VSpec.ofHS (hs_rel2R2 R)) |>.cast_deg (by ring)).add
       (hz1_1_s.mul (VSpec.ofC0 (c0_rel2R3 R)) |>.cast_deg (by ring))),
     (Wr2I.k₀_spec.sub (((hz0_0_s.neg.mul (VSpec.ofHS (hs_rel2R2 R)) |>.cast_deg (by ring)).sub
       (hz0_1_s.mul (VSpec.ofC0 (c0_rel2R3 R)) |>.cast_deg (by ring))).add
       (VSpec.ofHS ((HasSpec.ofLabel R .iotaR0 rfl).mul (HasSpec.ofLabel R .rel2 rfl))))).neg,
     (((Wr2I.w₁_spec.sub ((hz1_0_s.neg.mul (VSpec.ofHS (HasSpec.ofLabel R .rel2S rfl)) |>.cast_deg (by ring)).add
       (hz1_1_s.mul (VSpec.ofHS (hs_rel2C3 R))))).add
       (b2_d.h₁_spec.mul hq1_2y.spec)).sub (c3_d.h₁_spec.mul hV3y.spec)).neg,
     ((Wr2I.w₀_spec.sub ((hz0_0_s.neg.mul (VSpec.ofHS (HasSpec.ofLabel R .rel2S rfl)) |>.cast_deg (by ring)).add
       (hz0_1_s.mul (VSpec.ofHS (hs_rel2C3 R))))).sub
       (b2_d.h₀_spec.mul hq1_2y.spec)).add (c3_d.h₀_spec.mul hV3y.spec),
     by dsimp only [b1_r2d]
        rw [vd_sub, Wr2I.dk₁, vd_add, vd_mul0_cl R hz1_0_s.mem hdz1_0, p1V_d, d_rel2R2,
          vd_mul_rcl R hz1_1_s.mem (VClosed0.ofC0 (c0_rel2R3 R)).closed, hdz1_1, ← aiota1_mul_rel2R3]
        simp only [p1V_mul, sub_mul, mul_assoc]; abel,
     by dsimp only [b0_r2d, b1_r2d]
        rw [vd_neg, vd_sub, Wr2I.dk₀, vd_add, vd_sub, vd_mul_m1 R hz0_0_s.neg.mem, vd_neg, hdz0_0, p1V_d, d_rel2R2,
          vd_mul_rcl R hz0_1_s.mem (VClosed0.ofC0 (c0_rel2R3 R)).closed, hdz0_1, p1V_d,
          show p1V R (dP1 R (aiotaR0 R * ar2 R)) = p1V R (rel2I_D0 R) - p1V R (aiota01 R * rel2R2 R) +
            p1V R (aiotaRX R * rel2R3 R) by rw [rel2I_D0_decomp]; simp only [p1V_add, p1V_sub]; abel]
        simp only [p1V_mul, add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, mul_assoc]; abel,
     by dsimp only [c1_r2d, a1_r2d, b1_r2d]
        rw [vd_neg, vd_sub, vd_add, vd_sub, Wr2I.dw₁, vd_add,
          vd_mul0_cl R hz1_0_s.neg.mem (by rw [vd_neg, hdz1_0, neg_zero]), p1V_d, d_rel2S_decomp,
          vd_mul_m1 R hz1_1_s.mem, hdz1_1, p1V_d, d_rel2C3,
          vd_mul_rcl R b2_d.h₁_spec.mem hq1_2y.closed, b2_d.dh₁,
          vd_mul_rcl R c3_d.h₁_spec.mem hV3y.closed, c3_d.dh₁]
        simp only [← aiota1_mul_rel2C3, p1V_add, p1V_sub, p1V_mul, add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, mul_assoc]; abel,
     by dsimp only [c0_r2d, c1_r2d, a0_r2d, b0_r2d]
        rw [vd_add, vd_sub, vd_sub, Wr2I.dw₀, vd_add,
          vd_mul_m1 R hz0_0_s.neg.mem, vd_neg, hdz0_0, p1V_d, d_rel2S_decomp,
          vd_mul_m2 R hz0_1_s.mem, hdz0_1, p1V_d, d_rel2C3,
          vd_mul_rcl R b2_d.h₀_spec.mem hq1_2y.closed, b2_d.dh₀,
          vd_mul_rcl R c3_d.h₀_spec.mem hV3y.closed, c3_d.dh₀]
        simp only [rel2Inf_c0_decomp, p1V_add, p1V_sub, p1V_mul, add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, mul_assoc]; abel⟩
  have hda1_r2d : (vAlg R).d a1_r2d = 0 := by
    dsimp only [a1_r2d]
    rw [vd_mul_rcl R ((hw2.h₁_spec.sub (hz1_0_s.mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 0 3) rfl)) |>.cast_deg (by ring))).sub
      (hz1_1_s.mul (VSpec.ofC0 (c0_aa R 2)) |>.cast_deg (by ring))).mem ht.closed,
      vd_sub, vd_sub, hw2.dh₁, vd_mul0_cl R hz1_0_s.mem hdz1_0, p1V_d, dp_pA,
      vd_mul_rcl R hz1_1_s.mem (VClosed0.ofC0 (c0_aa R 2)).closed, hdz1_1]
    simp only [p1LabelBoundary, w2, aa, p1V_mul, sub_mul, mul_assoc]; abel
  have hda0_r2d : (vAlg R).d a0_r2d = p1V R (xP R) * a1_r2d := by
    dsimp only [a0_r2d, a1_r2d]
    rw [vd_neg, vd_mul_rcl R ((hw2.h₀_spec.add (hz0_0_s.mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 0 3) rfl)) |>.cast_deg (by ring))).add
      (hz0_1_s.mul (VSpec.ofC0 (c0_aa R 2)) |>.cast_deg (by ring))).mem ht.closed,
      vd_add, vd_add, hw2.dh₀, vd_mul_m1 R hz0_0_s.mem, hdz0_0, p1V_d, dp_pA,
      vd_mul_rcl R hz0_1_s.mem (VClosed0.ofC0 (c0_aa R 2)).closed, hdz0_1]
    simp only [p1LabelBoundary, sw2, p1V_sub, p1V_mul, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]; abel
  obtain ⟨r2d_w⟩ := fork3_cancel_PQ_m1 R (isFork3_q0Inf R) hxP ha1_r2d_s ha0_r2d_s hda1_r2d hda0_r2d hr2d_pq
  -- Assemble `D, H, R4, I, U, R6`.
  let I_inf : PredInfData R := ⟨hp0, hq1, hu2, hw2, hw1, hm, hz⟩
  let D : PredData R := ⟨D₀.zero, I_inf⟩
  let I : PredIotaData R D :=
    ⟨I₀.r20, Wr2I,
     Wr2IL_raw.congr
      (by dsimp only [hw1_pq, hu1_q1, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofQNull,
            PNullAt.ofPNull, PQNullAt.ofPNull]; abel)
      (by dsimp only [hw1_pq, hu1_q1, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofQNull,
            PNullAt.ofPNull, PQNullAt.ofPNull]; abel)
      (by dsimp only [hw1_pq, hu1_q1, hD_null, hc2tNull, PQNullAt.congr, PQNullAt.add, PQNullAt.sub,
            PQNullAt.ofQNull, PNullAt.ofPNull, PQNullAt.ofPNull, PQWitness.toPNullB]
          simp only [p1V_mul, mul_assoc]; abel)
      (by dsimp only [hw1_pq, hu1_q1, hD_null, hc2tNull, PQNullAt.congr, PQNullAt.add, PQNullAt.sub,
            PQNullAt.ofQNull, PNullAt.ofPNull, PQNullAt.ofPNull, PQWitness.toPNullB]
          simp only [p1V_neg, p1V_mul, neg_mul, mul_assoc]; abel),
     I₀.r70, I₀.r70L,
     Wr7I_raw.congr
      (by dsimp only [hu_pa_pq, heta_pb1, PQNullAt.congr, PQNullAt.sub, PQNullAt.ofExactRight]; abel)
      (by dsimp only [hu_pa_pq, heta_pb1, PQNullAt.congr, PQNullAt.sub, PQNullAt.ofExactRight]; abel)
      (by dsimp only [hu_pa_pq, heta_pb1, PQNullAt.congr, PQNullAt.sub, PQNullAt.ofExactRight, I_inf, D]
          simp only [hu2_1, p1V_mul, add_mul, mul_assoc]; abel)
      (by dsimp only [hu_pa_pq, heta_pb1, PQNullAt.congr, PQNullAt.sub, PQNullAt.ofExactRight, I_inf, D]
          simp only [hu2_0, p1V_mul, add_mul, mul_assoc]; abel)⟩
  let R6 : PredRel6Data R D I U :=
    ⟨z1_0, z1_1, z0_0, z0_1, hz1_0_s, hz1_1_s, hz0_0_s, hz0_1_s,
     hdz1_0, hdz1_1, hdz0_0, hdz0_1, r62_p, r6_1_w, b2_d, c3_d, r2d_w⟩
  exact ⟨⟨D,
    ⟨H₀.qp0, WqpI_raw.congr
      (by dsimp only [hqpI_pq, PQNullAt.congr, PQNullAt.sub, PNullAt.ofPNull, PQNullAt.ofPNull, I_inf, D]; abel)
      (by dsimp only [hqpI_pq, PQNullAt.congr, PQNullAt.sub, PNullAt.ofPNull, PQNullAt.ofPNull, I_inf, D]; abel)
      (by dsimp only [hqpI_pq, PQNullAt.congr, PQNullAt.sub, PNullAt.ofPNull, PQNullAt.ofPNull, I_inf, D])
      (by dsimp only [hqpI_pq, PQNullAt.congr, PQNullAt.sub, PNullAt.ofPNull, PQNullAt.ofPNull, I_inf, D])⟩,
    ⟨R4₀.r40, Wr4I_raw.congr
      (by dsimp only [hZ_pq, hN_q1, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofQNull, PNullAt.ofPNull, PQNullAt.ofPNull, I_inf, D]; simp only [sub_zero, add_zero, sub_neg_eq_add, mul_assoc])
      (by dsimp only [hZ_pq, hN_q1, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofQNull, PNullAt.ofPNull, PQNullAt.ofPNull, I_inf, D]; simp only [sub_zero, add_zero, sub_neg_eq_add, mul_assoc])
      (by dsimp only [hZ_pq, hN_q1, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofQNull, PNullAt.ofPNull, PQNullAt.ofPNull, I_inf, D]; simp only [sub_neg_eq_add, p1V_mul, mul_assoc])
      (by dsimp only [hZ_pq, hN_q1, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofQNull, PNullAt.ofPNull, PQNullAt.ofPNull, I_inf, D]; simp only [sub_neg_eq_add, p1V_mul, mul_assoc])⟩,
    ⟨I, R6⟩⟩⟩

/-- Existence of a fully compatible `(D, H, R4, I, U, R6)` tuple over `vAlg R := p1LocV R true`. -/
theorem exists_predAllData :
    Nonempty (Σ' D : PredData R,
      PredHData R D × PredRel4Data R D ×
        (Σ' I : PredIotaData R D, Σ' U : PredNuInfData R, PredRel6Data R D I U)) := by
  obtain ⟨U⟩ := exists_predNuInfData R
  obtain ⟨⟨D, H, R4, I, R6⟩⟩ := exists_predAllData_of R U
  exact ⟨⟨D, H, R4, I, U, R6⟩⟩

end Rel6Data

end IntegralARC.ProjectiveLine
