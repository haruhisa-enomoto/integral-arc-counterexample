/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredRel

/-! # Compatible 2-cell data for `ι̃`, `rel5̃`, and `rel7̃` (Proposition 3.9, Step 4)

Extends `exists_predHRData` (`PredRel.lean`) to `exists_predFullData`, producing a compatible tuple
`(D, H, R4, I)` where `I : PredIotaData R D` records the six `PQWitness` 2-cell nullhomotopies
needed to divide `rel2` and `rel7` at `0` and `∞` (including the double-point linear coefficients):
- `r20` (`rel2|_0`),
- `r2I` (`rel2|_∞`) and `r2IL` (linear coefficient `rel2I_lin_path` at `∞`),
- `r70` (`rel7|_0`) and `r70L` (linear coefficient `rel7Z_lin_path` at `0`),
- `r7I` (`rel7|_∞ - qp|_∞`).

Also exports the explicit `PNullAt` witnesses `hc2_null`, `hc3_null` for `c2i = ι₁ c₂` and
`c3i = ι₁ c₃` at `∞` (from `rel5 2`, `rel5 3`, and `D.inf.p0`), together with the generic
`cancelT` coherence 2-cells `cancelT_dp1`, `cancelT_dp0`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

section Helpers

variable (R : Type) [CommRing R]

private lemma np0_i : ((Int.negOnePow 0 : ℤˣ) : ℤ) = 1 := by decide

/-- Convenience `PQWitness` builder via `fork3_cancel_PQ_full` followed by `cancelT`. -/
theorem fork3_cancel_PQ_T_full {k : Fin 10 ⊕ Fin 2} {fQ sQ : PA R}
    (hk : IsFork3Test R k fQ sQ) {sP x₁ x₀ : (vAlg R).A} (hsP : VClosed0 R 0 1 sP)
    (hx₁ : VSpec R 1 4 0 x₁) (hx₀ : VSpec R 0 4 (-1) x₀)
    (hdx₁ : (vAlg R).d x₁ = 0) (hdx₀ : (vAlg R).d x₀ = sP * x₁)
    (hfQ : VClosed0 R 5 7 (p1V R fQ))
    (h : PQNullAt R sP (p1V R sQ) 0 (x₁ * p1V R (at_ R) * p1V R fQ) (x₀ * p1V R (at_ R) * p1V R fQ)) :
    Nonempty (Σ' p : PNullAt R 4 sP 0 x₁ x₀,
      PQWitness R sP (p1V R sQ) h.b₁ h.b₀
        (h.c₁ - p.h₁ * (p1V R (at_ R) * p1V R fQ))
        (h.c₀ - p.h₀ * (p1V R (at_ R) * p1V R fQ))) := by
  have ht := VClosed0.ofC0 (c0_t (withPin := true) R)
  obtain ⟨⟨p5, W5⟩⟩ := fork3_cancel_PQ_full hk hsP (hx₁.mul ht.spec) (hx₀.mul ht.spec)
    (vd_mul_cl R hx₁.mem hdx₁ ht.closed)
    (by rw [vd_mul_rcl R hx₀.mem ht.closed, hdx₀, mul_assoc]) h
  obtain ⟨W⟩ := fork3_cancel_PQ_right_full ht hfQ hx₁ hx₀ hdx₁ hdx₀
    ⟨tInv_spec R, tInv_d R⟩ (tHomL_spec R) (tInv_mul_t R) (tHomR_spec R) (t_mul_tInv R)
    (tHom2_spec R) (tHom2_d R) p5 W5
  exact ⟨⟨p5.cancelT hx₁ hx₀ hdx₁ hdx₀, W⟩⟩

/-- Convenience `PQWitness` builder via `fork3_cancel_PQ_full` followed by `cancelG`. -/
theorem fork3_cancel_PQ_G_full {k : Fin 10 ⊕ Fin 2} {fQ sQ : PA R}
    (hk : IsFork3Test R k fQ sQ) {sP x₁ x₀ : (vAlg R).A} (hsP : VClosed0 R 0 1 sP)
    (hx₁ : VSpec R 1 4 0 x₁) (hx₀ : VSpec R 0 4 (-1) x₀)
    (hdx₁ : (vAlg R).d x₁ = 0) (hdx₀ : (vAlg R).d x₀ = sP * x₁)
    (hfQ : VClosed0 R 5 7 (p1V R fQ))
    (h : PQNullAt R sP (p1V R sQ) 0 (x₁ * p1V R (ag R) * p1V R fQ) (x₀ * p1V R (ag R) * p1V R fQ)) :
    Nonempty (Σ' p : PNullAt R 4 sP 0 x₁ x₀,
      PQWitness R sP (p1V R sQ) h.b₁ h.b₀
        (h.c₁ - p.h₁ * (p1V R (ag R) * p1V R fQ))
        (h.c₀ - p.h₀ * (p1V R (ag R) * p1V R fQ))) := by
  have hg := VClosed0.ofC0 (c0_g (withPin := true) R)
  obtain ⟨⟨p5, W5⟩⟩ := fork3_cancel_PQ_full hk hsP (hx₁.mul hg.spec) (hx₀.mul hg.spec)
    (vd_mul_cl R hx₁.mem hdx₁ hg.closed)
    (by rw [vd_mul_rcl R hx₀.mem hg.closed, hdx₀, mul_assoc]) h
  obtain ⟨W⟩ := fork3_cancel_PQ_right_full hg hfQ hx₁ hx₀ hdx₁ hdx₀
    ⟨tInv_spec R, tInv_d R⟩ (gHomL_spec R) (tInv_mul_g R) (gHomR_spec R) (g_mul_tInv R)
    (gHom2_spec R) (gHom2_d R) p5 W5
  exact ⟨⟨p5.cancelG hx₁ hx₀ hdx₁ hdx₀, W⟩⟩

/-- Coherence 2-cell comparing `p5.h₁` and `(p5.cancelT ...).h₁ * t`. -/
def cancelT_dp1 {sP x₁ x₀ : (vAlg R).A}
    (p5 : PNullAt R 5 sP 0 (x₁ * p1V R (at_ R)) (x₀ * p1V R (at_ R))) : (vAlg R).A :=
  p5.h₁ * tHomL R + x₁ * tHom2 R

/-- Coherence 2-cell comparing `p5.h₀` and `(p5.cancelT ...).h₀ * t`. -/
def cancelT_dp0 {sP x₁ x₀ : (vAlg R).A}
    (p5 : PNullAt R 5 sP 0 (x₁ * p1V R (at_ R)) (x₀ * p1V R (at_ R))) : (vAlg R).A :=
  -(p5.h₀ * tHomL R) + x₀ * tHom2 R

lemma cancelT_dp1_spec {sP x₁ x₀ : (vAlg R).A} (hx₁ : VSpec R 1 4 0 x₁)
    (p5 : PNullAt R 5 sP 0 (x₁ * p1V R (at_ R)) (x₀ * p1V R (at_ R))) :
    VSpec R 1 5 (-2) (cancelT_dp1 R p5) :=
  (p5.h₁_spec.mul (tHomL_spec R)).add ((hx₁.mul (tHom2_spec R)).cast_deg (by ring))

lemma cancelT_dp0_spec {sP x₁ x₀ : (vAlg R).A} (hx₀ : VSpec R 0 4 (-1) x₀)
    (p5 : PNullAt R 5 sP 0 (x₁ * p1V R (at_ R)) (x₀ * p1V R (at_ R))) :
    VSpec R 0 5 (-3) (cancelT_dp0 R p5) :=
  (p5.h₀_spec.mul (tHomL_spec R)).neg.add ((hx₀.mul (tHom2_spec R)).cast_deg (by ring))

lemma cancelT_dp1_d {sP x₁ x₀ : (vAlg R).A}
    (hx₁ : VSpec R 1 4 0 x₁) (hx₀ : VSpec R 0 4 (-1) x₀)
    (hdx₁ : (vAlg R).d x₁ = 0) (hdx₀ : (vAlg R).d x₀ = sP * x₁)
    (p5 : PNullAt R 5 sP 0 (x₁ * p1V R (at_ R)) (x₀ * p1V R (at_ R))) :
    (vAlg R).d (cancelT_dp1 R p5) =
      p5.h₁ - (p5.cancelT hx₁ hx₀ hdx₁ hdx₀).h₁ * p1V R (at_ R) := by
  dsimp only [cancelT_dp1, PNullAt.cancelT, PNullAt.cancelRight]
  rw [np0_i, one_zsmul, vd_add, vd_mul_m1 R p5.h₁_spec.mem, p5.dh₁, tInv_mul_t,
    vd_mul0_cl R hx₁.mem hdx₁, tHom2_d]
  simp only [mul_sub, sub_mul, p5.h₁_spec.right, mul_assoc]; abel

lemma cancelT_dp0_d {sP x₁ x₀ : (vAlg R).A}
    (hx₁ : VSpec R 1 4 0 x₁) (hx₀ : VSpec R 0 4 (-1) x₀)
    (hdx₁ : (vAlg R).d x₁ = 0) (hdx₀ : (vAlg R).d x₀ = sP * x₁)
    (p5 : PNullAt R 5 sP 0 (x₁ * p1V R (at_ R)) (x₀ * p1V R (at_ R))) :
    (vAlg R).d (cancelT_dp0 R p5) =
      p5.h₀ - (p5.cancelT hx₁ hx₀ hdx₁ hdx₀).h₀ * p1V R (at_ R) + sP * cancelT_dp1 R p5 := by
  dsimp only [cancelT_dp0, cancelT_dp1, PNullAt.cancelT, PNullAt.cancelRight]
  rw [np0_i, one_zsmul, vd_add, vd_neg, vd_mul_m2 R p5.h₀_spec.mem, p5.dh₀, tInv_mul_t,
    vd_mul_m1 R hx₀.mem, hdx₀, tHom2_d]
  simp only [mul_sub, sub_mul, mul_add, add_mul, p5.h₀_spec.right, mul_assoc]; abel

/-- Explicit `c2i * t` nullhomotopy at `∞` from `rel5 2` and `rel5S 2`. -/
def hc2tNull : PNullAt R 5 (p1V R (xP R)) 0
    (p1V R (c2i R) * p1V R (at_ R)) (p1V R (sc2i R) * p1V R (at_ R)) where
  h₁ := p1V R (ar5 R 2)
  h₀ := p1V R (-(pA R (.rel5S 2) rfl))
  h₁_spec := VSpec.ofHS (HasSpec.ofLabel R (.rel5 2) rfl)
  h₀_spec := VSpec.ofHS (HasSpec.ofLabel R (.rel5S 2) rfl).neg
  dh₁ := by rw [p1V_d, dp_pA]; simp only [p1LabelBoundary, c2i, p1V_mul]
  dh₀ := by
    rw [p1V_d, map_neg, dp_pA]
    simp only [p1LabelBoundary, sc2i, p1V_add, p1V_sub, p1V_neg, p1V_mul,
      add_mul, sub_mul, neg_mul, mul_assoc]; abel

/-- Explicit `c2i` nullhomotopy at `∞` obtained by cancelling `t` from `hc2tNull`. -/
def hc2Null : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (c2i R)) (p1V R (sc2i R)) :=
  (hc2tNull R).cancelT (VSpec.ofC0 (c0_c2i R)) (VSpec.ofHS (hs_sc2i R))
    (VClosed0.ofC0 (c0_c2i R)).closed (by rw [p1V_d, d_sc2i, p1V_mul])

/-- Explicit `c3i * t` nullhomotopy at `∞` from `rel5 3`, `rel5S 3`, and `hp0 : PNullAt pa1 spa2`. -/
def hc3tNull (hp0 : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (pa1 R)) (p1V R (spa2 R))) :
    PNullAt R 5 (p1V R (xP R)) 0
      (p1V R (c3i R) * p1V R (at_ R)) (p1V R (sc3i R) * p1V R (at_ R)) where
  h₁ := p1V R (ar5 R 3) + hp0.h₁ * p1V R (ag R)
  h₀ := p1V R (-(pA R (.rel5S 3) rfl)) + hp0.h₀ * p1V R (ag R)
  h₁_spec := (VSpec.ofHS (HasSpec.ofLabel R (.rel5 3) rfl)).add
    (hp0.h₁_spec.mul (VSpec.ofC0 (c0_g R)))
  h₀_spec := (VSpec.ofHS (HasSpec.ofLabel R (.rel5S 3) rfl).neg).add
    (hp0.h₀_spec.mul (VSpec.ofC0 (c0_g R)))
  dh₁ := by
    have hg := VClosed0.ofC0 (c0_g (withPin := true) R)
    rw [vd_add, p1V_d, dp_pA, vd_mul_rcl R hp0.h₁_spec.mem hg.closed, hp0.dh₁]
    simp only [p1LabelBoundary, c3i, p1V_sub, p1V_mul]; abel
  dh₀ := by
    have hg := VClosed0.ofC0 (c0_g (withPin := true) R)
    rw [vd_add, p1V_d, map_neg, dp_pA, vd_mul_rcl R hp0.h₀_spec.mem hg.closed, hp0.dh₀]
    simp only [p1LabelBoundary, sc3i, p1V_add, p1V_sub, p1V_neg, p1V_mul,
      add_mul, sub_mul, mul_add, neg_mul, mul_assoc]; abel

/-- Explicit `c3i` nullhomotopy at `∞` obtained by cancelling `t` from `hc3tNull`. -/
def hc3Null (hp0 : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (pa1 R)) (p1V R (spa2 R))) :
    PNullAt R 4 (p1V R (xP R)) 0 (p1V R (c3i R)) (p1V R (sc3i R)) :=
  (hc3tNull R hp0).cancelT (VSpec.ofC0 (c0_c3i R)) (VSpec.ofHS (hs_sc3i R))
    (VClosed0.ofC0 (c0_c3i R)).closed (by rw [p1V_d, d_sc3i, p1V_mul])

/-- `PNullAt` constructor for a difference `x - y` from two `PNullAt`s. -/
def PNullAt.sub' {r : Fin 8} {sP x₁ x₀ y₁ y₀ : (vAlg R).A} {m : ℤ}
    (hx : PNullAt R r sP m x₁ x₀) (hy : PNullAt R r sP m y₁ y₀) :
    PNullAt R r sP m (x₁ - y₁) (x₀ - y₀) where
  h₁ := hx.h₁ - hy.h₁; h₀ := hx.h₀ - hy.h₀
  h₁_spec := hx.h₁_spec.sub hy.h₁_spec; h₀_spec := hx.h₀_spec.sub hy.h₀_spec
  dh₁ := by rw [vd_sub, hx.dh₁, hy.dh₁]
  dh₀ := by rw [vd_sub, hx.dh₀, hy.dh₀, mul_sub]; abel

/-- `PQWitness` negation. -/
def PQWitness.neg {sP sQ b₁ b₀ c₁ c₀ : (vAlg R).A}
    (h : PQWitness R sP sQ b₁ b₀ c₁ c₀) :
    PQWitness R sP sQ (-b₁) (-b₀) (-c₁) (-c₀) where
  k₁ := -h.k₁; k₀ := -h.k₀; w₁ := -h.w₁; w₀ := -h.w₀
  k₁_spec := h.k₁_spec.neg; k₀_spec := h.k₀_spec.neg
  w₁_spec := h.w₁_spec.neg; w₀_spec := h.w₀_spec.neg
  dk₁ := by rw [vd_neg, h.dk₁]
  dk₀ := by rw [vd_neg, h.dk₀, mul_neg]; abel
  dw₁ := by rw [vd_neg, h.dw₁, neg_mul]; abel
  dw₀ := by rw [vd_neg, h.dw₀, neg_mul, mul_neg]; abel

private lemma qNull_congr_h₆ {l : Fin 8} {sQ x y : (vAlg R).A} {m : ℤ}
    (q : QNullAt R l sQ m x) (h : x = y) : (q.congr h).h₆ = q.h₆ := by subst h; rfl

private lemma qNull_congr_h₇ {l : Fin 8} {sQ x y : (vAlg R).A} {m : ℤ}
    (q : QNullAt R l sQ m x) (h : x = y) : (q.congr h).h₇ = q.h₇ := by subst h; rfl

private lemma pNull_congr_h₁ {r : Fin 8} {sP x₁ x₀ y₁ y₀ : (vAlg R).A} {m : ℤ}
    (p : PNullAt R r sP m x₁ x₀) (h₁ : x₁ = y₁) (h₀ : x₀ = y₀) : (p.congr h₁ h₀).h₁ = p.h₁ := by
  subst h₁; subst h₀; rfl

private lemma pNull_congr_h₀ {r : Fin 8} {sP x₁ x₀ y₁ y₀ : (vAlg R).A} {m : ℤ}
    (p : PNullAt R r sP m x₁ x₀) (h₁ : x₁ = y₁) (h₀ : x₀ = y₀) : (p.congr h₁ h₀).h₀ = p.h₀ := by
  subst h₁; subst h₀; rfl

/-- `PQWitness.k₁, k₀` yield a `PNullAt R 6 sP 0 b₁ b₀`. -/
def PQWitness.toPNullB {sP sQ b₁ b₀ c₁ c₀ : (vAlg R).A}
    (h : PQWitness R sP sQ b₁ b₀ c₁ c₀) : PNullAt R 6 sP 0 b₁ b₀ where
  h₁ := h.k₁; h₀ := h.k₀
  h₁_spec := h.k₁_spec; h₀_spec := h.k₀_spec
  dh₁ := h.dk₁; dh₀ := h.dk₀

/-- `PQWitness` comparing `ofQNull (f₁, f₀) q` against `p.ofPNull z` when `p : PNullAt (f₁, f₀)`
and `q : QNullAt z`. -/
def PQWitness.ofPNullQNull {l : Fin 8} {sP sQ f₁ f₀ z : (vAlg R).A}
    (p : PNullAt R l sP 0 f₁ f₀) (q : QNullAt R l sQ 0 z) :
    PQWitness R sP sQ
      (-(f₁ * q.h₆)) (-(f₀ * q.h₆))
      (f₁ * q.h₇ - p.h₁ * z) (-(f₀ * q.h₇) - p.h₀ * z) where
  k₁ := -(p.h₁ * q.h₆)
  k₀ := -(p.h₀ * q.h₆)
  w₁ := p.h₁ * q.h₇
  w₀ := -(p.h₀ * q.h₇)
  k₁_spec := (p.h₁_spec.mul q.h₆_spec).neg.cast_deg (by ring)
  k₀_spec := (p.h₀_spec.mul q.h₆_spec).neg.cast_deg (by ring)
  w₁_spec := (p.h₁_spec.mul q.h₇_spec).cast_deg (by ring)
  w₀_spec := (p.h₀_spec.mul q.h₇_spec).neg.cast_deg (by ring)
  dk₁ := by rw [vd_neg, vd_mul_rcl R p.h₁_spec.mem q.dh₆, p.dh₁]
  dk₀ := by rw [vd_neg, vd_mul_rcl R p.h₀_spec.mem q.dh₆, p.dh₀, sub_mul, mul_neg, mul_assoc]; abel
  dw₁ := by rw [vd_mul_m1 R p.h₁_spec.mem, p.dh₁, q.dh₇, mul_sub, neg_mul, mul_assoc]; abel
  dw₀ := by
    rw [vd_neg, vd_mul_m2 R p.h₀_spec.mem, p.dh₀, q.dh₇]
    simp only [sub_mul, mul_sub, neg_mul, mul_assoc]; abel

/-- `PQWitness` built from a left-factor `(f₁, f₀)` times a `Q`-homotopy `(dq6, dq7)` with
`d dq6 = a6` and `d dq7 = a7 + dq6 * sQ`. -/
def PQWitness.ofLeftQShift {l : Fin 8} {sP sQ f₁ f₀ dq6 dq7 a6 a7 : (vAlg R).A}
    (hf₁ : VClosed0 R 1 l f₁) (hf₀ : VSpec R 0 l (-1) f₀) (hdf₀ : (vAlg R).d f₀ = sP * f₁)
    (hdq6_s : VSpec R l 6 (-1) dq6) (hdq7_s : VSpec R l 7 (-2) dq7)
    (hdq6 : (vAlg R).d dq6 = a6) (hdq7 : (vAlg R).d dq7 = a7 + dq6 * sQ) :
    PQWitness R sP sQ (f₁ * a6) (f₀ * a6) (-(f₁ * a7)) (f₀ * a7) where
  k₁ := f₁ * dq6
  k₀ := -(f₀ * dq6)
  w₁ := -(f₁ * dq7)
  w₀ := -(f₀ * dq7)
  k₁_spec := (hf₁.spec.mul hdq6_s).cast_deg (by ring)
  k₀_spec := (hf₀.mul hdq6_s).neg.cast_deg (by ring)
  w₁_spec := (hf₁.spec.mul hdq7_s).neg.cast_deg (by ring)
  w₀_spec := (hf₀.mul hdq7_s).neg.cast_deg (by ring)
  dk₁ := by rw [vd_mul0_cl R hf₁.spec.mem hf₁.closed, hdq6]
  dk₀ := by rw [vd_neg, vd_mul_m1 R hf₀.mem, hdf₀, hdq6, mul_assoc]; abel
  dw₁ := by rw [vd_neg, vd_mul0_cl R hf₁.spec.mem hf₁.closed, hdq7, mul_add, mul_assoc]; abel
  dw₀ := by rw [vd_neg, vd_mul_m1 R hf₀.mem, hdf₀, hdq7, mul_add, mul_neg, neg_mul, mul_assoc, mul_assoc]; abel

/-- Convenience: `PQWitness` shifting `f * (t * q.cancelT)` from `f * q4`. -/
def PQWitness.ofQCancelT {sP sQ f₁ f₀ x : (vAlg R).A}
    (hf₁ : VClosed0 R 1 4 f₁) (hf₀ : VSpec R 0 4 (-1) f₀) (hdf₀ : (vAlg R).d f₀ = sP * f₁)
    (hx : VSpec R 5 7 0 x) (hdx : (vAlg R).d x = 0)
    (q4 : QNullAt R 4 sQ 0 (p1V R (at_ R) * x)) :
    let q := q4.cancelT hx hdx
    PQWitness R sP sQ
      (f₁ * (p1V R (at_ R) * q.h₆ - q4.h₆))
      (f₀ * (p1V R (at_ R) * q.h₆ - q4.h₆))
      (-(f₁ * (p1V R (at_ R) * q.h₇ - q4.h₇)))
      (f₀ * (p1V R (at_ R) * q.h₇ - q4.h₇)) :=
  PQWitness.ofLeftQShift R hf₁ hf₀ hdf₀
    ((tHomR_spec R).mul q4.h₆_spec |>.cast_deg (by ring))
    (((tHomR_spec R).mul q4.h₇_spec).add (((tHom2_spec R).mul hx).cast_deg (by ring)))
    (by
      dsimp only [QNullAt.cancelT]
      rw [vd_mul_rcl R (tHomR_spec R).mem q4.dh₆, t_mul_tInv, sub_mul, q4.h₆_spec.left, mul_assoc])
    (by
      dsimp only [QNullAt.cancelT]
      rw [vd_add, vd_mul_m1 R (tHomR_spec R).mem, t_mul_tInv, q4.dh₇,
        vd_mul_rcl R (tHom2_spec R).mem hdx, tHom2_d]
      simp only [sub_mul, mul_sub, q4.h₇_spec.left, mul_assoc]; abel)

end Helpers

/-! ## Section 1: Explicit public path-algebra identity `rel7Z_lin_path` -/

section Rel7ZLin

variable (R : Type) [CommRing R]

abbrev r7zQ1 : PA R := aiota1 R * ab R 1
abbrev r7zQ0 : PA R :=
  aiotaR0 R * ab R 0 + aiota01 R * abR R 0 - aiotaRY R * ab R 1 - aiota00 R * abR R 1

abbrev r7zE1 : PA R := aiota1 R * ab R 2 * at_ R * aq0 R 0 + pb1 R * ag R * aq1 R 0
abbrev r7zE0 : PA R :=
  xP R * ar7_1 R +
  (aiotaR0 R * ab R 1 - aiota01 R * abR R 1 - aiotaRY R * ab R 2 - aiota00 R * abR R 2) * at_ R * aq0 R 0 +
  (aiotaR0 R * ab R 2 - aiota01 R * abR R 2 - aiota00 R * abR R 3) * at_ R * aq0 R 1 -
  aiota01 R * abR R 3 * at_ R * aq0 R 2 +
  aiotaRX R * dot3 R (ab R) (at_ R) (aq0 R) +
  aNR R true * ag R * aq1 R 1 - spb2 R * ag R * aq1 R 2 - spb1 R * ag R * aq1 R 0

abbrev r7zD1 : PA R := -(aiota1 R * ab R 2 * at_ R * aq0R R 0) - pb1 R * ag R * aq1R R 0
abbrev r7zD0 : PA R :=
  pA R (.rel7S true) rfl +
  (aiotaR0 R * ab R 1 - aiota01 R * abR R 1 - aiotaRY R * ab R 2 - aiota00 R * abR R 2) * at_ R * aq0R R 0 +
  (aiotaR0 R * ab R 2 - aiota01 R * abR R 2 - aiota00 R * abR R 3) * at_ R * aq0R R 1 -
  spb1 R * ag R * aq1R R 0

lemma c0_r7zQ1 : Closed0 (withPin := true) R 1 4 (r7zQ1 R) := (c0_iota1 R).mul (c0_ab R 1)

lemma hs_r7zQ0 : HasSpec (withPin := true) R 0 4 (-1) (r7zQ0 R) :=
  ((((HasSpec.ofLabel R .iotaR0 rfl).mul (c0_ab R 0).spec).add
    ((c0_iota01 R).spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl))).sub
    ((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 1).spec)).sub
    ((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl))

lemma d_r7zQ0 : dP1 (withPin := true) R (r7zQ0 R) = yP R * r7zQ1 R := by
  unfold r7zQ0 r7zQ1; simp only [map_add, map_sub]
  rw [dp_m_c0 R (HasSpec.ofLabel R .iotaR0 rfl) (c0_ab R 0).closed, dp_c0_m R (c0_iota01 R),
    dp_m_c0 R (HasSpec.ofLabel R .iotaRY rfl) (c0_ab R 1).closed, dp_c0_m R (c0_iota00 R)]
  simp only [dP1_pA, p1LabelBoundary, mul_sub, sub_mul, mul_assoc]; abel

lemma c0_r7zE1 : Closed0 (withPin := true) R 1 6 (r7zE1 R) :=
  (((c0_iota1 R).mul (c0_ab R 2)).mul (c0_t R) |>.mul (c0_aq0 R 0)).add
    (((c0_pb1 R).mul (c0_g R)).mul (c0_aq1 R 0))

lemma hs_r7zE0 : HasSpec (withPin := true) R 0 6 (-1) (r7zE0 R) := by
  have ht := (c0_t (withPin := true) R).spec; have hg := (c0_g (withPin := true) R).spec
  have hR0 := HasSpec.ofLabel (withPin := true) R .iotaR0 rfl
  have hRX := HasSpec.ofLabel (withPin := true) R .iotaRX rfl
  have hRY := HasSpec.ofLabel (withPin := true) R .iotaRY rfl
  have k1 := (((hR0.mul (c0_ab R 1).spec).sub ((c0_iota01 R).spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl))).sub
    (hRY.mul (c0_ab R 2).spec)).sub ((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))
  have k2 := ((hR0.mul (c0_ab R 2).spec).sub ((c0_iota01 R).spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))).sub
    ((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl))
  have hdot := ((((c0_ab (withPin := true) R 0).mul (c0_t R)).mul (c0_aq0 R 0)).add
    (((c0_ab (withPin := true) R 1).mul (c0_t R)).mul (c0_aq0 R 1))).add
    (((c0_ab (withPin := true) R 2).mul (c0_t R)).mul (c0_aq0 R 2))
  exact ((((((((c0_xP R).spec.mul (HasSpec.ofLabel R .rel7_1 rfl)).add
    ((k1.mul ht).mul (c0_aq0 R 0).spec)).add ((k2.mul ht).mul (c0_aq0 R 1).spec)).sub
    ((((c0_iota01 R).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).mul ht).mul (c0_aq0 R 2).spec)).add
    (hRX.mul hdot.spec)).add
    (((HasSpec.ofLabel R (.mnR 1 true) rfl).mul hg).mul (c0_aq1 R 1).spec)).sub
    (((hs_spb2 R).mul hg).mul (c0_aq1 R 2).spec)).sub
    (((hs_spb1 R).mul hg).mul (c0_aq1 R 0).spec)

set_option maxHeartbeats 800000 in
/-- Public pure path-algebra linear-coefficient identity for `rel7|_0`, matching `PredDivZero.rel7Z_lin_pq`. -/
def rel7Z_lin_path :
    PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R ((r7zQ1 R * at_ R * aq0 R 0 - aN R * ag R * aq1 R 0) * xQ R - rel7Z_B1 R * xQ R))
      (p1V R ((r7zQ0 R * at_ R * aq0 R 0 - aNR R false * ag R * aq1 R 0) * xQ R - rel7Z_B0 R * xQ R)) := by
  have ht := c0_t (withPin := true) R; have hg := c0_g (withPin := true) R
  have hi0 := c0_iota00 (withPin := true) R; have hi01 := c0_iota01 (withPin := true) R
  have hi1 := c0_iota1 (withPin := true) R; have hxP := c0_xP (withPin := true) R
  have hR0 := HasSpec.ofLabel (withPin := true) R .iotaR0 rfl
  have hRX := HasSpec.ofLabel (withPin := true) R .iotaRX rfl
  have hRY := HasSpec.ofLabel (withPin := true) R .iotaRY rfl
  refine PQNullAt.ofPath (b₁ := r7zE1 R) (b₀ := r7zE0 R) (c₁ := -(r7zD1 R)) (c₀ := -(r7zD0 R))
    (c0_r7zE1 R) (hs_r7zE0 R)
    ((((hi1.mul (c0_ab R 2) |>.mul ht).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl)).neg.sub
      (((c0_pb1 R).mul hg).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl))).neg)
    (by
      have k1 := (((hR0.mul (c0_ab R 1).spec).sub (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl))).sub
        (hRY.mul (c0_ab R 2).spec)).sub (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))
      have k2 := ((hR0.mul (c0_ab R 2).spec).sub (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))).sub
        (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl))
      exact ((((HasSpec.ofLabel R (.rel7S true) rfl).add
        ((k1.mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 0) rfl))).add
        ((k2.mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 1) rfl))).sub
        (((hs_spb1 R).mul hg.spec).mul (HasSpec.ofLabel R (.qR 1 0) rfl))).neg)
    ?_ ?_ ?_
  · unfold r7zE0 r7zE1; simp only [map_add, map_sub]
    have hdot_cl : dP1 R (dot3 R (ab (withPin := true) R) (at_ R) (aq0 R)) = 0 :=
      ((((c0_ab (withPin := true) R 0).mul ht).mul (c0_aq0 R 0)).add
        (((c0_ab (withPin := true) R 1).mul ht).mul (c0_aq0 R 1)) |>.add
        (((c0_ab (withPin := true) R 2).mul ht).mul (c0_aq0 R 2))).closed
    rw [dp_c0_m R hxP,
      dp_m1_c0_c0 R ((((hR0.mul (c0_ab R 1).spec).sub (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl))).sub
        (hRY.mul (c0_ab R 2).spec)).sub (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))) ht (c0_aq0 R 0),
      dp_m1_c0_c0 R (((hR0.mul (c0_ab R 2).spec).sub (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))).sub
        (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl))) ht (c0_aq0 R 1),
      dp_m1_c0_c0 R (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)) ht (c0_aq0 R 2),
      dp_m_c0 R hRX hdot_cl,
      dp_m1_c0_c0 R (HasSpec.ofLabel R (.mnR 1 true) rfl) hg (c0_aq1 R 1),
      dp_m1_c0_c0 R (hs_spb2 R) hg (c0_aq1 R 2), dP1_spb2,
      dp_m1_c0_c0 R (hs_spb1 R) hg (c0_aq1 R 0), dP1_spb1]
    simp only [map_sub]
    rw [dp_m_c0 R hR0 (c0_ab R 1).closed, dp_c0_m R hi01,
      dp_m_c0 R hRY (c0_ab R 2).closed, dp_c0_m R hi0,
      dp_m_c0 R hR0 (c0_ab R 2).closed, dp_c0_m R hi01, dp_c0_m R hi0, dp_c0_m R hi01]
    simp only [dP1_pA, p1LabelBoundary, dot3, mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel
  · unfold r7zD1 r7zQ1 r7zE1 rel7Z_B1
    simp only [map_neg, map_sub, neg_sub, neg_neg]
    rw [dp_c0_c0_m R (hi1.mul (c0_ab R 2)) ht, dp_c0_c0_m R (c0_pb1 R) hg]
    simp only [dP1_pA, p1LabelBoundary, mul_sub, add_mul, sub_mul, mul_assoc]; abel
  · unfold r7zD0 r7zD1 r7zQ0 r7zE0 rel7Z_B0
    simp only [map_neg, map_add, map_sub]
    rw [dp_m1_c0_m R ((((hR0.mul (c0_ab R 1).spec).sub (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl))).sub
        (hRY.mul (c0_ab R 2).spec)).sub (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))) ht,
      dp_m1_c0_m R (((hR0.mul (c0_ab R 2).spec).sub (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))).sub
        (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl))) ht,
      dp_m1_c0_m R (hs_spb1 R) hg, dP1_spb1]
    simp only [map_sub]
    rw [dp_m_c0 R hR0 (c0_ab R 1).closed, dp_c0_m R hi01,
      dp_m_c0 R hRY (c0_ab R 2).closed, dp_c0_m R hi0,
      dp_m_c0 R hR0 (c0_ab R 2).closed, dp_c0_m R hi01, dp_c0_m R hi0]
    simp only [dP1_pA, p1LabelBoundary, dot3, tele3, mul_add, mul_sub, mul_neg,
      add_mul, sub_mul, neg_mul, mul_assoc]; abel

end Rel7ZLin

/-! ## Section 2: `PredIotaData` and `exists_predFullData` -/

section IotaData

variable (R : Type) [CommRing R]

/-- Compatible 2-cell nullhomotopies for `rel2` and `rel7` at `0` and `∞` (including the linear
coefficients at the double points), matching `PredData R`. -/
structure PredIotaData (D : PredData R) : Type where
  r20 : PQWitness R (p1V R (yP R)) (p1V R (yQ R))
    ((rel2Zero_pq R).b₁ + p1V R (w0 R * at_ R) * D.zero.q0.h₆)
    ((rel2Zero_pq R).b₀ + p1V R (sw0 R * at_ R) * D.zero.q0.h₆)
    ((rel2Zero_pq R).c₁ - p1V R (w0 R * at_ R) * D.zero.q0.h₇ -
      D.zero.u.h₁ * p1V R (at_ R * aq1 R 0 * xQ R))
    ((rel2Zero_pq R).c₀ + p1V R (sw0 R * at_ R) * D.zero.q0.h₇ -
      D.zero.u.h₀ * p1V R (at_ R * aq1 R 0 * xQ R))
  r2I : PQWitness R (p1V R (xP R)) (p1V R (xQ R))
    (p1V R (rel2I_D1 R))
    (p1V R (rel2I_D0 R))
    ((rel2Inf_pq R).1.c₁ - D.inf.u.h₁ * p1V R (at_ R * aq1 R 2 * yQ R) +
      (hc3tNull R D.inf.p0).h₁ * p1V R (aV R 3 * yQ R) -
      D.inf.wFirst.h₁ * p1V R (at_ R * aq0 R 2 * yQ R))
    ((rel2Inf_pq R).1.c₀ - D.inf.u.h₀ * p1V R (at_ R * aq1 R 2 * yQ R) +
      (hc3tNull R D.inf.p0).h₀ * p1V R (aV R 3 * yQ R) -
      D.inf.wFirst.h₀ * p1V R (at_ R * aq0 R 2 * yQ R))
  r2IL : PQWitness R (p1V R (xP R)) (p1V R (xQ R))
    ((rel2I_lin_path R).b₁ + p1V R (u1 R * at_ R) * D.inf.q1.h₆)
    ((rel2I_lin_path R).b₀ + p1V R (su1 R * at_ R) * D.inf.q1.h₆)
    ((rel2I_lin_path R).c₁ + r2I.k₁ * p1V R (yQ R) - p1V R (u1 R * at_ R) * D.inf.q1.h₇ +
      p1V R (ar5 R 2) * p1V R (aV R 3 * yQ R) -
      D.inf.wSecond.h₁ * p1V R (at_ R * aq0 R 2 * yQ R))
    ((rel2I_lin_path R).c₀ + r2I.k₀ * p1V R (yQ R) + p1V R (su1 R * at_ R) * D.inf.q1.h₇ -
      p1V R (pA R (.rel5S 2) rfl) * p1V R (aV R 3 * yQ R) -
      D.inf.wSecond.h₀ * p1V R (at_ R * aq0 R 2 * yQ R))
  r70 : PQWitness R (p1V R (yP R)) (p1V R (yQ R))
    (p1V R (rel7Z_B1 R))
    (p1V R (rel7Z_B0 R))
    ((rel7Zero_pq R).1.c₁ - D.zero.u.h₁ * p1V R (at_ R * aq0 R 0 * xQ R) -
      D.zero.p1.h₁ * p1V R (ag R * aq1 R 0 * xQ R))
    ((rel7Zero_pq R).1.c₀ - D.zero.u.h₀ * p1V R (at_ R * aq0 R 0 * xQ R) -
      D.zero.p1.h₀ * p1V R (ag R * aq1 R 0 * xQ R))
  r70L : PQWitness R (p1V R (yP R)) (p1V R (yQ R))
    (p1V R (r7zE1 R) + p1V R (r7zQ1 R * at_ R) * D.zero.q0.h₆)
    (p1V R (r7zE0 R) + p1V R (r7zQ0 R * at_ R) * D.zero.q0.h₆)
    (-(p1V R (r7zD1 R)) + r70.k₁ * p1V R (xQ R) - p1V R (r7zQ1 R * at_ R) * D.zero.q0.h₇ +
      D.zero.n.h₁ * p1V R (ag R * aq1 R 0 * xQ R))
    (-(p1V R (r7zD0 R)) + r70.k₀ * p1V R (xQ R) + p1V R (r7zQ0 R * at_ R) * D.zero.q0.h₇ +
      D.zero.n.h₀ * p1V R (ag R * aq1 R 0 * xQ R))
  r7I : PQWitness R (p1V R (xP R)) (p1V R (xQ R))
    ((rel7Inf_pq R).b₁ - (qpInf_pq R).b₁)
    ((rel7Inf_pq R).b₀ - (qpInf_pq R).b₀)
    ((rel7Inf_pq R).c₁ - (qpInf_pq R).c₁ - p1V R (pb1 R) * p1V R (aEta R * aq1 R 2 * yQ R) -
      (D.inf.u.h₁ - D.inf.p0.h₁) * p1V R (at_ R * aq0 R 2 * yQ R))
    ((rel7Inf_pq R).c₀ - (qpInf_pq R).c₀ + p1V R (spb2 R) * p1V R (aEta R * aq1 R 2 * yQ R) -
      (D.inf.u.h₀ - D.inf.p0.h₀) * p1V R (at_ R * aq0 R 2 * yQ R))

set_option maxHeartbeats 2400000 in
/-- Point-`0` compatible bundle `(hp1, hq0, hu0, hn, hv)` with `qp0, r20, r70, r70L, r40` witnesses. -/
private theorem exists_predZeroFull :
    Nonempty (Σ' Z : PredZeroData R,
      PQWitness R (p1V R (yP R)) (p1V R (yQ R))
        ((qpZero_pq R).b₁ + p1V R (pa0 R) * (p1V R (at_ R) * Z.q0.h₆))
        ((qpZero_pq R).b₀ + p1V R (spa0 R) * (p1V R (at_ R) * Z.q0.h₆))
        ((qpZero_pq R).c₁ - Z.p1.h₁ * p1V R (at_ R * aq1 R 0 * xQ R) -
          p1V R (pa0 R) * (p1V R (at_ R) * Z.q0.h₇))
        ((qpZero_pq R).c₀ - Z.p1.h₀ * p1V R (at_ R * aq1 R 0 * xQ R) +
          p1V R (spa0 R) * (p1V R (at_ R) * Z.q0.h₇)) ×
      PQWitness R (p1V R (yP R)) (p1V R (yQ R))
        ((rel2Zero_pq R).b₁ + p1V R (w0 R * at_ R) * Z.q0.h₆)
        ((rel2Zero_pq R).b₀ + p1V R (sw0 R * at_ R) * Z.q0.h₆)
        ((rel2Zero_pq R).c₁ - p1V R (w0 R * at_ R) * Z.q0.h₇ -
          Z.u.h₁ * p1V R (at_ R * aq1 R 0 * xQ R))
        ((rel2Zero_pq R).c₀ + p1V R (sw0 R * at_ R) * Z.q0.h₇ -
          Z.u.h₀ * p1V R (at_ R * aq1 R 0 * xQ R)) ×
      (Σ' Wr70 : PQWitness R (p1V R (yP R)) (p1V R (yQ R))
          (p1V R (rel7Z_B1 R)) (p1V R (rel7Z_B0 R))
          ((rel7Zero_pq R).1.c₁ - Z.u.h₁ * p1V R (at_ R * aq0 R 0 * xQ R) -
            Z.p1.h₁ * p1V R (ag R * aq1 R 0 * xQ R))
          ((rel7Zero_pq R).1.c₀ - Z.u.h₀ * p1V R (at_ R * aq0 R 0 * xQ R) -
            Z.p1.h₀ * p1V R (ag R * aq1 R 0 * xQ R)),
        PQWitness R (p1V R (yP R)) (p1V R (yQ R))
          (p1V R (r7zE1 R) + p1V R (r7zQ1 R * at_ R) * Z.q0.h₆)
          (p1V R (r7zE0 R) + p1V R (r7zQ0 R * at_ R) * Z.q0.h₆)
          (-(p1V R (r7zD1 R)) + Wr70.k₁ * p1V R (xQ R) - p1V R (r7zQ1 R * at_ R) * Z.q0.h₇ +
            Z.n.h₁ * p1V R (ag R * aq1 R 0 * xQ R))
          (-(p1V R (r7zD0 R)) + Wr70.k₀ * p1V R (xQ R) + p1V R (r7zQ0 R * at_ R) * Z.q0.h₇ +
            Z.n.h₀ * p1V R (ag R * aq1 R 0 * xQ R))) ×
      PQWitness R (p1V R (yP R)) (p1V R (yQ R))
        ((-(rel4Zero_pq R).b₁ - p1V R (aM R) * (p1V R (at_ R) * Z.q0.h₆)) +
          p1V R (pa0 R) * (p1V R (at_ R) * Z.v.h₆))
        ((-(rel4Zero_pq R).b₀ - p1V R (aMR R false) * (p1V R (at_ R) * Z.q0.h₆)) +
          p1V R (spa0 R) * (p1V R (at_ R) * Z.v.h₆))
        ((-(rel4Zero_pq R).c₁ + p1V R (aM R) * (p1V R (at_ R) * Z.q0.h₇) +
            Z.n.h₁ * p1V R (at_ R * aq1 R 0 * xQ R) +
            Z.p1.h₁ * p1V R (at_ R * aZ R 0 * xQ R)) -
          p1V R (pa0 R) * (p1V R (at_ R) * Z.v.h₇))
        ((-(rel4Zero_pq R).c₀ - p1V R (aMR R false) * (p1V R (at_ R) * Z.q0.h₇) +
            Z.n.h₀ * p1V R (at_ R * aq1 R 0 * xQ R) +
            Z.p1.h₀ * p1V R (at_ R * aZ R 0 * xQ R)) +
          p1V R (spa0 R) * (p1V R (at_ R) * Z.v.h₇))) := by
  have hyP : VClosed0 R 0 1 (p1V R (yP R)) := VClosed0.ofC0 (c0_yP R)
  have hyQ : VClosed0 R 6 7 (p1V R (yQ R)) := VClosed0.ofC0 (c0_yQ R)
  have hxQ : VClosed0 R 6 7 (p1V R (xQ R)) := VClosed0.ofC0 (c0_xQ R)
  have ht : VClosed0 R 4 5 (p1V R (at_ R)) := VClosed0.ofC0 (c0_t R)
  have hpa0 : VClosed0 R 1 4 (p1V R (pa0 R)) := VClosed0.ofC0 (c0_pa0 R)
  have hpb0 : VClosed0 R 1 4 (p1V R (pb0 R)) := VClosed0.ofC0 (c0_pb0 R)
  have hu0 : VClosed0 R 1 4 (p1V R (u0 R)) := VClosed0.ofC0 (c0_u0 R)
  have hspa0 : VSpec R 0 4 (-1) (p1V R (spa0 R)) := VSpec.ofHS (hs_spa0 R)
  have hspb0 : VSpec R 0 4 (-1) (p1V R (spb0 R)) := VSpec.ofHS (hs_spb0 R)
  have hsu0 : VSpec R 0 4 (-1) (p1V R (su0 R)) := VSpec.ofHS (hs_su0 R)
  have hd_spa0 : (vAlg R).d (p1V R (spa0 R)) = p1V R (yP R) * p1V R (pa0 R) := by rw [p1V_d, dP1_spa0, p1V_mul]
  have hd_spb0 : (vAlg R).d (p1V R (spb0 R)) = p1V R (yP R) * p1V R (pb0 R) := by rw [p1V_d, dP1_spb0, p1V_mul]
  have hd_su0 : (vAlg R).d (p1V R (su0 R)) = p1V R (yP R) * p1V R (u0 R) := by rw [p1V_d, d_su0, p1V_mul]
  have hq0_0x : VClosed0 R 5 7 (p1V R (aq0 R 0 * xQ R)) := VClosed0.ofC0 ((c0_aq0 R 0).mul (c0_xQ R))
  have hq1_0x : VClosed0 R 5 7 (p1V R (aq1 R 0 * xQ R)) := VClosed0.ofC0 ((c0_aq1 R 0).mul (c0_xQ R))
  have htq0 : VClosed0 R 4 7 (p1V R (at_ R * aq0 R 0 * xQ R)) := VClosed0.ofC0 (((c0_t R).mul (c0_aq0 R 0)).mul (c0_xQ R))
  have htq1 : VClosed0 R 4 7 (p1V R (at_ R * aq1 R 0 * xQ R)) := VClosed0.ofC0 (((c0_t R).mul (c0_aq1 R 0)).mul (c0_xQ R))
  have hgq1 : VClosed0 R 4 7 (p1V R (ag R * aq1 R 0 * xQ R)) := VClosed0.ofC0 (((c0_g R).mul (c0_aq1 R 0)).mul (c0_xQ R))
  have htZ0 : VClosed0 R 4 7 (p1V R (at_ R * aZ R 0 * xQ R)) := VClosed0.ofC0 (((c0_t R).mul (c0_aZ R 0)).mul (c0_xQ R))
  have ob1 : ∀ {sP sQ a₁ a₀ : (vAlg R).A} (p : PNullAt R 4 sP 0 a₁ a₀) {f : (vAlg R).A}
      (hf : VClosed0 R 4 7 f), (p.ofPNull (sQ := sQ) hf).b₁ = 0 := by intros; rfl
  have ob0 : ∀ {sP sQ a₁ a₀ : (vAlg R).A} (p : PNullAt R 4 sP 0 a₁ a₀) {f : (vAlg R).A}
      (hf : VClosed0 R 4 7 f), (p.ofPNull (sQ := sQ) hf).b₀ = 0 := by intros; rfl
  have oc1 : ∀ {sP sQ a₁ a₀ : (vAlg R).A} (p : PNullAt R 4 sP 0 a₁ a₀) {f : (vAlg R).A}
      (hf : VClosed0 R 4 7 f), (p.ofPNull (sQ := sQ) hf).c₁ = p.h₁ * f := by intros; rfl
  have oc0 : ∀ {sP sQ a₁ a₀ : (vAlg R).A} (p : PNullAt R 4 sP 0 a₁ a₀) {f : (vAlg R).A}
      (hf : VClosed0 R 4 7 f), (p.ofPNull (sQ := sQ) hf).c₀ = p.h₀ * f := by intros; rfl
  -- Step 1: Factor `(pb0, spb0) ≈ (pa0, spa0) * r0` and solve `hq0_r0` with 2-cell `Wqp_r0`.
  obtain ⟨r0, z1, z0, hr0, hz1, hz0, hdr0, hpb0_eq, hspb0_eq⟩ :=
    cone3_factor (isCone3_p0Zero R) hpb0.spec hspb0 hpb0.closed hd_spb0
  let hp1_sub_r0 : PNullAt R 4 (p1V R (yP R)) 0
      (p1V R (pb0 R) - p1V R (pa0 R) * r0) (p1V R (spb0 R) - p1V R (spa0 R) * r0) :=
    ⟨z1, z0, hz1, hz0, by rw [hpb0_eq]; abel, by rw [hspb0_eq]; abel⟩
  let hqp_r0 : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (pa0 R) * (p1V R (at_ R * aq0 R 0 * xQ R) + r0 * p1V R (at_ R * aq1 R 0 * xQ R)))
      (p1V R (spa0 R) * (p1V R (at_ R * aq0 R 0 * xQ R) + r0 * p1V R (at_ R * aq1 R 0 * xQ R))) :=
    ((qpZero_pq R).sub (hp1_sub_r0.ofPNull htq1)).congr
      (by simp only [add_mul, p1V_add, p1V_mul, mul_add, sub_mul, mul_assoc]; abel)
      (by simp only [add_mul, p1V_add, p1V_mul, mul_add, sub_mul, mul_assoc]; abel)
  obtain ⟨⟨hq0_r0, Wqp_r0⟩⟩ := cone3_cancel_modQ_full (isCone3_p0Zero R) hyQ
    (htq0.spec.add (hr0.mul htq1.spec))
    (by rw [vd_add, htq0.closed, vd_mul_cl R hr0.mem hdr0 htq1.closed, add_zero]) hqp_r0
  -- Step 2: Plug into `rel7Zero_pq` and solve `hr0_tq1` with 2-cell `Wv0`.
  let hr7 := (rel7Zero_pq R).1
  have hr7_b1 : hr7.b₁ = p1V R (rel7Z_B1 R) := (rel7Zero_pq R).2.1
  have hr7_b0 : hr7.b₀ = p1V R (rel7Z_B0 R) := (rel7Zero_pq R).2.2
  let heta_pb0 : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (pb0 R) * (p1V R (ag R - at_ R) * p1V R (aq1 R 0 * xQ R)))
      (p1V R (spb0 R) * (p1V R (ag R - at_ R) * p1V R (aq1 R 0 * xQ R))) :=
    PQNullAt.ofExactRight hpb0.spec hspb0 hpb0.closed hd_spb0
      ((VSpec.ofHS (hs_aEta R)).mul hq1_0x.spec |>.cast_deg (by ring))
      (by rw [vd_mul_rcl R (VSpec.ofHS (hs_aEta R)).mem hq1_0x.closed, p1V_d_eta, p1V_sub])
  let hu0_q0r0 : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (u0 R) * (p1V R (at_ R * aq0 R 0 * xQ R) + r0 * p1V R (at_ R * aq1 R 0 * xQ R)))
      (p1V R (su0 R) * (p1V R (at_ R * aq0 R 0 * xQ R) + r0 * p1V R (at_ R * aq1 R 0 * xQ R))) :=
    PQNullAt.ofQNull hu0.spec hsu0 hu0.closed hd_su0 hq0_r0
  let hvzero_pq : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (pa0 R - u0 R) * (r0 * p1V R (at_ R * aq1 R 0 * xQ R)))
      (p1V R (spa0 R - su0 R) * (r0 * p1V R (at_ R * aq1 R 0 * xQ R))) :=
    ((hr7.sub heta_pb0 |>.sub (hp1_sub_r0.ofPNull htq1)).sub hu0_q0r0).congr
      (by simp only [add_mul, sub_mul, mul_add, mul_sub, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, sub_mul, mul_add, mul_sub, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hr0_tq1, Wv0⟩⟩ := cone3_cancel_modQ_full (isCone3_vZero R) hyQ
    (hr0.mul htq1.spec) (vd_mul_cl R hr0.mem hdr0 htq1.closed) hvzero_pq
  -- Step 3: Cancel `q1₀ xQ` and `t` from `hr0_tq1` WITH the 2-cell `(v_1, w_1)`!
  obtain ⟨w_r0t, v_1, w_1, hw_r0t, hv_1, hw_1, hdw_r0t, hdv_1, hc_1⟩ :=
    fork3_cancel_row (isFork3_q1Zero R)
      (hr0.mul ht.spec) hr0_tq1.h₆_spec.neg hr0_tq1.h₇_spec
      (vd_mul_cl R hr0.mem hdr0 ht.closed) (by rw [vd_neg, hr0_tq1.dh₆, neg_zero])
      (by rw [hr0_tq1.dh₇, neg_mul]; simp only [p1V_mul, mul_assoc]; abel)
  let w_r0 : (vAlg R).A := w_r0t * tInv R - r0 * tHomR R
  have hw_r0 : VSpec R 4 4 (-1) w_r0 :=
    ((hw_r0t.mul (tInv_spec R)).cast_deg (by ring)).sub (hr0.mul (tHomR_spec R))
  have hdw_r0 : (vAlg R).d w_r0 = r0 := by
    rw [vd_sub, vd_mul_rcl R hw_r0t.mem (tInv_d R), hdw_r0t,
      vd_mul0_cl R hr0.mem hdr0, t_mul_tInv, mul_sub, mul_assoc, hr0.right]; abel
  let dp_r0 : (vAlg R).A := w_r0t * tHomL R + r0 * tHom2 R
  have hdp_r0_s : VSpec R 4 5 (-2) dp_r0 :=
    (hw_r0t.mul (tHomL_spec R)).add ((hr0.mul (tHom2_spec R)).cast_deg (by ring))
  have hdp_r0 : (vAlg R).d dp_r0 = w_r0t - w_r0 * p1V R (at_ R) := by
    dsimp only [dp_r0, w_r0]
    rw [vd_add, vd_mul_m1 R hw_r0t.mem, hdw_r0t, tInv_mul_t, vd_mul0_cl R hr0.mem hdr0, tHom2_d]
    simp only [mul_sub, sub_mul, hw_r0t.right, mul_assoc]; abel
  let dq7_r0 : (vAlg R).A := -w_1 - dp_r0 * p1V R (aq1 R 0 * xQ R)
  have hdq7_r0_s : VSpec R 4 7 (-2) dq7_r0 :=
    hw_1.neg.cast_deg (by ring) |>.sub ((hdp_r0_s.mul hq1_0x.spec).cast_deg (by ring))
  have hdq7_r0 : (vAlg R).d dq7_r0 =
      w_r0 * p1V R (at_ R * aq1 R 0 * xQ R) - hr0_tq1.h₇ + v_1 * p1V R (yQ R) := by
    have hdw1 : (vAlg R).d w_1 = hr0_tq1.h₇ - w_r0t * p1V R (aq1 R 0 * xQ R) - v_1 * p1V R (yQ R) := by
      rw [hc_1]; abel
    dsimp only [dq7_r0]
    rw [vd_sub, vd_neg, hdw1, vd_mul_rcl R hdp_r0_s.mem hq1_0x.closed, hdp_r0]
    simp only [sub_mul, p1V_mul, mul_assoc]; abel
  -- Define `hp1` and `hq0` (matching `PredDivZero`).
  let hp1 : PNullAt R 4 (p1V R (yP R)) 0 (p1V R (pb0 R)) (p1V R (spb0 R)) :=
    ⟨p1V R (pa0 R) * w_r0 + z1, -(p1V R (spa0 R) * w_r0) + z0,
     (hpa0.spec.mul hw_r0).add hz1, (hspa0.mul hw_r0).neg.add hz0,
     by rw [vd_add, vd_mul0_cl R hpa0.spec.mem hpa0.closed, hdw_r0, hpb0_eq],
     by rw [vd_add, vd_neg, vd_mul_m1 R hspa0.mem, hd_spa0, hdw_r0, hspb0_eq, mul_add, mul_assoc]; abel⟩
  let hq4 : QNullAt R 4 (p1V R (yQ R)) 0 (p1V R (at_ R) * p1V R (aq0 R 0 * xQ R)) :=
    ⟨hq0_r0.h₆, hq0_r0.h₇ - w_r0 * p1V R (at_ R * aq1 R 0 * xQ R),
     hq0_r0.h₆_spec, hq0_r0.h₇_spec.sub (hw_r0.mul htq1.spec), hq0_r0.dh₆,
     by rw [vd_sub, hq0_r0.dh₇, vd_mul_rcl R hw_r0.mem htq1.closed, hdw_r0]; simp only [p1V_mul, mul_assoc]; abel⟩
  let hq0 : QNullAt R 5 (p1V R (yQ R)) 0 (p1V R (aq0 R 0 * xQ R)) :=
    hq4.cancelT hq0_0x.spec hq0_0x.closed
  -- Step 4: Solve `hu0` from `rel2Zero_pq - w0 t hq0` (`Wr20`).
  let hw0_q0 : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (w0 R * at_ R) * p1V R (aq0 R 0 * xQ R))
      (p1V R (sw0 R * at_ R) * p1V R (aq0 R 0 * xQ R)) :=
    PQNullAt.ofQNull (VSpec.ofC0 ((c0_w0 R).mul (c0_t R)))
      (VSpec.ofHS ((hs_sw0 R).mul (c0_t R).spec))
      (VClosed0.ofC0 ((c0_w0 R).mul (c0_t R))).closed
      (by rw [p1V_d, dp_m_c0 R (hs_sw0 R) (c0_t R).closed, d_sw0, mul_assoc, p1V_mul]) hq0
  let hu0_pq : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (u0 R) * p1V R (at_ R) * p1V R (aq1 R 0 * xQ R))
      (p1V R (su0 R) * p1V R (at_ R) * p1V R (aq1 R 0 * xQ R)) :=
    ((rel2Zero_pq R).sub hw0_q0).congr
      (by simp only [add_mul, p1V_add, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, p1V_add, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hu0_p, Wr20_raw⟩⟩ := fork3_cancel_PQ_T_full R (isFork3_q1Zero R) hyP
    hu0.spec hsu0 hu0.closed hd_su0 hq1_0x hu0_pq
  -- Step 5: Assemble `Wr70` from `Wv0`, `hr0_tq1` shift, `hq4 -> t * hq0` shift, `ofPNullQNull`, and `η` swap!
  have hpu1 : VClosed0 R 1 4 (p1V R (pa0 R - u0 R)) :=
    ⟨hpa0.spec.sub hu0.spec |> fun h ↦ by simpa [p1V_sub] using h,
     by rw [p1V_sub, vd_sub, hpa0.closed, hu0.closed, sub_zero]⟩
  have hpu0 : VSpec R 0 4 (-1) (p1V R (spa0 R - su0 R)) := by
    rw [p1V_sub (x := spa0 R)]; exact hspa0.sub hsu0
  have hd_pu0 : (vAlg R).d (p1V R (spa0 R - su0 R)) = p1V R (yP R) * p1V R (pa0 R - u0 R) := by
    rw [p1V_sub (x := spa0 R), p1V_sub (x := pa0 R), vd_sub, hd_spa0, hd_su0, mul_sub]
  let Ws_r0 := PQWitness.ofLeftQShift R hpu1 hpu0 hd_pu0
    (hv_1.cast_deg (by ring)) hdq7_r0_s hdv_1 hdq7_r0
  let Ws_q0 := PQWitness.ofQCancelT R hu0 hsu0 hd_su0 hq0_0x.spec hq0_0x.closed hq4
  let hq0_t : QNullAt R 4 (p1V R (yQ R)) 0 (p1V R (at_ R * aq0 R 0 * xQ R)) :=
    (hq0.mulLeft ht).congr (by simp only [p1V_mul, mul_assoc])
  have hq4_6 : hq4.h₆ = hq0_r0.h₆ := rfl
  have hq4_7 : hq4.h₇ = hq0_r0.h₇ - w_r0 * p1V R (at_ R * aq1 R 0 * xQ R) := rfl
  have hq0t_6 : hq0_t.h₆ = p1V R (at_ R) * hq0.h₆ := qNull_congr_h₆ R _ _
  have hq0t_7 : hq0_t.h₇ = p1V R (at_ R) * hq0.h₇ := qNull_congr_h₇ R _ _
  let Ws_uq := PQWitness.ofPNullQNull R hu0_p hq0_t
  let q_eta : QNullAt R 4 (p1V R (yQ R)) 0 (p1V R (ag R * aq1 R 0 * xQ R) - p1V R (at_ R * aq1 R 0 * xQ R)) :=
    ⟨0, p1V R (aEta R) * p1V R (aq1 R 0 * xQ R), VSpec.zero,
     (VSpec.ofHS (hs_aEta R)).mul hq1_0x.spec |>.cast_deg (by ring), vd_zero R,
     by rw [vd_mul_rcl R (VSpec.ofHS (hs_aEta R)).mem hq1_0x.closed, p1V_d_eta]
        simp only [zero_mul, sub_zero, sub_mul, p1V_sub, p1V_mul, mul_assoc]⟩
  let Ws_eta := PQWitness.ofPNullQNull R hp1 q_eta
  let Wr70_raw := (((Wv0.add Ws_r0).add Ws_q0).add Ws_uq).add Ws_eta
  let Wr70 : PQWitness R (p1V R (yP R)) (p1V R (yQ R))
      (p1V R (rel7Z_B1 R)) (p1V R (rel7Z_B0 R))
      ((rel7Zero_pq R).1.c₁ - hu0_p.h₁ * p1V R (at_ R * aq0 R 0 * xQ R) - hp1.h₁ * p1V R (ag R * aq1 R 0 * xQ R))
      ((rel7Zero_pq R).1.c₀ - hu0_p.h₀ * p1V R (at_ R * aq0 R 0 * xQ R) - hp1.h₀ * p1V R (ag R * aq1 R 0 * xQ R)) :=
    Wr70_raw.congr
      (by dsimp only [hvzero_pq, heta_pb0, hu0_q0r0, PQNullAt.congr, PQNullAt.sub, PQNullAt.ofExactRight,
            PQNullAt.ofQNull, PQWitness.add, PQWitness.ofLeftQShift, PQWitness.ofQCancelT,
            PQWitness.ofPNullQNull, q_eta, hpu1]
          rw [ob1, hr7_b1, hq4_6, hq0t_6]; simp only [mul_neg, mul_sub, p1V_sub, sub_mul, mul_zero, mul_assoc]; abel)
      (by dsimp only [hvzero_pq, heta_pb0, hu0_q0r0, PQNullAt.congr, PQNullAt.sub, PQNullAt.ofExactRight,
            PQNullAt.ofQNull, PQWitness.add, PQWitness.ofLeftQShift, PQWitness.ofQCancelT,
            PQWitness.ofPNullQNull, q_eta, hpu0]
          rw [ob0, hr7_b0, hq4_6, hq0t_6, p1V_sub (x := spa0 R)]; simp only [mul_neg, mul_sub, sub_mul, mul_zero, mul_assoc]; abel)
      (by dsimp only [hvzero_pq, heta_pb0, hu0_q0r0, PQNullAt.congr, PQNullAt.sub, PQNullAt.ofExactRight,
            PQNullAt.ofQNull, PQWitness.add, PQWitness.ofLeftQShift, PQWitness.ofQCancelT,
            PQWitness.ofPNullQNull, hp1_sub_r0, hp1, q_eta]
          rw [oc1, hq4_7, hq0t_7, p1V_sub (x := pa0 R)]; simp only [mul_sub, sub_mul, add_mul, mul_add, mul_neg, mul_assoc]; abel)
      (by dsimp only [hvzero_pq, heta_pb0, hu0_q0r0, PQNullAt.congr, PQNullAt.sub, PQNullAt.ofExactRight,
            PQNullAt.ofQNull, PQWitness.add, PQWitness.ofLeftQShift, PQWitness.ofQCancelT,
            PQWitness.ofPNullQNull, hp1_sub_r0, hp1, q_eta]
          rw [oc0, hq4_7, hq0t_7, p1V_sub (x := spa0 R)]; simp only [mul_sub, sub_mul, add_mul, mul_add, mul_neg, neg_mul, mul_assoc]; abel)
  -- Step 6: Solve `hn` from `rel7Z_lin_path` (`Wr70L`).
  let hB_null : PNullAt R 6 (p1V R (yP R)) 0 (p1V R (rel7Z_B1 R)) (p1V R (rel7Z_B0 R)) :=
    Wr70.toPNullB R
  let hr7zQ_q0 : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (r7zQ1 R * at_ R) * p1V R (aq0 R 0 * xQ R))
      (p1V R (r7zQ0 R * at_ R) * p1V R (aq0 R 0 * xQ R)) :=
    PQNullAt.ofQNull (VSpec.ofC0 ((c0_r7zQ1 R).mul (c0_t R)))
      (VSpec.ofHS ((hs_r7zQ0 R).mul (c0_t R).spec))
      (VClosed0.ofC0 ((c0_r7zQ1 R).mul (c0_t R))).closed
      (by rw [p1V_d, dp_m_c0 R (hs_r7zQ0 R) (c0_t R).closed, d_r7zQ0, mul_assoc, p1V_mul]) hq0
  let hNg_pq : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (aN R) * p1V R (ag R) * p1V R (aq1 R 0 * xQ R))
      (p1V R (aNR R false) * p1V R (ag R) * p1V R (aq1 R 0 * xQ R)) :=
    (((rel7Z_lin_path R).add (hB_null.ofPNull hxQ)).sub hr7zQ_q0).neg.congr
      (by simp only [p1V_sub, p1V_add, p1V_mul, sub_mul, mul_assoc]; abel)
      (by simp only [p1V_sub, p1V_add, p1V_mul, sub_mul, mul_assoc]; abel)
  obtain ⟨⟨hn, Wr70L_raw⟩⟩ := fork3_cancel_PQ_G_full R (isFork3_q1Zero R) hyP
    (VSpec.ofC0 (c0_aN R)) (VSpec.ofHS (HasSpec.ofLabel R (.mnR 1 false) rfl))
    (VClosed0.ofC0 (c0_aN R)).closed
    (by rw [p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_mul]) hq1_0x hNg_pq
  have hr7l_b1 : (rel7Z_lin_path R).b₁ = p1V R (r7zE1 R) := rfl
  have hr7l_b0 : (rel7Z_lin_path R).b₀ = p1V R (r7zE0 R) := rfl
  have hr7l_c1 : (rel7Z_lin_path R).c₁ = -(p1V R (r7zD1 R)) := p1V_neg R _
  have hr7l_c0 : (rel7Z_lin_path R).c₀ = -(p1V R (r7zD0 R)) := p1V_neg R _
  -- Step 7: Solve `hv` from `rel4Zero_pq` (`Wr40`).
  let hM_q0 : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (aM R) * p1V R (at_ R) * p1V R (aq0 R 0 * xQ R))
      (p1V R (aMR R false) * p1V R (at_ R) * p1V R (aq0 R 0 * xQ R)) :=
    PQNullAt.ofQNull ((VSpec.ofC0 (c0_aM R)).mul ht.spec)
      ((VSpec.ofHS (HasSpec.ofLabel R (.mnR 0 false) rfl)).mul ht.spec)
      (vd_mul_cl R (VSpec.ofC0 (c0_aM R)).mem (VClosed0.ofC0 (c0_aM R)).closed ht.closed)
      (by rw [vd_mul_rcl R (VSpec.ofHS (HasSpec.ofLabel R (.mnR 0 false) rfl)).mem ht.closed,
            p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_mul, mul_assoc]) hq0
  have hV0x : VClosed0 R 5 7 (p1V R (aV R 0 * xQ R)) := VClosed0.ofC0 ((c0_aV R 0).mul (c0_xQ R))
  let hV_pq : PQNullAt R (p1V R (yP R)) (p1V R (yQ R)) 0
      (p1V R (pa0 R) * (p1V R (at_ R) * p1V R (aV R 0 * xQ R)))
      (p1V R (spa0 R) * (p1V R (at_ R) * p1V R (aV R 0 * xQ R))) :=
    ((((rel4Zero_pq R).sub hM_q0).sub (hn.ofPNull htq1)).sub (hp1.ofPNull htZ0)).neg.congr
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hv, Wr40_raw⟩⟩ := cone3_cancel_modQ_T_full (isCone3_p0Zero R)
    hpa0 hspa0 hd_spa0 hyQ hV0x.spec hV0x.closed hV_pq
  refine ⟨⟨⟨hp1, hq0, hu0_p, hn, hv⟩, ?_, ?_, ⟨Wr70, ?_⟩, ?_⟩⟩
  · exact (Wqp_r0.add (PQWitness.ofQCancelT R hpa0 hspa0 hd_spa0 hq0_0x.spec hq0_0x.closed hq4)).congr
      (by dsimp only [hqp_r0, PQNullAt.congr, PQNullAt.sub]; rw [ob1, hq4_6]; simp only [mul_sub, sub_zero]; abel)
      (by dsimp only [hqp_r0, PQNullAt.congr, PQNullAt.sub]; rw [ob0, hq4_6]; simp only [mul_sub, sub_zero]; abel)
      (by dsimp only [hqp_r0, PQNullAt.congr, PQNullAt.sub, hp1_sub_r0, hp1]; rw [oc1, hq4_7]
          simp only [add_mul, mul_sub, mul_assoc]; abel)
      (by dsimp only [hqp_r0, PQNullAt.congr, PQNullAt.sub, hp1_sub_r0, hp1]; rw [oc0, hq4_7]
          simp only [add_mul, neg_mul, mul_sub, mul_assoc]; abel)
  · exact Wr20_raw.congr
      (by dsimp only [hu0_pq, hw0_q0, PQNullAt.congr, PQNullAt.sub, PQNullAt.ofQNull]; abel)
      (by dsimp only [hu0_pq, hw0_q0, PQNullAt.congr, PQNullAt.sub, PQNullAt.ofQNull]; abel)
      (by dsimp only [hu0_pq, hw0_q0, PQNullAt.congr, PQNullAt.sub, PQNullAt.ofQNull]; simp only [p1V_mul, mul_assoc])
      (by dsimp only [hu0_pq, hw0_q0, PQNullAt.congr, PQNullAt.sub, PQNullAt.ofQNull]; simp only [p1V_mul, mul_assoc]; abel)
  · exact (Wr70L_raw.neg).congr
      (by dsimp only [hNg_pq, hr7zQ_q0, PQNullAt.congr, PQNullAt.neg, PQNullAt.sub, PQNullAt.add,
            PQNullAt.ofQNull, PQNullAt.ofPNull, PNullAt.ofPNull]; rw [hr7l_b1]; abel)
      (by dsimp only [hNg_pq, hr7zQ_q0, PQNullAt.congr, PQNullAt.neg, PQNullAt.sub, PQNullAt.add,
            PQNullAt.ofQNull, PQNullAt.ofPNull, PNullAt.ofPNull]; rw [hr7l_b0]; abel)
      (by dsimp only [hNg_pq, hr7zQ_q0, hB_null, PQNullAt.congr, PQNullAt.neg, PQNullAt.sub, PQNullAt.add,
            PQNullAt.ofQNull, PQNullAt.ofPNull, PNullAt.ofPNull, PQWitness.toPNullB]
          rw [hr7l_c1]; simp only [p1V_mul, mul_assoc]; abel)
      (by dsimp only [hNg_pq, hr7zQ_q0, hB_null, PQNullAt.congr, PQNullAt.neg, PQNullAt.sub, PQNullAt.add,
            PQNullAt.ofQNull, PQNullAt.ofPNull, PNullAt.ofPNull, PQWitness.toPNullB]
          rw [hr7l_c0]; simp only [p1V_mul, mul_assoc]; abel)
  · exact Wr40_raw.congr
      (by dsimp only [hV_pq, hM_q0, PQNullAt.congr, PQNullAt.neg, PQNullAt.sub, PQNullAt.ofQNull]; rw [ob1, ob1]; simp only [neg_sub, sub_neg_eq_add, mul_assoc]; abel)
      (by dsimp only [hV_pq, hM_q0, PQNullAt.congr, PQNullAt.neg, PQNullAt.sub, PQNullAt.ofQNull]; rw [ob0, ob0]; simp only [neg_sub, sub_neg_eq_add, mul_assoc]; abel)
      (by dsimp only [hV_pq, hM_q0, PQNullAt.congr, PQNullAt.neg, PQNullAt.sub, PQNullAt.ofQNull]; rw [oc1, oc1]; simp only [neg_sub, sub_neg_eq_add, mul_assoc]; abel)
      (by dsimp only [hV_pq, hM_q0, PQNullAt.congr, PQNullAt.neg, PQNullAt.sub, PQNullAt.ofQNull]; rw [oc0, oc0]; simp only [neg_sub, sub_neg_eq_add, mul_assoc]; abel)

set_option maxHeartbeats 1600000 in
/-- Point-`∞` compatible bundle `(hp0, hq1, hu2, hwFirst, hwSecond, hm, hz)` with
`qpInf, r2I, r2IL, r7I, r4Inf` witnesses, keeping `D₀.inf.p0` and `D₀.inf.m` fixed. -/
private theorem exists_predInfFull :
    Nonempty (Σ' I : PredInfData R,
      PQWitness R (p1V R (xP R)) (p1V R (xQ R))
        ((qpInf_pq R).b₁ + p1V R (pb1 R) * (p1V R (at_ R) * I.q1.h₆))
        ((qpInf_pq R).b₀ + p1V R (spb2 R) * (p1V R (at_ R) * I.q1.h₆))
        ((qpInf_pq R).c₁ - I.p0.h₁ * p1V R (at_ R * aq0 R 2 * yQ R) -
          p1V R (pb1 R) * (p1V R (at_ R) * I.q1.h₇))
        ((qpInf_pq R).c₀ - I.p0.h₀ * p1V R (at_ R * aq0 R 2 * yQ R) +
          p1V R (spb2 R) * (p1V R (at_ R) * I.q1.h₇)) ×
      (Σ' Wr2I : PQWitness R (p1V R (xP R)) (p1V R (xQ R))
          (p1V R (rel2I_D1 R)) (p1V R (rel2I_D0 R))
          ((rel2Inf_pq R).1.c₁ - I.u.h₁ * p1V R (at_ R * aq1 R 2 * yQ R) +
            (hc3tNull R I.p0).h₁ * p1V R (aV R 3 * yQ R) -
            I.wFirst.h₁ * p1V R (at_ R * aq0 R 2 * yQ R))
          ((rel2Inf_pq R).1.c₀ - I.u.h₀ * p1V R (at_ R * aq1 R 2 * yQ R) +
            (hc3tNull R I.p0).h₀ * p1V R (aV R 3 * yQ R) -
            I.wFirst.h₀ * p1V R (at_ R * aq0 R 2 * yQ R)),
        PQWitness R (p1V R (xP R)) (p1V R (xQ R))
          ((rel2I_lin_path R).b₁ + p1V R (u1 R * at_ R) * I.q1.h₆)
          ((rel2I_lin_path R).b₀ + p1V R (su1 R * at_ R) * I.q1.h₆)
          ((rel2I_lin_path R).c₁ + Wr2I.k₁ * p1V R (yQ R) - p1V R (u1 R * at_ R) * I.q1.h₇ +
            p1V R (ar5 R 2) * p1V R (aV R 3 * yQ R) -
            I.wSecond.h₁ * p1V R (at_ R * aq0 R 2 * yQ R))
          ((rel2I_lin_path R).c₀ + Wr2I.k₀ * p1V R (yQ R) + p1V R (su1 R * at_ R) * I.q1.h₇ -
            p1V R (pA R (.rel5S 2) rfl) * p1V R (aV R 3 * yQ R) -
            I.wSecond.h₀ * p1V R (at_ R * aq0 R 2 * yQ R))) ×
      PQWitness R (p1V R (xP R)) (p1V R (xQ R))
        ((rel7Inf_pq R).b₁ - (qpInf_pq R).b₁)
        ((rel7Inf_pq R).b₀ - (qpInf_pq R).b₀)
        ((rel7Inf_pq R).c₁ - (qpInf_pq R).c₁ - p1V R (pb1 R) * p1V R (aEta R * aq1 R 2 * yQ R) -
          (I.u.h₁ - I.p0.h₁) * p1V R (at_ R * aq0 R 2 * yQ R))
        ((rel7Inf_pq R).c₀ - (qpInf_pq R).c₀ + p1V R (spb2 R) * p1V R (aEta R * aq1 R 2 * yQ R) -
          (I.u.h₀ - I.p0.h₀) * p1V R (at_ R * aq0 R 2 * yQ R)) ×
      PQWitness R (p1V R (xP R)) (p1V R (xQ R))
        (((rel4Inf_pq R).b₁ + p1V R (aN R) * (p1V R (at_ R) * I.q1.h₆)) +
          p1V R (pb1 R) * (p1V R (at_ R) * I.z.h₆))
        (((rel4Inf_pq R).b₀ + p1V R (aNR R true) * (p1V R (at_ R) * I.q1.h₆)) +
          p1V R (spb2 R) * (p1V R (at_ R) * I.z.h₆))
        (((rel4Inf_pq R).c₁ - I.m.h₁ * p1V R (at_ R * aq0 R 2 * yQ R) -
            p1V R (aN R) * (p1V R (at_ R) * I.q1.h₇) +
            I.p0.h₁ * p1V R (at_ R * aV R 3 * yQ R)) -
          p1V R (pb1 R) * (p1V R (at_ R) * I.z.h₇))
        (((rel4Inf_pq R).c₀ - I.m.h₀ * p1V R (at_ R * aq0 R 2 * yQ R) +
            p1V R (aNR R true) * (p1V R (at_ R) * I.q1.h₇) +
            I.p0.h₀ * p1V R (at_ R * aV R 3 * yQ R)) +
          p1V R (spb2 R) * (p1V R (at_ R) * I.z.h₇))) := by
  obtain ⟨D₀⟩ := exists_predData R
  let hp0 := D₀.inf.p0
  let hm := D₀.inf.m
  have hxP : VClosed0 R 0 1 (p1V R (xP R)) := VClosed0.ofC0 (c0_xP R)
  have hxQ : VClosed0 R 6 7 (p1V R (xQ R)) := VClosed0.ofC0 (c0_xQ R)
  have hyQ : VClosed0 R 6 7 (p1V R (yQ R)) := VClosed0.ofC0 (c0_yQ R)
  have ht : VClosed0 R 4 5 (p1V R (at_ R)) := VClosed0.ofC0 (c0_t R)
  have hpb1 : VClosed0 R 1 4 (p1V R (pb1 R)) := VClosed0.ofC0 (c0_pb1 R)
  have hspb2 : VSpec R 0 4 (-1) (p1V R (spb2 R)) := VSpec.ofHS (hs_spb2 R)
  have hd_spb2 : (vAlg R).d (p1V R (spb2 R)) = p1V R (xP R) * p1V R (pb1 R) := by rw [p1V_d, dP1_spb2, p1V_mul]
  have hq0_2y : VClosed0 R 5 7 (p1V R (aq0 R 2 * yQ R)) := VClosed0.ofC0 ((c0_aq0 R 2).mul (c0_yQ R))
  have hq1_2y : VClosed0 R 5 7 (p1V R (aq1 R 2 * yQ R)) := VClosed0.ofC0 ((c0_aq1 R 2).mul (c0_yQ R))
  have htq0_2 : VClosed0 R 4 7 (p1V R (at_ R * aq0 R 2 * yQ R)) := VClosed0.ofC0 (((c0_t R).mul (c0_aq0 R 2)).mul (c0_yQ R))
  have htq1_2 : VClosed0 R 4 7 (p1V R (at_ R * aq1 R 2 * yQ R)) := VClosed0.ofC0 (((c0_t R).mul (c0_aq1 R 2)).mul (c0_yQ R))
  have hV3y : VClosed0 R 5 7 (p1V R (aV R 3 * yQ R)) := VClosed0.ofC0 ((c0_aV R 3).mul (c0_yQ R))
  have htV3 : VClosed0 R 4 7 (p1V R (at_ R * aV R 3 * yQ R)) := VClosed0.ofC0 (((c0_t R).mul (c0_aV R 3)).mul (c0_yQ R))
  have ob1 : ∀ {r : Fin 8} {sP sQ a₁ a₀ : (vAlg R).A} (p : PNullAt R r sP 0 a₁ a₀) {f : (vAlg R).A}
      (hf : VClosed0 R r 7 f), (p.ofPNull (sQ := sQ) hf).b₁ = 0 := by intros; rfl
  have ob0 : ∀ {r : Fin 8} {sP sQ a₁ a₀ : (vAlg R).A} (p : PNullAt R r sP 0 a₁ a₀) {f : (vAlg R).A}
      (hf : VClosed0 R r 7 f), (p.ofPNull (sQ := sQ) hf).b₀ = 0 := by intros; rfl
  have oc1 : ∀ {r : Fin 8} {sP sQ a₁ a₀ : (vAlg R).A} (p : PNullAt R r sP 0 a₁ a₀) {f : (vAlg R).A}
      (hf : VClosed0 R r 7 f), (p.ofPNull (sQ := sQ) hf).c₁ = p.h₁ * f := by intros; rfl
  have oc0 : ∀ {r : Fin 8} {sP sQ a₁ a₀ : (vAlg R).A} (p : PNullAt R r sP 0 a₁ a₀) {f : (vAlg R).A}
      (hf : VClosed0 R r 7 f), (p.ofPNull (sQ := sQ) hf).c₀ = p.h₀ * f := by intros; rfl
  -- Step 1: `hq1` (`WqpI`)
  let hqpI_pq : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (pb1 R) * (p1V R (at_ R) * p1V R (aq1 R 2 * yQ R)))
      (p1V R (spb2 R) * (p1V R (at_ R) * p1V R (aq1 R 2 * yQ R))) :=
    ((qpInf_pq R).sub (hp0.ofPNull htq0_2)).congr
      (by simp only [add_mul, p1V_add, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, p1V_add, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hq1, WqpI_raw⟩⟩ := cone3_cancel_modQ_T_full (isCone3_p1Inf R)
    hpb1 hspb2 hd_spb2 hxQ hq1_2y.spec hq1_2y.closed hqpI_pq
  -- Step 2: `hupa` -> `hu2` (`Wr7I`)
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
  let hu2 : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (u2 R)) (p1V R (su2 R)) :=
    (hupa.add hp0).congr (by rw [p1V_sub]; abel) (by rw [p1V_sub (x := su2 R)]; abel)
  -- Step 3: `hwFirst` (`Wr2I`)
  let hr2 := (rel2Inf_pq R).1
  have hr2_b1 : hr2.b₁ = p1V R (rel2I_D1 R) := (rel2Inf_pq R).2.1
  have hr2_b0 : hr2.b₀ = p1V R (rel2I_D0 R) := (rel2Inf_pq R).2.2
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
      (by dsimp only [hw2_pq, PQNullAt.congr, PQNullAt.add, PQNullAt.sub]; rw [ob1, ob1, hr2_b1]; abel)
      (by dsimp only [hw2_pq, PQNullAt.congr, PQNullAt.add, PQNullAt.sub]; rw [ob0, ob0, hr2_b0]; abel)
      (by dsimp only [hw2_pq, hr2, PQNullAt.congr, PQNullAt.add, PQNullAt.sub]; rw [oc1, oc1]; simp only [p1V_mul, mul_assoc])
      (by dsimp only [hw2_pq, hr2, PQNullAt.congr, PQNullAt.add, PQNullAt.sub]; rw [oc0, oc0]; simp only [p1V_mul, mul_assoc])
  -- Step 4: `hwSecond` (`Wr2IL`)
  let hD_null : PNullAt R 6 (p1V R (xP R)) 0 (p1V R (rel2I_D1 R)) (p1V R (rel2I_D0 R)) :=
    Wr2I.toPNullB R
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
  -- Step 5: `hz` (`Wr4I`)
  let hN_q1 : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (aN R) * p1V R (at_ R) * p1V R (aq1 R 2 * yQ R))
      (p1V R (aNR R true) * p1V R (at_ R) * p1V R (aq1 R 2 * yQ R)) :=
    PQNullAt.ofQNull ((VSpec.ofC0 (c0_aN R)).mul ht.spec)
      ((VSpec.ofHS (HasSpec.ofLabel R (.mnR 1 true) rfl)).mul ht.spec)
      (vd_mul_cl R (VSpec.ofC0 (c0_aN R)).mem (VClosed0.ofC0 (c0_aN R)).closed ht.closed)
      (by rw [vd_mul_rcl R (VSpec.ofHS (HasSpec.ofLabel R (.mnR 1 true) rfl)).mem ht.closed,
            p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_mul, mul_assoc]) hq1
  have hZ3y : VClosed0 R 5 7 (p1V R (aZ R 3 * yQ R)) := VClosed0.ofC0 ((c0_aZ R 3).mul (c0_yQ R))
  let hZ_pq : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (pb1 R) * (p1V R (at_ R) * p1V R (aZ R 3 * yQ R)))
      (p1V R (spb2 R) * (p1V R (at_ R) * p1V R (aZ R 3 * yQ R))) :=
    ((((rel4Inf_pq R).sub (hm.ofPNull htq0_2)).sub hN_q1).add (hp0.ofPNull htV3)).congr
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hz, Wr4I_raw⟩⟩ := cone3_cancel_modQ_T_full (isCone3_p1Inf R)
    hpb1 hspb2 hd_spb2 hxQ hZ3y.spec hZ3y.closed hZ_pq
  refine ⟨⟨⟨hp0, hq1, hu2, hw2, hw1, hm, hz⟩, ?_, ⟨Wr2I, ?_⟩, ?_, ?_⟩⟩
  · exact WqpI_raw.congr
      (by dsimp only [hqpI_pq, PQNullAt.congr, PQNullAt.sub]; rw [ob1]; abel)
      (by dsimp only [hqpI_pq, PQNullAt.congr, PQNullAt.sub]; rw [ob0]; abel) rfl rfl
  · exact Wr2IL_raw.congr
      (by dsimp only [hw1_pq, hu1_q1, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofQNull,
            PQNullAt.ofPNull, PNullAt.ofPNull]; abel)
      (by dsimp only [hw1_pq, hu1_q1, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofQNull,
            PQNullAt.ofPNull, PNullAt.ofPNull]; abel)
      (by dsimp only [hw1_pq, hu1_q1, hD_null, hc2tNull, PQNullAt.congr, PQNullAt.add, PQNullAt.sub,
            PQNullAt.ofQNull, PQNullAt.ofPNull, PNullAt.ofPNull, PQWitness.toPNullB]
          simp only [p1V_mul, mul_assoc])
      (by dsimp only [hw1_pq, hu1_q1, hD_null, hc2tNull, PQNullAt.congr, PQNullAt.add, PQNullAt.sub,
            PQNullAt.ofQNull, PQNullAt.ofPNull, PNullAt.ofPNull, PQWitness.toPNullB]
          rw [p1V_neg]; simp only [p1V_mul, neg_mul, mul_assoc]; abel)
  · have hu2_1 : hu2.h₁ = hupa.h₁ + hp0.h₁ := pNull_congr_h₁ R _ _ _
    have hu2_0 : hu2.h₀ = hupa.h₀ + hp0.h₀ := pNull_congr_h₀ R _ _ _
    exact Wr7I_raw.congr
      (by dsimp only [hu_pa_pq, heta_pb1, PQNullAt.congr, PQNullAt.sub, PQNullAt.ofExactRight]; abel)
      (by dsimp only [hu_pa_pq, heta_pb1, PQNullAt.congr, PQNullAt.sub, PQNullAt.ofExactRight]; abel)
      (by dsimp only [hu_pa_pq, heta_pb1, PQNullAt.congr, PQNullAt.sub, PQNullAt.ofExactRight]
          rw [hu2_1]; simp only [p1V_mul, mul_assoc, add_sub_cancel_right])
      (by dsimp only [hu_pa_pq, heta_pb1, PQNullAt.congr, PQNullAt.sub, PQNullAt.ofExactRight]
          rw [hu2_0]; simp only [p1V_mul, mul_assoc, add_sub_cancel_right, sub_neg_eq_add])
  · exact Wr4I_raw.congr
      (by dsimp only [hZ_pq, hN_q1, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofQNull]; rw [ob1, ob1]; simp only [sub_zero, add_zero, sub_neg_eq_add, mul_assoc])
      (by dsimp only [hZ_pq, hN_q1, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofQNull]; rw [ob0, ob0]; simp only [sub_zero, add_zero, sub_neg_eq_add, mul_assoc])
      (by dsimp only [hZ_pq, hN_q1, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofQNull]; rw [oc1, oc1]; simp only [sub_neg_eq_add, mul_assoc])
      (by dsimp only [hZ_pq, hN_q1, PQNullAt.congr, PQNullAt.add, PQNullAt.sub, PQNullAt.ofQNull]; rw [oc0, oc0]; simp only [sub_neg_eq_add, mul_assoc])

/-- Existence of a fully compatible `(D, H, R4, I)` tuple over `vAlg R := p1LocV R true`. -/
theorem exists_predFullData :
    Nonempty (Σ' D : PredData R, PredHData R D × PredRel4Data R D × PredIotaData R D) := by
  obtain ⟨⟨Z, Wqp0, Wr20, ⟨Wr70, Wr70L⟩, Wr40⟩⟩ := exists_predZeroFull R
  obtain ⟨⟨I, WqpI, ⟨Wr2I, Wr2IL⟩, Wr7I, Wr4I⟩⟩ := exists_predInfFull R
  exact ⟨⟨⟨Z, I⟩, ⟨Wqp0, WqpI⟩, ⟨Wr40, Wr4I⟩, ⟨Wr20, Wr2I, Wr2IL, Wr70, Wr70L, Wr7I⟩⟩⟩

end IotaData

end IntegralARC.ProjectiveLine
