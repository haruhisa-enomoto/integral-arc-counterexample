/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredDivZero
public import IntegralARC.Kernel.DrinfeldTwisted

/-! # Predecessor division at `∞` and shifted twisted complexes (Prop. 3.9, Steps 1–3)

Continues `PredDivZero.lean` inside `vAlg R := p1LocV R true`:
1. Explicit path-algebra restriction identities at `∞` (`X = 0`): `qpInf_pq`, `rel7Inf_pq`,
   `rel2Inf_pq`, `rel2I_lin_path`, `rel4Inf_pq`.
2. Right inverse `H_inf = (hInfJ2, hInfJ3) : E → R|_∞` of `b|_∞` via `P1Inf`, row contraction for
   `p1TestVInf` on `P|_∞ → R|_∞` maps, and factorization `ν|_∞ ≈ D ∘ c|_∞` via `Tri1_1` + `Tri1_0`.
3. `PredInfData R` and `exists_predInfData R`, giving all Step-3 nullhomotopies at `∞`
   (`p₀|_∞`, `q₁|_∞`, `u|_∞`, first `w|_∞`, second `w|_∞²`, `M|_∞`, `Z|_∞`).
4. Combined `PredData R` and the shifted twisted complexes `p1PredPData` (`P(1)`) and
   `p1PredQData` (`Q(-1)`) over `vAlg R`, together with the divided generator formulas,
   ready for `PredHom.lean` (Step 4).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

/-! ## Section 1: Path-algebra restriction identities at `∞` (`X = 0`) -/

section InfIdentities

variable (R : Type) [CommRing R]

abbrev PA := pathAlgebra R (P1V true)

/-- Point-`∞` restrictions of `w = aι`, `u = bι`, `ν`, and `cι`, with their `xP`-syzygies. -/
abbrev w2 : PA R := aiota1 R * aa R 2
abbrev sw2 : PA R := aiota01 R * aaR R 3 - aiotaRX R * aa R 2
abbrev w1 : PA R := aiota1 R * aa R 1
abbrev sw1 : PA R :=
  -(aiotaRX R * aa R 1) + aiota01 R * aaR R 2 - aiotaR0 R * aa R 2 + aiota00 R * aaR R 3

abbrev u2 : PA R := aiota1 R * ab R 2
abbrev su2 : PA R := aiota01 R * abR R 3 - aiotaRX R * ab R 2
abbrev u1 : PA R := aiota1 R * ab R 1
abbrev su1 : PA R :=
  -(aiotaRX R * ab R 1) + aiota01 R * abR R 2 - aiotaR0 R * ab R 2 + aiota00 R * abR R 3

abbrev v1i : PA R := aiota1 R * av R 1
abbrev sv1i : PA R :=
  -(aiotaRX R * av R 1) + aiota01 R * avR R 2 - aiotaR0 R * av R 2 + aiota00 R * avR R 3

abbrev c3i : PA R := aiota1 R * ac R 3
abbrev sc3i : PA R := aiota01 R * acR R 4 - aiotaRX R * ac R 3
abbrev c2i : PA R := aiota1 R * ac R 2
abbrev sc2i : PA R :=
  -(aiotaRX R * ac R 2) + aiota01 R * acR R 3 - aiotaR0 R * ac R 3 + aiota00 R * acR R 4

lemma c0_w2 : Closed0 R 1 4 (w2 R) := (c0_iota1 R).mul (c0_aa R 2)
lemma c0_w1 : Closed0 R 1 4 (w1 R) := (c0_iota1 R).mul (c0_aa R 1)
lemma c0_u2 : Closed0 R 1 4 (u2 R) := (c0_iota1 R).mul (c0_ab R 2)
lemma c0_u1 : Closed0 R 1 4 (u1 R) := (c0_iota1 R).mul (c0_ab R 1)
lemma c0_v1i : Closed0 R 1 4 (v1i R) := (c0_iota1 R).mul (c0_av R 1)
lemma c0_c3i : Closed0 R 1 4 (c3i R) := (c0_iota1 R).mul (c0_ac R 3)
lemma c0_c2i : Closed0 R 1 4 (c2i R) := (c0_iota1 R).mul (c0_ac R 2)

private lemma hs_inf_last {φ φR : PA R}
    (hφ : Closed0 R 3 4 φ) (hφR : HasSpec R 2 4 (-1) φR) :
    HasSpec R 0 4 (-1) (aiota01 R * φR - aiotaRX R * φ) :=
  ((c0_iota01 R).spec.mul hφR).sub ((HasSpec.ofLabel R .iotaRX rfl).mul hφ.spec)

private lemma d_inf_last {φ φR : PA R}
    (hφ : Closed0 R 3 4 φ) (hd : dP1 R φR = xR R * φ) :
    dP1 R (aiota01 R * φR - aiotaRX R * φ) = xP R * (aiota1 R * φ) := by
  rw [map_sub, dp_c0_m R (c0_iota01 R), hd, dp_m_c0 R (HasSpec.ofLabel R .iotaRX rfl) hφ.closed,
    dp_pA]
  simp only [p1LabelBoundary, sub_mul, mul_assoc]; abel

private lemma hs_inf_lin {φ₁ φ₂ φR₂ φR₃ : PA R}
    (h1 : Closed0 R 3 4 φ₁) (h2 : Closed0 R 3 4 φ₂)
    (hr2 : HasSpec R 2 4 (-1) φR₂) (hr3 : HasSpec R 2 4 (-1) φR₃) :
    HasSpec R 0 4 (-1) (-(aiotaRX R * φ₁) + aiota01 R * φR₂ - aiotaR0 R * φ₂ + aiota00 R * φR₃) :=
  ((((HasSpec.ofLabel R .iotaRX rfl).mul h1.spec).neg.add ((c0_iota01 R).spec.mul hr2)).sub
    ((HasSpec.ofLabel R .iotaR0 rfl).mul h2.spec)).add ((c0_iota00 R).spec.mul hr3)

private lemma d_inf_lin {φ₁ φ₂ φR₂ φR₃ : PA R}
    (h1 : Closed0 R 3 4 φ₁) (h2 : Closed0 R 3 4 φ₂)
    (hdr2 : dP1 R φR₂ = xR R * φ₁ - yR R * φ₂) (hdr3 : dP1 R φR₃ = xR R * φ₂) :
    dP1 R (-(aiotaRX R * φ₁) + aiota01 R * φR₂ - aiotaR0 R * φ₂ + aiota00 R * φR₃) =
      xP R * (aiota1 R * φ₁) := by
  simp only [map_add, map_sub, map_neg]
  rw [dp_m_c0 R (HasSpec.ofLabel R .iotaRX rfl) h1.closed, dp_c0_m R (c0_iota01 R), hdr2,
    dp_m_c0 R (HasSpec.ofLabel R .iotaR0 rfl) h2.closed, dp_c0_m R (c0_iota00 R), hdr3,
    dp_pA, dp_pA]
  simp only [p1LabelBoundary, mul_sub, sub_mul, mul_assoc]; abel

lemma hs_sw2 : HasSpec R 0 4 (-1) (sw2 R) := hs_inf_last R (c0_aa R 2) (HasSpec.ofLabel R (.abvR 0 3) rfl)
lemma hs_su2 : HasSpec R 0 4 (-1) (su2 R) := hs_inf_last R (c0_ab R 2) (HasSpec.ofLabel R (.abvR 1 3) rfl)
lemma hs_sc3i : HasSpec R 0 4 (-1) (sc3i R) := hs_inf_last R (c0_ac R 3) (HasSpec.ofLabel R (.cR 4) rfl)
lemma d_sw2 : dP1 R (sw2 R) = xP R * w2 R := d_inf_last R (c0_aa R 2) (dp_pA R (.abvR 0 3) rfl)
lemma d_su2 : dP1 R (su2 R) = xP R * u2 R := d_inf_last R (c0_ab R 2) (dp_pA R (.abvR 1 3) rfl)
lemma d_sc3i : dP1 R (sc3i R) = xP R * c3i R := d_inf_last R (c0_ac R 3) (dp_pA R (.cR 4) rfl)

lemma hs_sw1 : HasSpec R 0 4 (-1) (sw1 R) :=
  hs_inf_lin R (c0_aa R 1) (c0_aa R 2) (HasSpec.ofLabel R (.abvR 0 2) rfl) (HasSpec.ofLabel R (.abvR 0 3) rfl)
lemma hs_su1 : HasSpec R 0 4 (-1) (su1 R) :=
  hs_inf_lin R (c0_ab R 1) (c0_ab R 2) (HasSpec.ofLabel R (.abvR 1 2) rfl) (HasSpec.ofLabel R (.abvR 1 3) rfl)
lemma hs_sv1i : HasSpec R 0 4 (-1) (sv1i R) :=
  hs_inf_lin R (c0_av R 1) (c0_av R 2) (HasSpec.ofLabel R (.abvR 2 2) rfl) (HasSpec.ofLabel R (.abvR 2 3) rfl)
lemma hs_sc2i : HasSpec R 0 4 (-1) (sc2i R) :=
  hs_inf_lin R (c0_ac R 2) (c0_ac R 3) (HasSpec.ofLabel R (.cR 3) rfl) (HasSpec.ofLabel R (.cR 4) rfl)
lemma d_sw1 : dP1 R (sw1 R) = xP R * w1 R :=
  d_inf_lin R (c0_aa R 1) (c0_aa R 2) (dp_pA R (.abvR 0 2) rfl) (dp_pA R (.abvR 0 3) rfl)
lemma d_su1 : dP1 R (su1 R) = xP R * u1 R :=
  d_inf_lin R (c0_ab R 1) (c0_ab R 2) (dp_pA R (.abvR 1 2) rfl) (dp_pA R (.abvR 1 3) rfl)
lemma d_sv1i : dP1 R (sv1i R) = xP R * v1i R :=
  d_inf_lin R (c0_av R 1) (c0_av R 2) (dp_pA R (.abvR 2 2) rfl) (dp_pA R (.abvR 2 3) rfl)
lemma d_sc2i : dP1 R (sc2i R) = xP R * c2i R :=
  d_inf_lin R (c0_ac R 2) (c0_ac R 3) (dp_pA R (.cR 3) rfl) (dp_pA R (.cR 4) rfl)

/-- Boundary-shift identity for `q₀ t p₀ + q₁ t p₁ = 0` at `k = 1`:
`d(qpK2) = pa0 t q0₁ + pa1 t q0₂ + pb0 t q1₁ + pb1 t q1₂`. -/
def qpK2 : PA R :=
  ah1 R * yR R * ar2 R - ah1 R * aaR R 0 * at_ R * aq0 R 0 +
  ah1 R * aaR R 1 * at_ R * aq0 R 1 + ah1 R * aaR R 2 * at_ R * aq0 R 2 -
  ah1 R * abR R 0 * at_ R * aq1 R 0 + ah1 R * abR R 1 * at_ R * aq1 R 1 +
  ah1 R * abR R 2 * at_ R * aq1 R 2 + ah1 R * acR R 0 * at_ R * aV R 0 -
  ah1 R * acR R 1 * at_ R * aV R 1 - ah1 R * acR R 2 * at_ R * aV R 2 -
  ah1 R * acR R 3 * at_ R * aV R 3 +
  ar1 R 0 * at_ R * aV R 1 + ar1 R 1 * at_ R * aV R 2 + ar1 R 2 * at_ R * aV R 3

lemma hs_qpK2 : HasSpec (withPin := true) R 1 6 (-1) (qpK2 R) := by
  have hh := (c0_h1 (withPin := true) R).spec
  have ht := (c0_t (withPin := true) R).spec
  have h1 := ((hh.mul (c0_yR R).spec).mul (HasSpec.ofLabel R .rel2 rfl)).sub
    (((hh.mul (HasSpec.ofLabel R (.abvR 0 0) rfl)).mul ht).mul (c0_aq0 R 0).spec)
  have h2 := (h1.add (((hh.mul (HasSpec.ofLabel R (.abvR 0 1) rfl)).mul ht).mul (c0_aq0 R 1).spec)).add
    (((hh.mul (HasSpec.ofLabel R (.abvR 0 2) rfl)).mul ht).mul (c0_aq0 R 2).spec)
  have h3 := (h2.sub (((hh.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)).mul ht).mul (c0_aq1 R 0).spec)).add
    (((hh.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)).mul ht).mul (c0_aq1 R 1).spec)
  have h4 := (h3.add (((hh.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)).mul ht).mul (c0_aq1 R 2).spec)).add
    (((hh.mul (HasSpec.ofLabel R (.cR 0) rfl)).mul ht).mul (c0_aV R 0).spec)
  have h5 := (h4.sub (((hh.mul (HasSpec.ofLabel R (.cR 1) rfl)).mul ht).mul (c0_aV R 1).spec)).sub
    (((hh.mul (HasSpec.ofLabel R (.cR 2) rfl)).mul ht).mul (c0_aV R 2).spec)
  have h6 := (h5.sub (((hh.mul (HasSpec.ofLabel R (.cR 3) rfl)).mul ht).mul (c0_aV R 3).spec)).add
    (((HasSpec.ofLabel R (.rel1 0) rfl).mul ht).mul (c0_aV R 1).spec)
  exact (h6.add (((HasSpec.ofLabel R (.rel1 1) rfl).mul ht).mul (c0_aV R 2).spec)).add
    (((HasSpec.ofLabel R (.rel1 2) rfl).mul ht).mul (c0_aV R 3).spec)

lemma d_qpK2 : dP1 R (qpK2 R) =
    pa0 R * at_ R * aq0 R 1 + pa1 R * at_ R * aq0 R 2 +
    pb0 R * at_ R * aq1 R 1 + pb1 R * at_ R * aq1 R 2 := by
  have hterm : ∀ (l : P1Label) (hl : l.isPin = false) (z : PA R)
      (hz : Closed0 R 5 6 z) (hs : l.tgt = 2) (hi : l.src = 4) (hd : l.deg = -1),
      dP1 R (ah1 R * pA (withPin := true) R l hl * at_ R * z) =
        ah1 R * p1LabelBoundary R l * at_ R * z := fun l hl z hz hs hi hd ↦ by
    have hsp : HasSpec (withPin := true) R 2 4 (-1) (pA R l hl) := by
      have := HasSpec.ofLabel (withPin := true) R l hl
      rw [hs, hi, hd] at this; exact this
    rw [dp_m1_c0_c0 R ((c0_h1 R).spec.mul hsp) (c0_t R) hz, dp_c0_m R (c0_h1 R), dp_pA]
  unfold qpK2 pa0 pa1 pb0 pb1
  simp only [map_add, map_sub]
  rw [dp_c0_m R ((c0_h1 R).mul (c0_yR R)),
    hterm (.abvR 0 0) rfl _ (c0_aq0 R 0) rfl rfl rfl,
    hterm (.abvR 0 1) rfl _ (c0_aq0 R 1) rfl rfl rfl,
    hterm (.abvR 0 2) rfl _ (c0_aq0 R 2) rfl rfl rfl,
    hterm (.abvR 1 0) rfl _ (c0_aq1 R 0) rfl rfl rfl,
    hterm (.abvR 1 1) rfl _ (c0_aq1 R 1) rfl rfl rfl,
    hterm (.abvR 1 2) rfl _ (c0_aq1 R 2) rfl rfl rfl,
    hterm (.cR 0) rfl _ (c0_aV R 0) rfl rfl rfl,
    hterm (.cR 1) rfl _ (c0_aV R 1) rfl rfl rfl,
    hterm (.cR 2) rfl _ (c0_aV R 2) rfl rfl rfl,
    hterm (.cR 3) rfl _ (c0_aV R 3) rfl rfl rfl,
    dp_m1_c0_c0 R (HasSpec.ofLabel R (.rel1 0) rfl) (c0_t R) (c0_aV R 1),
    dp_m1_c0_c0 R (HasSpec.ofLabel R (.rel1 1) rfl) (c0_t R) (c0_aV R 2),
    dp_m1_c0_c0 R (HasSpec.ofLabel R (.rel1 2) rfl) (c0_t R) (c0_aV R 3)]
  simp only [dP1_pA, p1LabelBoundary, dot3, dot4, mul_add, mul_sub, add_mul, sub_mul,
    mul_assoc]; abel

set_option maxHeartbeats 800000 in
/-- Graph relation `qp = 0` restricted to `∞`. -/
def qpInf_pq :
    PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R ((pa1 R * at_ R * aq0 R 2 + pb1 R * at_ R * aq1 R 2) * yQ R))
      (p1V R ((spa2 R * at_ R * aq0 R 2 + spb2 R * at_ R * aq1 R 2) * yQ R)) := by
  let b1 : PA R := pa0 R * at_ R * aq0 R 2 + pb0 R * at_ R * aq1 R 2
  let b0 : PA R := yP R * qpK2 R - spa0 R * at_ R * aq0 R 1 - spb0 R * at_ R * aq1 R 1 +
    spa1 R * at_ R * aq0 R 2 + spb1 R * at_ R * aq1 R 2
  let c1 : PA R := qpK2 R * yQ R - pa0 R * at_ R * aq0R R 1 - pb0 R * at_ R * aq1R R 1
  let c0 : PA R := ah0 R * ar2 R * yQ R + yP R * ah1 R * pA R .rel2S rfl -
    spa0 R * at_ R * aq0R R 0 + spa1 R * at_ R * aq0R R 1 -
    spb0 R * at_ R * aq1R R 0 + spb1 R * at_ R * aq1R R 1 +
    pA R (.rel1S 0) rfl * at_ R * aV R 0 * yQ R -
    pA R (.rel1S 1) rfl * at_ R * aV R 1 * yQ R -
    pA R (.rel1S 2) rfl * at_ R * aV R 2 * yQ R -
    pA R (.rel1S 3) rfl * at_ R * aV R 3 * yQ R +
    yP R * ar1 R 0 * at_ R * aVR R 0 +
    yP R * ar1 R 1 * at_ R * aVR R 1 +
    yP R * ar1 R 2 * at_ R * aVR R 2
  have ht := c0_t (withPin := true) R
  have hyP := c0_yP (withPin := true) R
  have hyQ := c0_yQ (withPin := true) R
  have hyh := hyP.mul (c0_h1 (withPin := true) R)
  refine PQNullAt.ofPath (b₁ := b1) (b₀ := b0) (c₁ := c1) (c₀ := c0)
    ((((c0_pa0 R).mul ht).mul (c0_aq0 R 2)).add (((c0_pb0 R).mul ht).mul (c0_aq1 R 2)))
    ?_ ?_ ?_ ?_ ?_ ?_
  · have h := ((hyP.spec.mul (hs_qpK2 R)).sub (((hs_spa0 R).mul ht.spec).mul (c0_aq0 R 1).spec)).sub
      (((hs_spb0 R).mul ht.spec).mul (c0_aq1 R 1).spec)
    exact (h.add (((hs_spa1 R).mul ht.spec).mul (c0_aq0 R 2).spec)).add
      (((hs_spb1 R).mul ht.spec).mul (c0_aq1 R 2).spec)
  · exact (((hs_qpK2 R).mul hyQ.spec).sub
      (((c0_pa0 R).mul ht).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl))).sub
      (((c0_pb0 R).mul ht).spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl))
  · have h1 := (((HasSpec.ofLabel R .h0 rfl).mul (HasSpec.ofLabel R .rel2 rfl)).mul hyQ.spec).add
      (hyh.spec.mul (HasSpec.ofLabel R .rel2S rfl))
    have h2 := (h1.sub (((hs_spa0 R).mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 0) rfl))).add
      (((hs_spa1 R).mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 1) rfl))
    have h3 := (h2.sub (((hs_spb0 R).mul ht.spec).mul (HasSpec.ofLabel R (.qR 1 0) rfl))).add
      (((hs_spb1 R).mul ht.spec).mul (HasSpec.ofLabel R (.qR 1 1) rfl))
    have h4 := (h3.add ((((HasSpec.ofLabel R (.rel1S 0) rfl).mul ht.spec).mul (c0_aV R 0).spec).mul hyQ.spec)).sub
      ((((HasSpec.ofLabel R (.rel1S 1) rfl).mul ht.spec).mul (c0_aV R 1).spec).mul hyQ.spec)
    have h5 := (h4.sub ((((HasSpec.ofLabel R (.rel1S 2) rfl).mul ht.spec).mul (c0_aV R 2).spec).mul hyQ.spec)).sub
      ((((HasSpec.ofLabel R (.rel1S 3) rfl).mul ht.spec).mul (c0_aV R 3).spec).mul hyQ.spec)
    have h6 := (h5.add (((hyP.spec.mul (HasSpec.ofLabel R (.rel1 0) rfl)).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 0) rfl))).add
      (((hyP.spec.mul (HasSpec.ofLabel R (.rel1 1) rfl)).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 1) rfl))
    exact h6.add (((hyP.spec.mul (HasSpec.ofLabel R (.rel1 2) rfl)).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 2) rfl))
  · dsimp only [b0, b1]; simp only [map_add, map_sub]
    rw [dp_c0_m R hyP, d_qpK2,
      dp_m1_c0_c0 R (hs_spa0 R) ht (c0_aq0 R 1), dP1_spa0,
      dp_m1_c0_c0 R (hs_spb0 R) ht (c0_aq1 R 1), dP1_spb0,
      dp_m1_c0_c0 R (hs_spa1 R) ht (c0_aq0 R 2), dP1_spa1,
      dp_m1_c0_c0 R (hs_spb1 R) ht (c0_aq1 R 2), dP1_spb1]
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel
  · dsimp only [c1, b1]; simp only [map_sub]
    rw [dp_m_c0 R (hs_qpK2 R) hyQ.closed, d_qpK2,
      dp_c0_m R ((c0_pa0 R).mul ht), dp_c0_m R ((c0_pb0 R).mul ht), dp_pA, dp_pA]
    simp only [p1LabelBoundary, mul_sub, add_mul, mul_assoc]; abel
  · dsimp only [c0, b0, c1]; simp only [map_add, map_sub]
    rw [dp_m_c0 R ((HasSpec.ofLabel R .h0 rfl).mul (HasSpec.ofLabel R .rel2 rfl)) hyQ.closed,
      dp_m1 R (HasSpec.ofLabel R .h0 rfl), dp_c0_m R hyh,
      dp_m1_c0_m R (hs_spa0 R) ht, dP1_spa0, dp_m1_c0_m R (hs_spa1 R) ht, dP1_spa1,
      dp_m1_c0_m R (hs_spb0 R) ht, dP1_spb0, dp_m1_c0_m R (hs_spb1 R) ht, dP1_spb1,
      dp_m_c0_c0_c0 R (HasSpec.ofLabel R (.rel1S 0) rfl) ht (c0_aV R 0) hyQ,
      dp_m_c0_c0_c0 R (HasSpec.ofLabel R (.rel1S 1) rfl) ht (c0_aV R 1) hyQ,
      dp_m_c0_c0_c0 R (HasSpec.ofLabel R (.rel1S 2) rfl) ht (c0_aV R 2) hyQ,
      dp_m_c0_c0_c0 R (HasSpec.ofLabel R (.rel1S 3) rfl) ht (c0_aV R 3) hyQ,
      dp_m1_c0_m R (hyP.spec.mul (HasSpec.ofLabel R (.rel1 0) rfl)) ht, dp_c0_m R hyP,
      dp_m1_c0_m R (hyP.spec.mul (HasSpec.ofLabel R (.rel1 1) rfl)) ht, dp_c0_m R hyP,
      dp_m1_c0_m R (hyP.spec.mul (HasSpec.ofLabel R (.rel1 2) rfl)) ht, dp_c0_m R hyP]
    simp only [dP1_pA, p1LabelBoundary, qpK2, dot3, dot4, tele3, tele4,
      pa0, pa1, pb0, pb1, spa0, spa1, spa2, spb0, spb1, spb2,
      mul_add, mul_sub, mul_neg, add_mul, sub_mul, neg_mul, mul_assoc]
    abel

/-- Relation 7 restricted to `∞`. -/
def rel7Inf_pq :
    PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R ((u2 R * at_ R * aq0 R 2 + pb1 R * ag R * aq1 R 2) * yQ R))
      (p1V R ((su2 R * at_ R * aq0 R 2 + spb2 R * ag R * aq1 R 2) * yQ R)) := by
  let b1 : PA R := aiota1 R * ab R 0 * at_ R * aq0 R 1 + aiota1 R * ab R 1 * at_ R * aq0 R 2 +
    pb0 R * ag R * aq1 R 1 - aN R * ag R * aq1 R 2
  let b0 : PA R := ar7_0 R - (aiotaR0 R * ab R 0 + aiota01 R * abR R 0) * at_ R * aq0 R 0 +
    (-(aiotaRX R * ab R 0) + aiota01 R * abR R 1 - aiotaR0 R * ab R 1) * at_ R * aq0 R 1 +
    (-(aiotaRX R * ab R 1) + aiota01 R * abR R 2 - aiotaR0 R * ab R 2) * at_ R * aq0 R 2 -
    aNR R true * ag R * aq1 R 2
  let c1 : PA R := ar7_1 R * yQ R - aiota1 R * ab R 0 * at_ R * aq0R R 0 -
    aiota1 R * ab R 1 * at_ R * aq0R R 1 - pb0 R * ag R * aq1R R 0 + aN R * ag R * aq1R R 1
  let c0 : PA R := pA R (.rel7S true) rfl - aiotaRX R * ab R 0 * at_ R * aq0R R 0 -
    aiotaRX R * ab R 1 * at_ R * aq0R R 1 - aNR R true * ag R * aq1R R 1
  have ht := c0_t (withPin := true) R; have hg := c0_g (withPin := true) R
  have hyQ := c0_yQ (withPin := true) R; have hi01 := c0_iota01 (withPin := true) R
  have hi1 := c0_iota1 (withPin := true) R
  have hR0 := HasSpec.ofLabel (withPin := true) R .iotaR0 rfl
  have hRX := HasSpec.ofLabel (withPin := true) R .iotaRX rfl
  refine PQNullAt.ofPath (b₁ := b1) (b₀ := b0) (c₁ := c1) (c₀ := c0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((((hi1.mul (c0_ab R 0) |>.mul ht).mul (c0_aq0 R 1)).add
      ((hi1.mul (c0_ab R 1) |>.mul ht).mul (c0_aq0 R 2))).add
      (((c0_pb0 R).mul hg).mul (c0_aq1 R 1))).sub
      (((c0_aN R).mul hg).mul (c0_aq1 R 2))
  · have p0 := (hR0.mul (c0_ab R 0).spec).add (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl))
    have p1 := ((hRX.mul (c0_ab R 0).spec).neg.add (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl))).sub
      (hR0.mul (c0_ab R 1).spec)
    have p2 := ((hRX.mul (c0_ab R 1).spec).neg.add (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))).sub
      (hR0.mul (c0_ab R 2).spec)
    exact ((((HasSpec.ofLabel R .rel7_0 rfl).sub ((p0.mul ht.spec).mul (c0_aq0 R 0).spec)).add
      ((p1.mul ht.spec).mul (c0_aq0 R 1).spec)).add ((p2.mul ht.spec).mul (c0_aq0 R 2).spec)).sub
      (((HasSpec.ofLabel R (.mnR 1 true) rfl).mul hg.spec).mul (c0_aq1 R 2).spec)
  · exact (((((HasSpec.ofLabel R .rel7_1 rfl).mul hyQ.spec).sub
      ((hi1.mul (c0_ab R 0) |>.mul ht).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl))).sub
      ((hi1.mul (c0_ab R 1) |>.mul ht).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl))).sub
      (((c0_pb0 R).mul hg).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl))).add
      (((c0_aN R).mul hg).spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl))
  · exact (((HasSpec.ofLabel R (.rel7S true) rfl).sub
      (((hRX.mul (c0_ab R 0).spec).mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 0) rfl))).sub
      (((hRX.mul (c0_ab R 1).spec).mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 1) rfl))).sub
      (((HasSpec.ofLabel R (.mnR 1 true) rfl).mul hg.spec).mul (HasSpec.ofLabel R (.qR 1 1) rfl))
  · dsimp only [b0, b1]; simp only [map_add, map_sub]
    rw [dp_m1_c0_c0 R (hR0.mul (c0_ab R 0).spec |>.add (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl))) ht (c0_aq0 R 0),
      dp_m1_c0_c0 R ((hRX.mul (c0_ab R 0).spec).neg.add (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)) |>.sub (hR0.mul (c0_ab R 1).spec)) ht (c0_aq0 R 1),
      dp_m1_c0_c0 R ((hRX.mul (c0_ab R 1).spec).neg.add (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)) |>.sub (hR0.mul (c0_ab R 2).spec)) ht (c0_aq0 R 2),
      dp_m1_c0_c0 R (HasSpec.ofLabel R (.mnR 1 true) rfl) hg (c0_aq1 R 2)]
    simp only [map_add, map_sub, map_neg]
    rw [dp_m_c0 R hR0 (c0_ab R 0).closed, dp_c0_m R hi01,
      dp_m_c0 R hRX (c0_ab R 0).closed, dp_c0_m R hi01, dp_m_c0 R hR0 (c0_ab R 1).closed,
      dp_m_c0 R hRX (c0_ab R 1).closed, dp_c0_m R hi01, dp_m_c0 R hR0 (c0_ab R 2).closed]
    simp only [dP1_pA, p1LabelBoundary, dot3, ab, aN, neg_one_smul,
      mul_add, mul_sub, add_mul, sub_mul, neg_mul, mul_assoc]; abel
  · dsimp only [c1, b1]; unfold u2; simp only [map_add, map_sub]
    rw [dp_m_c0 R (HasSpec.ofLabel R .rel7_1 rfl) hyQ.closed,
      dp_c0_m R (hi1.mul (c0_ab R 0) |>.mul ht), dp_c0_m R (hi1.mul (c0_ab R 1) |>.mul ht),
      dp_c0_m R ((c0_pb0 R).mul hg), dp_c0_m R ((c0_aN R).mul hg)]
    simp only [dP1_pA, p1LabelBoundary, dot3, ab, aN, neg_one_smul,
      mul_add, mul_sub, add_mul, sub_mul, neg_mul, mul_assoc]; abel
  · dsimp only [c0, b0, c1]; unfold su2; simp only [map_sub]
    rw [dp_m1_c0_m R (hRX.mul (c0_ab R 0).spec) ht, dp_m_c0 R hRX (c0_ab R 0).closed,
      dp_m1_c0_m R (hRX.mul (c0_ab R 1).spec) ht, dp_m_c0 R hRX (c0_ab R 1).closed,
      dp_m1_c0_m R (HasSpec.ofLabel R (.mnR 1 true) rfl) hg]
    simp only [dP1_pA, p1LabelBoundary, dot3, tele3, mul_add, mul_sub, mul_neg,
      add_mul, sub_mul, neg_mul, mul_assoc]; abel

abbrev blk0 (φ₀ φR₀ : PA R) : PA R := aiotaR0 R * φ₀ + aiota01 R * φR₀
abbrev blkS (φ₁ φ₂ φR : PA R) : PA R := -(aiotaRX R * φ₁) + aiota01 R * φR - aiotaR0 R * φ₂

lemma hs_blk0 {φ₀ φR₀ : PA R}
    (h0 : Closed0 R 3 4 φ₀) (hr0 : HasSpec R 2 4 (-1) φR₀) : HasSpec R 0 4 (-1) (blk0 R φ₀ φR₀) :=
  ((HasSpec.ofLabel R .iotaR0 rfl).mul h0.spec).add ((c0_iota01 R).spec.mul hr0)

lemma hs_blkS {φ₁ φ₂ φR : PA R}
    (h1 : Closed0 R 3 4 φ₁) (h2 : Closed0 R 3 4 φ₂) (hr : HasSpec R 2 4 (-1) φR) :
    HasSpec R 0 4 (-1) (blkS R φ₁ φ₂ φR) :=
  (((HasSpec.ofLabel R .iotaRX rfl).mul h1.spec).neg.add ((c0_iota01 R).spec.mul hr)).sub
    ((HasSpec.ofLabel R .iotaR0 rfl).mul h2.spec)

lemma d_blk0 {φ₀ φR₀ : PA R}
    (h0 : Closed0 R 3 4 φ₀) (hdr : dP1 R φR₀ = yR R * φ₀) :
    dP1 R (blk0 R φ₀ φR₀) = aiota00 R * xR R * φ₀ := by
  unfold blk0; rw [map_add, dp_m_c0 R (HasSpec.ofLabel R .iotaR0 rfl) h0.closed,
    dp_c0_m R (c0_iota01 R), hdr, dp_pA]
  simp only [p1LabelBoundary, sub_mul, mul_assoc]; abel

lemma d_blkS {φ₁ φ₂ φR : PA R}
    (h1 : Closed0 R 3 4 φ₁) (h2 : Closed0 R 3 4 φ₂) (hdr : dP1 R φR = xR R * φ₁ - yR R * φ₂) :
    dP1 R (blkS R φ₁ φ₂ φR) = xP R * aiota1 R * φ₁ - aiota00 R * xR R * φ₂ := by
  unfold blkS; simp only [map_add, map_sub, map_neg]
  rw [dp_m_c0 R (HasSpec.ofLabel R .iotaRX rfl) h1.closed, dp_c0_m R (c0_iota01 R), hdr,
    dp_m_c0 R (HasSpec.ofLabel R .iotaR0 rfl) h2.closed, dp_pA, dp_pA]
  simp only [p1LabelBoundary, mul_sub, sub_mul, mul_assoc]; abel

/-- Explicit `xQ`-coefficient `(rel2I_D1, rel2I_D0)` in `rel2|_∞`, reused for `w|_∞²`. -/
def rel2I_D1 : PA R :=
  aiota1 R * aa R 0 * at_ R * aq0 R 1 + aiota1 R * aa R 1 * at_ R * aq0 R 2 +
  aiota1 R * ab R 0 * at_ R * aq1 R 1 + aiota1 R * ab R 1 * at_ R * aq1 R 2 -
  aiota1 R * ac R 0 * at_ R * aV R 1 - aiota1 R * ac R 1 * at_ R * aV R 2 -
  aiota1 R * ac R 2 * at_ R * aV R 3

def rel2I_D0 : PA R :=
  aiota00 R * xR R * ar2 R -
  blk0 R (aa R 0) (aaR R 0) * at_ R * aq0 R 0 +
  blkS R (aa R 0) (aa R 1) (aaR R 1) * at_ R * aq0 R 1 +
  blkS R (aa R 1) (aa R 2) (aaR R 2) * at_ R * aq0 R 2 -
  blk0 R (ab R 0) (abR R 0) * at_ R * aq1 R 0 +
  blkS R (ab R 0) (ab R 1) (abR R 1) * at_ R * aq1 R 1 +
  blkS R (ab R 1) (ab R 2) (abR R 2) * at_ R * aq1 R 2 +
  blk0 R (ac R 0) (acR R 0) * at_ R * aV R 0 -
  blkS R (ac R 0) (ac R 1) (acR R 1) * at_ R * aV R 1 -
  blkS R (ac R 1) (ac R 2) (acR R 2) * at_ R * aV R 2 -
  blkS R (ac R 2) (ac R 3) (acR R 3) * at_ R * aV R 3

lemma c0_rel2I_D1 : Closed0 (withPin := true) R 1 6 (rel2I_D1 R) := by
  have hi1 := c0_iota1 (withPin := true) R; have ht := c0_t (withPin := true) R
  have h1 := ((hi1.mul (c0_aa R 0) |>.mul ht).mul (c0_aq0 R 1)).add
    ((hi1.mul (c0_aa R 1) |>.mul ht).mul (c0_aq0 R 2))
  have h2 := (h1.add ((hi1.mul (c0_ab R 0) |>.mul ht).mul (c0_aq1 R 1))).add
    ((hi1.mul (c0_ab R 1) |>.mul ht).mul (c0_aq1 R 2))
  exact (h2.sub ((hi1.mul (c0_ac R 0) |>.mul ht).mul (c0_aV R 1))).sub
    ((hi1.mul (c0_ac R 1) |>.mul ht).mul (c0_aV R 2)) |>.sub
    ((hi1.mul (c0_ac R 2) |>.mul ht).mul (c0_aV R 3))

lemma hs_rel2I_D0 : HasSpec (withPin := true) R 0 6 (-1) (rel2I_D0 R) := by
  have ht := (c0_t (withPin := true) R).spec
  have h1 := (((c0_iota00 R).mul (c0_xR R)).spec.mul (HasSpec.ofLabel R .rel2 rfl)).sub
    (((hs_blk0 R (c0_aa R 0) (HasSpec.ofLabel R (.abvR 0 0) rfl)).mul ht).mul (c0_aq0 R 0).spec)
  have h2 := (h1.add (((hs_blkS R (c0_aa R 0) (c0_aa R 1) (HasSpec.ofLabel R (.abvR 0 1) rfl)).mul ht).mul (c0_aq0 R 1).spec)).add
    (((hs_blkS R (c0_aa R 1) (c0_aa R 2) (HasSpec.ofLabel R (.abvR 0 2) rfl)).mul ht).mul (c0_aq0 R 2).spec)
  have h3 := (h2.sub (((hs_blk0 R (c0_ab R 0) (HasSpec.ofLabel R (.abvR 1 0) rfl)).mul ht).mul (c0_aq1 R 0).spec)).add
    (((hs_blkS R (c0_ab R 0) (c0_ab R 1) (HasSpec.ofLabel R (.abvR 1 1) rfl)).mul ht).mul (c0_aq1 R 1).spec)
  have h4 := (h3.add (((hs_blkS R (c0_ab R 1) (c0_ab R 2) (HasSpec.ofLabel R (.abvR 1 2) rfl)).mul ht).mul (c0_aq1 R 2).spec)).add
    (((hs_blk0 R (c0_ac R 0) (HasSpec.ofLabel R (.cR 0) rfl)).mul ht).mul (c0_aV R 0).spec)
  have h5 := (h4.sub (((hs_blkS R (c0_ac R 0) (c0_ac R 1) (HasSpec.ofLabel R (.cR 1) rfl)).mul ht).mul (c0_aV R 1).spec)).sub
    (((hs_blkS R (c0_ac R 1) (c0_ac R 2) (HasSpec.ofLabel R (.cR 2) rfl)).mul ht).mul (c0_aV R 2).spec)
  exact h5.sub (((hs_blkS R (c0_ac R 2) (c0_ac R 3) (HasSpec.ofLabel R (.cR 3) rfl)).mul ht).mul (c0_aV R 3).spec)

set_option maxHeartbeats 800000 in
/-- Relation 2 restricted to `∞`, preserving `(rel2I_D1, rel2I_D0)` explicitly. -/
def rel2Inf_pq :
    { h : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
        (p1V R ((w2 R * at_ R * aq0 R 2 + u2 R * at_ R * aq1 R 2 - c3i R * at_ R * aV R 3) * yQ R))
        (p1V R ((sw2 R * at_ R * aq0 R 2 + su2 R * at_ R * aq1 R 2 - sc3i R * at_ R * aV R 3) * yQ R)) //
      h.b₁ = p1V R (rel2I_D1 R) ∧ h.b₀ = p1V R (rel2I_D0 R) } := by
  let c1 : PA R := aiota1 R * ar2 R * yQ R -
    aiota1 R * aa R 0 * at_ R * aq0R R 0 - aiota1 R * aa R 1 * at_ R * aq0R R 1 -
    aiota1 R * ab R 0 * at_ R * aq1R R 0 - aiota1 R * ab R 1 * at_ R * aq1R R 1 +
    aiota1 R * ac R 0 * at_ R * aVR R 0 + aiota1 R * ac R 1 * at_ R * aVR R 1 +
    aiota1 R * ac R 2 * at_ R * aVR R 2
  let c0 : PA R := aiota01 R * pA R .rel2S rfl + aiotaRX R * ar2 R * yQ R + aiotaR0 R * ar2 R * xQ R -
    aiotaRX R * aa R 0 * at_ R * aq0R R 0 - aiotaRX R * aa R 1 * at_ R * aq0R R 1 -
    aiotaRX R * ab R 0 * at_ R * aq1R R 0 - aiotaRX R * ab R 1 * at_ R * aq1R R 1 +
    aiotaRX R * ac R 0 * at_ R * aVR R 0 + aiotaRX R * ac R 1 * at_ R * aVR R 1 +
    aiotaRX R * ac R 2 * at_ R * aVR R 2
  have ht := c0_t (withPin := true) R; have hi01 := c0_iota01 (withPin := true) R
  have hi1 := c0_iota1 (withPin := true) R; have hxQ := c0_xQ (withPin := true) R
  have hyQ := c0_yQ (withPin := true) R
  have hR0 := HasSpec.ofLabel (withPin := true) R .iotaR0 rfl
  have hRX := HasSpec.ofLabel (withPin := true) R .iotaRX rfl
  refine ⟨PQNullAt.ofPath (b₁ := rel2I_D1 R) (b₀ := rel2I_D0 R) (c₁ := c1) (c₀ := c0)
    (c0_rel2I_D1 R) (hs_rel2I_D0 R) ?_ ?_ ?_ ?_ ?_, rfl, rfl⟩
  · have h1 := ((hi1.spec.mul (HasSpec.ofLabel R .rel2 rfl)).mul hyQ.spec).sub
      ((hi1.mul (c0_aa R 0) |>.mul ht).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl))
    have h2 := (h1.sub ((hi1.mul (c0_aa R 1) |>.mul ht).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl))).sub
      ((hi1.mul (c0_ab R 0) |>.mul ht).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl))
    have h3 := (h2.sub ((hi1.mul (c0_ab R 1) |>.mul ht).spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl))).add
      ((hi1.mul (c0_ac R 0) |>.mul ht).spec.mul (HasSpec.ofLabel R (.vzR 0 0) rfl))
    exact (h3.add ((hi1.mul (c0_ac R 1) |>.mul ht).spec.mul (HasSpec.ofLabel R (.vzR 0 1) rfl))).add
      ((hi1.mul (c0_ac R 2) |>.mul ht).spec.mul (HasSpec.ofLabel R (.vzR 0 2) rfl))
  · have h1 := ((hi01.spec.mul (HasSpec.ofLabel R .rel2S rfl)).add
      ((hRX.mul (HasSpec.ofLabel R .rel2 rfl)).mul hyQ.spec)).add
      ((hR0.mul (HasSpec.ofLabel R .rel2 rfl)).mul hxQ.spec)
    have h2 := (h1.sub (((hRX.mul (c0_aa R 0).spec).mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 0) rfl))).sub
      (((hRX.mul (c0_aa R 1).spec).mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 1) rfl))
    have h3 := (h2.sub (((hRX.mul (c0_ab R 0).spec).mul ht.spec).mul (HasSpec.ofLabel R (.qR 1 0) rfl))).sub
      (((hRX.mul (c0_ab R 1).spec).mul ht.spec).mul (HasSpec.ofLabel R (.qR 1 1) rfl))
    have h4 := (h3.add (((hRX.mul (c0_ac R 0).spec).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 0) rfl))).add
      (((hRX.mul (c0_ac R 1).spec).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 1) rfl))
    exact h4.add (((hRX.mul (c0_ac R 2).spec).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 2) rfl))
  · unfold rel2I_D0 rel2I_D1; simp only [map_add, map_sub]
    rw [dp_c0_m R ((c0_iota00 R).mul (c0_xR R)),
      dp_m1_c0_c0 R (hs_blk0 R (c0_aa R 0) (HasSpec.ofLabel R (.abvR 0 0) rfl)) ht (c0_aq0 R 0),
      dp_m1_c0_c0 R (hs_blkS R (c0_aa R 0) (c0_aa R 1) (HasSpec.ofLabel R (.abvR 0 1) rfl)) ht (c0_aq0 R 1),
      dp_m1_c0_c0 R (hs_blkS R (c0_aa R 1) (c0_aa R 2) (HasSpec.ofLabel R (.abvR 0 2) rfl)) ht (c0_aq0 R 2),
      dp_m1_c0_c0 R (hs_blk0 R (c0_ab R 0) (HasSpec.ofLabel R (.abvR 1 0) rfl)) ht (c0_aq1 R 0),
      dp_m1_c0_c0 R (hs_blkS R (c0_ab R 0) (c0_ab R 1) (HasSpec.ofLabel R (.abvR 1 1) rfl)) ht (c0_aq1 R 1),
      dp_m1_c0_c0 R (hs_blkS R (c0_ab R 1) (c0_ab R 2) (HasSpec.ofLabel R (.abvR 1 2) rfl)) ht (c0_aq1 R 2),
      dp_m1_c0_c0 R (hs_blk0 R (c0_ac R 0) (HasSpec.ofLabel R (.cR 0) rfl)) ht (c0_aV R 0),
      dp_m1_c0_c0 R (hs_blkS R (c0_ac R 0) (c0_ac R 1) (HasSpec.ofLabel R (.cR 1) rfl)) ht (c0_aV R 1),
      dp_m1_c0_c0 R (hs_blkS R (c0_ac R 1) (c0_ac R 2) (HasSpec.ofLabel R (.cR 2) rfl)) ht (c0_aV R 2),
      dp_m1_c0_c0 R (hs_blkS R (c0_ac R 2) (c0_ac R 3) (HasSpec.ofLabel R (.cR 3) rfl)) ht (c0_aV R 3),
      d_blk0 R (c0_aa R 0) (dp_pA R (.abvR 0 0) rfl),
      d_blkS R (c0_aa R 0) (c0_aa R 1) (dp_pA R (.abvR 0 1) rfl),
      d_blkS R (c0_aa R 1) (c0_aa R 2) (dp_pA R (.abvR 0 2) rfl),
      d_blk0 R (c0_ab R 0) (dp_pA R (.abvR 1 0) rfl),
      d_blkS R (c0_ab R 0) (c0_ab R 1) (dp_pA R (.abvR 1 1) rfl),
      d_blkS R (c0_ab R 1) (c0_ab R 2) (dp_pA R (.abvR 1 2) rfl),
      d_blk0 R (c0_ac R 0) (dp_pA R (.cR 0) rfl),
      d_blkS R (c0_ac R 0) (c0_ac R 1) (dp_pA R (.cR 1) rfl),
      d_blkS R (c0_ac R 1) (c0_ac R 2) (dp_pA R (.cR 2) rfl),
      d_blkS R (c0_ac R 2) (c0_ac R 3) (dp_pA R (.cR 3) rfl)]
    simp only [dP1_pA, p1LabelBoundary, dot3, dot4, mul_add, mul_sub, add_mul, sub_mul,
      mul_assoc]; abel
  · dsimp only [c1]; unfold rel2I_D1 w2 u2 c3i; simp only [map_add, map_sub]
    rw [dp_m_c0 R (hi1.spec.mul (HasSpec.ofLabel R .rel2 rfl)) hyQ.closed, dp_c0_m R hi1,
      dp_c0_m R (hi1.mul (c0_aa R 0) |>.mul ht), dp_c0_m R (hi1.mul (c0_aa R 1) |>.mul ht),
      dp_c0_m R (hi1.mul (c0_ab R 0) |>.mul ht), dp_c0_m R (hi1.mul (c0_ab R 1) |>.mul ht),
      dp_c0_m R (hi1.mul (c0_ac R 0) |>.mul ht), dp_c0_m R (hi1.mul (c0_ac R 1) |>.mul ht),
      dp_c0_m R (hi1.mul (c0_ac R 2) |>.mul ht)]
    simp only [dP1_pA, p1LabelBoundary, dot3, dot4, mul_add, mul_sub, add_mul, sub_mul,
      mul_assoc]; abel
  · dsimp only [c0, c1]; unfold rel2I_D0 blk0 blkS sw2 su2 sc3i; simp only [map_add, map_sub]
    rw [dp_c0_m R hi01,
      dp_m_c0 R (hRX.mul (HasSpec.ofLabel R .rel2 rfl)) hyQ.closed, dp_m1 R hRX,
      dp_m_c0 R (hR0.mul (HasSpec.ofLabel R .rel2 rfl)) hxQ.closed, dp_m1 R hR0,
      dp_m1_c0_m R (hRX.mul (c0_aa R 0).spec) ht, dp_m_c0 R hRX (c0_aa R 0).closed,
      dp_m1_c0_m R (hRX.mul (c0_aa R 1).spec) ht, dp_m_c0 R hRX (c0_aa R 1).closed,
      dp_m1_c0_m R (hRX.mul (c0_ab R 0).spec) ht, dp_m_c0 R hRX (c0_ab R 0).closed,
      dp_m1_c0_m R (hRX.mul (c0_ab R 1).spec) ht, dp_m_c0 R hRX (c0_ab R 1).closed,
      dp_m1_c0_m R (hRX.mul (c0_ac R 0).spec) ht, dp_m_c0 R hRX (c0_ac R 0).closed,
      dp_m1_c0_m R (hRX.mul (c0_ac R 1).spec) ht, dp_m_c0 R hRX (c0_ac R 1).closed,
      dp_m1_c0_m R (hRX.mul (c0_ac R 2).spec) ht, dp_m_c0 R hRX (c0_ac R 2).closed]
    simp only [dP1_pA, p1LabelBoundary, dot3, dot4, tele3, tele4,
      mul_add, mul_sub, mul_neg, add_mul, sub_mul, neg_mul, mul_assoc]; abel

set_option maxHeartbeats 800000 in
/-- Linear-coefficient decomposition of `(rel2I_D1 * yQ, rel2I_D0 * yQ)` at `∞`. -/
def rel2I_lin_path :
    PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R ((w1 R * at_ R * aq0 R 2 + u1 R * at_ R * aq1 R 2 - c2i R * at_ R * aV R 3) * yQ R -
        rel2I_D1 R * yQ R))
      (p1V R ((sw1 R * at_ R * aq0 R 2 + su1 R * at_ R * aq1 R 2 - sc2i R * at_ R * aV R 3) * yQ R -
        rel2I_D0 R * yQ R)) := by
  let e1 : PA R := aiota1 R * aa R 0 * at_ R * aq0 R 2 + aiota1 R * ab R 0 * at_ R * aq1 R 2 -
    aiota1 R * ac R 0 * at_ R * aV R 2 - aiota1 R * ac R 1 * at_ R * aV R 3
  let e0 : PA R := aiota00 R * yR R * ar2 R -
    aiota00 R * aaR R 0 * at_ R * aq0 R 0 +
    (aiota00 R * aaR R 1 - blk0 R (aa R 0) (aaR R 0)) * at_ R * aq0 R 1 +
    (aiota00 R * aaR R 2 + blkS R (aa R 0) (aa R 1) (aaR R 1)) * at_ R * aq0 R 2 -
    aiota00 R * abR R 0 * at_ R * aq1 R 0 +
    (aiota00 R * abR R 1 - blk0 R (ab R 0) (abR R 0)) * at_ R * aq1 R 1 +
    (aiota00 R * abR R 2 + blkS R (ab R 0) (ab R 1) (abR R 1)) * at_ R * aq1 R 2 +
    aiota00 R * acR R 0 * at_ R * aV R 0 -
    (aiota00 R * acR R 1 - blk0 R (ac R 0) (acR R 0)) * at_ R * aV R 1 -
    (aiota00 R * acR R 2 + blkS R (ac R 0) (ac R 1) (acR R 1)) * at_ R * aV R 2 -
    (aiota00 R * acR R 3 + blkS R (ac R 1) (ac R 2) (acR R 2)) * at_ R * aV R 3
  let c1 : PA R := -(aiota1 R * aa R 0 * at_ R * aq0R R 1) - aiota1 R * ab R 0 * at_ R * aq1R R 1 +
    aiota1 R * ac R 0 * at_ R * aVR R 1 + aiota1 R * ac R 1 * at_ R * aVR R 2
  let c0 : PA R := aiota00 R * pA R .rel2S rfl -
    blk0 R (aa R 0) (aaR R 0) * at_ R * aq0R R 0 +
    blkS R (aa R 0) (aa R 1) (aaR R 1) * at_ R * aq0R R 1 -
    blk0 R (ab R 0) (abR R 0) * at_ R * aq1R R 0 +
    blkS R (ab R 0) (ab R 1) (abR R 1) * at_ R * aq1R R 1 +
    blk0 R (ac R 0) (acR R 0) * at_ R * aVR R 0 -
    blkS R (ac R 0) (ac R 1) (acR R 1) * at_ R * aVR R 1 -
    blkS R (ac R 1) (ac R 2) (acR R 2) * at_ R * aVR R 2
  have ht := c0_t (withPin := true) R; have hi0 := c0_iota00 (withPin := true) R
  have hi1 := c0_iota1 (withPin := true) R
  have ha0 := hs_blk0 R (c0_aa R 0) (HasSpec.ofLabel R (.abvR 0 0) rfl)
  have ha1 := hs_blkS R (c0_aa R 0) (c0_aa R 1) (HasSpec.ofLabel R (.abvR 0 1) rfl)
  have hb0 := hs_blk0 R (c0_ab R 0) (HasSpec.ofLabel R (.abvR 1 0) rfl)
  have hb1 := hs_blkS R (c0_ab R 0) (c0_ab R 1) (HasSpec.ofLabel R (.abvR 1 1) rfl)
  have hc0 := hs_blk0 R (c0_ac R 0) (HasSpec.ofLabel R (.cR 0) rfl)
  have hc1 := hs_blkS R (c0_ac R 0) (c0_ac R 1) (HasSpec.ofLabel R (.cR 1) rfl)
  have hc2 := hs_blkS R (c0_ac R 1) (c0_ac R 2) (HasSpec.ofLabel R (.cR 2) rfl)
  refine PQNullAt.ofPath (b₁ := e1) (b₀ := e0) (c₁ := c1) (c₀ := c0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((((hi1.mul (c0_aa R 0) |>.mul ht).mul (c0_aq0 R 2)).add
      ((hi1.mul (c0_ab R 0) |>.mul ht).mul (c0_aq1 R 2))).sub
      ((hi1.mul (c0_ac R 0) |>.mul ht).mul (c0_aV R 2))).sub
      ((hi1.mul (c0_ac R 1) |>.mul ht).mul (c0_aV R 3))
  · have h1 := ((hi0.mul (c0_yR R)).spec.mul (HasSpec.ofLabel R .rel2 rfl)).sub
      (((hi0.spec.mul (HasSpec.ofLabel R (.abvR 0 0) rfl)).mul ht.spec).mul (c0_aq0 R 0).spec)
    have h2 := (h1.add ((((hi0.spec.mul (HasSpec.ofLabel R (.abvR 0 1) rfl)).sub ha0).mul ht.spec).mul (c0_aq0 R 1).spec)).add
      ((((hi0.spec.mul (HasSpec.ofLabel R (.abvR 0 2) rfl)).add ha1).mul ht.spec).mul (c0_aq0 R 2).spec)
    have h3 := (h2.sub (((hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)).mul ht.spec).mul (c0_aq1 R 0).spec)).add
      ((((hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)).sub hb0).mul ht.spec).mul (c0_aq1 R 1).spec)
    have h4 := (h3.add ((((hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)).add hb1).mul ht.spec).mul (c0_aq1 R 2).spec)).add
      (((hi0.spec.mul (HasSpec.ofLabel R (.cR 0) rfl)).mul ht.spec).mul (c0_aV R 0).spec)
    have h5 := (h4.sub ((((hi0.spec.mul (HasSpec.ofLabel R (.cR 1) rfl)).sub hc0).mul ht.spec).mul (c0_aV R 1).spec)).sub
      ((((hi0.spec.mul (HasSpec.ofLabel R (.cR 2) rfl)).add hc1).mul ht.spec).mul (c0_aV R 2).spec)
    exact h5.sub ((((hi0.spec.mul (HasSpec.ofLabel R (.cR 3) rfl)).add hc2).mul ht.spec).mul (c0_aV R 3).spec)
  · exact ((((hi1.mul (c0_aa R 0) |>.mul ht).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl)).neg.sub
      ((hi1.mul (c0_ab R 0) |>.mul ht).spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl))).add
      ((hi1.mul (c0_ac R 0) |>.mul ht).spec.mul (HasSpec.ofLabel R (.vzR 0 1) rfl))).add
      ((hi1.mul (c0_ac R 1) |>.mul ht).spec.mul (HasSpec.ofLabel R (.vzR 0 2) rfl))
  · have h1 := ((hi0.spec.mul (HasSpec.ofLabel R .rel2S rfl)).sub
      ((ha0.mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 0) rfl))).add
      ((ha1.mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 1) rfl))
    have h2 := (h1.sub ((hb0.mul ht.spec).mul (HasSpec.ofLabel R (.qR 1 0) rfl))).add
      ((hb1.mul ht.spec).mul (HasSpec.ofLabel R (.qR 1 1) rfl))
    exact (h2.add ((hc0.mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 0) rfl))).sub
      ((hc1.mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 1) rfl)) |>.sub
      ((hc2.mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 2) rfl))
  · dsimp only [e0, e1]; simp only [map_add, map_sub]
    rw [dp_c0_m R (hi0.mul (c0_yR R)),
      dp_m1_c0_c0 R (hi0.spec.mul (HasSpec.ofLabel R (.abvR 0 0) rfl)) ht (c0_aq0 R 0),
      dp_m1_c0_c0 R ((hi0.spec.mul (HasSpec.ofLabel R (.abvR 0 1) rfl)).sub ha0) ht (c0_aq0 R 1),
      dp_m1_c0_c0 R ((hi0.spec.mul (HasSpec.ofLabel R (.abvR 0 2) rfl)).add ha1) ht (c0_aq0 R 2),
      dp_m1_c0_c0 R (hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)) ht (c0_aq1 R 0),
      dp_m1_c0_c0 R ((hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)).sub hb0) ht (c0_aq1 R 1),
      dp_m1_c0_c0 R ((hi0.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)).add hb1) ht (c0_aq1 R 2),
      dp_m1_c0_c0 R (hi0.spec.mul (HasSpec.ofLabel R (.cR 0) rfl)) ht (c0_aV R 0),
      dp_m1_c0_c0 R ((hi0.spec.mul (HasSpec.ofLabel R (.cR 1) rfl)).sub hc0) ht (c0_aV R 1),
      dp_m1_c0_c0 R ((hi0.spec.mul (HasSpec.ofLabel R (.cR 2) rfl)).add hc1) ht (c0_aV R 2),
      dp_m1_c0_c0 R ((hi0.spec.mul (HasSpec.ofLabel R (.cR 3) rfl)).add hc2) ht (c0_aV R 3)]
    have hi01 := c0_iota01 (withPin := true) R
    have hR0 := HasSpec.ofLabel (withPin := true) R .iotaR0 rfl
    have hRX := HasSpec.ofLabel (withPin := true) R .iotaRX rfl
    simp only [map_add, map_sub, map_neg, dp_c0_m R hi0, dp_c0_m R hi01,
      dp_m_c0 R hR0 (c0_aa R _).closed, dp_m_c0 R hRX (c0_aa R _).closed,
      dp_m_c0 R hR0 (c0_ab R _).closed, dp_m_c0 R hRX (c0_ab R _).closed,
      dp_m_c0 R hR0 (c0_ac R _).closed, dp_m_c0 R hRX (c0_ac R _).closed,
      dP1_pA, p1LabelBoundary, dot3, dot4, mul_add, mul_sub, mul_neg,
      add_mul, sub_mul, neg_mul, mul_assoc]; abel
  · dsimp only [c1, e1]; unfold rel2I_D1 w1 u1 c2i; simp only [map_add, map_sub, map_neg]
    rw [dp_c0_m R (hi1.mul (c0_aa R 0) |>.mul ht), dp_c0_m R (hi1.mul (c0_ab R 0) |>.mul ht),
      dp_c0_m R (hi1.mul (c0_ac R 0) |>.mul ht), dp_c0_m R (hi1.mul (c0_ac R 1) |>.mul ht)]
    simp only [dP1_pA, p1LabelBoundary, mul_sub, add_mul, sub_mul, mul_assoc]; abel
  · dsimp only [c0, e0, c1]; unfold rel2I_D0 blk0 blkS sw1 su1 sc2i; simp only [map_add, map_sub]
    rw [dp_c0_m R hi0,
      dp_m1_c0_m R ha0 ht, dp_m1_c0_m R ha1 ht,
      dp_m1_c0_m R hb0 ht, dp_m1_c0_m R hb1 ht,
      dp_m1_c0_m R hc0 ht, dp_m1_c0_m R hc1 ht, dp_m1_c0_m R hc2 ht,
      d_blk0 R (c0_aa R 0) (dp_pA R (.abvR 0 0) rfl),
      d_blkS R (c0_aa R 0) (c0_aa R 1) (dp_pA R (.abvR 0 1) rfl),
      d_blk0 R (c0_ab R 0) (dp_pA R (.abvR 1 0) rfl),
      d_blkS R (c0_ab R 0) (c0_ab R 1) (dp_pA R (.abvR 1 1) rfl),
      d_blk0 R (c0_ac R 0) (dp_pA R (.cR 0) rfl),
      d_blkS R (c0_ac R 0) (c0_ac R 1) (dp_pA R (.cR 1) rfl),
      d_blkS R (c0_ac R 1) (c0_ac R 2) (dp_pA R (.cR 2) rfl)]
    simp only [dP1_pA, p1LabelBoundary, tele3, tele4,
      mul_add, mul_sub, mul_neg, add_mul, sub_mul, neg_mul, mul_assoc]; abel

set_option maxHeartbeats 800000 in
/-- Relation 4 (`q t α = β t p`) restricted to `∞`. -/
def rel4Inf_pq :
    PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R ((aM R * at_ R * aq0 R 2 + aN R * at_ R * aq1 R 2 -
        pa1 R * at_ R * aV R 3 + pb1 R * at_ R * aZ R 3) * yQ R))
      (p1V R ((aMR R true * at_ R * aq0 R 2 + aNR R true * at_ R * aq1 R 2 -
        spa2 R * at_ R * aV R 3 + spb2 R * at_ R * aZ R 3) * yQ R)) := by
  let b1 : PA R := -(pa0 R * at_ R * aV R 3) + pb0 R * at_ R * aZ R 3
  let b0 : PA R := yP R * ar4 R 2 - aMR R false * at_ R * aq0 R 2 - aNR R false * at_ R * aq1 R 2 +
    spa0 R * at_ R * aV R 2 - spa1 R * at_ R * aV R 3 -
    spb0 R * at_ R * aZ R 2 + spb1 R * at_ R * aZ R 3
  let c1 : PA R := ar4 R 2 * yQ R + pa0 R * at_ R * aVR R 2 - pb0 R * at_ R * aZR R 2
  let c0 : PA R := ar4U R 1 * yQ R - yP R * ar4S R 1 -
    aMR R false * at_ R * aq0R R 1 - aNR R false * at_ R * aq1R R 1 +
    spa0 R * at_ R * aVR R 1 - spa1 R * at_ R * aVR R 2 -
    spb0 R * at_ R * aZR R 1 + spb1 R * at_ R * aZR R 2
  have ht := c0_t (withPin := true) R; have hyP := c0_yP (withPin := true) R
  have hyQ := c0_yQ (withPin := true) R
  refine PQNullAt.ofPath (b₁ := b1) (b₀ := b0) (c₁ := c1) (c₀ := c0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (((c0_pa0 R).mul ht).mul (c0_aV R 3)).neg.add (((c0_pb0 R).mul ht).mul (c0_aZ R 3))
  · have h1 := ((hyP.spec.mul (HasSpec.ofLabel R (.rel4 2) rfl)).sub
      (((HasSpec.ofLabel R (.mnR 0 false) rfl).mul ht.spec).mul (c0_aq0 R 2).spec)).sub
      (((HasSpec.ofLabel R (.mnR 1 false) rfl).mul ht.spec).mul (c0_aq1 R 2).spec)
    have h2 := (h1.add (((hs_spa0 R).mul ht.spec).mul (c0_aV R 2).spec)).sub
      (((hs_spa1 R).mul ht.spec).mul (c0_aV R 3).spec)
    exact (h2.sub (((hs_spb0 R).mul ht.spec).mul (c0_aZ R 2).spec)).add
      (((hs_spb1 R).mul ht.spec).mul (c0_aZ R 3).spec)
  · exact (((HasSpec.ofLabel R (.rel4 2) rfl).mul hyQ.spec).add
      (((c0_pa0 R).mul ht).spec.mul (HasSpec.ofLabel R (.vzR 0 2) rfl))).sub
      (((c0_pb0 R).mul ht).spec.mul (HasSpec.ofLabel R (.vzR 1 2) rfl))
  · have h1 := (((HasSpec.ofLabel R (.rel4U 1) rfl).mul hyQ.spec).sub
      (hyP.spec.mul (HasSpec.ofLabel R (.rel4S 1) rfl))).sub
      (((HasSpec.ofLabel R (.mnR 0 false) rfl).mul ht.spec).mul (HasSpec.ofLabel R (.qR 0 1) rfl))
    have h2 := (h1.sub (((HasSpec.ofLabel R (.mnR 1 false) rfl).mul ht.spec).mul (HasSpec.ofLabel R (.qR 1 1) rfl))).add
      (((hs_spa0 R).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 1) rfl))
    exact ((h2.sub (((hs_spa1 R).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 0 2) rfl))).sub
      (((hs_spb0 R).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 1 1) rfl))).add
      (((hs_spb1 R).mul ht.spec).mul (HasSpec.ofLabel R (.vzR 1 2) rfl))
  · dsimp only [b0, b1]; simp only [map_add, map_sub]
    rw [dp_c0_m R hyP,
      dp_m1_c0_c0 R (HasSpec.ofLabel R (.mnR 0 false) rfl) ht (c0_aq0 R 2),
      dp_m1_c0_c0 R (HasSpec.ofLabel R (.mnR 1 false) rfl) ht (c0_aq1 R 2),
      dp_m1_c0_c0 R (hs_spa0 R) ht (c0_aV R 2), dP1_spa0,
      dp_m1_c0_c0 R (hs_spa1 R) ht (c0_aV R 3), dP1_spa1,
      dp_m1_c0_c0 R (hs_spb0 R) ht (c0_aZ R 2), dP1_spb0,
      dp_m1_c0_c0 R (hs_spb1 R) ht (c0_aZ R 3), dP1_spb1]
    simp only [dP1_pA, p1LabelBoundary, lhs4, show (2 : Fin 3).castSucc = 2 by rfl,
      show (2 : Fin 3).succ = 3 by rfl, mul_add, mul_sub, mul_neg, add_mul, sub_mul, mul_assoc]; abel
  · dsimp only [c1, b1]; simp only [map_add, map_sub]
    rw [dp_m_c0 R (HasSpec.ofLabel R (.rel4 2) rfl) hyQ.closed,
      dp_c0_m R ((c0_pa0 R).mul ht), dp_c0_m R ((c0_pb0 R).mul ht)]
    simp only [dP1_pA, p1LabelBoundary, lhs4, show (2 : Fin 3).castSucc = 2 by rfl,
      show (2 : Fin 3).succ = 3 by rfl, mul_sub, add_mul, sub_mul, neg_mul, mul_assoc]; abel
  · dsimp only [c0, b0, c1]; simp only [map_add, map_sub]
    rw [dp_m_c0 R (HasSpec.ofLabel R (.rel4U 1) rfl) hyQ.closed, dp_c0_m R hyP,
      dp_m1_c0_m R (HasSpec.ofLabel R (.mnR 0 false) rfl) ht,
      dp_m1_c0_m R (HasSpec.ofLabel R (.mnR 1 false) rfl) ht,
      dp_m1_c0_m R (hs_spa0 R) ht, dP1_spa0, dp_m1_c0_m R (hs_spa1 R) ht, dP1_spa1,
      dp_m1_c0_m R (hs_spb0 R) ht, dP1_spb0, dp_m1_c0_m R (hs_spb1 R) ht, dP1_spb1]
    simp only [dP1_pA, p1LabelBoundary, corrS4, corrU4, Fin.castSucc_one, Fin.succ_one_eq_two,
      show (1 : Fin 3).castSucc = 1 by rfl, show (2 : Fin 3).succ = 3 by rfl,
      mul_add, mul_sub, mul_neg, add_mul, sub_mul, neg_mul, mul_assoc]; abel

end InfIdentities

/-! ## Section 2: `H_inf`, `VInf` contraction, and `ν|_∞ ≈ D ∘ c|_∞` -/

section InfEngines

variable (R : Type) [CommRing R]

private lemma np0' : ((Int.negOnePow 0 : ℤˣ) : ℤ) = 1 := by decide
private lemma np1' : ((Int.negOnePow 1 : ℤˣ) : ℤ) = -1 := by decide
private lemma npm1' : ((Int.negOnePow (-1) : ℤˣ) : ℤ) = -1 := by decide
private lemma npm2' : ((Int.negOnePow (-2) : ℤˣ) : ℤ) = 1 := by decide

private def p1InfH20 : (vAlg R).A := hVCast R (.inl 2) (s := 3) rfl 2 0
private def p1InfH21 : (vAlg R).A := hVCast R (.inl 2) (s := 3) rfl 2 1
private def p1InfH22 : (vAlg R).A := hVCast R (.inl 2) (s := 3) rfl 2 2

private lemma p1InfH20_spec : VSpec R 4 0 1 (p1InfH20 R) :=
  hV_spec R (.inl 2) (Fin.cast rfl (2 : Fin 3)) (Fin.cast rfl (0 : Fin 3))
private lemma p1InfH21_spec : VSpec R 4 1 0 (p1InfH21 R) :=
  hV_spec R (.inl 2) (Fin.cast rfl (2 : Fin 3)) (Fin.cast rfl (1 : Fin 3))
private lemma p1InfH22_spec : VSpec R 4 4 (-1) (p1InfH22 R) :=
  hV_spec R (.inl 2) (Fin.cast rfl (2 : Fin 3)) (Fin.cast rfl (2 : Fin 3))

private lemma hV_d_p1Inf (a b : Fin 3) :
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

private lemma p1InfH20_d : (vAlg R).d (p1InfH20 R) = 0 := by
  unfold p1InfH20; rw [hV_d_p1Inf, Fin.sum_univ_three, Fin.sum_univ_three]
  change 0 - ((-1 : ℤ).negOnePow : ℤ) • (0 * hVCast R (.inl 2) (s := 3) rfl 0 0 +
      0 * hVCast R (.inl 2) (s := 3) rfl 1 0 + 0 * hVCast R (.inl 2) (s := 3) rfl 2 0) -
    ((-1 : ℤ).negOnePow : ℤ) • (hVCast R (.inl 2) (s := 3) rfl 2 0 * 0 +
      hVCast R (.inl 2) (s := 3) rfl 2 1 * 0 + hVCast R (.inl 2) (s := 3) rfl 2 2 * 0) = 0
  simp only [zero_mul, mul_zero, add_zero, smul_zero, sub_self]

private lemma p1InfH21_d : (vAlg R).d (p1InfH21 R) = p1InfH20 R * p1V R (xP R) := by
  unfold p1InfH21 p1InfH20; rw [hV_d_p1Inf, Fin.sum_univ_three, Fin.sum_univ_three]
  change 0 - ((-1 : ℤ).negOnePow : ℤ) • (0 * hVCast R (.inl 2) (s := 3) rfl 0 1 +
      0 * hVCast R (.inl 2) (s := 3) rfl 1 1 + 0 * hVCast R (.inl 2) (s := 3) rfl 2 1) -
    ((-1 : ℤ).negOnePow : ℤ) • (hVCast R (.inl 2) (s := 3) rfl 2 0 * p1V R (xP R) +
      hVCast R (.inl 2) (s := 3) rfl 2 1 * 0 + hVCast R (.inl 2) (s := 3) rfl 2 2 * 0) = _
  simp only [zero_mul, mul_zero, add_zero, smul_zero, sub_zero, zero_sub, npm1', neg_one_zsmul, neg_neg]

private lemma p1InfH22_d :
    (vAlg R).d (p1InfH22 R) =
      p1InfH20 R * p1V R (spb2 R) + p1InfH21 R * p1V R (pb1 R) - eV R 4 := by
  unfold p1InfH22 p1InfH21 p1InfH20; rw [hV_d_p1Inf, Fin.sum_univ_three, Fin.sum_univ_three]
  change ((-1 : ℤ).negOnePow : ℤ) • eV R 4 -
    ((-1 : ℤ).negOnePow : ℤ) • (0 * hVCast R (.inl 2) (s := 3) rfl 0 2 +
      0 * hVCast R (.inl 2) (s := 3) rfl 1 2 + 0 * hVCast R (.inl 2) (s := 3) rfl 2 2) -
    ((-1 : ℤ).negOnePow : ℤ) • (hVCast R (.inl 2) (s := 3) rfl 2 0 * p1V R (spb2 R) +
      hVCast R (.inl 2) (s := 3) rfl 2 1 * p1V R (pb1 R) + hVCast R (.inl 2) (s := 3) rfl 2 2 * 0) = _
  simp only [zero_mul, mul_zero, add_zero, smul_zero, sub_zero, npm1', neg_one_zsmul, sub_neg_eq_add]
  abel

private def hInfJ2 : (vAlg R).A := p1InfH20 R * p1V R (yP R * ah1 R)
private def hInfJ3 : (vAlg R).A := p1InfH21 R * p1V R (ah1 R * yR R) - p1InfH20 R * p1V R (ah0 R)

private lemma hInfJ2_spec : VSpec R 4 2 1 (hInfJ2 R) :=
  (p1InfH20_spec R).mul (VSpec.ofC0 ((c0_yP R).mul (c0_h1 R)))

private lemma hInfJ3_spec : VSpec R 4 3 0 (hInfJ3 R) :=
  ((p1InfH21_spec R).mul (VSpec.ofC0 ((c0_h1 R).mul (c0_yR R)))).sub
    ((p1InfH20_spec R).mul (VSpec.ofHS (HasSpec.ofLabel R .h0 rfl)) |>.cast_deg (by ring))

private lemma hInfJ2_d : (vAlg R).d (hInfJ2 R) = 0 := by
  unfold hInfJ2
  rw [vd_mul_rcl R (p1InfH20_spec R).mem (VClosed0.ofC0 ((c0_yP R).mul (c0_h1 R))).closed,
    p1InfH20_d, zero_mul]

private lemma hInfJ3_d : (vAlg R).d (hInfJ3 R) = hInfJ2 R * p1V R (xR R) := by
  unfold hInfJ3 hInfJ2
  rw [vd_sub, vd_mul_rcl R (p1InfH21_spec R).mem (VClosed0.ofC0 ((c0_h1 R).mul (c0_yR R))).closed,
    p1InfH21_d, vd_mul_p1 R (p1InfH20_spec R).mem, p1InfH20_d, zero_mul, zero_sub, sub_neg_eq_add,
    p1V_d, dp_pA]
  simp only [p1LabelBoundary, p1V_sub, p1V_mul, mul_sub, mul_assoc]; abel

private def hInfKb : (vAlg R).A := p1InfH22 R - p1InfH21 R * p1V R (ah1 R * abR R 2)
private def hInfKc : (vAlg R).A :=
  p1InfH21 R * p1V R (ar1 R 2 - ah1 R * acR R 3) + p1InfH20 R * p1V R (pA R (.rel1S 3) rfl)
private def hInfKv : (vAlg R).A :=
  p1InfH21 R * p1V R (ar3 R 1 - ah1 R * avR R 2) + p1InfH20 R * p1V R (pA R (.rel3S 2) rfl)

private lemma hInfKb_spec : VSpec R 4 4 (-1) (hInfKb R) :=
  (p1InfH22_spec R).sub ((p1InfH21_spec R).mul (VSpec.ofHS ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))))

private lemma hInfKc_spec : VSpec R 4 4 (-1) (hInfKc R) :=
  ((p1InfH21_spec R).mul (VSpec.ofHS ((HasSpec.ofLabel R (.rel1 2) rfl).sub ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 3) rfl))))).add
    ((p1InfH20_spec R).mul (VSpec.ofHS (HasSpec.ofLabel R (.rel1S 3) rfl)) |>.cast_deg (by ring))

private lemma hInfKv_spec : VSpec R 4 4 (-1) (hInfKv R) :=
  ((p1InfH21_spec R).mul (VSpec.ofHS ((HasSpec.ofLabel R (.rel3 1) rfl).sub ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 2 2) rfl))))).add
    ((p1InfH20_spec R).mul (VSpec.ofHS (HasSpec.ofLabel R (.rel3S 2) rfl)) |>.cast_deg (by ring))

private lemma hInfKb_d :
    (vAlg R).d (hInfKb R) = hInfJ2 R * p1V R (abR R 3) + hInfJ3 R * p1V R (ab R 2) - eV R 4 := by
  unfold hInfKb hInfJ2 hInfJ3
  rw [vd_sub, p1InfH22_d, vd_mul0 R (p1InfH21_spec R).mem, p1InfH21_d,
    p1V_d, dp_c0_m R (c0_h1 R), dp_pA]
  simp only [p1LabelBoundary, spb2, pb1, p1V_add, p1V_sub, p1V_neg, p1V_mul,
    mul_add, mul_sub, mul_neg, sub_mul, mul_assoc]; abel

private lemma hInfKc_d :
    (vAlg R).d (hInfKc R) = hInfJ2 R * p1V R (acR R 4) + hInfJ3 R * p1V R (ac R 3) := by
  unfold hInfKc hInfJ2 hInfJ3
  rw [vd_add, vd_mul0 R (p1InfH21_spec R).mem, p1InfH21_d, p1V_d, map_sub, dp_pA,
    dp_c0_m R (c0_h1 R), dp_pA, vd_mul_p1 R (p1InfH20_spec R).mem, p1InfH20_d,
    zero_mul, zero_sub, p1V_d, dp_pA]
  simp only [p1LabelBoundary, p1V_add, p1V_sub, p1V_neg, p1V_mul,
    mul_add, mul_sub, mul_neg, sub_mul, mul_assoc]; abel

private lemma hInfKv_d :
    (vAlg R).d (hInfKv R) = hInfJ2 R * p1V R (avR R 3) + hInfJ3 R * p1V R (av R 2) := by
  unfold hInfKv hInfJ2 hInfJ3
  rw [vd_add, vd_mul0 R (p1InfH21_spec R).mem, p1InfH21_d, p1V_d, map_sub, dp_pA,
    dp_c0_m R (c0_h1 R), dp_pA, vd_mul_p1 R (p1InfH20_spec R).mem, p1InfH20_d,
    zero_mul, zero_sub, p1V_d, dp_pA]
  simp only [p1LabelBoundary, p1V_add, p1V_sub, p1V_neg, p1V_mul,
    mul_add, mul_sub, mul_neg, sub_mul, mul_assoc]; abel

private abbrev vInfF : PA R := uInfF R + ac R 3 * at_ R * aq1 R 2 * yQ R
private abbrev vInfH : PA R := uInfH R + acR R 4 * at_ R * aq1 R 2 * yQ R

private def vInfDel (j i : Fin 5) : (vAlg R).A :=
  match j.1, i.1 with
  | 0, 1 => p1V R (xR R)
  | 1, 2 => p1V R (ab R 2 * at_ R)
  | 0, 2 => p1V R (abR R 3 * at_ R)
  | 1, 4 => p1V R (vInfF R)
  | 0, 4 => p1V R (vInfH R)
  | 3, 4 => p1V R (xQ R)
  | _, _ => 0

/-- Row contraction on `p1TestVInf` (`inr 0`) at degree `q = 0` or `q = -1`. -/
private theorem vInf_row {l : Fin 8} (q : ℤ) (x : Fin 5 → (vAlg R).A)
    (hx : ∀ a, VSpec R l ((![2, 3, 5, 6, 7] : Fin 5 → Fin 8) a) (q + (![1, 0, -1, 0, -1] : Fin 5 → ℤ) a) (x a))
    (h0 : (vAlg R).d (x 0) = 0)
    (h1 : (vAlg R).d (x 1) = (q.negOnePow : ℤ) • (x 0 * p1V R (xR R)))
    (h2 : (vAlg R).d (x 2) = (q.negOnePow : ℤ) • (x 0 * p1V R (abR R 3 * at_ R) + x 1 * p1V R (ab R 2 * at_ R)))
    (h3 : (vAlg R).d (x 3) = 0)
    (h4 : (vAlg R).d (x 4) = (q.negOnePow : ℤ) • (x 0 * p1V R (vInfH R) + x 1 * p1V R (vInfF R) + x 3 * p1V R (xQ R))) :
    ∃ y : Fin 5 → (vAlg R).A,
      (∀ b, VSpec R l ((![2, 3, 5, 6, 7] : Fin 5 → Fin 8) b) (q - 1 + (![1, 0, -1, 0, -1] : Fin 5 → ℤ) b) (y b)) ∧
      x 0 = (q.negOnePow : ℤ) • (vAlg R).d (y 0) ∧
      x 1 = y 0 * p1V R (xR R) + (q.negOnePow : ℤ) • (vAlg R).d (y 1) ∧
      x 2 = y 0 * p1V R (abR R 3 * at_ R) + y 1 * p1V R (ab R 2 * at_ R) + (q.negOnePow : ℤ) • (vAlg R).d (y 2) ∧
      x 3 = (q.negOnePow : ℤ) • (vAlg R).d (y 3) ∧
      x 4 = y 0 * p1V R (vInfH R) + y 1 * p1V R (vInfF R) + y 3 * p1V R (xQ R) + (q.negOnePow : ℤ) • (vAlg R).d (y 4) := by
  obtain ⟨y, hy, hdy⟩ := p1V_row_contract R (.inr 0) (s := 5) rfl ![2, 3, 5, 6, 7] ![1, 0, -1, 0, -1]
    (vInfDel R)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R)
    (l := l) (q := q) x hx
    (fun c ↦ by
      fin_cases c <;> rw [Fin.sum_univ_five] <;>
        dsimp [vInfDel, Fin.isValue] <;>
        simp only [mul_zero, add_zero, zero_add, smul_zero, h0, h1, h2, h3, h4])
  refine ⟨y, hy, ?_, ?_, ?_, ?_, ?_⟩
  · have := hdy 0; rw [Fin.sum_univ_five] at this; dsimp [vInfDel, Fin.isValue] at this; simpa only [mul_zero, add_zero, zero_add] using this
  · have := hdy 1; rw [Fin.sum_univ_five] at this; dsimp [vInfDel, Fin.isValue] at this; simpa only [mul_zero, add_zero, zero_add] using this
  · have := hdy 2; rw [Fin.sum_univ_five] at this; dsimp [vInfDel, Fin.isValue] at this; simpa only [mul_zero, add_zero, zero_add] using this
  · have := hdy 3; rw [Fin.sum_univ_five] at this; dsimp [vInfDel, Fin.isValue] at this; simpa only [mul_zero, add_zero, zero_add] using this
  · have := hdy 4; rw [Fin.sum_univ_five] at this; dsimp [vInfDel, Fin.isValue] at this; simpa only [mul_zero, add_zero, zero_add] using this

private lemma hInf_vInf_d :
    (vAlg R).d ((hInfKc R + hInfKv R) * p1V R (at_ R * aq0 R 2 * yQ R) -
      hInfKc R * p1V R (at_ R * aV R 3 * yQ R) +
      hInfKc R * p1V R (at_ R * aq1 R 2 * yQ R)) =
    hInfJ2 R * p1V R (vInfH R) + hInfJ3 R * p1V R (vInfF R) := by
  have hq0 := VClosed0.ofC0 (((c0_t (withPin := true) R).mul (c0_aq0 R 2)).mul (c0_yQ R))
  have hV := VClosed0.ofC0 (((c0_t (withPin := true) R).mul (c0_aV R 3)).mul (c0_yQ R))
  have hq1 := VClosed0.ofC0 (((c0_t (withPin := true) R).mul (c0_aq1 R 2)).mul (c0_yQ R))
  rw [vd_add, vd_sub,
    vd_mul_rcl R ((hInfKc_spec R).add (hInfKv_spec R)).mem hq0.closed,
    vd_mul_rcl R (hInfKc_spec R).mem hV.closed,
    vd_mul_rcl R (hInfKc_spec R).mem hq1.closed,
    vd_add, hInfKc_d, hInfKv_d]
  simp only [vInfH, vInfF, uInfH, uInfF, p1V_add, p1V_sub, p1V_mul,
    mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel

/-- Factorization `ν|_∞ ≈ D ∘ c|_∞` obtained from `Tri1_1` (`inl 6`) and `Tri1_0` (`inl 5`). -/
private theorem nuInf_factor_cInf :
    ∃ (D lam3 lam2 : (vAlg R).A),
      VSpec R 4 4 0 D ∧ VSpec R 3 4 (-1) lam3 ∧ VSpec R 2 4 (-2) lam2 ∧
      (vAlg R).d D = 0 ∧
      p1V R (av R 2) = p1V R (ac R 3) * D + (vAlg R).d lam3 ∧
      p1V R (avR R 3) = p1V R (acR R 4) * D + p1V R (xR R) * lam3 + (vAlg R).d lam2 := by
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
      · simp only [zero_mul, mul_zero, add_zero, zero_add, np1', neg_one_zsmul, p1V_d, dp_pA,
          p1LabelBoundary, p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_add, mul_sub, mul_neg, neg_mul, mul_assoc]; abel
      · simp only [zero_mul, mul_zero, add_zero, zero_add, np0', one_zsmul]
        rw [p1V_d, map_neg, dp_c0_m R (c0_h1 R), dp_pA]
        simp only [p1LabelBoundary, p1V_neg, p1V_mul, mul_neg, mul_assoc]; abel
      · simp only [zero_mul, mul_zero, add_zero, zero_add, np0', one_zsmul]
        rw [p1V_d, map_neg, map_sub, dp_pA, dp_c0_m R (c0_h1 R), dp_pA]
        simp only [p1LabelBoundary, p1V_sub, p1V_neg, p1V_mul, mul_sub, mul_neg, mul_assoc]; abel
      · simp only [zero_mul, mul_zero, add_zero, zero_add, p1V_d, (c0_av R 2).closed, p1V_zero, smul_zero]
      all_goals simp only [zero_mul, add_zero, vd_zero, smul_zero])
  have hy4d : (vAlg R).d (y 4) = 0 := by have := hdy 4; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this; simpa only [zero_mul, add_zero, zero_add, npm2', one_zsmul] using this
  have hy5d : (vAlg R).d (y 5) = 0 := by have := hdy 5; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this; simpa only [zero_mul, add_zero, zero_add, npm2', one_zsmul] using this
  have hy6d : (vAlg R).d (y 6) = 0 := by have := hdy 6; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this; simpa only [zero_mul, add_zero, zero_add, npm2', one_zsmul] using this
  have hy7d : (vAlg R).d (y 7) = 0 := by have := hdy 7; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this; simpa only [zero_mul, add_zero, zero_add, npm2', one_zsmul] using this
  have hy3e : p1V R (ac R 0) * y 4 + p1V R (ac R 1) * y 5 + p1V R (ac R 2) * y 6 +
      p1V R (ac R 3) * y 7 + -((vAlg R).d (y 3)) = p1V R (av R 2) := by
    have := hdy 3; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this
    simpa only [zero_mul, add_zero, zero_add, npm1', neg_one_zsmul] using this
  have hy1e : p1V R (ah1 R * xR R) * y 3 - p1V R (ar1 R 0) * y 4 - p1V R (ar1 R 1) * y 5 -
      p1V R (ar1 R 2) * y 6 - p1V R (ah1 R * acR R 4) * y 7 + (vAlg R).d (y 1) =
      -(p1V R (ah1 R * avR R 3)) := by
    have := hdy 1; rw [Fin.sum_univ_eight] at this; dsimp [δ6, x6, Fin.isValue] at this
    simp only [tri1Alpha, zero_mul, add_zero, zero_add, np0', one_zsmul, p1V_neg, neg_mul] at this
    rw [← this]; abel
  have hy7s : VSpec R 4 4 0 (y 7) := (hy 7).cast_deg (by decide)
  have hy3s : VSpec R 3 4 (-1) (y 3) := (hy 3).cast_deg (by decide)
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
      · have ha : VSpec R 2 4 (-1) (p1V R (acR R 4) * y 7) :=
          ((VSpec.ofHS (HasSpec.ofLabel R (.cR 4) rfl)).mul hy7s).cast_deg (by decide)
        have hb : VSpec R 2 4 (-1) (p1V R (xR R) * y 3) :=
          ((VSpec.ofC0 (c0_xR R)).mul hy3s).cast_deg (by decide)
        exact (((VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 3) rfl)).sub ha).add hb).neg
      · exact (hy 4).cast_deg (by decide)
      · exact (hy 5).cast_deg (by decide)
      · exact (hy 6).cast_deg (by decide))
    (fun b ↦ by
      fin_cases b <;> rw [Fin.sum_univ_five] <;> dsimp [δ5, x5, Fin.isValue]
      · simp only [zero_mul, add_zero, zero_add, neg_one_zsmul, s1, mul_neg, mul_add, mul_sub]
        have hdy1 : (vAlg R).d (y 1) = -(p1V R (ah1 R) * p1V R (avR R 3)) -
            p1V R (ah1 R) * (p1V R (xR R) * y 3) + p1V R (ar1 R 0) * y 4 +
            p1V R (ar1 R 1) * y 5 + p1V R (ar1 R 2) * y 6 +
            p1V R (ah1 R) * (p1V R (acR R 4) * y 7) := by
          have := hy1e; simp only [p1V_mul, mul_assoc] at this; rw [← this]; abel
        rw [hdy1]; abel
      · simp only [zero_mul, add_zero, zero_add, np0', one_zsmul, s1, vd_neg, vd_add, vd_sub,
          vd_mul_rcl R (VSpec.ofHS (HasSpec.ofLabel R (.cR 4) rfl)).mem hy7d,
          vd_mul0_cl R (VSpec.ofC0 (c0_xR R)).mem (VClosed0.ofC0 (c0_xR R)).closed,
          p1V_d, dp_pA, p1LabelBoundary, p1V_mul]
        have h := congrArg (p1V R (xR R) * ·) hy3e
        simp only [mul_add, mul_neg, mul_assoc] at h ⊢
        rw [← h]; abel
      · simp only [zero_mul, add_zero, zero_add, hy4d, smul_zero]
      · simp only [zero_mul, add_zero, zero_add, hy5d, smul_zero]
      · simp only [zero_mul, add_zero, zero_add, hy6d, smul_zero])
  have hw2d : -((vAlg R).d (w 2)) = y 4 := by have := hdw 2; rw [Fin.sum_univ_five] at this; dsimp [δ5, x5, Fin.isValue] at this; simpa only [zero_mul, add_zero, zero_add, npm1', neg_one_zsmul] using this
  have hw3d : -((vAlg R).d (w 3)) = y 5 := by have := hdw 3; rw [Fin.sum_univ_five] at this; dsimp [δ5, x5, Fin.isValue] at this; simpa only [zero_mul, add_zero, zero_add, npm1', neg_one_zsmul] using this
  have hw4d : -((vAlg R).d (w 4)) = y 6 := by have := hdw 4; rw [Fin.sum_univ_five] at this; dsimp [δ5, x5, Fin.isValue] at this; simpa only [zero_mul, add_zero, zero_add, npm1', neg_one_zsmul] using this
  have hw1e : p1V R (xR R * ac R 0) * w 2 + p1V R (xR R * ac R 1) * w 3 +
      p1V R (xR R * ac R 2) * w 4 + (vAlg R).d (w 1) = s1 := by
    have := hdw 1; rw [Fin.sum_univ_five] at this; dsimp [δ5, x5, Fin.isValue] at this
    simpa only [zero_mul, add_zero, zero_add, np0', one_zsmul] using this
  let lam3 := -(p1V R (ac R 0) * w 2 + p1V R (ac R 1) * w 3 + p1V R (ac R 2) * w 4 + y 3)
  have hw1s : VSpec R 2 4 (-2) (w 1) := (hw 1).cast_deg (by decide)
  have hw2s : VSpec R 4 4 (-1) (w 2) := (hw 2).cast_deg (by decide)
  have hw3s : VSpec R 4 4 (-1) (w 3) := (hw 3).cast_deg (by decide)
  have hw4s : VSpec R 4 4 (-1) (w 4) := (hw 4).cast_deg (by decide)
  refine ⟨y 7, lam3, -w 1, hy7s,
    (((((VSpec.ofC0 (c0_ac R 0)).mul hw2s).add ((VSpec.ofC0 (c0_ac R 1)).mul hw3s)).add
      ((VSpec.ofC0 (c0_ac R 2)).mul hw4s)).add hy3s).neg,
    hw1s.neg, hy7d, ?_, ?_⟩
  · dsimp only [lam3]; simp only [vd_neg, vd_add,
      vd_mul0_cl R (VSpec.ofC0 (c0_ac R _)).mem (VClosed0.ofC0 (c0_ac R _)).closed]
    rw [← hy3e, ← hw2d, ← hw3d, ← hw4d]; simp only [mul_neg]; abel
  · dsimp only [lam3]; rw [vd_neg]
    have h1 : p1V R (avR R 3) = p1V R (acR R 4) * y 7 - p1V R (xR R) * y 3 - s1 := by
      dsimp only [s1]; abel
    rw [h1, ← hw1e]; simp only [p1V_mul, mul_neg, mul_add, mul_assoc]; abel

end InfEngines

/-! ## Section 3: `PredInfData` and existence (Proposition 3.9, Step 3) -/

section PredInf

variable (R : Type) [CommRing R]

/-- All point-`∞` (`X = 0`) division nullhomotopies of Proposition 3.9, Step 3,
inside `vAlg R = p1LocV R true`. -/
structure PredInfData : Type where
  /-- Nullhomotopy of `p₀|_∞ = (pa1, spa2)`. -/
  p0 : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (pa1 R)) (p1V R (spa2 R))
  /-- Nullhomotopy of `q₁|_∞ = aq1 2 * yQ`. -/
  q1 : QNullAt R 5 (p1V R (xQ R)) 0 (p1V R (aq1 R 2 * yQ R))
  /-- Nullhomotopy of `u|_∞ = (u2, su2)`. -/
  u : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (u2 R)) (p1V R (su2 R))
  /-- First nullhomotopy of `w` at `∞`: `w|_∞ = (w2, sw2)`. -/
  wFirst : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (w2 R)) (p1V R (sw2 R))
  /-- Second nullhomotopy of `w` at `∞` (double point `X² = 0`): `(w1, sw1)`. -/
  wSecond : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (w1 R)) (p1V R (sw1 R))
  /-- Nullhomotopy of `M|_∞ = (aM, aMR true)`. -/
  m : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (aM R)) (p1V R (aMR R true))
  /-- Nullhomotopy of `Z|_∞ = aZ 3 * yQ`. -/
  z : QNullAt R 5 (p1V R (xQ R)) 0 (p1V R (aZ R 3 * yQ R))

/-- **Proposition 3.9, Step 3**: all point-`∞` nullhomotopies exist in `p1LocV R true`. -/
theorem exists_predInfData : Nonempty (PredInfData R) := by
  have hxP := VClosed0.ofC0 (c0_xP (withPin := true) R)
  have hxQ := VClosed0.ofC0 (c0_xQ (withPin := true) R)
  have hyQ := VClosed0.ofC0 (c0_yQ (withPin := true) R)
  have ht := VClosed0.ofC0 (c0_t (withPin := true) R)
  have hg := VClosed0.ofC0 (c0_g (withPin := true) R)
  have hpa1 := VClosed0.ofC0 (c0_pa1 (withPin := true) R)
  have hpb1 := VClosed0.ofC0 (c0_pb1 (withPin := true) R)
  have hu2 := VClosed0.ofC0 (c0_u2 R)
  have hw2 := VClosed0.ofC0 (c0_w2 R)
  have hw1 := VClosed0.ofC0 (c0_w1 R)
  have hspa2 := VSpec.ofHS (hs_spa2 (withPin := true) R)
  have hspb2 := VSpec.ofHS (hs_spb2 (withPin := true) R)
  have hsu2 := VSpec.ofHS (hs_su2 R)
  have hsw2 := VSpec.ofHS (hs_sw2 R)
  have hsw1 := VSpec.ofHS (hs_sw1 R)
  have hd_spa2 : (vAlg R).d (p1V R (spa2 R)) = p1V R (xP R) * p1V R (pa1 R) := by rw [p1V_d, dP1_spa2, p1V_mul]
  have hd_spb2 : (vAlg R).d (p1V R (spb2 R)) = p1V R (xP R) * p1V R (pb1 R) := by rw [p1V_d, dP1_spb2, p1V_mul]
  have hd_su2 : (vAlg R).d (p1V R (su2 R)) = p1V R (xP R) * p1V R (u2 R) := by rw [p1V_d, d_su2, p1V_mul]
  have hd_sw2 : (vAlg R).d (p1V R (sw2 R)) = p1V R (xP R) * p1V R (w2 R) := by rw [p1V_d, d_sw2, p1V_mul]
  have hd_sw1 : (vAlg R).d (p1V R (sw1 R)) = p1V R (xP R) * p1V R (w1 R) := by rw [p1V_d, d_sw1, p1V_mul]
  have hq0_2y := VClosed0.ofC0 ((c0_aq0 (withPin := true) R 2).mul (c0_yQ R))
  have hq1_2y := VClosed0.ofC0 ((c0_aq1 (withPin := true) R 2).mul (c0_yQ R))
  have htq0 := VClosed0.ofC0 (((c0_t (withPin := true) R).mul (c0_aq0 R 2)).mul (c0_yQ R))
  have htq1 := VClosed0.ofC0 (((c0_t (withPin := true) R).mul (c0_aq1 R 2)).mul (c0_yQ R))
  have hgq1 := VClosed0.ofC0 (((c0_g (withPin := true) R).mul (c0_aq1 R 2)).mul (c0_yQ R))
  -- Step 3.1a: `u2 ≈ pa1` at `∞` from `rel7|_∞ - qp|_∞` and `Q0Inf`.
  have heta_pb1 : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (pb1 R) * (p1V R (ag R - at_ R) * p1V R (aq1 R 2 * yQ R)))
      (p1V R (spb2 R) * (p1V R (ag R - at_ R) * p1V R (aq1 R 2 * yQ R))) :=
    PQNullAt.ofExactRight hpb1.spec hspb2 hpb1.closed hd_spb2
      ((VSpec.ofHS (hs_aEta R)).mul hq1_2y.spec |>.cast_deg (by ring))
      (by rw [vd_mul_rcl R (VSpec.ofHS (hs_aEta R)).mem hq1_2y.closed, p1V_d_eta, p1V_sub])
  have hu_pa_pq : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R ((u2 R - pa1 R) * at_ R) * p1V R (aq0 R 2 * yQ R))
      (p1V R ((su2 R - spa2 R) * at_ R) * p1V R (aq0 R 2 * yQ R)) :=
    (((rel7Inf_pq R).sub (qpInf_pq R)).sub heta_pb1).congr
      (by simp only [add_mul, sub_mul, mul_sub, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, sub_mul, mul_sub, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hupa_t, _⟩⟩ := fork3_cancel_PQ (isFork3_q0Inf R) hxP
    (VSpec.ofC0 (((c0_u2 R).sub (c0_pa1 R)).mul (c0_t R)))
    (VSpec.ofHS (((hs_su2 R).sub (hs_spa2 R)).mul (c0_t R).spec))
    (VClosed0.ofC0 (((c0_u2 R).sub (c0_pa1 R)).mul (c0_t R))).closed
    (by rw [p1V_d, dp_m_c0 R ((hs_su2 R).sub (hs_spa2 R)) (c0_t R).closed, map_sub, d_su2, dP1_spa2,
          ← mul_sub, mul_assoc, p1V_mul, p1V_mul, ← mul_assoc])
    hu_pa_pq
  have hupa_null : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (u2 R - pa1 R)) (p1V R (su2 R - spa2 R)) :=
    (hupa_t.congr (p1V_mul R _ _) (p1V_mul R _ _)).cancelT
      (VSpec.ofC0 ((c0_u2 R).sub (c0_pa1 R))) (VSpec.ofHS ((hs_su2 R).sub (hs_spa2 R)))
      (VClosed0.ofC0 ((c0_u2 R).sub (c0_pa1 R))).closed
      (by rw [p1V_d, map_sub, d_su2, dP1_spa2, ← mul_sub, p1V_mul])
  -- Step 3.1b: `c3i t ≈ pa1 g` and `(c3i + v2i - w2) t ≈ 0` from `rel5 3` and `rel6 2`.
  have hr5_3 : PNullAt R 5 (p1V R (xP R)) 0
      (p1V R (c3i R * at_ R - pa1 R * ag R)) (p1V R (sc3i R * at_ R - spa2 R * ag R)) :=
    ⟨p1V R (ar5 R 3), p1V R (-(pA R (.rel5S 3) rfl)),
     VSpec.ofHS (HasSpec.ofLabel R (.rel5 3) rfl), VSpec.ofHS (HasSpec.ofLabel R (.rel5S 3) rfl).neg,
     by rw [p1V_d, dp_pA]; rfl,
     by rw [p1V_d, map_neg, dp_pA]; simp only [p1LabelBoundary, sc3i, p1V_add, p1V_sub, p1V_neg, p1V_zsmul, p1V_mul, sub_mul, add_mul, neg_mul, mul_assoc]; abel⟩
  have hr6_2 : PNullAt R 5 (p1V R (xP R)) 0
      (p1V R (aiota1 R * (aa R 2 - av R 2) * at_ R - pa1 R * ag R))
      (p1V R ((sw2 R - (aiota01 R * avR R 3 - aiotaRX R * av R 2)) * at_ R - spa2 R * ag R)) :=
    ⟨p1V R (ar6 R 2), p1V R (-(pA R (.rel6S 3) rfl)),
     VSpec.ofHS (HasSpec.ofLabel R (.rel6 2) rfl), VSpec.ofHS (HasSpec.ofLabel R (.rel6S 3) rfl).neg,
     by rw [p1V_d, dp_pA]; rfl,
     by rw [p1V_d, map_neg, dp_pA]; simp only [p1LabelBoundary, sw2, p1V_add, p1V_sub, p1V_neg, p1V_zsmul, p1V_mul, mul_sub, sub_mul, add_mul, neg_mul, mul_assoc]; abel⟩
  -- Step 3.1c: `ι|_∞ * fV ≈ 0 mod xQ` as a `P|_∞ → Q|_∞` map.
  obtain ⟨hr2, hr2_b1, hr2_b0⟩ := rel2Inf_pq R
  have heta_pa1 : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (pa1 R) * (p1V R (ag R - at_ R) * p1V R (aq1 R 2 * yQ R)))
      (p1V R (spa2 R) * (p1V R (ag R - at_ R) * p1V R (aq1 R 2 * yQ R))) :=
    PQNullAt.ofExactRight hpa1.spec hspa2 hpa1.closed hd_spa2
      ((VSpec.ofHS (hs_aEta R)).mul hq1_2y.spec |>.cast_deg (by ring))
      (by rw [vd_mul_rcl R (VSpec.ofHS (hs_aEta R)).mem hq1_2y.closed, p1V_d_eta, p1V_sub])
  have hiota_vInf : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (aiota1 R) * p1V R (vInfF R))
      (p1V R (aiota01 R) * p1V R (vInfH R) + p1V R (-(aiotaRX R)) * p1V R (vInfF R)) :=
    ((((hr2.add ((hr5_3.sub hr6_2).ofPNull hq0_2y)).add (hr5_3.ofPNull hq1_2y)).sub
      (hupa_null.ofPNull htq1)).add heta_pa1).congr
      (by simp only [vInfF, uInfF, w2, u2, c3i, p1V_add, p1V_sub, p1V_mul,
            mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel)
      (by simp only [vInfH, vInfF, uInfH, uInfF, sw2, su2, sc3i, p1V_add, p1V_sub, p1V_neg, p1V_mul,
            mul_add, mul_sub, mul_neg, add_mul, sub_mul, neg_mul, mul_assoc]; abel)
  -- Step 3.1d: Contract `ξ = ι|_∞ - (pa1, spa2) * H_inf` via `p1TestVInf` at `l = 1` then `l = 0`.
  let kV : (vAlg R).A := (hInfKc R + hInfKv R) * p1V R (at_ R * aq0 R 2 * yQ R) -
    hInfKc R * p1V R (at_ R * aV R 3 * yQ R) + hInfKc R * p1V R (at_ R * aq1 R 2 * yQ R)
  have hkV_spec : VSpec R 4 7 (-1) kV :=
    (((hInfKc_spec R).add (hInfKv_spec R)).mul htq0.spec).sub
      ((hInfKc_spec R).mul (VSpec.ofC0 (((c0_t R).mul (c0_aV R 3)).mul (c0_yQ R)))) |>.add
      ((hInfKc_spec R).mul htq1.spec)
  let h1_0 : (vAlg R).A := -(p1V R (pa1 R) * hInfJ2 R)
  let h1_1 : (vAlg R).A := p1V R (aiota1 R) - p1V R (pa1 R) * hInfJ3 R
  let h1_2 : (vAlg R).A := hupa_null.h₁ * p1V R (at_ R) - p1V R (pa1 R) * (hInfKb R * p1V R (at_ R))
  let h1_4 : (vAlg R).A := hiota_vInf.c₁ - p1V R (pa1 R) * kV
  let x1v : Fin 5 → (vAlg R).A := fun i ↦ match i.1 with
    | 0 => h1_0 | 1 => h1_1 | 2 => h1_2 | 3 => hiota_vInf.b₁ | _ => h1_4
  obtain ⟨y1, hy1, hy1_0, hy1_1, hy1_2, hy1_3, hy1_4⟩ := vInf_row R (l := 1) 0 x1v
    (fun a ↦ by
      fin_cases a <;> dsimp [x1v, h1_0, h1_1, h1_2, h1_4]
      · exact (hpa1.spec.mul (hInfJ2_spec R)).neg.cast_deg (by decide)
      · exact ((VSpec.ofC0 (c0_iota1 R)).sub (hpa1.spec.mul (hInfJ3_spec R))).cast_deg (by decide)
      · exact (((hupa_null.h₁_spec.mul ht.spec).cast_deg (by decide)).sub
          (hpa1.spec.mul ((hInfKb_spec R).mul ht.spec))).cast_deg (by decide)
      · exact hiota_vInf.b₁_spec.cast_deg (by decide)
      · exact (hiota_vInf.c₁_spec.sub (hpa1.spec.mul hkV_spec)).cast_deg (by decide))
    (by change (vAlg R).d (-(p1V R (pa1 R) * hInfJ2 R)) = 0
        rw [vd_neg, vd_mul_cl R hpa1.spec.mem hpa1.closed (hInfJ2_d R), neg_zero])
    (by change (vAlg R).d h1_1 = (Int.negOnePow 0 : ℤ) • (h1_0 * p1V R (xR R))
        dsimp only [h1_1, h1_0]; rw [np0', one_zsmul, vd_sub, (VClosed0.ofC0 (c0_iota1 R)).closed,
          vd_mul0_cl R hpa1.spec.mem hpa1.closed, hInfJ3_d R, neg_mul, mul_assoc]; abel)
    (by change (vAlg R).d h1_2 = (Int.negOnePow 0 : ℤ) • (h1_0 * p1V R (abR R 3 * at_ R) + h1_1 * p1V R (ab R 2 * at_ R))
        dsimp only [h1_2, h1_0, h1_1]; rw [np0', one_zsmul, vd_sub,
          vd_mul_rcl R hupa_null.h₁_spec.mem ht.closed, hupa_null.dh₁,
          vd_mul0_cl R hpa1.spec.mem hpa1.closed, vd_mul_rcl R (hInfKb_spec R).mem ht.closed, hInfKb_d]
        simp only [u2, p1V_sub, p1V_mul, mul_sub, mul_add, sub_mul, add_mul, neg_mul, mul_assoc]
        have he : p1V R (pa1 R) * (eV R 4 * p1V R (at_ R)) = p1V R (pa1 R) * p1V R (at_ R) := congrArg _ ht.spec.left
        rw [he]; abel)
    (by exact hiota_vInf.db₁)
    (by change (vAlg R).d h1_4 = (Int.negOnePow 0 : ℤ) • (h1_0 * p1V R (vInfH R) + h1_1 * p1V R (vInfF R) + hiota_vInf.b₁ * p1V R (xQ R))
        dsimp only [h1_4, h1_0, h1_1]; rw [np0', one_zsmul, vd_sub, hiota_vInf.dc₁,
          vd_mul0_cl R hpa1.spec.mem hpa1.closed, hInf_vInf_d R]
        simp only [mul_add, mul_sub, sub_mul, neg_mul, mul_assoc]; abel)
  rw [np0', one_zsmul] at hy1_0 hy1_1 hy1_2 hy1_3 hy1_4
  change h1_0 = _ at hy1_0; change h1_1 = _ at hy1_1; change h1_2 = _ at hy1_2
  change hiota_vInf.b₁ = _ at hy1_3; change h1_4 = _ at hy1_4
  have hy1s0 : VSpec R 1 2 0 (y1 0) := (hy1 0).cast_deg (by decide)
  have hy1s1 : VSpec R 1 3 (-1) (y1 1) := (hy1 1).cast_deg (by decide)
  have hy1s2 : VSpec R 1 5 (-2) (y1 2) := (hy1 2).cast_deg (by decide)
  have hy1s3 : VSpec R 1 6 (-1) (y1 3) := (hy1 3).cast_deg (by decide)
  have hy1s4 : VSpec R 1 7 (-2) (y1 4) := (hy1 4).cast_deg (by decide)
  let h0_0 := p1V R (aiota01 R) - p1V R (spa2 R) * hInfJ2 R - p1V R (xP R) * y1 0
  let h0_1 := p1V R (-(aiotaRX R)) - p1V R (spa2 R) * hInfJ3 R - p1V R (xP R) * y1 1
  let h0_2 := -(hupa_null.h₀ * p1V R (at_ R) + p1V R (spa2 R) * (hInfKb R * p1V R (at_ R)) + p1V R (xP R) * y1 2)
  let h0_3 := hiota_vInf.b₀ - p1V R (xP R) * y1 3
  let h0_4 := -(hiota_vInf.c₀ + p1V R (spa2 R) * kV + p1V R (xP R) * y1 4)
  let x0v : Fin 5 → (vAlg R).A := fun i ↦ match i.1 with
    | 0 => h0_0 | 1 => h0_1 | 2 => h0_2 | 3 => h0_3 | _ => h0_4
  obtain ⟨y0, hy0, hy0_0, hy0_1, _, _, _⟩ := vInf_row R (l := 0) (-1) x0v
    (fun a ↦ by
      fin_cases a <;> dsimp [x0v, h0_0, h0_1, h0_2, h0_3, h0_4]
      · exact (((VSpec.ofC0 (c0_iota01 R)).sub ((hspa2.mul (hInfJ2_spec R)).cast_deg (by decide))).sub
          (hxP.spec.mul hy1s0))
      · exact (((VSpec.ofHS (HasSpec.ofLabel R .iotaRX rfl).neg).sub (hspa2.mul (hInfJ3_spec R))).sub
          (hxP.spec.mul hy1s1))
      · exact ((((hupa_null.h₀_spec.mul ht.spec).cast_deg (by decide)).add
          (hspa2.mul ((hInfKb_spec R).mul ht.spec))).add
          (hxP.spec.mul hy1s2)).neg
      · exact (hiota_vInf.b₀_spec.sub (hxP.spec.mul hy1s3))
      · exact ((hiota_vInf.c₀_spec.add (hspa2.mul hkV_spec)).add
          (hxP.spec.mul hy1s4)).neg)
    (by change (vAlg R).d h0_0 = 0; dsimp only [h0_0]
        rw [vd_sub, vd_sub, (VClosed0.ofC0 (c0_iota01 R)).closed,
          vd_mul_rcl R hspa2.mem (hInfJ2_d R), hd_spa2,
          vd_mul0_cl R hxP.spec.mem hxP.closed, ← hy1_0]; dsimp only [h1_0]; simp only [mul_neg, mul_assoc]; abel)
    (by change (vAlg R).d h0_1 = (Int.negOnePow (-1) : ℤ) • (h0_0 * p1V R (xR R)); dsimp only [h0_1, h0_0]
        rw [npm1', neg_one_zsmul, vd_sub, vd_sub, p1V_d, map_neg, dp_pA,
          vd_mul_m1 R hspa2.mem, hd_spa2, hInfJ3_d, vd_mul0_cl R hxP.spec.mem hxP.closed]
        have hd1 : (vAlg R).d (y1 1) = p1V R (aiota1 R) - p1V R (pa1 R) * hInfJ3 R - y1 0 * p1V R (xR R) := by
          dsimp only [h1_1] at hy1_1; rw [hy1_1]; abel
        rw [hd1]; simp only [p1LabelBoundary, p1V_sub, p1V_neg, p1V_mul, mul_sub, sub_mul, mul_assoc]; abel)
    (by change (vAlg R).d h0_2 = (Int.negOnePow (-1) : ℤ) • (h0_0 * p1V R (abR R 3 * at_ R) + h0_1 * p1V R (ab R 2 * at_ R))
        dsimp only [h0_2, h0_0, h0_1]; rw [npm1', neg_one_zsmul, vd_neg, vd_add, vd_add,
          vd_mul_rcl R hupa_null.h₀_spec.mem ht.closed, hupa_null.dh₀,
          vd_mul_m1 R hspa2.mem, hd_spa2, vd_mul_rcl R (hInfKb_spec R).mem ht.closed, hInfKb_d,
          vd_mul0_cl R hxP.spec.mem hxP.closed]
        have hd2 : (vAlg R).d (y1 2) = h1_2 - y1 0 * p1V R (abR R 3 * at_ R) - y1 1 * p1V R (ab R 2 * at_ R) := by
          rw [hy1_2]; abel
        rw [hd2]; dsimp only [h1_2]
        simp only [su2, p1V_sub, p1V_neg, p1V_mul, mul_add, mul_sub, add_mul, sub_mul, neg_mul, mul_assoc]
        have he : p1V R (spa2 R) * (eV R 4 * p1V R (at_ R)) = p1V R (spa2 R) * p1V R (at_ R) := congrArg _ ht.spec.left
        rw [he]; abel)
    (by change (vAlg R).d h0_3 = 0; dsimp only [h0_3]
        rw [vd_sub, hiota_vInf.db₀, vd_mul0_cl R hxP.spec.mem hxP.closed, ← hy1_3]; abel)
    (by change (vAlg R).d h0_4 = (Int.negOnePow (-1) : ℤ) • (h0_0 * p1V R (vInfH R) + h0_1 * p1V R (vInfF R) + h0_3 * p1V R (xQ R))
        dsimp only [h0_4, h0_0, h0_1, h0_3]; rw [npm1', neg_one_zsmul, vd_neg, vd_add, vd_add, hiota_vInf.dc₀,
          vd_mul_m1 R hspa2.mem, hd_spa2, hInf_vInf_d R, vd_mul0_cl R hxP.spec.mem hxP.closed]
        have hd4 : (vAlg R).d (y1 4) = h1_4 - y1 0 * p1V R (vInfH R) - y1 1 * p1V R (vInfF R) - y1 3 * p1V R (xQ R) := by
          rw [hy1_4]; abel
        rw [hd4]; dsimp only [h1_4]
        simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel)
  rw [npm1', neg_one_zsmul] at hy0_0 hy0_1
  change h0_0 = _ at hy0_0; change h0_1 = _ at hy0_1
  have hy0s0 : VSpec R 0 2 (-1) (y0 0) := (hy0 0).cast_deg (by decide)
  have hy0s1 : VSpec R 0 3 (-2) (y0 1) := (hy0 1).cast_deg (by decide)
  -- Extract `pa1 g ≈ 0` at `∞` via `c|_∞` and `rel5 3`, then cancel `g`!
  have hpa1g_null : PNullAt R 5 (p1V R (xP R)) 0 (p1V R (pa1 R) * p1V R (ag R)) (p1V R (spa2 R) * p1V R (ag R)) := by
    let w1g := (y1 0 * p1V R (acR R 4) + y1 1 * p1V R (ac R 3) + p1V R (pa1 R) * hInfKc R) * p1V R (at_ R) - p1V R (ar5 R 3)
    let w0g := (-y0 0 * p1V R (acR R 4) - y0 1 * p1V R (ac R 3) - p1V R (spa2 R) * hInfKc R) * p1V R (at_ R) + p1V R (pA R (.rel5S 3) rfl)
    have hm1a : VSpec R 1 4 (-1) (y1 0 * p1V R (acR R 4)) := (hy1s0.mul (VSpec.ofHS (HasSpec.ofLabel R (.cR 4) rfl))).cast_deg (by decide)
    have hm1b : VSpec R 1 4 (-1) (y1 1 * p1V R (ac R 3)) := (hy1s1.mul (VSpec.ofC0 (c0_ac R 3))).cast_deg (by decide)
    have hm1c : VSpec R 1 4 (-1) (p1V R (pa1 R) * hInfKc R) := (hpa1.spec.mul (hInfKc_spec R)).cast_deg (by decide)
    have hm1 : VSpec R 1 4 (-1) (y1 0 * p1V R (acR R 4) + y1 1 * p1V R (ac R 3) + p1V R (pa1 R) * hInfKc R) := (hm1a.add hm1b).add hm1c
    have hm0a : VSpec R 0 4 (-2) (-y0 0 * p1V R (acR R 4)) := (hy0s0.neg.mul (VSpec.ofHS (HasSpec.ofLabel R (.cR 4) rfl))).cast_deg (by decide)
    have hm0b : VSpec R 0 4 (-2) (y0 1 * p1V R (ac R 3)) := (hy0s1.mul (VSpec.ofC0 (c0_ac R 3))).cast_deg (by decide)
    have hm0c : VSpec R 0 4 (-2) (p1V R (spa2 R) * hInfKc R) := (hspa2.mul (hInfKc_spec R)).cast_deg (by decide)
    have hm0 : VSpec R 0 4 (-2) (-y0 0 * p1V R (acR R 4) - y0 1 * p1V R (ac R 3) - p1V R (spa2 R) * hInfKc R) := (hm0a.sub hm0b).sub hm0c
    refine ⟨w1g, w0g,
      (hm1.mul ht.spec).sub (VSpec.ofHS (HasSpec.ofLabel R (.rel5 3) rfl)),
      (hm0.mul ht.spec).add (VSpec.ofHS (HasSpec.ofLabel R (.rel5S 3) rfl)), ?_, ?_⟩
    · dsimp only [w1g]
      rw [vd_sub, vd_mul_rcl R hm1.mem ht.closed, vd_add, vd_add,
        vd_mul0 R hy1s0.mem,
        vd_mul_rcl R hy1s1.mem (VClosed0.ofC0 (c0_ac R 3)).closed,
        vd_mul0_cl R hpa1.spec.mem hpa1.closed, hInfKc_d, p1V_d, dp_pA, p1V_d, dp_pA]
      dsimp only [h1_0] at hy1_0; dsimp only [h1_1] at hy1_1
      have hd0 : (vAlg R).d (y1 0) = -(p1V R (pa1 R) * hInfJ2 R) := hy1_0.symm
      have hd1 : (vAlg R).d (y1 1) = p1V R (aiota1 R) - p1V R (pa1 R) * hInfJ3 R - y1 0 * p1V R (xR R) := by rw [hy1_1]; abel
      rw [hd0, hd1]; simp only [p1LabelBoundary, p1V_sub, p1V_mul, mul_add, add_mul, sub_mul, neg_mul, mul_assoc]; abel
    · dsimp only [w0g, w1g]
      rw [vd_add, vd_mul_rcl R hm0.mem ht.closed, vd_sub, vd_sub,
        vd_mul_m1 R hy0s0.neg.mem, vd_neg,
        vd_mul_rcl R hy0s1.mem (VClosed0.ofC0 (c0_ac R 3)).closed,
        vd_mul_m1 R hspa2.mem, hd_spa2, hInfKc_d, p1V_d, dp_pA, p1V_d, dp_pA]
      dsimp only [h0_0] at hy0_0; dsimp only [h0_1] at hy0_1
      have hd0 : -((vAlg R).d (y0 0)) = p1V R (aiota01 R) - p1V R (spa2 R) * hInfJ2 R - p1V R (xP R) * y1 0 := hy0_0.symm
      have hd1 : (vAlg R).d (y0 1) = -(p1V R (-(aiotaRX R)) - p1V R (spa2 R) * hInfJ3 R - p1V R (xP R) * y1 1 - y0 0 * p1V R (xR R)) := by rw [hy0_1]; abel
      rw [hd0, hd1]; simp only [p1LabelBoundary, p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_add, mul_sub,
        add_mul, sub_mul, neg_mul, mul_neg, mul_assoc]; abel
  have hp0_null : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (pa1 R)) (p1V R (spa2 R)) :=
    hpa1g_null.cancelG hpa1.spec hspa2 hpa1.closed hd_spa2
  -- Also record the nullhomotopy of `ι|_∞ = (iota01, iota1, -iotaRX)` for `M|_∞`!
  let z1_0 := y1 0 + hp0_null.h₁ * hInfJ2 R
  let z1_1 := y1 1 + hp0_null.h₁ * hInfJ3 R
  let z0_0 := y0 0 - hp0_null.h₀ * hInfJ2 R
  let z0_1 := y0 1 - hp0_null.h₀ * hInfJ3 R
  have hz1_0_s : VSpec R 1 2 0 z1_0 := hy1s0.add ((hp0_null.h₁_spec.mul (hInfJ2_spec R)).cast_deg (by decide))
  have hz1_1_s : VSpec R 1 3 (-1) z1_1 := hy1s1.add (hp0_null.h₁_spec.mul (hInfJ3_spec R))
  have hz0_0_s : VSpec R 0 2 (-1) z0_0 := hy0s0.sub ((hp0_null.h₀_spec.mul (hInfJ2_spec R)).cast_deg (by decide))
  have hz0_1_s : VSpec R 0 3 (-2) z0_1 := hy0s1.sub (hp0_null.h₀_spec.mul (hInfJ3_spec R))
  have hz1_0_d : (vAlg R).d z1_0 = 0 := by
    dsimp only [z1_0]; rw [vd_add, vd_mul_rcl R hp0_null.h₁_spec.mem (hInfJ2_d R), hp0_null.dh₁, ← hy1_0]
    dsimp only [h1_0]; abel
  have hiota1_eq : p1V R (aiota1 R) = z1_0 * p1V R (xR R) + (vAlg R).d z1_1 := by
    dsimp only [z1_0, z1_1]; rw [vd_add, vd_mul_m1 R hp0_null.h₁_spec.mem, hp0_null.dh₁, hInfJ3_d]
    have hd1 : (vAlg R).d (y1 1) = p1V R (aiota1 R) - p1V R (pa1 R) * hInfJ3 R - y1 0 * p1V R (xR R) := by
      dsimp only [h1_1] at hy1_1; rw [hy1_1]; abel
    rw [hd1]; simp only [add_mul, mul_assoc]; abel
  have hiota01_eq : p1V R (aiota01 R) = p1V R (xP R) * z1_0 - (vAlg R).d z0_0 := by
    dsimp only [z1_0, z0_0]; rw [vd_sub, vd_mul_rcl R hp0_null.h₀_spec.mem (hInfJ2_d R), hp0_null.dh₀]
    have hd0 : (vAlg R).d (y0 0) = -(p1V R (aiota01 R) - p1V R (spa2 R) * hInfJ2 R - p1V R (xP R) * y1 0) := by
      dsimp only [h0_0] at hy0_0; rw [hy0_0, neg_neg]
    rw [hd0]; simp only [mul_add, sub_mul, mul_assoc]; abel
  have hiotaRX_eq : -(p1V R (aiotaRX R)) = p1V R (xP R) * z1_1 + z0_0 * p1V R (xR R) - (vAlg R).d z0_1 := by
    dsimp only [z1_1, z0_0, z0_1]; rw [vd_sub, vd_mul_m2 R hp0_null.h₀_spec.mem, hp0_null.dh₀, hInfJ3_d]
    have hd1 : (vAlg R).d (y0 1) = -(p1V R (-(aiotaRX R)) - p1V R (spa2 R) * hInfJ3 R - p1V R (xP R) * y1 1 - y0 0 * p1V R (xR R)) := by
      dsimp only [h0_1] at hy0_1; rw [hy0_1]; abel
    rw [hd1]; simp only [p1V_neg, mul_add, sub_mul, mul_assoc]; abel
  -- Step 3.2: `q₁|_∞ ≈ 0` from `qp|_∞` and `p₀|_∞ ≈ 0`, cancel `P1Inf` and `t`.
  have hq1_pq : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (pb1 R) * p1V R (at_ R * aq1 R 2 * yQ R))
      (p1V R (spb2 R) * p1V R (at_ R * aq1 R 2 * yQ R)) :=
    ((qpInf_pq R).sub (hp0_null.ofPNull htq0)).congr
      (by simp only [add_mul, p1V_add, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, p1V_add, p1V_mul, mul_assoc]; abel)
  obtain ⟨htq1_null⟩ := cone3_cancel_modQ (isCone3_p1Inf R) hxQ htq1.spec htq1.closed hq1_pq
  have hq1_null : QNullAt R 5 (p1V R (xQ R)) 0 (p1V R (aq1 R 2 * yQ R)) :=
    (htq1_null.congr (by simp only [p1V_mul, mul_assoc])).cancelT hq1_2y.spec hq1_2y.closed
  -- Step 3.3: `u|_∞ ≈ 0` from `(u2 - pa1) ≈ 0` and `pa1 ≈ 0`.
  have hu2_null : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (u2 R)) (p1V R (su2 R)) :=
    (hupa_null.add hp0_null).congr (by rw [p1V_sub]; abel) (by rw [p1V_sub]; abel)
  -- Step 3.4a: `w|_∞ ≈ 0` from `rel2|_∞`, `u|_∞ ≈ 0`, `c3i t ≈ pa1 g ≈ 0`, cancel `Q0Inf` and `t`.
  have hc3t_null : PNullAt R 5 (p1V R (xP R)) 0 (p1V R (c3i R * at_ R)) (p1V R (sc3i R * at_ R)) :=
    (hr5_3.add (hp0_null.mulRight hg)).congr (by simp only [p1V_sub, p1V_mul]; abel)
      (by simp only [p1V_sub, p1V_mul]; abel)
  have hw2_pq : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (w2 R * at_ R) * p1V R (aq0 R 2 * yQ R))
      (p1V R (sw2 R * at_ R) * p1V R (aq0 R 2 * yQ R)) :=
    ((hr2.sub (hu2_null.ofPNull htq1)).add
      (hc3t_null.ofPNull (VClosed0.ofC0 ((c0_aV R 3).mul (c0_yQ R))))).congr
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hw2t_null, _⟩⟩ := fork3_cancel_PQ (isFork3_q0Inf R) hxP
    (VSpec.ofC0 ((c0_w2 R).mul (c0_t R))) (VSpec.ofHS ((hs_sw2 R).mul (c0_t R).spec))
    (VClosed0.ofC0 ((c0_w2 R).mul (c0_t R))).closed
    (by rw [p1V_d, dp_m_c0 R (hs_sw2 R) (c0_t R).closed, d_sw2, mul_assoc, p1V_mul])
    hw2_pq
  have hw2_null : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (w2 R)) (p1V R (sw2 R)) :=
    (hw2t_null.congr (p1V_mul R _ _) (p1V_mul R _ _)).cancelT hw2.spec hsw2 hw2.closed hd_sw2
  -- Step 3.4b: `w|_∞² = (w1, sw1) ≈ 0` from `(rel2I_D1, rel2I_D0) ≈ 0` and `rel2I_lin_path`.
  let hr2_0 : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (0 * p1V R (aq0 R 2 * yQ R)) (0 * p1V R (aq0 R 2 * yQ R)) :=
    (((hr2.sub (hw2_null.ofPNull htq0)).sub (hu2_null.ofPNull htq1)).add
      (hc3t_null.ofPNull (VClosed0.ofC0 ((c0_aV R 3).mul (c0_yQ R))))).congr
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, zero_mul, mul_assoc]; abel)
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, zero_mul, mul_assoc]; abel)
  obtain ⟨⟨_, hD_raw⟩⟩ := fork3_cancel_PQ (isFork3_q0Inf R) hxP
    VSpec.zero VSpec.zero (vd_zero R) (by rw [vd_zero, mul_zero]) hr2_0
  have hD_null : PNullAt R 6 (p1V R (xP R)) 0 (p1V R (rel2I_D1 R)) (p1V R (rel2I_D0 R)) :=
    hD_raw.congr (by change hr2.b₁ - 0 - 0 + 0 = _; rw [hr2_b1]; abel)
      (by change hr2.b₀ - 0 - 0 + 0 = _; rw [hr2_b0]; abel)
  have hc2t_null : PNullAt R 5 (p1V R (xP R)) 0 (p1V R (c2i R * at_ R)) (p1V R (sc2i R * at_ R)) :=
    ⟨p1V R (ar5 R 2), p1V R (-(pA R (.rel5S 2) rfl)),
     VSpec.ofHS (HasSpec.ofLabel R (.rel5 2) rfl), VSpec.ofHS (HasSpec.ofLabel R (.rel5S 2) rfl).neg,
     by rw [p1V_d, dp_pA]; rfl,
     by rw [p1V_d, map_neg, dp_pA]; simp only [p1LabelBoundary, sc2i, p1V_sub, p1V_neg, p1V_mul,
          add_mul, sub_mul, neg_mul, mul_assoc]; abel⟩
  have hu1_q1 : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (u1 R * at_ R * aq1 R 2 * yQ R)) (p1V R (su1 R * at_ R * aq1 R 2 * yQ R)) :=
    (PQNullAt.ofQNull (VSpec.ofC0 ((c0_u1 R).mul (c0_t R)))
      (VSpec.ofHS ((hs_su1 R).mul (c0_t R).spec))
      (VClosed0.ofC0 ((c0_u1 R).mul (c0_t R))).closed
      (by rw [p1V_d, dp_m_c0 R (hs_su1 R) (c0_t R).closed, d_su1, mul_assoc, p1V_mul])
      hq1_null).congr (by simp only [p1V_mul, mul_assoc]) (by simp only [p1V_mul, mul_assoc])
  have hw1_pq : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (w1 R * at_ R) * p1V R (aq0 R 2 * yQ R))
      (p1V R (sw1 R * at_ R) * p1V R (aq0 R 2 * yQ R)) :=
    ((((rel2I_lin_path R).add (hD_null.ofPNull hyQ)).sub hu1_q1).add
      (hc2t_null.ofPNull (VClosed0.ofC0 ((c0_aV R 3).mul (c0_yQ R))))).congr
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
  obtain ⟨⟨hw1t_null, _⟩⟩ := fork3_cancel_PQ (isFork3_q0Inf R) hxP
    (VSpec.ofC0 ((c0_w1 R).mul (c0_t R))) (VSpec.ofHS ((hs_sw1 R).mul (c0_t R).spec))
    (VClosed0.ofC0 ((c0_w1 R).mul (c0_t R))).closed
    (by rw [p1V_d, dp_m_c0 R (hs_sw1 R) (c0_t R).closed, d_sw1, mul_assoc, p1V_mul])
    hw1_pq
  have hw1_null : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (w1 R)) (p1V R (sw1 R)) :=
    (hw1t_null.congr (p1V_mul R _ _) (p1V_mul R _ _)).cancelT hw1.spec hsw1 hw1.closed hd_sw1
  -- Step 3.5: `M|_∞ ≈ 0` from `ν|_∞ ≈ D ∘ c|_∞`, `ι|_∞ ≈ 0`, `c2i ≈ 0`, `w1 ≈ 0`, and `rel6 1`.
  obtain ⟨D, lam3, lam2, hD, hlam3, hlam2, hdD, hv2_eq, hvR3_eq⟩ := nuInf_factor_cInf R
  have hc2_null : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (c2i R)) (p1V R (sc2i R)) :=
    (hc2t_null.congr (p1V_mul R _ _) (p1V_mul R _ _)).cancelT
      (VSpec.ofC0 (c0_c2i R)) (VSpec.ofHS (hs_sc2i R))
      (VClosed0.ofC0 (c0_c2i R)).closed (by rw [p1V_d, d_sc2i, p1V_mul])
  let hv1_h1 := hc2_null.h₁ * D - z1_1 * (p1V R (ac R 2) * D) - z1_0 * (p1V R (acR R 3) * D) +
    z1_0 * (p1V R (yR R) * lam3) + z1_0 * p1V R (avR R 2) + z1_1 * p1V R (av R 1)
  let hv1_h0 := hc2_null.h₀ * D + z0_1 * (p1V R (ac R 2) * D) + z0_0 * (p1V R (acR R 3) * D) -
    (z0_0 * p1V R (yR R) - p1V R (aiotaR0 R)) * lam3 + p1V R (aiota00 R) * lam2 -
    z0_1 * p1V R (av R 1) - z0_0 * p1V R (avR R 2)
  have hv1_null : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (v1i R)) (p1V R (sv1i R)) := by
    have hD0 : VClosed0 R 4 4 D := ⟨hD, hdD⟩
    have hc2D := (VClosed0.ofC0 (c0_ac (withPin := true) R 2)).mul hD0
    refine ⟨hv1_h1, hv1_h0, ?_, ?_, ?_, ?_⟩
    · exact (((((hc2_null.h₁_spec.mul hD).cast_deg (by ring)).sub
        ((hz1_1_s.mul hc2D.spec).cast_deg (by ring))).sub
        (hz1_0_s.mul (((VSpec.ofHS (HasSpec.ofLabel R (.cR 3) rfl)).mul hD).cast_deg (by ring)))).add
        (hz1_0_s.mul ((VSpec.ofC0 (c0_yR R)).mul hlam3))).add
        (hz1_0_s.mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 2) rfl))) |>.add
        ((hz1_1_s.mul (VSpec.ofC0 (c0_av R 1))).cast_deg (by ring))
    · have hu0s : VSpec R 0 3 (-1) (z0_0 * p1V R (yR R) - p1V R (aiotaR0 R)) :=
        ((hz0_0_s.mul (VSpec.ofC0 (c0_yR R))).cast_deg (by ring)).sub (VSpec.ofHS (HasSpec.ofLabel R .iotaR0 rfl))
      exact ((((((hc2_null.h₀_spec.mul hD).cast_deg (by ring)).add
        ((hz0_1_s.mul hc2D.spec).cast_deg (by ring))).add
        (hz0_0_s.mul (((VSpec.ofHS (HasSpec.ofLabel R (.cR 3) rfl)).mul hD).cast_deg (by ring)))).sub
        (hu0s.mul hlam3)).add
        ((VSpec.ofC0 (c0_iota00 R)).mul hlam2)).sub
        ((hz0_1_s.mul (VSpec.ofC0 (c0_av R 1))).cast_deg (by ring)) |>.sub
        (hz0_0_s.mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 2) rfl)))
    · dsimp only [hv1_h1]
      simp only [vd_add, vd_sub,
        vd_mul_rcl R hc2_null.h₁_spec.mem hdD, hc2_null.dh₁,
        vd_mul_rcl R hz1_1_s.mem hc2D.closed,
        vd_mul0_cl R hz1_0_s.mem hz1_0_d,
        vd_mul_rcl R (VSpec.ofHS (HasSpec.ofLabel R (.cR 3) rfl)).mem hdD,
        vd_mul0_cl R (VSpec.ofC0 (c0_yR R)).mem (VClosed0.ofC0 (c0_yR R)).closed,
        vd_mul_rcl R hz1_1_s.mem (VClosed0.ofC0 (c0_av R 1)).closed,
        p1V_d, dp_pA, p1LabelBoundary]
      have hdz1 : (vAlg R).d z1_1 = p1V R (aiota1 R) - z1_0 * p1V R (xR R) := by rw [hiota1_eq]; abel
      have hdl3 : (vAlg R).d lam3 = p1V R (av R 2) - p1V R (ac R 3) * D := by rw [hv2_eq]; abel
      rw [hdz1, hdl3]; simp only [v1i, c2i, p1V_sub, p1V_mul, mul_sub, sub_mul, mul_assoc]; abel
    · dsimp only [hv1_h0, hv1_h1]
      have hu0s : VSpec R 0 3 (-1) (z0_0 * p1V R (yR R) - p1V R (aiotaR0 R)) :=
        ((hz0_0_s.mul (VSpec.ofC0 (c0_yR R))).cast_deg (by ring)).sub (VSpec.ofHS (HasSpec.ofLabel R .iotaR0 rfl))
      simp only [vd_add, vd_sub,
        vd_mul_rcl R hc2_null.h₀_spec.mem hdD, hc2_null.dh₀,
        vd_mul_rcl R hz0_1_s.mem hc2D.closed,
        vd_mul_m1 R hz0_0_s.mem,
        vd_mul_rcl R (VSpec.ofHS (HasSpec.ofLabel R (.cR 3) rfl)).mem hdD,
        vd_mul_m1 R hu0s.mem,
        vd_mul_rcl R hz0_0_s.mem (VClosed0.ofC0 (c0_yR R)).closed,
        vd_mul0_cl R (VSpec.ofC0 (c0_iota00 R)).mem (VClosed0.ofC0 (c0_iota00 R)).closed,
        vd_mul_rcl R hz0_1_s.mem (VClosed0.ofC0 (c0_av R 1)).closed,
        p1V_d, dp_pA, p1LabelBoundary]
      have hdz00 : (vAlg R).d z0_0 = p1V R (xP R) * z1_0 - p1V R (aiota01 R) := by rw [hiota01_eq]; abel
      have hdz01 : (vAlg R).d z0_1 = p1V R (xP R) * z1_1 + z0_0 * p1V R (xR R) + p1V R (aiotaRX R) := by
        rw [← sub_zero (p1V R (aiotaRX R))]; rw [neg_eq_iff_eq_neg] at hiotaRX_eq; rw [hiotaRX_eq]; abel
      have hdl3 : (vAlg R).d lam3 = p1V R (av R 2) - p1V R (ac R 3) * D := by rw [hv2_eq]; abel
      have hdl2 : (vAlg R).d lam2 = p1V R (avR R 3) - p1V R (acR R 4) * D - p1V R (xR R) * lam3 := by rw [hvR3_eq]; abel
      rw [hdz00, hdz01, hdl3, hdl2]
      simp only [sv1i, sc2i, p1V_zero, p1V_add, p1V_sub, p1V_neg, p1V_mul,
        zero_mul, mul_zero, mul_add, mul_sub, mul_neg, add_mul, sub_mul, neg_mul, mul_assoc]; abel
  have hr6_1 : PNullAt R 5 (p1V R (xP R)) 0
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
  have hM_null : PNullAt R 4 (p1V R (xP R)) 0 (p1V R (aM R)) (p1V R (aMR R true)) :=
    (((hr6_1.sub (hw1_null.mulRight ht)).add (hv1_null.mulRight ht)).congr
      (by simp only [p1V_add, p1V_sub, p1V_mul, sub_mul]; abel)
      (by simp only [p1V_add, p1V_sub, p1V_mul, sub_mul]; abel)).cancelG
      haM.spec haMR haM.closed hd_aMR
  -- Step 3.6: `Z|_∞ ≈ 0` from `rel4|_∞` and `M|_∞, q₁|_∞, p₀|_∞ ≈ 0`, cancel `P1Inf` and `t`.
  have hN_q1 : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (aN R * at_ R * aq1 R 2 * yQ R)) (p1V R (aNR R true * at_ R * aq1 R 2 * yQ R)) :=
    (PQNullAt.ofQNull (VSpec.ofC0 ((c0_aN R).mul (c0_t R)))
      (VSpec.ofHS ((HasSpec.ofLabel R (.mnR 1 true) rfl).mul (c0_t R).spec))
      (VClosed0.ofC0 ((c0_aN R).mul (c0_t R))).closed
      (by rw [p1V_d, dp_m_c0 R (HasSpec.ofLabel R (.mnR 1 true) rfl) (c0_t R).closed, dp_pA]
          simp only [p1LabelBoundary, p1V_mul, mul_assoc])
      hq1_null).congr (by simp only [p1V_mul, mul_assoc]) (by simp only [p1V_mul, mul_assoc])
  have hZ_pq : PQNullAt R (p1V R (xP R)) (p1V R (xQ R)) 0
      (p1V R (pb1 R) * p1V R (at_ R * aZ R 3 * yQ R))
      (p1V R (spb2 R) * p1V R (at_ R * aZ R 3 * yQ R)) :=
    ((((rel4Inf_pq R).sub (hM_null.ofPNull htq0)).sub hN_q1).add
      (hp0_null.ofPNull (VClosed0.ofC0 (((c0_t R).mul (c0_aV R 3)).mul (c0_yQ R))))).congr
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
      (by simp only [add_mul, sub_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
  obtain ⟨htZ_null⟩ := cone3_cancel_modQ (isCone3_p1Inf R) hxQ
    (VSpec.ofC0 (((c0_t R).mul (c0_aZ R 3)).mul (c0_yQ R)))
    (VClosed0.ofC0 (((c0_t R).mul (c0_aZ R 3)).mul (c0_yQ R))).closed hZ_pq
  have hZ_null : QNullAt R 5 (p1V R (xQ R)) 0 (p1V R (aZ R 3 * yQ R)) :=
    (htZ_null.congr (by simp only [p1V_mul, mul_assoc])).cancelT
      (VSpec.ofC0 ((c0_aZ R 3).mul (c0_yQ R)))
      (VClosed0.ofC0 ((c0_aZ R 3).mul (c0_yQ R))).closed
  exact ⟨⟨hp0_null, hq1_null, hu2_null, hw2_null, hw1_null, hM_null, hZ_null⟩⟩

/-- Combined division data at `0` and `∞` (Proposition 3.9, Steps 2–3). -/
structure PredData : Type where
  zero : PredZeroData R
  inf : PredInfData R

theorem exists_predData : Nonempty (PredData R) := by
  obtain ⟨z⟩ := exists_predZeroData R
  obtain ⟨i⟩ := exists_predInfData R
  exact ⟨⟨z, i⟩⟩

end PredInf

/-! ## Section 4: Shifted twisted complexes `P(1)` and `Q(-1)` over `vAlg R` -/

section PredModels

/-- 4-generator index for the shifted complex `P(1)` (`P(1)₀ = P₁`, `P(1)₁ = cone(P₀ → P₁²)`). -/
inductive PredPIdx : Type
  | p0 | p1r | p1x | p1y
  deriving DecidableEq

/-- 4-generator index for the shifted complex `Q(-1)` (`Q(-1)₀ = fib(Q₀² → Q₁)`, `Q(-1)₁ = Q₀`). -/
inductive PredQIdx : Type
  | q0x | q0y | q0r | q1
  deriving DecidableEq

instance : Fintype PredPIdx :=
  Fintype.ofList [.p0, .p1r, .p1x, .p1y] (fun i ↦ by cases i <;> decide)

instance : Fintype PredQIdx :=
  Fintype.ofList [.q0x, .q0y, .q0r, .q1] (fun i ↦ by cases i <;> decide)

namespace PredPIdx
@[reducible] def vert : PredPIdx → Fin 8 | .p0 => 0 | _ => 1
@[reducible] def base : PredPIdx → Fin 8 | .p1r => 0 | _ => 1
@[reducible] def deg : PredPIdx → ℤ | .p1r => 1 | _ => 0
end PredPIdx

namespace PredQIdx
@[reducible] def vert : PredQIdx → Fin 8 | .q1 => 7 | _ => 6
@[reducible] def base : PredQIdx → Fin 8 | .q0r => 7 | _ => 6
@[reducible] def deg : PredQIdx → ℤ | .q0r => -1 | _ => 0
end PredQIdx

variable (R : Type) [CommRing R]

/-- Twisted-complex model `P(1)` over `vAlg R` (exact mirror of `Q(1)` in `SuccModel.lean`). -/
def p1PredPData : TwistCol.Data (vAlg R) PredPIdx where
  deg := PredPIdx.deg
  f i := eV R i.base
  f_mem i := eV_mem R i.base
  f_idem i := eV_idem R i.base
  f_d i := eV_d R i.base
  δ j i := match j, i with
    | .p1r, .p1x => p1V R (yP R)
    | .p1r, .p1y => -p1V R (xP R)
    | _, _ => 0
  δ_mem j i := by cases j <;> cases i <;> first | exact Submodule.zero_mem _ | exact (VSpec.ofC0 (c0_yP R)).mem | exact (VSpec.ofC0 (c0_xP R)).neg.mem
  δ_left j i := by cases j <;> cases i <;> first | exact mul_zero _ | exact (VSpec.ofC0 (c0_yP R)).left | exact (VSpec.ofC0 (c0_xP R)).neg.left
  δ_right j i := by cases j <;> cases i <;> first | exact zero_mul _ | exact (VSpec.ofC0 (c0_yP R)).right | exact (VSpec.ofC0 (c0_xP R)).neg.right
  mc j l := by
    cases j <;> cases l <;>
      (simp only [(VClosed0.ofC0 (c0_yP R)).closed, (VClosed0.ofC0 (c0_xP R)).closed,
        vd_neg, vd_zero, neg_zero, smul_zero, add_zero]; exact Finset.sum_eq_zero fun i _ ↦ by cases i <;> simp)

/-- Twisted-complex model `Q(-1)` over `vAlg R` (exact mirror of `P(-1)` in `SuccModel.lean`). -/
def p1PredQData : TwistCol.Data (vAlg R) PredQIdx where
  deg := PredQIdx.deg
  f i := eV R i.base
  f_mem i := eV_mem R i.base
  f_idem i := eV_idem R i.base
  f_d i := eV_d R i.base
  δ j i := match j, i with
    | .q0x, .q0r => p1V R (yQ R)
    | .q0y, .q0r => -p1V R (xQ R)
    | _, _ => 0
  δ_mem j i := by cases j <;> cases i <;> first | exact Submodule.zero_mem _ | exact (VSpec.ofC0 (c0_yQ R)).mem | exact (VSpec.ofC0 (c0_xQ R)).neg.mem
  δ_left j i := by cases j <;> cases i <;> first | exact mul_zero _ | exact (VSpec.ofC0 (c0_yQ R)).left | exact (VSpec.ofC0 (c0_xQ R)).neg.left
  δ_right j i := by cases j <;> cases i <;> first | exact zero_mul _ | exact (VSpec.ofC0 (c0_yQ R)).right | exact (VSpec.ofC0 (c0_xQ R)).neg.right
  mc j l := by
    cases j <;> cases l <;>
      (simp only [(VClosed0.ofC0 (c0_yQ R)).closed, (VClosed0.ofC0 (c0_xQ R)).closed,
        vd_neg, vd_zero, neg_zero, smul_zero, add_zero]; exact Finset.sum_eq_zero fun i _ ↦ by cases i <;> simp)

/-- Divided `q₀`-generator `q̃₀ : H → Q(-1)` entries (`k : Fin 3`, components `q0x, q0y, q0r`). -/
def predQ0 (D : PredZeroData R) : Fin 3 → PredQIdx → (vAlg R).A
  | 0, .q0x => D.q0.h₆
  | 0, .q0y => p1V R (aq0 R 0)
  | 0, .q0r => D.q0.h₇
  | 1, .q0x => p1V R (aq0 R 0)
  | 1, .q0y => p1V R (aq0 R 1)
  | 1, .q0r => -p1V R (aq0R R 0)
  | 2, .q0x => p1V R (aq0 R 1)
  | 2, .q0y => p1V R (aq0 R 2)
  | 2, .q0r => -p1V R (aq0R R 1)
  | _, _ => 0

/-- Divided `q₁`-generator `q̃₁ : H → Q(-1)` entries (`k : Fin 3`, components `q0x, q0y, q0r`). -/
def predQ1 (D : PredInfData R) : Fin 3 → PredQIdx → (vAlg R).A
  | 0, .q0x => p1V R (aq1 R 0)
  | 0, .q0y => p1V R (aq1 R 1)
  | 0, .q0r => -p1V R (aq1R R 0)
  | 1, .q0x => p1V R (aq1 R 1)
  | 1, .q0y => p1V R (aq1 R 2)
  | 1, .q0r => -p1V R (aq1R R 1)
  | 2, .q0x => p1V R (aq1 R 2)
  | 2, .q0y => D.q1.h₆
  | 2, .q0r => -D.q1.h₇
  | _, _ => 0

/-- Divided `V`-generator `Ṽ : H → Q(-1)(-1)` entries (`k : Fin 4`). -/
def predV (D : PredZeroData R) : Fin 4 → PredQIdx → (vAlg R).A
  | 0, .q0x => D.v.h₆
  | 0, .q0y => p1V R (aV R 0)
  | 0, .q0r => D.v.h₇
  | 1, .q0x => p1V R (aV R 0)
  | 1, .q0y => p1V R (aV R 1)
  | 1, .q0r => -p1V R (aVR R 0)
  | 2, .q0x => p1V R (aV R 1)
  | 2, .q0y => p1V R (aV R 2)
  | 2, .q0r => -p1V R (aVR R 1)
  | 3, .q0x => p1V R (aV R 2)
  | 3, .q0y => p1V R (aV R 3)
  | 3, .q0r => -p1V R (aVR R 2)
  | _, _ => 0

/-- Divided `Z`-generator `Z̃ : H → Q(-1)(-1)` entries (`k : Fin 4`). -/
def predZ (D : PredInfData R) : Fin 4 → PredQIdx → (vAlg R).A
  | 0, .q0x => p1V R (aZ R 0)
  | 0, .q0y => p1V R (aZ R 1)
  | 0, .q0r => -p1V R (aZR R 0)
  | 1, .q0x => p1V R (aZ R 1)
  | 1, .q0y => p1V R (aZ R 2)
  | 1, .q0r => -p1V R (aZR R 1)
  | 2, .q0x => p1V R (aZ R 2)
  | 2, .q0y => p1V R (aZ R 3)
  | 2, .q0r => -p1V R (aZR R 2)
  | 3, .q0x => p1V R (aZ R 3)
  | 3, .q0y => D.z.h₆
  | 3, .q0r => -D.z.h₇
  | _, _ => 0

/-- Closedness of `predQ0 D k` as a degree-0 cocycle in `H → Q(-1)₀`. -/
lemma predQ0_closed (D : PredZeroData R) (k : Fin 3) :
    (vAlg R).d (predQ0 R D k .q0x) = 0 ∧ (vAlg R).d (predQ0 R D k .q0y) = 0 ∧
    predQ0 R D k .q0x * p1V R (yQ R) - predQ0 R D k .q0y * p1V R (xQ R) +
      (vAlg R).d (predQ0 R D k .q0r) = 0 := by
  fin_cases k
  · refine ⟨D.q0.dh₆, (VClosed0.ofC0 (c0_aq0 R 0)).closed, ?_⟩
    change D.q0.h₆ * p1V R (yQ R) - p1V R (aq0 R 0) * p1V R (xQ R) + (vAlg R).d D.q0.h₇ = 0
    rw [D.q0.dh₇, ← p1V_mul]; abel
  · refine ⟨(VClosed0.ofC0 (c0_aq0 R 0)).closed, (VClosed0.ofC0 (c0_aq0 R 1)).closed, ?_⟩
    change p1V R (aq0 R 0) * p1V R (yQ R) - p1V R (aq0 R 1) * p1V R (xQ R) + (vAlg R).d (-p1V R (aq0R R 0)) = 0
    rw [vd_neg, p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_sub, p1V_mul]; abel
  · refine ⟨(VClosed0.ofC0 (c0_aq0 R 1)).closed, (VClosed0.ofC0 (c0_aq0 R 2)).closed, ?_⟩
    change p1V R (aq0 R 1) * p1V R (yQ R) - p1V R (aq0 R 2) * p1V R (xQ R) + (vAlg R).d (-p1V R (aq0R R 1)) = 0
    rw [vd_neg, p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_sub, p1V_mul]; abel

/-- Closedness of `predQ1 D k` as a degree-0 cocycle in `H → Q(-1)₀`. -/
lemma predQ1_closed (D : PredInfData R) (k : Fin 3) :
    (vAlg R).d (predQ1 R D k .q0x) = 0 ∧ (vAlg R).d (predQ1 R D k .q0y) = 0 ∧
    predQ1 R D k .q0x * p1V R (yQ R) - predQ1 R D k .q0y * p1V R (xQ R) +
      (vAlg R).d (predQ1 R D k .q0r) = 0 := by
  fin_cases k
  · refine ⟨(VClosed0.ofC0 (c0_aq1 R 0)).closed, (VClosed0.ofC0 (c0_aq1 R 1)).closed, ?_⟩
    change p1V R (aq1 R 0) * p1V R (yQ R) - p1V R (aq1 R 1) * p1V R (xQ R) + (vAlg R).d (-p1V R (aq1R R 0)) = 0
    rw [vd_neg, p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_sub, p1V_mul]; abel
  · refine ⟨(VClosed0.ofC0 (c0_aq1 R 1)).closed, (VClosed0.ofC0 (c0_aq1 R 2)).closed, ?_⟩
    change p1V R (aq1 R 1) * p1V R (yQ R) - p1V R (aq1 R 2) * p1V R (xQ R) + (vAlg R).d (-p1V R (aq1R R 1)) = 0
    rw [vd_neg, p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_sub, p1V_mul]; abel
  · refine ⟨(VClosed0.ofC0 (c0_aq1 R 2)).closed, D.q1.dh₆, ?_⟩
    change p1V R (aq1 R 2) * p1V R (yQ R) - D.q1.h₆ * p1V R (xQ R) + (vAlg R).d (-D.q1.h₇) = 0
    rw [vd_neg, D.q1.dh₇, ← p1V_mul]; abel

/-- Closedness of `predV D k` as a degree-0 cocycle in `H → Q(-1)(-1)₀`. -/
lemma predV_closed (D : PredZeroData R) (k : Fin 4) :
    (vAlg R).d (predV R D k .q0x) = 0 ∧ (vAlg R).d (predV R D k .q0y) = 0 ∧
    predV R D k .q0x * p1V R (yQ R) - predV R D k .q0y * p1V R (xQ R) +
      (vAlg R).d (predV R D k .q0r) = 0 := by
  fin_cases k
  · refine ⟨D.v.dh₆, (VClosed0.ofC0 (c0_aV R 0)).closed, ?_⟩
    change D.v.h₆ * p1V R (yQ R) - p1V R (aV R 0) * p1V R (xQ R) + (vAlg R).d D.v.h₇ = 0
    rw [D.v.dh₇, ← p1V_mul]; abel
  · refine ⟨(VClosed0.ofC0 (c0_aV R 0)).closed, (VClosed0.ofC0 (c0_aV R 1)).closed, ?_⟩
    change p1V R (aV R 0) * p1V R (yQ R) - p1V R (aV R 1) * p1V R (xQ R) + (vAlg R).d (-p1V R (aVR R 0)) = 0
    rw [vd_neg, p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_sub, p1V_mul]; abel
  · refine ⟨(VClosed0.ofC0 (c0_aV R 1)).closed, (VClosed0.ofC0 (c0_aV R 2)).closed, ?_⟩
    change p1V R (aV R 1) * p1V R (yQ R) - p1V R (aV R 2) * p1V R (xQ R) + (vAlg R).d (-p1V R (aVR R 1)) = 0
    rw [vd_neg, p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_sub, p1V_mul]; abel
  · refine ⟨(VClosed0.ofC0 (c0_aV R 2)).closed, (VClosed0.ofC0 (c0_aV R 3)).closed, ?_⟩
    change p1V R (aV R 2) * p1V R (yQ R) - p1V R (aV R 3) * p1V R (xQ R) + (vAlg R).d (-p1V R (aVR R 2)) = 0
    rw [vd_neg, p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_sub, p1V_mul]; abel

/-- Closedness of `predZ D k` as a degree-0 cocycle in `H → Q(-1)(-1)₀`. -/
lemma predZ_closed (D : PredInfData R) (k : Fin 4) :
    (vAlg R).d (predZ R D k .q0x) = 0 ∧ (vAlg R).d (predZ R D k .q0y) = 0 ∧
    predZ R D k .q0x * p1V R (yQ R) - predZ R D k .q0y * p1V R (xQ R) +
      (vAlg R).d (predZ R D k .q0r) = 0 := by
  fin_cases k
  · refine ⟨(VClosed0.ofC0 (c0_aZ R 0)).closed, (VClosed0.ofC0 (c0_aZ R 1)).closed, ?_⟩
    change p1V R (aZ R 0) * p1V R (yQ R) - p1V R (aZ R 1) * p1V R (xQ R) + (vAlg R).d (-p1V R (aZR R 0)) = 0
    rw [vd_neg, p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_sub, p1V_mul]; abel
  · refine ⟨(VClosed0.ofC0 (c0_aZ R 1)).closed, (VClosed0.ofC0 (c0_aZ R 2)).closed, ?_⟩
    change p1V R (aZ R 1) * p1V R (yQ R) - p1V R (aZ R 2) * p1V R (xQ R) + (vAlg R).d (-p1V R (aZR R 1)) = 0
    rw [vd_neg, p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_sub, p1V_mul]; abel
  · refine ⟨(VClosed0.ofC0 (c0_aZ R 2)).closed, (VClosed0.ofC0 (c0_aZ R 3)).closed, ?_⟩
    change p1V R (aZ R 2) * p1V R (yQ R) - p1V R (aZ R 3) * p1V R (xQ R) + (vAlg R).d (-p1V R (aZR R 2)) = 0
    rw [vd_neg, p1V_d, dp_pA]; simp only [p1LabelBoundary, p1V_sub, p1V_mul]; abel
  · refine ⟨(VClosed0.ofC0 (c0_aZ R 3)).closed, D.z.dh₆, ?_⟩
    change p1V R (aZ R 3) * p1V R (yQ R) - D.z.h₆ * p1V R (xQ R) + (vAlg R).d (-D.z.h₇) = 0
    rw [vd_neg, D.z.dh₇, ← p1V_mul]; abel

end PredModels

end IntegralARC.ProjectiveLine
