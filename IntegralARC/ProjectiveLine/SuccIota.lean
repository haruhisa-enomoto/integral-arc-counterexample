/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccRel4

/-! # Successor images for `ι`, `rel5`, `rel5S`, `rel7_1`, `rel7_0`, and `rel7S`

Defines the exact `SMat (withPin := withPin) R` images for `iota1`, `iota01`, `iota00`, `iotaRX`,
`iotaR0`, `iotaRY`, `rel5`, `rel5S`, `rel7_1`, `rel7_0`, and `rel7S` in Construction 3.7, proves
their degree memberships in `TwistEnd.gr (p1SuccData R withPin) m`, and proves all 20 exact `sD`
differential identities matching `p1LabelBoundary` (with `a'R = b'R = c'R = 0`, using `sPa0/1`,
`sPb0/1`, `sSpa0..2`, `sSpb0..2` from `SuccRel4.lean`, and `succTele3` from `SuccH.lean`).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

section IotaHelpers

variable (R : Type) [CommRing R] {withPin : Bool}

lemma c0_iota01 : Closed0 (withPin := withPin) R 0 2 (aiota01 R) :=
  Closed0.ofLabel R .iota01 rfl rfl rfl

lemma c0_dot3_bq0 : Closed0 (withPin := withPin) R 3 6 (dot3 R (ab R) (at_ R) (aq0 R)) :=
  (((c0_ab R 0).mul (c0_t R)).mul (c0_aq0 R 0)).add
    (((c0_ab R 1).mul (c0_t R)).mul (c0_aq0 R 1)) |>.add
    (((c0_ab R 2).mul (c0_t R)).mul (c0_aq0 R 2))

lemma dP1_c_t_y' {a : P1V withPin} {x y : pathAlgebra R (P1V withPin)}
    (hx : Closed0 R a 4 x) :
    dP1 (withPin := withPin) R (x * at_ R * y) = x * at_ R * dP1 R y :=
  dP1_mul_deg0 R (hx.mul (c0_t R)).spec (hx.mul (c0_t R)).closed

lemma dP1_g_c0 {a b : P1V withPin} {d : ℤ} {x y : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R a 4 d x) (hy : Closed0 R 5 b y) :
    dP1 (withPin := withPin) R (x * ag R * y) = dP1 R x * ag R * y := by
  rw [dP1_mul_right_closed R (hx.mul (c0_g R).spec) hy.closed,
    dP1_mul_right_closed R hx (c0_g R).closed]

lemma dP1_g_z_c0 {a b c : P1V withPin} {d : ℤ} {x y z : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R a 4 d x) (hy : Closed0 R 5 b y) (hz : Closed0 R b c z) :
    dP1 (withPin := withPin) R (x * ag R * y * z) = dP1 R x * ag R * y * z := by
  have h1 := hx.mul (c0_g R).spec
  rw [dP1_mul_right_closed R (h1.mul hy.spec) hz.closed,
    dP1_mul_right_closed R h1 hy.closed,
    dP1_mul_right_closed R hx (c0_g R).closed]

lemma dP1_t_c0 {a b : P1V withPin} {d : ℤ} {x y : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R a 4 d x) (hy : Closed0 R 5 b y) :
    dP1 (withPin := withPin) R (x * at_ R * y) = dP1 R x * at_ R * y := by
  rw [dP1_mul_right_closed R (hx.mul (c0_t R).spec) hy.closed,
    dP1_mul_right_closed R hx (c0_t R).closed]

lemma dP1_t_z_c0 {a b c : P1V withPin} {d : ℤ} {x y z : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R a 4 d x) (hy : Closed0 R 5 b y) (hz : Closed0 R b c z) :
    dP1 (withPin := withPin) R (x * at_ R * y * z) = dP1 R x * at_ R * y * z := by
  have h1 := hx.mul (c0_t R).spec
  rw [dP1_mul_right_closed R (h1.mul hy.spec) hz.closed,
    dP1_mul_right_closed R h1 hy.closed,
    dP1_mul_right_closed R hx (c0_t R).closed]

lemma dP1_aq0R (k : Fin 2) :
    dP1 (withPin := withPin) R (aq0R R k) = aq0 R k.castSucc * yQ R - aq0 R k.succ * xQ R := by
  fin_cases k <;> exact dP1_pA R _ rfl

lemma dP1_c_dot3_bq0 {a : P1V withPin} {d : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R a 3 d x) :
    dP1 (withPin := withPin) R (x * dot3 R (ab R) (at_ R) (aq0 R)) =
      dP1 R x * dot3 R (ab R) (at_ R) (aq0 R) :=
  dP1_mul_right_closed R hx (c0_dot3_bq0 R).closed

lemma dP1_c_dot3_bq0_q {a c : P1V withPin} {d : ℤ} {x q : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R a 3 d x) (hq : Closed0 R 6 c q) :
    dP1 (withPin := withPin) R (x * dot3 R (ab R) (at_ R) (aq0 R) * q) =
      dP1 R x * dot3 R (ab R) (at_ R) (aq0 R) * q := by
  rw [dP1_mul_right_closed R (hx.mul (c0_dot3_bq0 R).spec) hq.closed, dP1_c_dot3_bq0 R hx]

lemma dP1_c_b_t_q {a c : P1V withPin} {d : ℤ} {x q : pathAlgebra R (P1V withPin)} (k : Fin 3)
    (hx : HasSpec R a 3 d x) (hq : Closed0 R 5 c q) :
    dP1 (withPin := withPin) R (x * ab R k * at_ R * q) = dP1 R x * ab R k * at_ R * q := by
  rw [dP1_t_c0 R (hx.mul (c0_ab R k).spec) hq, dP1_mul_right_closed R hx (c0_ab R k).closed]

lemma dP1_c_b_t_q_z {a c e : P1V withPin} {d : ℤ} {x q z : pathAlgebra R (P1V withPin)} (k : Fin 3)
    (hx : HasSpec R a 3 d x) (hq : Closed0 R 5 c q) (hz : Closed0 R c e z) :
    dP1 (withPin := withPin) R (x * ab R k * at_ R * q * z) = dP1 R x * ab R k * at_ R * q * z := by
  rw [dP1_t_z_c0 R (hx.mul (c0_ab R k).spec) hq hz, dP1_mul_right_closed R hx (c0_ab R k).closed]

lemma dP1_c0_bR_t_q {a c : P1V withPin} {x q : pathAlgebra R (P1V withPin)} (k : Fin 4)
    (hx : Closed0 R a 2 x) (hq : Closed0 R 5 c q) :
    dP1 (withPin := withPin) R (x * abR R k * at_ R * q) =
      x * p1LabelBoundary R (.abvR 1 k) * at_ R * q := by
  rw [dP1_t_c0 R (hx.spec.mul (HasSpec.ofLabel R (.abvR 1 k) rfl)) hq,
    dP1_mul_deg0 R hx.spec hx.closed, dP1_pA]

lemma dP1_c0_aR_t_q {a c : P1V withPin} {x q : pathAlgebra R (P1V withPin)} (k : Fin 4)
    (hx : Closed0 R a 2 x) (hq : Closed0 R 5 c q) :
    dP1 (withPin := withPin) R (x * aaR R k * at_ R * q) =
      x * p1LabelBoundary R (.abvR 0 k) * at_ R * q := by
  rw [dP1_t_c0 R (hx.spec.mul (HasSpec.ofLabel R (.abvR 0 k) rfl)) hq,
    dP1_mul_deg0 R hx.spec hx.closed, dP1_pA]

lemma dP1_c0_cR_t_q {a c : P1V withPin} {x q : pathAlgebra R (P1V withPin)} (k : Fin 5)
    (hx : Closed0 R a 2 x) (hq : Closed0 R 5 c q) :
    dP1 (withPin := withPin) R (x * acR R k * at_ R * q) =
      x * p1LabelBoundary R (.cR k) * at_ R * q := by
  rw [dP1_t_c0 R (hx.spec.mul (HasSpec.ofLabel R (.cR k) rfl)) hq,
    dP1_mul_deg0 R hx.spec hx.closed, dP1_pA]

lemma dP1_c0_bR_t_q_z {a c e : P1V withPin} {x q z : pathAlgebra R (P1V withPin)} (k : Fin 4)
    (hx : Closed0 R a 2 x) (hq : Closed0 R 5 c q) (hz : Closed0 R c e z) :
    dP1 (withPin := withPin) R (x * abR R k * at_ R * q * z) =
      x * p1LabelBoundary R (.abvR 1 k) * at_ R * q * z := by
  rw [dP1_t_z_c0 R (hx.spec.mul (HasSpec.ofLabel R (.abvR 1 k) rfl)) hq hz,
    dP1_mul_deg0 R hx.spec hx.closed, dP1_pA]

lemma hs_tele3_bq (w : Fin 2) :
    HasSpec (withPin := withPin) R 2 7 (-1)
      (tele3 R (ab R) (abR R) (at_ R) (fun k ↦ pA R (.q w k) rfl) (fun k ↦ pA R (.qR w k) rfl)) := by
  have hq : ∀ k : Fin 3, HasSpec (withPin := withPin) R 5 6 0 (pA R (.q w k) rfl) := fun k ↦
    HasSpec.ofLabel R (.q w k) rfl
  have hqR : ∀ k : Fin 2, HasSpec (withPin := withPin) R 5 7 (-1) (pA R (.qR w k) rfl) := fun k ↦
    HasSpec.ofLabel R (.qR w k) rfl
  unfold tele3
  refine (((((((HasSpec.ofLabel R (.abvR 1 0) rfl).mul (c0_t R).spec).mul (hq 0)).mul (c0_xQ R).spec).sub
    ((((HasSpec.ofLabel R (.abvR 1 3) rfl).mul (c0_t R).spec).mul (hq 2)).mul (c0_yQ R).spec)).sub
    (((((HasSpec.ofLabel R (.abvR 1 1) rfl).mul (c0_t R).spec).mul (hq 1)).mul (c0_xQ R).spec).add
      ((((c0_xR R).spec.mul (c0_ab R 0).spec).mul (c0_t R).spec).mul (hqR 0)))).sub
    (((((HasSpec.ofLabel R (.abvR 1 2) rfl).mul (c0_t R).spec).mul (hq 2)).mul (c0_xQ R).spec).add
      ((((c0_xR R).spec.mul (c0_ab R 1).spec).mul (c0_t R).spec).mul (hqR 1))))

lemma hs_tele3_bq0 : HasSpec (withPin := withPin) R 2 7 (-1)
    (tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) := hs_tele3_bq R 0

lemma hs_tele3_bq1 : HasSpec (withPin := withPin) R 2 7 (-1)
    (tele3 R (ab R) (abR R) (at_ R) (aq1 R) (aq1R R)) := hs_tele3_bq R 1

lemma dP1_tele3_bq0 :
    dP1 (withPin := withPin) R (tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) =
      yR R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R - xR R * dot3 R (ab R) (at_ R) (aq0 R) * yQ R := by
  unfold tele3
  simp only [map_add, map_sub]
  rw [dP1_t_z_c0 R (HasSpec.ofLabel R (.abvR 1 0) rfl) (c0_aq0 R 0) (c0_xQ R),
    dP1_t_z_c0 R (HasSpec.ofLabel R (.abvR 1 3) rfl) (c0_aq0 R 2) (c0_yQ R),
    dP1_t_z_c0 R (HasSpec.ofLabel R (.abvR 1 1) rfl) (c0_aq0 R 1) (c0_xQ R),
    dP1_t_z_c0 R (HasSpec.ofLabel R (.abvR 1 2) rfl) (c0_aq0 R 2) (c0_xQ R),
    dP1_c_t_y R ((c0_xR R).mul (c0_ab R 0)),
    dP1_c_t_y R ((c0_xR R).mul (c0_ab R 1)),
    dP1_pA R (.abvR 1 0) rfl, dP1_pA R (.abvR 1 1) rfl,
    dP1_pA R (.abvR 1 2) rfl, dP1_pA R (.abvR 1 3) rfl,
    dP1_aq0R, dP1_aq0R]
  simp only [p1LabelBoundary, dot3, add_mul, sub_mul, mul_add, mul_sub, mul_assoc,
    Fin.reduceCastSucc, Fin.reduceSucc]
  abel

lemma dP1_tele3_bq1 :
    dP1 (withPin := withPin) R (tele3 R (ab R) (abR R) (at_ R) (aq1 R) (aq1R R)) =
      yR R * dot3 R (ab R) (at_ R) (aq1 R) * xQ R - xR R * dot3 R (ab R) (at_ R) (aq1 R) * yQ R := by
  unfold tele3
  simp only [map_add, map_sub]
  rw [dP1_t_z_c0 R (HasSpec.ofLabel R (.abvR 1 0) rfl) (c0_aq1 R 0) (c0_xQ R),
    dP1_t_z_c0 R (HasSpec.ofLabel R (.abvR 1 3) rfl) (c0_aq1 R 2) (c0_yQ R),
    dP1_t_z_c0 R (HasSpec.ofLabel R (.abvR 1 1) rfl) (c0_aq1 R 1) (c0_xQ R),
    dP1_t_z_c0 R (HasSpec.ofLabel R (.abvR 1 2) rfl) (c0_aq1 R 2) (c0_xQ R),
    dP1_c_t_y R ((c0_xR R).mul (c0_ab R 0)),
    dP1_c_t_y R ((c0_xR R).mul (c0_ab R 1)),
    dP1_pA R (.abvR 1 0) rfl, dP1_pA R (.abvR 1 1) rfl,
    dP1_pA R (.abvR 1 2) rfl, dP1_pA R (.abvR 1 3) rfl,
    dP1_aq1R, dP1_aq1R]
  simp only [p1LabelBoundary, dot3, add_mul, sub_mul, mul_add, mul_sub, mul_assoc,
    Fin.reduceCastSucc, Fin.reduceSucc]
  abel

/-- Shared helper `r2 * yQ - b 0 * t * q1R 0 - b 1 * t * q1R 1` at `7 ⟶ 3` (deg `-1`). -/
def iotaW : pathAlgebra R (P1V withPin) :=
  ar2 R * yQ R - ab R 0 * at_ R * aq1R R 0 - ab R 1 * at_ R * aq1R R 1

lemma hs_iotaW : HasSpec (withPin := withPin) R 3 7 (-1) (iotaW R) :=
  (((HasSpec.ofLabel R .rel2 rfl).mul (c0_yQ R).spec).sub
    (((c0_ab R 0).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl))).sub
    (((c0_ab R 1).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl))

lemma dP1_iotaW :
    dP1 (withPin := withPin) R (iotaW R) =
      (dot3 R (aa R) (at_ R) (aq0 R) - dot4 R (ac R) (at_ R) (aV R)) * yQ R +
      (ab R 0 * at_ R * aq1 R 1 + ab R 1 * at_ R * aq1 R 2) * xQ R +
      ab R 2 * at_ R * aq1 R 2 * yQ R := by
  unfold iotaW
  simp only [map_sub]
  rw [dP1_mul_right_closed R (HasSpec.ofLabel R .rel2 rfl) (c0_yQ R).closed, dP1_ar2,
    dP1_c_t_y R (c0_ab R 0), dP1_c_t_y R (c0_ab R 1), dP1_aq1R, dP1_aq1R]
  simp only [dot3, dot4, add_mul, sub_mul, mul_add, mul_sub, mul_assoc,
    Fin.reduceCastSucc, Fin.reduceSucc]
  abel

/-- Universal 3-term dot product in `SMat`, mirroring `dot3`. -/
def sDot3 (φ : Fin 3 → SMat (withPin := withPin) R) (s : SMat (withPin := withPin) R)
    (ψ : Fin 3 → SMat (withPin := withPin) R) : SMat (withPin := withPin) R :=
  φ 0 * s * ψ 0 + φ 1 * s * ψ 1 + φ 2 * s * ψ 2

lemma sDot3_succB_eq :
    sDot3 (withPin := withPin) R (succB R) (succT R) (succQ0 R) =
      sSingle R (.r1b 0) .q0 (at_ R * (aq0 R 0 * yQ R)) +
      sSingle R (.r1b 1) .q0 (at_ R * (aq0 R 1 * yQ R)) +
      sSingle R (.r1b 2) .q0 (at_ R * (aq0 R 2 * yQ R)) := by
  have hk : ∀ k : Fin 3, succB (withPin := withPin) R k * succT R * succQ0 R k =
      sSingle R (.r1b k) .q0 (at_ R * (aq0 R k * yQ R)) := fun k ↦ by
    unfold succB succT succQ0
    rw [sMul_sSingle R (hs_eP1 R 4), ite_eq_left rfl, eP1_mul_left R (c0_t R).spec 4,
      sMul_sSingle R (c0_t R).spec, ite_eq_left rfl]
  unfold sDot3; rw [hk 0, hk 1, hk 2]

lemma sTele3_succB_eq :
    succTele3 (withPin := withPin) R (succB R) (fun _ ↦ 0) (succT R) (succQ0 R) (succQ0R R) =
      sSingle R (.r0b 0) .q1r (at_ R * aq0 R 1) -
      sSingle R (.r0b 0) .q1y (at_ R * aq0R R 0) +
      sSingle R (.r0b 1) .q1r (at_ R * aq0 R 2) -
      sSingle R (.r0b 1) .q1y (at_ R * aq0R R 1) := by
  have hk : ∀ k : Fin 2, succXR (withPin := withPin) R * succB R k.castSucc * succT R * succQ0R R k =
      sSingle R (.r0b k) .q1r (-(at_ R * aq0 R k.succ)) + sSingle R (.r0b k) .q1y (at_ R * aq0R R k) := fun k ↦ by
    rw [succXR_mul_succB_castSucc, succT, succQ0R, sMul_sSingle R (hs_eP1 R 4),
      ite_eq_left rfl, eP1_mul_left R (c0_t R).spec 4, mul_add,
      sMul_sSingle R (a := .r0b k) (b := .h) (c0_t R).spec,
      sMul_sSingle R (a := .r0b k) (b := .h) (c0_t R).spec]
    simp only [↓reduceIte, mul_neg]
  unfold succTele3
  simp only [zero_mul, sub_zero, zero_add,
    show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
    show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
    hk 0, hk 1, Fin.reduceSucc, sSingle_neg]
  abel

/-! ### Fast `sSingle` multiplication helpers -/

lemma succXP_mul_p1 {b : SuccIdx} {vb : P1V withPin} {q : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R 0 vb q x) :
    succXP (withPin := withPin) R * sSingle R .p1 b x = sSingle R .p0x b x := by
  unfold succXP
  rw [sMul_sSingle R (hs_eP1 R 0), ite_eq_left rfl, eP1_mul_left R hx 0]

lemma succYP_mul_p1 {b : SuccIdx} {vb : P1V withPin} {q : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R 0 vb q x) :
    succYP (withPin := withPin) R * sSingle R .p1 b x = sSingle R .p0y b x := by
  unfold succYP
  rw [sMul_sSingle R (hs_eP1 R 0), ite_eq_left rfl, eP1_mul_left R hx 0]

lemma sSingle_q0_mul_succXQ {a : SuccIdx} {va : P1V withPin} {q : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R va 7 q x) :
    sSingle R a .q0 x * succXQ (withPin := withPin) R = sSingle R a .q1x x := by
  unfold succXQ
  rw [sSingle_mul, ite_eq_left rfl, mul_eP1_right R hx 7, mul_eP1_right R hx 7]

lemma sSingle_q0_mul_succYQ {a : SuccIdx} {va : P1V withPin} {q : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R va 7 q x) :
    sSingle R a .q0 x * succYQ (withPin := withPin) R = sSingle R a .q1y x := by
  unfold succYQ
  rw [sSingle_mul, ite_eq_left rfl, mul_eP1_right R hx 7, mul_eP1_right R hx 7]

lemma sSingle_r0a_mul_succXR {a : SuccIdx} (k : Fin 2) {va : P1V withPin} {q : ℤ}
    {x : pathAlgebra R (P1V withPin)} (hx : HasSpec R va 4 q x) :
    sSingle R a (.r0a k) x * succXR (withPin := withPin) R =
      sSingle R a (.r1a k.castSucc) x + sSingle R a .r1q (x * at_ R * aq0R R k) := by
  fin_cases k <;> (
    unfold succXR
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      mul_add, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r0a.injEq, Fin.isValue, Fin.reduceEq,
      Fin.reduceCastSucc, mul_eP1_right R hx 4, add_zero, zero_add]
    simp only [mul_assoc])

lemma sSingle_r0b_mul_succXR {a : SuccIdx} (k : Fin 2) {va : P1V withPin} {q : ℤ}
    {x : pathAlgebra R (P1V withPin)} (hx : HasSpec R va 4 q x) :
    sSingle R a (.r0b k) x * succXR (withPin := withPin) R = sSingle R a (.r1b k.castSucc) x := by
  fin_cases k <;> (
    unfold succXR
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      mul_add, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r0b.injEq, Fin.isValue, Fin.reduceEq,
      Fin.reduceCastSucc, mul_eP1_right R hx 4, add_zero, zero_add])

lemma sSingle_r0c_mul_succXR {a : SuccIdx} (k : Fin 3) {va : P1V withPin} {q : ℤ}
    {x : pathAlgebra R (P1V withPin)} (hx : HasSpec R va 4 q x) :
    sSingle R a (.r0c k) x * succXR (withPin := withPin) R =
      sSingle R a (.r1c k.castSucc) x + sSingle R a .r1q (-(x * at_ R * aVR R k)) := by
  fin_cases k <;> (
    unfold succXR
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      mul_add, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r0c.injEq, Fin.isValue, Fin.reduceEq,
      Fin.reduceCastSucc, mul_eP1_right R hx 4, add_zero, zero_add, mul_neg]
    simp only [mul_assoc])

lemma sSingle_r0q_mul_succXR {a : SuccIdx} {va : P1V withPin} {q : ℤ}
    {x : pathAlgebra R (P1V withPin)} (hx : HasSpec R va 6 q x) :
    sSingle R a .r0q x * succXR (withPin := withPin) R = sSingle R a .r1q (x * xQ R) := by
  unfold succXR
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, mul_add, sSingle_mul, reduceCtorEq, ↓reduceIte,
    mul_eP1_right R hx 6, add_zero, zero_add]

lemma sSingle_r0a_mul_succYR {a : SuccIdx} (k : Fin 2) {va : P1V withPin} {q : ℤ}
    {x : pathAlgebra R (P1V withPin)} (hx : HasSpec R va 4 q x) :
    sSingle R a (.r0a k) x * succYR (withPin := withPin) R = sSingle R a (.r1a k.succ) x := by
  fin_cases k <;> (
    unfold succYR
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      mul_add, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r0a.injEq, Fin.isValue, Fin.reduceEq,
      Fin.reduceSucc, mul_eP1_right R hx 4, add_zero, zero_add])

lemma sSingle_r0b_mul_succYR {a : SuccIdx} (k : Fin 2) {va : P1V withPin} {q : ℤ}
    {x : pathAlgebra R (P1V withPin)} (hx : HasSpec R va 4 q x) :
    sSingle R a (.r0b k) x * succYR (withPin := withPin) R =
      sSingle R a (.r1b k.succ) x + sSingle R a .r1q (-(x * at_ R * aq1R R k)) := by
  fin_cases k <;> (
    unfold succYR
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      mul_add, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r0b.injEq, Fin.isValue, Fin.reduceEq,
      Fin.reduceSucc, mul_eP1_right R hx 4, add_zero, zero_add, mul_neg]
    simp only [mul_assoc])

lemma sSingle_r0c_mul_succYR {a : SuccIdx} (k : Fin 3) {va : P1V withPin} {q : ℤ}
    {x : pathAlgebra R (P1V withPin)} (hx : HasSpec R va 4 q x) :
    sSingle R a (.r0c k) x * succYR (withPin := withPin) R = sSingle R a (.r1c k.succ) x := by
  fin_cases k <;> (
    unfold succYR
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      mul_add, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r0c.injEq, Fin.isValue, Fin.reduceEq,
      Fin.reduceSucc, mul_eP1_right R hx 4, add_zero, zero_add])

lemma sSingle_r0q_mul_succYR {a : SuccIdx} {va : P1V withPin} {q : ℤ}
    {x : pathAlgebra R (P1V withPin)} (hx : HasSpec R va 6 q x) :
    sSingle R a .r0q x * succYR (withPin := withPin) R = sSingle R a .r1q (x * yQ R) := by
  unfold succYR
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, mul_add, sSingle_mul, reduceCtorEq, ↓reduceIte,
    mul_eP1_right R hx 6, add_zero, zero_add]

lemma succC_mul_succT (k : Fin 4) :
    succC (withPin := withPin) R k * succT R = sSingle R (.r1c k) .h (at_ R) := by
  unfold succC succT
  rw [sMul_sSingle R (hs_eP1 R 4), ite_eq_left rfl, eP1_mul_left R (c0_t R).spec 4]

private lemma np_0 : ((0 : ℤ).negOnePow : ℤ) = 1 := by decide
private lemma np_m1 : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
private lemma np_m2 : ((-2 : ℤ).negOnePow : ℤ) = 1 := by decide

/-- Differential of a degree-`0` `sSingle` at `(.p1, b)` with `b ∈ {.r1a, .r1b, .r1c}`. -/
lemma sD_sSingle_p1_r1a_c0 (k : Fin 3) {x : pathAlgebra R (P1V withPin)} (hx : Closed0 R 0 4 x) :
    sD (withPin := withPin) R (sSingle R .p1 (.r1a k) x) =
      -sSingle R .p1 .r1q (x * (at_ R * aq0 R k * yQ R)) := by
  rw [sD_sSingle R hx.spec, sum_sSingle_deltaL, sum_sSingle_deltaR, hx.closed, sSingle_zero]
  simp only [SuccIdx.deg, sub_zero, add_zero, np_0, one_smul, smul_zero, zero_add, zero_sub]

lemma sD_sSingle_p1_r1b_c0 (k : Fin 3) {x : pathAlgebra R (P1V withPin)} (hx : Closed0 R 0 4 x) :
    sD (withPin := withPin) R (sSingle R .p1 (.r1b k) x) =
      -sSingle R .p1 .r1q (x * (at_ R * aq1 R k * xQ R)) := by
  rw [sD_sSingle R hx.spec, sum_sSingle_deltaL, sum_sSingle_deltaR, hx.closed, sSingle_zero]
  simp only [SuccIdx.deg, sub_zero, add_zero, np_0, one_smul, smul_zero, zero_add, zero_sub]

lemma sD_sSingle_p1_r1c_c0 (k : Fin 4) {x : pathAlgebra R (P1V withPin)} (hx : Closed0 R 0 4 x) :
    sD (withPin := withPin) R (sSingle R .p1 (.r1c k) x) =
      sSingle R .p1 .r1q (x * (at_ R * aV R k * yQ R)) := by
  rw [sD_sSingle R hx.spec, sum_sSingle_deltaL, sum_sSingle_deltaR, hx.closed, sSingle_zero]
  simp only [SuccIdx.deg, sub_zero, add_zero, np_0, one_smul, smul_zero, zero_add, zero_sub,
    mul_neg, sSingle_neg, neg_neg]

lemma sD_sSingle_p0x_r0a_c0 (k : Fin 2) {x : pathAlgebra R (P1V withPin)} (hx : Closed0 R 0 4 x) :
    sD (withPin := withPin) R (sSingle R .p0x (.r0a k) x) =
      -sSingle R .p0x .r0q (x * (at_ R * aq0 R k.succ)) := by
  rw [sD_sSingle R hx.spec, sum_sSingle_deltaL, sum_sSingle_deltaR, hx.closed, sSingle_zero]
  simp only [SuccIdx.deg, sub_zero, add_zero, np_0, one_smul, smul_zero, zero_add, zero_sub]

lemma sD_sSingle_p0x_r0b_c0 (k : Fin 2) {x : pathAlgebra R (P1V withPin)} (hx : Closed0 R 0 4 x) :
    sD (withPin := withPin) R (sSingle R .p0x (.r0b k) x) =
      -sSingle R .p0x .r0q (x * (at_ R * aq1 R k.castSucc)) := by
  rw [sD_sSingle R hx.spec, sum_sSingle_deltaL, sum_sSingle_deltaR, hx.closed, sSingle_zero]
  simp only [SuccIdx.deg, sub_zero, add_zero, np_0, one_smul, smul_zero, zero_add, zero_sub]

lemma sD_sSingle_p0x_r0c_c0 (k : Fin 3) {x : pathAlgebra R (P1V withPin)} (hx : Closed0 R 0 4 x) :
    sD (withPin := withPin) R (sSingle R .p0x (.r0c k) x) =
      sSingle R .p0x .r0q (x * (at_ R * aV R k.succ)) := by
  rw [sD_sSingle R hx.spec, sum_sSingle_deltaL, sum_sSingle_deltaR, hx.closed, sSingle_zero]
  simp only [SuccIdx.deg, sub_zero, add_zero, np_0, one_smul, smul_zero, zero_add, zero_sub,
    mul_neg, sSingle_neg, neg_neg]

end IotaHelpers

/-! ## Section 1: `succIota1`, `succIota01`, `succIota00` (deg `0`) -/

section IotaDeg0

variable (R : Type) [CommRing R] {withPin : Bool}

/-- The `(.p1, .r1q)` scalar entry of `succIota1` (`7 ⟶ 0`, deg `-1`). -/
def iota1_r1q : pathAlgebra R (P1V withPin) :=
  aiota01 R * (xR R * ar2 R * yQ R + tele3 R (ab R) (abR R) (at_ R) (aq1 R) (aq1R R))

lemma hs_iota1_r1q : HasSpec (withPin := withPin) R 0 7 (-1) (iota1_r1q R) :=
  (c0_iota01 R).spec.mul
    ((((c0_xR R).spec.mul (HasSpec.ofLabel R .rel2 rfl)).mul (c0_yQ R).spec).add
      (hs_tele3_bq1 R))

lemma dP1_iota1_r1q :
    dP1 (withPin := withPin) R (iota1_r1q R) =
      aiota01 R * xR R * dot3 R (aa R) (at_ R) (aq0 R) * yQ R +
      aiota01 R * yR R * dot3 R (ab R) (at_ R) (aq1 R) * xQ R -
      aiota01 R * xR R * dot4 R (ac R) (at_ R) (aV R) * yQ R := by
  unfold iota1_r1q
  rw [dP1_mul_deg0 R (c0_iota01 R).spec (c0_iota01 R).closed, map_add,
    dP1_mul_right_closed R ((c0_xR R).spec.mul (HasSpec.ofLabel R .rel2 rfl)) (c0_yQ R).closed,
    dP1_mul_deg0 R (c0_xR R).spec (c0_xR R).closed, dP1_ar2, dP1_tele3_bq1]
  simp only [add_mul, sub_mul, mul_add, mul_sub, mul_assoc]
  abel

/-- Image of `iota1` (`3 ⟶ 1`, deg `0`). -/
def succIota1 : SMat (withPin := withPin) R :=
  sSingle R .p1 (.r1a 0) (aiota01 R * xR R * aa R 0) +
  sSingle R .p1 (.r1a 1) (aiota01 R * xR R * aa R 1) +
  sSingle R .p1 (.r1a 2) (aiota01 R * xR R * aa R 2) +
  sSingle R .p1 (.r1b 0) (aiota01 R * yR R * ab R 0) +
  sSingle R .p1 (.r1b 1) (aiota01 R * yR R * ab R 1) +
  sSingle R .p1 (.r1b 2) (aiota01 R * yR R * ab R 2) +
  sSingle R .p1 (.r1c 0) (aiota01 R * xR R * ac R 0) +
  sSingle R .p1 (.r1c 1) (aiota01 R * xR R * ac R 1) +
  sSingle R .p1 (.r1c 2) (aiota01 R * xR R * ac R 2) +
  sSingle R .p1 (.r1c 3) (aiota01 R * xR R * ac R 3) +
  sSingle R .p1 .r1q (iota1_r1q R)

lemma succIota1_mem : succIota1 (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) 0 := by
  have hx := (c0_iota01 (withPin := withPin) R).mul (c0_xR R)
  have hy := (c0_iota01 (withPin := withPin) R).mul (c0_yR R)
  unfold succIota1
  repeat apply add_mem
  · exact sSingle_mem_of_spec R (hx.mul (c0_aa R 0)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hx.mul (c0_aa R 1)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hx.mul (c0_aa R 2)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hy.mul (c0_ab R 0)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hy.mul (c0_ab R 1)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hy.mul (c0_ab R 2)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hx.mul (c0_ac R 0)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hx.mul (c0_ac R 1)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hx.mul (c0_ac R 2)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hx.mul (c0_ac R 3)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hs_iota1_r1q R) (by rfl)

lemma sD_succIota1 : sD (withPin := withPin) R (succIota1 R) = 0 := by
  have hx := (c0_iota01 (withPin := withPin) R).mul (c0_xR R)
  have hy := (c0_iota01 (withPin := withPin) R).mul (c0_yR R)
  unfold succIota1
  simp only [sD_add]
  rw [sD_sSingle_p1_r1a_c0 R 0 (hx.mul (c0_aa R 0)),
    sD_sSingle_p1_r1a_c0 R 1 (hx.mul (c0_aa R 1)),
    sD_sSingle_p1_r1a_c0 R 2 (hx.mul (c0_aa R 2)),
    sD_sSingle_p1_r1b_c0 R 0 (hy.mul (c0_ab R 0)),
    sD_sSingle_p1_r1b_c0 R 1 (hy.mul (c0_ab R 1)),
    sD_sSingle_p1_r1b_c0 R 2 (hy.mul (c0_ab R 2)),
    sD_sSingle_p1_r1c_c0 R 0 (hx.mul (c0_ac R 0)),
    sD_sSingle_p1_r1c_c0 R 1 (hx.mul (c0_ac R 1)),
    sD_sSingle_p1_r1c_c0 R 2 (hx.mul (c0_ac R 2)),
    sD_sSingle_p1_r1c_c0 R 3 (hx.mul (c0_ac R 3)),
    sD_sSingle R (hs_iota1_r1q R), sum_sSingle_deltaL, sum_sSingle_deltaR, dP1_iota1_r1q]
  simp only [SuccIdx.deg, np_0, one_smul, smul_zero, zero_add, sub_zero,
    dot3, dot4, add_mul, sub_mul, mul_add, mul_sub, mul_assoc, sSingle_add, sSingle_sub]
  abel

/-- The `(.p0x, .r0q)` scalar entry of `succIota01` (`6 ⟶ 0`, deg `-1`). -/
def iota01_r0q : pathAlgebra R (P1V withPin) :=
  aiota01 R * yR R * ar2 R -
  aiota01 R * aaR R 0 * at_ R * aq0 R 0 +
  aiota01 R * aaR R 1 * at_ R * aq0 R 1 +
  aiota01 R * aaR R 2 * at_ R * aq0 R 2 -
  aiota00 R * abR R 3 * at_ R * aq1 R 2 +
  aiotaR0 R * ab R 2 * at_ R * aq1 R 2 +
  aiota01 R * acR R 0 * at_ R * aV R 0 -
  aiota01 R * acR R 1 * at_ R * aV R 1 -
  aiota01 R * acR R 2 * at_ R * aV R 2 -
  aiota01 R * acR R 3 * at_ R * aV R 3

lemma hs_iota01_r0q : HasSpec (withPin := withPin) R 0 6 (-1) (iota01_r0q R) := by
  have hi01 := (c0_iota01 (withPin := withPin) R).spec
  have hi00 := (c0_iota00 (withPin := withPin) R).spec
  unfold iota01_r0q
  refine ((((((((((hi01.mul (c0_yR R).spec).mul (HasSpec.ofLabel R .rel2 rfl)).sub
    (((hi01.mul (HasSpec.ofLabel R (.abvR 0 0) rfl)).mul (c0_t R).spec).mul (c0_aq0 R 0).spec)).add
    (((hi01.mul (HasSpec.ofLabel R (.abvR 0 1) rfl)).mul (c0_t R).spec).mul (c0_aq0 R 1).spec)).add
    (((hi01.mul (HasSpec.ofLabel R (.abvR 0 2) rfl)).mul (c0_t R).spec).mul (c0_aq0 R 2).spec)).sub
    (((hi00.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).mul (c0_t R).spec).mul (c0_aq1 R 2).spec)).add
    ((((HasSpec.ofLabel R .iotaR0 rfl).mul (c0_ab R 2).spec).mul (c0_t R).spec).mul (c0_aq1 R 2).spec)).add
    (((hi01.mul (HasSpec.ofLabel R (.cR 0) rfl)).mul (c0_t R).spec).mul (c0_aV R 0).spec)).sub
    (((hi01.mul (HasSpec.ofLabel R (.cR 1) rfl)).mul (c0_t R).spec).mul (c0_aV R 1).spec)).sub
    (((hi01.mul (HasSpec.ofLabel R (.cR 2) rfl)).mul (c0_t R).spec).mul (c0_aV R 2).spec)).sub
    (((hi01.mul (HasSpec.ofLabel R (.cR 3) rfl)).mul (c0_t R).spec).mul (c0_aV R 3).spec)

lemma dP1_iota01_r0q :
    dP1 (withPin := withPin) R (iota01_r0q R) =
      aiota01 R * xR R * aa R 0 * at_ R * aq0 R 1 +
      aiota01 R * xR R * aa R 1 * at_ R * aq0 R 2 +
      aiota01 R * yR R * ab R 0 * at_ R * aq1 R 0 +
      aiota01 R * yR R * ab R 1 * at_ R * aq1 R 1 -
      aiota01 R * xR R * ac R 0 * at_ R * aV R 1 -
      aiota01 R * xR R * ac R 1 * at_ R * aV R 2 -
      aiota01 R * xR R * ac R 2 * at_ R * aV R 3 := by
  have hy := (c0_iota01 (withPin := withPin) R).mul (c0_yR R)
  unfold iota01_r0q
  simp only [map_add, map_sub]
  rw [dP1_mul_deg0 R hy.spec hy.closed, dP1_ar2,
    dP1_c0_aR_t_q R 0 (c0_iota01 R) (c0_aq0 R 0),
    dP1_c0_aR_t_q R 1 (c0_iota01 R) (c0_aq0 R 1),
    dP1_c0_aR_t_q R 2 (c0_iota01 R) (c0_aq0 R 2),
    dP1_c0_bR_t_q R 3 (c0_iota00 R) (c0_aq1 R 2),
    dP1_c_b_t_q R 2 (HasSpec.ofLabel R .iotaR0 rfl) (c0_aq1 R 2), dP1_pA R .iotaR0 rfl,
    dP1_c0_cR_t_q R 0 (c0_iota01 R) (c0_aV R 0),
    dP1_c0_cR_t_q R 1 (c0_iota01 R) (c0_aV R 1),
    dP1_c0_cR_t_q R 2 (c0_iota01 R) (c0_aV R 2),
    dP1_c0_cR_t_q R 3 (c0_iota01 R) (c0_aV R 3)]
  simp only [p1LabelBoundary, dot3, dot4, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]
  abel

/-- Image of `iota01` (`2 ⟶ 0`, deg `0`). -/
def succIota01 : SMat (withPin := withPin) R :=
  sSingle R .p0x (.r0a 0) (aiota01 R * xR R * aa R 0) +
  sSingle R .p0x (.r0a 1) (aiota01 R * xR R * aa R 1) +
  sSingle R .p0x (.r0b 0) (aiota01 R * yR R * ab R 0) +
  sSingle R .p0x (.r0b 1) (aiota01 R * yR R * ab R 1) +
  sSingle R .p0x (.r0c 0) (aiota01 R * xR R * ac R 0) +
  sSingle R .p0x (.r0c 1) (aiota01 R * xR R * ac R 1) +
  sSingle R .p0x (.r0c 2) (aiota01 R * xR R * ac R 2) +
  sSingle R .p0x .r0q (iota01_r0q R)

lemma succIota01_mem : succIota01 (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) 0 := by
  have hx := (c0_iota01 (withPin := withPin) R).mul (c0_xR R)
  have hy := (c0_iota01 (withPin := withPin) R).mul (c0_yR R)
  unfold succIota01
  repeat apply add_mem
  · exact sSingle_mem_of_spec R (hx.mul (c0_aa R 0)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hx.mul (c0_aa R 1)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hy.mul (c0_ab R 0)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hy.mul (c0_ab R 1)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hx.mul (c0_ac R 0)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hx.mul (c0_ac R 1)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hx.mul (c0_ac R 2)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hs_iota01_r0q R) (by rfl)

lemma sD_succIota01 : sD (withPin := withPin) R (succIota01 R) = 0 := by
  have hx := (c0_iota01 (withPin := withPin) R).mul (c0_xR R)
  have hy := (c0_iota01 (withPin := withPin) R).mul (c0_yR R)
  unfold succIota01
  simp only [sD_add]
  rw [sD_sSingle_p0x_r0a_c0 R 0 (hx.mul (c0_aa R 0)),
    sD_sSingle_p0x_r0a_c0 R 1 (hx.mul (c0_aa R 1)),
    sD_sSingle_p0x_r0b_c0 R 0 (hy.mul (c0_ab R 0)),
    sD_sSingle_p0x_r0b_c0 R 1 (hy.mul (c0_ab R 1)),
    sD_sSingle_p0x_r0c_c0 R 0 (hx.mul (c0_ac R 0)),
    sD_sSingle_p0x_r0c_c0 R 1 (hx.mul (c0_ac R 1)),
    sD_sSingle_p0x_r0c_c0 R 2 (hx.mul (c0_ac R 2)),
    sD_sSingle R (hs_iota01_r0q R), sum_sSingle_deltaL, sum_sSingle_deltaR, dP1_iota01_r0q]
  simp only [SuccIdx.deg, np_0, one_smul, smul_zero, zero_add, sub_zero,
    Fin.reduceSucc, Fin.reduceCastSucc, mul_assoc, sSingle_add, sSingle_sub]
  abel

/-- The `(.p0x, .r0q)` scalar entry of `succIota00` (`6 ⟶ 0`, deg `-1`). -/
def iota00_r0q_x : pathAlgebra R (P1V withPin) :=
  aiota00 R * yR R * ar2 R -
  aiota00 R * aaR R 0 * at_ R * aq0 R 0 +
  aiota00 R * aaR R 1 * at_ R * aq0 R 1 +
  aiota00 R * aaR R 2 * at_ R * aq0 R 2 -
  aiotaRY R * ab R 2 * at_ R * aq1 R 2 +
  aiota00 R * acR R 0 * at_ R * aV R 0 -
  aiota00 R * acR R 1 * at_ R * aV R 1 -
  aiota00 R * acR R 2 * at_ R * aV R 2 -
  aiota00 R * acR R 3 * at_ R * aV R 3

lemma hs_iota00_r0q_x : HasSpec (withPin := withPin) R 0 6 (-1) (iota00_r0q_x R) := by
  have hi00 := (c0_iota00 (withPin := withPin) R).spec
  unfold iota00_r0q_x
  refine (((((((((hi00.mul (c0_yR R).spec).mul (HasSpec.ofLabel R .rel2 rfl)).sub
    (((hi00.mul (HasSpec.ofLabel R (.abvR 0 0) rfl)).mul (c0_t R).spec).mul (c0_aq0 R 0).spec)).add
    (((hi00.mul (HasSpec.ofLabel R (.abvR 0 1) rfl)).mul (c0_t R).spec).mul (c0_aq0 R 1).spec)).add
    (((hi00.mul (HasSpec.ofLabel R (.abvR 0 2) rfl)).mul (c0_t R).spec).mul (c0_aq0 R 2).spec)).sub
    ((((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 2).spec).mul (c0_t R).spec).mul (c0_aq1 R 2).spec)).add
    (((hi00.mul (HasSpec.ofLabel R (.cR 0) rfl)).mul (c0_t R).spec).mul (c0_aV R 0).spec)).sub
    (((hi00.mul (HasSpec.ofLabel R (.cR 1) rfl)).mul (c0_t R).spec).mul (c0_aV R 1).spec)).sub
    (((hi00.mul (HasSpec.ofLabel R (.cR 2) rfl)).mul (c0_t R).spec).mul (c0_aV R 2).spec)).sub
    (((hi00.mul (HasSpec.ofLabel R (.cR 3) rfl)).mul (c0_t R).spec).mul (c0_aV R 3).spec)

lemma dP1_iota00_r0q_x :
    dP1 (withPin := withPin) R (iota00_r0q_x R) =
      yP R * aiota1 R * ab R 2 * at_ R * aq1 R 2 +
      aiota00 R * xR R * aa R 0 * at_ R * aq0 R 1 +
      aiota00 R * xR R * aa R 1 * at_ R * aq0 R 2 +
      aiota00 R * yR R * ab R 0 * at_ R * aq1 R 0 +
      aiota00 R * yR R * ab R 1 * at_ R * aq1 R 1 -
      aiota00 R * xR R * ac R 0 * at_ R * aV R 1 -
      aiota00 R * xR R * ac R 1 * at_ R * aV R 2 -
      aiota00 R * xR R * ac R 2 * at_ R * aV R 3 := by
  have hy := (c0_iota00 (withPin := withPin) R).mul (c0_yR R)
  unfold iota00_r0q_x
  simp only [map_add, map_sub]
  rw [dP1_mul_deg0 R hy.spec hy.closed, dP1_ar2,
    dP1_c0_aR_t_q R 0 (c0_iota00 R) (c0_aq0 R 0),
    dP1_c0_aR_t_q R 1 (c0_iota00 R) (c0_aq0 R 1),
    dP1_c0_aR_t_q R 2 (c0_iota00 R) (c0_aq0 R 2),
    dP1_c_b_t_q R 2 (HasSpec.ofLabel R .iotaRY rfl) (c0_aq1 R 2), dP1_pA R .iotaRY rfl,
    dP1_c0_cR_t_q R 0 (c0_iota00 R) (c0_aV R 0),
    dP1_c0_cR_t_q R 1 (c0_iota00 R) (c0_aV R 1),
    dP1_c0_cR_t_q R 2 (c0_iota00 R) (c0_aV R 2),
    dP1_c0_cR_t_q R 3 (c0_iota00 R) (c0_aV R 3)]
  simp only [p1LabelBoundary, dot3, dot4, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]
  abel

/-- Shared scalar `aiota01 * abR 3 - aiotaRX * ab 2` (`4 ⟶ 0`, deg `-1`). -/
def iotaB2Y : pathAlgebra R (P1V withPin) :=
  aiota01 R * abR R 3 - aiotaRX R * ab R 2

lemma hs_iotaB2Y : HasSpec (withPin := withPin) R 0 4 (-1) (iotaB2Y R) :=
  ((c0_iota01 R).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).sub
    ((HasSpec.ofLabel R .iotaRX rfl).mul (c0_ab R 2).spec)

lemma dP1_iotaB2Y : dP1 (withPin := withPin) R (iotaB2Y R) = xP R * aiota1 R * ab R 2 := by
  unfold iotaB2Y
  rw [map_sub, dP1_mul_deg0 R (c0_iota01 R).spec (c0_iota01 R).closed,
    dP1_mul_right_closed R (HasSpec.ofLabel R .iotaRX rfl) (c0_ab R 2).closed,
    dP1_pA R (.abvR 1 3) rfl, dP1_pA R .iotaRX rfl]
  simp only [p1LabelBoundary, sub_mul, mul_assoc]
  abel

/-- Image of `iota00` (`2 ⟶ 0`, deg `0`). -/
def succIota00 : SMat (withPin := withPin) R :=
  sSingle R .p0x (.r0a 0) (aiota00 R * xR R * aa R 0) +
  sSingle R .p0x (.r0a 1) (aiota00 R * xR R * aa R 1) +
  sSingle R .p0x (.r0b 0) (aiota00 R * yR R * ab R 0) +
  sSingle R .p0x (.r0b 1) (aiota00 R * yR R * ab R 1) +
  sSingle R .p0x (.r0c 0) (aiota00 R * xR R * ac R 0) +
  sSingle R .p0x (.r0c 1) (aiota00 R * xR R * ac R 1) +
  sSingle R .p0x (.r0c 2) (aiota00 R * xR R * ac R 2) +
  sSingle R .p0r .r0q (-(aiota1 R * ab R 2 * at_ R * aq1 R 2)) +
  sSingle R .p0x .r0q (iota00_r0q_x R) +
  sSingle R .p0y .r0q (-(iotaB2Y R * at_ R * aq1 R 2))

lemma succIota00_mem : succIota00 (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) 0 := by
  have hx := (c0_iota00 (withPin := withPin) R).mul (c0_xR R)
  have hy := (c0_iota00 (withPin := withPin) R).mul (c0_yR R)
  have hr := ((((c0_iota1 (withPin := withPin) R).mul (c0_ab R 2)).mul (c0_t R)).mul (c0_aq1 R 2)).neg
  have hyq := (((hs_iotaB2Y (withPin := withPin) R).mul (c0_t R).spec).mul (c0_aq1 R 2).spec).neg
  unfold succIota00
  repeat apply add_mem
  · exact sSingle_mem_of_spec R (hx.mul (c0_aa R 0)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hx.mul (c0_aa R 1)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hy.mul (c0_ab R 0)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hy.mul (c0_ab R 1)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hx.mul (c0_ac R 0)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hx.mul (c0_ac R 1)).spec (by rfl)
  · exact sSingle_mem_of_spec R (hx.mul (c0_ac R 2)).spec (by rfl)
  · exact sSingle_mem_of_spec R hr.spec (by rfl)
  · exact sSingle_mem_of_spec R (hs_iota00_r0q_x R) (by rfl)
  · exact sSingle_mem_of_spec R hyq (by rfl)

lemma sD_succIota00 : sD (withPin := withPin) R (succIota00 R) = 0 := by
  have hx := (c0_iota00 (withPin := withPin) R).mul (c0_xR R)
  have hy := (c0_iota00 (withPin := withPin) R).mul (c0_yR R)
  have hr := ((((c0_iota1 (withPin := withPin) R).mul (c0_ab R 2)).mul (c0_t R)).mul (c0_aq1 R 2)).neg
  have hyq := (((hs_iotaB2Y (withPin := withPin) R).mul (c0_t R).spec).mul (c0_aq1 R 2).spec).neg
  have hdy : dP1 (withPin := withPin) R (-(iotaB2Y R * at_ R * aq1 R 2)) =
      -(xP R * aiota1 R * ab R 2 * at_ R * aq1 R 2) := by
    rw [map_neg, dP1_t_c0 R (hs_iotaB2Y R) (c0_aq1 R 2), dP1_iotaB2Y]
  unfold succIota00
  simp only [sD_add]
  rw [sD_sSingle_p0x_r0a_c0 R 0 (hx.mul (c0_aa R 0)),
    sD_sSingle_p0x_r0a_c0 R 1 (hx.mul (c0_aa R 1)),
    sD_sSingle_p0x_r0b_c0 R 0 (hy.mul (c0_ab R 0)),
    sD_sSingle_p0x_r0b_c0 R 1 (hy.mul (c0_ab R 1)),
    sD_sSingle_p0x_r0c_c0 R 0 (hx.mul (c0_ac R 0)),
    sD_sSingle_p0x_r0c_c0 R 1 (hx.mul (c0_ac R 1)),
    sD_sSingle_p0x_r0c_c0 R 2 (hx.mul (c0_ac R 2)),
    sD_sSingle R hr.spec, sum_sSingle_deltaL, sum_sSingle_deltaR, hr.closed, sSingle_zero,
    sD_sSingle R (hs_iota00_r0q_x R), sum_sSingle_deltaL, sum_sSingle_deltaR, dP1_iota00_r0q_x,
    sD_sSingle R hyq, sum_sSingle_deltaL, sum_sSingle_deltaR, hdy]
  simp only [SuccIdx.deg, np_0, one_smul, smul_zero, zero_add, add_zero, sub_zero,
    Fin.reduceSucc, Fin.reduceCastSucc, mul_neg, neg_mul, neg_neg, mul_assoc,
    sSingle_add, sSingle_sub, sSingle_neg]
  abel

end IotaDeg0

/-! ## Section 2: `succIotaRX`, `succIotaR0`, `succIotaRY` (deg `-1`) -/

section IotaHomotopies

variable (R : Type) [CommRing R] {withPin : Bool}

lemma succIota01_mul_succXR :
    succIota01 (withPin := withPin) R * succXR R =
      sSingle R .p0x (.r1a 0) (aiota01 R * xR R * aa R 0) +
      sSingle R .p0x .r1q (aiota01 R * xR R * aa R 0 * at_ R * aq0R R 0) +
      (sSingle R .p0x (.r1a 1) (aiota01 R * xR R * aa R 1) +
       sSingle R .p0x .r1q (aiota01 R * xR R * aa R 1 * at_ R * aq0R R 1)) +
      sSingle R .p0x (.r1b 0) (aiota01 R * yR R * ab R 0) +
      sSingle R .p0x (.r1b 1) (aiota01 R * yR R * ab R 1) +
      (sSingle R .p0x (.r1c 0) (aiota01 R * xR R * ac R 0) +
       sSingle R .p0x .r1q (-(aiota01 R * xR R * ac R 0 * at_ R * aVR R 0))) +
      (sSingle R .p0x (.r1c 1) (aiota01 R * xR R * ac R 1) +
       sSingle R .p0x .r1q (-(aiota01 R * xR R * ac R 1 * at_ R * aVR R 1))) +
      (sSingle R .p0x (.r1c 2) (aiota01 R * xR R * ac R 2) +
       sSingle R .p0x .r1q (-(aiota01 R * xR R * ac R 2 * at_ R * aVR R 2))) +
      sSingle R .p0x .r1q (iota01_r0q R * xQ R) := by
  have hx := (c0_iota01 (withPin := withPin) R).mul (c0_xR R)
  have hy := (c0_iota01 (withPin := withPin) R).mul (c0_yR R)
  unfold succIota01
  simp only [add_mul]
  rw [sSingle_r0a_mul_succXR R 0 (hx.mul (c0_aa R 0)).spec,
    sSingle_r0a_mul_succXR R 1 (hx.mul (c0_aa R 1)).spec,
    sSingle_r0b_mul_succXR R 0 (hy.mul (c0_ab R 0)).spec,
    sSingle_r0b_mul_succXR R 1 (hy.mul (c0_ab R 1)).spec,
    sSingle_r0c_mul_succXR R 0 (hx.mul (c0_ac R 0)).spec,
    sSingle_r0c_mul_succXR R 1 (hx.mul (c0_ac R 1)).spec,
    sSingle_r0c_mul_succXR R 2 (hx.mul (c0_ac R 2)).spec,
    sSingle_r0q_mul_succXR R (hs_iota01_r0q R)]
  rfl

lemma succIota01_mul_succYR :
    succIota01 (withPin := withPin) R * succYR R =
      sSingle R .p0x (.r1a 1) (aiota01 R * xR R * aa R 0) +
      sSingle R .p0x (.r1a 2) (aiota01 R * xR R * aa R 1) +
      (sSingle R .p0x (.r1b 1) (aiota01 R * yR R * ab R 0) +
       sSingle R .p0x .r1q (-(aiota01 R * yR R * ab R 0 * at_ R * aq1R R 0))) +
      (sSingle R .p0x (.r1b 2) (aiota01 R * yR R * ab R 1) +
       sSingle R .p0x .r1q (-(aiota01 R * yR R * ab R 1 * at_ R * aq1R R 1))) +
      sSingle R .p0x (.r1c 1) (aiota01 R * xR R * ac R 0) +
      sSingle R .p0x (.r1c 2) (aiota01 R * xR R * ac R 1) +
      sSingle R .p0x (.r1c 3) (aiota01 R * xR R * ac R 2) +
      sSingle R .p0x .r1q (iota01_r0q R * yQ R) := by
  have hx := (c0_iota01 (withPin := withPin) R).mul (c0_xR R)
  have hy := (c0_iota01 (withPin := withPin) R).mul (c0_yR R)
  unfold succIota01
  simp only [add_mul]
  rw [sSingle_r0a_mul_succYR R 0 (hx.mul (c0_aa R 0)).spec,
    sSingle_r0a_mul_succYR R 1 (hx.mul (c0_aa R 1)).spec,
    sSingle_r0b_mul_succYR R 0 (hy.mul (c0_ab R 0)).spec,
    sSingle_r0b_mul_succYR R 1 (hy.mul (c0_ab R 1)).spec,
    sSingle_r0c_mul_succYR R 0 (hx.mul (c0_ac R 0)).spec,
    sSingle_r0c_mul_succYR R 1 (hx.mul (c0_ac R 1)).spec,
    sSingle_r0c_mul_succYR R 2 (hx.mul (c0_ac R 2)).spec,
    sSingle_r0q_mul_succYR R (hs_iota01_r0q R)]
  rfl

lemma succIota00_mul_succXR :
    succIota00 (withPin := withPin) R * succXR R =
      sSingle R .p0x (.r1a 0) (aiota00 R * xR R * aa R 0) +
      sSingle R .p0x .r1q (aiota00 R * xR R * aa R 0 * at_ R * aq0R R 0) +
      (sSingle R .p0x (.r1a 1) (aiota00 R * xR R * aa R 1) +
       sSingle R .p0x .r1q (aiota00 R * xR R * aa R 1 * at_ R * aq0R R 1)) +
      sSingle R .p0x (.r1b 0) (aiota00 R * yR R * ab R 0) +
      sSingle R .p0x (.r1b 1) (aiota00 R * yR R * ab R 1) +
      (sSingle R .p0x (.r1c 0) (aiota00 R * xR R * ac R 0) +
       sSingle R .p0x .r1q (-(aiota00 R * xR R * ac R 0 * at_ R * aVR R 0))) +
      (sSingle R .p0x (.r1c 1) (aiota00 R * xR R * ac R 1) +
       sSingle R .p0x .r1q (-(aiota00 R * xR R * ac R 1 * at_ R * aVR R 1))) +
      (sSingle R .p0x (.r1c 2) (aiota00 R * xR R * ac R 2) +
       sSingle R .p0x .r1q (-(aiota00 R * xR R * ac R 2 * at_ R * aVR R 2))) +
      sSingle R .p0r .r1q (-(aiota1 R * ab R 2 * at_ R * aq1 R 2) * xQ R) +
      sSingle R .p0x .r1q (iota00_r0q_x R * xQ R) +
      sSingle R .p0y .r1q (-(iotaB2Y R * at_ R * aq1 R 2) * xQ R) := by
  have hx := (c0_iota00 (withPin := withPin) R).mul (c0_xR R)
  have hy := (c0_iota00 (withPin := withPin) R).mul (c0_yR R)
  have hr := ((((c0_iota1 (withPin := withPin) R).mul (c0_ab R 2)).mul (c0_t R)).mul (c0_aq1 R 2)).neg
  have hyq := (((hs_iotaB2Y (withPin := withPin) R).mul (c0_t R).spec).mul (c0_aq1 R 2).spec).neg
  unfold succIota00
  simp only [add_mul]
  rw [sSingle_r0a_mul_succXR R 0 (hx.mul (c0_aa R 0)).spec,
    sSingle_r0a_mul_succXR R 1 (hx.mul (c0_aa R 1)).spec,
    sSingle_r0b_mul_succXR R 0 (hy.mul (c0_ab R 0)).spec,
    sSingle_r0b_mul_succXR R 1 (hy.mul (c0_ab R 1)).spec,
    sSingle_r0c_mul_succXR R 0 (hx.mul (c0_ac R 0)).spec,
    sSingle_r0c_mul_succXR R 1 (hx.mul (c0_ac R 1)).spec,
    sSingle_r0c_mul_succXR R 2 (hx.mul (c0_ac R 2)).spec,
    sSingle_r0q_mul_succXR R hr.spec,
    sSingle_r0q_mul_succXR R (hs_iota00_r0q_x R),
    sSingle_r0q_mul_succXR R hyq]
  rfl

lemma succIota00_mul_succYR :
    succIota00 (withPin := withPin) R * succYR R =
      sSingle R .p0x (.r1a 1) (aiota00 R * xR R * aa R 0) +
      sSingle R .p0x (.r1a 2) (aiota00 R * xR R * aa R 1) +
      (sSingle R .p0x (.r1b 1) (aiota00 R * yR R * ab R 0) +
       sSingle R .p0x .r1q (-(aiota00 R * yR R * ab R 0 * at_ R * aq1R R 0))) +
      (sSingle R .p0x (.r1b 2) (aiota00 R * yR R * ab R 1) +
       sSingle R .p0x .r1q (-(aiota00 R * yR R * ab R 1 * at_ R * aq1R R 1))) +
      sSingle R .p0x (.r1c 1) (aiota00 R * xR R * ac R 0) +
      sSingle R .p0x (.r1c 2) (aiota00 R * xR R * ac R 1) +
      sSingle R .p0x (.r1c 3) (aiota00 R * xR R * ac R 2) +
      sSingle R .p0r .r1q (-(aiota1 R * ab R 2 * at_ R * aq1 R 2) * yQ R) +
      sSingle R .p0x .r1q (iota00_r0q_x R * yQ R) +
      sSingle R .p0y .r1q (-(iotaB2Y R * at_ R * aq1 R 2) * yQ R) := by
  have hx := (c0_iota00 (withPin := withPin) R).mul (c0_xR R)
  have hy := (c0_iota00 (withPin := withPin) R).mul (c0_yR R)
  have hr := ((((c0_iota1 (withPin := withPin) R).mul (c0_ab R 2)).mul (c0_t R)).mul (c0_aq1 R 2)).neg
  have hyq := (((hs_iotaB2Y (withPin := withPin) R).mul (c0_t R).spec).mul (c0_aq1 R 2).spec).neg
  unfold succIota00
  simp only [add_mul]
  rw [sSingle_r0a_mul_succYR R 0 (hx.mul (c0_aa R 0)).spec,
    sSingle_r0a_mul_succYR R 1 (hx.mul (c0_aa R 1)).spec,
    sSingle_r0b_mul_succYR R 0 (hy.mul (c0_ab R 0)).spec,
    sSingle_r0b_mul_succYR R 1 (hy.mul (c0_ab R 1)).spec,
    sSingle_r0c_mul_succYR R 0 (hx.mul (c0_ac R 0)).spec,
    sSingle_r0c_mul_succYR R 1 (hx.mul (c0_ac R 1)).spec,
    sSingle_r0c_mul_succYR R 2 (hx.mul (c0_ac R 2)).spec,
    sSingle_r0q_mul_succYR R hr.spec,
    sSingle_r0q_mul_succYR R (hs_iota00_r0q_x R),
    sSingle_r0q_mul_succYR R hyq]
  rfl

lemma succXP_mul_succIota1 :
    succXP (withPin := withPin) R * succIota1 R =
      sSingle R .p0x (.r1a 0) (aiota01 R * xR R * aa R 0) +
      sSingle R .p0x (.r1a 1) (aiota01 R * xR R * aa R 1) +
      sSingle R .p0x (.r1a 2) (aiota01 R * xR R * aa R 2) +
      sSingle R .p0x (.r1b 0) (aiota01 R * yR R * ab R 0) +
      sSingle R .p0x (.r1b 1) (aiota01 R * yR R * ab R 1) +
      sSingle R .p0x (.r1b 2) (aiota01 R * yR R * ab R 2) +
      sSingle R .p0x (.r1c 0) (aiota01 R * xR R * ac R 0) +
      sSingle R .p0x (.r1c 1) (aiota01 R * xR R * ac R 1) +
      sSingle R .p0x (.r1c 2) (aiota01 R * xR R * ac R 2) +
      sSingle R .p0x (.r1c 3) (aiota01 R * xR R * ac R 3) +
      sSingle R .p0x .r1q (iota1_r1q R) := by
  have hx := (c0_iota01 (withPin := withPin) R).mul (c0_xR R)
  have hy := (c0_iota01 (withPin := withPin) R).mul (c0_yR R)
  unfold succIota1
  simp only [mul_add]
  rw [succXP_mul_p1 R (hx.mul (c0_aa R 0)).spec,
    succXP_mul_p1 R (hx.mul (c0_aa R 1)).spec,
    succXP_mul_p1 R (hx.mul (c0_aa R 2)).spec,
    succXP_mul_p1 R (hy.mul (c0_ab R 0)).spec,
    succXP_mul_p1 R (hy.mul (c0_ab R 1)).spec,
    succXP_mul_p1 R (hy.mul (c0_ab R 2)).spec,
    succXP_mul_p1 R (hx.mul (c0_ac R 0)).spec,
    succXP_mul_p1 R (hx.mul (c0_ac R 1)).spec,
    succXP_mul_p1 R (hx.mul (c0_ac R 2)).spec,
    succXP_mul_p1 R (hx.mul (c0_ac R 3)).spec,
    succXP_mul_p1 R (hs_iota1_r1q R)]

lemma succYP_mul_succIota1 :
    succYP (withPin := withPin) R * succIota1 R =
      sSingle R .p0y (.r1a 0) (aiota01 R * xR R * aa R 0) +
      sSingle R .p0y (.r1a 1) (aiota01 R * xR R * aa R 1) +
      sSingle R .p0y (.r1a 2) (aiota01 R * xR R * aa R 2) +
      sSingle R .p0y (.r1b 0) (aiota01 R * yR R * ab R 0) +
      sSingle R .p0y (.r1b 1) (aiota01 R * yR R * ab R 1) +
      sSingle R .p0y (.r1b 2) (aiota01 R * yR R * ab R 2) +
      sSingle R .p0y (.r1c 0) (aiota01 R * xR R * ac R 0) +
      sSingle R .p0y (.r1c 1) (aiota01 R * xR R * ac R 1) +
      sSingle R .p0y (.r1c 2) (aiota01 R * xR R * ac R 2) +
      sSingle R .p0y (.r1c 3) (aiota01 R * xR R * ac R 3) +
      sSingle R .p0y .r1q (iota1_r1q R) := by
  have hx := (c0_iota01 (withPin := withPin) R).mul (c0_xR R)
  have hy := (c0_iota01 (withPin := withPin) R).mul (c0_yR R)
  unfold succIota1
  simp only [mul_add]
  rw [succYP_mul_p1 R (hx.mul (c0_aa R 0)).spec,
    succYP_mul_p1 R (hx.mul (c0_aa R 1)).spec,
    succYP_mul_p1 R (hx.mul (c0_aa R 2)).spec,
    succYP_mul_p1 R (hy.mul (c0_ab R 0)).spec,
    succYP_mul_p1 R (hy.mul (c0_ab R 1)).spec,
    succYP_mul_p1 R (hy.mul (c0_ab R 2)).spec,
    succYP_mul_p1 R (hx.mul (c0_ac R 0)).spec,
    succYP_mul_p1 R (hx.mul (c0_ac R 1)).spec,
    succYP_mul_p1 R (hx.mul (c0_ac R 2)).spec,
    succYP_mul_p1 R (hx.mul (c0_ac R 3)).spec,
    succYP_mul_p1 R (hs_iota1_r1q R)]

/-! ### `succIotaRX` -/

/-- Image of `iotaRX` (`3 ⟶ 0`, deg `-1`). -/
def succIotaRX : SMat (withPin := withPin) R :=
  sSingle R .p0x (.r1a 2) (-(aiota01 R * aaR R 3)) +
  sSingle R .p0x (.r1b 2) (-(aiota00 R * abR R 3) + aiotaR0 R * ab R 2) +
  sSingle R .p0x (.r1c 3) (-(aiota01 R * acR R 4)) +
  sSingle R .p0x .r1q (aiota01 R * pA R .rel2S rfl)

lemma succIotaRX_mem : succIotaRX (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) (-1) := by
  have ha : HasSpec (withPin := withPin) R 0 4 (-1) (-(aiota01 R * aaR R 3)) :=
    ((c0_iota01 R).spec.mul (HasSpec.ofLabel R (.abvR 0 3) rfl)).neg
  have hb : HasSpec (withPin := withPin) R 0 4 (-1) (-(aiota00 R * abR R 3) + aiotaR0 R * ab R 2) :=
    (((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).neg).add
      ((HasSpec.ofLabel R .iotaR0 rfl).mul (c0_ab R 2).spec)
  have hc : HasSpec (withPin := withPin) R 0 4 (-1) (-(aiota01 R * acR R 4)) :=
    ((c0_iota01 R).spec.mul (HasSpec.ofLabel R (.cR 4) rfl)).neg
  have hq : HasSpec (withPin := withPin) R 0 7 (-2) (aiota01 R * pA R .rel2S rfl) :=
    (c0_iota01 R).spec.mul (HasSpec.ofLabel R .rel2S rfl)
  unfold succIotaRX
  exact add_mem (add_mem (add_mem
    (sSingle_mem_of_spec R ha (by rfl))
    (sSingle_mem_of_spec R hb (by rfl)))
    (sSingle_mem_of_spec R hc (by rfl)))
    (sSingle_mem_of_spec R hq (by rfl))

lemma sD_succIotaRX :
    sD (withPin := withPin) R (succIotaRX R) = succIota01 R * succXR R - succXP R * succIota1 R := by
  have ha : HasSpec (withPin := withPin) R 0 4 (-1) (-(aiota01 R * aaR R 3)) :=
    ((c0_iota01 R).spec.mul (HasSpec.ofLabel R (.abvR 0 3) rfl)).neg
  have hb : HasSpec (withPin := withPin) R 0 4 (-1) (-(aiota00 R * abR R 3) + aiotaR0 R * ab R 2) :=
    (((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).neg).add
      ((HasSpec.ofLabel R .iotaR0 rfl).mul (c0_ab R 2).spec)
  have hc : HasSpec (withPin := withPin) R 0 4 (-1) (-(aiota01 R * acR R 4)) :=
    ((c0_iota01 R).spec.mul (HasSpec.ofLabel R (.cR 4) rfl)).neg
  have hq : HasSpec (withPin := withPin) R 0 7 (-2) (aiota01 R * pA R .rel2S rfl) :=
    (c0_iota01 R).spec.mul (HasSpec.ofLabel R .rel2S rfl)
  have hda : dP1 (withPin := withPin) R (-(aiota01 R * aaR R 3)) = -(aiota01 R * xR R * aa R 2) := by
    rw [map_neg, dP1_mul_deg0 R (c0_iota01 R).spec (c0_iota01 R).closed, dP1_pA]
    simp only [p1LabelBoundary, mul_assoc]
  have hdb : dP1 (withPin := withPin) R (-(aiota00 R * abR R 3) + aiotaR0 R * ab R 2) =
      -(aiota01 R * yR R * ab R 2) := by
    rw [map_add, map_neg, dP1_mul_deg0 R (c0_iota00 R).spec (c0_iota00 R).closed,
      dP1_mul_right_closed R (HasSpec.ofLabel R .iotaR0 rfl) (c0_ab R 2).closed, dP1_pA, dP1_pA]
    simp only [p1LabelBoundary, sub_mul, mul_assoc]; abel
  have hdc : dP1 (withPin := withPin) R (-(aiota01 R * acR R 4)) = -(aiota01 R * xR R * ac R 3) := by
    rw [map_neg, dP1_mul_deg0 R (c0_iota01 R).spec (c0_iota01 R).closed, dP1_pA]
    simp only [p1LabelBoundary, mul_assoc]
  have hdq : dP1 (withPin := withPin) R (aiota01 R * pA R .rel2S rfl) +
      -(aiota01 R * aaR R 3) * (at_ R * aq0 R 2 * yQ R) +
      (-(aiota00 R * abR R 3) + aiotaR0 R * ab R 2) * (at_ R * aq1 R 2 * xQ R) +
      -(aiota01 R * acR R 4) * -(at_ R * aV R 3 * yQ R) =
      aiota01 R * xR R * aa R 0 * at_ R * aq0R R 0 +
      aiota01 R * xR R * aa R 1 * at_ R * aq0R R 1 +
      -(aiota01 R * xR R * ac R 0 * at_ R * aVR R 0) +
      -(aiota01 R * xR R * ac R 1 * at_ R * aVR R 1) +
      -(aiota01 R * xR R * ac R 2 * at_ R * aVR R 2) +
      iota01_r0q R * xQ R - iota1_r1q R := by
    rw [dP1_mul_deg0 R (c0_iota01 R).spec (c0_iota01 R).closed, dP1_ar2S]
    unfold iota01_r0q iota1_r1q tele3 tele4
    simp only [add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  have hsq := congrArg (sSingle (withPin := withPin) R .p0x .r1q) hdq
  simp only [sSingle_add, sSingle_sub] at hsq
  rw [succIota01_mul_succXR, succXP_mul_succIota1]
  unfold succIotaRX
  simp only [sD_add]
  rw [sD_sSingle R ha, sD_sSingle R hb, sD_sSingle R hc, sD_sSingle R hq,
    sum_sSingle_deltaL, sum_sSingle_deltaR, sum_sSingle_deltaL, sum_sSingle_deltaR,
    sum_sSingle_deltaL, sum_sSingle_deltaR, sum_sSingle_deltaL, sum_sSingle_deltaR,
    hda, hdb, hdc]
  simp only [SuccIdx.deg, show ((-2 : ℤ) - -1 + 0 = -1) from rfl,
    show ((-1 : ℤ) - 0 + 0 = -1) from rfl, sub_zero, add_zero, np_0, np_m1, one_smul,
    neg_one_smul_sMat, smul_zero, zero_add, sub_neg_eq_add]
  rw [show sSingle (withPin := withPin) R .p0x (.r1a 2) (-(aiota01 R * xR R * aa R 2)) =
      -sSingle R .p0x (.r1a 2) (aiota01 R * xR R * aa R 2) from sSingle_neg _ _ _ _,
    show sSingle (withPin := withPin) R .p0x (.r1b 2) (-(aiota01 R * yR R * ab R 2)) =
      -sSingle R .p0x (.r1b 2) (aiota01 R * yR R * ab R 2) from sSingle_neg _ _ _ _,
    show sSingle (withPin := withPin) R .p0x (.r1c 3) (-(aiota01 R * xR R * ac R 3)) =
      -sSingle R .p0x (.r1c 3) (aiota01 R * xR R * ac R 3) from sSingle_neg _ _ _ _]
  calc _ = -sSingle R .p0x (.r1a 2) (aiota01 R * xR R * aa R 2) -
        sSingle R .p0x (.r1b 2) (aiota01 R * yR R * ab R 2) -
        sSingle R .p0x (.r1c 3) (aiota01 R * xR R * ac R 3) +
        (sSingle R .p0x .r1q (dP1 R (aiota01 R * pA R .rel2S rfl)) +
         sSingle R .p0x .r1q (-(aiota01 R * aaR R 3) * (at_ R * aq0 R 2 * yQ R)) +
         sSingle R .p0x .r1q ((-(aiota00 R * abR R 3) + aiotaR0 R * ab R 2) * (at_ R * aq1 R 2 * xQ R)) +
         sSingle R .p0x .r1q (-(aiota01 R * acR R 4) * -(at_ R * aV R 3 * yQ R))) := by abel
    _ = _ := by rw [hsq]; abel

/-! ### `succIotaR0` -/

/-- Image of `iotaR0` (`3 ⟶ 0`, deg `-1`). -/
def succIotaR0 : SMat (withPin := withPin) R :=
  sSingle R .p0x (.r1a 0) (aiota01 R * aaR R 0 + aiotaR0 R * aa R 0) +
  sSingle R .p0x (.r1a 1) (-(aiota01 R * aaR R 1) + aiotaR0 R * aa R 1) +
  sSingle R .p0x (.r1a 2) (-(aiota01 R * aaR R 2) - aiota00 R * aaR R 3 + aiotaR0 R * aa R 2) +
  sSingle R .p0x (.r1b 0) (aiota00 R * abR R 0) +
  sSingle R .p0x (.r1b 1) (-(aiota00 R * abR R 1) + aiotaR0 R * ab R 0) +
  sSingle R .p0r (.r1b 2) (-(aiota1 R * ab R 2)) +
  sSingle R .p0x (.r1b 2) (-(aiotaRY R * ab R 2) - aiota00 R * abR R 2 + aiotaR0 R * ab R 1) +
  sSingle R .p0y (.r1b 2) (-iotaB2Y R) +
  sSingle R .p0x (.r1c 0) (aiota01 R * acR R 0 + aiotaR0 R * ac R 0) +
  sSingle R .p0x (.r1c 1) (-(aiota01 R * acR R 1) + aiotaR0 R * ac R 1) +
  sSingle R .p0x (.r1c 2) (-(aiota01 R * acR R 2) + aiotaR0 R * ac R 2) +
  sSingle R .p0x (.r1c 3) (-(aiota01 R * acR R 3) - aiota00 R * acR R 4 + aiotaR0 R * ac R 3) +
  sSingle R .p0x .r1q (aiota00 R * pA R .rel2S rfl + aiotaR0 R * iotaW R)

lemma succIotaR0_mem : succIotaR0 (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) (-1) := by
  have hi00 := (c0_iota00 (withPin := withPin) R).spec
  have hi01 := (c0_iota01 (withPin := withPin) R).spec
  have hiR0 := HasSpec.ofLabel (withPin := withPin) R .iotaR0 rfl
  have hiRY := HasSpec.ofLabel (withPin := withPin) R .iotaRY rfl
  unfold succIotaR0
  repeat apply add_mem
  · exact sSingle_mem_of_spec R ((hi01.mul (HasSpec.ofLabel R (.abvR 0 0) rfl)).add (hiR0.mul (c0_aa R 0).spec)) (by rfl)
  · exact sSingle_mem_of_spec R ((hi01.mul (HasSpec.ofLabel R (.abvR 0 1) rfl)).neg.add (hiR0.mul (c0_aa R 1).spec)) (by rfl)
  · exact sSingle_mem_of_spec R (((hi01.mul (HasSpec.ofLabel R (.abvR 0 2) rfl)).neg.sub (hi00.mul (HasSpec.ofLabel R (.abvR 0 3) rfl))).add (hiR0.mul (c0_aa R 2).spec)) (by rfl)
  · exact sSingle_mem_of_spec R (hi00.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)) (by rfl)
  · exact sSingle_mem_of_spec R ((hi00.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)).neg.add (hiR0.mul (c0_ab R 0).spec)) (by rfl)
  · exact sSingle_mem_of_spec R ((c0_iota1 R).spec.mul (c0_ab R 2).spec).neg (by rfl)
  · exact sSingle_mem_of_spec R (((hiRY.mul (c0_ab R 2).spec).neg.sub (hi00.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))).add (hiR0.mul (c0_ab R 1).spec)) (by rfl)
  · exact sSingle_mem_of_spec R (hs_iotaB2Y R).neg (by rfl)
  · exact sSingle_mem_of_spec R ((hi01.mul (HasSpec.ofLabel R (.cR 0) rfl)).add (hiR0.mul (c0_ac R 0).spec)) (by rfl)
  · exact sSingle_mem_of_spec R ((hi01.mul (HasSpec.ofLabel R (.cR 1) rfl)).neg.add (hiR0.mul (c0_ac R 1).spec)) (by rfl)
  · exact sSingle_mem_of_spec R ((hi01.mul (HasSpec.ofLabel R (.cR 2) rfl)).neg.add (hiR0.mul (c0_ac R 2).spec)) (by rfl)
  · exact sSingle_mem_of_spec R (((hi01.mul (HasSpec.ofLabel R (.cR 3) rfl)).neg.sub (hi00.mul (HasSpec.ofLabel R (.cR 4) rfl))).add (hiR0.mul (c0_ac R 3).spec)) (by rfl)
  · exact sSingle_mem_of_spec R ((hi00.mul (HasSpec.ofLabel R .rel2S rfl)).add (hiR0.mul (hs_iotaW R))) (by rfl)

lemma sD_succIotaR0 :
    sD (withPin := withPin) R (succIotaR0 R) = succIota00 R * succXR R - succIota01 R * succYR R := by
  have hi00 := (c0_iota00 (withPin := withPin) R)
  have hi01 := (c0_iota01 (withPin := withPin) R)
  have hiR0 := HasSpec.ofLabel (withPin := withPin) R .iotaR0 rfl
  have hiRY := HasSpec.ofLabel (withPin := withPin) R .iotaRY rfl
  have sa0 := (hi01.spec.mul (HasSpec.ofLabel R (.abvR 0 0) rfl)).add (hiR0.mul (c0_aa R 0).spec)
  have sa1 := (hi01.spec.mul (HasSpec.ofLabel R (.abvR 0 1) rfl)).neg.add (hiR0.mul (c0_aa R 1).spec)
  have sa2 := ((hi01.spec.mul (HasSpec.ofLabel R (.abvR 0 2) rfl)).neg.sub (hi00.spec.mul (HasSpec.ofLabel R (.abvR 0 3) rfl))).add (hiR0.mul (c0_aa R 2).spec)
  have sb0 := hi00.spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)
  have sb1 := (hi00.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)).neg.add (hiR0.mul (c0_ab R 0).spec)
  have sb2r := ((c0_iota1 (withPin := withPin) R).mul (c0_ab R 2)).neg
  have sb2x := ((hiRY.mul (c0_ab R 2).spec).neg.sub (hi00.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))).add (hiR0.mul (c0_ab R 1).spec)
  have sb2y := (hs_iotaB2Y (withPin := withPin) R).neg
  have sc0 := (hi01.spec.mul (HasSpec.ofLabel R (.cR 0) rfl)).add (hiR0.mul (c0_ac R 0).spec)
  have sc1 := (hi01.spec.mul (HasSpec.ofLabel R (.cR 1) rfl)).neg.add (hiR0.mul (c0_ac R 1).spec)
  have sc2 := (hi01.spec.mul (HasSpec.ofLabel R (.cR 2) rfl)).neg.add (hiR0.mul (c0_ac R 2).spec)
  have sc3 := ((hi01.spec.mul (HasSpec.ofLabel R (.cR 3) rfl)).neg.sub (hi00.spec.mul (HasSpec.ofLabel R (.cR 4) rfl))).add (hiR0.mul (c0_ac R 3).spec)
  have sq : HasSpec (withPin := withPin) R 0 7 (-2) (aiota00 R * pA R .rel2S rfl + aiotaR0 R * iotaW R) :=
    (hi00.spec.mul (HasSpec.ofLabel R .rel2S rfl)).add (hiR0.mul (hs_iotaW R))
  -- Non-r1q scalar differentials
  have da0 : dP1 (withPin := withPin) R (aiota01 R * aaR R 0 + aiotaR0 R * aa R 0) = aiota00 R * xR R * aa R 0 := by
    rw [map_add, dP1_mul_deg0 R hi01.spec hi01.closed, dP1_mul_right_closed R hiR0 (c0_aa R 0).closed,
      dP1_pA, dP1_pA]; simp only [p1LabelBoundary, sub_mul, mul_assoc]; abel
  have da1 : dP1 (withPin := withPin) R (-(aiota01 R * aaR R 1) + aiotaR0 R * aa R 1) =
      aiota00 R * xR R * aa R 1 - aiota01 R * xR R * aa R 0 := by
    rw [map_add, map_neg, dP1_mul_deg0 R hi01.spec hi01.closed, dP1_mul_right_closed R hiR0 (c0_aa R 1).closed,
      dP1_pA, dP1_pA]; simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  have da2 : dP1 (withPin := withPin) R (-(aiota01 R * aaR R 2) - aiota00 R * aaR R 3 + aiotaR0 R * aa R 2) =
      -(aiota01 R * xR R * aa R 1) := by
    rw [map_add, map_sub, map_neg, dP1_mul_deg0 R hi01.spec hi01.closed, dP1_mul_deg0 R hi00.spec hi00.closed,
      dP1_mul_right_closed R hiR0 (c0_aa R 2).closed, dP1_pA, dP1_pA, dP1_pA]
    simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  have db0 : dP1 (withPin := withPin) R (aiota00 R * abR R 0) = aiota00 R * yR R * ab R 0 := by
    rw [dP1_mul_deg0 R hi00.spec hi00.closed, dP1_pA]; simp only [p1LabelBoundary, mul_assoc]
  have db1 : dP1 (withPin := withPin) R (-(aiota00 R * abR R 1) + aiotaR0 R * ab R 0) =
      aiota00 R * yR R * ab R 1 - aiota01 R * yR R * ab R 0 := by
    rw [map_add, map_neg, dP1_mul_deg0 R hi00.spec hi00.closed, dP1_mul_right_closed R hiR0 (c0_ab R 0).closed,
      dP1_pA, dP1_pA]; simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  have db2x : dP1 (withPin := withPin) R (-(aiotaRY R * ab R 2) - aiota00 R * abR R 2 + aiotaR0 R * ab R 1) =
      yP R * aiota1 R * ab R 2 - aiota01 R * yR R * ab R 1 := by
    rw [map_add, map_sub, map_neg, dP1_mul_right_closed R hiRY (c0_ab R 2).closed,
      dP1_mul_deg0 R hi00.spec hi00.closed, dP1_mul_right_closed R hiR0 (c0_ab R 1).closed,
      dP1_pA, dP1_pA, dP1_pA]
    simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  have dc0 : dP1 (withPin := withPin) R (aiota01 R * acR R 0 + aiotaR0 R * ac R 0) = aiota00 R * xR R * ac R 0 := by
    rw [map_add, dP1_mul_deg0 R hi01.spec hi01.closed, dP1_mul_right_closed R hiR0 (c0_ac R 0).closed,
      dP1_pA, dP1_pA]; simp only [p1LabelBoundary, sub_mul, mul_assoc]; abel
  have dc1 : dP1 (withPin := withPin) R (-(aiota01 R * acR R 1) + aiotaR0 R * ac R 1) =
      aiota00 R * xR R * ac R 1 - aiota01 R * xR R * ac R 0 := by
    rw [map_add, map_neg, dP1_mul_deg0 R hi01.spec hi01.closed, dP1_mul_right_closed R hiR0 (c0_ac R 1).closed,
      dP1_pA, dP1_pA]; simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  have dc2 : dP1 (withPin := withPin) R (-(aiota01 R * acR R 2) + aiotaR0 R * ac R 2) =
      aiota00 R * xR R * ac R 2 - aiota01 R * xR R * ac R 1 := by
    rw [map_add, map_neg, dP1_mul_deg0 R hi01.spec hi01.closed, dP1_mul_right_closed R hiR0 (c0_ac R 2).closed,
      dP1_pA, dP1_pA]; simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  have dc3 : dP1 (withPin := withPin) R (-(aiota01 R * acR R 3) - aiota00 R * acR R 4 + aiotaR0 R * ac R 3) =
      -(aiota01 R * xR R * ac R 2) := by
    rw [map_add, map_sub, map_neg, dP1_mul_deg0 R hi01.spec hi01.closed, dP1_mul_deg0 R hi00.spec hi00.closed,
      dP1_mul_right_closed R hiR0 (c0_ac R 3).closed, dP1_pA, dP1_pA, dP1_pA]
    simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  have dq : dP1 (withPin := withPin) R (aiota00 R * pA R .rel2S rfl + aiotaR0 R * iotaW R) +
      (aiota01 R * aaR R 0 + aiotaR0 R * aa R 0) * (at_ R * aq0 R 0 * yQ R) +
      (-(aiota01 R * aaR R 1) + aiotaR0 R * aa R 1) * (at_ R * aq0 R 1 * yQ R) +
      (-(aiota01 R * aaR R 2) - aiota00 R * aaR R 3 + aiotaR0 R * aa R 2) * (at_ R * aq0 R 2 * yQ R) +
      (aiota00 R * abR R 0) * (at_ R * aq1 R 0 * xQ R) +
      (-(aiota00 R * abR R 1) + aiotaR0 R * ab R 0) * (at_ R * aq1 R 1 * xQ R) +
      (-(aiotaRY R * ab R 2) - aiota00 R * abR R 2 + aiotaR0 R * ab R 1) * (at_ R * aq1 R 2 * xQ R) +
      (aiota01 R * acR R 0 + aiotaR0 R * ac R 0) * -(at_ R * aV R 0 * yQ R) +
      (-(aiota01 R * acR R 1) + aiotaR0 R * ac R 1) * -(at_ R * aV R 1 * yQ R) +
      (-(aiota01 R * acR R 2) + aiotaR0 R * ac R 2) * -(at_ R * aV R 2 * yQ R) +
      (-(aiota01 R * acR R 3) - aiota00 R * acR R 4 + aiotaR0 R * ac R 3) * -(at_ R * aV R 3 * yQ R) =
      aiota00 R * xR R * aa R 0 * at_ R * aq0R R 0 +
      aiota00 R * xR R * aa R 1 * at_ R * aq0R R 1 +
      -(aiota00 R * xR R * ac R 0 * at_ R * aVR R 0) +
      -(aiota00 R * xR R * ac R 1 * at_ R * aVR R 1) +
      -(aiota00 R * xR R * ac R 2 * at_ R * aVR R 2) +
      iota00_r0q_x R * xQ R -
      (-(aiota01 R * yR R * ab R 0 * at_ R * aq1R R 0) +
       -(aiota01 R * yR R * ab R 1 * at_ R * aq1R R 1) +
       iota01_r0q R * yQ R) := by
    rw [map_add, dP1_mul_deg0 R hi00.spec hi00.closed, dP1_ar2S,
      dP1_mul_neg1 R hiR0, dP1_pA R .iotaR0 rfl, dP1_iotaW]
    unfold iotaW iota00_r0q_x iota01_r0q dot3 dot4 tele3 tele4
    simp only [p1LabelBoundary, add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  have hsq := congrArg (sSingle (withPin := withPin) R .p0x .r1q) dq
  simp only [sSingle_add, sSingle_sub, sSingle_neg] at hsq
  rw [succIota00_mul_succXR, succIota01_mul_succYR]
  unfold succIotaR0
  simp only [sD_add]
  rw [sD_sSingle R sa0, sD_sSingle R sa1, sD_sSingle R sa2,
    sD_sSingle R sb0, sD_sSingle R sb1, sD_sSingle R sb2r.spec, sD_sSingle R sb2x, sD_sSingle R sb2y,
    sD_sSingle R sc0, sD_sSingle R sc1, sD_sSingle R sc2, sD_sSingle R sc3, sD_sSingle R sq]
  simp only [sum_sSingle_deltaL, sum_sSingle_deltaR, sb2r.closed, sSingle_zero,
    da0, da1, da2, db0, db1, db2x, dc0, dc1, dc2, dc3, map_neg, dP1_iotaB2Y,
    SuccIdx.deg, P1Label.deg, show (0 : ℤ) + -1 = -1 from rfl,
    show (-1 : ℤ) + 0 = -1 from rfl, show ((-1 : ℤ) - 0 + 0 = -1) from rfl,
    show ((0 : ℤ) - 0 + -1 = -1) from rfl, show ((-2 : ℤ) - -1 + 0 = -1) from rfl,
    np_0, np_m1, one_smul, neg_one_smul_sMat, smul_zero, zero_add, add_zero, sub_zero,
    sub_neg_eq_add, sSingle_add, sSingle_sub, sSingle_neg]
  calc _ = sSingle R .p0x (.r1a 0) (aiota00 R * xR R * aa R 0) +
        (sSingle R .p0x (.r1a 1) (aiota00 R * xR R * aa R 1) - sSingle R .p0x (.r1a 1) (aiota01 R * xR R * aa R 0)) -
        sSingle R .p0x (.r1a 2) (aiota01 R * xR R * aa R 1) +
        sSingle R .p0x (.r1b 0) (aiota00 R * yR R * ab R 0) +
        (sSingle R .p0x (.r1b 1) (aiota00 R * yR R * ab R 1) - sSingle R .p0x (.r1b 1) (aiota01 R * yR R * ab R 0)) -
        sSingle R .p0x (.r1b 2) (aiota01 R * yR R * ab R 1) +
        sSingle R .p0x (.r1c 0) (aiota00 R * xR R * ac R 0) +
        (sSingle R .p0x (.r1c 1) (aiota00 R * xR R * ac R 1) - sSingle R .p0x (.r1c 1) (aiota01 R * xR R * ac R 0)) +
        (sSingle R .p0x (.r1c 2) (aiota00 R * xR R * ac R 2) - sSingle R .p0x (.r1c 2) (aiota01 R * xR R * ac R 1)) -
        sSingle R .p0x (.r1c 3) (aiota01 R * xR R * ac R 2) +
        sSingle R .p0r .r1q (-(aiota1 R * ab R 2 * at_ R * aq1 R 2) * xQ R) +
        sSingle R .p0y .r1q (-(iotaB2Y R * at_ R * aq1 R 2) * xQ R) +
        (sSingle R .p0x .r1q (dP1 R (aiota00 R * pA R .rel2S rfl + aiotaR0 R * iotaW R)) +
         sSingle R .p0x .r1q ((aiota01 R * aaR R 0 + aiotaR0 R * aa R 0) * (at_ R * aq0 R 0 * yQ R)) +
         sSingle R .p0x .r1q ((-(aiota01 R * aaR R 1) + aiotaR0 R * aa R 1) * (at_ R * aq0 R 1 * yQ R)) +
         sSingle R .p0x .r1q ((-(aiota01 R * aaR R 2) - aiota00 R * aaR R 3 + aiotaR0 R * aa R 2) * (at_ R * aq0 R 2 * yQ R)) +
         sSingle R .p0x .r1q (aiota00 R * abR R 0 * (at_ R * aq1 R 0 * xQ R)) +
         sSingle R .p0x .r1q ((-(aiota00 R * abR R 1) + aiotaR0 R * ab R 0) * (at_ R * aq1 R 1 * xQ R)) +
         sSingle R .p0x .r1q ((-(aiotaRY R * ab R 2) - aiota00 R * abR R 2 + aiotaR0 R * ab R 1) * (at_ R * aq1 R 2 * xQ R)) +
         sSingle R .p0x .r1q ((aiota01 R * acR R 0 + aiotaR0 R * ac R 0) * -(at_ R * aV R 0 * yQ R)) +
         sSingle R .p0x .r1q ((-(aiota01 R * acR R 1) + aiotaR0 R * ac R 1) * -(at_ R * aV R 1 * yQ R)) +
         sSingle R .p0x .r1q ((-(aiota01 R * acR R 2) + aiotaR0 R * ac R 2) * -(at_ R * aV R 2 * yQ R)) +
         sSingle R .p0x .r1q ((-(aiota01 R * acR R 3) - aiota00 R * acR R 4 + aiotaR0 R * ac R 3) * -(at_ R * aV R 3 * yQ R))) := by
          simp only [show yP R * -(aiota1 (withPin := withPin) R * ab R 2) = -(yP R * aiota1 R * ab R 2) by simp [mul_neg, mul_assoc],
            show -xP R * -(aiota1 (withPin := withPin) R * ab R 2) = xP R * aiota1 R * ab R 2 by simp [neg_mul, mul_neg, mul_assoc],
            show -(aiota1 (withPin := withPin) R * ab R 2) * (at_ R * aq1 R 2 * xQ R) = -(aiota1 R * ab R 2 * at_ R * aq1 R 2) * xQ R by simp [neg_mul, mul_assoc],
            show -iotaB2Y (withPin := withPin) R * (at_ R * aq1 R 2 * xQ R) = -(iotaB2Y R * at_ R * aq1 R 2) * xQ R by simp [neg_mul, mul_assoc],
            sSingle_neg]
          abel
    _ = _ := by rw [hsq]; abel

/-! ### `succIotaRY` -/

/-- Image of `iotaRY` (`3 ⟶ 0`, deg `-1`). -/
def succIotaRY : SMat (withPin := withPin) R :=
  sSingle R .p0r (.r1a 0) (aiota1 R * aa R 0) +
  sSingle R .p0r (.r1a 1) (aiota1 R * aa R 1) +
  sSingle R .p0r (.r1a 2) (aiota1 R * aa R 2) +
  sSingle R .p0x (.r1a 0) (-(aiota00 R * aaR R 0) + aiotaRY R * aa R 0) +
  sSingle R .p0x (.r1a 1) (aiota00 R * aaR R 1 + aiotaRY R * aa R 1) +
  sSingle R .p0x (.r1a 2) (aiota00 R * aaR R 2 + aiotaRY R * aa R 2) +
  sSingle R .p0y (.r1a 0) (-(aiotaRX R * aa R 0)) +
  sSingle R .p0y (.r1a 1) (-(aiotaRX R * aa R 1)) +
  sSingle R .p0y (.r1a 2) (-(aiotaRX R * aa R 2)) +
  sSingle R .p0y (.r1b 0) (-(aiota01 R * abR R 0)) +
  sSingle R .p0r (.r1b 1) (aiota1 R * ab R 0) +
  sSingle R .p0x (.r1b 1) (aiotaRY R * ab R 0) +
  sSingle R .p0y (.r1b 1) (aiota01 R * abR R 1 - aiotaRX R * ab R 0) +
  sSingle R .p0r (.r1b 2) (aiota1 R * ab R 1) +
  sSingle R .p0x (.r1b 2) (aiotaRY R * ab R 1) +
  sSingle R .p0y (.r1b 2) (aiota01 R * abR R 2 - aiotaRX R * ab R 1) +
  sSingle R .p0r (.r1c 0) (aiota1 R * ac R 0) +
  sSingle R .p0r (.r1c 1) (aiota1 R * ac R 1) +
  sSingle R .p0r (.r1c 2) (aiota1 R * ac R 2) +
  sSingle R .p0r (.r1c 3) (aiota1 R * ac R 3) +
  sSingle R .p0x (.r1c 0) (-(aiota00 R * acR R 0) + aiotaRY R * ac R 0) +
  sSingle R .p0x (.r1c 1) (aiota00 R * acR R 1 + aiotaRY R * ac R 1) +
  sSingle R .p0x (.r1c 2) (aiota00 R * acR R 2 + aiotaRY R * ac R 2) +
  sSingle R .p0x (.r1c 3) (aiota00 R * acR R 3 + aiotaRY R * ac R 3) +
  sSingle R .p0y (.r1c 0) (-(aiotaRX R * ac R 0)) +
  sSingle R .p0y (.r1c 1) (-(aiotaRX R * ac R 1)) +
  sSingle R .p0y (.r1c 2) (-(aiotaRX R * ac R 2)) +
  sSingle R .p0y (.r1c 3) (-(aiotaRX R * ac R 3)) +
  sSingle R .p0r .r1q (aiota1 R * iotaW R) +
  sSingle R .p0x .r1q (aiotaRY R * iotaW R) +
  sSingle R .p0y .r1q (-(aiotaRX R * iotaW R))

lemma succIotaRY_mem : succIotaRY (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) (-1) := by
  have hi1 := (c0_iota1 (withPin := withPin) R).spec
  have hi00 := (c0_iota00 (withPin := withPin) R).spec
  have hi01 := (c0_iota01 (withPin := withPin) R).spec
  have hiRX := HasSpec.ofLabel (withPin := withPin) R .iotaRX rfl
  have hiRY := HasSpec.ofLabel (withPin := withPin) R .iotaRY rfl
  unfold succIotaRY
  repeat apply add_mem
  · exact sSingle_mem_of_spec R (hi1.mul (c0_aa R 0).spec) (by rfl)
  · exact sSingle_mem_of_spec R (hi1.mul (c0_aa R 1).spec) (by rfl)
  · exact sSingle_mem_of_spec R (hi1.mul (c0_aa R 2).spec) (by rfl)
  · exact sSingle_mem_of_spec R ((hi00.mul (HasSpec.ofLabel R (.abvR 0 0) rfl)).neg.add (hiRY.mul (c0_aa R 0).spec)) (by rfl)
  · exact sSingle_mem_of_spec R ((hi00.mul (HasSpec.ofLabel R (.abvR 0 1) rfl)).add (hiRY.mul (c0_aa R 1).spec)) (by rfl)
  · exact sSingle_mem_of_spec R ((hi00.mul (HasSpec.ofLabel R (.abvR 0 2) rfl)).add (hiRY.mul (c0_aa R 2).spec)) (by rfl)
  · exact sSingle_mem_of_spec R (hiRX.mul (c0_aa R 0).spec).neg (by rfl)
  · exact sSingle_mem_of_spec R (hiRX.mul (c0_aa R 1).spec).neg (by rfl)
  · exact sSingle_mem_of_spec R (hiRX.mul (c0_aa R 2).spec).neg (by rfl)
  · exact sSingle_mem_of_spec R (hi01.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)).neg (by rfl)
  · exact sSingle_mem_of_spec R (hi1.mul (c0_ab R 0).spec) (by rfl)
  · exact sSingle_mem_of_spec R (hiRY.mul (c0_ab R 0).spec) (by rfl)
  · exact sSingle_mem_of_spec R ((hi01.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)).sub (hiRX.mul (c0_ab R 0).spec)) (by rfl)
  · exact sSingle_mem_of_spec R (hi1.mul (c0_ab R 1).spec) (by rfl)
  · exact sSingle_mem_of_spec R (hiRY.mul (c0_ab R 1).spec) (by rfl)
  · exact sSingle_mem_of_spec R ((hi01.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)).sub (hiRX.mul (c0_ab R 1).spec)) (by rfl)
  · exact sSingle_mem_of_spec R (hi1.mul (c0_ac R 0).spec) (by rfl)
  · exact sSingle_mem_of_spec R (hi1.mul (c0_ac R 1).spec) (by rfl)
  · exact sSingle_mem_of_spec R (hi1.mul (c0_ac R 2).spec) (by rfl)
  · exact sSingle_mem_of_spec R (hi1.mul (c0_ac R 3).spec) (by rfl)
  · exact sSingle_mem_of_spec R ((hi00.mul (HasSpec.ofLabel R (.cR 0) rfl)).neg.add (hiRY.mul (c0_ac R 0).spec)) (by rfl)
  · exact sSingle_mem_of_spec R ((hi00.mul (HasSpec.ofLabel R (.cR 1) rfl)).add (hiRY.mul (c0_ac R 1).spec)) (by rfl)
  · exact sSingle_mem_of_spec R ((hi00.mul (HasSpec.ofLabel R (.cR 2) rfl)).add (hiRY.mul (c0_ac R 2).spec)) (by rfl)
  · exact sSingle_mem_of_spec R ((hi00.mul (HasSpec.ofLabel R (.cR 3) rfl)).add (hiRY.mul (c0_ac R 3).spec)) (by rfl)
  · exact sSingle_mem_of_spec R (hiRX.mul (c0_ac R 0).spec).neg (by rfl)
  · exact sSingle_mem_of_spec R (hiRX.mul (c0_ac R 1).spec).neg (by rfl)
  · exact sSingle_mem_of_spec R (hiRX.mul (c0_ac R 2).spec).neg (by rfl)
  · exact sSingle_mem_of_spec R (hiRX.mul (c0_ac R 3).spec).neg (by rfl)
  · exact sSingle_mem_of_spec R (hi1.mul (hs_iotaW R)) (by rfl)
  · exact sSingle_mem_of_spec R (hiRY.mul (hs_iotaW R)) (by rfl)
  · exact sSingle_mem_of_spec R (hiRX.mul (hs_iotaW R)).neg (by rfl)

lemma sD_succIotaRY :
    sD (withPin := withPin) R (succIotaRY R) = succIota00 R * succYR R - succYP R * succIota1 R := by
  have hi1 := (c0_iota1 (withPin := withPin) R)
  have hi00 := (c0_iota00 (withPin := withPin) R)
  have hi01 := (c0_iota01 (withPin := withPin) R)
  have hiRX := HasSpec.ofLabel (withPin := withPin) R .iotaRX rfl
  have hiRY := HasSpec.ofLabel (withPin := withPin) R .iotaRY rfl
  -- Compact scalar sD helpers for a/b/c columns
  have hs_r : ∀ (b : SuccIdx) {x : pathAlgebra R (P1V withPin)}, Closed0 R 1 4 x →
      b.deg = 0 → b.base = 4 →
      sD (withPin := withPin) R (sSingle R .p0r b x) =
        sSingle R .p0x b (yP R * x) + sSingle R .p0y b (-xP R * x) +
        (∑ l : SuccIdx, sSingle R .p0r l (x * p1SuccDelta R withPin b l)) := fun b x hx hd hb ↦ by
    rw [sD_sSingle R hx.spec rfl (by simp [hb]; rfl), sum_sSingle_deltaL, hx.closed, sSingle_zero]
    simp only [SuccIdx.deg, hd, sub_zero, zero_add, np_m1, neg_one_smul_sMat, neg_zero, add_zero,
      sub_neg_eq_add]
  have hs_0 : ∀ (a b : SuccIdx) {x : pathAlgebra R (P1V withPin)}, HasSpec R 0 4 (-1) x →
      a = .p0x ∨ a = .p0y → b.deg = 0 → b.base = 4 →
      sD (withPin := withPin) R (sSingle R a b x) =
        sSingle R a b (dP1 R x) +
        (∑ l : SuccIdx, sSingle R a l (x * p1SuccDelta R withPin b l)) := fun a b x hx ha hd hb ↦ by
    rcases ha with rfl | rfl <;> (
      rw [sD_sSingle R hx rfl (by simp [hb]; rfl), sum_sSingle_deltaL]
      simp only [SuccIdx.deg, hd, sub_zero, add_zero, np_0, np_m1, one_smul, neg_one_smul_sMat,
        zero_add, sub_neg_eq_add])
  have dax0 : dP1 (withPin := withPin) R (-(aiota00 R * aaR R 0) + aiotaRY R * aa R 0) =
      -(yP R * aiota1 R * aa R 0) := by
    rw [map_add, map_neg, dP1_mul_deg0 R hi00.spec hi00.closed, dP1_mul_right_closed R hiRY (c0_aa R 0).closed,
      dP1_pA, dP1_pA]; simp only [p1LabelBoundary, sub_mul, mul_assoc]; abel
  have dax1 : dP1 (withPin := withPin) R (aiota00 R * aaR R 1 + aiotaRY R * aa R 1) =
      aiota00 R * xR R * aa R 0 - yP R * aiota1 R * aa R 1 := by
    rw [map_add, dP1_mul_deg0 R hi00.spec hi00.closed, dP1_mul_right_closed R hiRY (c0_aa R 1).closed,
      dP1_pA, dP1_pA]; simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  have dax2 : dP1 (withPin := withPin) R (aiota00 R * aaR R 2 + aiotaRY R * aa R 2) =
      aiota00 R * xR R * aa R 1 - yP R * aiota1 R * aa R 2 := by
    rw [map_add, dP1_mul_deg0 R hi00.spec hi00.closed, dP1_mul_right_closed R hiRY (c0_aa R 2).closed,
      dP1_pA, dP1_pA]; simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  have day : ∀ k : Fin 3, dP1 (withPin := withPin) R (-(aiotaRX R * aa R k)) =
      -(aiota01 R * xR R * aa R k) + xP R * aiota1 R * aa R k := fun k ↦ by
    rw [map_neg, dP1_mul_right_closed R hiRX (c0_aa R k).closed, dP1_pA]
    simp only [p1LabelBoundary, sub_mul, mul_assoc]; abel
  have dby0 : dP1 (withPin := withPin) R (-(aiota01 R * abR R 0)) = -(aiota01 R * yR R * ab R 0) := by
    rw [map_neg, dP1_mul_deg0 R hi01.spec hi01.closed, dP1_pA]; simp only [p1LabelBoundary, mul_assoc]
  have dbx : ∀ k : Fin 3, dP1 (withPin := withPin) R (aiotaRY R * ab R k) =
      aiota00 R * yR R * ab R k - yP R * aiota1 R * ab R k := fun k ↦ by
    rw [dP1_mul_right_closed R hiRY (c0_ab R k).closed, dP1_pA]
    simp only [p1LabelBoundary, sub_mul, mul_assoc]
  have dby1 : dP1 (withPin := withPin) R (aiota01 R * abR R 1 - aiotaRX R * ab R 0) =
      -(aiota01 R * yR R * ab R 1) + xP R * aiota1 R * ab R 0 := by
    rw [map_sub, dP1_mul_deg0 R hi01.spec hi01.closed, dP1_mul_right_closed R hiRX (c0_ab R 0).closed,
      dP1_pA, dP1_pA]; simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  have dby2 : dP1 (withPin := withPin) R (aiota01 R * abR R 2 - aiotaRX R * ab R 1) =
      -(aiota01 R * yR R * ab R 2) + xP R * aiota1 R * ab R 1 := by
    rw [map_sub, dP1_mul_deg0 R hi01.spec hi01.closed, dP1_mul_right_closed R hiRX (c0_ab R 1).closed,
      dP1_pA, dP1_pA]; simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  have dcx0 : dP1 (withPin := withPin) R (-(aiota00 R * acR R 0) + aiotaRY R * ac R 0) =
      -(yP R * aiota1 R * ac R 0) := by
    rw [map_add, map_neg, dP1_mul_deg0 R hi00.spec hi00.closed, dP1_mul_right_closed R hiRY (c0_ac R 0).closed,
      dP1_pA, dP1_pA]; simp only [p1LabelBoundary, sub_mul, mul_assoc]; abel
  have dcx1 : dP1 (withPin := withPin) R (aiota00 R * acR R 1 + aiotaRY R * ac R 1) =
      aiota00 R * xR R * ac R 0 - yP R * aiota1 R * ac R 1 := by
    rw [map_add, dP1_mul_deg0 R hi00.spec hi00.closed, dP1_mul_right_closed R hiRY (c0_ac R 1).closed,
      dP1_pA, dP1_pA]; simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  have dcx2 : dP1 (withPin := withPin) R (aiota00 R * acR R 2 + aiotaRY R * ac R 2) =
      aiota00 R * xR R * ac R 1 - yP R * aiota1 R * ac R 2 := by
    rw [map_add, dP1_mul_deg0 R hi00.spec hi00.closed, dP1_mul_right_closed R hiRY (c0_ac R 2).closed,
      dP1_pA, dP1_pA]; simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  have dcx3 : dP1 (withPin := withPin) R (aiota00 R * acR R 3 + aiotaRY R * ac R 3) =
      aiota00 R * xR R * ac R 2 - yP R * aiota1 R * ac R 3 := by
    rw [map_add, dP1_mul_deg0 R hi00.spec hi00.closed, dP1_mul_right_closed R hiRY (c0_ac R 3).closed,
      dP1_pA, dP1_pA]; simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  have dcy : ∀ k : Fin 4, dP1 (withPin := withPin) R (-(aiotaRX R * ac R k)) =
      -(aiota01 R * xR R * ac R k) + xP R * aiota1 R * ac R k := fun k ↦ by
    rw [map_neg, dP1_mul_right_closed R hiRX (c0_ac R k).closed, dP1_pA]
    simp only [p1LabelBoundary, sub_mul, mul_assoc]; abel
  -- Three `r1q` scalar identities
  have hqr : -dP1 (withPin := withPin) R (aiota1 R * iotaW R) +
      (aiota1 R * aa R 0) * (at_ R * aq0 R 0 * yQ R) +
      (aiota1 R * aa R 1) * (at_ R * aq0 R 1 * yQ R) +
      (aiota1 R * aa R 2) * (at_ R * aq0 R 2 * yQ R) +
      (aiota1 R * ab R 0) * (at_ R * aq1 R 1 * xQ R) +
      (aiota1 R * ab R 1) * (at_ R * aq1 R 2 * xQ R) +
      (aiota1 R * ac R 0) * -(at_ R * aV R 0 * yQ R) +
      (aiota1 R * ac R 1) * -(at_ R * aV R 1 * yQ R) +
      (aiota1 R * ac R 2) * -(at_ R * aV R 2 * yQ R) +
      (aiota1 R * ac R 3) * -(at_ R * aV R 3 * yQ R) =
      -(aiota1 R * ab R 2 * at_ R * aq1 R 2) * yQ R := by
    rw [dP1_mul_deg0 R hi1.spec hi1.closed, dP1_iotaW]
    unfold dot3 dot4
    simp only [add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  have hqx : yP (withPin := withPin) R * (aiota1 R * iotaW R) +
      dP1 R (aiotaRY R * iotaW R) +
      (-(aiota00 R * aaR R 0) + aiotaRY R * aa R 0) * (at_ R * aq0 R 0 * yQ R) +
      (aiota00 R * aaR R 1 + aiotaRY R * aa R 1) * (at_ R * aq0 R 1 * yQ R) +
      (aiota00 R * aaR R 2 + aiotaRY R * aa R 2) * (at_ R * aq0 R 2 * yQ R) +
      (aiotaRY R * ab R 0) * (at_ R * aq1 R 1 * xQ R) +
      (aiotaRY R * ab R 1) * (at_ R * aq1 R 2 * xQ R) +
      (-(aiota00 R * acR R 0) + aiotaRY R * ac R 0) * -(at_ R * aV R 0 * yQ R) +
      (aiota00 R * acR R 1 + aiotaRY R * ac R 1) * -(at_ R * aV R 1 * yQ R) +
      (aiota00 R * acR R 2 + aiotaRY R * ac R 2) * -(at_ R * aV R 2 * yQ R) +
      (aiota00 R * acR R 3 + aiotaRY R * ac R 3) * -(at_ R * aV R 3 * yQ R) =
      -(aiota00 R * yR R * ab R 0 * at_ R * aq1R R 0) +
      -(aiota00 R * yR R * ab R 1 * at_ R * aq1R R 1) +
      iota00_r0q_x R * yQ R := by
    rw [dP1_mul_neg1 R hiRY, dP1_pA R .iotaRY rfl, dP1_iotaW]
    unfold iotaW iota00_r0q_x dot3 dot4
    simp only [p1LabelBoundary, add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  have hqy : -xP (withPin := withPin) R * (aiota1 R * iotaW R) +
      dP1 R (-(aiotaRX R * iotaW R)) +
      -(aiotaRX R * aa R 0) * (at_ R * aq0 R 0 * yQ R) +
      -(aiotaRX R * aa R 1) * (at_ R * aq0 R 1 * yQ R) +
      -(aiotaRX R * aa R 2) * (at_ R * aq0 R 2 * yQ R) +
      -(aiota01 R * abR R 0) * (at_ R * aq1 R 0 * xQ R) +
      (aiota01 R * abR R 1 - aiotaRX R * ab R 0) * (at_ R * aq1 R 1 * xQ R) +
      (aiota01 R * abR R 2 - aiotaRX R * ab R 1) * (at_ R * aq1 R 2 * xQ R) +
      -(aiotaRX R * ac R 0) * -(at_ R * aV R 0 * yQ R) +
      -(aiotaRX R * ac R 1) * -(at_ R * aV R 1 * yQ R) +
      -(aiotaRX R * ac R 2) * -(at_ R * aV R 2 * yQ R) +
      -(aiotaRX R * ac R 3) * -(at_ R * aV R 3 * yQ R) =
      -(iotaB2Y R * at_ R * aq1 R 2) * yQ R - iota1_r1q R := by
    rw [map_neg, dP1_mul_neg1 R hiRX, dP1_pA R .iotaRX rfl, dP1_iotaW]
    unfold iotaW iotaB2Y iota1_r1q dot3 dot4 tele3
    simp only [p1LabelBoundary, add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  have sqr := congrArg (sSingle (withPin := withPin) R .p0r .r1q) hqr
  have sqx := congrArg (sSingle (withPin := withPin) R .p0x .r1q) hqx
  have sqy := congrArg (sSingle (withPin := withPin) R .p0y .r1q) hqy
  simp only [sSingle_add, sSingle_sub, sSingle_neg] at sqr sqx sqy
  have hwr : HasSpec (withPin := withPin) R 1 7 (-1) (aiota1 R * iotaW R) := hi1.spec.mul (hs_iotaW R)
  have hwx : HasSpec (withPin := withPin) R 0 7 (-2) (aiotaRY R * iotaW R) := hiRY.mul (hs_iotaW R)
  have hwy : HasSpec (withPin := withPin) R 0 7 (-2) (-(aiotaRX R * iotaW R)) := (hiRX.mul (hs_iotaW R)).neg
  rw [succIota00_mul_succYR, succYP_mul_succIota1]
  unfold succIotaRY
  simp only [sD_add]
  rw [hs_r (.r1a 0) (hi1.mul (c0_aa R 0)) rfl rfl,
    hs_r (.r1a 1) (hi1.mul (c0_aa R 1)) rfl rfl,
    hs_r (.r1a 2) (hi1.mul (c0_aa R 2)) rfl rfl,
    hs_0 .p0x (.r1a 0) ((hi00.spec.mul (HasSpec.ofLabel R (.abvR 0 0) rfl)).neg.add (hiRY.mul (c0_aa R 0).spec)) (.inl rfl) rfl rfl,
    hs_0 .p0x (.r1a 1) ((hi00.spec.mul (HasSpec.ofLabel R (.abvR 0 1) rfl)).add (hiRY.mul (c0_aa R 1).spec)) (.inl rfl) rfl rfl,
    hs_0 .p0x (.r1a 2) ((hi00.spec.mul (HasSpec.ofLabel R (.abvR 0 2) rfl)).add (hiRY.mul (c0_aa R 2).spec)) (.inl rfl) rfl rfl,
    hs_0 .p0y (.r1a 0) (hiRX.mul (c0_aa R 0).spec).neg (.inr rfl) rfl rfl,
    hs_0 .p0y (.r1a 1) (hiRX.mul (c0_aa R 1).spec).neg (.inr rfl) rfl rfl,
    hs_0 .p0y (.r1a 2) (hiRX.mul (c0_aa R 2).spec).neg (.inr rfl) rfl rfl,
    hs_0 .p0y (.r1b 0) (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)).neg (.inr rfl) rfl rfl,
    hs_r (.r1b 1) (hi1.mul (c0_ab R 0)) rfl rfl,
    hs_0 .p0x (.r1b 1) (hiRY.mul (c0_ab R 0).spec) (.inl rfl) rfl rfl,
    hs_0 .p0y (.r1b 1) ((hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)).sub (hiRX.mul (c0_ab R 0).spec)) (.inr rfl) rfl rfl,
    hs_r (.r1b 2) (hi1.mul (c0_ab R 1)) rfl rfl,
    hs_0 .p0x (.r1b 2) (hiRY.mul (c0_ab R 1).spec) (.inl rfl) rfl rfl,
    hs_0 .p0y (.r1b 2) ((hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)).sub (hiRX.mul (c0_ab R 1).spec)) (.inr rfl) rfl rfl,
    hs_r (.r1c 0) (hi1.mul (c0_ac R 0)) rfl rfl,
    hs_r (.r1c 1) (hi1.mul (c0_ac R 1)) rfl rfl,
    hs_r (.r1c 2) (hi1.mul (c0_ac R 2)) rfl rfl,
    hs_r (.r1c 3) (hi1.mul (c0_ac R 3)) rfl rfl,
    hs_0 .p0x (.r1c 0) ((hi00.spec.mul (HasSpec.ofLabel R (.cR 0) rfl)).neg.add (hiRY.mul (c0_ac R 0).spec)) (.inl rfl) rfl rfl,
    hs_0 .p0x (.r1c 1) ((hi00.spec.mul (HasSpec.ofLabel R (.cR 1) rfl)).add (hiRY.mul (c0_ac R 1).spec)) (.inl rfl) rfl rfl,
    hs_0 .p0x (.r1c 2) ((hi00.spec.mul (HasSpec.ofLabel R (.cR 2) rfl)).add (hiRY.mul (c0_ac R 2).spec)) (.inl rfl) rfl rfl,
    hs_0 .p0x (.r1c 3) ((hi00.spec.mul (HasSpec.ofLabel R (.cR 3) rfl)).add (hiRY.mul (c0_ac R 3).spec)) (.inl rfl) rfl rfl,
    hs_0 .p0y (.r1c 0) (hiRX.mul (c0_ac R 0).spec).neg (.inr rfl) rfl rfl,
    hs_0 .p0y (.r1c 1) (hiRX.mul (c0_ac R 1).spec).neg (.inr rfl) rfl rfl,
    hs_0 .p0y (.r1c 2) (hiRX.mul (c0_ac R 2).spec).neg (.inr rfl) rfl rfl,
    hs_0 .p0y (.r1c 3) (hiRX.mul (c0_ac R 3).spec).neg (.inr rfl) rfl rfl,
    sD_sSingle R hwr, sD_sSingle R hwx, sD_sSingle R hwy]
  simp only [sum_sSingle_deltaL, sum_sSingle_deltaR,
    dax0, dax1, dax2, day, dby0, dbx, dby1, dby2, dcx0, dcx1, dcx2, dcx3, dcy,
    SuccIdx.deg, np_0, np_m1,
    show ((-1 : ℤ) - -1 + -1 = -1) from rfl, show ((-2 : ℤ) - -1 + 0 = -1) from rfl,
    one_smul, neg_one_smul_sMat, smul_zero, zero_add, sub_zero,
    sSingle_add, sSingle_sub, sSingle_neg]
  simp only [neg_mul, sSingle_neg] at sqr sqx sqy ⊢
  simp only [← mul_assoc] at sqr sqx sqy ⊢
  calc _ = sSingle R .p0x (.r1a 1) (aiota00 R * xR R * aa R 0) +
        sSingle R .p0x (.r1a 2) (aiota00 R * xR R * aa R 1) +
        sSingle R .p0x (.r1b 1) (aiota00 R * yR R * ab R 0) +
        sSingle R .p0x (.r1b 2) (aiota00 R * yR R * ab R 1) +
        sSingle R .p0x (.r1c 1) (aiota00 R * xR R * ac R 0) +
        sSingle R .p0x (.r1c 2) (aiota00 R * xR R * ac R 1) +
        sSingle R .p0x (.r1c 3) (aiota00 R * xR R * ac R 2) -
        sSingle R .p0y (.r1a 0) (aiota01 R * xR R * aa R 0) -
        sSingle R .p0y (.r1a 1) (aiota01 R * xR R * aa R 1) -
        sSingle R .p0y (.r1a 2) (aiota01 R * xR R * aa R 2) -
        sSingle R .p0y (.r1b 0) (aiota01 R * yR R * ab R 0) -
        sSingle R .p0y (.r1b 1) (aiota01 R * yR R * ab R 1) -
        sSingle R .p0y (.r1b 2) (aiota01 R * yR R * ab R 2) -
        sSingle R .p0y (.r1c 0) (aiota01 R * xR R * ac R 0) -
        sSingle R .p0y (.r1c 1) (aiota01 R * xR R * ac R 1) -
        sSingle R .p0y (.r1c 2) (aiota01 R * xR R * ac R 2) -
        sSingle R .p0y (.r1c 3) (aiota01 R * xR R * ac R 3) +
        (-sSingle R .p0r .r1q (dP1 R (aiota1 R * iotaW R)) +
         sSingle R .p0r .r1q (aiota1 R * aa R 0 * at_ R * aq0 R 0 * yQ R) +
         sSingle R .p0r .r1q (aiota1 R * aa R 1 * at_ R * aq0 R 1 * yQ R) +
         sSingle R .p0r .r1q (aiota1 R * aa R 2 * at_ R * aq0 R 2 * yQ R) +
         sSingle R .p0r .r1q (aiota1 R * ab R 0 * at_ R * aq1 R 1 * xQ R) +
         sSingle R .p0r .r1q (aiota1 R * ab R 1 * at_ R * aq1 R 2 * xQ R) +
         sSingle R .p0r .r1q (aiota1 R * ac R 0 * -(at_ R * aV R 0 * yQ R)) +
         sSingle R .p0r .r1q (aiota1 R * ac R 1 * -(at_ R * aV R 1 * yQ R)) +
         sSingle R .p0r .r1q (aiota1 R * ac R 2 * -(at_ R * aV R 2 * yQ R)) +
         sSingle R .p0r .r1q (aiota1 R * ac R 3 * -(at_ R * aV R 3 * yQ R))) +
        (sSingle R .p0x .r1q (yP R * aiota1 R * iotaW R) +
         sSingle R .p0x .r1q (dP1 R (aiotaRY R * iotaW R)) +
         sSingle R .p0x .r1q ((-(aiota00 R * aaR R 0) + aiotaRY R * aa R 0) * at_ R * aq0 R 0 * yQ R) +
         sSingle R .p0x .r1q ((aiota00 R * aaR R 1 + aiotaRY R * aa R 1) * at_ R * aq0 R 1 * yQ R) +
         sSingle R .p0x .r1q ((aiota00 R * aaR R 2 + aiotaRY R * aa R 2) * at_ R * aq0 R 2 * yQ R) +
         sSingle R .p0x .r1q (aiotaRY R * ab R 0 * at_ R * aq1 R 1 * xQ R) +
         sSingle R .p0x .r1q (aiotaRY R * ab R 1 * at_ R * aq1 R 2 * xQ R) +
         sSingle R .p0x .r1q ((-(aiota00 R * acR R 0) + aiotaRY R * ac R 0) * -(at_ R * aV R 0 * yQ R)) +
         sSingle R .p0x .r1q ((aiota00 R * acR R 1 + aiotaRY R * ac R 1) * -(at_ R * aV R 1 * yQ R)) +
         sSingle R .p0x .r1q ((aiota00 R * acR R 2 + aiotaRY R * ac R 2) * -(at_ R * aV R 2 * yQ R)) +
         sSingle R .p0x .r1q ((aiota00 R * acR R 3 + aiotaRY R * ac R 3) * -(at_ R * aV R 3 * yQ R))) +
        (-sSingle R .p0y .r1q (xP R * aiota1 R * iotaW R) +
         sSingle R .p0y .r1q (dP1 R (-(aiotaRX R * iotaW R))) +
         -sSingle R .p0y .r1q (aiotaRX R * aa R 0 * at_ R * aq0 R 0 * yQ R) +
         -sSingle R .p0y .r1q (aiotaRX R * aa R 1 * at_ R * aq0 R 1 * yQ R) +
         -sSingle R .p0y .r1q (aiotaRX R * aa R 2 * at_ R * aq0 R 2 * yQ R) +
         -sSingle R .p0y .r1q (aiota01 R * abR R 0 * at_ R * aq1 R 0 * xQ R) +
         sSingle R .p0y .r1q ((aiota01 R * abR R 1 - aiotaRX R * ab R 0) * at_ R * aq1 R 1 * xQ R) +
         sSingle R .p0y .r1q ((aiota01 R * abR R 2 - aiotaRX R * ab R 1) * at_ R * aq1 R 2 * xQ R) +
         -sSingle R .p0y .r1q (aiotaRX R * ac R 0 * -(at_ R * aV R 0 * yQ R)) +
         -sSingle R .p0y .r1q (aiotaRX R * ac R 1 * -(at_ R * aV R 1 * yQ R)) +
         -sSingle R .p0y .r1q (aiotaRX R * ac R 2 * -(at_ R * aV R 2 * yQ R)) +
         -sSingle R .p0y .r1q (aiotaRX R * ac R 3 * -(at_ R * aV R 3 * yQ R))) := by abel
    _ = _ := by rw [sqr, sqx, sqy]; abel

end IotaHomotopies

/-! ## Section 3: `succRel5` and `succRel5S` -/

section Rel5

variable (R : Type) [CommRing R] {withPin : Bool}

lemma succIota1_mul_succC_t (k : Fin 4) :
    succIota1 (withPin := withPin) R * succC R k * succT R =
      sSingle R .p1 .h (aiota01 R * xR R * ac R k * at_ R) := by
  rw [mul_assoc, succC_mul_succT]
  fin_cases k <;> (
    unfold succIota1
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, add_mul, sSingle_mul, reduceCtorEq,
      ↓reduceIte, SuccIdx.r1c.injEq, Fin.isValue, Fin.reduceEq, add_zero, zero_add]
    simp only [SuccIdx.base, mul_assoc, eP1_mul_left R (c0_t R).spec 4])

/-- Image of `rel5 k` (`k : Fin 4`, `5 ⟶ 1`, deg `-1`). -/
def succRel5 (k : Fin 4) : SMat (withPin := withPin) R :=
  sSingle R .p1 .h (xP R * ar5 R k + aiotaRX R * ac R k * at_ R)

lemma succRel5_mem (k : Fin 4) :
    succRel5 (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) (-1) :=
  sSingle_mem_of_spec R
    (((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel5 k) rfl)).add
      (((HasSpec.ofLabel R .iotaRX rfl).mul (c0_ac R k).spec).mul (c0_t R).spec))
    (by rfl)

/-- Target boundary of `rel5 k` evaluated in `SMat R` using `sPa0/1`. -/
abbrev sRel5Boundary : Fin 4 → SMat (withPin := withPin) R
  | 0 => succIota1 R * succC R 0 * succT R
  | 1 => succIota1 R * succC R 1 * succT R - sPa0 R * succG R
  | 2 => succIota1 R * succC R 2 * succT R
  | 3 => succIota1 R * succC R 3 * succT R - sPa1 R * succG R

lemma sD_succRel5 (k : Fin 4) :
    sD (withPin := withPin) R (succRel5 R k) = sRel5Boundary R k := by
  have hs : HasSpec (withPin := withPin) R 0 5 (-1) (xP R * ar5 R k + aiotaRX R * ac R k * at_ R) :=
    ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel5 k) rfl)).add
      (((HasSpec.ofLabel R .iotaRX rfl).mul (c0_ac R k).spec).mul (c0_t R).spec)
  have hd : dP1 (withPin := withPin) R (xP R * ar5 R k + aiotaRX R * ac R k * at_ R) =
      xP R * p1LabelBoundary R (.rel5 k) + (aiota01 R * xR R - xP R * aiota1 R) * ac R k * at_ R := by
    rw [map_add, dP1_mul_deg0 R (c0_xP R).spec (c0_xP R).closed, dP1_pA R (.rel5 k) rfl,
      dP1_mul_right_closed R ((HasSpec.ofLabel R .iotaRX rfl).mul (c0_ac R k).spec) (c0_t R).closed,
      dP1_mul_right_closed R (HasSpec.ofLabel R .iotaRX rfl) (c0_ac R k).closed, dP1_pA R .iotaRX rfl]
    rfl
  rw [succRel5, sD_sSingle R hs, sum_sSingle_deltaL, sum_sSingle_deltaR, hd]
  simp only [SuccIdx.deg, np_0, one_smul, smul_zero, zero_add, sub_zero]
  fin_cases k
  · simp only [sRel5Boundary, Fin.zero_eta, Fin.isValue, succIota1_mul_succC_t, p1LabelBoundary]
    congr 1; simp only [sub_mul, mul_assoc]; abel
  · simp only [sRel5Boundary, Fin.mk_one, Fin.isValue, succIota1_mul_succC_t, p1LabelBoundary,
      sPa0, succG]
    rw [sMul_sSingle R ((c0_xP R).mul (c0_pa0 R)).spec, ite_eq_left rfl, ← sSingle_sub]
    congr 1; simp only [sub_mul, mul_sub, mul_assoc]; abel
  · simp only [sRel5Boundary, Fin.reduceFinMk, Fin.isValue, succIota1_mul_succC_t, p1LabelBoundary]
    congr 1; simp only [sub_mul, mul_assoc]; abel
  · simp only [sRel5Boundary, Fin.reduceFinMk, Fin.isValue, succIota1_mul_succC_t, p1LabelBoundary,
      sPa1, succG]
    rw [sMul_sSingle R ((c0_xP R).mul (c0_pa1 R)).spec, ite_eq_left rfl, ← sSingle_sub]
    congr 1; simp only [sub_mul, mul_sub, mul_assoc]; abel

lemma succIotaRX_mul_succC_t : ∀ k : Fin 4,
    succIotaRX (withPin := withPin) R * succC R k * succT R =
      match k with
      | 3 => sSingle R .p0x .h (-(aiota01 R * acR R 4) * at_ R)
      | _ => 0 := by
  have hc3 := ((c0_iota01 (withPin := withPin) R).spec.mul (HasSpec.ofLabel R (.cR 4) rfl)).neg
  intro k; rw [mul_assoc, succC_mul_succT]
  fin_cases k <;> (
    unfold succIotaRX
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, add_mul, sSingle_mul, reduceCtorEq,
      ↓reduceIte, SuccIdx.r1c.injEq, Fin.isValue, Fin.reduceEq, mul_eP1_right R hc3 4,
      add_zero, zero_add])

lemma succIotaR0_mul_succC_t (k : Fin 4) :
    succIotaR0 (withPin := withPin) R * succC R k * succT R =
      match k with
      | 0 => sSingle R .p0x .h ((aiota01 R * acR R 0 + aiotaR0 R * ac R 0) * at_ R)
      | 1 => sSingle R .p0x .h ((-(aiota01 R * acR R 1) + aiotaR0 R * ac R 1) * at_ R)
      | 2 => sSingle R .p0x .h ((-(aiota01 R * acR R 2) + aiotaR0 R * ac R 2) * at_ R)
      | 3 => sSingle R .p0x .h ((-(aiota01 R * acR R 3) - aiota00 R * acR R 4 + aiotaR0 R * ac R 3) * at_ R) := by
  have hi00 := (c0_iota00 (withPin := withPin) R).spec
  have hi01 := (c0_iota01 (withPin := withPin) R).spec
  have hiR0 := HasSpec.ofLabel (withPin := withPin) R .iotaR0 rfl
  rw [mul_assoc, succC_mul_succT]
  fin_cases k
  · have h := (hi01.mul (HasSpec.ofLabel R (.cR 0) rfl)).add (hiR0.mul (c0_ac R 0).spec)
    unfold succIotaR0
    simp only [Fin.zero_eta, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1c.injEq,
      Fin.isValue, Fin.reduceEq, mul_eP1_right R h 4, add_zero, zero_add]
  · have h := (hi01.mul (HasSpec.ofLabel R (.cR 1) rfl)).neg.add (hiR0.mul (c0_ac R 1).spec)
    unfold succIotaR0
    simp only [Fin.mk_one, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1c.injEq,
      Fin.isValue, Fin.reduceEq, mul_eP1_right R h 4, add_zero, zero_add]
  · have h := (hi01.mul (HasSpec.ofLabel R (.cR 2) rfl)).neg.add (hiR0.mul (c0_ac R 2).spec)
    unfold succIotaR0
    simp only [Fin.reduceFinMk, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1c.injEq,
      Fin.isValue, Fin.reduceEq, mul_eP1_right R h 4, add_zero, zero_add]
  · have h := ((hi01.mul (HasSpec.ofLabel R (.cR 3) rfl)).neg.sub (hi00.mul (HasSpec.ofLabel R (.cR 4) rfl))).add (hiR0.mul (c0_ac R 3).spec)
    unfold succIotaR0
    simp only [Fin.reduceFinMk, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1c.injEq,
      Fin.isValue, Fin.reduceEq, mul_eP1_right R h 4, add_zero, zero_add]

lemma succIotaRY_mul_succC_t (k : Fin 4) :
    succIotaRY (withPin := withPin) R * succC R k * succT R =
      match k with
      | 0 => sSingle R .p0r .h (aiota1 R * ac R 0 * at_ R) +
             sSingle R .p0x .h ((-(aiota00 R * acR R 0) + aiotaRY R * ac R 0) * at_ R) +
             sSingle R .p0y .h (-(aiotaRX R * ac R 0) * at_ R)
      | 1 => sSingle R .p0r .h (aiota1 R * ac R 1 * at_ R) +
             sSingle R .p0x .h ((aiota00 R * acR R 1 + aiotaRY R * ac R 1) * at_ R) +
             sSingle R .p0y .h (-(aiotaRX R * ac R 1) * at_ R)
      | 2 => sSingle R .p0r .h (aiota1 R * ac R 2 * at_ R) +
             sSingle R .p0x .h ((aiota00 R * acR R 2 + aiotaRY R * ac R 2) * at_ R) +
             sSingle R .p0y .h (-(aiotaRX R * ac R 2) * at_ R)
      | 3 => sSingle R .p0r .h (aiota1 R * ac R 3 * at_ R) +
             sSingle R .p0x .h ((aiota00 R * acR R 3 + aiotaRY R * ac R 3) * at_ R) +
             sSingle R .p0y .h (-(aiotaRX R * ac R 3) * at_ R) := by
  have hi1 := (c0_iota1 (withPin := withPin) R).spec
  have hi00 := (c0_iota00 (withPin := withPin) R).spec
  have hiRX := HasSpec.ofLabel (withPin := withPin) R .iotaRX rfl
  have hiRY := HasSpec.ofLabel (withPin := withPin) R .iotaRY rfl
  rw [mul_assoc, succC_mul_succT]
  fin_cases k
  · have h1 := hi1.mul (c0_ac R 0).spec
    have h2 := (hi00.mul (HasSpec.ofLabel R (.cR 0) rfl)).neg.add (hiRY.mul (c0_ac R 0).spec)
    have h3 := (hiRX.mul (c0_ac R 0).spec).neg
    unfold succIotaRY
    simp only [Fin.zero_eta, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1c.injEq,
      Fin.isValue, Fin.reduceEq, mul_eP1_right R h1 4, mul_eP1_right R h2 4, mul_eP1_right R h3 4,
      add_zero, zero_add]
  · have h1 := hi1.mul (c0_ac R 1).spec
    have h2 := (hi00.mul (HasSpec.ofLabel R (.cR 1) rfl)).add (hiRY.mul (c0_ac R 1).spec)
    have h3 := (hiRX.mul (c0_ac R 1).spec).neg
    unfold succIotaRY
    simp only [Fin.mk_one, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1c.injEq,
      Fin.isValue, Fin.reduceEq, mul_eP1_right R h1 4, mul_eP1_right R h2 4, mul_eP1_right R h3 4,
      add_zero, zero_add]
  · have h1 := hi1.mul (c0_ac R 2).spec
    have h2 := (hi00.mul (HasSpec.ofLabel R (.cR 2) rfl)).add (hiRY.mul (c0_ac R 2).spec)
    have h3 := (hiRX.mul (c0_ac R 2).spec).neg
    unfold succIotaRY
    simp only [Fin.reduceFinMk, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1c.injEq,
      Fin.isValue, Fin.reduceEq, mul_eP1_right R h1 4, mul_eP1_right R h2 4, mul_eP1_right R h3 4,
      add_zero, zero_add]
  · have h1 := hi1.mul (c0_ac R 3).spec
    have h2 := (hi00.mul (HasSpec.ofLabel R (.cR 3) rfl)).add (hiRY.mul (c0_ac R 3).spec)
    have h3 := (hiRX.mul (c0_ac R 3).spec).neg
    unfold succIotaRY
    simp only [Fin.reduceFinMk, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1c.injEq,
      Fin.isValue, Fin.reduceEq, mul_eP1_right R h1 4, mul_eP1_right R h2 4, mul_eP1_right R h3 4,
      add_zero, zero_add]

/-- Image of `rel5S k` (`k : Fin 6`, `5 ⟶ 0`, deg `-2`). -/
def succRel5S : Fin 6 → SMat (withPin := withPin) R
  | 0 => sSingle R .p0r .h (-ar5 R 0) + sSingle R .p0x .h (pA R (.rel5S 0) rfl)
  | 1 => sSingle R .p0r .h (-ar5 R 1) + sSingle R .p0x .h (pA R (.rel5S 1) rfl)
  | 2 => sSingle R .p0x .h (pA R (.rel5S 2) rfl)
  | 3 => sSingle R .p0x .h (pA R (.rel5S 3) rfl)
  | 4 => sSingle R .p0r .h (ar5 R 2) + sSingle R .p0x .h (pA R (.rel5S 4) rfl)
  | 5 => sSingle R .p0r .h (ar5 R 3) + sSingle R .p0x .h (pA R (.rel5S 5) rfl)

lemma succRel5S_mem (k : Fin 6) :
    succRel5S (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) (-2) := by
  fin_cases k
  · exact add_mem (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel5 0) rfl).neg (by rfl))
      (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel5S 0) rfl) (by rfl))
  · exact add_mem (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel5 1) rfl).neg (by rfl))
      (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel5S 1) rfl) (by rfl))
  · exact sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel5S 2) rfl) (by rfl)
  · exact sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel5S 3) rfl) (by rfl)
  · exact add_mem (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel5 2) rfl) (by rfl))
      (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel5S 4) rfl) (by rfl))
  · exact add_mem (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel5 3) rfl) (by rfl))
      (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel5S 5) rfl) (by rfl))

/-- Target boundary of `rel5S k` evaluated in `SMat R` with `c'R = 0` and `sSpa0..2`. -/
abbrev sRel5SBoundary : Fin 6 → SMat (withPin := withPin) R
  | 0 => succYP R * succRel5 R 0 - (-(succIotaRY R * succC R 0 * succT R))
  | 1 => succYP R * succRel5 R 1 -
      (-(succIotaRY R * succC R 1 * succT R) + succIotaR0 R * succC R 0 * succT R - sSpa0 R * succG R)
  | 2 => succXP R * succRel5 R 2 -
      (-(succIotaRX R * succC R 2 * succT R) - succIotaR0 R * succC R 3 * succT R)
  | 3 => succXP R * succRel5 R 3 -
      (-(succIotaRX R * succC R 3 * succT R) - sSpa2 R * succG R)
  | 4 => succXP R * succRel5 R 0 - succYP R * succRel5 R 2 -
      (-(succIotaRX R * succC R 0 * succT R) + succIotaRY R * succC R 2 * succT R -
        succIotaR0 R * succC R 1 * succT R)
  | 5 => succXP R * succRel5 R 1 - succYP R * succRel5 R 3 -
      (-(succIotaRX R * succC R 1 * succT R) + succIotaRY R * succC R 3 * succT R -
        succIotaR0 R * succC R 2 * succT R - sSpa1 R * succG R)

lemma sD_succRel5S (k : Fin 6) :
    sD (withPin := withPin) R (succRel5S R k) = sRel5SBoundary R k := by
  have hr5 : ∀ j : Fin 4, HasSpec (withPin := withPin) R 0 5 (-1)
      (xP R * ar5 R j + aiotaRX R * ac R j * at_ R) := fun j ↦
    ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel5 j) rfl)).add
      (((HasSpec.ofLabel R .iotaRX rfl).mul (c0_ac R j).spec).mul (c0_t R).spec)
  have hxp : ∀ j : Fin 4, succXP (withPin := withPin) R * succRel5 R j =
      sSingle R .p0x .h (xP R * ar5 R j + aiotaRX R * ac R j * at_ R) := fun j ↦
    succXP_mul_p1 R (hr5 j)
  have hyp : ∀ j : Fin 4, succYP (withPin := withPin) R * succRel5 R j =
      sSingle R .p0y .h (xP R * ar5 R j + aiotaRX R * ac R j * at_ R) := fun j ↦
    succYP_mul_p1 R (hr5 j)
  have hspa0 : sSpa0 (withPin := withPin) R * succG R =
      sSingle R .p0x .h (spa0 R * ag R) + sSingle R .p0r .h (-pa0 R * ag R) := by
    unfold sSpa0 succG; rw [add_mul, sMul_sSingle R (hs_spa0 R), sMul_sSingle R (c0_pa0 R).spec.neg]
    simp only [↓reduceIte]
  have hspa1 : sSpa1 (withPin := withPin) R * succG R =
      sSingle R .p0x .h (spa1 R * ag R) + sSingle R .p0r .h (pa1 R * ag R) := by
    unfold sSpa1 succG; rw [add_mul, sMul_sSingle R (hs_spa1 R), sMul_sSingle R (c0_pa1 R).spec]
    simp only [↓reduceIte]
  have hspa2 : sSpa2 (withPin := withPin) R * succG R =
      sSingle R .p0x .h (spa2 R * ag R) := by
    unfold sSpa2 succG; rw [sMul_sSingle R (hs_spa2 R)]; simp only [↓reduceIte]
  fin_cases k
  · simp only [succRel5S, sRel5SBoundary, Fin.zero_eta, Fin.isValue, sD_add, hyp, succIotaRY_mul_succC_t]
    rw [sD_sSingle R (HasSpec.ofLabel R (.rel5 0) rfl).neg, sD_sSingle R (HasSpec.ofLabel R (.rel5S 0) rfl),
      sum_sSingle_deltaL, sum_sSingle_deltaR, sum_sSingle_deltaL, sum_sSingle_deltaR,
      map_neg, dP1_pA R (.rel5 0) rfl, dP1_pA R (.rel5S 0) rfl]
    simp only [SuccIdx.deg, np_0, np_m1, one_smul, neg_one_smul_sMat, smul_zero, zero_add, sub_zero,
      p1LabelBoundary, add_mul, sub_mul, neg_mul, mul_neg, neg_neg, sSingle_add, sSingle_sub, sSingle_neg]
    abel
  · simp only [succRel5S, sRel5SBoundary, Fin.mk_one, Fin.isValue, sD_add, hyp,
      succIotaRY_mul_succC_t, succIotaR0_mul_succC_t, hspa0]
    rw [sD_sSingle R (HasSpec.ofLabel R (.rel5 1) rfl).neg, sD_sSingle R (HasSpec.ofLabel R (.rel5S 1) rfl),
      sum_sSingle_deltaL, sum_sSingle_deltaR, sum_sSingle_deltaL, sum_sSingle_deltaR,
      map_neg, dP1_pA R (.rel5 1) rfl, dP1_pA R (.rel5S 1) rfl]
    simp only [SuccIdx.deg, np_0, np_m1, one_smul, neg_one_smul_sMat, smul_zero, zero_add, sub_zero,
      p1LabelBoundary, add_mul, sub_mul, neg_mul, mul_neg, neg_neg, sSingle_add, sSingle_sub, sSingle_neg]
    abel
  · simp only [succRel5S, sRel5SBoundary, Fin.reduceFinMk, Fin.isValue, hxp,
      succIotaRX_mul_succC_t, succIotaR0_mul_succC_t]
    rw [sD_sSingle R (HasSpec.ofLabel R (.rel5S 2) rfl),
      sum_sSingle_deltaL, sum_sSingle_deltaR, dP1_pA R (.rel5S 2) rfl]
    simp only [SuccIdx.deg, np_0, one_smul, smul_zero, zero_add, sub_zero,
      p1LabelBoundary, add_mul, sub_mul, neg_mul, mul_neg, neg_neg, sSingle_add, sSingle_sub, sSingle_neg]
    abel
  · simp only [succRel5S, sRel5SBoundary, Fin.reduceFinMk, Fin.isValue, hxp,
      succIotaRX_mul_succC_t, hspa2]
    rw [sD_sSingle R (HasSpec.ofLabel R (.rel5S 3) rfl),
      sum_sSingle_deltaL, sum_sSingle_deltaR, dP1_pA R (.rel5S 3) rfl]
    simp only [SuccIdx.deg, np_0, one_smul, smul_zero, zero_add, sub_zero,
      p1LabelBoundary, add_mul, sub_mul, neg_mul, mul_neg, neg_neg, sSingle_add, sSingle_sub, sSingle_neg]
    abel
  · simp only [succRel5S, sRel5SBoundary, Fin.reduceFinMk, Fin.isValue, sD_add, hxp, hyp,
      succIotaRX_mul_succC_t, succIotaRY_mul_succC_t, succIotaR0_mul_succC_t]
    rw [sD_sSingle R (HasSpec.ofLabel R (.rel5 2) rfl), sD_sSingle R (HasSpec.ofLabel R (.rel5S 4) rfl),
      sum_sSingle_deltaL, sum_sSingle_deltaR, sum_sSingle_deltaL, sum_sSingle_deltaR,
      dP1_pA R (.rel5 2) rfl, dP1_pA R (.rel5S 4) rfl]
    simp only [SuccIdx.deg, np_0, np_m1, one_smul, neg_one_smul_sMat, smul_zero, zero_add, sub_zero,
      p1LabelBoundary, add_mul, sub_mul, neg_mul, mul_neg, neg_neg, sSingle_add, sSingle_sub, sSingle_neg]
    abel
  · simp only [succRel5S, sRel5SBoundary, Fin.reduceFinMk, Fin.isValue, sD_add, hxp, hyp,
      succIotaRX_mul_succC_t, succIotaRY_mul_succC_t, succIotaR0_mul_succC_t, hspa1]
    rw [sD_sSingle R (HasSpec.ofLabel R (.rel5 3) rfl), sD_sSingle R (HasSpec.ofLabel R (.rel5S 5) rfl),
      sum_sSingle_deltaL, sum_sSingle_deltaR, sum_sSingle_deltaL, sum_sSingle_deltaR,
      dP1_pA R (.rel5 3) rfl, dP1_pA R (.rel5S 5) rfl]
    simp only [SuccIdx.deg, np_0, np_m1, one_smul, neg_one_smul_sMat, smul_zero, zero_add, sub_zero,
      p1LabelBoundary, add_mul, sub_mul, neg_mul, mul_neg, neg_neg, sSingle_add, sSingle_sub, sSingle_neg]
    abel

end Rel5

/-! ## Section 4: `succRel7_1`, `succRel7_0`, and `succRel7S` -/

section Rel7

variable (R : Type) [CommRing R] {withPin : Bool}

/-- Scalar entry of `succRel7_1` (`7 ⟶ 0`, deg `-1`). -/
def r7_1Ent : pathAlgebra R (P1V withPin) :=
  yP R * ar7_1 R * xQ R -
  aiota00 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R) -
  aiotaR0 R * dot3 R (ab R) (at_ R) (aq0 R) * yQ R +
  aiotaRY R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R

lemma hs_r7_1Ent : HasSpec (withPin := withPin) R 0 7 (-1) (r7_1Ent R) := by
  have hd := (c0_dot3_bq0 (withPin := withPin) R).spec
  unfold r7_1Ent
  refine (((((c0_yP R).spec.mul (HasSpec.ofLabel R .rel7_1 rfl)).mul (c0_xQ R).spec).sub
    ((c0_iota00 R).spec.mul (hs_tele3_bq0 R))).sub
    (((HasSpec.ofLabel R .iotaR0 rfl).mul hd).mul (c0_yQ R).spec)).add
    (((HasSpec.ofLabel R .iotaRY rfl).mul hd).mul (c0_xQ R).spec)

lemma dP1_r7_1Ent :
    dP1 (withPin := withPin) R (r7_1Ent R) =
      aiota01 R * yR R * dot3 R (ab R) (at_ R) (aq0 R) * yQ R +
      (yP R * pb0 R * ag R * aq1 R 0 - yP R * aN R * ag R * aq1 R 1 + yP R * pb1 R * ag R * aq1 R 2) * xQ R := by
  unfold r7_1Ent
  simp only [map_add, map_sub]
  rw [dP1_mul_right_closed R ((c0_yP R).spec.mul (HasSpec.ofLabel R .rel7_1 rfl)) (c0_xQ R).closed,
    dP1_mul_deg0 R (c0_yP R).spec (c0_yP R).closed, dP1_pA R .rel7_1 rfl,
    dP1_mul_deg0 R (c0_iota00 R).spec (c0_iota00 R).closed, dP1_tele3_bq0,
    dP1_c_dot3_bq0_q R (HasSpec.ofLabel R .iotaR0 rfl) (c0_yQ R), dP1_pA R .iotaR0 rfl,
    dP1_c_dot3_bq0_q R (HasSpec.ofLabel R .iotaRY rfl) (c0_xQ R), dP1_pA R .iotaRY rfl]
  simp only [p1LabelBoundary, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]
  abel

/-- Image of `rel7_1` (`6 ⟶ 1`, deg `-1`). -/
def succRel7_1 : SMat (withPin := withPin) R := sSingle R .p1 .q0 (r7_1Ent R)

lemma succRel7_1_mem : succRel7_1 (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) (-1) :=
  sSingle_mem_of_spec R (hs_r7_1Ent R) (by rfl)

lemma succIota1_mul_sDot3 :
    succIota1 (withPin := withPin) R * sDot3 R (succB R) (succT R) (succQ0 R) =
      sSingle R .p1 .q0 (aiota01 R * yR R * dot3 R (ab R) (at_ R) (aq0 R) * yQ R) := by
  have hy := (c0_iota01 (withPin := withPin) R).mul (c0_yR R)
  have hk : ∀ k : Fin 3, succIota1 (withPin := withPin) R *
      sSingle R (.r1b k) .q0 (at_ R * (aq0 R k * yQ R)) =
      sSingle R .p1 .q0 (aiota01 R * yR R * ab R k * at_ R * aq0 R k * yQ R) := fun k ↦ by
    fin_cases k <;> (
      unfold succIota1
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, add_mul, sSingle_mul, reduceCtorEq,
        ↓reduceIte, SuccIdx.r1b.injEq, Fin.isValue, Fin.reduceEq,
        mul_eP1_right R (hy.mul (c0_ab R _)).spec 4, add_zero, zero_add]
      simp only [mul_assoc])
  rw [sDot3_succB_eq, mul_add, mul_add, hk 0, hk 1, hk 2]
  unfold dot3
  simp only [add_mul, mul_add, mul_assoc, sSingle_add]

lemma sD_succRel7_1 :
    sD (withPin := withPin) R (succRel7_1 R) =
      succIota1 R * sDot3 R (succB R) (succT R) (succQ0 R) +
        (sPb0 R * succG R * succQ1 R 0 - succN R * succG R * succQ1 R 1 +
          sPb1 R * succG R * succQ1 R 2) := by
  rw [succIota1_mul_sDot3, succRel7_1, sD_sSingle R (hs_r7_1Ent R),
    sum_sSingle_deltaL, sum_sSingle_deltaR, dP1_r7_1Ent]
  simp only [SuccIdx.deg, np_0, one_smul, smul_zero, zero_add, sub_zero]
  unfold sPb0 succN sPb1 succG succQ1
  rw [sMul_sSingle R ((c0_yP R).mul (c0_pb0 R)).spec,
    sMul_sSingle R ((c0_yP R).mul (c0_aN R)).spec,
    sMul_sSingle R ((c0_yP R).mul (c0_pb1 R)).spec]
  simp only [↓reduceIte]
  rw [sMul_sSingle R (((c0_yP R).mul (c0_pb0 R)).mul (c0_g R)).spec,
    sMul_sSingle R (((c0_yP R).mul (c0_aN R)).mul (c0_g R)).spec,
    sMul_sSingle R (((c0_yP R).mul (c0_pb1 R)).mul (c0_g R)).spec]
  simp only [↓reduceIte, add_mul, sub_mul, mul_assoc, sSingle_add, sSingle_sub]

/-- Scalar entries of `succRel7_0`. -/
def r7_0R : pathAlgebra R (P1V withPin) :=
  aiota1 R * ab R 0 * at_ R * aq0 R 0 * yQ R +
  aiota1 R * ab R 1 * at_ R * aq0 R 1 * yQ R +
  pb0 R * ag R * aq1 R 1 * xQ R

def r7_0X : pathAlgebra R (P1V withPin) :=
  aiotaRY R * ab R 0 * at_ R * aq0 R 0 * yQ R +
  aiotaRY R * ab R 1 * at_ R * aq0 R 1 * yQ R

def r7_0Y : pathAlgebra R (P1V withPin) :=
  ar7_0 R * xQ R -
  aiota01 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R) -
  aiotaR0 R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R -
  aiotaRX R * ab R 0 * at_ R * aq0 R 0 * yQ R -
  aiotaRX R * ab R 1 * at_ R * aq0 R 1 * yQ R -
  aiota01 R * abR R 3 * at_ R * aq0 R 2 * yQ R

lemma c0_r7_0R : Closed0 (withPin := withPin) R 1 7 (r7_0R R) :=
  (((((c0_iota1 R).mul (c0_ab R 0)).mul (c0_t R)).mul (c0_aq0 R 0)).mul (c0_yQ R)).add
    (((((c0_iota1 R).mul (c0_ab R 1)).mul (c0_t R)).mul (c0_aq0 R 1)).mul (c0_yQ R)) |>.add
    ((((c0_pb0 R).mul (c0_g R)).mul (c0_aq1 R 1)).mul (c0_xQ R))

lemma hs_r7_0X : HasSpec (withPin := withPin) R 0 7 (-1) (r7_0X R) :=
  (((((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 0).spec).mul (c0_t R).spec).mul (c0_aq0 R 0).spec).mul (c0_yQ R).spec).add
    (((((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 1).spec).mul (c0_t R).spec).mul (c0_aq0 R 1).spec).mul (c0_yQ R).spec)

lemma hs_r7_0Y : HasSpec (withPin := withPin) R 0 7 (-1) (r7_0Y R) := by
  have hi01 := (c0_iota01 (withPin := withPin) R).spec
  have hd := (c0_dot3_bq0 (withPin := withPin) R).spec
  unfold r7_0Y
  refine ((((((HasSpec.ofLabel R .rel7_0 rfl).mul (c0_xQ R).spec).sub
    (hi01.mul (hs_tele3_bq0 R))).sub
    (((HasSpec.ofLabel R .iotaR0 rfl).mul hd).mul (c0_xQ R).spec)).sub
    (((((HasSpec.ofLabel R .iotaRX rfl).mul (c0_ab R 0).spec).mul (c0_t R).spec).mul (c0_aq0 R 0).spec).mul (c0_yQ R).spec)).sub
    (((((HasSpec.ofLabel R .iotaRX rfl).mul (c0_ab R 1).spec).mul (c0_t R).spec).mul (c0_aq0 R 1).spec).mul (c0_yQ R).spec)).sub
    ((((hi01.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).mul (c0_t R).spec).mul (c0_aq0 R 2).spec).mul (c0_yQ R).spec)

lemma dP1_r7_0X :
    dP1 (withPin := withPin) R (r7_0X R) =
      (aiota00 R * yR R - yP R * aiota1 R) * ab R 0 * at_ R * aq0 R 0 * yQ R +
      (aiota00 R * yR R - yP R * aiota1 R) * ab R 1 * at_ R * aq0 R 1 * yQ R := by
  unfold r7_0X
  rw [map_add,
    dP1_c_b_t_q_z R 0 (HasSpec.ofLabel R .iotaRY rfl) (c0_aq0 R 0) (c0_yQ R),
    dP1_c_b_t_q_z R 1 (HasSpec.ofLabel R .iotaRY rfl) (c0_aq0 R 1) (c0_yQ R),
    dP1_pA R .iotaRY rfl]
  rfl

lemma dP1_r7_0Y : dP1 (withPin := withPin) R (r7_0Y R) = xP R * r7_0R R := by
  unfold r7_0Y
  simp only [map_sub]
  rw [dP1_mul_right_closed R (HasSpec.ofLabel R .rel7_0 rfl) (c0_xQ R).closed, dP1_pA R .rel7_0 rfl,
    dP1_mul_deg0 R (c0_iota01 R).spec (c0_iota01 R).closed, dP1_tele3_bq0,
    dP1_c_dot3_bq0_q R (HasSpec.ofLabel R .iotaR0 rfl) (c0_xQ R), dP1_pA R .iotaR0 rfl,
    dP1_c_b_t_q_z R 0 (HasSpec.ofLabel R .iotaRX rfl) (c0_aq0 R 0) (c0_yQ R),
    dP1_c_b_t_q_z R 1 (HasSpec.ofLabel R .iotaRX rfl) (c0_aq0 R 1) (c0_yQ R),
    dP1_pA R .iotaRX rfl,
    dP1_c0_bR_t_q_z R 3 (c0_iota01 R) (c0_aq0 R 2) (c0_yQ R)]
  unfold r7_0R
  simp only [p1LabelBoundary, dot3, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]
  abel

/-- Image of `rel7_0` (`6 ⟶ 0`, deg `-1`). -/
def succRel7_0 : SMat (withPin := withPin) R :=
  sSingle R .p0r .q0 (r7_0R R) +
  sSingle R .p0x .q0 (r7_0X R) +
  sSingle R .p0y .q0 (r7_0Y R)

lemma succRel7_0_mem : succRel7_0 (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) (-1) :=
  add_mem (add_mem (sSingle_mem_of_spec R (c0_r7_0R R).spec (by rfl))
    (sSingle_mem_of_spec R (hs_r7_0X R) (by rfl)))
    (sSingle_mem_of_spec R (hs_r7_0Y R) (by rfl))

lemma sD_succRel7_0 :
    sD (withPin := withPin) R (succRel7_0 R) =
      succIota00 R * succXR R * sDot3 R (succB R) (succT R) (succQ0 R) +
        succXP R * sPb0 R * succG R * succQ1 R 1 := by
  have hy := (c0_iota00 (withPin := withPin) R).mul (c0_yR R)
  have hdot : succIota00 (withPin := withPin) R * succXR R * sDot3 R (succB R) (succT R) (succQ0 R) =
      sSingle R .p0x .q0 (aiota00 R * yR R * ab R 0 * at_ R * aq0 R 0 * yQ R) +
      sSingle R .p0x .q0 (aiota00 R * yR R * ab R 1 * at_ R * aq0 R 1 * yQ R) := by
    have hk : ∀ k : Fin 3, succXR (withPin := withPin) R * sSingle R (.r1b k) .q0 (at_ R * (aq0 R k * yQ R)) =
        match k with
        | 0 => sSingle R (.r0b 0) .q0 (at_ R * aq0 R 0 * yQ R)
        | 1 => sSingle R (.r0b 1) .q0 (at_ R * aq0 R 1 * yQ R)
        | 2 => 0 := fun k ↦ by
      fin_cases k <;> (
        unfold succXR
        simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1b.injEq, Fin.isValue,
          Fin.reduceEq, Fin.reduceCastSucc, eP1_idem,
          eP1_mul_left R ((c0_t R).mul ((c0_aq0 R _).mul (c0_yQ R))).spec 4, add_zero, zero_add]
        try simp only [mul_assoc])
    have hi : ∀ k : Fin 2, succIota00 (withPin := withPin) R * sSingle R (.r0b k) .q0 (at_ R * aq0 R k.castSucc * yQ R) =
        sSingle R .p0x .q0 (aiota00 R * yR R * ab R k.castSucc * at_ R * aq0 R k.castSucc * yQ R) := fun k ↦ by
      fin_cases k <;> (
        unfold succIota00
        simp only [Fin.zero_eta, Fin.mk_one, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte,
          SuccIdx.r0b.injEq, Fin.isValue, Fin.reduceEq, Fin.reduceCastSucc,
          mul_eP1_right R (hy.mul (c0_ab R _)).spec 4, add_zero, zero_add]
        simp only [mul_assoc])
    rw [mul_assoc, sDot3_succB_eq]
    simp only [mul_add, hk 0, hk 1, hk 2, add_zero]
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
      show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, hi 0, hi 1]
  rw [hdot, succRel7_0, sD_add, sD_add,
    sD_sSingle R (c0_r7_0R R).spec, sD_sSingle R (hs_r7_0X R), sD_sSingle R (hs_r7_0Y R),
    sum_sSingle_deltaL, sum_sSingle_deltaR, sum_sSingle_deltaL, sum_sSingle_deltaR,
    sum_sSingle_deltaL, sum_sSingle_deltaR, (c0_r7_0R R).closed, sSingle_zero, dP1_r7_0X, dP1_r7_0Y]
  simp only [SuccIdx.deg, np_0, one_smul, smul_zero, zero_add, add_zero, sub_zero]
  unfold succXP sPb0 succG succQ1
  rw [sMul_sSingle R (hs_eP1 R 0), ite_eq_left rfl, eP1_mul_left R ((c0_yP R).mul (c0_pb0 R)).spec 0,
    sMul_sSingle R ((c0_yP R).mul (c0_pb0 R)).spec, ite_eq_left rfl,
    sMul_sSingle R (((c0_yP R).mul (c0_pb0 R)).mul (c0_g R)).spec, ite_eq_left rfl]
  unfold r7_0R
  simp only [mul_add, add_mul, sub_mul, neg_mul, mul_assoc, sSingle_add, sSingle_sub, sSingle_neg]
  abel

/-! ### `succRel7S` -/

/-- Scalar entries of `succRel7S true`. -/
def r7St_rr : pathAlgebra R (P1V withPin) :=
  -(aiota1 R * dot3 R (ab R) (at_ R) (aq0 R) + pb0 R * ag R * aq1 R 0)

def r7St_rx : pathAlgebra R (P1V withPin) := pb0 R * ag R * aq1R R 0

def r7St_ry : pathAlgebra R (P1V withPin) := -(ar7_1 R * xQ R)

def r7St_xr : pathAlgebra R (P1V withPin) :=
  -(aiotaRY R * dot3 R (ab R) (at_ R) (aq0 R)) -
  aiota00 R * abR R 1 * at_ R * aq0 R 1 -
  aiota00 R * abR R 2 * at_ R * aq0 R 2 +
  aiotaR0 R * ab R 0 * at_ R * aq0 R 1 +
  aiotaR0 R * ab R 1 * at_ R * aq0 R 2 +
  aiota00 R * abR R 0 * at_ R * aq0 R 0

def r7St_xy : pathAlgebra R (P1V withPin) :=
  -(aiotaR0 R * (ab R 0 * at_ R * aq0R R 0 + ab R 1 * at_ R * aq0R R 1))

def r7St_yr : pathAlgebra R (P1V withPin) :=
  -(xP R * ar7_1 R) - aNR R true * ag R * aq1 R 1 + spb2 R * ag R * aq1 R 2

lemma c0_r7St_rr : Closed0 (withPin := withPin) R 1 6 (r7St_rr R) :=
  (((c0_iota1 R).mul (c0_dot3_bq0 R)).add (((c0_pb0 R).mul (c0_g R)).mul (c0_aq1 R 0))).neg

lemma hs_r7St_rx : HasSpec (withPin := withPin) R 1 7 (-1) (r7St_rx R) :=
  ((c0_pb0 R).mul (c0_g R)).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl)

lemma hs_r7St_ry : HasSpec (withPin := withPin) R 1 7 (-1) (r7St_ry R) :=
  ((HasSpec.ofLabel R .rel7_1 rfl).mul (c0_xQ R).spec).neg

lemma hs_r7St_xr : HasSpec (withPin := withPin) R 0 6 (-1) (r7St_xr R) := by
  have hi00 := (c0_iota00 (withPin := withPin) R).spec
  have hiR0 := HasSpec.ofLabel (withPin := withPin) R .iotaR0 rfl
  unfold r7St_xr
  refine ((((((HasSpec.ofLabel R .iotaRY rfl).mul (c0_dot3_bq0 R).spec).neg.sub
    (((hi00.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)).mul (c0_t R).spec).mul (c0_aq0 R 1).spec)).sub
    (((hi00.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)).mul (c0_t R).spec).mul (c0_aq0 R 2).spec)).add
    (((hiR0.mul (c0_ab R 0).spec).mul (c0_t R).spec).mul (c0_aq0 R 1).spec)).add
    (((hiR0.mul (c0_ab R 1).spec).mul (c0_t R).spec).mul (c0_aq0 R 2).spec)).add
    (((hi00.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)).mul (c0_t R).spec).mul (c0_aq0 R 0).spec)

lemma hs_r7St_xy : HasSpec (withPin := withPin) R 0 7 (-2) (r7St_xy R) :=
  ((HasSpec.ofLabel R .iotaR0 rfl).mul
    ((((c0_ab R 0).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl)).add
      (((c0_ab R 1).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl)))).neg

lemma hs_r7St_yr : HasSpec (withPin := withPin) R 0 6 (-1) (r7St_yr R) :=
  ((((c0_xP R).spec.mul (HasSpec.ofLabel R .rel7_1 rfl)).neg).sub
    (((HasSpec.ofLabel R (.mnR 1 true) rfl).mul (c0_g R).spec).mul (c0_aq1 R 1).spec)).add
    (((hs_spb2 R).mul (c0_g R).spec).mul (c0_aq1 R 2).spec)

/-- Scalar entries of `succRel7S false`. -/
def r7Sf_rr : pathAlgebra R (P1V withPin) :=
  aiota1 R * ab R 0 * at_ R * aq0 R 1 + aiota1 R * ab R 1 * at_ R * aq0 R 2

def r7Sf_ry : pathAlgebra R (P1V withPin) :=
  -(aiota1 R * ab R 0 * at_ R * aq0R R 0 + aiota1 R * ab R 1 * at_ R * aq0R R 1)

def r7Sf_xr : pathAlgebra R (P1V withPin) :=
  aiotaRY R * (ab R 0 * at_ R * aq0 R 1 + ab R 1 * at_ R * aq0 R 2)

def r7Sf_xy : pathAlgebra R (P1V withPin) :=
  -(aiotaRY R * (ab R 0 * at_ R * aq0R R 0 + ab R 1 * at_ R * aq0R R 1))

def r7Sf_yr : pathAlgebra R (P1V withPin) :=
  ar7_0 R - spb1 R * ag R * aq1 R 1 -
  aiota01 R * abR R 0 * at_ R * aq0 R 0 +
  aiota01 R * abR R 1 * at_ R * aq0 R 1 +
  aiota01 R * abR R 2 * at_ R * aq0 R 2 -
  aiotaR0 R * dot3 R (ab R) (at_ R) (aq0 R) -
  aiotaRX R * (ab R 0 * at_ R * aq0 R 1 + ab R 1 * at_ R * aq0 R 2)

def r7Sf_yy : pathAlgebra R (P1V withPin) :=
  aiotaRX R * (ab R 0 * at_ R * aq0R R 0 + ab R 1 * at_ R * aq0R R 1)

lemma c0_btq0_shift : Closed0 (withPin := withPin) R 3 6
    (ab R 0 * at_ R * aq0 R 1 + ab R 1 * at_ R * aq0 R 2) :=
  (((c0_ab R 0).mul (c0_t R)).mul (c0_aq0 R 1)).add (((c0_ab R 1).mul (c0_t R)).mul (c0_aq0 R 2))

lemma hs_btq0R : HasSpec (withPin := withPin) R 3 7 (-1)
    (ab R 0 * at_ R * aq0R R 0 + ab R 1 * at_ R * aq0R R 1) :=
  (((c0_ab R 0).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl)).add
    (((c0_ab R 1).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl))

lemma dP1_btq0R :
    dP1 (withPin := withPin) R (ab R 0 * at_ R * aq0R R 0 + ab R 1 * at_ R * aq0R R 1) =
      ab R 0 * at_ R * (aq0 R 0 * yQ R - aq0 R 1 * xQ R) +
      ab R 1 * at_ R * (aq0 R 1 * yQ R - aq0 R 2 * xQ R) := by
  rw [map_add, dP1_c_t_y R (c0_ab R 0), dP1_c_t_y R (c0_ab R 1), dP1_aq0R, dP1_aq0R]
  rfl

lemma c0_r7Sf_rr : Closed0 (withPin := withPin) R 1 6 (r7Sf_rr R) :=
  ((((c0_iota1 R).mul (c0_ab R 0)).mul (c0_t R)).mul (c0_aq0 R 1)).add
    ((((c0_iota1 R).mul (c0_ab R 1)).mul (c0_t R)).mul (c0_aq0 R 2))

lemma hs_r7Sf_ry : HasSpec (withPin := withPin) R 1 7 (-1) (r7Sf_ry R) :=
  ((((((c0_iota1 R).mul (c0_ab R 0)).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl)).add
    (((((c0_iota1 R).mul (c0_ab R 1)).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl))))).neg

lemma hs_r7Sf_xr : HasSpec (withPin := withPin) R 0 6 (-1) (r7Sf_xr R) :=
  (HasSpec.ofLabel R .iotaRY rfl).mul (c0_btq0_shift R).spec

lemma hs_r7Sf_xy : HasSpec (withPin := withPin) R 0 7 (-2) (r7Sf_xy R) :=
  ((HasSpec.ofLabel R .iotaRY rfl).mul (hs_btq0R R)).neg

lemma hs_r7Sf_yr : HasSpec (withPin := withPin) R 0 6 (-1) (r7Sf_yr R) := by
  have hi01 := (c0_iota01 (withPin := withPin) R).spec
  unfold r7Sf_yr
  refine ((((((HasSpec.ofLabel R .rel7_0 rfl).sub
    (((hs_spb1 R).mul (c0_g R).spec).mul (c0_aq1 R 1).spec)).sub
    (((hi01.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)).mul (c0_t R).spec).mul (c0_aq0 R 0).spec)).add
    (((hi01.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)).mul (c0_t R).spec).mul (c0_aq0 R 1).spec)).add
    (((hi01.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)).mul (c0_t R).spec).mul (c0_aq0 R 2).spec)).sub
    ((HasSpec.ofLabel R .iotaR0 rfl).mul (c0_dot3_bq0 R).spec)).sub
    ((HasSpec.ofLabel R .iotaRX rfl).mul (c0_btq0_shift R).spec)

lemma hs_r7Sf_yy : HasSpec (withPin := withPin) R 0 7 (-2) (r7Sf_yy R) :=
  (HasSpec.ofLabel R .iotaRX rfl).mul (hs_btq0R R)

/-- Image of `rel7S isX` (`7 ⟶ 0`, deg `-2`). -/
def succRel7S : Bool → SMat (withPin := withPin) R
  | true =>
    sSingle R .p0r .q1r (r7St_rr R) +
    sSingle R .p0r .q1x (r7St_rx R) +
    sSingle R .p0r .q1y (r7St_ry R) +
    sSingle R .p0x .q1r (r7St_xr R) +
    sSingle R .p0x .q1y (r7St_xy R) +
    sSingle R .p0y .q1r (r7St_yr R) +
    sSingle R .p0y .q1x (pA R (.rel7S true) rfl)
  | false =>
    sSingle R .p0r .q1r (r7Sf_rr R) +
    sSingle R .p0r .q1y (r7Sf_ry R) +
    sSingle R .p0x .q1r (r7Sf_xr R) +
    sSingle R .p0x .q1y (r7Sf_xy R) +
    sSingle R .p0y .q1r (r7Sf_yr R) +
    sSingle R .p0y .q1x (pA R (.rel7S false) rfl) +
    sSingle R .p0y .q1y (r7Sf_yy R)

lemma succRel7S_mem (isX : Bool) :
    succRel7S (withPin := withPin) R isX ∈ TwistEnd.gr (p1SuccData R withPin) (-2) := by
  cases isX
  · unfold succRel7S
    repeat apply add_mem
    · exact sSingle_mem_of_spec R (c0_r7Sf_rr R).spec (by rfl)
    · exact sSingle_mem_of_spec R (hs_r7Sf_ry R) (by rfl)
    · exact sSingle_mem_of_spec R (hs_r7Sf_xr R) (by rfl)
    · exact sSingle_mem_of_spec R (hs_r7Sf_xy R) (by rfl)
    · exact sSingle_mem_of_spec R (hs_r7Sf_yr R) (by rfl)
    · exact sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel7S false) rfl) (by rfl)
    · exact sSingle_mem_of_spec R (hs_r7Sf_yy R) (by rfl)
  · unfold succRel7S
    repeat apply add_mem
    · exact sSingle_mem_of_spec R (c0_r7St_rr R).spec (by rfl)
    · exact sSingle_mem_of_spec R (hs_r7St_rx R) (by rfl)
    · exact sSingle_mem_of_spec R (hs_r7St_ry R) (by rfl)
    · exact sSingle_mem_of_spec R (hs_r7St_xr R) (by rfl)
    · exact sSingle_mem_of_spec R (hs_r7St_xy R) (by rfl)
    · exact sSingle_mem_of_spec R (hs_r7St_yr R) (by rfl)
    · exact sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel7S true) rfl) (by rfl)

/-- Target boundary of `rel7S isX` evaluated in `SMat R` with `b'R = 0`, `sPb0/1`, `sSpb0..2`. -/
abbrev sRel7SBoundary : Bool → SMat (withPin := withPin) R
  | true => succRel7_0 R * succXQ R - succXP R * succRel7_1 R * succYQ R -
      (succIotaR0 R * sDot3 R (succB R) (succT R) (succQ0 R) * succXQ R +
       succIota01 R * succTele3 R (succB R) (fun _ ↦ 0) (succT R) (succQ0 R) (succQ0R R) +
       succIotaRX R * sDot3 R (succB R) (succT R) (succQ0 R) * succYQ R +
       (-(succXP R * sPb0 R * succG R * succQ1R R 0) +
        succNR R true * succG R * succQ1 R 1 * succYQ R -
        sSpb2 R * succG R * succQ1 R 2 * succYQ R))
  | false => succRel7_0 R * succYQ R - succYP R * succRel7_1 R * succXQ R -
      (-(succIota00 R * succTele3 R (succB R) (fun _ ↦ 0) (succT R) (succQ0 R) (succQ0R R)) +
       succIotaRY R * sDot3 R (succB R) (succT R) (succQ0 R) * succXQ R +
       (sSpb1 R * succG R * succQ1 R 1 * succYQ R +
        succYP R * sPb1 R * succG R * succQ1R R 1 -
        sSpb0 R * succG R * succQ1 R 0 * succXQ R +
        succNR R false * succG R * succQ1 R 1 * succXQ R))

private lemma sD_succRel7S_true :
    sD (withPin := withPin) R (succRel7S R true) = sRel7SBoundary R true := by
  have hi00 := (c0_iota00 (withPin := withPin) R)
  have hi01 := (c0_iota01 (withPin := withPin) R)
  have hiR0 := HasSpec.ofLabel (withPin := withPin) R .iotaR0 rfl
  have hiRX := HasSpec.ofLabel (withPin := withPin) R .iotaRX rfl
  have hiRY := HasSpec.ofLabel (withPin := withPin) R .iotaRY rfl
  -- Expand matrix products on RHS
  have hR0_dot : succIotaR0 (withPin := withPin) R * sDot3 R (succB R) (succT R) (succQ0 R) * succXQ R =
      sSingle R .p0x .q1x ((aiota00 R * abR R 0) * at_ R * aq0 R 0 * yQ R +
        (-(aiota00 R * abR R 1) + aiotaR0 R * ab R 0) * at_ R * aq0 R 1 * yQ R +
        (-(aiotaRY R * ab R 2) - aiota00 R * abR R 2 + aiotaR0 R * ab R 1) * at_ R * aq0 R 2 * yQ R) +
      sSingle R .p0r .q1x (-(aiota1 R * ab R 2) * at_ R * aq0 R 2 * yQ R) +
      sSingle R .p0y .q1x (-iotaB2Y R * at_ R * aq0 R 2 * yQ R) := by
    rw [sDot3_succB_eq, mul_add, mul_add]
    unfold succIotaR0 succXQ
    simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1b.injEq, Fin.isValue,
      Fin.reduceEq, add_zero, zero_add, sSingle_add]
    simp only [SuccIdx.base, mul_assoc, eP1_idem,
      eP1_mul_left R ((c0_t R).mul ((c0_aq0 R _).mul (c0_yQ R))).spec 4,
      mul_eP1_right R (c0_yQ R).spec 7]
    abel
  have h01_tele : succIota01 (withPin := withPin) R *
      succTele3 R (succB R) (fun _ ↦ 0) (succT R) (succQ0 R) (succQ0R R) =
      sSingle R .p0x .q1r (aiota01 R * yR R * ab R 0 * at_ R * aq0 R 1) -
      sSingle R .p0x .q1y (aiota01 R * yR R * ab R 0 * at_ R * aq0R R 0) +
      sSingle R .p0x .q1r (aiota01 R * yR R * ab R 1 * at_ R * aq0 R 2) -
      sSingle R .p0x .q1y (aiota01 R * yR R * ab R 1 * at_ R * aq0R R 1) := by
    have hy0 := (hi01.mul (c0_yR R)).mul (c0_ab R 0)
    have hy1 := (hi01.mul (c0_yR R)).mul (c0_ab R 1)
    rw [sTele3_succB_eq]
    simp only [mul_add, mul_sub]
    unfold succIota01
    simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r0b.injEq, Fin.isValue,
      Fin.reduceEq, mul_eP1_right R hy0.spec 4, mul_eP1_right R hy1.spec 4,
      add_zero, zero_add]
    simp only [mul_assoc]
  have hRX_dot : succIotaRX (withPin := withPin) R * sDot3 R (succB R) (succT R) (succQ0 R) * succYQ R =
      sSingle R .p0x .q1y ((-(aiota00 R * abR R 3) + aiotaR0 R * ab R 2) * at_ R * aq0 R 2 * yQ R) := by
    rw [sDot3_succB_eq, mul_add, mul_add]
    unfold succIotaRX succYQ
    simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1b.injEq, Fin.isValue,
      Fin.reduceEq, add_zero, zero_add]
    simp only [SuccIdx.base, mul_assoc, eP1_idem,
      eP1_mul_left R ((c0_t R).mul ((c0_aq0 R 2).mul (c0_yQ R))).spec 4,
      mul_eP1_right R (c0_yQ R).spec 7, add_mul]
  have h70 : succRel7_0 (withPin := withPin) R * succXQ R =
      sSingle R .p0r .q1x (r7_0R R) + sSingle R .p0x .q1x (r7_0X R) + sSingle R .p0y .q1x (r7_0Y R) := by
    unfold succRel7_0; simp only [add_mul]
    rw [sSingle_q0_mul_succXQ R (c0_r7_0R R).spec, sSingle_q0_mul_succXQ R (hs_r7_0X R),
      sSingle_q0_mul_succXQ R (hs_r7_0Y R)]
  have h71 : succXP (withPin := withPin) R * succRel7_1 R * succYQ R =
      sSingle R .p0x .q1y (r7_1Ent R) := by
    unfold succRel7_1; rw [succXP_mul_p1 R (hs_r7_1Ent R), sSingle_q0_mul_succYQ R (hs_r7_1Ent R)]
  have hpb0 : succXP (withPin := withPin) R * sPb0 R * succG R * succQ1R R 0 =
      sSingle R .p0x .q1r (yP R * pb0 R * ag R * -aq1 R 0) +
      sSingle R .p0x .q1x (yP R * pb0 R * ag R * aq1R R 0) := by
    rw [sPb0, succXP_mul_p1 R ((c0_yP R).mul (c0_pb0 R)).spec, succG,
      sMul_sSingle R ((c0_yP R).mul (c0_pb0 R)).spec, ite_eq_left rfl, succQ1R, mul_add,
      sMul_sSingle R (((c0_yP R).mul (c0_pb0 R)).mul (c0_g R)).spec,
      sMul_sSingle R (((c0_yP R).mul (c0_pb0 R)).mul (c0_g R)).spec]
    simp only [↓reduceIte, Fin.reduceCastSucc]
  have hnrt : succNR (withPin := withPin) R true * succG R * succQ1 R 1 * succYQ R =
      sSingle R .p0y .q1y (aNR R true * ag R * aq1 R 1 * xQ R) +
      sSingle R .p0r .q1y (aN R * ag R * aq1 R 1 * xQ R) := by
    have h1 := ((HasSpec.ofLabel (withPin := withPin) R (.mnR 1 true) rfl).mul (c0_g R).spec).mul
      ((c0_aq1 R 1).mul (c0_xQ R)).spec
    have h2 := ((c0_aN (withPin := withPin) R).mul (c0_g R)).mul ((c0_aq1 R 1).mul (c0_xQ R))
    unfold succNR succG succQ1 succYQ
    simp only [add_mul, sSingle_mul, ↓reduceIte,
      mul_eP1_right R (HasSpec.ofLabel R (.mnR 1 true) rfl) 4, mul_eP1_right R (c0_aN R).spec 4,
      mul_eP1_right R ((HasSpec.ofLabel R (.mnR 1 true) rfl).mul (c0_g R).spec) 5,
      mul_eP1_right R ((c0_aN R).mul (c0_g R)).spec 5,
      mul_eP1_right R h1 7, mul_eP1_right R h2.spec 7]
    simp only [mul_assoc]
  have hspb2 : sSpb2 (withPin := withPin) R * succG R * succQ1 R 2 * succYQ R =
      sSingle R .p0y .q1y (spb2 R * ag R * aq1 R 2 * xQ R) +
      sSingle R .p0r .q1y (pb1 R * ag R * aq1 R 2 * xQ R) := by
    have h1 := ((hs_spb2 (withPin := withPin) R).mul (c0_g R).spec).mul
      ((c0_aq1 R 2).mul (c0_xQ R)).spec
    have h2 := ((c0_pb1 (withPin := withPin) R).mul (c0_g R)).mul ((c0_aq1 R 2).mul (c0_xQ R))
    unfold sSpb2 succG succQ1 succYQ
    simp only [add_mul, sSingle_mul, ↓reduceIte,
      mul_eP1_right R (hs_spb2 R) 4, mul_eP1_right R (c0_pb1 R).spec 4,
      mul_eP1_right R ((hs_spb2 R).mul (c0_g R).spec) 5,
      mul_eP1_right R ((c0_pb1 R).mul (c0_g R)).spec 5,
      mul_eP1_right R h1 7, mul_eP1_right R h2.spec 7]
    simp only [mul_assoc]
  -- Scalar entry identities for the 9 blocks `(p0r, p0x, p0y) × (q1r, q1x, q1y)`
  have erx : -dP1 (withPin := withPin) R (r7St_rx R) - r7St_rr R * yQ R =
      r7_0R R - -(aiota1 R * ab R 2) * at_ R * aq0 R 2 * yQ R := by
    rw [r7St_rx, dP1_mul_deg0 R ((c0_pb0 R).mul (c0_g R)).spec ((c0_pb0 R).mul (c0_g R)).closed,
      dP1_aq1R]
    unfold r7St_rr r7_0R dot3
    simp only [Fin.reduceCastSucc, Fin.reduceSucc, add_mul, sub_mul, mul_add, mul_sub,
      neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  have ery : -dP1 (withPin := withPin) R (r7St_ry R) - r7St_rr R * -xQ R =
      -(aN R * ag R * aq1 R 1 * xQ R - pb1 R * ag R * aq1 R 2 * xQ R) := by
    rw [r7St_ry, map_neg, dP1_mul_right_closed R (HasSpec.ofLabel R .rel7_1 rfl) (c0_xQ R).closed,
      dP1_pA R .rel7_1 rfl]
    unfold r7St_rr
    simp only [p1LabelBoundary, add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  have exr : yP (withPin := withPin) R * r7St_rr R + dP1 R (r7St_xr R) =
      -(aiota01 R * yR R * ab R 0 * at_ R * aq0 R 1 + aiota01 R * yR R * ab R 1 * at_ R * aq0 R 2 +
        -(yP R * pb0 R * ag R * -aq1 R 0)) := by
    unfold r7St_xr
    simp only [map_add, map_sub, map_neg]
    rw [dP1_c_dot3_bq0 R hiRY, dP1_pA R .iotaRY rfl,
      dP1_c0_bR_t_q R 1 hi00 (c0_aq0 R 1), dP1_c0_bR_t_q R 2 hi00 (c0_aq0 R 2),
      dP1_c_b_t_q R 0 hiR0 (c0_aq0 R 1), dP1_c_b_t_q R 1 hiR0 (c0_aq0 R 2), dP1_pA R .iotaR0 rfl,
      dP1_c0_bR_t_q R 0 hi00 (c0_aq0 R 0)]
    unfold r7St_rr dot3
    simp only [p1LabelBoundary, add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  have exx : yP (withPin := withPin) R * r7St_rx R - r7St_xr R * yQ R =
      r7_0X R - ((aiota00 R * abR R 0) * at_ R * aq0 R 0 * yQ R +
        (-(aiota00 R * abR R 1) + aiotaR0 R * ab R 0) * at_ R * aq0 R 1 * yQ R +
        (-(aiotaRY R * ab R 2) - aiota00 R * abR R 2 + aiotaR0 R * ab R 1) * at_ R * aq0 R 2 * yQ R +
        -(yP R * pb0 R * ag R * aq1R R 0)) := by
    unfold r7St_rx r7St_xr r7_0X dot3
    simp only [add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  have exy : yP (withPin := withPin) R * r7St_ry R + dP1 R (r7St_xy R) - r7St_xr R * -xQ R =
      -r7_1Ent R - (-(aiota01 R * yR R * ab R 0 * at_ R * aq0R R 0) -
        aiota01 R * yR R * ab R 1 * at_ R * aq0R R 1 +
        (-(aiota00 R * abR R 3) + aiotaR0 R * ab R 2) * at_ R * aq0 R 2 * yQ R) := by
    rw [r7St_xy, map_neg, dP1_mul_neg1 R hiR0, dP1_pA R .iotaR0 rfl, dP1_btq0R]
    unfold r7St_ry r7St_xr r7_1Ent tele3 dot3
    simp only [p1LabelBoundary, Fin.reduceCastSucc, Fin.reduceSucc,
      add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  have eyr : -xP (withPin := withPin) R * r7St_rr R + dP1 R (r7St_yr R) = 0 := by
    unfold r7St_yr
    simp only [map_add, map_sub, map_neg]
    rw [dP1_mul_deg0 R (c0_xP R).spec (c0_xP R).closed, dP1_pA R .rel7_1 rfl,
      dP1_g_c0 R (HasSpec.ofLabel R (.mnR 1 true) rfl) (c0_aq1 R 1), dP1_pA R (.mnR 1 true) rfl,
      dP1_g_c0 R (hs_spb2 R) (c0_aq1 R 2), dP1_spb2]
    unfold r7St_rr
    simp only [p1LabelBoundary, add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  have eyx : -xP (withPin := withPin) R * r7St_rx R + dP1 R (pA R (.rel7S true) rfl) - r7St_yr R * yQ R =
      r7_0Y R - -iotaB2Y R * at_ R * aq0 R 2 * yQ R := by
    rw [dP1_pA R (.rel7S true) rfl]
    unfold r7St_rx r7St_yr r7_0Y iotaB2Y
    simp only [p1LabelBoundary, dot3, add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  have eyy : -xP (withPin := withPin) R * r7St_ry R - r7St_yr R * -xQ R =
      -(aNR R true * ag R * aq1 R 1 * xQ R - spb2 R * ag R * aq1 R 2 * xQ R) := by
    unfold r7St_ry r7St_yr
    simp only [add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  rw [sRel7SBoundary, h70, h71, hR0_dot, h01_tele, hRX_dot, hpb0, hnrt, hspb2]
  unfold succRel7S
  simp only [sD_add]
  rw [sD_sSingle R (c0_r7St_rr R).spec, sD_sSingle R (hs_r7St_rx R), sD_sSingle R (hs_r7St_ry R),
    sD_sSingle R (hs_r7St_xr R), sD_sSingle R (hs_r7St_xy R),
    sD_sSingle R (hs_r7St_yr R), sD_sSingle R (HasSpec.ofLabel R (.rel7S true) rfl)]
  simp only [sum_sSingle_deltaL, sum_sSingle_deltaR, (c0_r7St_rr R).closed, sSingle_zero,
    SuccIdx.deg, np_0, np_m1, np_m2,
    show ((0 : ℤ) - 1 + -1 = -2) from rfl, show ((-1 : ℤ) - 0 + -1 = -2) from rfl,
    show ((-1 : ℤ) - 1 + 0 = -2) from rfl, show ((-2 : ℤ) - 0 + 0 = -2) from rfl,
    one_smul, neg_one_smul_sMat, smul_zero, zero_add, add_zero, sub_zero, neg_zero]
  have srx := congrArg (sSingle (withPin := withPin) R .p0r .q1x) erx
  have sry := congrArg (sSingle (withPin := withPin) R .p0r .q1y) ery
  have sxr := congrArg (sSingle (withPin := withPin) R .p0x .q1r) exr
  have sxx := congrArg (sSingle (withPin := withPin) R .p0x .q1x) exx
  have sxy := congrArg (sSingle (withPin := withPin) R .p0x .q1y) exy
  have syr := congrArg (sSingle (withPin := withPin) R .p0y .q1r) eyr
  have syx := congrArg (sSingle (withPin := withPin) R .p0y .q1x) eyx
  have syy := congrArg (sSingle (withPin := withPin) R .p0y .q1y) eyy
  simp only [sSingle_add, sSingle_sub, sSingle_neg, sSingle_zero] at srx sry sxr sxx sxy syr syx syy
  calc _ = (-sSingle R .p0r .q1x (dP1 R (r7St_rx R)) - sSingle R .p0r .q1x (r7St_rr R * yQ R)) +
        (-sSingle R .p0r .q1y (dP1 R (r7St_ry R)) - sSingle R .p0r .q1y (r7St_rr R * -xQ R)) +
        (sSingle R .p0x .q1r (yP R * r7St_rr R) + sSingle R .p0x .q1r (dP1 R (r7St_xr R))) +
        (sSingle R .p0x .q1x (yP R * r7St_rx R) - sSingle R .p0x .q1x (r7St_xr R * yQ R)) +
        (sSingle R .p0x .q1y (yP R * r7St_ry R) + sSingle R .p0x .q1y (dP1 R (r7St_xy R)) - sSingle R .p0x .q1y (r7St_xr R * -xQ R)) +
        (sSingle R .p0y .q1r (-xP R * r7St_rr R) + sSingle R .p0y .q1r (dP1 R (r7St_yr R))) +
        (sSingle R .p0y .q1x (-xP R * r7St_rx R) + sSingle R .p0y .q1x (dP1 R (pA R (.rel7S true) rfl)) - sSingle R .p0y .q1x (r7St_yr R * yQ R)) +
        (sSingle R .p0y .q1y (-xP R * r7St_ry R) - sSingle R .p0y .q1y (r7St_yr R * -xQ R)) := by abel
    _ = _ := by rw [srx, sry, sxr, sxx, sxy, syr, syx, syy]; simp only [sSingle_add, sSingle_sub, sSingle_neg]; abel

private lemma sD_succRel7S_false :
    sD (withPin := withPin) R (succRel7S R false) = sRel7SBoundary R false := by
  have hi1 := (c0_iota1 (withPin := withPin) R)
  have hi00 := (c0_iota00 (withPin := withPin) R)
  have hi01 := (c0_iota01 (withPin := withPin) R)
  have hiR0 := HasSpec.ofLabel (withPin := withPin) R .iotaR0 rfl
  have hiRX := HasSpec.ofLabel (withPin := withPin) R .iotaRX rfl
  have hiRY := HasSpec.ofLabel (withPin := withPin) R .iotaRY rfl
  -- Expand matrix products on RHS
  have h00_tele : succIota00 (withPin := withPin) R *
      succTele3 R (succB R) (fun _ ↦ 0) (succT R) (succQ0 R) (succQ0R R) =
      sSingle R .p0x .q1r (aiota00 R * yR R * ab R 0 * at_ R * aq0 R 1) -
      sSingle R .p0x .q1y (aiota00 R * yR R * ab R 0 * at_ R * aq0R R 0) +
      sSingle R .p0x .q1r (aiota00 R * yR R * ab R 1 * at_ R * aq0 R 2) -
      sSingle R .p0x .q1y (aiota00 R * yR R * ab R 1 * at_ R * aq0R R 1) := by
    have hy0 := (hi00.mul (c0_yR R)).mul (c0_ab R 0)
    have hy1 := (hi00.mul (c0_yR R)).mul (c0_ab R 1)
    rw [sTele3_succB_eq]
    simp only [mul_add, mul_sub]
    unfold succIota00
    simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r0b.injEq, Fin.isValue,
      Fin.reduceEq, mul_eP1_right R hy0.spec 4, mul_eP1_right R hy1.spec 4,
      add_zero, zero_add]
    simp only [mul_assoc]
  have hRY_dot : succIotaRY (withPin := withPin) R * sDot3 R (succB R) (succT R) (succQ0 R) * succXQ R =
      sSingle R .p0r .q1x (aiota1 R * ab R 0 * at_ R * aq0 R 1 * yQ R +
        aiota1 R * ab R 1 * at_ R * aq0 R 2 * yQ R) +
      sSingle R .p0x .q1x (aiotaRY R * ab R 0 * at_ R * aq0 R 1 * yQ R +
        aiotaRY R * ab R 1 * at_ R * aq0 R 2 * yQ R) +
      sSingle R .p0y .q1x (-(aiota01 R * abR R 0) * at_ R * aq0 R 0 * yQ R +
        (aiota01 R * abR R 1 - aiotaRX R * ab R 0) * at_ R * aq0 R 1 * yQ R +
        (aiota01 R * abR R 2 - aiotaRX R * ab R 1) * at_ R * aq0 R 2 * yQ R) := by
    have hb0y := (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)).neg
    have hb1r := hi1.spec.mul (c0_ab R 0).spec
    have hb1x := hiRY.mul (c0_ab R 0).spec
    have hb1y := (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)).sub (hiRX.mul (c0_ab R 0).spec)
    have hb2r := hi1.spec.mul (c0_ab R 1).spec
    have hb2x := hiRY.mul (c0_ab R 1).spec
    have hb2y := (hi01.spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)).sub (hiRX.mul (c0_ab R 1).spec)
    have hq := fun k ↦ ((c0_t (withPin := withPin) R).mul ((c0_aq0 R k).mul (c0_yQ R))).spec
    rw [sDot3_succB_eq, mul_add, mul_add]
    unfold succIotaRY succXQ
    simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1b.injEq, Fin.isValue,
      Fin.reduceEq, mul_eP1_right R hb0y 4, mul_eP1_right R hb1r 4, mul_eP1_right R hb1x 4,
      mul_eP1_right R hb1y 4, mul_eP1_right R hb2r 4, mul_eP1_right R hb2x 4, mul_eP1_right R hb2y 4,
      mul_eP1_right R (hb0y.mul (hq 0)) 7, mul_eP1_right R (hb1r.mul (hq 1)) 7,
      mul_eP1_right R (hb1x.mul (hq 1)) 7, mul_eP1_right R (hb1y.mul (hq 1)) 7,
      mul_eP1_right R (hb2r.mul (hq 2)) 7, mul_eP1_right R (hb2x.mul (hq 2)) 7,
      mul_eP1_right R (hb2y.mul (hq 2)) 7,
      add_zero, zero_add, sSingle_add]
    simp only [mul_assoc]; abel
  have h70 : succRel7_0 (withPin := withPin) R * succYQ R =
      sSingle R .p0r .q1y (r7_0R R) + sSingle R .p0x .q1y (r7_0X R) + sSingle R .p0y .q1y (r7_0Y R) := by
    unfold succRel7_0; simp only [add_mul]
    rw [sSingle_q0_mul_succYQ R (c0_r7_0R R).spec, sSingle_q0_mul_succYQ R (hs_r7_0X R),
      sSingle_q0_mul_succYQ R (hs_r7_0Y R)]
  have h71 : succYP (withPin := withPin) R * succRel7_1 R * succXQ R =
      sSingle R .p0y .q1x (r7_1Ent R) := by
    unfold succRel7_1; rw [succYP_mul_p1 R (hs_r7_1Ent R), sSingle_q0_mul_succXQ R (hs_r7_1Ent R)]
  have hspb1 : sSpb1 (withPin := withPin) R * succG R * succQ1 R 1 * succYQ R =
      sSingle R .p0y .q1y (spb1 R * ag R * aq1 R 1 * xQ R) +
      sSingle R .p0r .q1y (pb0 R * ag R * aq1 R 1 * xQ R) := by
    have h1 := ((hs_spb1 (withPin := withPin) R).mul (c0_g R).spec).mul ((c0_aq1 R 1).mul (c0_xQ R)).spec
    have h2 := ((c0_pb0 (withPin := withPin) R).mul (c0_g R)).mul ((c0_aq1 R 1).mul (c0_xQ R))
    unfold sSpb1 succG succQ1 succYQ
    simp only [add_mul, sSingle_mul, ↓reduceIte,
      mul_eP1_right R (hs_spb1 R) 4, mul_eP1_right R (c0_pb0 R).spec 4,
      mul_eP1_right R ((hs_spb1 R).mul (c0_g R).spec) 5,
      mul_eP1_right R ((c0_pb0 R).mul (c0_g R)).spec 5,
      mul_eP1_right R h1 7, mul_eP1_right R h2.spec 7]
    simp only [mul_assoc]
  have hpb1 : succYP (withPin := withPin) R * sPb1 R * succG R * succQ1R R 1 =
      sSingle R .p0y .q1r (yP R * pb1 R * ag R * -aq1 R 1) +
      sSingle R .p0y .q1x (yP R * pb1 R * ag R * aq1R R 1) := by
    rw [sPb1, succYP_mul_p1 R ((c0_yP R).mul (c0_pb1 R)).spec, succG,
      sMul_sSingle R ((c0_yP R).mul (c0_pb1 R)).spec, ite_eq_left rfl, succQ1R, mul_add,
      sMul_sSingle R (((c0_yP R).mul (c0_pb1 R)).mul (c0_g R)).spec,
      sMul_sSingle R (((c0_yP R).mul (c0_pb1 R)).mul (c0_g R)).spec]
    simp only [↓reduceIte, Fin.reduceCastSucc]
  have hspb0 : sSpb0 (withPin := withPin) R * succG R * succQ1 R 0 * succXQ R =
      sSingle R .p0y .q1x (spb0 R * ag R * aq1 R 0 * xQ R) := by
    have h1 := ((hs_spb0 (withPin := withPin) R).mul (c0_g R).spec).mul ((c0_aq1 R 0).mul (c0_xQ R)).spec
    unfold sSpb0 succG succQ1 succXQ
    simp only [sSingle_mul, ↓reduceIte,
      mul_eP1_right R (hs_spb0 R) 4, mul_eP1_right R ((hs_spb0 R).mul (c0_g R).spec) 5,
      mul_eP1_right R h1 7]
    simp only [mul_assoc]
  have hnrf : succNR (withPin := withPin) R false * succG R * succQ1 R 1 * succXQ R =
      sSingle R .p0y .q1x (aNR R false * ag R * aq1 R 1 * xQ R) := by
    have h1 := ((HasSpec.ofLabel (withPin := withPin) R (.mnR 1 false) rfl).mul (c0_g R).spec).mul
      ((c0_aq1 R 1).mul (c0_xQ R)).spec
    unfold succNR succG succQ1 succXQ
    simp only [sSingle_mul, ↓reduceIte,
      mul_eP1_right R (HasSpec.ofLabel R (.mnR 1 false) rfl) 4,
      mul_eP1_right R ((HasSpec.ofLabel R (.mnR 1 false) rfl).mul (c0_g R).spec) 5,
      mul_eP1_right R h1 7]
    simp only [mul_assoc]
  -- Scalar entry identities
  have erx : -(r7Sf_rr (withPin := withPin) R * yQ R) =
      -(aiota1 R * ab R 0 * at_ R * aq0 R 1 * yQ R + aiota1 R * ab R 1 * at_ R * aq0 R 2 * yQ R) := by
    unfold r7Sf_rr; simp only [add_mul, mul_assoc]
  have ery : -dP1 (withPin := withPin) R (r7Sf_ry R) - r7Sf_rr R * -xQ R =
      r7_0R R - pb0 R * ag R * aq1 R 1 * xQ R := by
    rw [r7Sf_ry, map_neg, map_add,
      dP1_mul_deg0 R ((hi1.mul (c0_ab R 0)).mul (c0_t R)).spec ((hi1.mul (c0_ab R 0)).mul (c0_t R)).closed,
      dP1_mul_deg0 R ((hi1.mul (c0_ab R 1)).mul (c0_t R)).spec ((hi1.mul (c0_ab R 1)).mul (c0_t R)).closed,
      dP1_aq0R, dP1_aq0R]
    unfold r7Sf_rr r7_0R
    simp only [Fin.reduceCastSucc, Fin.reduceSucc, add_mul, sub_mul, mul_add, mul_sub,
      neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  have exr : yP (withPin := withPin) R * r7Sf_rr R + dP1 R (r7Sf_xr R) =
      aiota00 R * yR R * ab R 0 * at_ R * aq0 R 1 + aiota00 R * yR R * ab R 1 * at_ R * aq0 R 2 := by
    rw [r7Sf_xr, dP1_mul_right_closed R hiRY (c0_btq0_shift R).closed, dP1_pA R .iotaRY rfl]
    unfold r7Sf_rr
    simp only [p1LabelBoundary, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]
    abel
  have exx : -(r7Sf_xr (withPin := withPin) R * yQ R) =
      -(aiotaRY R * ab R 0 * at_ R * aq0 R 1 * yQ R + aiotaRY R * ab R 1 * at_ R * aq0 R 2 * yQ R) := by
    unfold r7Sf_xr; simp only [add_mul, mul_add, mul_assoc]
  have exy : yP (withPin := withPin) R * r7Sf_ry R + dP1 R (r7Sf_xy R) - r7Sf_xr R * -xQ R =
      r7_0X R - (aiota00 R * yR R * ab R 0 * at_ R * aq0R R 0 +
        aiota00 R * yR R * ab R 1 * at_ R * aq0R R 1) := by
    rw [r7Sf_xy, map_neg, dP1_mul_neg1 R hiRY, dP1_pA R .iotaRY rfl, dP1_btq0R]
    unfold r7Sf_ry r7Sf_xr r7_0X
    simp only [p1LabelBoundary, Fin.reduceCastSucc, Fin.reduceSucc,
      add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  have eyr : -xP (withPin := withPin) R * r7Sf_rr R + dP1 R (r7Sf_yr R) =
      -(yP R * pb1 R * ag R * -aq1 R 1) := by
    unfold r7Sf_yr
    simp only [map_add, map_sub]
    rw [dP1_pA R .rel7_0 rfl, dP1_g_c0 R (hs_spb1 R) (c0_aq1 R 1), dP1_spb1,
      dP1_c0_bR_t_q R 0 hi01 (c0_aq0 R 0), dP1_c0_bR_t_q R 1 hi01 (c0_aq0 R 1),
      dP1_c0_bR_t_q R 2 hi01 (c0_aq0 R 2),
      dP1_c_dot3_bq0 R hiR0, dP1_pA R .iotaR0 rfl,
      dP1_mul_right_closed R hiRX (c0_btq0_shift R).closed, dP1_pA R .iotaRX rfl]
    unfold r7Sf_rr
    simp only [p1LabelBoundary, dot3, add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  have eyx : dP1 (withPin := withPin) R (pA R (.rel7S false) rfl) - r7Sf_yr R * yQ R =
      -r7_1Ent R - (-(aiota01 R * abR R 0) * at_ R * aq0 R 0 * yQ R +
        (aiota01 R * abR R 1 - aiotaRX R * ab R 0) * at_ R * aq0 R 1 * yQ R +
        (aiota01 R * abR R 2 - aiotaRX R * ab R 1) * at_ R * aq0 R 2 * yQ R +
        (yP R * pb1 R * ag R * aq1R R 1 - spb0 R * ag R * aq1 R 0 * xQ R +
          aNR R false * ag R * aq1 R 1 * xQ R)) := by
    rw [dP1_pA R (.rel7S false) rfl]
    unfold r7Sf_yr r7_1Ent
    simp only [p1LabelBoundary, add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  have eyy : -xP (withPin := withPin) R * r7Sf_ry R + dP1 R (r7Sf_yy R) - r7Sf_yr R * -xQ R =
      r7_0Y R - spb1 R * ag R * aq1 R 1 * xQ R := by
    rw [r7Sf_yy, dP1_mul_neg1 R hiRX, dP1_pA R .iotaRX rfl, dP1_btq0R]
    unfold r7Sf_ry r7Sf_yr r7_0Y tele3
    simp only [p1LabelBoundary, Fin.reduceCastSucc, Fin.reduceSucc,
      add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc]
    abel
  rw [sRel7SBoundary, h70, h71, h00_tele, hRY_dot, hspb1, hpb1, hspb0, hnrf]
  unfold succRel7S
  simp only [sD_add]
  rw [sD_sSingle R (c0_r7Sf_rr R).spec, sD_sSingle R (hs_r7Sf_ry R),
    sD_sSingle R (hs_r7Sf_xr R), sD_sSingle R (hs_r7Sf_xy R),
    sD_sSingle R (hs_r7Sf_yr R), sD_sSingle R (HasSpec.ofLabel R (.rel7S false) rfl),
    sD_sSingle R (hs_r7Sf_yy R)]
  simp only [sum_sSingle_deltaL, sum_sSingle_deltaR, (c0_r7Sf_rr R).closed, sSingle_zero,
    SuccIdx.deg, np_0, np_m1, np_m2,
    show ((0 : ℤ) - 1 + -1 = -2) from rfl, show ((-1 : ℤ) - 0 + -1 = -2) from rfl,
    show ((-1 : ℤ) - 1 + 0 = -2) from rfl, show ((-2 : ℤ) - 0 + 0 = -2) from rfl,
    one_smul, neg_one_smul_sMat, smul_zero, zero_add, add_zero, sub_zero, neg_zero]
  have srx := congrArg (sSingle (withPin := withPin) R .p0r .q1x) erx
  have sry := congrArg (sSingle (withPin := withPin) R .p0r .q1y) ery
  have sxr := congrArg (sSingle (withPin := withPin) R .p0x .q1r) exr
  have sxx := congrArg (sSingle (withPin := withPin) R .p0x .q1x) exx
  have sxy := congrArg (sSingle (withPin := withPin) R .p0x .q1y) exy
  have syr := congrArg (sSingle (withPin := withPin) R .p0y .q1r) eyr
  have syx := congrArg (sSingle (withPin := withPin) R .p0y .q1x) eyx
  have syy := congrArg (sSingle (withPin := withPin) R .p0y .q1y) eyy
  simp only [sSingle_add, sSingle_sub, sSingle_neg, sSingle_zero] at srx sry sxr sxx sxy syr syx syy
  calc _ = -sSingle R .p0r .q1x (r7Sf_rr R * yQ R) +
        (-sSingle R .p0r .q1y (dP1 R (r7Sf_ry R)) - sSingle R .p0r .q1y (r7Sf_rr R * -xQ R)) +
        (sSingle R .p0x .q1r (yP R * r7Sf_rr R) + sSingle R .p0x .q1r (dP1 R (r7Sf_xr R))) +
        -sSingle R .p0x .q1x (r7Sf_xr R * yQ R) +
        (sSingle R .p0x .q1y (yP R * r7Sf_ry R) + sSingle R .p0x .q1y (dP1 R (r7Sf_xy R)) - sSingle R .p0x .q1y (r7Sf_xr R * -xQ R)) +
        (sSingle R .p0y .q1r (-xP R * r7Sf_rr R) + sSingle R .p0y .q1r (dP1 R (r7Sf_yr R))) +
        (sSingle R .p0y .q1x (dP1 R (pA R (.rel7S false) rfl)) - sSingle R .p0y .q1x (r7Sf_yr R * yQ R)) +
        (sSingle R .p0y .q1y (-xP R * r7Sf_ry R) + sSingle R .p0y .q1y (dP1 R (r7Sf_yy R)) - sSingle R .p0y .q1y (r7Sf_yr R * -xQ R)) := by abel
    _ = _ := by rw [srx, sry, sxr, sxx, sxy, syr, syx, syy]; simp only [sSingle_add, sSingle_sub, sSingle_neg]; abel

lemma sD_succRel7S (isX : Bool) :
    sD (withPin := withPin) R (succRel7S R isX) = sRel7SBoundary R isX := by
  cases isX
  · exact sD_succRel7S_false R
  · exact sD_succRel7S_true R

end Rel7

end IntegralARC.ProjectiveLine
