/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccH

/-! # Relation 4 (`q' t α' = β' t p'`) for the successor model (Construction 3.7)

Defines `succRel4`, `succRel4S`, `succRel4U`, `succRel4W` in `SMat R` and proves their exact
degree memberships and differential identities matching `p1LabelBoundary` (`lhs4`, `corrS4`,
`corrU4`, `corrW4` in `Diagram.lean`), parameterized by the target composite expressions
`sPa0/1`, `sPb0/1`, `sSpa0..2`, `sSpb0..2` verified against `succH0/1` in `SuccH.lean`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

section Rel4Helpers

variable (R : Type) [CommRing R] {withPin : Bool}

lemma dP1_mul_neg1 {j k : P1V withPin} {x y : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R j k (-1) x) :
    dP1 R (x * y) = dP1 R x * y - x * dP1 R y := by
  rw [dP1_mul R hx.deg, Int.negOnePow_neg, Int.negOnePow_one, Units.smul_def, Units.val_neg,
    Units.val_one, neg_smul, one_smul, sub_eq_add_neg]

lemma dP1_mul_neg2 {j k : P1V withPin} {x y : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R j k (-2) x) :
    dP1 R (x * y) = dP1 R x * y + x * dP1 R y := by
  have hev : Even (2 : ℤ) := ⟨1, rfl⟩
  rw [dP1_mul R hx.deg, Int.negOnePow_neg, Int.negOnePow_even _ hev, one_smul]

lemma dP1_aq1R (k : Fin 2) :
    dP1 (withPin := withPin) R (aq1R R k) = aq1 R k.castSucc * yQ R - aq1 R k.succ * xQ R := by
  fin_cases k <;> exact dP1_pA R _ rfl

lemma dP1_aZR (k : Fin 3) :
    dP1 (withPin := withPin) R (aZR R k) = aZ R k.castSucc * yQ R - aZ R k.succ * xQ R := by
  fin_cases k <;> exact dP1_pA R _ rfl

lemma sD_sub (M N : SMat (withPin := withPin) R) : sD R (M - N) = sD R M - sD R N :=
  map_sub (TwistEnd.dLin (p1SuccData R withPin)) M N

lemma sD_neg (M : SMat (withPin := withPin) R) : sD R (-M) = -sD R M :=
  map_neg (TwistEnd.dLin (p1SuccData R withPin)) M

lemma sSingle_mem_of_spec {a b : SuccIdx} {va vb : P1V withPin} {q m : ℤ}
    {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R va vb q x) (hm : q - b.deg + a.deg = m)
    (hva : va = P1V.of withPin a.base := by rfl)
    (hvb : vb = P1V.of withPin b.base := by rfl) :
    sSingle R a b x ∈ TwistEnd.gr (p1SuccData R withPin) m := by
  subst hva hvb hm; exact TwistEnd.single_mem (p1SuccData R withPin) a b hx.deg

lemma hasSpec_sub {a b : P1V withPin} {q : ℤ} {x y : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R a b q x) (hy : HasSpec R a b q y) : HasSpec R a b q (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

/-- Helper for `d(x * t * y)` when `x : 0 ⟶ 4` has deg `-1`. -/
lemma dP1_x_t_y_neg1 {x y : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R 0 4 (-1) x) :
    dP1 (withPin := withPin) R (x * at_ R * y) = dP1 R x * at_ R * y - x * at_ R * dP1 R y := by
  have hxt : HasSpec (withPin := withPin) R 0 5 (-1) (x * at_ R) := hx.mul (c0_t R).spec
  rw [dP1_mul_neg1 R hxt, dP1_mul_right_closed R hx (c0_t R).closed]

/-- Helper for `d(x * t * y * z)` when `x : 0 ⟶ 4` has deg `-1` and `y, z` are closed deg `0`. -/
lemma dP1_x_t_y_z_neg1 {b c : P1V withPin} {x y z : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R 0 4 (-1) x)
    (hy : Closed0 R 5 b y) (hz : Closed0 R b c z) :
    dP1 (withPin := withPin) R (x * at_ R * y * z) = dP1 R x * at_ R * y * z := by
  have h1 : HasSpec R 0 5 (-1) (x * at_ R) := hx.mul (c0_t R).spec
  have h2 : HasSpec R 0 b (-1) (x * at_ R * y) := h1.mul hy.spec
  rw [dP1_mul_right_closed R h2 hz.closed, dP1_mul_right_closed R h1 hy.closed,
    dP1_mul_right_closed R hx (c0_t R).closed]

/-- Helper for `d(x * t * y)` when `x : 0 ⟶ 4` has deg `-1` and `y` is closed deg `0`. -/
lemma dP1_x_t_y_closed {b : P1V withPin} {x y : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R 0 4 (-1) x) (hy : Closed0 R 5 b y) :
    dP1 (withPin := withPin) R (x * at_ R * y) = dP1 R x * at_ R * y := by
  rw [dP1_mul_right_closed R (hx.mul (c0_t R).spec) hy.closed,
    dP1_mul_right_closed R hx (c0_t R).closed]

/-- Helper for `d(x * t * y)` when `x : a ⟶ 4` is closed deg `0`. -/
lemma dP1_c_t_y {a : P1V withPin} {x y : pathAlgebra R (P1V withPin)}
    (hx : Closed0 R a 4 x) :
    dP1 (withPin := withPin) R (x * at_ R * y) = x * at_ R * dP1 R y :=
  dP1_mul_deg0 R (hx.mul (c0_t R)).spec (hx.mul (c0_t R)).closed

/-- Target composite expressions for `p₀', p₁'` and their syzygies. -/
abbrev sPa0 : SMat (withPin := withPin) R := sSingle R .p1 .e (xP R * pa0 R)
abbrev sPa1 : SMat (withPin := withPin) R := sSingle R .p1 .e (xP R * pa1 R)
abbrev sPb0 : SMat (withPin := withPin) R := sSingle R .p1 .e (yP R * pb0 R)
abbrev sPb1 : SMat (withPin := withPin) R := sSingle R .p1 .e (yP R * pb1 R)
abbrev sSpa0 : SMat (withPin := withPin) R := sSingle R .p0x .e (spa0 R) + sSingle R .p0r .e (-pa0 R)
abbrev sSpa1 : SMat (withPin := withPin) R := sSingle R .p0x .e (spa1 R) + sSingle R .p0r .e (pa1 R)
abbrev sSpa2 : SMat (withPin := withPin) R := sSingle R .p0x .e (spa2 R)
abbrev sSpb0 : SMat (withPin := withPin) R := sSingle R .p0y .e (spb0 R)
abbrev sSpb1 : SMat (withPin := withPin) R := sSingle R .p0y .e (spb1 R) + sSingle R .p0r .e (pb0 R)
abbrev sSpb2 : SMat (withPin := withPin) R := sSingle R .p0y .e (spb2 R) + sSingle R .p0r .e (pb1 R)

/-! ### `succRel4` -/

/-- Scalar entry of `succRel4 k` (`7 ⟶ 0`, deg `-1`). -/
def r4Ent (k : Fin 3) : pathAlgebra R (P1V withPin) :=
  xP R * ar4 R k * yQ R +
  aNR R false * at_ R * aq1 R k * xQ R -
  aNR R true * at_ R * aq1 R k * yQ R +
  spb0 R * at_ R * aZ R k.castSucc * xQ R -
  spb1 R * at_ R * aZ R k.succ * xQ R -
  spb2 R * at_ R * aZ R k.succ * yQ R -
  xP R * pb0 R * at_ R * aZR R k

lemma hs_r4Ent (k : Fin 3) : HasSpec (withPin := withPin) R 0 7 (-1) (r4Ent R k) := by
  unfold r4Ent
  refine hasSpec_sub R (hasSpec_sub R (hasSpec_sub R ((hasSpec_sub R
    ((((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel4 k) rfl)).mul (c0_yQ R).spec).add
      ((((HasSpec.ofLabel R (.mnR 1 false) rfl).mul (c0_t R).spec).mul (c0_aq1 R k).spec).mul (c0_xQ R).spec))
    ((((HasSpec.ofLabel R (.mnR 1 true) rfl).mul (c0_t R).spec).mul (c0_aq1 R k).spec).mul (c0_yQ R).spec)).add
    ((((hs_spb0 R).mul (c0_t R).spec).mul (c0_aZ R k.castSucc).spec).mul (c0_xQ R).spec))
    ((((hs_spb1 R).mul (c0_t R).spec).mul (c0_aZ R k.succ).spec).mul (c0_xQ R).spec))
    ((((hs_spb2 R).mul (c0_t R).spec).mul (c0_aZ R k.succ).spec).mul (c0_yQ R).spec))
    ((((c0_xP R).mul (c0_pb0 R)).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.vzR 1 k) rfl))

lemma dP1_r4Ent (k : Fin 3) :
    dP1 (withPin := withPin) R (r4Ent R k) =
      xP R * aM R * at_ R * (aq0 R k * yQ R) +
      yP R * aN R * at_ R * (aq1 R k * xQ R) -
      (xP R * pa0 R * at_ R * (aV R k.castSucc * yQ R) +
       xP R * pa1 R * at_ R * (aV R k.succ * yQ R)) +
      (yP R * pb0 R * at_ R * (aZ R k.castSucc * xQ R) +
       yP R * pb1 R * at_ R * (aZ R k.succ * xQ R)) := by
  unfold r4Ent
  simp only [map_add, map_sub]
  rw [dP1_mul_right_closed R ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel4 k) rfl)) (c0_yQ R).closed,
    dP1_mul_deg0 R (c0_xP R).spec (c0_xP R).closed, dP1_pA R (.rel4 k) rfl,
    dP1_x_t_y_z_neg1 R (HasSpec.ofLabel R (.mnR 1 false) rfl) (c0_aq1 R k) (c0_xQ R),
    dP1_x_t_y_z_neg1 R (HasSpec.ofLabel R (.mnR 1 true) rfl) (c0_aq1 R k) (c0_yQ R),
    dP1_x_t_y_z_neg1 R (hs_spb0 R) (c0_aZ R k.castSucc) (c0_xQ R),
    dP1_x_t_y_z_neg1 R (hs_spb1 R) (c0_aZ R k.succ) (c0_xQ R),
    dP1_x_t_y_z_neg1 R (hs_spb2 R) (c0_aZ R k.succ) (c0_yQ R),
    dP1_c_t_y R ((c0_xP R).mul (c0_pb0 R)),
    dP1_pA R (.mnR 1 false) rfl, dP1_pA R (.mnR 1 true) rfl,
    dP1_spb0, dP1_spb1, dP1_spb2, dP1_aZR]
  simp only [p1LabelBoundary, lhs4, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]; abel

/-- Image of `rel4 k` (`k : Fin 3`, `6 ⟶ 1`, deg `-1`). -/
def succRel4 (k : Fin 3) : SMat (withPin := withPin) R := sSingle R .p1 .q0 (r4Ent R k)

lemma succRel4_mem (k : Fin 3) :
    succRel4 (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) (-1) :=
  sSingle_mem_of_spec R (hs_r4Ent R k) (by rfl)

/-- Generic `lhs4` evaluated in `SMat R` using `sPa/sPb`. -/
abbrev sLhs4 (k : Fin 3) : SMat (withPin := withPin) R :=
  (succM R * succT R * succQ0 R k + succN R * succT R * succQ1 R k) -
  (sPa0 R * succT R * succV R k.castSucc + sPa1 R * succT R * succV R k.succ) +
  (sPb0 R * succT R * succZ R k.castSucc + sPb1 R * succT R * succZ R k.succ)

lemma sD_succRel4 (k : Fin 3) : sD (withPin := withPin) R (succRel4 R k) = sLhs4 R k := by
  unfold succRel4 sLhs4 succM succN succT succQ0 succQ1 succV succZ sPa0 sPa1 sPb0 sPb1
  rw [sD_sSingle R (hs_r4Ent R k), sum_sSingle_deltaL, sum_sSingle_deltaR, dP1_r4Ent]
  simp only [SuccIdx.deg, Int.negOnePow_zero, Units.val_one, one_smul, smul_zero, sub_zero, zero_add]
  rw [sMul_sSingle R ((c0_xP R).mul (c0_aM R)).spec,
    sMul_sSingle R ((c0_yP R).mul (c0_aN R)).spec,
    sMul_sSingle R ((c0_xP R).mul (c0_pa0 R)).spec,
    sMul_sSingle R ((c0_xP R).mul (c0_pa1 R)).spec,
    sMul_sSingle R ((c0_yP R).mul (c0_pb0 R)).spec,
    sMul_sSingle R ((c0_yP R).mul (c0_pb1 R)).spec]
  simp only [↓reduceIte]
  rw [sMul_sSingle R (((c0_xP R).mul (c0_aM R)).mul (c0_t R)).spec,
    sMul_sSingle R (((c0_yP R).mul (c0_aN R)).mul (c0_t R)).spec,
    sMul_sSingle R (((c0_xP R).mul (c0_pa0 R)).mul (c0_t R)).spec,
    sMul_sSingle R (((c0_xP R).mul (c0_pa1 R)).mul (c0_t R)).spec,
    sMul_sSingle R (((c0_yP R).mul (c0_pb0 R)).mul (c0_t R)).spec,
    sMul_sSingle R (((c0_yP R).mul (c0_pb1 R)).mul (c0_t R)).spec]
  simp only [↓reduceIte, sSingle_add, sSingle_sub]

/-! ### `succRel4S` -/

/-- Scalar entries of `succRel4S k` (`k : Fin 2`). -/
def r4SR (k : Fin 2) : pathAlgebra R (P1V withPin) :=
  xP R * ar4 R k.succ +
  aNR R false * at_ R * aq1 R k.castSucc -
  aNR R true * at_ R * aq1 R k.succ +
  spb0 R * at_ R * aZ R k.castSucc.castSucc -
  spb1 R * at_ R * aZ R k.castSucc.succ -
  spb2 R * at_ R * aZ R k.succ.succ

def r4SX (k : Fin 2) : pathAlgebra R (P1V withPin) :=
  -(aNR R false * at_ R * aq1R R k) -
  spb0 R * at_ R * aZR R k.castSucc +
  spb1 R * at_ R * aZR R k.succ

def r4SY (k : Fin 2) : pathAlgebra R (P1V withPin) :=
  xP R * ar4S R k +
  aNR R true * at_ R * aq1R R k +
  spb2 R * at_ R * aZR R k.succ

lemma hs_r4SR (k : Fin 2) : HasSpec (withPin := withPin) R 0 6 (-1) (r4SR R k) := by
  unfold r4SR
  refine hasSpec_sub R (hasSpec_sub R ((hasSpec_sub R
    (((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel4 k.succ) rfl)).add
      (((HasSpec.ofLabel R (.mnR 1 false) rfl).mul (c0_t R).spec).mul (c0_aq1 R k.castSucc).spec))
    (((HasSpec.ofLabel R (.mnR 1 true) rfl).mul (c0_t R).spec).mul (c0_aq1 R k.succ).spec)).add
    (((hs_spb0 R).mul (c0_t R).spec).mul (c0_aZ R k.castSucc.castSucc).spec))
    (((hs_spb1 R).mul (c0_t R).spec).mul (c0_aZ R k.castSucc.succ).spec))
    (((hs_spb2 R).mul (c0_t R).spec).mul (c0_aZ R k.succ.succ).spec)

lemma hs_r4SX (k : Fin 2) : HasSpec (withPin := withPin) R 0 7 (-2) (r4SX R k) := by
  unfold r4SX
  refine (hasSpec_sub R
    ((((HasSpec.ofLabel R (.mnR 1 false) rfl).mul (c0_t R).spec).mul (HasSpec.ofLabel R (.qR 1 k) rfl)).neg)
    (((hs_spb0 R).mul (c0_t R).spec).mul (HasSpec.ofLabel R (.vzR 1 k.castSucc) rfl))).add
    (((hs_spb1 R).mul (c0_t R).spec).mul (HasSpec.ofLabel R (.vzR 1 k.succ) rfl))

lemma hs_r4SY (k : Fin 2) : HasSpec (withPin := withPin) R 0 7 (-2) (r4SY R k) := by
  unfold r4SY
  refine (((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel4S k) rfl)).add
    (((HasSpec.ofLabel R (.mnR 1 true) rfl).mul (c0_t R).spec).mul (HasSpec.ofLabel R (.qR 1 k) rfl))).add
    (((hs_spb2 R).mul (c0_t R).spec).mul (HasSpec.ofLabel R (.vzR 1 k.succ) rfl))

lemma dP1_r4SR (k : Fin 2) :
    dP1 (withPin := withPin) R (r4SR R k) =
      xP R * lhs4 R k.succ +
      yP R * aN R * at_ R * aq1 R k.castSucc -
      xP R * aN R * at_ R * aq1 R k.succ +
      yP R * pb0 R * at_ R * aZ R k.castSucc.castSucc -
      (xP R * pb0 R - yP R * pb1 R) * at_ R * aZ R k.castSucc.succ -
      xP R * pb1 R * at_ R * aZ R k.succ.succ := by
  unfold r4SR
  simp only [map_add, map_sub]
  rw [dP1_mul_deg0 R (c0_xP R).spec (c0_xP R).closed, dP1_pA R (.rel4 k.succ) rfl,
    dP1_x_t_y_closed R (HasSpec.ofLabel R (.mnR 1 false) rfl) (c0_aq1 R k.castSucc),
    dP1_x_t_y_closed R (HasSpec.ofLabel R (.mnR 1 true) rfl) (c0_aq1 R k.succ),
    dP1_x_t_y_closed R (hs_spb0 R) (c0_aZ R k.castSucc.castSucc),
    dP1_x_t_y_closed R (hs_spb1 R) (c0_aZ R k.castSucc.succ),
    dP1_x_t_y_closed R (hs_spb2 R) (c0_aZ R k.succ.succ),
    dP1_pA R (.mnR 1 false) rfl, dP1_pA R (.mnR 1 true) rfl,
    dP1_spb0, dP1_spb1, dP1_spb2]
  simp only [p1LabelBoundary, mul_assoc]

lemma dP1_r4SX (k : Fin 2) :
    dP1 (withPin := withPin) R (r4SX R k) =
      -(yP R * aN R * at_ R * aq1R R k) +
      aNR R false * at_ R * (aq1 R k.castSucc * yQ R - aq1 R k.succ * xQ R) -
      yP R * pb0 R * at_ R * aZR R k.castSucc +
      spb0 R * at_ R * (aZ R k.castSucc.castSucc * yQ R - aZ R k.castSucc.succ * xQ R) +
      (xP R * pb0 R - yP R * pb1 R) * at_ R * aZR R k.succ -
      spb1 R * at_ R * (aZ R k.succ.castSucc * yQ R - aZ R k.succ.succ * xQ R) := by
  unfold r4SX
  simp only [map_add, map_sub, map_neg]
  rw [dP1_x_t_y_neg1 R (HasSpec.ofLabel R (.mnR 1 false) rfl),
    dP1_x_t_y_neg1 R (hs_spb0 R),
    dP1_x_t_y_neg1 R (hs_spb1 R),
    dP1_pA R (.mnR 1 false) rfl, dP1_spb0, dP1_spb1, dP1_aq1R, dP1_aZR, dP1_aZR]
  simp only [p1LabelBoundary, mul_assoc]; abel

lemma dP1_r4SY (k : Fin 2) :
    dP1 (withPin := withPin) R (r4SY R k) =
      xP R * (ar4 R k.castSucc * yQ R - ar4 R k.succ * xQ R - corrS4 R k) +
      xP R * aN R * at_ R * aq1R R k -
      aNR R true * at_ R * (aq1 R k.castSucc * yQ R - aq1 R k.succ * xQ R) +
      xP R * pb1 R * at_ R * aZR R k.succ -
      spb2 R * at_ R * (aZ R k.succ.castSucc * yQ R - aZ R k.succ.succ * xQ R) := by
  unfold r4SY
  simp only [map_add]
  rw [dP1_mul_deg0 R (c0_xP R).spec (c0_xP R).closed, dP1_pA R (.rel4S k) rfl,
    dP1_x_t_y_neg1 R (HasSpec.ofLabel R (.mnR 1 true) rfl),
    dP1_x_t_y_neg1 R (hs_spb2 R),
    dP1_pA R (.mnR 1 true) rfl, dP1_spb2, dP1_aq1R, dP1_aZR]
  simp only [p1LabelBoundary, mul_assoc]; abel

/-- Image of `rel4S k` (`k : Fin 2`, `7 ⟶ 1`, deg `-2`). -/
def succRel4S (k : Fin 2) : SMat (withPin := withPin) R :=
  sSingle R .p1 .q1r (r4SR R k) +
  sSingle R .p1 .q1x (r4SX R k) +
  sSingle R .p1 .q1y (r4SY R k)

lemma succRel4S_mem (k : Fin 2) :
    succRel4S (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) (-2) :=
  add_mem (add_mem (sSingle_mem_of_spec R (hs_r4SR R k) (by rfl))
    (sSingle_mem_of_spec R (hs_r4SX R k) (by rfl)))
    (sSingle_mem_of_spec R (hs_r4SY R k) (by rfl))

/-- Generic `corrS4` evaluated in `SMat R` using `sPa/sPb`. -/
abbrev sCorrS4 (k : Fin 2) : SMat (withPin := withPin) R :=
  (succM R * succT R * succQ0R R k + succN R * succT R * succQ1R R k) -
  (sPa0 R * succT R * succVR R k.castSucc + sPa1 R * succT R * succVR R k.succ) +
  (sPb0 R * succT R * succZR R k.castSucc + sPb1 R * succT R * succZR R k.succ)

lemma sD_succRel4S (k : Fin 2) :
    sD (withPin := withPin) R (succRel4S R k) =
      succRel4 R k.castSucc * succYQ R - succRel4 R k.succ * succXQ R - sCorrS4 R k := by
  have hev : ((-1 : ℤ) - 1 + 0).negOnePow = 1 := by decide
  unfold succRel4S succRel4 succXQ succYQ sCorrS4 succM succN succT succQ0R succQ1R succVR succZR
    sPa0 sPa1 sPb0 sPb1
  simp only [sD_add]
  rw [sD_sSingle R (hs_r4SR R k), sD_sSingle R (hs_r4SX R k), sD_sSingle R (hs_r4SY R k),
    sum_sSingle_deltaL, sum_sSingle_deltaR,
    sum_sSingle_deltaL, sum_sSingle_deltaR,
    sum_sSingle_deltaL, sum_sSingle_deltaR]
  simp only [SuccIdx.deg, Int.negOnePow_zero, hev, Units.val_one, one_smul, smul_zero,
    zero_add, sub_zero, add_mul, mul_add]
  rw [sMul_sSingle R (hs_r4Ent R k.castSucc), sMul_sSingle R (hs_r4Ent R k.succ),
    mul_eP1_right R (hs_r4Ent R k.castSucc) 7, mul_eP1_right R (hs_r4Ent R k.succ) 7,
    sMul_sSingle R ((c0_xP R).mul (c0_aM R)).spec,
    sMul_sSingle R ((c0_yP R).mul (c0_aN R)).spec,
    sMul_sSingle R ((c0_xP R).mul (c0_pa0 R)).spec,
    sMul_sSingle R ((c0_xP R).mul (c0_pa1 R)).spec,
    sMul_sSingle R ((c0_yP R).mul (c0_pb0 R)).spec,
    sMul_sSingle R ((c0_yP R).mul (c0_pb1 R)).spec]
  simp only [↓reduceIte, mul_add]
  rw [sMul_sSingle R (((c0_xP R).mul (c0_aM R)).mul (c0_t R)).spec,
    sMul_sSingle R (((c0_xP R).mul (c0_aM R)).mul (c0_t R)).spec,
    sMul_sSingle R (((c0_yP R).mul (c0_aN R)).mul (c0_t R)).spec,
    sMul_sSingle R (((c0_yP R).mul (c0_aN R)).mul (c0_t R)).spec,
    sMul_sSingle R (((c0_xP R).mul (c0_pa0 R)).mul (c0_t R)).spec,
    sMul_sSingle R (((c0_xP R).mul (c0_pa0 R)).mul (c0_t R)).spec,
    sMul_sSingle R (((c0_xP R).mul (c0_pa1 R)).mul (c0_t R)).spec,
    sMul_sSingle R (((c0_xP R).mul (c0_pa1 R)).mul (c0_t R)).spec,
    sMul_sSingle R (((c0_yP R).mul (c0_pb0 R)).mul (c0_t R)).spec,
    sMul_sSingle R (((c0_yP R).mul (c0_pb0 R)).mul (c0_t R)).spec,
    sMul_sSingle R (((c0_yP R).mul (c0_pb1 R)).mul (c0_t R)).spec,
    sMul_sSingle R (((c0_yP R).mul (c0_pb1 R)).mul (c0_t R)).spec]
  simp only [↓reduceIte]
  have h1 : dP1 (withPin := withPin) R (r4SR R k) =
      -(xP R * aM R * at_ R * -aq0 R k.succ + yP R * aN R * at_ R * -aq1 R k.castSucc -
        (xP R * pa0 R * at_ R * -aV R k.castSucc.succ + xP R * pa1 R * at_ R * -aV R k.succ.succ) +
        (yP R * pb0 R * at_ R * -aZ R k.castSucc.castSucc +
         yP R * pb1 R * at_ R * -aZ R k.succ.castSucc)) := by
    rw [dP1_r4SR, lhs4, Fin.succ_castSucc]
    simp only [mul_neg, neg_neg, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]; abel
  have h2 : dP1 (withPin := withPin) R (r4SX R k) - r4SR R k * yQ R =
      -r4Ent R k.succ -
      (yP R * aN R * at_ R * aq1R R k +
        (yP R * pb0 R * at_ R * aZR R k.castSucc + yP R * pb1 R * at_ R * aZR R k.succ)) := by
    rw [dP1_r4SX, r4SR, r4Ent, Fin.succ_castSucc]
    simp only [add_mul, sub_mul, mul_add, mul_sub, mul_assoc]; abel
  have h3 : dP1 (withPin := withPin) R (r4SY R k) - r4SR R k * -xQ R =
      r4Ent R k.castSucc -
      (xP R * aM R * at_ R * aq0R R k -
        (xP R * pa0 R * at_ R * aVR R k.castSucc + xP R * pa1 R * at_ R * aVR R k.succ)) := by
    rw [dP1_r4SY, r4SR, r4Ent, corrS4, Fin.succ_castSucc]
    simp only [mul_neg, neg_neg, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]; abel
  have hs1 := congrArg (sSingle (withPin := withPin) R .p1 .q1r) h1
  have hs2 := congrArg (sSingle (withPin := withPin) R .p1 .q1x) h2
  have hs3 := congrArg (sSingle (withPin := withPin) R .p1 .q1y) h3
  simp only [sSingle_add, sSingle_sub, sSingle_neg] at hs1 hs2 hs3
  rw [show sSingle R .p1 .q1x (dP1 R (r4SX R k)) =
      sSingle R .p1 .q1x (r4SR R k * yQ R) + (sSingle R .p1 .q1x (dP1 R (r4SX R k)) -
        sSingle R .p1 .q1x (r4SR R k * yQ R)) by abel,
    show sSingle R .p1 .q1y (dP1 R (r4SY R k)) =
      sSingle R .p1 .q1y (r4SR R k * -xQ R) + (sSingle R .p1 .q1y (dP1 R (r4SY R k)) -
        sSingle R .p1 .q1y (r4SR R k * -xQ R)) by abel,
    hs1, hs2, hs3]
  abel

/-! ### `succRel4U` -/

/-- Scalar entries of `succRel4U k` (`k : Fin 2`). -/
def r4UR (k : Fin 2) : pathAlgebra R (P1V withPin) :=
  -(ar4 R k.castSucc * yQ R) +
  aN R * at_ R * aq1R R k +
  pb0 R * at_ R * aZR R k.castSucc +
  pb1 R * at_ R * aZR R k.succ

def r4UX (k : Fin 2) : pathAlgebra R (P1V withPin) :=
  ar4U R k * yQ R -
  aNR R false * at_ R * aq1R R k -
  spb0 R * at_ R * aZR R k.castSucc +
  spb1 R * at_ R * aZR R k.succ

def r4UY (k : Fin 2) : pathAlgebra R (P1V withPin) :=
  aNR R true * at_ R * aq1R R k +
  spb2 R * at_ R * aZR R k.succ

lemma hs_r4UR (k : Fin 2) : HasSpec (withPin := withPin) R 1 7 (-1) (r4UR R k) := by
  unfold r4UR
  refine (((((HasSpec.ofLabel R (.rel4 k.castSucc) rfl).mul (c0_yQ R).spec).neg).add
    (((c0_aN R).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 1 k) rfl))).add
    (((c0_pb0 R).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.vzR 1 k.castSucc) rfl))).add
    (((c0_pb1 R).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.vzR 1 k.succ) rfl))

lemma hs_r4UX (k : Fin 2) : HasSpec (withPin := withPin) R 0 7 (-2) (r4UX R k) := by
  unfold r4UX
  refine (hasSpec_sub R (hasSpec_sub R
    ((HasSpec.ofLabel R (.rel4U k) rfl).mul (c0_yQ R).spec)
    (((HasSpec.ofLabel R (.mnR 1 false) rfl).mul (c0_t R).spec).mul (HasSpec.ofLabel R (.qR 1 k) rfl)))
    (((hs_spb0 R).mul (c0_t R).spec).mul (HasSpec.ofLabel R (.vzR 1 k.castSucc) rfl))).add
    (((hs_spb1 R).mul (c0_t R).spec).mul (HasSpec.ofLabel R (.vzR 1 k.succ) rfl))

lemma hs_r4UY (k : Fin 2) : HasSpec (withPin := withPin) R 0 7 (-2) (r4UY R k) := by
  unfold r4UY
  refine (((HasSpec.ofLabel R (.mnR 1 true) rfl).mul (c0_t R).spec).mul (HasSpec.ofLabel R (.qR 1 k) rfl)).add
    (((hs_spb2 R).mul (c0_t R).spec).mul (HasSpec.ofLabel R (.vzR 1 k.succ) rfl))

lemma dP1_r4UR (k : Fin 2) :
    dP1 (withPin := withPin) R (r4UR R k) =
      -(lhs4 R k.castSucc * yQ R) +
      aN R * at_ R * (aq1 R k.castSucc * yQ R - aq1 R k.succ * xQ R) +
      pb0 R * at_ R * (aZ R k.castSucc.castSucc * yQ R - aZ R k.castSucc.succ * xQ R) +
      pb1 R * at_ R * (aZ R k.succ.castSucc * yQ R - aZ R k.succ.succ * xQ R) := by
  unfold r4UR
  simp only [map_add, map_neg]
  rw [dP1_mul_right_closed R (HasSpec.ofLabel R (.rel4 k.castSucc) rfl) (c0_yQ R).closed,
    dP1_pA R (.rel4 k.castSucc) rfl,
    dP1_c_t_y R (c0_aN R), dP1_c_t_y R (c0_pb0 R), dP1_c_t_y R (c0_pb1 R),
    dP1_aq1R, dP1_aZR, dP1_aZR]
  rfl

lemma dP1_r4UX (k : Fin 2) :
    dP1 (withPin := withPin) R (r4UX R k) =
      (yP R * ar4 R k.castSucc - xP R * ar4 R k.succ - corrU4 R k) * yQ R -
      yP R * aN R * at_ R * aq1R R k +
      aNR R false * at_ R * (aq1 R k.castSucc * yQ R - aq1 R k.succ * xQ R) -
      yP R * pb0 R * at_ R * aZR R k.castSucc +
      spb0 R * at_ R * (aZ R k.castSucc.castSucc * yQ R - aZ R k.castSucc.succ * xQ R) +
      (xP R * pb0 R - yP R * pb1 R) * at_ R * aZR R k.succ -
      spb1 R * at_ R * (aZ R k.succ.castSucc * yQ R - aZ R k.succ.succ * xQ R) := by
  unfold r4UX
  simp only [map_add, map_sub]
  rw [dP1_mul_right_closed R (HasSpec.ofLabel R (.rel4U k) rfl) (c0_yQ R).closed,
    dP1_pA R (.rel4U k) rfl,
    dP1_x_t_y_neg1 R (HasSpec.ofLabel R (.mnR 1 false) rfl),
    dP1_x_t_y_neg1 R (hs_spb0 R),
    dP1_x_t_y_neg1 R (hs_spb1 R),
    dP1_pA R (.mnR 1 false) rfl, dP1_spb0, dP1_spb1, dP1_aq1R, dP1_aZR, dP1_aZR]
  simp only [p1LabelBoundary, mul_assoc]; abel

lemma dP1_r4UY (k : Fin 2) :
    dP1 (withPin := withPin) R (r4UY R k) =
      xP R * aN R * at_ R * aq1R R k -
      aNR R true * at_ R * (aq1 R k.castSucc * yQ R - aq1 R k.succ * xQ R) +
      xP R * pb1 R * at_ R * aZR R k.succ -
      spb2 R * at_ R * (aZ R k.succ.castSucc * yQ R - aZ R k.succ.succ * xQ R) := by
  unfold r4UY
  simp only [map_add]
  rw [dP1_x_t_y_neg1 R (HasSpec.ofLabel R (.mnR 1 true) rfl),
    dP1_x_t_y_neg1 R (hs_spb2 R),
    dP1_pA R (.mnR 1 true) rfl, dP1_spb2, dP1_aq1R, dP1_aZR]
  simp only [p1LabelBoundary, mul_assoc]; abel

/-- Image of `rel4U k` (`k : Fin 2`, `6 ⟶ 0`, deg `-2`). -/
def succRel4U (k : Fin 2) : SMat (withPin := withPin) R :=
  sSingle R .p0r .q0 (r4UR R k) +
  sSingle R .p0x .q0 (r4UX R k) +
  sSingle R .p0y .q0 (r4UY R k)

lemma succRel4U_mem (k : Fin 2) :
    succRel4U (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) (-2) :=
  add_mem (add_mem (sSingle_mem_of_spec R (hs_r4UR R k) (by rfl))
    (sSingle_mem_of_spec R (hs_r4UX R k) (by rfl)))
    (sSingle_mem_of_spec R (hs_r4UY R k) (by rfl))

/-- Generic `corrU4` evaluated in `SMat R` using `sSpa/sSpb`. -/
abbrev sCorrU4 (k : Fin 2) : SMat (withPin := withPin) R :=
  (succMR R false * succT R * succQ0 R k.castSucc - succMR R true * succT R * succQ0 R k.succ +
    succNR R false * succT R * succQ1 R k.castSucc - succNR R true * succT R * succQ1 R k.succ) -
  (sSpa0 R * succT R * succV R k.castSucc.castSucc -
    sSpa1 R * succT R * succV R k.castSucc.succ -
    sSpa2 R * succT R * succV R k.succ.succ) +
  (sSpb0 R * succT R * succZ R k.castSucc.castSucc -
    sSpb1 R * succT R * succZ R k.castSucc.succ -
    sSpb2 R * succT R * succZ R k.succ.succ)

lemma sD_succRel4U (k : Fin 2) :
    sD (withPin := withPin) R (succRel4U R k) =
      succYP R * succRel4 R k.castSucc - succXP R * succRel4 R k.succ - sCorrU4 R k := by
  have hodd : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
  unfold succRel4U succRel4 succXP succYP sCorrU4 succMR succNR succT succQ0 succQ1 succV succZ
    sSpa0 sSpa1 sSpa2 sSpb0 sSpb1 sSpb2
  simp only [sD_add]
  rw [sD_sSingle R (hs_r4UR R k), sD_sSingle R (hs_r4UX R k), sD_sSingle R (hs_r4UY R k),
    sum_sSingle_deltaL, sum_sSingle_deltaR,
    sum_sSingle_deltaL, sum_sSingle_deltaR,
    sum_sSingle_deltaL, sum_sSingle_deltaR]
  simp only [SuccIdx.deg, Int.negOnePow_zero, hodd, neg_one_smul_sMat, Units.val_one, one_smul,
    smul_zero, zero_add, sub_zero, add_mul, mul_add]
  rw [sMul_sSingle R (hs_eP1 R 0), sMul_sSingle R (hs_eP1 R 0),
    eP1_mul_left R (hs_r4Ent R k.castSucc) 0, eP1_mul_left R (hs_r4Ent R k.succ) 0,
    sMul_sSingle R (HasSpec.ofLabel R (.mnR 0 false) rfl),
    sMul_sSingle R (c0_aM R).spec.neg,
    sMul_sSingle R (HasSpec.ofLabel R (.mnR 0 true) rfl),
    sMul_sSingle R (HasSpec.ofLabel R (.mnR 1 false) rfl),
    sMul_sSingle R (HasSpec.ofLabel R (.mnR 1 true) rfl),
    sMul_sSingle R (c0_aN R).spec,
    sMul_sSingle R (hs_spa0 R), sMul_sSingle R (c0_pa0 R).spec.neg,
    sMul_sSingle R (hs_spa1 R), sMul_sSingle R (c0_pa1 R).spec,
    sMul_sSingle R (hs_spa2 R),
    sMul_sSingle R (hs_spb0 R),
    sMul_sSingle R (hs_spb1 R), sMul_sSingle R (c0_pb0 R).spec,
    sMul_sSingle R (hs_spb2 R), sMul_sSingle R (c0_pb1 R).spec]
  simp only [↓reduceIte]
  rw [sMul_sSingle R ((HasSpec.ofLabel R (.mnR 0 false) rfl).mul (c0_t R).spec),
    sMul_sSingle R ((c0_aM R).spec.neg.mul (c0_t R).spec),
    sMul_sSingle R ((HasSpec.ofLabel R (.mnR 0 true) rfl).mul (c0_t R).spec),
    sMul_sSingle R ((HasSpec.ofLabel R (.mnR 1 false) rfl).mul (c0_t R).spec),
    sMul_sSingle R ((HasSpec.ofLabel R (.mnR 1 true) rfl).mul (c0_t R).spec),
    sMul_sSingle R ((c0_aN R).spec.mul (c0_t R).spec),
    sMul_sSingle R ((hs_spa0 R).mul (c0_t R).spec),
    sMul_sSingle R ((c0_pa0 R).spec.neg.mul (c0_t R).spec),
    sMul_sSingle R ((hs_spa1 R).mul (c0_t R).spec),
    sMul_sSingle R ((c0_pa1 R).spec.mul (c0_t R).spec),
    sMul_sSingle R ((hs_spa2 R).mul (c0_t R).spec),
    sMul_sSingle R ((hs_spb0 R).mul (c0_t R).spec),
    sMul_sSingle R ((hs_spb1 R).mul (c0_t R).spec),
    sMul_sSingle R ((c0_pb0 R).spec.mul (c0_t R).spec),
    sMul_sSingle R ((hs_spb2 R).mul (c0_t R).spec),
    sMul_sSingle R ((c0_pb1 R).spec.mul (c0_t R).spec)]
  simp only [↓reduceIte]
  have hr : -dP1 (withPin := withPin) R (r4UR R k) =
      -((-(aM R) * at_ R * (aq0 R k.castSucc * yQ R) - aN R * at_ R * (aq1 R k.succ * xQ R)) -
        (-(pa0 R) * at_ R * (aV R k.castSucc.castSucc * yQ R) -
         pa1 R * at_ R * (aV R k.castSucc.succ * yQ R)) +
        (-(pb0 R * at_ R * (aZ R k.castSucc.succ * xQ R)) -
         pb1 R * at_ R * (aZ R k.succ.succ * xQ R))) := by
    rw [dP1_r4UR, lhs4, Fin.succ_castSucc]
    simp only [neg_mul, neg_neg, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]; abel
  have hx : yP (withPin := withPin) R * r4UR R k + dP1 R (r4UX R k) =
      -r4Ent R k.succ -
      ((aMR R false * at_ R * (aq0 R k.castSucc * yQ R) -
        aMR R true * at_ R * (aq0 R k.succ * yQ R)) -
       (spa0 R * at_ R * (aV R k.castSucc.castSucc * yQ R) -
        spa1 R * at_ R * (aV R k.castSucc.succ * yQ R) -
        spa2 R * at_ R * (aV R k.succ.succ * yQ R))) := by
    rw [dP1_r4UX, r4UR, r4Ent, corrU4, Fin.succ_castSucc]
    simp only [mul_neg, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]; abel
  have hy : -xP (withPin := withPin) R * r4UR R k + dP1 R (r4UY R k) =
      r4Ent R k.castSucc -
      ((aNR R false * at_ R * (aq1 R k.castSucc * xQ R) -
        aNR R true * at_ R * (aq1 R k.succ * xQ R)) +
       (spb0 R * at_ R * (aZ R k.castSucc.castSucc * xQ R) -
        spb1 R * at_ R * (aZ R k.castSucc.succ * xQ R) -
        spb2 R * at_ R * (aZ R k.succ.succ * xQ R))) := by
    rw [dP1_r4UY, r4UR, r4Ent, Fin.succ_castSucc]
    simp only [neg_mul, mul_neg, neg_neg, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]; abel
  have hsr := congrArg (sSingle (withPin := withPin) R .p0r .q0) hr
  have hsx := congrArg (sSingle (withPin := withPin) R .p0x .q0) hx
  have hsy := congrArg (sSingle (withPin := withPin) R .p0y .q0) hy
  simp only [sSingle_add, sSingle_sub, sSingle_neg] at hsr hsx hsy
  calc _ = -sSingle R .p0r .q0 (dP1 R (r4UR R k)) +
        (sSingle R .p0x .q0 (yP R * r4UR R k) + sSingle R .p0x .q0 (dP1 R (r4UX R k))) +
        (sSingle R .p0y .q0 (-xP R * r4UR R k) + sSingle R .p0y .q0 (dP1 R (r4UY R k))) := by abel
    _ = _ := by rw [hsr, hsx, hsy]; abel

/-! ### `succRel4W` -/

/-- Image of `rel4W` (`7 ⟶ 0`, deg `-3`). -/
def succRel4W : SMat (withPin := withPin) R :=
  sSingle R .p0r .q1r (ar4 R 1) +
  sSingle R .p0r .q1y (ar4S R 0) +
  sSingle R .p0x .q1r (-ar4U R 1) +
  sSingle R .p0x .q1y (pA R .rel4W rfl)

lemma succRel4W_mem :
    succRel4W (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) (-3) :=
  add_mem (add_mem (add_mem
    (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel4 1) rfl) (by rfl))
    (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel4S 0) rfl) (by rfl)))
    (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel4U 1) rfl).neg (by rfl)))
    (sSingle_mem_of_spec R (HasSpec.ofLabel R .rel4W rfl) (by rfl))

/-- Generic `corrW4` evaluated in `SMat R` using `sSpa/sSpb`. -/
abbrev sCorrW4 : SMat (withPin := withPin) R :=
  (succMR R false * succT R * succQ0R R 0 - succMR R true * succT R * succQ0R R 1 +
    succNR R false * succT R * succQ1R R 0 - succNR R true * succT R * succQ1R R 1) -
  (sSpa0 R * succT R * succVR R 0 - sSpa1 R * succT R * succVR R 1 -
    sSpa2 R * succT R * succVR R 2) +
  (sSpb0 R * succT R * succZR R 0 - sSpb1 R * succT R * succZR R 1 -
    sSpb2 R * succT R * succZR R 2)

lemma sD_succRel4W :
    sD (withPin := withPin) R (succRel4W R) =
      succRel4U R 0 * succYQ R - succRel4U R 1 * succXQ R -
      succYP R * succRel4S R 0 + succXP R * succRel4S R 1 - sCorrW4 R := by
  have hodd1 : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
  have hodd3a : (((-1 : ℤ) - 1 + (-1)).negOnePow : ℤ) = -1 := by decide
  have hodd3b : (((-2 : ℤ) - 1 + 0).negOnePow : ℤ) = -1 := by decide
  unfold succRel4W succRel4U succRel4S succXP succYP succXQ succYQ sCorrW4
    succMR succNR succT succQ0R succQ1R succVR succZR sSpa0 sSpa1 sSpa2 sSpb0 sSpb1 sSpb2
  simp only [sD_add]
  rw [sD_sSingle R (HasSpec.ofLabel R (.rel4 1) rfl),
    sD_sSingle R (HasSpec.ofLabel R (.rel4S 0) rfl),
    sD_sSingle R (HasSpec.ofLabel R (.rel4U 1) rfl).neg,
    sD_sSingle R (HasSpec.ofLabel R .rel4W rfl),
    sum_sSingle_deltaL, sum_sSingle_deltaR,
    sum_sSingle_deltaL, sum_sSingle_deltaR,
    sum_sSingle_deltaL, sum_sSingle_deltaR,
    sum_sSingle_deltaL, sum_sSingle_deltaR]
  simp only [SuccIdx.deg, Int.negOnePow_zero, hodd1, hodd3a, hodd3b, neg_one_smul_sMat,
    Units.val_one, one_smul, smul_zero, zero_add, sub_zero, add_mul, mul_add]
  rw [map_neg, dP1_pA R (.rel4 1) rfl, dP1_pA R (.rel4S 0) rfl,
    dP1_pA R (.rel4U 1) rfl, dP1_pA R .rel4W rfl,
    sMul_sSingle R (hs_r4UR R 0), sMul_sSingle R (hs_r4UX R 0), sMul_sSingle R (hs_r4UY R 0),
    sMul_sSingle R (hs_r4UR R 1), sMul_sSingle R (hs_r4UX R 1), sMul_sSingle R (hs_r4UY R 1),
    mul_eP1_right R (hs_r4UR R 0) 7, mul_eP1_right R (hs_r4UX R 0) 7, mul_eP1_right R (hs_r4UY R 0) 7,
    mul_eP1_right R (hs_r4UR R 1) 7, mul_eP1_right R (hs_r4UX R 1) 7, mul_eP1_right R (hs_r4UY R 1) 7,
    sMul_sSingle R (hs_eP1 R 0), sMul_sSingle R (hs_eP1 R 0), sMul_sSingle R (hs_eP1 R 0),
    sMul_sSingle R (hs_eP1 R 0), sMul_sSingle R (hs_eP1 R 0), sMul_sSingle R (hs_eP1 R 0),
    eP1_mul_left R (hs_r4SR R 0) 0, eP1_mul_left R (hs_r4SX R 0) 0, eP1_mul_left R (hs_r4SY R 0) 0,
    eP1_mul_left R (hs_r4SR R 1) 0, eP1_mul_left R (hs_r4SX R 1) 0, eP1_mul_left R (hs_r4SY R 1) 0,
    sMul_sSingle R (HasSpec.ofLabel R (.mnR 0 false) rfl),
    sMul_sSingle R (c0_aM R).spec.neg,
    sMul_sSingle R (HasSpec.ofLabel R (.mnR 0 true) rfl),
    sMul_sSingle R (HasSpec.ofLabel R (.mnR 1 false) rfl),
    sMul_sSingle R (HasSpec.ofLabel R (.mnR 1 true) rfl),
    sMul_sSingle R (c0_aN R).spec,
    sMul_sSingle R (hs_spa0 R), sMul_sSingle R (c0_pa0 R).spec.neg,
    sMul_sSingle R (hs_spa1 R), sMul_sSingle R (c0_pa1 R).spec,
    sMul_sSingle R (hs_spa2 R),
    sMul_sSingle R (hs_spb0 R),
    sMul_sSingle R (hs_spb1 R), sMul_sSingle R (c0_pb0 R).spec,
    sMul_sSingle R (hs_spb2 R), sMul_sSingle R (c0_pb1 R).spec]
  simp only [↓reduceIte, mul_add]
  rw [sMul_sSingle R ((HasSpec.ofLabel R (.mnR 0 false) rfl).mul (c0_t R).spec),
    sMul_sSingle R ((HasSpec.ofLabel R (.mnR 0 false) rfl).mul (c0_t R).spec),
    sMul_sSingle R ((c0_aM R).spec.neg.mul (c0_t R).spec),
    sMul_sSingle R ((c0_aM R).spec.neg.mul (c0_t R).spec),
    sMul_sSingle R ((HasSpec.ofLabel R (.mnR 0 true) rfl).mul (c0_t R).spec),
    sMul_sSingle R ((HasSpec.ofLabel R (.mnR 0 true) rfl).mul (c0_t R).spec),
    sMul_sSingle R ((HasSpec.ofLabel R (.mnR 1 false) rfl).mul (c0_t R).spec),
    sMul_sSingle R ((HasSpec.ofLabel R (.mnR 1 false) rfl).mul (c0_t R).spec),
    sMul_sSingle R ((HasSpec.ofLabel R (.mnR 1 true) rfl).mul (c0_t R).spec),
    sMul_sSingle R ((HasSpec.ofLabel R (.mnR 1 true) rfl).mul (c0_t R).spec),
    sMul_sSingle R ((c0_aN R).spec.mul (c0_t R).spec),
    sMul_sSingle R ((c0_aN R).spec.mul (c0_t R).spec),
    sMul_sSingle R ((hs_spa0 R).mul (c0_t R).spec),
    sMul_sSingle R ((hs_spa0 R).mul (c0_t R).spec),
    sMul_sSingle R ((c0_pa0 R).spec.neg.mul (c0_t R).spec),
    sMul_sSingle R ((c0_pa0 R).spec.neg.mul (c0_t R).spec),
    sMul_sSingle R ((hs_spa1 R).mul (c0_t R).spec),
    sMul_sSingle R ((hs_spa1 R).mul (c0_t R).spec),
    sMul_sSingle R ((c0_pa1 R).spec.mul (c0_t R).spec),
    sMul_sSingle R ((c0_pa1 R).spec.mul (c0_t R).spec),
    sMul_sSingle R ((hs_spa2 R).mul (c0_t R).spec),
    sMul_sSingle R ((hs_spa2 R).mul (c0_t R).spec),
    sMul_sSingle R ((hs_spb0 R).mul (c0_t R).spec),
    sMul_sSingle R ((hs_spb0 R).mul (c0_t R).spec),
    sMul_sSingle R ((hs_spb1 R).mul (c0_t R).spec),
    sMul_sSingle R ((hs_spb1 R).mul (c0_t R).spec),
    sMul_sSingle R ((c0_pb0 R).spec.mul (c0_t R).spec),
    sMul_sSingle R ((c0_pb0 R).spec.mul (c0_t R).spec),
    sMul_sSingle R ((hs_spb2 R).mul (c0_t R).spec),
    sMul_sSingle R ((hs_spb2 R).mul (c0_t R).spec),
    sMul_sSingle R ((c0_pb1 R).spec.mul (c0_t R).spec),
    sMul_sSingle R ((c0_pb1 R).spec.mul (c0_t R).spec)]
  simp only [↓reduceIte]
  simp only [p1LabelBoundary, lhs4, corrS4, corrU4, corrW4,
    r4UR, r4UX, r4UY, r4SR, r4SX, r4SY,
    Fin.reduceFinMk, Fin.reduceCastSucc, Fin.reduceSucc,
    add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, neg_neg, mul_assoc,
    sSingle_add, sSingle_sub, sSingle_neg]
  abel

end Rel4Helpers

end IntegralARC.ProjectiveLine
