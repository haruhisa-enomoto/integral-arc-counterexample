/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccGammaInf

/-! # Explicit values of the successor `γ` at infinity

`SuccInfCols R D` holds the images, under a successor homomorphism with data `D`, of the elements
`dInf, lam3, lam2, mu2, mu0` of the factorization of `ν` at infinity. The elements `κ, A₁, A₀, T₁, T₀`
of `SuccInfVal` are explicit polynomials in their entries. -/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistEnd

variable (R : Type) [CommRing R] {withPin : Bool}

/-- Images of the factorization of `ν` at infinity. -/
structure SuccInfCols (D : SuccNuRel3Data R withPin) : Type where
  dI : SMatU R withPin
  l3 : SMatU R withPin
  l2 : SMatU R withPin
  m2 : SMatU R withPin
  m0 : SMatU R withPin
  dI_mem : dI ∈ TwistEnd.gr (p1SuccDataU R withPin) 0
  l3_mem : l3 ∈ TwistEnd.gr (p1SuccDataU R withPin) (-1)
  l2_mem : l2 ∈ TwistEnd.gr (p1SuccDataU R withPin) (-2)
  m2_mem : m2 ∈ TwistEnd.gr (p1SuccDataU R withPin) (-2)
  m0_mem : m0 ∈ TwistEnd.gr (p1SuccDataU R withPin) (-3)
  d_dI : sDU R dI = 0
  d_l3 : sDU R l3 = D.nu 2 - uOf R (succC R 3) * dI
  d_l2 : sDU R l2 = D.nuR 3 - uOf R (succXR R) * l3
  d_m2 : sDU R m2 = D.rel3 1 - uOf R (succH1 R) * D.nuR 2 - uOf R (succH1 R) * uOf R (succYR R) * l3
  d_m0 : sDU R m0 = D.rel3S 2 - uOf R (succXP R) * m2 + uOf R (succYP R) * uOf R (succH1 R) * l2 +
    uOf R (succH0 R) * l3

variable {R} {D : SuccNuRel3Data R withPin} (X : SuccInfCols R D)

namespace SuccInfCols

/-- The primitive of `succInfW`. -/
def kap : (p1LocU R withPin).A :=
  val _ X.l3 (.r1b 2) .e + p1U R (pA R (.t) rfl) * p1U R (pA R (.q 1 2) rfl) * val _ X.l2 .r0q .e

def a1 : (p1LocU R withPin).A :=
    p1U R (pA R (.abvR 1 0) rfl) * val _ (D.nu 2) (.r1b 0) .e
      - p1U R (pA R (.abvR 1 1) rfl) * val _ (D.nu 2) (.r1b 1) .e
      - p1U R (pA R (.abvR 1 2) rfl) * val _ (D.nu 2) (.r1b 2) .e
      - p1U R (pA R (.abvR 1 3) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.q 1 2) rfl) * p1U R (pA R (.kron 2 false) rfl) * val _ X.l3 .r1q .e
      - p1U R (pA R (.abvR 2 3) rfl) + p1U R (pA R (.cR 4) rfl) * val _ (D.nu 2) (.r1c 3) .e
      + p1U R (pA R (.cR 4) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.vz 0 3) rfl) * p1U R (pA R (.kron 2 false) rfl) * val _ X.l3 .r1q .e
      + p1U R (pA R (.kron 1 true) rfl) * p1U R (pA R (.abv 0 0) rfl) * val _ X.l3 (.r1a 0) .e
      + p1U R (pA R (.kron 1 true) rfl) * p1U R (pA R (.abv 0 1) rfl) * val _ X.l3 (.r1a 1) .e
      + p1U R (pA R (.kron 1 true) rfl) * p1U R (pA R (.abv 0 2) rfl) * val _ X.l3 (.r1a 2) .e
      + p1U R (pA R (.kron 1 true) rfl) * p1U R (pA R (.abv 1 0) rfl) * val _ X.l3 (.r1b 1) .e
      - p1U R (pA R (.kron 1 true) rfl) * p1U R (pA R (.abv 1 0) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.qR 1 0) rfl) * val _ X.l3 .r1q .e
      + p1U R (pA R (.kron 1 true) rfl) * p1U R (pA R (.abv 1 1) rfl) * val _ X.l3 (.r1b 2) .e
      - p1U R (pA R (.kron 1 true) rfl) * p1U R (pA R (.abv 1 1) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.qR 1 1) rfl) * val _ X.l3 .r1q .e
      + p1U R (pA R (.kron 1 true) rfl) * p1U R (pA R (.c 0) rfl) * val _ X.l3 (.r1c 0) .e
      + p1U R (pA R (.kron 1 true) rfl) * p1U R (pA R (.c 1) rfl) * val _ X.l3 (.r1c 1) .e
      + p1U R (pA R (.kron 1 true) rfl) * p1U R (pA R (.c 2) rfl) * val _ X.l3 (.r1c 2) .e
      + p1U R (pA R (.kron 1 true) rfl) * p1U R (pA R (.rel2) rfl) * p1U R (pA R (.kron 2 false) rfl) * val _ X.l3 .r1q .e

def a0 (a : Fin 3) : (p1LocU R withPin).A := match a.1 with
  | 0 =>

      -(p1U R (pA R (.abvR 0 0) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.q 0 0) rfl) * val _ X.l2 .r0q .e)
      + p1U R (pA R (.abvR 0 1) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.q 0 1) rfl) * val _ X.l2 .r0q .e
      + p1U R (pA R (.abvR 0 2) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.q 0 2) rfl) * val _ X.l2 .r0q .e
      - p1U R (pA R (.abvR 0 3) rfl) * val _ X.l3 (.r1a 2) .e
      + p1U R (pA R (.abvR 1 0) rfl) * val _ X.l3 (.r1b 0) .e
      - p1U R (pA R (.abvR 1 1) rfl) * val _ X.l3 (.r1b 1) .e
      - p1U R (pA R (.abvR 1 2) rfl) * val _ X.l3 (.r1b 2) .e
      + p1U R (pA R (.cR 0) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.vz 0 0) rfl) * val _ X.l2 .r0q .e
      - p1U R (pA R (.cR 1) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.vz 0 1) rfl) * val _ X.l2 .r0q .e
      - p1U R (pA R (.cR 2) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.vz 0 2) rfl) * val _ X.l2 .r0q .e
      - p1U R (pA R (.cR 3) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.vz 0 3) rfl) * val _ X.l2 .r0q .e
      + p1U R (pA R (.kron 1 false) rfl) * p1U R (pA R (.abv 1 0) rfl) * val _ X.l2 (.r0b 0) .e
      + p1U R (pA R (.kron 1 false) rfl) * p1U R (pA R (.abv 1 1) rfl) * val _ X.l2 (.r0b 1) .e
      + p1U R (pA R (.kron 1 false) rfl) * p1U R (pA R (.rel2) rfl) * val _ X.l2 .r0q .e
      + p1U R (pA R (.kron 1 true) rfl) * p1U R (pA R (.abv 0 0) rfl) * val _ X.l2 (.r0a 0) .e
      + p1U R (pA R (.kron 1 true) rfl) * p1U R (pA R (.abv 0 1) rfl) * val _ X.l2 (.r0a 1) .e
      + p1U R (pA R (.kron 1 true) rfl) * p1U R (pA R (.c 0) rfl) * val _ X.l2 (.r0c 0) .e
      + p1U R (pA R (.kron 1 true) rfl) * p1U R (pA R (.c 1) rfl) * val _ X.l2 (.r0c 1) .e
      + p1U R (pA R (.kron 1 true) rfl) * p1U R (pA R (.c 2) rfl) * val _ X.l2 (.r0c 2) .e
      + p1U R (pA R (.rel2S) rfl) * val _ X.l3 .r1q .e
  | 1 => -(p1U R (abR R 3) * X.kap)
  | _ => -(p1U R (ab R 2) * X.kap)

def t1 : (p1LocU R withPin).A :=
    -(val _ X.m2 .p1 .e) + p1U R (pA R (.h0) rfl) * p1U R (pA R (.abv 0 0) rfl) * val _ X.l3 (.r1a 0) .e
      + p1U R (pA R (.h0) rfl) * p1U R (pA R (.abv 0 1) rfl) * val _ X.l3 (.r1a 1) .e
      + p1U R (pA R (.h0) rfl) * p1U R (pA R (.abv 0 2) rfl) * val _ X.l3 (.r1a 2) .e
      - p1U R (pA R (.h0) rfl) * p1U R (pA R (.abv 1 0) rfl) * val _ (D.nuR 2) (.r0b 0) .e
      - p1U R (pA R (.h0) rfl) * p1U R (pA R (.abv 1 1) rfl) * val _ (D.nuR 2) (.r0b 1) .e
      - p1U R (pA R (.h0) rfl) * p1U R (pA R (.rel2) rfl) * val _ (D.nuR 2) .r0q .e
      + p1U R (pA R (.kron 0 false) rfl) * p1U R (pA R (.rel1 0) rfl) * val _ X.l3 (.r1c 0) .e
      + p1U R (pA R (.kron 0 false) rfl) * p1U R (pA R (.rel1 1) rfl) * val _ X.l3 (.r1c 1) .e
      + p1U R (pA R (.kron 0 false) rfl) * p1U R (pA R (.rel1 2) rfl) * val _ X.l3 (.r1c 2) .e
      + p1U R (pA R (.kron 0 true) rfl) * p1U R (pA R (.h1) rfl) * p1U R (pA R (.abvR 0 0) rfl) * val _ X.l3 (.r1a 0) .e
      - p1U R (pA R (.kron 0 true) rfl) * p1U R (pA R (.h1) rfl) * p1U R (pA R (.abvR 0 1) rfl) * val _ X.l3 (.r1a 1) .e
      - p1U R (pA R (.kron 0 true) rfl) * p1U R (pA R (.h1) rfl) * p1U R (pA R (.abvR 0 2) rfl) * val _ X.l3 (.r1a 2) .e
      + p1U R (pA R (.kron 0 true) rfl) * p1U R (pA R (.rel1 0) rfl) * val _ (D.nuR 2) (.r0c 0) .e
      + p1U R (pA R (.kron 0 true) rfl) * p1U R (pA R (.rel1 1) rfl) * val _ (D.nuR 2) (.r0c 1) .e
      + p1U R (pA R (.kron 0 true) rfl) * p1U R (pA R (.rel1 2) rfl) * val _ (D.nuR 2) (.r0c 2) .e
      + p1U R (pA R (.rel1S 0) rfl) * val _ (D.nu 2) (.r1c 0) .e
      - p1U R (pA R (.rel1S 0) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.vz 0 0) rfl) * val _ (D.nuR 2) .r0q .e
      - p1U R (pA R (.rel1S 1) rfl) * val _ (D.nu 2) (.r1c 1) .e
      + p1U R (pA R (.rel1S 1) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.vz 0 1) rfl) * val _ (D.nuR 2) .r0q .e
      - p1U R (pA R (.rel1S 2) rfl) * val _ (D.nu 2) (.r1c 2) .e
      + p1U R (pA R (.rel1S 2) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.vz 0 2) rfl) * val _ (D.nuR 2) .r0q .e
      - p1U R (pA R (.rel1S 3) rfl) * val _ (D.nu 2) (.r1c 3) .e
      + p1U R (pA R (.rel1S 3) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.vz 0 3) rfl) * val _ (D.nuR 2) .r0q .e
      + p1U R (pA R (.rel3S 2) rfl)

def t0 (p : Fin 3) : (p1LocU R withPin).A := match p.1 with
  | 0 =>
    val _ X.m0 .p0x .e
  | 1 =>
    val _ X.m0 .p0y .e - p1U R (pA R (.h0) rfl) * p1U R (pA R (.abv 1 0) rfl) * val _ X.l2 (.r0b 0) .e
      - p1U R (pA R (.h0) rfl) * p1U R (pA R (.abv 1 1) rfl) * val _ X.l2 (.r0b 1) .e
      - p1U R (pA R (.h0) rfl) * p1U R (pA R (.rel2) rfl) * val _ X.l2 .r0q .e
      + p1U R (pA R (.kron 0 true) rfl) * p1U R (pA R (.rel1 0) rfl) * val _ X.l2 (.r0c 0) .e
      + p1U R (pA R (.kron 0 true) rfl) * p1U R (pA R (.rel1 1) rfl) * val _ X.l2 (.r0c 1) .e
      + p1U R (pA R (.kron 0 true) rfl) * p1U R (pA R (.rel1 2) rfl) * val _ X.l2 (.r0c 2) .e
      - p1U R (pA R (.rel1S 0) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.vz 0 0) rfl) * val _ X.l2 .r0q .e
      + p1U R (pA R (.rel1S 1) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.vz 0 1) rfl) * val _ X.l2 .r0q .e
      + p1U R (pA R (.rel1S 2) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.vz 0 2) rfl) * val _ X.l2 .r0q .e
      + p1U R (pA R (.rel1S 3) rfl) * p1U R (pA R (.t) rfl) * p1U R (pA R (.vz 0 3) rfl) * val _ X.l2 .r0q .e
  | _ => -(
    -(val _ X.m0 .p0r .e)
      - p1U R (pA R (.h1) rfl) * p1U R (pA R (.abvR 0 3) rfl) * val _ X.l3 (.r1a 2) .e
      - p1U R (pA R (.rel1 0) rfl) * val _ X.l3 (.r1c 0) .e
      - p1U R (pA R (.rel1 1) rfl) * val _ X.l3 (.r1c 1) .e
      - p1U R (pA R (.rel1 2) rfl) * val _ X.l3 (.r1c 2) .e)

end SuccInfCols

end IntegralARC.ProjectiveLine
