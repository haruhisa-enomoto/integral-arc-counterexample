/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredHom
public import IntegralARC.ProjectiveLine.PredGammaInf

/-! # Explicit values of the predecessor `γ` at infinity

`predT1` is the part of `c₁(1)` that does not contain `γ`; `predT0` is `c₀(2)`. -/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D) (N : PredNuRel3Data R D H)
  (U : PredNuInfData R)

def predT1 : (vAlg R).A :=
  U.mu2 - TwistEnd.val _ (N.rel3S 2) .p0 .e - hDiff0Row R D H 0 * p1V R (pA R (.abvR 2 2) rfl) +
    hDiff0Row R D H 1 * p1V R (pA R (.abv 2 2) rfl) + hDiff0Row R D H 2 * p1V R (pA R (.abv 2 1) rfl) -
    hDiff1Row R D H ⟨.p1y, rfl⟩ 0 * U.lam3 + hDiff1Row R D H ⟨.p1y, rfl⟩ 10 * U.dInf

def predT0 : (vAlg R).A :=
  -U.mu0 + hDiff1Row R D H ⟨.p1r, rfl⟩ 0 * U.lam3 - hDiff1Row R D H ⟨.p1r, rfl⟩ 10 * U.dInf -
    p1V R (pA R (.kron 0 false) rfl) * hDiff0Row R D H 0 * U.lam2 -
    p1V R (pA R (.kron 0 false) rfl) * hDiff0Row R D H 2 * U.lam3 -
    p1V R (pA R (.kron 0 false) rfl) * hDiff0Row R D H 15 * U.dInf

end IntegralARC.ProjectiveLine
