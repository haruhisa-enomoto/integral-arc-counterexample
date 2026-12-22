/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.PSLData
public import IntegralARC.Tables.PSLab

/-! # The equations of the labels for `P ⊗ S`: statement -/

@[expose] public noncomputable section

set_option maxRecDepth 100000

namespace IntegralARC.Tables.PSO

open IntegralARC.Kernel IntegralARC.Kernel.LetterSys IntegralARC.WordPoly

/-- The equations of the labels `112`, `113` and `115` at the cell `30`. -/
def large (n : ℕ) : Bool := Nat.beq n 3950 || Nat.beq n 3985 || Nat.beq n 4055

/-- The conditions on the rows of the label `k`. The equations in `large` are left out; see `PSSplit`. -/
def labOK (k : ℕ) : Bool := PSO.o.rowOK PS.u PSL.S 2187 (PSO.o.dgl k - 1) (PSO.o.tgt k) (PSO.o.src k) (PSO.F k) &&
  below 121 (PSO.o.dl k) && noNil (PSO.o.dl k) &&
  (List.range 35).all fun b ↦ large (k * 35 + b) || zeroX PSL.S 2187 PSL.E (PSO.us (k * 35 + b)) (PSO.o.eqn PS.u PSL.S k b)

/-- The conditions on the projection at the vertex `v`. -/
def piOK (v : ℕ) : Bool := PSO.o.rowOK PS.u PSL.S 2187 0 v v (PSO.π v) &&
  (List.range 35).all fun b ↦ zeroX PSL.S 2187 PSL.E [] (PSO.o.eqnπ PS.u PSL.S v b)

end IntegralARC.Tables.PSO
