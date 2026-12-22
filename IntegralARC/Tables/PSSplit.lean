/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.LadderSplit
public import IntegralARC.Tables.PSLabOK
public meta import IntegralARC.Meta.Ladders

/-! # The large equations for `P ⊗ S`: statement

The equations of the labels `112`, `113` and `115` at the cell `30` are tested in pieces; the normal forms of
the pieces are read from a file. -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean in
run_elab do
  let src := include_str "Data/psPieces.json"
  IntegralARC.Reify.addPolys `IntegralARC.Tables.PSQ src

namespace IntegralARC.Tables.PSQ

open IntegralARC.Kernel IntegralARC.Kernel.LetterSys IntegralARC.WordPoly

/-- The pieces of the equation of the label `112` at the cell `30`. -/
def l112 (c : ℕ) : Bool := zeroPiece PSL.S 2187 PSL.E (PSO.us 3950) 1500 (PSO.o.eqn PS.u PSL.S 112 30) (q0 c) c

/-- The pieces of the equation of the label `113` at the cell `30`. -/
def l113 (c : ℕ) : Bool := zeroPiece PSL.S 2187 PSL.E (PSO.us 3985) 1500 (PSO.o.eqn PS.u PSL.S 113 30) (q1 c) c

/-- The pieces of the equation of the label `115` at the cell `30`. -/
def l115 (c : ℕ) : Bool := zeroPiece PSL.S 2187 PSL.E (PSO.us 4055) 1500 (PSO.o.eqn PS.u PSL.S 115 30) (q2 c) c

/-- The lengths of the equations, and the sums of the normal forms. -/
def endOK : ℕ → Bool
  | 0 => ((PSO.o.eqn PS.u PSL.S 112 30).drop (4 * 1500)).isEmpty
  | 1 => ((PSO.o.eqn PS.u PSL.S 113 30).drop (6 * 1500)).isEmpty
  | 2 => ((PSO.o.eqn PS.u PSL.S 115 30).drop (7 * 1500)).isEmpty
  | 3 => isZero (sumP 4 q0)
  | 4 => isZero (sumP 6 q1)
  | _ => isZero (sumP 7 q2)

end IntegralARC.Tables.PSQ
