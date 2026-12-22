/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.LadderSplit
public import IntegralARC.Tables.SPLabOK
public meta import IntegralARC.Meta.Ladders

/-! # More large equations for `S ⊗ P`: statement

The equations of the labels `111`, `113` and `115` at the cell `24` are tested in pieces; the normal forms of the
pieces are read from a file. -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean in
run_elab do
  let src := include_str "Data/spPieces2.json"
  IntegralARC.Reify.addPolys `IntegralARC.Tables.SPR src

namespace IntegralARC.Tables.SPR

open IntegralARC.Kernel IntegralARC.Kernel.LetterSys IntegralARC.WordPoly

/-- The pieces of the equation of the label `111` at the cell `24`. -/
def l111 (c : ℕ) : Bool := zeroPiece SPL.S 1900 SPL.E (SPO.us 3243) 2000 (SPO.o.eqn SP.u SPL.S 111 24) (q0 c) c

/-- The pieces of the equation of the label `113` at the cell `24`. -/
def l113 (c : ℕ) : Bool := zeroPiece SPL.S 1900 SPL.E (SPO.us 3301) 2000 (SPO.o.eqn SP.u SPL.S 113 24) (q1 c) c

/-- The pieces of the equation of the label `115` at the cell `24`. -/
def l115 (c : ℕ) : Bool := zeroPiece SPL.S 1900 SPL.E (SPO.us 3359) 2000 (SPO.o.eqn SP.u SPL.S 115 24) (q2 c) c

/-- The lengths of the equations, and the sums of the normal forms. -/
def endOK : ℕ → Bool
  | 0 => ((SPO.o.eqn SP.u SPL.S 111 24).drop (7 * 2000)).isEmpty
  | 1 => ((SPO.o.eqn SP.u SPL.S 113 24).drop (6 * 2000)).isEmpty
  | 2 => ((SPO.o.eqn SP.u SPL.S 115 24).drop (12 * 2000)).isEmpty
  | 3 => isZero (sumP 7 q0)
  | 4 => isZero (sumP 6 q1)
  | _ => isZero (sumP 12 q2)

end IntegralARC.Tables.SPR
