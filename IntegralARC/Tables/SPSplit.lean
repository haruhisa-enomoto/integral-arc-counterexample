/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.LadderSplit
public import IntegralARC.Tables.SPLabOK
public meta import IntegralARC.Meta.Ladders

/-! # The large equations for `S ⊗ P`: statement

The last step of the ladder is tested one row at a time. The equations of its first two rows, and the
equation of the label `112` at the cell `24`, are tested in pieces; the normal forms of the pieces are read
from a file. -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean in
run_elab do
  let src := include_str "Data/spPieces.json"
  IntegralARC.Reify.addPolys `IntegralARC.Tables.SPQ src

namespace IntegralARC.Tables.SPQ

open IntegralARC.Kernel IntegralARC.Kernel.LetterSys IntegralARC.WordPoly IntegralARC.ProjectiveLine

/-- The linear system of the last step. -/
abbrev K : Block := SPL.s29.block spT

/-- The shape of the row `j`. -/
def shapeOK (j : ℕ) : Bool := K.rowShape SPL.S 1762 j

/-- The equation of the row `j`, for `2 ≤ j`. -/
def rowOK (j : ℕ) : Bool := (Nat.ble j 1 || zeroX SPL.S 1762 SPL.E (SPL.s29.us j) (K.closedP SPL.S j 0)) &&
  (SPL.E (1762 + j)).isNone

/-- The pieces of the equation of the row `0`. -/
def r0OK (c : ℕ) : Bool := zeroPiece SPL.S 1762 SPL.E [] 2000 (K.closedP SPL.S 0 0) (q0 c) c

/-- The pieces of the equation of the row `1`. -/
def r1OK (c : ℕ) : Bool := zeroPiece SPL.S 1762 SPL.E (SPL.s29.us 1) 2000 (K.closedP SPL.S 1 0) (q1 c) c

/-- The pieces of the equation of the label `112` at the cell `24`. -/
def labOK (c : ℕ) : Bool := zeroPiece SPL.S 1900 SPL.E [] 2000 (SPO.o.eqn SP.u SPL.S 112 24) (q2 c) c

/-- The lengths of the equations, and the sums of the normal forms. -/
def endOK : ℕ → Bool
  | 0 => ((K.closedP SPL.S 0 0).drop (4 * 2000)).isEmpty
  | 1 => ((K.closedP SPL.S 1 0).drop (8 * 2000)).isEmpty
  | 2 => ((SPO.o.eqn SP.u SPL.S 112 24).drop (11 * 2000)).isEmpty
  | 3 => isZero (sumP 4 q0)
  | 4 => isZero (sumP 8 q1)
  | 5 => isZero (sumP 11 q2)
  | 6 => decide (K.rc 0 < 1762) && below 1762 (K.R 0 0)
  | _ => SPL.S.closedB 1762 (1762 + 138)

end IntegralARC.Tables.SPQ
