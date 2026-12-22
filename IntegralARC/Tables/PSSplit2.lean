/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.LadderSplit
public import IntegralARC.Tables.PSLData
public meta import IntegralARC.Meta.Ladders

/-! # A large equation in the ladder for `P ⊗ S`: statement

The equation of the last entry of the step `185` is tested in pieces; the normal forms of the pieces are read
from a file. -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean in
run_elab do
  let src := include_str "Data/psPieces2.json"
  IntegralARC.Reify.addPolys `IntegralARC.Tables.PSR src

namespace IntegralARC.Tables.PSR

open IntegralARC.Kernel IntegralARC.Kernel.LetterSys IntegralARC.WordPoly IntegralARC.ProjectiveLine

/-- The equation of the last entry of the step `185`. -/
def P : Poly := (PSL.s185.block psT).closedP PSL.S 0 16

/-- The pieces of this equation. -/
def rOK (c : ℕ) : Bool := zeroPiece PSL.S 2043 PSL.E (PSL.s185.us 16) 1500 P (q0 c) c

/-- The length of the equation, the sum of the normal forms, and the last letter of the step. -/
def endOK : ℕ → Bool
  | 0 => (P.drop (12 * 1500)).isEmpty
  | 1 => isZero (sumP 12 q0)
  | _ => (PSL.E (2043 + 16)).isNone

end IntegralARC.Tables.PSR
