/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.PSLData
public import IntegralARC.Tables.PSLPart08
public meta import IntegralARC.Meta.Ladders

/-! # The ladder of `P ⊗ S`: checks, part 10

The import of another part only makes the parts run one after the other, to save memory. -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean in
run_elab IntegralARC.Reify.checkLadder `IntegralARC.Tables.PSL (mkConst `IntegralARC.ProjectiveLine.psT) 9 10 12 none [(185, 17)]
