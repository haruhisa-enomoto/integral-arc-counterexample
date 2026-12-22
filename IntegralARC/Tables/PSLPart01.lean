/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.PSLData
public meta import IntegralARC.Meta.Ladders

/-! # The ladder of `P ⊗ S`: checks, part 1 -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean in
run_elab IntegralARC.Reify.checkLadder `IntegralARC.Tables.PSL (mkConst `IntegralARC.ProjectiveLine.psT) 9 1 12 none [(185, 17)]
