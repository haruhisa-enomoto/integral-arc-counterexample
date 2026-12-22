/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.SPLPart0
public import IntegralARC.Tables.SPLPart1
public import IntegralARC.Tables.SPLPart2
public import IntegralARC.Tables.SPLPart3
public meta import IntegralARC.Meta.Ladders

/-! # The ladder of `S ⊗ P` -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean in
run_elab IntegralARC.Reify.finishLadder `IntegralARC.Tables.SPL (mkConst `IntegralARC.ProjectiveLine.spT) 4 (some 29)
