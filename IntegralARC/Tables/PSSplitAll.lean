/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.PSSplitPart0
public import IntegralARC.Tables.PSSplitPart1
public import IntegralARC.Tables.PSSplitPart2
public meta import IntegralARC.Meta.Checks

/-! # The large equations for `P ⊗ S` -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.PSQ.l112 4
run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.PSQ.l113 6
run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.PSQ.l115 7
run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.PSQ.endOK 6
