/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.SPSplitPart0
public import IntegralARC.Tables.SPSplitPart1
public import IntegralARC.Tables.SPSplitPart2
public import IntegralARC.Tables.SPSplitPart3
public import IntegralARC.Tables.SPSplitPart4
public import IntegralARC.Tables.SPSplitPart5
public meta import IntegralARC.Meta.Checks

/-! # The large equations for `S ⊗ P` -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.SPQ.shapeOK 138
run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.SPQ.rowOK 138
run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.SPQ.r0OK 4
run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.SPQ.r1OK 8
run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.SPQ.labOK 11
run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.SPQ.endOK 8
