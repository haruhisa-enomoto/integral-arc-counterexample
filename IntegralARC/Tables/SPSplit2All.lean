/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.SPSplit2Part0
public import IntegralARC.Tables.SPSplit2Part1
public import IntegralARC.Tables.SPSplit2Part2
public import IntegralARC.Tables.SPSplit2Part3
public meta import IntegralARC.Meta.Checks

/-! # More large equations for `S ⊗ P`: all checks -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.SPR.l111 7
run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.SPR.l113 6
run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.SPR.l115 12
run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.SPR.endOK 6
