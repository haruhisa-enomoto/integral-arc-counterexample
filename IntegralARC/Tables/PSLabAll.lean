/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.PSLabPart0
public import IntegralARC.Tables.PSLabPart1
public import IntegralARC.Tables.PSLabPart2
public import IntegralARC.Tables.PSLabPart3
public import IntegralARC.Tables.PSLabPart4
public import IntegralARC.Tables.PSLabPart5
public meta import IntegralARC.Meta.Checks

/-! # The equations of the labels for `P ⊗ S` -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.PSO.labOK 121
run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.PSO.piOK 8
