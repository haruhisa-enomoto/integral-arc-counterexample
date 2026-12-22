/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.SPLabPart0
public import IntegralARC.Tables.SPLabPart1
public meta import IntegralARC.Meta.Checks

/-! # The equations of the labels for `S ⊗ P` -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.SPO.labOK 121
run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.SPO.piOK 8
