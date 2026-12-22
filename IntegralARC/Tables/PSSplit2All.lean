/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.PSSplit2Part0
public import IntegralARC.Tables.PSSplit2Part1
public meta import IntegralARC.Meta.Checks

/-! # More large equations for `P ⊗ S`: all checks -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.PSR.rOK 12
run_elab IntegralARC.Reify.finishFam `IntegralARC.Tables.PSR.endOK 3
