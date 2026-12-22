/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.SPLabOK
public import IntegralARC.Tables.SPLPart2
public meta import IntegralARC.Meta.Checks

/-! # The equations of the labels for `S ⊗ P`: checks, part 0

The import of another part only makes the parts run one after the other, to save memory. -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

run_elab IntegralARC.Reify.checkFam `IntegralARC.Tables.SPO.labOK 121 0 2
run_elab IntegralARC.Reify.checkFam `IntegralARC.Tables.SPO.piOK 8 0 1
