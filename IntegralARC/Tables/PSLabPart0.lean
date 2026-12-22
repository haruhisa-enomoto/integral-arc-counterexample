/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.PSLabOK
public import IntegralARC.Tables.PSLPart10
public meta import IntegralARC.Meta.Checks

/-! # The equations of the labels for `P ⊗ S`: checks, part 0

The import of another part only makes the parts run one after the other, to save memory. -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

run_elab IntegralARC.Reify.checkFam `IntegralARC.Tables.PSO.labOK 121 0 6
run_elab IntegralARC.Reify.checkFam `IntegralARC.Tables.PSO.piOK 8 0 1
