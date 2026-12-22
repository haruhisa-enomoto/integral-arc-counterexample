/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.PSSplit
public import IntegralARC.Tables.PSSplitPart0
public meta import IntegralARC.Meta.Checks

/-! # The large equations for `P ⊗ S`: checks, part 2

The import of another part only makes the parts run one after the other, to save memory. -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

run_elab IntegralARC.Reify.checkFam `IntegralARC.Tables.PSQ.l112 4 0 1
run_elab IntegralARC.Reify.checkFam `IntegralARC.Tables.PSQ.endOK 6 0 1
