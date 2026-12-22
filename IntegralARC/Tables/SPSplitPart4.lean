/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.SPSplit
public import IntegralARC.Tables.SPSplitPart2
public meta import IntegralARC.Meta.Checks

/-! # The large equations for `S ⊗ P`: checks, part 4

The import of another part only makes the parts run one after the other, to save memory. -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

run_elab IntegralARC.Reify.checkFam `IntegralARC.Tables.SPQ.r0OK 4 0 1
run_elab IntegralARC.Reify.checkFam `IntegralARC.Tables.SPQ.r1OK 8 0 1
