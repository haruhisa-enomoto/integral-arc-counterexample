/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.SPLData
public import IntegralARC.Tables.PSSplit2Part0
public meta import IntegralARC.Meta.Ladders

/-! # The ladder of `S ⊗ P`: checks, part 0

The import of another part only makes the parts run one after the other, to save memory. -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean in
run_elab IntegralARC.Reify.checkLadder `IntegralARC.Tables.SPL (mkConst `IntegralARC.ProjectiveLine.spT) 4 0 4 (some 29)
