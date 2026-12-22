/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.PSLPart00
public import IntegralARC.Tables.PSLPart01
public import IntegralARC.Tables.PSLPart02
public import IntegralARC.Tables.PSLPart03
public import IntegralARC.Tables.PSLPart04
public import IntegralARC.Tables.PSLPart05
public import IntegralARC.Tables.PSLPart06
public import IntegralARC.Tables.PSLPart07
public import IntegralARC.Tables.PSLPart08
public import IntegralARC.Tables.PSLPart09
public import IntegralARC.Tables.PSLPart10
public import IntegralARC.Tables.PSLPart11
public meta import IntegralARC.Meta.Ladders

/-! # The ladder of `P ⊗ S`

The last part of the step `185` is tested in pieces; see `PSSplit2`. -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean in
run_elab
  IntegralARC.Reify.finishLadder `IntegralARC.Tables.PSL (mkConst `IntegralARC.ProjectiveLine.psT) 9 (some 185)
  IntegralARC.Reify.finishParts `IntegralARC.Tables.PSL (mkConst `IntegralARC.ProjectiveLine.psT) 9 185 17
  IntegralARC.Reify.finishLadder `IntegralARC.Tables.PSL (mkConst `IntegralARC.ProjectiveLine.psT) 9 none 186 `all'
