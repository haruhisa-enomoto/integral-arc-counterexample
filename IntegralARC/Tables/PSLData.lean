/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Meta.Ladders
public import IntegralARC.ProjectiveLine.PSTests
public meta import IntegralARC.Meta.Ladders

/-! # The ladder of `P ⊗ S`: the data -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace IntegralARC.Tables

open IntegralARC.Kernel

/-- Records of the union. -/
noncomputable abbrev PSL.S0 : LetterSys := PS.u.sys ProjectiveLine.SU V.S

end IntegralARC.Tables

open Lean in
run_elab do
  let src := include_str "Data/psLadder.json"
  IntegralARC.Reify.buildLadder `IntegralARC.Tables.PSL (mkConst `IntegralARC.Tables.PSL.S0)
    (mkConst `IntegralARC.ProjectiveLine.psE) src
