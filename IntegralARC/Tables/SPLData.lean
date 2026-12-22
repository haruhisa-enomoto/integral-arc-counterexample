/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Meta.Ladders
public import IntegralARC.ProjectiveLine.SPTests
public meta import IntegralARC.Meta.Ladders

/-! # The ladder of `S ⊗ P`: data -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace IntegralARC.Tables

open IntegralARC.Kernel

/-- The table the ladder starts from. -/
noncomputable abbrev SPL.S0 : LetterSys := SP.u.sys V.S ProjectiveLine.SU

end IntegralARC.Tables

open Lean in
run_elab do
  let src := include_str "Data/spLadder.json"
  IntegralARC.Reify.buildLadder `IntegralARC.Tables.SPL (mkConst `IntegralARC.Tables.SPL.S0)
    (mkConst `IntegralARC.ProjectiveLine.spE) src
