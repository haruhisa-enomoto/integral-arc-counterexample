/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.VData
public import IntegralARC.Tables.VPart10
public meta import IntegralARC.Meta.TableV

/-! # The letters of the predecessor: differentials, part 12

The import of another part only makes the parts run one after the other, to save memory. -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra in
run_elab IntegralARC.Tables.tableV (.part 12 16)
