/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Meta.TableS
public meta import IntegralARC.Meta.TableS

/-! # The table of the successor at infinity -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra in
run_elab IntegralARC.Tables.tableS `IntegralARC.Tables.S false
