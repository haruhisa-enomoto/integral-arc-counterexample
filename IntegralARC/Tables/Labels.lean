/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Meta.TableL
public meta import IntegralARC.Meta.TableL

/-! # The labels under a DG homomorphism -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableL `IntegralARC.Tables.L (fun _ ↦ true)

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableL `IntegralARC.Tables.L0 (fun s ↦ !s.startsWith "rel6")

