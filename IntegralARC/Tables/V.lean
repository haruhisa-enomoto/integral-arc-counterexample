/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.VPart00
public import IntegralARC.Tables.VPart01
public import IntegralARC.Tables.VPart02
public import IntegralARC.Tables.VPart03
public import IntegralARC.Tables.VPart04
public import IntegralARC.Tables.VPart05
public import IntegralARC.Tables.VPart06
public import IntegralARC.Tables.VPart07
public import IntegralARC.Tables.VPart08
public import IntegralARC.Tables.VPart09
public import IntegralARC.Tables.VPart10
public import IntegralARC.Tables.VPart11
public import IntegralARC.Tables.VPart12
public import IntegralARC.Tables.VPart13
public import IntegralARC.Tables.VPart14
public import IntegralARC.Tables.VPart15
public meta import IntegralARC.Meta.TableV

/-! # The letters of the predecessor -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra in
run_elab IntegralARC.Tables.tableV .final
