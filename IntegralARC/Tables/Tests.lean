/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.Labels
public meta import IntegralARC.Meta.TableL

/-! # The entries of the twelve tests -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L `IntegralARC.Tables.T0 ".inl 0"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L `IntegralARC.Tables.T1 ".inl 1"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L `IntegralARC.Tables.T2 ".inl 2"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L `IntegralARC.Tables.T3 ".inl 3"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L `IntegralARC.Tables.T4 ".inl 4"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L `IntegralARC.Tables.T5 ".inl 5"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L `IntegralARC.Tables.T6 ".inl 6"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L `IntegralARC.Tables.T7 ".inl 7"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L `IntegralARC.Tables.T8 ".inl 8"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L `IntegralARC.Tables.T9 ".inl 9"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L `IntegralARC.Tables.T10 ".inr 0"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L `IntegralARC.Tables.T11 ".inr 1"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L0 `IntegralARC.Tables.T05 ".inl 5"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L0 `IntegralARC.Tables.T06 ".inl 6"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L0 `IntegralARC.Tables.T00 ".inl 0"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L0 `IntegralARC.Tables.T01 ".inl 1"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L0 `IntegralARC.Tables.T02 ".inl 2"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L0 `IntegralARC.Tables.T03 ".inl 3"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L0 `IntegralARC.Tables.T04 ".inl 4"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L0 `IntegralARC.Tables.T07 ".inl 7"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L0 `IntegralARC.Tables.T08 ".inl 8"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L0 `IntegralARC.Tables.T09 ".inl 9"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L0 `IntegralARC.Tables.T010 ".inr 0"

open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti TauCeti.PathAlgebra
  DifferentialGraded in
run_elab IntegralARC.Tables.tableT `IntegralARC.Tables.L0 `IntegralARC.Tables.T011 ".inr 1"
