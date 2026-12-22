/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Meta.Rows
public import IntegralARC.Tables.PSData
public import IntegralARC.Tables.PSLab
public meta import IntegralARC.Meta.Rows

/-! # Rows of the labels and of the projections for `S ⊗ P`

The outer complex is the successor. Its cells, matrices and differential are those of `PSData`. -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean in
run_elab do
  let src := include_str "Data/spLab.json"
  IntegralARC.Reify.buildRows `IntegralARC.Tables.SPO 29 src

open Lean IntegralARC.Reify in
run_elab do
  let nat := mkConst ``Nat
  addFn `IntegralARC.Tables.SPO.vt (mkForall `a .default nat nat) (raFun nat
    (#[0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 6, 7, 7, 7].map mkRawNatLit)) .opaque

namespace IntegralARC.Tables.SPO

open IntegralARC.Kernel IntegralARC.Kernel.LetterSys

/-- The outer data. -/
noncomputable def o : OData where
  no := 29
  nl := 121
  lc := PS.pos
  dl := PSO.o.dl
  dgl := PSO.o.dgl
  src := PSO.o.src
  tgt := PSO.o.tgt
  N := PS.M
  δ b := MSd.tab b
  dgo := PS.dg
  vt := vt
  bs := PS.base
  π := π
  F := F

end IntegralARC.Tables.SPO
