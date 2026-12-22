/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Meta.Rows
public import IntegralARC.Tables.PSData
public import IntegralARC.Tables.MP
public import IntegralARC.Tables.MPd
public import IntegralARC.Tables.Labels
public import IntegralARC.ProjectiveLine.TwoSided
public meta import IntegralARC.Meta.Rows

/-! # Rows of the labels and of the projections for `P ⊗ S`: the data -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean in
run_elab do
  let src := include_str "Data/psLab.json"
  IntegralARC.Reify.buildRows `IntegralARC.Tables.PSO 35 src

open Lean IntegralARC.Reify in
run_elab do
  let nat := mkConst ``Nat
  let fn (nm : Name) (t : Expr) (xs : Array Expr) :=
    addFn (`IntegralARC.Tables.PSO ++ nm) (mkForall `a .default nat t) (raFun t xs) .opaque
  fn `base nat (#[525, 527, 525, 525, 526, 526, 526, 526, 526, 526, 526, 529, 529, 529, 530, 530, 526, 526, 526, 526, 526, 526, 526, 526, 526, 526, 529, 529, 530, 526, 528, 529, 529, 530, 529].map mkRawNatLit)
  fn `vt nat (#[0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 6, 6, 6, 7].map mkRawNatLit)
  fn `dg (mkConst ``Int) (#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -2, 0, 0, 0, 0, -1, 0].map intLitE)

namespace IntegralARC.Tables.PSO

open IntegralARC.Kernel IntegralARC.Kernel.LetterSys

/-- Records of the labels; the label `120` is `η`. -/
def sl (a : ℕ) (f : ℕ → ℕ) (e : ℕ) : ℕ := if a < 120 then f (8 + a) else e

/-- The labels, the predecessor, the projections and the rows of the labels. -/
noncomputable def o : OData where
  no := 35
  nl := 121
  lc k := if k < 120 then 8 + k else 254
  dl k := if k < 120 then rename (· - 8) (L.D (8 + k)) else [(1, [51]), (-1, [50])]
  dgl k := if k < 120 then L.deg (8 + k) else -1
  src k := sl k L.r 5
  tgt k := sl k L.l 4
  N k b := MP.tab (k * 35 + b)
  δ b := MPd.tab b
  dgo := dg
  vt := vt
  bs := base
  π := π
  F := F

end IntegralARC.Tables.PSO
