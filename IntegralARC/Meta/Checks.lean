/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Meta.Table
public meta import IntegralARC.Meta.Table

/-! # Families of kernel checks -/

public meta section

open Lean Meta

namespace IntegralARC.Reify

open IntegralARC.Kernel

private def checkTy (b : Name) (i : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) (mkApp (mkConst b) i) (mkConst ``Bool.true)

/-- Prove `b i = true` by evaluation for the `i < N` with `i % n = r`. -/
def checkFam (b : Name) (N r n : Nat) : MetaM Unit := do
  let tt := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  for i in List.range N do
    if i % n == r then addThm (b ++ .mkSimple s!"chk{i}") (checkTy b (mkRawNatLit i)) tt

/-- Put the checks `b i` with `i < N` together. -/
def finishFam (b : Name) (N : Nat) : MetaM Unit := do
  let v := mkAll (mkLambda `i .default (mkConst ``Nat) (checkTy b (.bvar 0))) (fun i => mkConst (b ++ .mkSimple s!"chk{i}")) 0 N
  addThm (b ++ `all) (← inferType v) v

end IntegralARC.Reify
