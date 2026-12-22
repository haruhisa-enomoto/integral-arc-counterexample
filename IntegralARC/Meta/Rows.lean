/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.UnionLadder
public import IntegralARC.Meta.Steps
public meta import IntegralARC.Meta.Steps

/-! # Reading rows

`buildRows` reads the rows of the labels and of the projections, and the lists of letters that are
replaced in the checks. -/

public meta section

namespace IntegralARC.Reify

open Lean Meta IntegralARC.Kernel IntegralARC.WordPoly

/-- Add `nm.F`, `nm.π : ℕ → SRow` and `nm.us : ℕ → List ℕ`; the last one at `k * no + i`. -/
def buildRows (nm : Name) (no : Nat) (src : String) : MetaM Unit := do
  let j ← jGet (Json.parse src)
  let nat := mkConst ``Nat; let polyT := mkConst ``WordPoly.Poly
  let list (t : Expr) (xs : Array Expr) := xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) t x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) t)
  let pT := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) nat polyT
  let row (x : Json) : MetaM Expr := do
    let ts ← (← jGet x.getArr?).mapM fun (t : Json) => do
      let t ← jGet t.getArr?
      return mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) nat polyT (mkRawNatLit (← jGet t[0]!.getNat?)) (← polyJ t[1]!)
    return list pT ts
  let rT := mkApp (mkConst ``List [Level.zero]) pT
  let fn (s : Name) (t : Expr) (xs : Array Expr) :=
    addFn (nm ++ s) (mkForall `a .default nat t) (raFun t xs) .opaque
  let F ← (← getA j "F").mapM row
  fn `F rT F
  fn `π rT (← (← getA j "pi").mapM row)
  let lT := mkApp (mkConst ``List [Level.zero]) nat
  let mut us := Array.replicate (F.size * no) (list nat #[])
  for x in ← getA j "us" do
    let t ← jGet (x : Json).getArr?
    us := us.set! ((← jGet t[0]!.getNat?) * no + (← jGet t[1]!.getNat?)) (list nat (← nats (← jGet t[2]!.getArr?)))
  fn `us lT us

end IntegralARC.Reify
