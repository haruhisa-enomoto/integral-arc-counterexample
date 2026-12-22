/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TableSteps
public import IntegralARC.Meta.Table
public meta import IntegralARC.Meta.Table

/-! # Reading extension steps

`buildSteps` reads prepared steps and adds the longer table, its blocks, and the kernel checks
needed by `Good.extend_row`, `Good.extend_col` and `Good.extend_def`. -/

public meta section

namespace IntegralARC.Reify

open Lean Meta IntegralARC.Kernel IntegralARC.WordPoly

/-- Unwrap a result of the JSON library. -/
def jGet {α : Type} (x : Except String α) : MetaM α := match x with
  | .ok a => return a
  | .error e => throwError e

def getJ (j : Json) (s : String) : MetaM Json := jGet (j.getObjVal? s)
def getN (j : Json) (s : String) : MetaM Nat := do jGet ((← getJ j s).getNat?)
def getA (j : Json) (s : String) : MetaM (Array Json) := do jGet ((← getJ j s).getArr?)
def ints (a : Array Json) : MetaM (Array Expr) := a.mapM fun (x : Json) => return intLitE (← jGet x.getInt?)
def nats (a : Array Json) : MetaM (Array Expr) := a.mapM fun (x : Json) => return mkRawNatLit (← jGet x.getNat?)

/-- A polynomial literal in the given order. -/
def polyJ (j : Json) : MetaM Expr := do
  let ts ← (← jGet j.getArr?).mapM fun (t : Json) => do
    let t ← jGet t.getArr?
    return (← (← jGet t[1]!.getArr?).mapM fun (x : Json) => jGet x.getNat?, ← jGet t[0]!.getInt?)
  let nat := mkConst ``Nat; let int := mkConst ``Int
  let W := mkApp (mkConst ``List [Level.zero]) nat
  let T := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) int W
  return ts.foldr (fun (w, c) acc =>
    let we := w.foldr (fun n acc => mkApp3 (mkConst ``List.cons [Level.zero]) nat (mkRawNatLit n) acc)
      (mkApp (mkConst ``List.nil [Level.zero]) nat)
    mkApp3 (mkConst ``List.cons [Level.zero]) T
      (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) int W (intLitE c) we) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) T)

def buildSteps (nm base : Name) (src : String) : MetaM Unit := do
  let j ← jGet (Json.parse src)
  let nat := mkConst ``Nat; let int := mkConst ``Int; let polyT := mkConst ``WordPoly.Poly
  let fnTy (t : Expr) := mkForall `a .default nat t
  addFn (nm ++ `deg) (fnTy int) (raFun int (← ints (← getA j "deg"))) .opaque
  addFn (nm ++ `l) (fnTy nat) (raFun nat (← nats (← getA j "l"))) .opaque
  addFn (nm ++ `r) (fnTy nat) (raFun nat (← nats (← getA j "r"))) .opaque
  addFn (nm ++ `D) (fnTy polyT) (raFun polyT (← (← getA j "D").mapM polyJ)) .opaque
  let names ← (← getA j "names").mapM fun (x : Json) => jGet x.getStr?
  addFn (nm ++ `names) (mkApp (mkConst ``List [Level.zero]) (mkConst ``String)) (toExpr names.toList) .opaque
  let S := mkAppN (mkConst ``LetterSys.free) (#[`deg, `l, `r, `D].map fun s => mkConst (nm ++ s))
  addFn (nm ++ `S) (mkConst ``LetterSys) S .abbrev
  let S0 := mkAppN (mkConst ``LetterSys.free) (#[`deg, `l, `r, `D].map fun s => mkConst (base ++ s))
  let tt := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let isT (b : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) b (mkConst ``Bool.true)
  let n0 ← getN j "n0"
  addThm (nm ++ `agree) (isT (mkApp3 (mkConst ``LetterSys.agree) S0 S (mkRawNatLit n0))) tt
  let closed (m n : Nat) (h : Expr) : MetaM Expr := do
    let v := mkAppN (mkConst ``LetterSys.Closed.step) #[mkRawNatLit n, S, mkRawNatLit m, h, tt, tt]
    let c := nm ++ .mkSimple s!"closed{n}"
    addThm c (mkApp2 (mkConst ``LetterSys.Closed) S (mkRawNatLit n)) v
    return mkConst c
  let mut h ← closed 0 n0 (mkApp (mkConst ``LetterSys.closed_zero) S)
  let mut i := 0
  for s in ← getA j "steps" do
    let n ← getN s "n"
    let kind ← jGet ((← getJ s "kind").getStr?)
    let mut n' := n + 1
    if kind == "def" then
      addFn (nm ++ .mkSimple s!"P{i}") polyT (← polyJ (← getJ s "P")) .opaque
      addThm (nm ++ .mkSimple s!"chk{i}") (isT (mkAppN (mkConst ``LetterSys.checkDef)
        #[S, mkRawNatLit n, mkRawNatLit 64, mkConst (nm ++ .mkSimple s!"P{i}")])) tt
    else
      let p ← getN s "p"; let q ← getN s "q"
      n' := n + p * q
      let mat (t : Name) (w : Nat) : MetaM Expr := do
        let f := raFun polyT (← (← getA s t.getString!).mapM polyJ)
        return mkLambda `j .default nat (mkLambda `i .default nat
          (mkApp f (mkNatAdd (mkNatMul (.bvar 1) (mkRawNatLit w)) (.bvar 0))))
      let K := mkAppN (mkConst ``LetterSys.Block.mk) #[mkRawNatLit p, mkRawNatLit q,
        intLitE (← jGet ((← getJ s "m").getInt?)),
        raFun int (← ints (← getA s "ld")), raFun int (← ints (← getA s "rd")),
        raFun nat (← nats (← getA s "lc")), raFun nat (← nats (← getA s "rc")),
        ← mat `L p, ← mat `R q, ← mat `X q,
        mkLambda `j .default nat (mkLambda `i .default nat (intLitE 1))]
      let kn := nm ++ .mkSimple s!"K{i}"
      addFn kn (mkConst ``LetterSys.Block) K .abbrev
      addThm (nm ++ .mkSimple s!"chk{i}")
        (isT (mkApp3 (mkConst ``LetterSys.Block.check) (mkConst kn) S (mkRawNatLit n))) tt
    h ← closed n n' h
    i := i + 1

end IntegralARC.Reify
