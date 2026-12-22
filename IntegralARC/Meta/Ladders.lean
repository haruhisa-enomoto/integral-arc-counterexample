/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.UnionLadder
public import IntegralARC.Meta.Steps
public meta import IntegralARC.Meta.Steps

/-! # Reading a ladder

`buildLadder` reads prepared steps and adds the long table, the steps, and one kernel check for each
step, as needed by `Ladder.climb`. The prepared steps are not trusted. -/

public meta section

namespace IntegralARC.Reify

open Lean Meta IntegralARC.Kernel IntegralARC.WordPoly

/-- `f` is a function given by the literal `xs`. -/
private def fnOf (t : Expr) (xs : Array Expr) : Expr :=
  if xs.isEmpty then mkLambda `a .default (mkConst ``Nat) (mkApp (mkConst ``List.nil [Level.zero]) t) else raFun t xs

/-- Arguments of the checks of the step `i`. -/
private def checkArgs (nm : Name) (T : Expr) (nt : Nat) (i : Expr) : Array Expr :=
  let st (i : Expr) := mkApp (mkConst (nm ++ `st)) i
  #[mkConst (nm ++ `S), mkConst (nm ++ `E), T, mkRawNatLit nt, st i, st (mkNatAdd i (mkRawNatLit 1)),
    mkApp (mkConst (nm ++ `step)) i]

private def isTrue (b : Expr) : Expr := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) b (mkConst ``Bool.true)

private def trueRfl : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Number of parts of the check of every step. -/
private def partNums (nm : Name) : MetaM (Array Nat) := do
  (← leaves (nm ++ `step)).mapM fun s => do
    let some v := (← getConstInfo s.constName!).value? | throwError "no value"
    if v.isAppOf ``LetterSys.Step.val then return 1
    return (← leaves v.getAppArgs[3]!.constName!).size + 1

/-- Check the parts of the first `top` steps whose number is `r` modulo `n`. The pairs (step, part) in `skip`
are left out. -/
def checkLadder (nm : Name) (T : Expr) (nt r n : Nat) (top : Option Nat := none) (skip : List (Nat × Nat) := []) :
    MetaM Unit := do
  let ks ← partNums nm
  let ks := ks.extract 0 (top.getD ks.size)
  let mut c := 0
  for i in List.range ks.size do
    for j in List.range ks[i]! do
      if c % n == r && !skip.contains (i, j) then
        addThm (nm ++ .mkSimple s!"chk{i}_{j}")
          (isTrue (mkAppN (mkConst ``LetterSys.Step.okPart) ((checkArgs nm T nt (mkRawNatLit i)).push (mkRawNatLit j)))) trueRfl
      c := c + 1

/-- Put the checks of the steps `lo, …, top - 1` together, in the theorem `nm.out`. -/
def finishLadder (nm : Name) (T : Expr) (nt : Nat) (top : Option Nat := none) (lo : Nat := 0) (out : Name := `all) :
    MetaM Unit := do
  let ks ← partNums nm
  let ks := ks.extract 0 (top.getD ks.size)
  let nat := mkConst ``Nat
  for i in [lo:ks.size] do
    let a := checkArgs nm T nt (mkRawNatLit i)
    let P := mkLambda `j .default nat (isTrue (mkAppN (mkConst ``LetterSys.Step.okPart) (a.push (.bvar 0))))
    let N := if ks[i]! == 1 then 2 else ks[i]!
    let h := mkAll P (fun j => if j < ks[i]! then mkConst (nm ++ .mkSimple s!"chk{i}_{j}") else trueRfl) 0 N
    addThm (nm ++ .mkSimple s!"chk{i}") (isTrue (mkAppN (mkConst ``LetterSys.Step.okAt) a))
      (mkAppN (mkConst ``LetterSys.Step.okAt_of_parts) (a ++ #[mkRawNatLit N, trueRfl, h]))
  let P := mkLambda `i .default nat (isTrue (mkAppN (mkConst ``LetterSys.Step.okAt) (checkArgs nm T nt (.bvar 0))))
  let v := mkAll P (fun i => mkConst (nm ++ .mkSimple s!"chk{i}")) lo ks.size
  addThm (nm ++ out) (← inferType v) v

/-- Put the first `N` parts of the check of the step `i` together, in the theorem `nm.parts`. -/
def finishParts (nm : Name) (T : Expr) (nt i N : Nat) : MetaM Unit := do
  let P := mkLambda `j .default (mkConst ``Nat)
    (isTrue (mkAppN (mkConst ``LetterSys.Step.okPart) ((checkArgs nm T nt (mkRawNatLit i)).push (.bvar 0))))
  let v := mkAll P (fun j => mkConst (nm ++ .mkSimple s!"chk{i}_{j}")) 0 N
  addThm (nm ++ `parts) (← inferType v) v

/-- Add the ladder `nm` over the table `S0 : LetterSys` with `n0` letters and values `E0 : Vals`, as
used in `checkLadder`. -/
def buildLadder (nm : Name) (S0 E0 : Expr) (src : String) : MetaM Unit := do
  let j ← jGet (Json.parse src)
  let nat := mkConst ``Nat; let int := mkConst ``Int; let polyT := mkConst ``WordPoly.Poly
  let fnTy (t : Expr) := mkForall `a .default nat t
  let list (t : Expr) (xs : Array Expr) := xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) t x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) t)
  addFn (nm ++ `deg) (fnTy int) (raFun int (← ints (← getA j "deg"))) .opaque
  addFn (nm ++ `l) (fnTy nat) (raFun nat (← nats (← getA j "l"))) .opaque
  addFn (nm ++ `r) (fnTy nat) (raFun nat (← nats (← getA j "r"))) .opaque
  addFn (nm ++ `D) (fnTy polyT) (raFun polyT (← (← getA j "D").mapM polyJ)) .opaque
  let names ← (← getA j "names").mapM fun (x : Json) => jGet x.getStr?
  addFn (nm ++ `names) (mkApp (mkConst ``List [Level.zero]) (mkConst ``String)) (toExpr names.toList) .opaque
  let S := mkAppN (mkConst ``LetterSys.mk) ((#[`deg, `l, `r, `D].map fun s => mkConst (nm ++ s)).push
    (mkApp (mkConst ``LetterSys.T) S0))
  addFn (nm ++ `S) (mkConst ``LetterSys) S .abbrev
  let S := mkConst (nm ++ `S)
  let tt := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let isT (b : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) b (mkConst ``Bool.true)
  let n0 ← getN j "n0"
  let part (c : Expr) := isT (mkApp4 (mkConst ``LetterSys.agreePart) S0 S (mkRawNatLit n0) c)
  let m := (n0 + 99) / 100
  for c in [0:m] do addThm (nm ++ .mkSimple s!"agree{c}") (part (mkRawNatLit c)) tt
  addThm (nm ++ `agree) (isT (mkApp3 (mkConst ``LetterSys.agreeZ) S0 S (mkRawNatLit n0)))
    (mkAppN (mkConst ``LetterSys.agreeZ_of_parts) #[S0, S, mkRawNatLit n0, mkRawNatLit m, tt,
      mkAll (mkLambda `c .default nat (part (.bvar 0))) (fun c => mkConst (nm ++ .mkSimple s!"agree{c}")) 0 m])
  -- values of the new letters
  let opT := mkApp (mkConst ``Option [Level.zero]) polyT
  let none' := mkApp (mkConst ``Option.none [Level.zero]) polyT
  let mut vals := Array.replicate (names.size - n0 + 1) none'
  let steps ← getA j "steps"
  let mut ss : Array Expr := #[]
  let mut sts : Array Nat := #[]
  for s in steps do
    let n ← getN s "n"
    let kind ← jGet ((← getJ s "kind").getStr?)
    let nm' := nm ++ .mkSimple s!"s{ss.size}"
    let e ← if kind == "val" then do
        let p ← polyJ (← getJ s "P")
        addFn (nm' ++ `P) polyT p .opaque
        vals := vals.set! (n - n0) (mkApp2 (mkConst ``Option.some [Level.zero]) polyT (mkConst (nm' ++ `P)))
        pure <| mkApp2 (mkConst ``LetterSys.Step.val) (mkConst (nm' ++ `P)) (list nat (← nats (← getA s "us")))
      else do
        let X ← (← getA s "X").mapM polyJ
        let us ← (← getA s "us").mapM fun (x : Json) => return list nat (← nats (← jGet x.getArr?))
        addFn (nm' ++ `X) (fnTy polyT) (raFun polyT X) .opaque
        pure <| mkAppN (mkConst (if kind == "row" then ``LetterSys.Step.row else ``LetterSys.Step.col))
          #[mkRawNatLit (← getN s "t"), intLitE (← jGet ((← getJ s "m").getInt?)), mkRawNatLit (← getN s "v"),
            mkConst (nm' ++ `X), raFun (mkApp (mkConst ``List [Level.zero]) nat) us]
    addFn nm' (mkConst ``LetterSys.Step) e .abbrev
    ss := ss.push (mkConst nm')
    sts := sts.push n
  sts := sts.push names.size
  addFn (nm ++ `new) (fnTy opT) (raFun opT vals) .opaque
  addFn (nm ++ `E) (fnTy opT) (mkApp3 (mkConst ``LetterSys.glue) (mkRawNatLit n0) E0 (mkConst (nm ++ `new))) .abbrev
  addFn (nm ++ `step) (fnTy (mkConst ``LetterSys.Step)) (raFun (mkConst ``LetterSys.Step) ss) .opaque
  addFn (nm ++ `st) (fnTy nat) (raFun nat (sts.map mkRawNatLit)) .opaque

/-- Read a list of lists of polynomials and add the functions `nm.q0, nm.q1, … : ℕ → Poly`. -/
def addPolys (nm : Name) (src : String) : MetaM Unit := do
  let polyT := mkConst ``WordPoly.Poly
  let xss ← jGet ((← jGet (Json.parse src)).getArr?)
  for h : i in [0:xss.size] do
    let ps ← (← jGet xss[i].getArr?).mapM polyJ
    addFn (nm ++ .mkSimple s!"q{i}") (mkForall `a .default (mkConst ``Nat) polyT) (raFun polyT ps) .opaque

end IntegralARC.Reify
