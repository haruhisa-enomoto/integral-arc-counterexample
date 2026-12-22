/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.WordExpr
public import IntegralARC.ProjectiveLine.LetterSpecs
public meta import Lean.Elab.Command
public meta import Mathlib.Util.AtomM

/-! # Reification of ring expressions

`reify e` builds a code `w : WE` and a proof of `e = w.den ρ`, where `ρ` is a table of letters.
Everything is checked by the kernel; nothing here is trusted. Definitions, matches and matrix
entries are unfolded by definitional equality, finite sums are written out, and the other steps use
the lemmas of `Kernel/WordExpr.lean`. -/

public meta section

namespace IntegralARC.Reify

open Lean Meta IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti
  TauCeti.PathAlgebra IntegralARC.WordPoly

/-- Integer polynomials in coded letters, as computed by the elaborator. -/
abbrev MPoly := Std.HashMap (List Nat) Int

/-- A ring map `φ` together with its proof of `WE.RH`. `dom` is the source type with its ring. -/
structure Ctx where
  φ : Expr
  hφ : Expr
  dom : Expr
  inst : Expr
  key : Nat
  deriving Inhabited

/-- Result of a reification: code, proof of `φ x = w.den ρ`, and whether the code is `zero`. -/
structure Res where
  w : Expr
  pf : Expr
  z : Bool
  deriving Inhabited

structure Env where
  A : Expr
  inst : Expr
  u : Level
  ρ : Expr
  /-- letter codes by name -/
  code : Std.HashMap String Nat
  /-- rewriting rules for atoms: name ↦ proof of `x = y` as a function of nothing -/
  defs : Std.HashMap String (Expr × Expr) := {}
  /-- constants kept as atoms -/
  stop : List Name := []
  /-- new letters are added on demand -/
  grow : Bool := false
  /-- code and proof for `B.d x` -/
  dHook : Option (Expr → MetaM Res) := none
  /-- prefix removed from names -/
  pre : String := "W."

structure St where
  memo : Std.HashMap (Nat × Expr) Res := {}
  lists : Std.HashMap Expr (List Expr × Expr × Expr) := {}
  ctxs : Std.HashMap Nat Ctx := {}
  code : Std.HashMap String Nat := {}
  exprs : Array (String × Expr) := #[]

abbrev M := ReaderT Env (StateRefT St MetaM)

/-- String of a constructor-like index. -/
partial def idxStr (e : Expr) : MetaM String := do
  let e ← whnf e
  if let some n ← (try getNatValue? e catch _ => pure none) then return toString n
  match e.getAppFn with
  | .const n _ =>
    if n == ``Fin.mk then
      let v ← whnf e.appFn!.appArg!
      if let some k ← (evalNat v).run then return toString k
      return toString (← ppExpr e)
    if n == ``Subtype.mk then return ← idxStr (e.getAppArgs[2]!)
    let args := e.getAppArgs
    match ← getConstInfo n with
    | .ctorInfo ci =>
      let ss ← (args.extract ci.numParams args.size).toList.mapM fun x => (idxStr x : MetaM String)
      let nm := n.getString!
      return if ss.isEmpty then nm else nm ++ "_" ++ "_".intercalate ss
    | _ => return toString (← ppExpr e)
  | _ => return toString (← ppExpr e)

def evalDec (c inst : Expr) : MetaM Bool := do
  let r ← withTransparency .all (whnf (mkApp2 (mkConst ``Decidable.decide) c inst))
  if r.isConstOf ``Bool.true then return true
  if r.isConstOf ``Bool.false then return false
  throwError "cannot decide {c}"

/-- All elements of a finite index type. -/
partial def elems (ty : Expr) : MetaM (List Expr) := do
  let ty ← whnf ty
  match ty.getAppFnArgs with
  | (``Fin, #[n]) =>
    let some k ← (evalNat (← whnf n)).run | throwError "fin {n}"
    (List.range k).mapM fun i => mkAppOptM ``OfNat.ofNat #[ty, mkRawNatLit i, none]
  | (``Subtype, #[a, p]) =>
    let mut out := []
    for x in ← elems a do
      let c := (mkApp p x).headBeta
      let inst ← synthInstance (← mkAppM ``Decidable #[c])
      if ← evalDec c inst then
        let pf := mkApp3 (mkConst ``of_decide_eq_true) c inst (← mkEqRefl (mkConst ``Bool.true))
        out := out ++ [← mkAppOptM ``Subtype.mk #[a, p, x, pf]]
    return out
  | (``Prod, #[a, b]) =>
    let mut out := []
    for x in ← elems a do for y in ← elems b do out := out ++ [← mkAppM ``Prod.mk #[x, y]]
    return out
  | (``PUnit, _) => return [mkConst ``PUnit.unit [1]]
  | (``Unit, _) => return [mkConst ``Unit.unit]
  | (n, _) =>
    let .inductInfo ii ← getConstInfo n | throwError "elems {ty}"
    let mut out := []
    for c in ii.ctors do
      let rec go (ct acc : Expr) : MetaM (List Expr) := do
        match ct with
        | .forallE _ d b _ =>
          let mut o := []
          for x in ← elems d do o := o ++ (← go (b.instantiate1 x) (mkApp acc x))
          return o
        | _ => return [acc]
      out := out ++ (← go (← inferType (mkConst c)) (mkConst c))
    return out

def sameIdx (a b : Expr) : MetaM Bool := return (← idxStr a) == (← idxStr b)

def natE (n : Expr) : MetaM Nat := do
  match ← (evalNat (← whnf n)).run with
  | some k => return k
  | none => throwError "natE {n}"

partial def evalInt (e : Expr) : MetaM Int := do
  match e.getAppFnArgs with
  | (``Units.val, #[_, _, u]) =>
    match u.getAppFnArgs with
    | (``Int.negOnePow, #[n]) => return if (← evalInt n) % 2 == 0 then 1 else -1
    | (``OfNat.ofNat, _) => return 1
    | (``Neg.neg, #[_, _, x]) => return - (← evalInt (← mkAppM ``Units.val #[x]))
    | _ => throwError "unit {u}"
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← evalInt a) + (← evalInt b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return (← evalInt a) - (← evalInt b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return (← evalInt a) * (← evalInt b)
  | (``Neg.neg, #[_, _, a]) => return - (← evalInt a)
  | _ =>
    let w ← withTransparency .all (whnf e)
    match w.getAppFnArgs with
    | (``Int.ofNat, #[n]) => return ((← natE n) : Int)
    | (``Int.negSucc, #[n]) => return -((← natE n) : Int) - 1
    | _ =>
      if let some k ← getIntValue? w then return k
      throwError "evalInt {e} ~> {w}"

def weC (n : Name) : Expr := mkConst (``WE ++ n)

/-- `WE.lem (A) [Ring A] (A') [Ring A'] {φ} {ρ} ..`. The implicit arguments are given in order. -/
def lem (c : Ctx) (n : Name) (args : Array Expr) : M Expr := do
  let E ← read
  return mkAppN (mkConst (``WE ++ n) [Level.zero, Level.zero]) (#[E.A, E.inst, c.dom, c.inst, c.φ, E.ρ] ++ args)

/-- `WE.r_def`, which does not take the ring structure of the source. -/
def rdef (c : Ctx) (x w y pf h : Expr) : M Expr := do
  let E ← read
  return mkAppN (mkConst ``WE.r_def [Level.zero, Level.zero]) #[E.A, E.inst, c.dom, c.φ, E.ρ, x, w, y, pf, h]

def appφ (c : Ctx) (x : Expr) : Expr := (mkApp c.φ x).headBeta

/-- Write structure projections with projection functions. -/
def refold (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let .proj S i x := e | return .continue
    let some si := getStructureInfo? (← getEnv) S | return .continue
    let some f := si.getProjFn? i | return .continue
    let t ← whnf (← inferType x)
    return .done (mkAppN (mkConst f t.getAppFn.constLevels!) (t.getAppArgs.push x)))

def atomName (e : Expr) : M String := do
  let E ← read
  let args := e.getAppArgs
  match e.getAppFn with
  | .const n _ =>
    if let some pi ← getProjectionFnInfo? n then
      let a := (← ppExpr (← refold args[pi.numParams]!)).pretty.replace "\n" " "
      let a := if a.startsWith E.pre then (a.drop E.pre.length).toString else a
      let r ← (args.extract (pi.numParams + 1) args.size).toList.mapM fun x => (idxStr x : MetaM String)
      return a ++ "." ++ n.getString! ++ (if r.isEmpty then "" else "[" ++ ",".intercalate r ++ "]")
    else
      let mut r := []
      for x in args do
        let t ← whnf (← inferType x)
        if t.isSort || t.isAppOf ``CommRing then continue
        if t.isAppOf ``Fin || t.isAppOf `IntegralARC.ProjectiveLine.PredIdx || t.isAppOf ``SuccIdx || t.isAppOf ``Subtype ||
            t.isAppOf `IntegralARC.ProjectiveLine.PredRm1Idx || t.isAppOf ``PUnit then
          r := r ++ [← idxStr x]
      return n.getString! ++ (if r.isEmpty then "" else "[" ++ ",".intercalate r ++ "]")
  | _ => return (← ppExpr e).pretty.replace "\n" " "

/-- Fields of structures that do not reduce, with the lemma giving their value. The lemma takes the
arguments of the structure. Names of the predecessor are quoted without a check; `Meta/TableV.lean`
checks them. -/
def fieldRules : List (Name × Name × Name) := [
  (`IntegralARC.ProjectiveLine.PNullAt.h₁, `IntegralARC.ProjectiveLine.a2Diff5', `IntegralARC.ProjectiveLine.a2Diff5'_h₁), (`IntegralARC.ProjectiveLine.PNullAt.h₁, `IntegralARC.ProjectiveLine.b2Diff5', `IntegralARC.ProjectiveLine.b2Diff5'_h₁),
  (`IntegralARC.ProjectiveLine.PNullAt.h₁, `IntegralARC.ProjectiveLine.c3Diff5', `IntegralARC.ProjectiveLine.c3Diff5'_h₁)]

/-- Name of the image of a generator of the path algebra under an algebra map. -/
def labName? (e : Expr) : MetaM (Option String) := do
  let (``DFunLike.coe, #[_, _, _, _, _, a]) := e.getAppFnArgs | return none
  match a.getAppFnArgs with
  | (``pA, args) =>
    for a in args do
      if (← inferType a).isConstOf ``P1Label then return some (← idxStr a)
    return none
  | (``eP1, args) => return some ("e" ++ (← idxStr args[args.size - 1]!))
  | (``aEta, _) => return some "eta"
  | _ => return none

mutual
/-- Code and proof for the value of `x` under `c.φ`. -/
partial def go (c : Ctx) (x : Expr) : M Res := do
  let x := (← instantiateMVars x).consumeMData.headBeta
  if let some r := (← get).memo[(c.key, x)]? then return r
  let r ← goCore c x
  modify fun st => { st with memo := st.memo.insert (c.key, x) r }
  return r

/-- A letter. -/
partial def letter (c : Ctx) (s : String) (x : Expr) : M Res := do
  let E ← read
  if let some (pf, y) := E.defs[s]? then
    let r ← go c y
    return { r with pf := ← rdef c x r.w y pf r.pf }
  let v := appφ c x
  let n ← match E.code[s]? with
    | some n => pure n
    | none => match (← get).code[s]? with
      | some n => pure n
      | none =>
        unless E.grow do throwError "unknown letter {s}"
        let n := (← get).exprs.size
        modify fun st => { st with code := st.code.insert s n, exprs := st.exprs.push (s, v) }
        pure n
  return ⟨mkApp (weC `at) (mkRawNatLit n), mkApp2 (mkConst ``Eq.refl [(Level.succ .zero)]) E.A v, false⟩

partial def zero (c : Ctx) : M Res := return ⟨weC `zero, ← lem c `r_zero #[c.hφ], true⟩

partial def bin (c : Ctx) (x y : Expr) (a b : Res) (f fxz fzx : Name) (op : Name) : M Res := do
  if b.z then return ⟨a.w, ← lem c fxz #[x, y, a.w, c.hφ, a.pf, b.pf], a.z⟩
  if a.z then
    let w := if op == `sub then mkApp (weC `neg) b.w else b.w
    return ⟨w, ← lem c fzx #[x, y, b.w, c.hφ, a.pf, b.pf], false⟩
  return ⟨mkApp2 (weC op) a.w b.w, ← lem c f #[x, y, a.w, b.w, c.hφ, a.pf, b.pf], false⟩

partial def prod (c : Ctx) (x y : Expr) : M Res := do
  -- a matrix entry times zero must not introduce a letter
  if x.consumeMData.headBeta.isAppOf ``TwistEnd.val then
    let st ← get
    let b? ← try pure (some (← go c y)) catch _ => pure none
    if let some b := b? then
      if b.z then return ⟨weC `zero, ← lem c `r_mulz #[y, c.hφ, x, b.pf], true⟩
    -- and the other factor must not introduce one when the entry is zero
    let st' ← get
    set { st with ctxs := st'.ctxs, lists := st'.lists }
    let a ← go c x
    if a.z then return ⟨weC `zero, ← lem c `r_zmul #[x, c.hφ, y, a.pf], true⟩
  let a ← go c x
  if a.z then return ⟨weC `zero, ← lem c `r_zmul #[x, c.hφ, y, a.pf], true⟩
  let b ← go c y
  if b.z then return ⟨weC `zero, ← lem c `r_mulz #[y, c.hφ, x, b.pf], true⟩
  return ⟨mkApp2 (weC `mul) a.w b.w, ← lem c `r_mul #[x, y, a.w, b.w, c.hφ, a.pf, b.pf], false⟩

/-- `∑ i : ι, f i` -/
partial def sum (c : Ctx) (ι fin f : Expr) : M Res := do
  let (es, L, hL) ← match (← get).lists[ι]? with
    | some r => pure r
    | none =>
      let es ← elems ι
      let L ← mkListLit ι es
      let P ← mkAppM ``And #[← mkAppM ``List.Nodup #[L],
        ← withLocalDeclD `i ι fun i => do mkForallFVars #[i] (← mkAppM ``Membership.mem #[L, i])]
      let hL ← mkDecideProof P
      let hL ← mkAuxLemma [] (← instantiateMVars P) (← instantiateMVars hL)
        |> fun k => do return mkConst (← k)
      modify fun st => { st with lists := st.lists.insert ι (es, L, hL) }
      pure (es, L, hL)
  let E ← read
  let ls (l : Expr) := mkAppN (mkConst ``WE.lsum [Level.zero, Level.zero]) #[c.dom, c.inst, ι, f, l]
  let mut r ← zero c
  let mut l := mkApp (mkConst ``List.nil [Level.zero]) ι
  for e in es.reverse do
    let x := (mkApp f e).headBeta
    let a ← go c x
    r ← bin c x (ls l) a r `r_add `r_addz `r_zadd `add
    l := mkApp3 (mkConst ``List.cons [Level.zero]) ι e l
  return ⟨r.w, mkAppN (mkConst ``WE.r_sum [Level.zero, Level.zero, Level.zero])
    #[E.A, E.inst, c.dom, c.inst, c.φ, E.ρ, r.w, ι, fin, L, hL, f, r.pf], r.z⟩

partial def goCore (c : Ctx) (x : Expr) : M Res := do
  if let .letE _ _ v b _ := x then return ← go c (b.instantiate1 v)
  match x.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => bin c a b (← go c a) (← go c b) `r_add `r_addz `r_zadd `add
  | (``HSub.hSub, #[_, _, _, _, a, b]) => bin c a b (← go c a) (← go c b) `r_sub `r_subz `r_zsub `sub
  | (``Neg.neg, #[_, _, a]) =>
    let r ← go c a
    if r.z then return ⟨r.w, ← lem c `r_negz #[a, c.hφ, r.pf], true⟩
    return ⟨mkApp (weC `neg) r.w, ← lem c `r_neg #[a, r.w, c.hφ, r.pf], false⟩
  | (``HMul.hMul, #[_, _, _, _, a, b]) => prod c a b
  | (``HSMul.hSMul, #[_, _, _, _, z, a]) =>
    let r ← go c a
    if r.z then return ⟨r.w, ← lem c `r_zsz #[a, c.hφ, z, r.pf], true⟩
    let k ← evalInt z
    let k' := toExpr k
    let hz := mkApp2 (mkConst ``Eq.refl [(Level.succ .zero)]) (mkConst ``Int) z
    if k == 0 then throwError "zero scalar"
    return ⟨mkApp2 (weC `zs) k' r.w, ← lem c `r_zs #[a, r.w, c.hφ, z, k', hz, r.pf], false⟩
  | (``OfNat.ofNat, #[_, n, _]) =>
    if n == mkRawNatLit 0 then zero c else throwError "numeral {x}"
  | (``Finset.sum, #[ι, _, _, s, f]) =>
    let .app (.app (.const ``Finset.univ _) _) fin := s | throwError "sum over {s}"
    sum c ι fin f
  | (``ite, #[_, p, i, a, b]) => if ← evalDec p i then go c a else go c b
  | (``dite, #[_, p, i, a, b]) =>
    if ← evalDec p i then
      go c (mkApp a (mkApp3 (mkConst ``of_decide_eq_true) p i (← mkEqRefl (mkConst ``Bool.true)))).headBeta
    else go c (mkApp b (mkApp3 (mkConst ``of_decide_eq_false) p i (← mkEqRefl (mkConst ``Bool.false)))).headBeta
  | (``DFunLike.coe, #[_, _, _, _, f, a]) =>
    if f.getAppFn.isConstOf ``DifferentialGradedAlgebra.d then
      if let some h := (← read).dHook then return ← h a
      let s ← do
        let mut a := a
        let mut n := 0
        -- unfold to an atom
        repeat
          n := n + 1
          if n > 50 then throwError "d of {a}"
          if let (``TwistEnd.val, _) := a.getAppFnArgs then break
          if (← labName? a).isSome then break
          if let some pi ← getProjectionFnInfo? a.getAppFn.constName! then
            let st' ← withTransparency .all (whnf a.getAppArgs[pi.numParams]!)
            unless st'.getAppFn.isConst && (← isCtor st') do break
          if (← read).stop.contains a.getAppFn.constName! then break
          let some a' ← unfoldDefinition? a | throwError "d of {a}"
          a := (← whnfCore a')
        match a.getAppFnArgs with
        | (``TwistEnd.val, args) => valName args
        | _ => match ← labName? a with
          | some s => pure s
          | none => atomName a
      letter c ("d:" ++ s) x
    else
      -- a ring map: compose
      if c.key != 0 then throwError "nested map {f}"
      let A' ← inferType a
      let φ := Expr.lam `x A' (mkAppN x.getAppFn ((x.getAppArgs.pop).push (.bvar 0))) .default
      go (← mkCtx φ A') a
  | (``pA, args) =>
    let mut s := ""
    for a in args do
      if (← inferType a).isConstOf ``P1Label then s ← idxStr a
    letter c s x
  | (``eP1, args) => letter c ("e" ++ (← idxStr args[args.size - 1]!)) x
  | (``TwistEnd.val, args) => matE c args
  | (n, args) =>
    if n == .anonymous then throwError "head {x}"
    if (← read).stop.contains n then return ← letter c (← atomName x) x
    if n == ``aEta then return ← letter c "eta" x
    if let some pi ← getProjectionFnInfo? n then
      if args.size > pi.numParams then
        let s0 := args[pi.numParams]!
        if let some (_, _, th) := fieldRules.find? fun (f, s, _) => f == n && s0.isAppOf s then
          let pf := mkAppN (mkConst th) s0.getAppArgs
          let some (_, _, y) := (← inferType pf).eq? | throwError "rule {th}"
          let r ← go c y
          return { r with pf := ← rdef c x r.w y pf r.pf }
        let st' ← withTransparency .all (whnf s0)
        if st'.getAppFn.isConst && (← isCtor st') then
          let .const k _ := st'.getAppFn | throwError "ctor"
          let .ctorInfo ci ← getConstInfo k | throwError "ctor"
          return ← go c (mkAppN st'.getAppArgs[ci.numParams + pi.i]!
            (args.extract (pi.numParams + 1) args.size)).headBeta
        else return ← letter c (← atomName (mkAppN x.getAppFn (args.set! pi.numParams st'))) x
    let x' ← whnfCore x
    if x' != x then return ← go c x'
    if let some mi ← getMatcherInfo? n then
      -- evaluate numerals in the discriminants
      let mut as := args
      for i in List.range mi.numDiscrs do
        let k := mi.getFirstDiscrPos + i
        if (← whnf (← inferType as[k]!)).isConstOf ``Nat then as := as.set! k (toExpr (← natE as[k]!))
      let x' := mkAppN x.getAppFn as
      let y ← whnfCore x'
      if y != x' then return ← go c y
    if let some x' ← unfoldDefinition? x then return ← go c x'
    letter c (← atomName x) x

partial def isCtor (e : Expr) : MetaM Bool := do
  match e.getAppFn with
  | .const n _ => return (← getConstInfo n).isCtor
  | _ => return false

/-- The ring map given by a lambda term. -/
partial def mkCtx (φ A' : Expr) : M Ctx := do
  let E ← read
  let inst ← synthInstance (mkApp (mkConst ``Ring [Level.zero]) A')
  let P := mkAppN (mkConst ``WE.RH [Level.zero, Level.zero]) #[E.A, E.inst, A', inst, φ]
  let key := φ.hash.toNat + 1
  if let some c := (← get).ctxs[key]? then return c
  let .lam _ _ b _ := φ | throwError "map {φ}"
  let as := b.getAppArgs
  let pf ← mkExpectedTypeHint (← mkAppM ``WE.RH.of_map #[as[as.size - 2]!]) P
  let c : Ctx := ⟨φ, pf, A', inst, key⟩
  modify fun st => { st with ctxs := st.ctxs.insert key c }
  return c

/-- Name of an entry of a matrix witness. -/
partial def valName (args : Array Expr) : M String := do
  let i := args[args.size - 1]!; let j := args[args.size - 2]!; let m := args[args.size - 3]!
  let some pi ← getProjectionFnInfo? m.getAppFn.constName! | throwError "entry of {m}"
  let a := m.getAppArgs
  let st ← withTransparency .all (whnf a[pi.numParams]!)
  let s := (← ppExpr (← refold st)).pretty
  let pre := (← read).pre
  let s := if s.startsWith pre then (s.drop pre.length).toString else s
  let r ← (a.extract (pi.numParams + 1) a.size).toList.mapM fun x => (idxStr x : MetaM String)
  return s ++ "." ++ m.getAppFn.constName!.getString! ++ "[" ++ ",".intercalate r ++ "](" ++
    (← idxStr j) ++ "|" ++ (← idxStr i) ++ ")"

/-- Entry of a matrix; `args` are the arguments of `TwistEnd.val`. -/
partial def matE (c : Ctx) (args : Array Expr) : M Res := do
  let k := args.size
  let i := args[k - 1]!; let j := args[k - 2]!
  let m := args[k - 3]!.consumeMData.headBeta
  let val (m j i : Expr) : Expr := mkAppN (mkConst ``TwistEnd.val) (((args.set! (k - 3) m).set! (k - 2) j).set! (k - 1) i)
  let x := val m j i
  match m.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    let a := val a j i; let b := val b j i
    bin c a b (← go c a) (← go c b) `r_add `r_addz `r_zadd `add
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    let a := val a j i; let b := val b j i
    bin c a b (← go c a) (← go c b) `r_sub `r_subz `r_zsub `sub
  | (``Neg.neg, #[_, _, a]) =>
    let a := val a j i
    let r ← go c a
    if r.z then return ⟨r.w, ← lem c `r_negz #[a, c.hφ, r.pf], true⟩
    return ⟨mkApp (weC `neg) r.w, ← lem c `r_neg #[a, r.w, c.hφ, r.pf], false⟩
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    let ι ← inferType j
    let f ← withLocalDeclD `l ι fun l => do
      mkLambdaFVars #[l] (mkAppN (mkConst ``HMul.hMul [Level.zero, Level.zero, Level.zero])
        #[c.dom, c.dom, c.dom, mkApp2 (mkConst ``instHMul [Level.zero]) c.dom (← mulInst c), val a j l, val b l i])
    let fin ← synthInstance (mkApp (mkConst ``Fintype [Level.zero]) ι)
    sum c ι fin f
  | (``HSMul.hSMul, #[_, _, _, _, z, a]) =>
    let a := val a j i
    let r ← go c a
    if r.z then return ⟨r.w, ← lem c `r_zsz #[a, c.hφ, z, r.pf], true⟩
    let k ← evalInt z
    let k' := toExpr k
    let hz := mkApp2 (mkConst ``Eq.refl [(Level.succ .zero)]) (mkConst ``Int) z
    return ⟨mkApp2 (weC `zs) k' r.w, ← lem c `r_zs #[a, r.w, c.hφ, z, k', hz, r.pf], false⟩
  | (``OfNat.ofNat, #[_, n, _]) =>
    if n == mkRawNatLit 0 then
      let r ← zero c
      return r
    else throwError "matrix numeral"
  | (``Finset.sum, #[ι, _, _, s, f]) =>
    let .app (.app (.const ``Finset.univ _) _) fin := s | throwError "sum over {s}"
    let f' ← withLocalDeclD `l ι fun l => do mkLambdaFVars #[l] (val (mkApp f l).headBeta j i)
    sum c ι fin f'
  | (``TwistEnd.single, as) => single x as
  | (``DFunLike.coe, #[_, _, _, _, f, a]) =>
    -- entrywise map of matrices: `val (map a) j i = φ (val a j i)` by unfolding
    if c.key != 0 then throwError "nested matrix map {f}"
    let e ← withTransparency .all (whnfCore x)
    if e != x then go c e else
      let some e ← unfoldDefinition? x | throwError "matrix map {f}"
      go c e
  | (n, as) =>
    if n == .anonymous then throwError "matrix {m}"
    if let some pi ← getProjectionFnInfo? n then
      if as.size > pi.numParams then
        let st' ← withTransparency .all (whnf as[pi.numParams]!)
        if st'.getAppFn.isConst && (← isCtor st') then
          let .const k _ := st'.getAppFn | throwError "ctor"
          let .ctorInfo ci ← getConstInfo k | throwError "ctor"
          return ← go c (val (mkAppN st'.getAppArgs[ci.numParams + pi.i]!
            (as.extract (pi.numParams + 1) as.size)).headBeta j i)
        return ← letter c (← valName args) x
    let m' ← whnfCore m
    if m' != m then return ← go c (val m' j i)
    if let some m' ← unfoldDefinition? m then return ← go c (val m' j i)
    throwError "matrix {m}"
where
  mulInst (c : Ctx) : M Expr := do
    synthInstance (mkApp (mkConst ``Mul [Level.zero]) c.dom)
  single (_ : Expr) (as : Array Expr) : M Res := do
    let v := as[as.size - 1]!; let b := as[as.size - 2]!; let a := as[as.size - 3]!
    let i := args[args.size - 1]!; let j := args[args.size - 2]!
    if (← sameIdx j a) && (← sameIdx i b) then
      let T := args[args.size - 4]!
      go c (← mkMul (← mkMul (← mkAppM ``TwistCol.Data.f #[T, a]) v) (← mkAppM ``TwistCol.Data.f #[T, b]))
    else zero c
end

/-- The identity context. -/
def idCtx (A inst : Expr) : Ctx :=
  ⟨.lam `x A (.bvar 0) .default, mkApp2 (mkConst ``WE.RH.id [Level.zero]) A inst, A, inst, 0⟩

end IntegralARC.Reify
