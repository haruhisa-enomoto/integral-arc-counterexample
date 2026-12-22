/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Meta.Reify
public import IntegralARC.ProjectiveLine.LetterSpecs
public meta import IntegralARC.Meta.Reify

/-! # Building letter tables

`buildTable` starts from a list of elements of a DG algebra, finds all letters reached by their
differentials, and adds a literal `LetterSys`, the table of values, and the proof of
`LetterSys.Good`. The search is not trusted: all statements are checked by the kernel. -/

public meta section

namespace IntegralARC.Reify

open Lean Meta IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift TauCeti
  TauCeti.PathAlgebra IntegralARC.WordPoly

/-- Proofs for one letter `x`: `e * x = x`, `x * e' = x`, `x ∈ B.grading d`, and an equation
containing `B.d x`. -/
structure Spec where
  left : Expr
  right : Expr
  mem : Expr
  deq : Expr
  deriving Inhabited

/-- Fields `left`, `right`, `mem` of a specification structure. -/
def ofSpecPf (pf deq : Expr) : MetaM Spec := do
  let t ← whnfR (← inferType pf)
  let .const S _ := t.getAppFn | throwError "spec {t}"
  return ⟨← mkAppM (S ++ `left) #[pf], ← mkAppM (S ++ `right) #[pf], ← mkAppM (S ++ `mem) #[pf], deq⟩

/-- Constants with a specification lemma and a differential lemma taking the same arguments. -/
def rowRules : List (Name × Name × Name) := [
  (`IntegralARC.ProjectiveLine.tInv, `IntegralARC.ProjectiveLine.tInv_spec, `IntegralARC.ProjectiveLine.tInv_d), (`IntegralARC.ProjectiveLine.tHomL, `IntegralARC.ProjectiveLine.tHomL_spec, `IntegralARC.ProjectiveLine.tInv_mul_t),
  (`IntegralARC.ProjectiveLine.tHomR, `IntegralARC.ProjectiveLine.tHomR_spec, `IntegralARC.ProjectiveLine.t_mul_tInv), (`IntegralARC.ProjectiveLine.tHom2, `IntegralARC.ProjectiveLine.tHom2_spec, `IntegralARC.ProjectiveLine.tHom2_d),
  (`IntegralARC.ProjectiveLine.predJ0Row, `IntegralARC.ProjectiveLine.predJ0Row_spec, `IntegralARC.ProjectiveLine.predJ0Row_d), (`IntegralARC.ProjectiveLine.predJ1Row, `IntegralARC.ProjectiveLine.predJ1Row_spec, `IntegralARC.ProjectiveLine.predJ1Row_d),
  (`IntegralARC.ProjectiveLine.iotaDiff1Row, `IntegralARC.ProjectiveLine.iotaDiff1Row_spec, `IntegralARC.ProjectiveLine.iotaDiff1Row_d),
  (`IntegralARC.ProjectiveLine.iotaDiff00Row, `IntegralARC.ProjectiveLine.iotaDiff00Row_spec, `IntegralARC.ProjectiveLine.iotaDiff00Row_d),
  (`IntegralARC.ProjectiveLine.iotaDiff01Row, `IntegralARC.ProjectiveLine.iotaDiff01Row_spec, `IntegralARC.ProjectiveLine.iotaDiff01Row_d),
  (`IntegralARC.ProjectiveLine.iotaDiff0Row, `IntegralARC.ProjectiveLine.iotaDiff0Row_spec, `IntegralARC.ProjectiveLine.iotaDiff0Row_d),
  (`IntegralARC.ProjectiveLine.hDiff1Row, `IntegralARC.ProjectiveLine.hDiff1Row_spec, `IntegralARC.ProjectiveLine.hDiff1Row_d), (`IntegralARC.ProjectiveLine.hDiff0Row, `IntegralARC.ProjectiveLine.hDiff0Row_spec, `IntegralARC.ProjectiveLine.hDiff0Row_d)]

def stopRows : List Name := rowRules.map (·.1) ++ [`IntegralARC.ProjectiveLine.drinRowContract]

def existsConst (n : Name) : MetaM Bool := return (← getEnv).contains n

/-- Specification of a letter from the shape of its value. `D?` is the predecessor data used for the
family `predJ1Row`, whose own arguments do not contain it. -/
def getSpec (D? : Option Expr) (x : Expr) : MetaM Spec := do
  match x.getAppFnArgs with
  | (``DFunLike.coe, #[_, _, _, _, f, a]) =>
    let fargs := f.getAppArgs
    let φ := fargs[fargs.size - 1]!
    match a.getAppFnArgs with
    | (``pA, args) =>
      let l := args[args.size - 2]!; let hl := args[args.size - 1]!
      let g (n : Name) := mkAppM n #[φ, l, hl]
      return ⟨← g ``letterLab_left, ← g ``letterLab_right, ← g ``letterLab_mem, ← g ``letterLab_d⟩
    | (``eP1, args) =>
      let g (n : Name) := mkAppM n #[φ, args[args.size - 1]!]
      return ⟨← g ``letterIdem_mul, ← g ``letterIdem_mul, ← g ``letterIdem_mem, ← g ``letterIdem_d⟩
    | (``aEta, _) =>
      let g (n : Name) := mkAppM n #[φ]
      return ⟨← g ``letterEta_left, ← g ``letterEta_right, ← g ``letterEta_mem, ← g ``letterEta_d⟩
    | _ => throwError "no specification for {x}"
  | (``TwistEnd.val, args) =>
    let i := args[args.size - 1]!; let j := args[args.size - 2]!; let m := args[args.size - 3]!
    let some pi ← getProjectionFnInfo? m.getAppFn.constName! | throwError "no specification for {x}"
    let .str S f := m.getAppFn.constName! | unreachable!
    let as := m.getAppArgs
    let as := as.extract pi.numParams as.size
    let hm ← mkAppM (.str S (f ++ "_mem")) as
    let dn := Name.str S ("d_" ++ f)
    -- families stated one index at a time carry the index in the name
    let hd ← if ← existsConst dn then mkAppM dn as else do
      let k ← idxStr as[as.size - 1]!
      let c1 := Name.str S s!"d_{f}{k}"
      let c := if ← existsConst c1 then c1 else Name.str S s!"d_{f}_{k}"
      mkAppM c (as.extract 0 (as.size - 1))
    return ⟨← mkAppM ``letterEnt_left #[m, j, i], ← mkAppM ``letterEnt_right #[m, j, i],
      ← mkAppM ``letterEnt_mem #[hm, j, i], ← mkAppM ``letterEnt_d #[hm, hd, j, i]⟩
  | (n, args) =>
    if n == .anonymous then throwError "no specification for {x}"
    if let some (_, s, d) := rowRules.find? (·.1 == n) then
      if n == `IntegralARC.ProjectiveLine.predJ1Row then
        let some D := D? | throwError "no predecessor data for {x}"
        return ← ofSpecPf (mkAppN (mkConst s) args)
          (mkAppN (mkConst d) (args.extract 0 2 ++ #[D] ++ args.extract 2 args.size))
      return ← ofSpecPf (mkAppN (mkConst s) args) (mkAppN (mkConst d) args)
    if let some pi ← getProjectionFnInfo? n then
      let .str S f := n | unreachable!
      let as := args.extract pi.numParams args.size
      let c1 := Name.str S ("d" ++ f)
      let c := if ← existsConst c1 then c1 else Name.str S ("d_" ++ f)
      return ← ofSpecPf (← mkAppM (.str S (f ++ "_spec")) as) (← mkAppM c as)
    throwError "no specification for {x}"

/-! ### Polynomials in the elaborator -/

def mAdd (a b : MPoly) : MPoly := b.fold (fun m w c =>
  let c' := m.getD w 0 + c; if c' == 0 then m.erase w else m.insert w c') a
def mScale (z : Int) (a : MPoly) : MPoly := if z == 0 then {} else a.map fun _ c => z * c
def mMul (a b : MPoly) : MPoly := a.fold (fun m w c => b.fold (fun m v d =>
  let x := w ++ v
  let c' := m.getD x 0 + c * d; if c' == 0 then m.erase x else m.insert x c') m) {}

partial def listE (e : Expr) : List Expr := match e.getAppFnArgs with
  | (``List.cons, #[_, a, l]) => a :: listE l
  | _ => []

def natOf (e : Expr) : Nat := match e with
  | .lit (.natVal n) => n
  | _ => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => n
    | _ => 0

def intOf (e : Expr) : Int := match e.getAppFnArgs with
  | (``Int.ofNat, #[n]) => natOf n
  | (``Int.negSucc, #[n]) => -(natOf n : Int) - 1
  | _ => 0

/-- Read a polynomial literal. -/
def readPoly (e : Expr) : List (Int × List Nat) := (listE e).map fun t =>
  let a := t.getAppArgs
  (intOf a[2]!, (listE a[3]!).map natOf)

/-- The polynomial of a code. -/
partial def mPoly (w : Expr) : StateRefT (Std.HashMap Expr MPoly) MetaM MPoly := do
  if let some p := (← get)[w]? then return p
  let p ← match w.getAppFnArgs with
    | (``WE.zero, _) => pure {}
    | (``WE.one, _) => pure (Std.HashMap.ofList [([], 1)])
    | (``WE.at, #[n]) =>
      let some k := n.rawNatLit? | throwError "letter {n}"
      pure (Std.HashMap.ofList [([k], 1)])
    | (``WE.add, #[a, b]) => return mAdd (← mPoly a) (← mPoly b)
    | (``WE.sub, #[a, b]) => return mAdd (← mPoly a) (mScale (-1) (← mPoly b))
    | (``WE.neg, #[a]) => return mScale (-1) (← mPoly a)
    | (``WE.mul, #[a, b]) => return mMul (← mPoly a) (← mPoly b)
    | (``WE.zs, #[z, a]) => return mScale (← evalInt z) (← mPoly a)
    | (``WE.ofPoly, #[p]) => pure (Std.HashMap.ofList (readPoly p |>.map fun (c, w) => (w, c)))
    | _ => throwError "code {w}"
  modify (·.insert w p)
  return p

/-- Remove the idempotents that are cuts of a neighbour. -/
partial def cutW (l r : Nat → Option Nat) : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: rest =>
    match cutW l r rest with
    | [] => [a]
    | b :: w => if l b == some a then b :: w else if r a == some b then
        (match w with | [] => [a] | _ => cutW l r (a :: w)) else a :: b :: w

def mCut (l r : Nat → Option Nat) (p : MPoly) : MPoly :=
  p.fold (fun m w c => mAdd m (Std.HashMap.ofList [(cutW l r w, c)])) {}

def polyE (p : MPoly) : Expr :=
  let l := p.toList.toArray.qsort (fun a b => a.1.length < b.1.length || (a.1.length == b.1.length && a.1 < b.1))
  let W := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
  let T := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Int) W
  l.foldr (fun (w, c) acc =>
    let we := w.foldr (fun n acc => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) (mkRawNatLit n) acc)
      (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat))
    mkApp3 (mkConst ``List.cons [Level.zero]) T
      (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Int) W (intE c) we) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) T)
where
  intE (c : Int) : Expr := match c with
    | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
    | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

def intLitE (c : Int) : Expr := match c with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

/-- Balanced lookup table. -/
partial def mkRA (A : Expr) (xs : Array Expr) (lo hi : Nat) : Expr :=
  if hi - lo ≤ 1 then mkApp2 (mkConst ``RArray.leaf [Level.zero]) A xs[lo]!
  else
    let m := (lo + hi) / 2
    mkApp4 (mkConst ``RArray.branch [Level.zero]) A (mkRawNatLit m) (mkRA A xs lo m) (mkRA A xs m hi)

def raFun (A : Expr) (xs : Array Expr) : Expr :=
  mkApp2 (mkConst ``RArray.get [Level.zero]) A (mkRA A xs 0 xs.size)

/-- A proof of `∀ x, lo ≤ x → x < hi → P x` from proofs of `P lo, …, P (hi - 1)`. -/
partial def mkAll (P : Expr) (pf : Nat → Expr) (lo hi : Nat) : Expr :=
  if hi - lo ≤ 1 then mkApp3 (mkConst ``LetterSys.all_one) P (mkRawNatLit lo) (pf lo)
  else
    let m := (lo + hi) / 2
    mkAppN (mkConst ``LetterSys.all_two) #[P, mkRawNatLit lo, mkRawNatLit m, mkRawNatLit hi,
      mkAll P pf lo m, mkAll P pf m hi]

def addThm (n : Name) (ty v : Expr) : MetaM Unit :=
  addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := v })

def addFn (n : Name) (ty v : Expr) (h : ReducibilityHints := .abbrev) : MetaM Unit :=
  addDecl (forceExpose := true)
    (.defnDecl { name := n, levelParams := [], type := ty, value := v, hints := h, safety := .safe })

/-- The steps of building a table. They can be distributed over several files. -/
inductive Phase where
  /-- the search only -/
  | search
  /-- data and cuts -/
  | data
  /-- the differentials of the letters `i` with `i % n = r` -/
  | part (r n : Nat)
  /-- assembly -/
  | final
  /-- everything -/
  | all
  deriving BEq, Inhabited

/-- Options of a table. -/
structure Opts where
  stop : List Name := stopRows
  pre : String := "W."
  defs : Std.HashMap String (Expr × Expr) := {}
  /-- predecessor data, see `getSpec` -/
  data : Option Expr := none
  /-- file receiving timings -/
  logFile : Option String := none
  phase : Phase := .all

/-- Build the table `nm` in the DG algebra `B : DifferentialGradedAlgebra k`, starting from
`seeds`. `xs` are the free variables of the statement. -/
def buildTable (nm : Name) (xs : Array Expr) (k ki B : Expr) (seeds : Array Expr) (o : Opts := {}) :
    MetaM (Array String) := do
  let A ← whnfR (mkApp3 (mkConst ``DifferentialGradedAlgebra.A [Level.zero, Level.zero]) k ki B)
  let inst ← synthInstance (mkApp (mkConst ``Ring [Level.zero]) A)
  let dummy := mkApp (mkConst ``Nat.succ) (mkRawNatLit 0)
  let E0 : Env := { A, inst, u := .zero, ρ := dummy, code := {}, stop := o.stop, pre := o.pre, defs := o.defs, grow := true }
  let c := idCtx A inst
  let t0 ← IO.monoMsNow
  let log (s : String) : MetaM Unit := do
    if let some f := o.logFile then
      let t ← IO.monoMsNow
      IO.FS.withFile f .append fun h => h.putStrLn s!"[{t - t0}ms] {s}"
  log s!"start, {seeds.size} seeds"
  -- first pass: find the letters
  let mut st : St := {}
  for s in seeds do
    let (_, st') ← (go c s).run E0 |>.run st
    st := st'
  log "seeds reified"
  let mut done := 0
  let mut names : Array String := #[]
  let mut vals : Array Expr := #[]
  let mut specs : Array Spec := #[]
  let mut cuts : Array (String × String) := #[]
  repeat
    if done ≥ st.exprs.size then break
    let (s, x) := st.exprs[done]!
    done := done + 1
    if s.startsWith "d:" then continue
    let sp ← try getSpec o.data x catch e => throwError "letter {s}: {e.toMessageData}"
    let some (_, a, b) := (← inferType sp.deq).eq? | throwError "equation of {s}"
    let side (e : Expr) (i : Nat) : MetaM Expr := do
      let some (_, u, _) := (← whnfR (← inferType e)).eq? | throwError "cut of {s}"
      return u.getAppArgs[i]!
    let el ← side sp.left 4; let er ← side sp.right 5
    let nmOf (e : Expr) (st : St) : MetaM (String × St) := do
      let (r, st) ← (go c e).run E0 |>.run st
      let (``WE.at, #[n]) := r.w.getAppFnArgs | throwError "cut {e} of {s}"
      return (st.exprs[n.rawNatLit?.get!]!.1, st)
    let (ln, st1) ← nmOf el st
    let (rn, st2) ← nmOf er st1
    let t1 ← IO.monoMsNow
    let (_, st3) ← (do let _ ← go c a; go c b : M Res).run E0 |>.run st2
    st := st3
    let t2 ← IO.monoMsNow
    if t2 - t1 > 500 then log s!"slow search {s}: {t2 - t1}ms"
    names := names.push s; vals := vals.push x; specs := specs.push sp; cuts := cuts.push (ln, rn)
  let N := names.size
  log s!"{N} letters found"
  if o.phase == .search then return names
  let doData := o.phase == .data || o.phase == .all
  let code0 : Std.HashMap String Nat := Std.HashMap.ofList ((List.range N).map fun i => (names[i]!, i))
  let mut code := code0
  for i in List.range N do code := code.insert ("d:" ++ names[i]!) (N + i)
  -- second pass: literal data
  let nat := mkConst ``Nat; let int := mkConst ``Int
  let ls := cuts.map fun p => code0[p.1]!
  let rs := cuts.map fun p => code0[p.2]!
  let lf (i : Nat) := ls[i]?; let rf (i : Nat) := rs[i]?
  let degs ← specs.mapM fun sp => do
    let t ← whnfR (← inferType sp.mem)
    let (``Membership.mem, args) := t.getAppFnArgs | throwError "degree {t}"
    evalInt args[3]!.getAppArgs.back!
  let ρn := nm ++ `rho
  let fnTy (t : Expr) := mkForall `a .default nat t
  if doData then addFn ρn (← mkForallFVars xs (fnTy A)) (← mkLambdaFVars xs (raFun A vals)) .opaque
  let ρ := mkAppN (mkConst ρn) xs
  let N' := mkRawNatLit N
  let dx := mkAppN (mkConst ``LetterSys.dExt) #[k, ki, B, ρ, N']
  let E1 : Env := { E0 with ρ := dx, code, grow := false }
  let mut st2 : St := {}
  let mut ms : Std.HashMap Expr MPoly := {}
  let mut eqs : Array (Res × Res × Int × Expr) := #[]
  let mine (i : Nat) : Bool := match o.phase with
    | .part r n => i % n == r
    | .final => false
    | _ => true
  for i in List.range N do
    unless mine i do
      eqs := eqs.push default
      continue
    let t1 ← IO.monoMsNow
    let some (_, a, b) := (← inferType specs[i]!.deq).eq? | unreachable!
    let ((ra, rb), st') ← (do return (← go c a, ← go c b) : M (Res × Res)).run E1 |>.run st2
    st2 := st'
    let (p, ms') ← (do return mAdd (← mPoly ra.w) (mScale (-1) (← mPoly rb.w)) :
      StateRefT (Std.HashMap Expr MPoly) MetaM MPoly).run ms
    ms := ms'
    let p := mCut lf rf p
    let c' := p.getD [N + i] 0
    unless c' == 1 || c' == -1 do throwError "{names[i]!}: differential occurs with coefficient {c'}"
    let D := mScale (-c') (p.erase [N + i])
    if D.any fun w _ => w.any (· ≥ N) then throwError "{names[i]!}: other differentials occur"
    eqs := eqs.push (ra, rb, -c', polyE D)
    let t2 ← IO.monoMsNow
    if t2 - t1 > 2000 then log s!"slow equation {names[i]!}: {t2 - t1}ms"
  log "equations done"
  let polyT := mkConst ``WordPoly.Poly
  if doData then
    addFn (nm ++ `deg) (fnTy int) (raFun int (degs.map intLitE)) .opaque
    addFn (nm ++ `l) (fnTy nat) (raFun nat (ls.map mkRawNatLit)) .opaque
    addFn (nm ++ `r) (fnTy nat) (raFun nat (rs.map mkRawNatLit)) .opaque
    addFn (nm ++ `D) (fnTy polyT) (raFun polyT (eqs.map (·.2.2.2))) .opaque
  let cs := #[`deg, `l, `r, `D].map fun s => mkConst (nm ++ s)
  let S := mkAppN (mkConst ``LetterSys.free) cs
  if doData then
    addFn (nm ++ `S) (mkConst ``LetterSys) S .abbrev
    addFn (nm ++ `names) (mkApp (mkConst ``List [Level.zero]) (mkConst ``String)) (toExpr names.toList) .opaque
  -- cuts
  let cutP (a : Expr) := mkAppN (mkConst ``LetterSys.Cut) #[k, ki, B, S, ρ, a]
  if doData then
    for i in List.range N do
      let a := mkRawNatLit i
      let sp := specs[i]!
      let v := mkAppN (mkConst ``LetterSys.Cut.mk) #[k, ki, B, S, ρ, a, sp.mem, sp.left, sp.right]
      try addThm (nm ++ .mkSimple s!"cut{i}") (← mkForallFVars xs (cutP a)) (← instantiateMVars (← mkLambdaFVars xs v))
      catch e => throwError "cuts of {names[i]!}: {e.toMessageData}"
  let zero := mkRawNatLit 0
  let lam (f : Expr → Expr) := mkLambda `a .default nat (f (.bvar 0))
  let range (f : Expr → Expr) := mkForall `x .default nat (mkForall `h .default
    (mkApp4 (mkConst ``LE.le [Level.zero]) nat (mkConst ``instLENat) zero (.bvar 0)) (mkForall `h' .default
    (mkApp4 (mkConst ``LT.lt [Level.zero]) nat (mkConst ``instLTNat) (.bvar 1) N') (f (.bvar 2))))
  if doData then addThm (nm ++ `cuts) (← mkForallFVars xs (range cutP)) (← mkLambdaFVars xs
    (mkAll (lam cutP) (fun i => mkAppN (mkConst (nm ++ .mkSimple s!"cut{i}")) xs) 0 N))
  log "cuts submitted"
  if o.phase == .data then return names
  let hC := mkAppN (mkConst (nm ++ `cuts)) xs
  -- differentials
  let tt := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let dB ← mkAppOptM ``DifferentialGradedAlgebra.d #[k, ki, B]
  let dEq (a : Expr) : MetaM Expr := do
    let u ← mkAppM ``DFunLike.coe #[dB, mkApp ρ a]
    let v := mkAppN (mkConst ``WordPoly.eval [Level.zero]) #[A, inst, ρ, mkApp cs[3]! a]
    return mkApp3 (mkConst ``Eq [.succ .zero]) A u v
  let dP ← withLocalDeclD `a nat fun a => do mkLambdaFVars #[a] (← dEq a)
  for i in List.range N do
    unless mine i do continue
    let a := mkRawNatLit i
    let (ra, rb, c', _) := eqs[i]!
    let some (_, u, v) := (← inferType specs[i]!.deq).eq? | unreachable!
    let ha ← mkDecideProof (← mkAppM ``LT.lt #[a, N'])
    let pf := mkAppN (mkConst ``LetterSys.d_of_eq) (#[k, ki, B] ++ cs ++
      #[ρ, N', hC, a, ha, u, v, ra.w, rb.w, specs[i]!.deq, ra.pf, rb.pf, intLitE c', tt, tt, tt])
    let ty ← mkForallFVars xs (mkApp dP a).headBeta
    let pf ← instantiateMVars (← mkLambdaFVars xs pf)
    let t1 ← IO.monoMsNow
    try addThm (nm ++ .mkSimple s!"d{i}") ty pf
    catch e => throwError "differential of {names[i]!}: {e.toMessageData}"
    let t2 ← IO.monoMsNow
    if t2 - t1 > 200 then log s!"kernel {names[i]!}: {t2 - t1}ms"
  log "differentials submitted"
  if let .part .. := o.phase then return names
  let hd := mkAll dP (fun i => mkAppN (mkConst (nm ++ .mkSimple s!"d{i}")) xs) 0 N
  let gty := mkAppN (mkConst ``LetterSys.Good) #[S, k, ki, B, ρ, N']
  addThm (nm ++ `good) (← mkForallFVars xs gty) (← mkLambdaFVars xs
    (mkAppN (mkConst ``LetterSys.good_free) (#[k, ki, B] ++ cs ++ #[ρ, N', hC, hd])))
  return names

/-! ### Tests -/

/-- Data of a table needed to continue it. -/
structure Base where
  nm : Name
  k : Expr
  ki : Expr
  B : Expr
  xs : Array Expr
  N : Nat
  code : Std.HashMap String Nat
  l : Array Nat
  r : Array Nat
  deg : Array Int
  D : Array (List (Int × List Nat))

/-- Leaves of a lookup table given as a constant. -/
partial def leaves (n : Name) : MetaM (Array Expr) := do
  let some v := (← getConstInfo n).value? | throwError "{n} has no value"
  let (``RArray.get, args) := v.getAppFnArgs | throwError "{n} is not a lookup table"
  let rec go (e : Expr) (acc : Array Expr) : Array Expr := match e.getAppFnArgs with
    | (``RArray.leaf, #[_, x]) => acc.push x
    | (``RArray.branch, #[_, _, a, b]) => go b (go a acc)
    | _ => acc
  return go args[1]! #[]

def readNames (nm : Name) : MetaM (Array String) := do
  let some v := (← getConstInfo (nm ++ `names)).value? | throwError "names of {nm}"
  return ((listE v).map fun e => match e with | .lit (.strVal s) => s | _ => "?").toArray

/-- Load a table built before. -/
def loadBase (nm : Name) (xs : Array Expr) (k ki B : Expr) : MetaM Base := do
  let ns ← readNames nm
  return { nm, k, ki, B, xs, N := ns.size,
           code := Std.HashMap.ofList ((List.range ns.size).map fun i => (ns[i]!, i)),
           l := (← leaves (nm ++ `l)).map natOf, r := (← leaves (nm ++ `r)).map natOf,
           deg := (← leaves (nm ++ `deg)).map intOf, D := (← leaves (nm ++ `D)).map readPoly }

namespace Base

variable (b : Base)

def S : Expr := mkAppN (mkConst ``LetterSys.free) (#[`deg, `l, `r, `D].map fun s => mkConst (b.nm ++ s))
def ρ : Expr := mkAppN (mkConst (b.nm ++ `rho)) b.xs
def good : Expr := mkAppN (mkConst (b.nm ++ `good)) b.xs

/-- Polynomial of a term in the letters of the table, with the proof of equality. -/
def eval (o : Opts) (x : Expr) (hook : Option (Expr → MetaM Res) := none) : StateRefT (St × Std.HashMap Expr MPoly) MetaM (MPoly × Expr) := do
  let A ← whnfR (mkApp3 (mkConst ``DifferentialGradedAlgebra.A [Level.zero, Level.zero]) b.k b.ki b.B)
  let inst ← synthInstance (mkApp (mkConst ``Ring [Level.zero]) A)
  let E : Env := { A, inst, u := .zero, ρ := b.ρ, code := b.code, stop := o.stop, pre := o.pre, defs := o.defs, dHook := hook }
  let (st, ms) ← get
  let (r, st) ← (go (idCtx A inst) x).run E |>.run st
  let (p, ms) ← (mPoly r.w).run ms
  set (st, ms)
  let p := mCut (b.l[·]?) (b.r[·]?) p
  let tt := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  return (p, mkAppN (mkConst ``LetterSys.Good.eq_eval)
    #[b.k, b.ki, b.B, b.ρ, b.S, mkRawNatLit b.N, b.good, x, r.w, polyE p, r.pf, tt])

/-- Differential of a polynomial, by the table. -/
def dPoly (p : MPoly) : MPoly := mCut (b.l[·]?) (b.r[·]?) <| p.fold (fun m w c => Id.run do
  let mut m := m
  let mut s := c
  for i in List.range w.length do
    let a := w[i]!
    for (e, v) in b.D[a]! do
      let x := w.take i ++ v ++ w.drop (i + 1)
      let c' := m.getD x 0 + s * e
      m := if c' == 0 then m.erase x else m.insert x c'
    if b.deg[a]! % 2 != 0 then s := -s
  return m) {}

/-- Like `eval`, for terms that contain differentials of other terms. -/
def evalD (o : Opts) (x : Expr) : MetaM (MPoly × Expr) := do
  let ref ← IO.mkRef (({}, {}) : St × Std.HashMap Expr MPoly)
  let tt := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let hook (y : Expr) : MetaM Res := do
    let ((p, pf), st) ← (b.eval o y).run (← ref.get)
    ref.set st
    let q := b.dPoly p
    return ⟨mkApp (mkConst ``WE.ofPoly) (polyE q), mkAppN (mkConst ``LetterSys.Good.d_den)
      #[b.k, b.ki, b.B, b.ρ, b.S, mkRawNatLit b.N, b.good, y, polyE p, polyE q, pf, tt, tt], q.isEmpty⟩
  let (r, _) ← (b.eval o x (some hook)).run ({}, {})
  return r

end Base

/-- Tabulate a Drinfeld test under the homomorphism `f`: degrees `nm.deg`, letters of the vertices
`nm.v`, entries `nm.L`, with the theorems `nm.deg_eq`, `nm.v_eq`, `nm.L_eq`. -/
def buildTest (b : Base) (nm : Name) (f T : Expr) (o : Opts := {}) : MetaM Unit := do
  let Tw ← whnfR T
  let fld (s : Name) : MetaM Expr := do
    let args := (← whnfR (← inferType Tw)).getAppArgs
    return mkApp (mkAppN (mkConst (``DrinfeldTest ++ s)) args) T
  let szE ← fld `size
  let s ← natE szE
  let nat := mkConst ``Nat; let int := mkConst ``Int
  let sE := mkRawNatLit s
  let fnTy (t : Expr) := mkForall `a .default nat t
  let mkFin (i h : Expr) := mkApp3 (mkConst ``Fin.mk) szE i h
  let ltE (i : Expr) := mkApp4 (mkConst ``LT.lt [Level.zero]) nat (mkConst ``instLTNat) i szE
  let hlt (i : Nat) : MetaM Expr := do
    mkExpectedTypeHint (← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit i, sE])) (ltE (mkRawNatLit i))
  let coe ← mkAppM ``DifferentialGradedAlgebra.Hom.toAlgebraHom #[f]
  let app (x : Expr) := mkAppM ``DFunLike.coe #[coe, x]
  let vF ← fld `v; let dF ← fld `deg; let δF ← fld `δ
  let mut dl := #[]; let mut vl := #[]; let mut Ll := #[]
  let mut Lp := #[]
  let mut st : St × Std.HashMap Expr MPoly := ({}, {})
  for i in List.range s do
    let fi := mkFin (mkRawNatLit i) (← hlt i)
    dl := dl.push (intLitE (← evalInt (mkApp dF fi)))
    let vi ← idxStr (mkApp vF fi)
    let some c := b.code["e" ++ vi]? | throwError "vertex {vi}"
    vl := vl.push (mkRawNatLit c)
    for j in List.range s do
      let fj := mkFin (mkRawNatLit j) (← hlt j)
      let ((p, pf), st') ← (b.eval o (← app (mkApp2 δF fi fj))).run st
      st := st'
      Ll := Ll.push (polyE p); Lp := Lp.push pf
  let polyT := mkConst ``WordPoly.Poly
  addFn (nm ++ `deg) (fnTy int) (raFun int dl) .opaque
  addFn (nm ++ `v) (fnTy nat) (raFun nat vl) .opaque
  addFn (nm ++ `L) (fnTy polyT) (raFun polyT Ll) .opaque
  -- statements over `Fin`
  let finT := mkApp (mkConst ``Fin) szE
  let val (i : Expr) := mkApp2 (mkConst ``Fin.val) szE i
  let allFin (Q : Expr → MetaM Expr) (pf : Nat → MetaM Expr) : MetaM (Expr × Expr) := do
    let Qf ← withLocalDeclD `i finT fun i => do mkLambdaFVars #[i] (← Q i)
    let P ← withLocalDeclD `x nat fun x => do withLocalDeclD `hx (ltE x) fun hx => do
      mkLambdaFVars #[x] (← mkForallFVars #[hx] (mkApp Qf (mkFin x hx)).headBeta)
    let pfs ← (List.range s).toArray.mapM fun i => do
      return mkLambda `hx .default (ltE (mkRawNatLit i)) (← pf i)
    let ty ← withLocalDeclD `i finT fun i => do mkForallFVars #[i] (← Q i)
    return (ty, mkApp3 (mkConst ``LetterSys.fin_all) szE Qf (mkAll P (fun i => pfs[i]!) 0 s))
  let add (n : Name) (p : Expr × Expr) : MetaM Unit := do
    addThm n (← instantiateMVars (← mkForallFVars b.xs p.1)) (← instantiateMVars (← mkLambdaFVars b.xs p.2))
  add (nm ++ `deg_eq) (← allFin (fun i => mkEq (mkApp dF i) (mkApp (mkConst (nm ++ `deg)) (val i)))
    fun i => return mkApp2 (mkConst ``Eq.refl [.succ .zero]) int dl[i]!)
  let nQ := nm
  let eF (i : Expr) : MetaM Expr := do
    let args := (← whnfR (← inferType Tw)).getAppArgs
    app (← mkAppOptM ``vertexIdempotent #[args[0]!, mkApp (mkConst ``Fin) args[2]!, none, args[3]!, mkApp vF i])
  add (nm ++ `v_eq) (← allFin (fun i => do mkEq (← eF i) (mkApp b.ρ (mkApp (mkConst (nQ ++ `v)) (val i))))
    fun i => do mkEqRefl (mkApp b.ρ vl[i]!))
  let evalE (p : Expr) := do
    let A ← whnfR (mkApp3 (mkConst ``DifferentialGradedAlgebra.A [Level.zero, Level.zero]) b.k b.ki b.B)
    return mkAppN (mkConst ``WordPoly.eval [Level.zero]) #[A, ← synthInstance (mkApp (mkConst ``Ring [Level.zero]) A), b.ρ, p]
  let pos (i j : Expr) := mkNatAdd (mkNatMul i sE) j
  let QL (i j : Expr) : MetaM Expr := do
    mkEq (← app (mkApp2 δF i j)) (← evalE (mkApp (mkConst (nQ ++ `L)) (pos (val i) (val j))))
  add (nm ++ `L_eq) (← allFin (fun i => do return (← allFin (QL i) fun _ => return sE).1) fun i => do
    let fi := mkFin (mkRawNatLit i) (← hlt i)
    return (← allFin (QL fi) fun j => return Lp[i * s + j]!).2)

/-- Contents of a table, for the programs that prepare further steps. -/
def dumpTable (nm : Name) : MetaM Json := do
  let ns ← readNames nm
  let pj (e : Expr) : Json := Json.arr ((readPoly e).map fun (c, w) => Json.arr #[toJson c, toJson w]).toArray
  return Json.mkObj [("names", toJson ns), ("deg", toJson ((← leaves (nm ++ `deg)).map intOf)),
    ("l", toJson ((← leaves (nm ++ `l)).map natOf)), ("r", toJson ((← leaves (nm ++ `r)).map natOf)),
    ("D", Json.arr ((← leaves (nm ++ `D)).map pj))]

def dumpTest (nm : Name) : MetaM Json := do
  let pj (e : Expr) : Json := Json.arr ((readPoly e).map fun (c, w) => Json.arr #[toJson c, toJson w]).toArray
  return Json.mkObj [("deg", toJson ((← leaves (nm ++ `deg)).map intOf)),
    ("v", toJson ((← leaves (nm ++ `v)).map natOf)), ("L", Json.arr ((← leaves (nm ++ `L)).map pj))]

end IntegralARC.Reify
