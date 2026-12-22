/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.UnionTable
public import IntegralARC.Kernel.Ladder
public import IntegralARC.Meta.Table
public meta import IntegralARC.Meta.Table

/-! # Tabulating matrices

`buildMats` lists the entries of finitely many matrices over a DG algebra with a letter table. Only
the positions given in advance are treated; the others vanish for reasons of vertices. -/

@[expose] public section

namespace IntegralARC.Kernel.LetterSys

lemma mem_nil_all {α : Type} {P : α → Prop} : ∀ p ∈ ([] : List α), P p := fun _ h ↦ by cases h

lemma mem_cons_all {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a) (h' : ∀ p ∈ l, P p) :
    ∀ p ∈ a :: l, P p := fun p hp ↦ by
  rcases List.mem_cons.mp hp with rfl | hp
  exacts [h, h' p hp]

/-- Values given by a list. -/
def assoc (l : List (ℕ × WordPoly.Poly)) : Vals := fun a ↦ match l with
  | [] => none
  | (b, q) :: l => bif b == a then some q else assoc l a

lemma valOK_assoc {k : Type} [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} k} {ρ : ℕ → B.A} {n : ℕ} :
    ∀ l : List (ℕ × WordPoly.Poly), (∀ p ∈ l, below n p.2 = true ∧ ρ p.1 = WordPoly.eval ρ p.2) → ValOK ρ n (assoc l)
  | [], _ => fun _ _ _ h ↦ by cases h
  | (b, q) :: l, h => fun a ha q' hq ↦ by
    unfold assoc at hq
    by_cases hb : b = a
    · subst hb
      simp only [beq_self_eq_true, cond_true, Option.some.injEq] at hq
      subst hq; exact h (b, q) (by simp)
    · rw [beq_eq_false_iff_ne.mpr hb, cond_false] at hq
      exact valOK_assoc l (fun p hp ↦ h p (by simp [hp])) a ha q' hq

end IntegralARC.Kernel.LetterSys

end

public meta section

namespace IntegralARC.Reify

open Lean Meta IntegralARC.Kernel IntegralARC.WordPoly

/-- Add the constants `nm.cell` (the index of a position), `nm.tab` (the rows, at `j * nc + a`),
`nm.prs` (the positions treated), and the theorem `nm.spec xs`: for all `j < mats.size` and all
`(a, i) ∈ nm.prs j`, the entry of `f j` is given by the table. Here `f j : ι → ι → A` is the term
`mats[j]`, and `mat` is the function `j ↦ f j` used in the statement. -/
def buildMats (b : Base) (nm : Name) (ι : Expr) (cells : Array Expr) (mat : Expr)
    (mats : Array (Expr × Array (Nat × Nat))) (o : Opts := {}) : MetaM Unit := do
  let nat := mkConst ``Nat
  let nc := cells.size
  let fnTy (t : Expr) := mkForall `a .default nat t
  let lst (t : Expr) := mkApp (mkConst ``List [Level.zero]) t
  let polyT := mkConst ``WordPoly.Poly
  let pr (a b : Expr) := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) a b
  let mk (a b x y : Expr) := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) a b x y
  let toL (t : Expr) (xs : Array Expr) := xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) t x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) t)
  let rT := pr nat polyT
  let pT := pr nat nat
  addFn (nm ++ `cell) (fnTy ι) (raFun ι cells) .opaque
  let A ← whnfR (mkApp3 (mkConst ``DifferentialGradedAlgebra.A [Level.zero, Level.zero]) b.k b.ki b.B)
  let inst ← synthInstance (mkApp (mkConst ``Ring [Level.zero]) A)
  let mut st : St × Std.HashMap Expr MPoly := ({}, {})
  let mut rows : Array Expr := #[]
  let mut pfs : Array (Array (Nat × Nat × Expr)) := #[]
  for (m, ps) in mats do
    let mut rs : Array (Array (Nat × Expr)) := Array.replicate nc #[]
    let mut pf := #[]
    for (a, i) in ps do
      let x := m.beta #[cells[a]!, cells[i]!]
      let ((p, h), st') ← try (b.eval o x).run st catch e => throwError "entry {a}, {i} of {m}: {e.toMessageData}"
      st := st'
      unless p.isEmpty do rs := rs.modify a (·.push (i, polyE p))
      pf := pf.push (a, i, h)
    rows := rows ++ rs.map fun r => toL rT (r.map fun (i, p) => mk nat polyT (mkRawNatLit i) p)
    pfs := pfs.push pf
  addFn (nm ++ `tab) (fnTy (lst rT)) (raFun (lst rT) rows) .opaque
  addFn (nm ++ `prs) (fnTy (lst pT)) (raFun (lst pT) (pfs.map fun ps =>
    toL pT (ps.map fun (a, i, _) => mk nat nat (mkRawNatLit a) (mkRawNatLit i)))) .opaque
  -- statement for one position
  let Q (j p : Expr) : MetaM Expr := do
    let a := mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero]) nat nat p
    let i := mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) nat nat p
    let x := mkApp3 mat j (mkApp (mkConst (nm ++ `cell)) a) (mkApp (mkConst (nm ++ `cell)) i)
    let r := mkApp (mkConst (nm ++ `tab)) (mkNatAdd (mkNatMul j (mkRawNatLit nc)) a)
    mkEq x (mkAppN (mkConst ``WordPoly.eval [Level.zero]) #[A, inst, b.ρ, mkApp2 (mkConst ``LetterSys.SRow.ent) r i])
  let allQ (j : Expr) : MetaM Expr := withLocalDeclD `p pT fun p => do
    let h ← mkAppM ``Membership.mem #[mkApp (mkConst (nm ++ `prs)) j, p]
    mkForallFVars #[p] (← mkArrow h (← Q j p))
  for j in List.range mats.size do
    let jE := mkRawNatLit j
    let P ← withLocalDeclD `p pT fun p => do mkLambdaFVars #[p] (← Q jE p)
    let mut l := mkApp (mkConst ``List.nil [Level.zero]) pT
    let mut v := mkApp2 (mkConst ``LetterSys.mem_nil_all) pT P
    for (a, i, h) in pfs[j]!.reverse do
      let p := mk nat nat (mkRawNatLit a) (mkRawNatLit i)
      v := mkAppN (mkConst ``LetterSys.mem_cons_all) #[pT, P, p, l, h, v]
      l := mkApp3 (mkConst ``List.cons [Level.zero]) pT p l
    addThm (nm ++ .mkSimple s!"m{j}") (← mkForallFVars b.xs (← allQ jE)) (← instantiateMVars (← mkLambdaFVars b.xs v))
  let PP ← withLocalDeclD `j nat fun j => do mkLambdaFVars #[j] (← allQ j)
  let v := mkAll PP (fun j => mkAppN (mkConst (nm ++ .mkSimple s!"m{j}")) b.xs) 0 mats.size
  addThm (nm ++ `spec) (← mkForallFVars b.xs (← inferType v)) (← mkLambdaFVars b.xs v)

/-- Add the list `nm.vals` of explicit values of letters, and the theorem `nm.valOK xs`. Each entry
gives a letter, an element, and a proof that the letter equals this element; `ys` are the variables
of the theorem. -/
def buildVals (b : Base) (nm : Name) (n : Nat) (ys : Array Expr) (vs : Array (Nat × Expr × Expr)) (o : Opts := {}) : MetaM Unit := do
  let nat := mkConst ``Nat
  let polyT := mkConst ``WordPoly.Poly
  let T := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) nat polyT
  let A ← whnfR (mkApp3 (mkConst ``DifferentialGradedAlgebra.A [Level.zero, Level.zero]) b.k b.ki b.B)
  let inst ← synthInstance (mkApp (mkConst ``Ring [Level.zero]) A)
  let Q ← withLocalDeclD `p T fun p => do
    let a := mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero]) nat polyT p
    let q := mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) nat polyT p
    let h1 ← mkEq (mkApp2 (mkConst ``LetterSys.below) (mkRawNatLit n) q) (mkConst ``Bool.true)
    let h2 ← mkEq (mkApp b.ρ a) (mkAppN (mkConst ``WordPoly.eval [Level.zero]) #[A, inst, b.ρ, q])
    mkLambdaFVars #[p] (mkAnd h1 h2)
  let tt := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let mut st : St × Std.HashMap Expr MPoly := ({}, {})
  let mut l := mkApp (mkConst ``List.nil [Level.zero]) T
  let mut v := mkApp2 (mkConst ``LetterSys.mem_nil_all) T Q
  for (a, x, pf) in vs.reverse do
    let ((p, h), st') ← (b.eval o x).run st
    st := st'
    let t := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) nat polyT (mkRawNatLit a) (polyE p)
    let q := (Q.beta #[t])
    let hh := mkAppN (mkConst ``And.intro) #[q.getAppArgs[0]!, q.getAppArgs[1]!, tt, ← mkEqTrans pf h]
    v := mkAppN (mkConst ``LetterSys.mem_cons_all) #[T, Q, t, l, hh, v]
    l := mkApp3 (mkConst ``List.cons [Level.zero]) T t l
  addFn (nm ++ `vals) (mkApp (mkConst ``List [Level.zero]) T) l .opaque
  let w := mkAppN (mkConst ``LetterSys.valOK_assoc) #[b.k, b.ki, b.B, b.ρ, mkRawNatLit n, mkConst (nm ++ `vals), v]
  addThm (nm ++ `valOK) (← mkForallFVars ys (← inferType w)) (← instantiateMVars (← mkLambdaFVars ys w))

/-- Rows of a table of matrices, for the programs that prepare steps. -/
def dumpMats (nm : Name) : MetaM Json := do
  let pj (e : Expr) : Json := Json.arr ((readPoly e).map fun (c, w) => Json.arr #[toJson c, toJson w]).toArray
  return Json.arr ((← leaves (nm ++ `tab)).map fun r => Json.arr ((listE r).map fun t =>
    let a := t.getAppArgs; Json.arr #[toJson (natOf a[2]!), pj a[3]!]).toArray)

end IntegralARC.Reify
