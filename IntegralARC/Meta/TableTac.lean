/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Meta.Table
public meta import IntegralARC.Meta.Table

/-! # Tactics that compute with a letter table

`h` is a proof `nm.good xs` for a table `nm`.

* `table_eq h` proves an equation between terms in the letters, which may contain differentials.
* `table_hom% h x` is the proof of `x ∈ B.grading m ∧ ρ l * x = x ∧ x * ρ r = x`, with `m, l, r`
  read off from the polynomial of `x`. -/

public meta section

namespace IntegralARC.Reify

open Lean Meta Elab Tactic IntegralARC.Kernel IntegralARC.WordPoly

/-- The table of a proof `nm.good xs`. -/
def baseOf (h : Expr) : MetaM Base := do
  let (``LetterSys.Good, #[S, k, ki, B, ρ, _]) := (← instantiateMVars (← inferType h)).getAppFnArgs
    | throwError "not a letter table: {h}"
  let (``LetterSys.free, args) := S.getAppFnArgs | throwError "not a literal table: {S}"
  loadBase args[0]!.constName!.getPrefix ρ.getAppArgs k ki B

syntax (name := tableEq) "table_eq " term : tactic

@[tactic tableEq] def evalTableEq : Tactic := fun stx => withMainContext do
  let b ← baseOf (← elabTerm stx[1] none)
  let g ← getMainGoal
  let some (_, u, v) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "not an equation"
  let (p, hu) ← b.evalD {} u
  let (q, hv) ← b.evalD {} v
  let d := mAdd p (mScale (-1) q)
  unless d.isEmpty do
    let ns ← readNames b.nm
    throwError "difference: {d.toList.map fun (w, c) => (c, ".".intercalate (w.map fun i => ns[i]!))}"
  g.assign (← mkEqTrans hu (← mkEqSymm hv))
  replaceMainGoal []

syntax (name := tableHom) "table_hom% " term:max ppSpace term:max : term

@[term_elab tableHom] def elabTableHom : Term.TermElab := fun stx _ => do
  let h ← Term.elabTerm stx[1] none
  let x ← Term.elabTerm stx[2] none
  Term.synthesizeSyntheticMVarsNoPostponing
  let b ← baseOf (← instantiateMVars h)
  let x ← instantiateMVars x
  let ((p, pf), _) ← (b.eval {} x).run ({}, {})
  let some (w, _) := p.toList.head? | throwError "zero: {x}"
  let m := w.foldl (fun s a => s + b.deg[a]!) 0
  let tt := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkAppN (mkConst ``LetterSys.Good.spec_of) #[b.k, b.ki, b.B, b.ρ, b.S, mkRawNatLit b.N, b.good, x,
    polyE p, intLitE m, mkRawNatLit b.l[w.head!]!, mkRawNatLit b.r[w.getLast!]!, pf, tt]

end IntegralARC.Reify
