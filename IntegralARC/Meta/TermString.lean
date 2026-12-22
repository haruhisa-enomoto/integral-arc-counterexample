/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Meta.Table
public meta import IntegralARC.Meta.Table

/-! # Terms from strings -/

public meta section

namespace IntegralARC.Tables

open Lean Elab Term

/-- Elaborate a term from a string. -/
def tm (s : String) : TermElabM Expr := do
  let .ok stx := Parser.runParserCategory (← getEnv) `term s | throwError "parse {s}"
  let e ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

end IntegralARC.Tables
