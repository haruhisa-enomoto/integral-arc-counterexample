/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Meta.TermString
public import IntegralARC.ProjectiveLine.Localization
public meta import IntegralARC.Meta.TermString

/-! # Tables of the labels

Images of the labels under an arbitrary DG homomorphism `f`, and the entries of the twelve tests. -/

public meta section

namespace IntegralARC.Tables

open Lean Meta Elab Term IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift
  IntegralARC.Reify TauCeti TauCeti.PathAlgebra DifferentialGraded

/-- The variables `R`, `withPin`, `B`, `f`. -/
def withHom {α : Type} (act : Array Expr → TermElabM α) : TermElabM α := do
  withLocalDeclD `R (mkSort 1) fun R => do
  withLocalDecl `iR .instImplicit (mkApp (mkConst ``CommRing [0]) R) fun iR => do
  withLocalInstances [(← iR.fvarId!.getDecl)] do
  withLocalDeclD `withPin (mkConst ``Bool) fun wp => do
  withLocalDeclD `B (← tm "DifferentialGradedAlgebra.{0, 0} R") fun B => do
  withLocalDeclD `f (← tm "(p1Alg R withPin).Hom B") fun f => do act #[R, iR, wp, B, f]

/-- Table of the labels satisfying `keep`. -/
def tableL (nm : Name) (keep : String → Bool) : TermElabM Unit := withHom fun xs => do
  let mut seeds := #[]
  for v in List.range 8 do seeds := seeds.push (← tm s!"f.toAlgebraHom (eP1 R {v})")
  for l in ← elems (mkConst ``P1Label) do
    let s ← idxStr l
    unless s != "eta" && keep s do continue
    let h ← mkDecideProof (← mkEq (mkApp (mkConst ``P1Label.isPin) l) (mkConst ``Bool.false))
    seeds := seeds.push (← mkAppM ``DFunLike.coe #[← tm "f.toAlgebraHom", ← mkAppOptM ``pA #[xs[0]!, xs[1]!, xs[2]!, l, h]])
  let _ ← buildTable nm xs xs[0]! xs[1]! xs[3]! seeds

/-- Table of one test. -/
def tableT (base nm : Name) (k : String) : TermElabM Unit := withHom fun xs => do
  let b ← loadBase base xs xs[0]! xs[1]! xs[3]!
  buildTest b nm xs[4]! (← tm s!"p1TestsV R withPin ({k})")

end IntegralARC.Tables
