/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Meta.TermString
public import IntegralARC.ProjectiveLine.SuccInfCols
public import IntegralARC.ProjectiveLine.SuccLetterSpecs
public meta import IntegralARC.Meta.TermString

/-! # Letters of the successor at infinity

The labels over `p1LocU R false`, the witnesses of `SuccNuRel3Data`, and the entries of
`SuccInfCols`; with `gam` also the letters of `SuccGammaData` and
`SuccGammaNorm`. -/

public meta section

namespace IntegralARC.Tables

open Lean Meta Elab Term IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift
  IntegralARC.Reify TauCeti TauCeti.PathAlgebra

/-- The table `nm`. With `gam`, the letters `γ` are included. -/
def tableS (nm : Name) (gam : Bool) (o : Opts := {}) : TermElabM Unit := do
  withLocalDeclD `R (mkSort 1) fun R => do
  withLocalDecl `iR .instImplicit (mkApp (mkConst ``CommRing [0]) R) fun iR => do
  withLocalInstances [(← iR.fvarId!.getDecl)] do
  withLocalDeclD `D (← tm "SuccNuRel3Data R false") fun D => do
  withLocalDeclD `X (← tm "SuccInfCols R D") fun X => do
  withLocalDeclD `G (← tm "SuccGammaData R false D") fun G => do
  withLocalDeclD `N (← tm "SuccGammaNorm R D G") fun N => do
    let mut seeds := #[]
    for v in List.range 8 do seeds := seeds.push (← tm s!"p1U R (eP1 (withPin := false) R {v})")
    for l in ← elems (mkConst ``P1Label) do
      if (← idxStr l) == "eta" then continue
      let h ← mkDecideProof (← mkEq (mkApp (mkConst ``P1Label.isPin) l) (mkConst ``Bool.false))
      seeds := seeds.push (← mkAppM ``DFunLike.coe #[← tm "(p1LocUHom R false).toAlgebraHom",
        ← mkAppOptM ``pA #[R, iR, mkConst ``Bool.false, l, h]])
    let cells ← elems (mkConst ``SuccIdx)
    for (m, v) in [("X.dI", 4), ("X.l3", 3), ("X.l2", 2), ("X.m2", 1), ("X.m0", 0), ("D.nu 0", 3),
        ("D.nu 1", 3), ("D.nu 2", 3), ("D.nuR 0", 2), ("D.nuR 1", 2), ("D.nuR 2", 2), ("D.nuR 3", 2),
        ("D.rel3 0", 1), ("D.rel3 1", 1), ("D.rel3S 0", 0), ("D.rel3S 1", 0), ("D.rel3S 2", 0)] do
      for a in cells do
        if (← idxStr (mkApp (mkConst ``SuccIdx.vert) a)) == toString v then
          seeds := seeds.push (mkApp (← tm s!"fun a : SuccIdx ↦ TwistEnd.val (p1SuccDataU R false) ({m}) a .e") a).headBeta
    if gam then
      for k in List.range 3 do seeds := seeds.push (← tm s!"G.g1 {k}")
      for k in List.range 4 do for a in List.range 3 do seeds := seeds.push (← tm s!"G.g0 {k} {a}")
      for k in List.range 2 do seeds := seeds.push (← tm s!"N.c1 {k}")
      for k in List.range 3 do for a in List.range 3 do seeds := seeds.push (← tm s!"N.c0 {k} {a}")
    let ns ← buildTable nm (#[R, iR, D, X] ++ if gam then #[G, N] else #[]) R iR (← tm "p1LocU R false") seeds o
    if o.phase == .search then logInfo m!"{ns}"

end IntegralARC.Tables
