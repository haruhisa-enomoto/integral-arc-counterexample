/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Meta.TermString
public import IntegralARC.ProjectiveLine.PredLetterSpecs
public meta import IntegralARC.Meta.TermString

/-! # The letters of the predecessor

The table of `𝒱`: all labels, the witnesses of `PredPackage R`, and everything reached by their
differentials. It holds for every package. The proof is distributed over several files. -/

public meta section

namespace IntegralARC.Tables

open Lean Meta Elab Term IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift
  IntegralARC.Reify TauCeti TauCeti.PathAlgebra

run_meta do
  for (a, b, c) in rowRules ++ fieldRules do for n in [a, b, c] do
    unless (← getEnv).contains n do throwError "unknown name {n}"

/-- Build the table of the predecessor. -/
def tableV (phase : Phase) : TermElabM Unit := do
  withLocalDeclD `R (mkSort 1) fun R => do
  withLocalDecl `iR .instImplicit (mkApp (mkConst ``CommRing [0]) R) fun iR => do
  withLocalInstances [(← iR.fvarId!.getDecl)] do
  withLocalDeclD `W (← tm "PredPackage R") fun W => do
    let seeds ← [
      "W.D.zero.p1.h₁", "W.D.zero.p1.h₀", "W.D.zero.u.h₁", "W.D.zero.u.h₀", "W.D.zero.n.h₁",
      "W.D.zero.n.h₀", "W.D.inf.p0.h₁", "W.D.inf.p0.h₀", "W.D.inf.u.h₁", "W.D.inf.u.h₀",
      "W.D.inf.wFirst.h₁", "W.D.inf.wFirst.h₀", "W.D.inf.wSecond.h₁", "W.D.inf.wSecond.h₀",
      "W.D.inf.m.h₁", "W.D.inf.m.h₀", "W.R6.r6_2.h₁", "W.R6.r6_2.h₀", "W.R6.r6_1.h₁",
      "W.R6.r6_1.h₀", "W.R6.b2_diff.h₁", "W.R6.b2_diff.h₀", "W.R6.c3_diff.h₁",
      "W.R6.c3_diff.h₀", "W.D.zero.q0.h₆", "W.D.zero.q0.h₇", "W.D.zero.v.h₆", "W.D.zero.v.h₇",
      "W.D.inf.q1.h₆", "W.D.inf.q1.h₇", "W.D.inf.z.h₆", "W.D.inf.z.h₇", "W.I.r20.k₁",
      "W.I.r20.k₀", "W.I.r20.w₁", "W.I.r20.w₀", "W.I.r2I.k₁", "W.I.r2I.k₀", "W.I.r2I.w₁",
      "W.I.r2I.w₀", "W.I.r2IL.k₁", "W.I.r2IL.k₀", "W.I.r2IL.w₁", "W.I.r2IL.w₀", "W.I.r70.k₁",
      "W.I.r70.k₀", "W.I.r70.w₁", "W.I.r70.w₀", "W.I.r70L.k₁", "W.I.r70L.k₀", "W.I.r70L.w₁",
      "W.I.r70L.w₀", "W.I.r7I.k₁", "W.I.r7I.k₀", "W.I.r7I.w₁", "W.I.r7I.w₀", "W.H.qp0.k₁",
      "W.H.qp0.k₀", "W.H.qp0.w₁", "W.H.qp0.w₀", "W.H.qpInf.k₁", "W.H.qpInf.k₀", "W.H.qpInf.w₁",
      "W.H.qpInf.w₀", "W.R4.r40.k₁", "W.R4.r40.k₀", "W.R4.r40.w₁", "W.R4.r40.w₀",
      "W.R4.r4Inf.k₁", "W.R4.r4Inf.k₀", "W.R4.r4Inf.w₁", "W.R4.r4Inf.w₀", "W.R6.r2_diff.u₁",
      "W.R6.r2_diff.u₀", "W.R6.r2_diff.v₁", "W.R6.r2_diff.v₀", "W.R6.r2_diff.w₁",
      "W.R6.r2_diff.w₀", "W.U.dInf", "W.U.lam3", "W.U.lam2", "W.U.mu2", "W.U.mu0", "W.V.D1",
      "W.V.D2", "W.V.L1", "W.V.LR", "W.R6.z1_0", "W.R6.z1_1", "W.R6.z0_0", "W.R6.z0_1", "tInv
      R", "tHomL R", "tHomR R", "tHom2 R"].mapM tm
    let mut seeds := seeds
    for (ty, f, n) in [("R0Idx","W.G.g1",3),("PredRm1Idx","W.G.g0",4)] do
      for k in List.range n do for e in ← elems (← tm ty) do
        seeds := seeds ++ [(mkApp (← tm s!"fun i : {ty} => {f} {k} i") e).headBeta]
    for (f, n, cells) in [("rel3", 2, ["p1r", "p1x", "p1y"]), ("rel3S", 3, ["p0"])] do
      for k in List.range n do for c in cells do
        seeds := seeds ++ [← tm s!"TwistEnd.val _ (W.N3.{f} {k}) .{c} .e"]
    for (f, n) in [("c1", 2), ("c0", 3)] do for k in List.range n do seeds := seeds ++ [← tm s!"W.GN.{f} {k}"]
    for (ty, f) in [
        ("Fin 12", "iotaDiff1Row R W.D W.I"),
        ("Fin 12", "iotaDiff00Row R W.D W.I W.U W.R6"),
        ("Fin 17", "iotaDiff01Row R W.D W.I W.U W.R6"),
        ("Fin 17", "iotaDiff0Row R W.D W.I W.U W.R6"),
        ("Fin 17", "hDiff0Row R W.D W.H"),
        ("Fin 12", "hDiff1Row R W.D W.H ⟨.p1x, rfl⟩"),
        ("Fin 12", "hDiff1Row R W.D W.H ⟨.p1y, rfl⟩"),
        ("Fin 12", "hDiff1Row R W.D W.H ⟨.p1r, rfl⟩")] do
      for e in ← elems (← tm ty) do seeds := seeds ++ [(mkApp (← tm f) e).headBeta]
    for l in ← elems (mkConst ``P1Label) do
      let s ← if (← idxStr l) == "eta" then tm "p1V R (aEta R)" else do
        let h ← mkDecideProof (← mkEq (mkApp (mkConst ``P1Label.isPin) l) (mkConst ``Bool.false))
        mkAppM ``DFunLike.coe #[← tm "(p1LocVHom R true).toAlgebraHom", ← mkAppOptM ``pA #[R, iR, mkConst ``Bool.true, l, h]]
      seeds := seeds ++ [s]
    let _ ← buildTable `IntegralARC.Tables.V #[R, iR, W] R iR (← tm "vAlg R") seeds.toArray
      { data := some (← tm "W.D"), phase }

end IntegralARC.Tables
