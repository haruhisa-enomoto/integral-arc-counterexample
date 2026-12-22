/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Meta.Mats
public import IntegralARC.Meta.TermString
public import IntegralARC.Tables.U
public import IntegralARC.Tables.V
public import IntegralARC.ProjectiveLine.PredStrict
public import IntegralARC.ProjectiveLine.SuccStrict
public meta import IntegralARC.Meta.Mats
public meta import IntegralARC.Meta.TermString

/-! # The matrices of the labels on the successor and on the predecessor -/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open IntegralARC.Kernel

variable (R : Type) [CommRing R]

/-- Entries of the labels on the predecessor. -/
abbrev predMat (W : PredPackage R) (lab : ℕ → P1Label) (j : ℕ) (a i : PredIdx) : (vAlg R).A :=
  TwistEnd.val (p1PredData R W.D) (p1PredLabelImg R W.D W.H W.R4 W.I W.NF (lab j)) a i

/-- The differential of the predecessor. -/
abbrev predDel (W : PredPackage R) (_ : ℕ) (a i : PredIdx) : (vAlg R).A := (p1PredData R W.D).δ a i

variable {R}

/-- Entries of the labels on the successor without `η`. -/
abbrev succMat {D : SuccNuRel3Data R false} (G : SuccGammaData R false D) (lab : ℕ → P1Label) (j : ℕ)
    (a i : SuccIdx) : (p1LocU R false).A :=
  TwistEnd.val (p1SuccDataU R false) (p1SuccLabelImg R false (mkSuccNuFull R false D G) (lab j)) a i

/-- The five matrices at infinity. -/
def infMat {D : SuccNuRel3Data R false} (X : SuccInfCols R D) : ℕ → SMatU R false
  | 0 => X.dI
  | 1 => X.l3
  | 2 => X.l2
  | 3 => X.m2
  | _ => X.m0

/-- Entries of the matrices at infinity. -/
abbrev succInf {D : SuccNuRel3Data R false} (X : SuccInfCols R D) (j : ℕ) (a i : SuccIdx) : (p1LocU R false).A :=
  TwistEnd.val (p1SuccDataU R false) (infMat X j) a i

variable (R) in
/-- The differential of the successor. -/
abbrev succDel (_ : ℕ) (a i : SuccIdx) : (p1LocU R false).A := (p1SuccDataU R false).δ a i

end IntegralARC.ProjectiveLine

end

public meta section

namespace IntegralARC.Tables

open Lean Meta Elab Term IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift
  IntegralARC.Reify TauCeti TauCeti.PathAlgebra

/-- Positions `(a, i)` with `a` at the vertex `t` and `i` at the vertex `s`. -/
def posAt (cells : Array Expr) (vert : Name) (t s : String) : MetaM (Array (Nat × Nat)) := do
  let vs ← cells.mapM fun c => idxStr (mkApp (mkConst vert) c)
  let mut out := #[]
  for a in List.range cells.size do
    if vs[a]! == t then for i in List.range cells.size do
      if vs[i]! == s then out := out.push (a, i)
  return out

/-- Positions of a label. -/
def posOf (cells : Array Expr) (vert : Name) (l : Expr) : MetaM (Array (Nat × Nat)) := do
  posAt cells vert (← idxStr (mkApp (mkConst ``P1Label.tgt) l)) (← idxStr (mkApp (mkConst ``P1Label.src) l))

/-- Positions of equal vertices. -/
def posDiag (cells : Array Expr) (vert : Name) : MetaM (Array (Nat × Nat)) := do
  let mut out := #[]
  for v in List.range 8 do out := out ++ (← posAt cells vert (toString v) (toString v))
  return out

/-- The labels other than `eta`, in the order of the tables. -/
def labs0 : MetaM (Array Expr) := do
  let ls ← elems (mkConst ``P1Label)
  return (← ls.filterM fun l => return (← idxStr l) != "eta").toArray

/-- Add the list of labels as a function. -/
def addLabs (nm : Name) (ls : Array Expr) : MetaM Unit :=
  addFn nm (mkForall `a .default (mkConst ``Nat) (mkConst ``P1Label)) (raFun (mkConst ``P1Label) ls) .opaque

/-- Run with the base table `V` over a predecessor package. -/
def withV (f : Expr → Expr → Expr → Base → TermElabM Unit) : TermElabM Unit := do
  withLocalDeclD `R (mkSort 1) fun R => do
  withLocalDecl `iR .instImplicit (mkApp (mkConst ``CommRing [0]) R) fun iR => do
  withLocalInstances [(← iR.fvarId!.getDecl)] do
  withLocalDeclD `W (← tm "PredPackage R") fun W => do
    f R iR W (← loadBase `IntegralARC.Tables.V #[R, iR, W] R iR (← tm "vAlg R"))

/-- Run with the base table `U` over the data of the successor. -/
def withU (f : Expr → Expr → Array Expr → Base → TermElabM Unit) : TermElabM Unit := do
  withLocalDeclD `R (mkSort 1) fun R => do
  withLocalDecl `iR .instImplicit (mkApp (mkConst ``CommRing [0]) R) fun iR => do
  withLocalInstances [(← iR.fvarId!.getDecl)] do
  withLocalDeclD `D (← tm "SuccNuRel3Data R false") fun D => do
  withLocalDeclD `X (← tm "SuccInfCols R D") fun X => do
  withLocalDeclD `G (← tm "SuccGammaData R false D") fun G => do
  withLocalDeclD `N (← tm "SuccGammaNorm R D G") fun N => do
    let xs := #[R, iR, D, X, G, N]
    f R iR xs (← loadBase `IntegralARC.Tables.U xs R iR (← tm "p1LocU R false"))

/-- Matrices of the labels on the predecessor, the last one being that of `eta`. -/
def matsP (nm : Name) : TermElabM Unit := withV fun R _ W b => do
  let ls := (← labs0).push (mkConst ``P1Label.eta)
  addLabs (nm ++ `lab) ls
  let cells := (← elems (mkConst ``PredIdx)).toArray
  let f ← tm "fun l => TwistEnd.val (p1PredData R W.D) (p1PredLabelImg R W.D W.H W.R4 W.I W.NF l)"
  let mats ← ls.mapM fun l => do return (f.beta #[l], ← posOf cells ``PredIdx.vert l)
  buildMats b nm (mkConst ``PredIdx) cells (← mkAppM ``predMat #[R, W, mkConst (nm ++ `lab)]) mats

/-- The differential of the predecessor. -/
def matsPδ (nm : Name) : TermElabM Unit := withV fun R _ W b => do
  let cells := (← elems (mkConst ``PredIdx)).toArray
  buildMats b nm (mkConst ``PredIdx) cells (← mkAppM ``predDel #[R, W])
    #[(← tm "(p1PredData R W.D).δ", ← posDiag cells ``PredIdx.vert)]

/-- Matrices of the labels on the successor. -/
def matsS (nm : Name) : TermElabM Unit := withU fun _ _ xs b => do
  let ls ← labs0
  addLabs (nm ++ `lab) ls
  let cells := (← elems (mkConst ``SuccIdx)).toArray
  let f ← tm "fun l => TwistEnd.val (p1SuccDataU R false) (p1SuccLabelImg R false (mkSuccNuFull R false D G) l)"
  let mats ← ls.mapM fun l => do return (f.beta #[l], ← posOf cells ``SuccIdx.vert l)
  buildMats b nm (mkConst ``SuccIdx) cells (← mkAppM ``succMat #[xs[4]!, mkConst (nm ++ `lab)]) mats

/-- The matrices at infinity. -/
def matsSInf (nm : Name) : TermElabM Unit := withU fun _ _ xs b => do
  let cells := (← elems (mkConst ``SuccIdx)).toArray
  let mats ← [("dI", "4"), ("l3", "3"), ("l2", "2"), ("m2", "1"), ("m0", "0")].toArray.mapM fun (m, v) => do
    return (← tm s!"TwistEnd.val (p1SuccDataU R false) X.{m}", ← posAt cells ``SuccIdx.vert v "4")
  buildMats b nm (mkConst ``SuccIdx) cells (← mkAppM ``succInf #[xs[3]!]) mats

/-- The differential of the successor. -/
def matsSδ (nm : Name) : TermElabM Unit := withU fun R iR _ b => do
  let cells := (← elems (mkConst ``SuccIdx)).toArray
  buildMats b nm (mkConst ``SuccIdx) cells (mkApp2 (mkConst ``succDel) R iR)
    #[(← tm "(p1SuccDataU R false).δ", ← posDiag cells ``SuccIdx.vert)]

/-- Number of a letter. -/
def codeOf (b : Base) (s : String) : MetaM Nat := do
  let some n := b.code[s]? | throwError "no letter {s}"
  return n

/-- The values of `γ` at infinity on the successor side. -/
def valsU (nm : Name) : TermElabM Unit := withU fun _ _ xs b => do
  withLocalDeclD `h1 (← tm "G.g1 2 = X.a1") fun h1 => do
  withLocalDeclD `h0 (← tm "G.g0 3 = X.a0") fun h0 => do
  withLocalDeclD `t1 (← tm "N.c1 1 = X.t1 - h1Sum R (G.g0 2)") fun t1 => do
  withLocalDeclD `t0 (← tm "N.c0 2 = X.t0") fun t0 => do
    let mut vs := #[(← codeOf b "G.g1[2]", ← tm "X.a1", h1), (← codeOf b "N.c1[1]", ← tm "X.t1 - h1Sum R (G.g0 2)", t1)]
    for a in List.range 3 do
      vs := vs.push (← codeOf b s!"G.g0[3,{a}]", ← tm s!"X.a0 {a}", ← mkAppM ``congrFun #[h0, ← tm s!"({a} : Fin 3)"])
      vs := vs.push (← codeOf b s!"N.c0[2,{a}]", ← tm s!"X.t0 {a}", ← mkAppM ``congrFun #[t0, ← tm s!"({a} : Fin 3)"])
    buildVals b nm b.N (xs ++ #[h1, h0, t1, t0]) vs

/-- The values of `γ` at infinity on the predecessor side. -/
def valsV (nm : Name) : TermElabM Unit := do
  withLocalDeclD `R (mkSort 1) fun R => do
  withLocalDecl `iR .instImplicit (mkApp (mkConst ``CommRing [0]) R) fun iR => do
  withLocalInstances [(← iR.fvarId!.getDecl)] do
  withLocalDeclD `Q (← tm "PredStrict R") fun Q => do
    let b ← loadBase `IntegralARC.Tables.V #[R, iR, ← tm "Q.W"] R iR (← tm "vAlg R")
    let mut vs := #[(← codeOf b "GN.c1[1]",
        ← tm "predT1 R Q.W.D Q.W.H Q.W.N3 Q.W.U + ∑ p : PredRm1Idx, eH0 R Q.W.D Q.W.H p * Q.W.G.g0 2 p", ← tm "Q.c1"),
      (← codeOf b "GN.c0[2]", ← tm "predT0 R Q.W.D Q.W.H Q.W.U", ← tm "Q.c0")]
    let f ← tm "fun r => cmpK1 R Q.W.D Q.W.H Q.W.N3 Q.W.U r"; let f' ← tm "fun r => Q.W.G.g1_two r"
    let g ← tm "fun p => cmpK0 R Q.W.D Q.W.U p"; let g' ← tm "fun p => Q.W.G.g0_three p"
    for r in ← elems (← tm "R0Idx") do
      vs := vs.push (← codeOf b s!"G.g1[2,{← idxStr r}]", f.beta #[r], f'.beta #[r])
    for p in ← elems (mkConst ``PredRm1Idx) do
      vs := vs.push (← codeOf b s!"G.g0[3,{← idxStr p}]", g.beta #[p], g'.beta #[p])
    buildVals b nm b.N #[R, iR, Q] vs { pre := "Q.W." }

end IntegralARC.Tables
