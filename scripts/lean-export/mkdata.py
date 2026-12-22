from psy import *
names=A.names[8:128]+['eta']+LAM
pos=[C.ix[x] for x in names]
print('pos',pos); print('base',[A.ix['e%d'%sidx[a]['base']] for a in cellsS]); print('vert',[sidx[a]['vert'] for a in cellsS]); print('dg',[sidx[a]['deg'] for a in cellsS])
src='''/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Meta.Table
public import IntegralARC.Tables.MS
public import IntegralARC.Tables.MSd
public import IntegralARC.Tables.MSinf
public import IntegralARC.Kernel.UnionLadder
public meta import IntegralARC.Meta.Table

/-! # Union of the tables over `p1LocU R true` and `p1LocV R true`: the data

The letters that act on the cells of the successor are the labels, `eta`, and the five elements at
infinity; `pos k` is the letter of the `k`-th of them in the table `V`. -/

@[expose] public noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean IntegralARC.Reify in
run_elab do
  let nat := mkConst ``Nat
  let fn (nm : Name) (t : Expr) (xs : Array Expr) :=
    addFn (`IntegralARC.Tables.PS ++ nm) (mkForall `a .default nat t) (raFun t xs) .opaque
  let pos := #[%s]
  fn `pos nat (pos.map mkRawNatLit)
  let mut act := Array.replicate 1393 0
  for h : k in [0:pos.size] do act := act.set! pos[k] (k + 1)
  fn `act nat (act.map mkRawNatLit)
  fn `base nat (#[%s].map mkRawNatLit)
  fn `vt nat (#[%s].map mkRawNatLit)
  fn `dg (mkConst ``Int) (#[%s].map intLitE)

namespace IntegralARC.Tables.PS

open IntegralARC.Kernel IntegralARC.Kernel.LetterSys

/-- Rows of the matrices: the labels, `eta`, the five elements at infinity. -/
def M (k a : ℕ) : SRow := if k < 120 then MS.tab (k * 29 + a) else
  if k = 120 then (if a = 23 then [(24, [(1, [254])])] else []) else MSinf.tab ((k - 121) * 29 + a)

/-- The data of the union. -/
def u : UData where
  nA := 255
  nC := 1393
  nc := 29
  act := act
  M := M
  δ := fun a ↦ MSd.tab a
  dg := dg
  base := base
  vert := vt

end IntegralARC.Tables.PS
'''
j=lambda l:', '.join(map(str,l))
open('PSData.lean','w').write(src%(j(pos),j([A.ix['e%d'%sidx[a]['base']] for a in cellsS]),j([C.ix['e%d'%sidx[a]['vert']] for a in cellsS]),j([sidx[a]['deg'] for a in cellsS])))
assert ci['e']==23 and ci['h']==24
print(A.ix['eta'],[C.ix['e%d'%i] for i in range(8)],A.n,A.names[-3:])
