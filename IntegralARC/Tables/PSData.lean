/-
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
  let pos := #[404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 456, 78, 79, 80, 81, 82]
  fn `pos nat (pos.map mkRawNatLit)
  let mut act := Array.replicate 1393 0
  for h : k in [0:pos.size] do act := act.set! pos[k] (k + 1)
  fn `act nat (act.map mkRawNatLit)
  fn `base nat (#[0, 0, 1, 0, 4, 4, 4, 4, 4, 4, 4, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 7, 4, 5, 7, 6, 7, 7].map mkRawNatLit)
  fn `vt nat (#[527, 527, 527, 525, 532, 532, 532, 532, 532, 532, 532, 532, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 526, 528, 529, 530, 530, 530].map mkRawNatLit)
  fn `dg (mkConst ``Int) (#[0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0].map intLitE)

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
