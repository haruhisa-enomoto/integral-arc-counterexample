/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.SPLData
public import IntegralARC.Tables.SPLab

/-! # The equations of the labels for `S ⊗ P`: statement -/

@[expose] public noncomputable section

set_option maxRecDepth 100000

namespace IntegralARC.Tables.SPO

open IntegralARC.Kernel IntegralARC.Kernel.LetterSys IntegralARC.WordPoly IntegralARC.ProjectiveLine

/-- The equations of the labels `111`, `112`, `113` and `115` at the cell `24`. -/
def large (n : ℕ) : Bool := Nat.beq n 3243 || Nat.beq n 3272 || Nat.beq n 3301 || Nat.beq n 3359

/-- The conditions on the rows of the label `k`. The equations in `large` are left out; see `SPSplit` and `SPSplit2`. -/
def labOK (k : ℕ) : Bool := SPO.o.rowOK SP.u SPL.S 1900 (SPO.o.dgl k - 1) (evL (SPO.o.tgt k)) (SPO.o.src k) (SPO.F k) &&
  below 121 (SPO.o.dl k) && noNil (SPO.o.dl k) &&
  (List.range 29).all fun b ↦ large (k * 29 + b) || zeroX SPL.S 1900 SPL.E (SPO.us (k * 29 + b)) (SPO.o.eqn SP.u SPL.S k b)

/-- The conditions on the projection at the vertex `v`. -/
def piOK (v : ℕ) : Bool := SPO.o.rowOK SP.u SPL.S 1900 0 (evL v) v (SPO.π v) &&
  (List.range 29).all fun b ↦ zeroX SPL.S 1900 SPL.E [] (SPO.o.eqnπ SP.u SPL.S v b)

end IntegralARC.Tables.SPO
