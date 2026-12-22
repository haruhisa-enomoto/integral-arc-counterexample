/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.PSLab

/-! # Union of the tables over `p1LocV R true` and `p1LocU R true`: the data

The cells are those of the predecessor. The letters that act on them are the labels and `eta`; they are
the letters `8, …, 127` and `254` of the table over `p1LocU R true`. -/

@[expose] public noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace IntegralARC.Tables.SP

open IntegralARC.Kernel IntegralARC.Kernel.LetterSys

/-- The data of the union. -/
def u : UData where
  nA := 1393
  nC := 255
  nc := 35
  act c := if 8 ≤ c ∧ c < 128 then c - 7 else if c = 254 then 121 else 0
  M k := PSO.o.N k
  δ b := MPd.tab b
  dg := PSO.dg
  base := PSO.base
  vert := PSO.vt

end IntegralARC.Tables.SP
