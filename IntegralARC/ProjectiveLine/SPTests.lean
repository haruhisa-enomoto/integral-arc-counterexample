/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SPTable
public import IntegralARC.ProjectiveLine.PSTests
public import IntegralARC.ProjectiveLine.PredRelRow

/-! # The tests used over the union for `S ⊗ P`

Besides three tests over the diagonal there is one for the comparison of `γ`: the complex
`predRelTotal` with 138 cells. Its matrix is written with the tables of the predecessor. -/

@[expose] public noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.LetterSys IntegralARC.Tables IntegralARC.WordPoly
open scoped BigOperators

/-! ### The comparison complex in letters -/

/-- The four kinds of cells of `predRelTotal`. -/
inductive RelCode : Type
  | p0 (a : ℕ)
  | p1
  | m (a p : ℕ)
  | t (a r : ℕ)

namespace RelCode

/-- The cell with a given number. -/
def dec (j : ℕ) : RelCode :=
  if j < 2 then .p0 j else if j = 2 then .p1 else if j < 114 then .m ((j - 3) / 37) ((j - 3) % 37)
    else .t ((j - 114) / 12) ((j - 114) % 12)

/-- Entries of the label `k` and of the differential on the predecessor. -/
def ent (k a i : ℕ) : Poly := SRow.ent (PSO.o.N k a) i
def del (a i : ℕ) : Poly := SRow.ent (MPd.tab a) i

def neg (p : Poly) : Poly := scale (-1) p

/-- The cell of the predecessor below a cell of `R̃(-1)₀`. -/
def pc (p : ℕ) : ℕ := if p < 12 then 4 + p else p - 8

/-- The homotopy `h₀` on `R̃(-1)₀`. -/
def eH (p : ℕ) : Poly := if p < 12 then ent 6 2 (pc p) else if p < 24 then ent 6 3 (pc p) else neg (ent 7 0 (pc p))

/-- The differential of `R̃(-1)₀`. -/
def rm (p q : ℕ) : Poly :=
  if p < 12 then (if q < 12 then del (pc p) (pc q) else if q < 24 then [] else ent 2 (pc p) (pc q))
  else if p < 24 then (if q < 12 then [] else if q < 24 then del (pc p) (pc q) else neg (ent 3 (pc p) (pc q)))
  else (if q < 24 then [] else neg (del (pc p) (pc q)))

/-- The identity from the summand `c` of `R̃(-1)₀` to `R̃₀`. -/
def kr (c p r : ℕ) : Poly := if p = 12 * c + r then [(1, [PSO.base (4 + r)])] else []

/-- The matrix of `predRelTotal`. -/
def mat : RelCode → RelCode → Poly
  | .p0 a, .p1 => [(-1, [if a = 0 then 404 else 405])]
  | .p0 a, .m b q => if a = b then wrap [405] [] (eH q) else if a = 1 ∧ b = 2 then wrap [404] [] (eH q) else []
  | .p0 a, .t b r => if a = b then (if a = 0 then ent 6 1 (4 + r) else neg (ent 6 1 (4 + r))) else []
  | .p1, .t b r => if b = 0 then ent 6 2 (4 + r) else []
  | .m a p, .m b q => if a = b then neg (rm p q) else []
  | .m a p, .t b r => if b = 0 then (if a = 0 then kr 1 p r else if a = 1 then kr 0 p r else [])
      else (if a = 1 then neg (kr 1 p r) else if a = 2 then kr 0 p r else [])
  | .t a p, .t b r => if a = b then del (4 + p) (4 + r) else []
  | _, _ => []

/-- Degrees. -/
def deg : RelCode → ℤ
  | .p0 _ => 2
  | .p1 => 1
  | .m _ p => if p < 24 then 1 + PSO.dg (pc p) else PSO.dg (pc p)
  | .t _ p => PSO.dg (4 + p)

/-- Letters of the vertices. -/
def vtx : RelCode → ℕ
  | .p0 _ => 527
  | .p1 => 525
  | .m _ p => PSO.base (pc p)
  | .t _ p => PSO.base (4 + p)

lemma vert_r0 : ∀ r : Fin 12, (pCell ⟨4 + r, by omega⟩).vert = 2 := by decide +kernel
lemma vert_r1 : ∀ r : Fin 13, (pCell ⟨16 + r, by omega⟩).vert = 3 := by decide +kernel

/-- The cells at the vertex `2`. -/
def r0C (r : ℕ) : R0Idx := if h : r < 12 then ⟨pCell ⟨4 + r, by omega⟩, vert_r0 ⟨r, h⟩⟩ else ⟨.r0a 0, rfl⟩

/-- The cells at the vertex `3`. -/
def r1C (r : ℕ) : R1Idx := if h : r < 13 then ⟨pCell ⟨16 + r, by omega⟩, vert_r1 ⟨r, h⟩⟩ else ⟨.r1a 0, rfl⟩

/-- The cells of `R̃(-1)₀`. -/
def rmC (p : ℕ) : PredRm1Idx := if p < 12 then .r0x (r0C p) else if p < 24 then .r0y (r0C (p - 12)) else .r0r (r1C (p - 24))

/-- The cell of a code. -/
def cell : RelCode → PredRelIdx
  | .p0 a => relP0 (if a = 0 then 0 else 1)
  | .p1 => relP1
  | .m a p => relM (if a = 0 then 0 else if a = 1 then 1 else 2) (rmC p)
  | .t a r => relT (if a = 0 then 0 else 1) (r0C r)

end RelCode

/-- The test for the comparison of `γ`, in the letters of `p1LocV R true`. -/
def relTest : TestData :=
  ⟨138, fun j ↦ (RelCode.dec j).deg, fun j ↦ (RelCode.dec j).vtx, fun j i ↦ (RelCode.dec j).mat (RelCode.dec i)⟩

/-- The tests over the union: three over `p1LocV R true`, one over `p1LocU R true`. -/
noncomputable def spT : ℕ → TestData
  | 0 => ((mkTest 5 T5.deg T5.v T5.L).ren labV).ren id
  | 1 => ((mkTest 8 T6.deg T6.v T6.L).ren labV).ren id
  | 2 => relTest.ren id
  | _ => (mkTest 2 T0.deg T0.v T0.L).ren (1393 + ·)

end IntegralARC.ProjectiveLine
