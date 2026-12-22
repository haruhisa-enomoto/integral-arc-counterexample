/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import IntegralARC.Kernel.LadderSplit
import IntegralARC.Tables.PSLabOK
import IntegralARC.Tables.SPLabOK
meta import IntegralARC.Meta.Table

/-! # Recompute the ten long equations from the comparison maps

Run from the package root. The inputs to this program are the labels and
the two ladders. None of the four files of normal forms is imported.
The polynomial operations are exactly those in the proofs.

`lake env lean -s65536 scripts/RegeneratePieces.lean` verifies all four
files byte for byte. To write fresh files instead, set `PIECE_OUTPUT` to
an existing directory. To run one group, set `PIECE_FILE` to its stem
(`psPieces`, `psPieces2`, `spPieces` or `spPieces2`).
-/

open IntegralARC.Kernel IntegralARC.Kernel.LetterSys IntegralARC.WordPoly
open IntegralARC.Tables IntegralARC.ProjectiveLine
open Lean Meta

namespace PieceData

set_option maxHeartbeats 0
set_option maxRecDepth 150000

structure Equation where
  sys : LetterSys
  bound : ℕ
  vals : Vals
  letters : List ℕ
  width : ℕ
  terms : Poly

def normal (e : Equation) (p : Poly) : Poly :=
  collect (xred e.sys e.bound e.vals e.letters p)

noncomputable section

def ps112 : Equation := ⟨PSL.S, 2187, PSL.E, PSO.us 3950, 1500, PSO.o.eqn PS.u PSL.S 112 30⟩
def ps113 : Equation := ⟨PSL.S, 2187, PSL.E, PSO.us 3985, 1500, PSO.o.eqn PS.u PSL.S 113 30⟩
def ps115 : Equation := ⟨PSL.S, 2187, PSL.E, PSO.us 4055, 1500, PSO.o.eqn PS.u PSL.S 115 30⟩
def ps185 : Equation :=
  ⟨PSL.S, 2043, PSL.E, PSL.s185.us 16, 1500, (PSL.s185.block psT).closedP PSL.S 0 16⟩

def sp0 : Equation := ⟨SPL.S, 1762, SPL.E, [], 2000, (SPL.s29.block spT).closedP SPL.S 0 0⟩
def sp1 : Equation :=
  ⟨SPL.S, 1762, SPL.E, SPL.s29.us 1, 2000, (SPL.s29.block spT).closedP SPL.S 1 0⟩
def sp112 : Equation := ⟨SPL.S, 1900, SPL.E, [], 2000, SPO.o.eqn SP.u SPL.S 112 24⟩

def sp111 : Equation := ⟨SPL.S, 1900, SPL.E, SPO.us 3243, 2000, SPO.o.eqn SP.u SPL.S 111 24⟩
def sp113 : Equation := ⟨SPL.S, 1900, SPL.E, SPO.us 3301, 2000, SPO.o.eqn SP.u SPL.S 113 24⟩
def sp115 : Equation := ⟨SPL.S, 1900, SPL.E, SPO.us 3359, 2000, SPO.o.eqn SP.u SPL.S 115 24⟩

end

meta section

/-- Reduce the unsplit polynomial just once, then normalize each chunk separately. -/
def compute (name : Name) : Elab.TermElabM Json := do
  let label := name.getString!
  let e := mkConst name
  let width := IntegralARC.Reify.natOf (← Meta.reduce (mkApp (mkConst ``Equation.width) e))
  if width == 0 then throwError "invalid piece width for {name}"
  let raw ← Meta.withFreshCache <| Meta.reduce (mkApp (mkConst ``Equation.terms) e)
  let terms := IntegralARC.Reify.listE raw
  if terms.isEmpty then throwError "empty equation {name}"
  let ty ← inferType terms.head!
  let mut result := #[]
  for piece in terms.toChunks width do
    let p ← mkListLit ty piece
    let q ← Meta.withFreshCache <| Meta.reduce (mkApp2 (mkConst ``normal) e p)
    result := result.push (toJson (IntegralARC.Reify.readPoly q))
    IO.println s!"{label} piece {result.size}"
    (← IO.getStdout).flush
  IO.println s!"{label} has {terms.length} terms, {result.size} pieces"
  return Json.arr result

run_elab do
  let selected ← IO.getEnv "PIECE_FILE"
  let out ← IO.getEnv "PIECE_OUTPUT"
  let groups := [("psPieces", [``ps112, ``ps113, ``ps115]), ("psPieces2", [``ps185]),
    ("spPieces", [``sp0, ``sp1, ``sp112]), ("spPieces2", [``sp111, ``sp113, ``sp115])]
  if let some pick := selected then
    unless groups.any (fun g ↦ g.1 == pick) do throwError "unknown PIECE_FILE {pick}"
  for (stem, eqs) in groups do
    if selected.isNone || selected == some stem then
      let data := (Json.arr (← eqs.toArray.mapM compute)).compress
      let file := stem ++ ".json"
      if let some dir := out then
        IO.FS.writeFile (System.FilePath.mk dir / file) data
      else
        let supplied ← IO.FS.readFile (System.FilePath.mk "IntegralARC/Tables/Data" / file)
        unless data == supplied do throwError "different normal forms in {file}"
        IO.println s!"{file} reproduced byte for byte"

end

end PieceData
