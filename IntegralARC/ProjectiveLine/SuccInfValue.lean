/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.S
public import IntegralARC.ProjectiveLine.SuccInfCols
public import IntegralARC.Meta.TableTac
public meta import IntegralARC.Meta.TableTac

/-! # The values of the successor `γ` at infinity satisfy their equations -/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Tables
open scoped BigOperators

variable {R : Type} [CommRing R] {D : SuccNuRel3Data R false}

lemma ULocSpec.ofTable {j i : Fin 8} {d : ℤ} {x : (p1LocU R false).A}
    (h : x ∈ (p1LocU R false).grading d ∧ p1U R (eP1 R j) * x = x ∧ x * p1U R (eP1 R i) = x) :
    ULocSpec R j i d x := ⟨h.2.1, h.2.2, h.1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The explicit values at infinity. -/
def SuccInfCols.infVal (X : SuccInfCols R D) : SuccInfVal R D where
  κ := X.kap
  A1 := X.a1
  A0 := X.a0
  T1 := X.t1
  T0 := X.t0
  κ_spec := .ofTable (table_hom% (S.good R D X) X.kap)
  A1_spec := .ofTable (table_hom% (S.good R D X) X.a1)
  A0_spec a := by
    fin_cases a
    · exact .ofTable (table_hom% (S.good R D X) (X.a0 0))
    · exact .ofTable (table_hom% (S.good R D X) (X.a0 1))
    · exact .ofTable (table_hom% (S.good R D X) (X.a0 2))
  T1_spec := .ofTable (table_hom% (S.good R D X) X.t1)
  T0_spec p := by
    fin_cases p
    · exact .ofTable (table_hom% (S.good R D X) (X.t0 0))
    · exact .ofTable (table_hom% (S.good R D X) (X.t0 1))
    · exact .ofTable (table_hom% (S.good R D X) (X.t0 2))
  d_κ := by table_eq S.good R D X
  A0_y := rfl
  A0_r := rfl
  d_A1 := by table_eq S.good R D X
  d_A0 a := by fin_cases a <;> table_eq S.good R D X
  d_T1 := by table_eq S.good R D X
  d_T0 p := by fin_cases p <;> table_eq S.good R D X

end IntegralARC.ProjectiveLine
