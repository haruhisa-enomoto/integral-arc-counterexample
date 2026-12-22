/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredHom
public import IntegralARC.ProjectiveLine.LetterSpecs

/-! # Letters of the predecessor

Values of fields that do not reduce, and the differentials of the two large families of row
primitives. Used by `Meta/TableV.lean`. -/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

section Congr

variable {R : Type} [CommRing R]

lemma pcongr_h₁ {r : Fin 8} {sP : (vAlg R).A} {m : ℤ} {x₁ x₀ y₁ y₀ : (vAlg R).A}
    (p : PNullAt R r sP m x₁ x₀) (h1 : x₁ = y₁) (h0 : x₀ = y₀) : (p.congr h1 h0).h₁ = p.h₁ := by
  subst h1 h0; rfl

variable (R) (D : PredData R) (I : PredIotaData R D) (U : PredNuInfData R) (R6 : PredRel6Data R D I U)

lemma a2Diff5'_h₁ : (a2Diff5' R D I U R6).h₁ = (a2Diff5 R D I U R6).h₁ := pcongr_h₁ ..
lemma b2Diff5'_h₁ : (b2Diff5' R D I U R6).h₁ = R6.b2_diff.h₁ := pcongr_h₁ ..
lemma c3Diff5'_h₁ : (c3Diff5' R D I U R6).h₁ = (c3Diff5 R D I U R6).h₁ := pcongr_h₁ ..

end Congr

section Rows

variable (R : Type) [CommRing R]

lemma predJ1Row_d (D : PredData R) (i : R0Idx) (b : Fin 12) :
    predJ1Cocycle R i b = (∑ c : Fin 12, predJ1Row R i c * p1V R (tri2_0Del R c b)) +
      ((0 : ℤ).negOnePow : ℤ) •
        ((∑ j : R0Idx, p1PredDelta R D i.1 j.1 * predJ1Row R j b) +
        ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (predJ1Row R i b)) :=
  drinRowContract_eq (k := .inl 7) (predJ1Cocycle_spec R D) (predJ1Cocycle_d R D) i b

lemma predJ0Row_d (D : PredData R) (p : PredRm1Idx) (b : Fin 17) :
    predJ0Cocycle R D p b = (∑ c : Fin 17, predJ0Row R D p c * p1V R (tri2_1Del R c b)) +
      ((0 : ℤ).negOnePow : ℤ) •
        ((∑ q : PredRm1Idx, predRm1Delta R D p q * predJ0Row R D q b) +
        ((p.deg).negOnePow : ℤ) • (vAlg R).d (predJ0Row R D p b)) :=
  drinRowContract_eq (k := .inl 8) (predJ0Cocycle_spec R D) (predJ0Cocycle_d R D) p b

end Rows

end IntegralARC.ProjectiveLine
