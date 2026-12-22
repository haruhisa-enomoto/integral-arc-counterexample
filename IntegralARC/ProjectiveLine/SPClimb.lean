/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.SPLadder
public import IntegralARC.Tables.SPSplitAll
public import IntegralARC.ProjectiveLine.SPContr

/-! # The letters of the ladder for `S ⊗ P` -/

@[expose] public noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.LetterSys IntegralARC.Tables IntegralARC.WordPoly
open scoped BigOperators

variable {R : Type} [CommRing R] (Q : PredStrict R)

lemma spClosed : SPL.S.Closed 1683 := (closed_zero _).step rfl (by decide +kernel)

lemma spStart : Ladder SPL.S SPL.E (spRhoL Q) 1683 (spRhoL Q) 1683 where
  good := (spGood Q).congrZ SPL.agree rfl
  old _ _ := rfl
  le := le_rfl
  closed := spClosed
  val := (spVal Q).glue

lemma spShape : SPQ.K.shape SPL.S 1762 = true :=
  Block.shape_of_rows rfl (fun j hj ↦ SPQ.shapeOK.all j (Nat.zero_le _) hj) (SPQ.endOK.all 6 (by decide) (by decide))

/-- All letters. -/
theorem spClimb : ∃ ρ : ℕ → (PointAlg.alg (pS Q)).A, Ladder SPL.S SPL.E (spRhoL Q) 1683 ρ 1900 := by
  obtain ⟨ρ, h⟩ := (spStart Q).climb le_rfl (UData.relBound spOk) (spContr Q) SPL.step SPL.st rfl 29 fun i hi ↦
    SPL.all i (Nat.zero_le _) hi
  have h : Ladder SPL.S SPL.E (spRhoL Q) 1683 ρ 1762 := h
  refine h.step_col le_rfl (UData.relBound spOk) (t := 2) (spContr Q 2 (by decide)) _ _ _ _ spShape
    (SPQ.endOK.all 7 (by decide) (by decide)) (fun j hj ↦ ?_) fun j hj ↦ ?_
  · have h1 := SPQ.rowOK.all j (Nat.zero_le _) hj
    simp only [SPQ.rowOK, Bool.and_eq_true, Bool.or_eq_true] at h1
    rcases h1.1 with h2 | h2
    · have h3 := Nat.le_of_ble_eq_true h2
      interval_cases j
      · exact eval_zero_of_pieces (s := 2000) (m := 4) h.good h.val (SPQ.endOK.all 0 (by decide) (by decide)) SPQ.r0OK.all
          (SPQ.endOK.all 3 (by decide) (by decide))
      · exact eval_zero_of_pieces (s := 2000) (m := 8) h.good h.val (SPQ.endOK.all 1 (by decide) (by decide)) SPQ.r1OK.all
          (SPQ.endOK.all 4 (by decide) (by decide))
    · exact eval_zeroX h.good h.val h2
  · have h1 := SPQ.rowOK.all j (Nat.zero_le _) hj
    simp only [SPQ.rowOK, Bool.and_eq_true] at h1
    exact h1.2

end IntegralARC.ProjectiveLine
