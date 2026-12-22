/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.PSLadder
public import IntegralARC.Tables.PSLabOK
public import IntegralARC.Tables.PSSplit2All

/-! # The letters of the ladder for `P ⊗ S` -/

@[expose] public noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.LetterSys IntegralARC.Tables IntegralARC.WordPoly

variable {R : Type} [CommRing R] (Q : PredStrict R)

lemma psClosed : PSL.S.Closed 1677 := (closed_zero _).step rfl (by decide +kernel)

lemma psStart : Ladder PSL.S PSL.E (psRho Q) 1677 (psRho Q) 1677 where
  good := (psGood Q).congrZ PSL.agree rfl
  old _ _ := rfl
  le := le_rfl
  closed := psClosed
  val := (psVal Q).glue

/-- All letters. -/
theorem psClimb : ∃ ρ : ℕ → (PointAlg.alg (uS R)).A, Ladder PSL.S PSL.E (psRho Q) 1677 ρ 2187 := by
  obtain ⟨ρ, h⟩ := (psStart Q).climb le_rfl (UData.relBound psOk) (psContr Q) PSL.step PSL.st rfl 185 fun i hi ↦
    PSL.all i (Nat.zero_le _) hi
  have h : Ladder PSL.S PSL.E (psRho Q) 1677 ρ 2043 := h
  obtain ⟨p1, p2⟩ := Step.okPart_row_zero (t := 7) (PSL.parts 0 (by decide) (by decide))
  obtain ⟨ρ', h'⟩ : ∃ ρ', Ladder PSL.S PSL.E (psRho Q) 1677 ρ' 2060 := by
    refine h.step_row le_rfl (UData.relBound psOk) (t := 7) (psContr Q 7 (by decide)) _ _ _ _ p1 p2
      (fun l hl ↦ ?_) fun l hl ↦ ?_
    · rcases Nat.lt_or_ge l 16 with h1 | h1
      · exact eval_zeroX h.good h.val
          (Step.okPart_row_succ (t := 7) (PSL.parts (l + 1) (Nat.zero_le _) (Nat.succ_lt_succ h1))).1
      · obtain rfl : l = 16 := le_antisymm (Nat.lt_succ_iff.mp (show l < 17 from hl)) h1
        exact eval_zero_of_pieces (s := 1500) (m := 12) h.good h.val (PSR.endOK.all 0 (by decide) (by decide)) PSR.rOK.all
          (PSR.endOK.all 1 (by decide) (by decide))
    · rcases Nat.lt_or_ge l 16 with h1 | h1
      · exact (Step.okPart_row_succ (t := 7) (PSL.parts (l + 1) (Nat.zero_le _) (Nat.succ_lt_succ h1))).2
      · obtain rfl : l = 16 := le_antisymm (Nat.lt_succ_iff.mp (show l < 17 from hl)) h1
        exact PSR.endOK.all 2 (by decide) (by decide)
  exact h'.climb le_rfl (UData.relBound psOk) (psContr Q) (fun i ↦ PSL.step (186 + i)) (fun i ↦ PSL.st (186 + i)) rfl
    24 fun i hi ↦ PSL.all' (186 + i) (Nat.le_add_right _ _) (Nat.add_lt_add_left hi 186)

end IntegralARC.ProjectiveLine
