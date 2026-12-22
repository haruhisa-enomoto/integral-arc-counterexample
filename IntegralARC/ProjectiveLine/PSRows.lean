/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PSOuter
public import IntegralARC.Tables.PSLabOK
public import IntegralARC.Kernel.ConeHomotopy

/-! # The projections for `P ⊗ S` -/

@[expose] public noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.LetterSys IntegralARC.Tables IntegralARC.WordPoly
open scoped BigOperators

/-- The letters of the ladder. -/
abbrev PSLetters {R : Type} [CommRing R] (Q : PredStrict R) (ρ : ℕ → (PointAlg.alg (uS R)).A) : Prop :=
  Ladder PSL.S PSL.E (psRho Q) 1677 ρ 2187

variable {R : Type} [CommRing R] {Q : PredStrict R} {ρ : ℕ → (PointAlg.alg (uS R)).A} (L : PSLetters Q ρ)

/-- The functional given by a row of the tables. -/
abbrev psRow (ρ : ℕ → (PointAlg.alg (uS R)).A) (r : SRow) (g : PSIdx) : (uAlg R).A :=
  OData.rowF (uS R) (fun (b : PredIdx) (a : SuccIdx) ↦ a.vert = b.base) PSO.o pCell ρ r g

include L

lemma psRow_spec {m : ℤ} {lv v : Fin 8} {r : SRow} (hr : PSO.o.rowOK PS.u PSL.S 2187 m lv v r = true) (g : PSIdx) :
    psRow ρ r g ∈ (uAlg R).grading (m + (psData R Q.W.D).deg g) ∧ eU R lv * psRow ρ r g = psRow ρ r g ∧
      psRow ρ r g * (psData R Q.W.D).f g = psRow ρ r g ∧ (g.vert ≠ v → psRow ρ r g = 0) := by
  obtain ⟨⟨b₀, a⟩, hk⟩ := g
  obtain ⟨b, rfl⟩ := pCell.surjective b₀
  obtain ⟨h1, h2⟩ := OData.rowOK_spec ρ hr b
  obtain ⟨x1, x2, -⟩ := L.good.of_homog h1
  have e : psRow ρ r ⟨(pCell b, a), hk⟩ = PointAlg.row (uS R) (eval ρ (SRow.ent r b)) a :=
    congrArg (fun c : Fin 35 ↦ PointAlg.row (uS R) (eval ρ (SRow.ent r c)) a) (pCell.symm_apply_apply b)
  rw [e]
  refine ⟨?_, ?_, PointAlg.row_right _ _ _, fun h ↦ ?_⟩
  · have h := PointAlg.row_mem (uS R) x1 a
    rw [show PSO.o.dgo b = (pCell b).deg from (degPB b).symm, add_assoc] at h
    exact h
  · have hl : ρ lv = PointAlg.pt (uS R) (eU R lv) := by
      rw [L.old _ (by omega)]
      refine (UData.rho_A (show lv.1 < 255 by omega)).trans (congrArg _ ?_)
      fin_cases lv <;> exact forgetU_e R _
    conv_rhs => rw [← x2, hl, PointAlg.row_pt_mul]
  · rw [h2 fun hv ↦ h ?_, PointAlg.row_zero]
    have h3 : ∀ b : Fin 35, PSO.vt b = (pCell b).vert.val := by decide +kernel
    exact Fin.ext ((h3 b).symm.trans hv)

/-! ### Values of the letters -/

lemma ρU {a : ℕ} (h : a < 255) : ρ a = PointAlg.pt (uS R) (rhoU R a) :=
  (L.old a (by omega)).trans (UData.rho_A h)

lemma ρV {c : ℕ} (h : c < 1393) : ρ (255 + c) = UData.blkσ (uS R) (p1SuccHom R true) (rhoV Q c) :=
  (L.old _ (by omega)).trans (UData.rho_C' h)

lemma ρcell (a : Fin 29) : ρ (1648 + a) = PointAlg.cell (uS R) (sCell a) :=
  (L.old _ (by omega)).trans (UData.rho_cell (u := PS.u) a)

omit L in
lemma row_cell' (c a : SuccIdx) : PointAlg.row (uS R) (PointAlg.cell (uS R) c) a = if a = c then eU R c.base else 0 := rfl

lemma row_cell_blk (a : Fin 29) {c : ℕ} (h : c < 1393) (i : SuccIdx) :
    PointAlg.row (uS R) (ρ (1648 + a) * ρ (255 + c)) i = succVal R (rhoV Q c) (sCell a) i := by
  rw [ρcell L, ρV L h]
  refine (PointAlg.row_mul_blk _ _ _ _).trans ?_
  rw [Finset.sum_eq_single (sCell a)]
  · rw [row_cell', ite_eq_left rfl]
    exact (((p1SuccHom R true).toAlgebraHom (rhoV Q c)).cut _ _).1
  · intro j _ hj
    rw [row_cell', ite_eq_right hj, zero_mul]
  · simp

/-- The equation of a letter at a cell. -/
lemma row_letter_d {a : ℕ} (ha : a < 2187) (i : SuccIdx) :
    (uAlg R).d (PointAlg.row (uS R) (ρ a) i) = PointAlg.row (uS R) (eval ρ (PSL.S.D a)) i +
      ((PSL.S.deg a).negOnePow : ℤ) • ∑ c : SuccIdx, PointAlg.row (uS R) (ρ a) c * (uS R).δ c i := by
  rw [← L.good.d a ha, PointAlg.row_d _ (L.good.mem a ha), sub_add_cancel]

lemma row_letter_spec {a : ℕ} (ha : a < 2187) (l : Fin 8) (hl : PSL.S.l a = l) (i : SuccIdx) :
    USpec R l i.base (PSL.S.deg a + i.deg) (PointAlg.row (uS R) (ρ a) i) where
  left := by
    have h := L.good.left a ha
    have hl' : ρ (PSL.S.l a) = PointAlg.pt (uS R) (eU R l) := by
      rw [hl, ρU L (by omega)]
      refine congrArg _ ?_
      fin_cases l <;> exact forgetU_e R _
    conv_rhs => rw [← h, hl', PointAlg.row_pt_mul]
  right := PointAlg.row_right _ _ _
  mem := PointAlg.row_mem (uS R) (L.good.mem a ha) i

/-! ### The comparison homotopies -/

omit L in
lemma yQ_col (c i : SuccIdx) (hi : i ≠ .q1y) : succVal R (p1V R (yQ R)) c i = 0 := by
  rw [succVal_of_sMat succHom_yQ, val_sSingle, ite_eq_right (fun h ↦ hi h.2), p1u_zero]

omit L in
lemma xQ_col (c i : SuccIdx) (hi : i ≠ .q1x) : succVal R (p1V R (xQ R)) c i = 0 := by
  rw [succVal_of_sMat succHom_xQ, val_sSingle, ite_eq_right (fun h ↦ hi h.2), p1u_zero]

end IntegralARC.ProjectiveLine
