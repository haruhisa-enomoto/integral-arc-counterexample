/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SPTable
public import IntegralARC.Tables.SPLab
public import IntegralARC.ProjectiveLine.PSTests

/-! # The labels on the successor, read in the union for `S ⊗ P` -/

@[expose] public noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.LetterSys IntegralARC.Tables IntegralARC.WordPoly

variable {R : Type} [CommRing R] (Q : PredStrict R)

variable (R) in
/-- The successor homomorphism on the labels. -/
abbrev succRho : (p1Alg R true).Hom (TwistEnd.dga (uS R)) := (p1SuccHom R true).comp (p1LocVHom R true)

lemma lab_same : ∀ k < 120, MS.lab k = MP.lab k := by
  have h : ((List.range 120).all fun k ↦ decide (MS.lab k = MP.lab k)) = true := by decide +kernel
  intro k hk
  simpa using List.all_eq_true.mp h k (List.mem_range.mpr hk)

lemma rhoV_pos : ∀ k < 121, rhoV Q (PS.pos k) = (p1LocVHom R true).toAlgebraHom (labE R k) := by
  intro k hk
  by_cases h : k < 120
  · have e : rhoV Q (PS.pos k) = L.rho R true (vAlg R) (p1LocVHom R true) (8 + k) := by
      have := rhoV_labV Q (8 + k) (by omega)
      rw [← this, labV, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rw [e, labE_lab k h, lrho_id (p1LocVHom R true) (8 + k) (by omega)]
  · obtain rfl : k = 120 := by omega
    rfl

include Q in
theorem succRho_lists {k : ℕ} (hk : k < 121) : OData.Lists SPO.o (rhoU R) sCell (SPO.o.N k)
    fun b' b ↦ TwistEnd.val (uS R) ((succRho R).toAlgebraHom (labE R k)) b' b := fun a i ↦ by
  have h := mat_all Q (show k < 126 by omega) a i
  rw [rhoV_pos Q k hk] at h
  exact h

theorem succ_del : OData.Lists SPO.o (rhoU R) sCell SPO.o.δ (uS R).δ := fun a i ↦ del_all a i

/-! ### The specifications in an extension of the union -/

lemma matOK_allS : ((List.range 121).all fun k ↦ SPO.o.matOK SP.u (SPO.o.N k)) = true := by decide +kernel
lemma bdF_allS : ((List.range 121).all fun k ↦ SRow.bd 29 (SPO.F k)) = true := by decide +kernel

lemma pos_lt : ∀ k < 121, PS.pos k < 1393 := by
  have h : ((List.range 121).all fun k ↦ decide (PS.pos k < 1393)) = true := by decide +kernel
  intro k hk
  simpa using List.all_eq_true.mp h k (List.mem_range.mpr hk)

/-- The composite is cut at the vertices. -/
abbrev spHdiag := p1CompSP_hdiag R (pS Q) Q.W.hom PredIdx.vert (predRho_vert Q)

variable {ρ : ℕ → (PointAlg.alg (pS Q)).A} (hρ : ∀ a < 1683, ρ a = spRhoL Q a)
include hρ

theorem spEvC : OData.EvC (pS Q) Q.W.hom SP.u (rhoU R) ρ := fun p hp hn ↦ by
  refine Eq.trans ?_ (UData.eval_C (u := SP.u) (T := pS Q) (σ := Q.W.hom) (ρA := rhoV Q) (ρC := rhoU R)
    (E := pCell) p hp hn)
  refine eval_congr (n := 1683) (fun a ha ↦ hρ a ha) (p := SP.u.toC p) ?_
  simp only [UData.toC, rename, below, List.all_eq_true, List.mem_map, decide_eq_true_eq] at hp ⊢
  rintro _ ⟨t, ht, rfl⟩ a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have := hp t ht b hb
  change b < 255 at this
  change 1393 + b < 1683
  omega

theorem spCellSpec : OData.CellSpec (pS Q) Q.W.hom (uS R) SPO.o SP.u (rhoU R) sCell ρ where
  δ := succ_del
  ok := by decide +kernel
  dg := degB
  bs b := by
    rw [show SPO.o.bs b = (sCell b).base.val from baseB b, hρ _ (by
      have := (sCell b).base.2
      change 1393 + _ < 1683
      omega)]
    refine (UData.rho_C' (u := SP.u) (show (sCell b).base.val < 255 by have := (sCell b).base.2; omega)).trans ?_
    rw [rhoU_e]
    rfl

theorem spLabSpec : OData.LabSpec (pS Q) (succRho R) SPO.o SP.u (rhoU R) sCell ρ (labE R) (p1LocVHom R true) where
  mem _ hk := labE_mem hk
  lists _ hk := succRho_lists Q hk
  ok k hk := List.all_eq_true.mp matOK_allS k (List.mem_range.mpr hk)
  letter k hk := by
    have h := pos_lt k hk
    rw [show SPO.o.lc k = PS.pos k from rfl, hρ _ (by omega)]
    exact (UData.rho_A (u := SP.u) h).trans (congrArg _ (rhoV_pos Q k hk))
  bd k hk := List.all_eq_true.mp bdF_allS k (List.mem_range.mpr hk)

end IntegralARC.ProjectiveLine
