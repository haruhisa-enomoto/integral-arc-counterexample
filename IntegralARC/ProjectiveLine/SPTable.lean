/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PSOuter
public import IntegralARC.Tables.SPData

/-! # Union of the tables over `p1LocV R true` and `p1LocU R true` -/

@[expose] public noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.LetterSys IntegralARC.Tables IntegralARC.WordPoly
open scoped BigOperators

variable {R : Type} [CommRing R] (Q : PredStrict R)

/-- The predecessor as a twisted complex over `p1LocV R true`. -/
abbrev pS (Q : PredStrict R) := p1PredData R Q.W.D

lemma rhoU_pos {k : ℕ} (hk : k < 120) : rhoU R (8 + k) = (p1LocUHom R true).toAlgebraHom (labE R k) := by
  rw [labE_lab k hk, lrho_id (p1LocUHom R true) (8 + k) (by omega)]
  exact rhoU_labE R (8 + k) (by omega)

lemma vtP : ∀ a : Fin 35, PSO.vt a = (pCell a).vert.val := by decide +kernel

theorem spSpec : SP.u.Spec (pS Q) Q.W.hom V.S SU (rhoV Q) (rhoU R) pCell where
  gA := V.good R Q.W
  gC := goodU R
  M c hc k hk a i := by
    have hk' : (if 8 ≤ c ∧ c < 128 then c - 7 else if c = 254 then 121 else 0) = k + 1 := hk
    have h : k < 121 ∧ rhoU R c = (p1LocUHom R true).toAlgebraHom (labE R k) := by
      split_ifs at hk' with h1 h2
      · obtain rfl : c = 8 + k := by omega
        exact ⟨by omega, rhoU_pos (by omega)⟩
      · obtain rfl : k = 120 := by omega
        subst h2
        exact ⟨by omega, snocV_self⟩
    rw [h.2]
    exact predRho_lists Q h.1 a i
  δ a i := pred_del Q a i
  f a := (rhoV_e Q _).symm.trans (congrArg (rhoV Q) (pbaseB a).symm)
  dg a := degPB a
  vert a i := by
    change TwistEnd.val (pS Q) (Q.W.hom.toAlgebraHom (rhoU R (PSO.vt a))) _ _ = _
    rw [vtP a, rhoU_e]
    refine (predRho_vert Q _ _ _).trans ?_
    by_cases h : a = i
    · subst h; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
    · rw [ite_eq_right (fun h' ↦ h (pCell.injective h'.1)), ite_eq_right h]

theorem spOk : SP.u.ok V.S SU 121 = true := by decide +kernel

/-- The letters of the union. -/
abbrev spRhoL : ℕ → (PointAlg.alg (pS Q)).A := SP.u.rho (pS Q) Q.W.hom (rhoV Q) (rhoU R) pCell

theorem spGood : (SP.u.sys V.S SU).Good (spRhoL Q) 1683 := UData.good (spSpec Q) spOk

/-- Explicit values in the union. -/
noncomputable def spE : Vals := SP.u.vals (assoc ValsV.vals) (assoc ValsU.vals)

theorem spVal : ValOK (spRhoL Q) 1683 spE :=
  UData.valOK (ValsV.valOK R Q) (valsU R) (by decide +kernel) (by decide +kernel)

end IntegralARC.ProjectiveLine
