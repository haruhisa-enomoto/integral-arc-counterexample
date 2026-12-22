/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.CommProdTransfer
public import IntegralARC.PuncturedSquare.SquareMoveCore

/-! # Commutative-product tensor transfer and `psSucc_leftIdemCut_inHull_of_p1`

Splits Step 3 (`oppBim_tensor_leftIdemCut_commProd_iso`) and `psSucc_leftIdemCut_inHull_of_p1`
from `ExtendHull.lean` into modular helpers for fast kernel checking.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Kernel IntegralARC.Kernel.Env
  IntegralARC.Lift IntegralARC.Line IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
  IntegralARC.WindowLift
open TauCeti TauCeti.PathAlgebra
open scoped BigOperators TensorProduct DirectSum GradedTensorProduct

set_option backward.isDefEq.respectTransparency false

section OppBimHullCommSec

variable {R : Type} [CommRing R]

private lemma te_val_mul' {A : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α]
    (T : TwistCol.Data A α) (M N : TwistEnd.Mat T) (j l : α) :
    TwistEnd.val T (M * N) j l = ∑ c : α, TwistEnd.val T M j c * TwistEnd.val T N c l := rfl


private abbrev cpSVV (R : Type) [CommRing R] :=
  @shuffleDGA2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)
private abbrev cpSVU (R : Type) [CommRing R] :=
  @shuffleDGA2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
    (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R)
private abbrev cpSUU (R : Type) [CommRing R] :=
  @shuffleDGA2 R _ 8 8 (p1QU R) (p1QU R) (p1DrinUData R) (p1DrinUData R)
    (p1DrinUIsPin R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (p1DrinU_pinFree R)
private abbrev cpToDiagV (R : Type) [CommRing R] : (cpSVV R).Hom (psShuffleV R) :=
  @shuffleDGA2ToDiag R _ 8 (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
private abbrev cpToDiagU (R : Type) [CommRing R] : (cpSUU R).Hom (psShuffleU R) :=
  @shuffleDGA2ToDiag R _ 8 (p1QU R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)
private abbrev cpDiagToU (R : Type) [CommRing R] : (psShuffleU R).Hom (cpSUU R) :=
  @shuffleDiagToDGA2 R _ 8 (p1QU R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)
private abbrev cpILVV (R : Type) [CommRing R] :=
  @shuffleInclL2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)
private abbrev cpIRVV (R : Type) [CommRing R] :=
  @shuffleInclR2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)
private abbrev cpILVU (R : Type) [CommRing R] :=
  @shuffleInclL2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
    (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R)
private abbrev cpIRVU (R : Type) [CommRing R] :=
  @shuffleInclR2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
    (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R)
private abbrev cpILUU (R : Type) [CommRing R] :=
  @shuffleInclL2 R _ 8 8 (p1QU R) (p1QU R) (p1DrinUData R) (p1DrinUData R)
    (p1DrinUIsPin R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (p1DrinU_pinFree R)
private abbrev cpIRUU (R : Type) [CommRing R] :=
  @shuffleInclR2 R _ 8 8 (p1QU R) (p1QU R) (p1DrinUData R) (p1DrinUData R)
    (p1DrinUIsPin R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (p1DrinU_pinFree R)
private abbrev cpTL (R : Type) [CommRing R] : TwistCol.Data (cpSUU R) SuccIdx :=
  @shuffleLeftData R _ (p1QU R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)
private abbrev cpTR (R : Type) [CommRing R] : TwistCol.Data (cpSVU R) SuccIdx :=
  shuffleRightData (R := R)
private abbrev cpRhoL (R : Type) [CommRing R] : (cpSVU R).Hom (TwistEnd.dga (cpTL R)) :=
  @shuffleLeftHom R _ (p1QU R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)
private abbrev cpRhoR (R : Type) [CommRing R] : (cpSVV R).Hom (TwistEnd.dga (cpTR R)) :=
  shuffleRightHom (R := R)
private abbrev cpBL (R : Type) [CommRing R] :=
  @shuffleLeftBim R _ (p1QU R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)
private lemma cp_htdU_L (a : (p1LocU R true).A) :
    (cpToDiagU R).toAlgebraHom ((cpILUU R).toAlgebraHom a) = (psShuffleUInclL R).toAlgebraHom a :=
  congrArg (fun g ↦ g.toAlgebraHom a) (@shuffleDGA2ToDiag_comp_inclL2 R _ 8 (p1QU R) (p1DrinUData R)
    (p1DrinUIsPin R) (p1DrinU_pinFree R))
private lemma cp_htdU_R (a : (p1LocU R true).A) :
    (cpToDiagU R).toAlgebraHom ((cpIRUU R).toAlgebraHom a) = (psShuffleUInclR R).toAlgebraHom a :=
  congrArg (fun g ↦ g.toAlgebraHom a) (@shuffleDGA2ToDiag_comp_inclR2 R _ 8 (p1QU R) (p1DrinUData R)
    (p1DrinUIsPin R) (p1DrinU_pinFree R))
private lemma cp_htdV_L (a : (p1LocV R true).A) :
    (cpToDiagV R).toAlgebraHom ((cpILVV R).toAlgebraHom a) = (psShuffleVInclL R).toAlgebraHom a :=
  congrArg (fun g ↦ g.toAlgebraHom a) (@shuffleDGA2ToDiag_comp_inclL2 R _ 8 (p1QV R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinV_pinFree R))
private lemma cp_htdV_R (a : (p1LocV R true).A) :
    (cpToDiagV R).toAlgebraHom ((cpIRVV R).toAlgebraHom a) = (psShuffleVInclR R).toAlgebraHom a :=
  congrArg (fun g ↦ g.toAlgebraHom a) (@shuffleDGA2ToDiag_comp_inclR2 R _ 8 (p1QV R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinV_pinFree R))
private lemma cp_hdtU (x : (cpSUU R).A) :
    (cpDiagToU R).toAlgebraHom ((cpToDiagU R).toAlgebraHom x) = x :=
  congrArg (fun g ↦ g.toAlgebraHom x) (@shuffleDiagToDGA2_comp_toDiag R _ 8 (p1QU R) (p1DrinUData R)
    (p1DrinUIsPin R) (p1DrinU_pinFree R))
private lemma cp_htdU_dt (x : (psShuffleU R).A) :
    (cpToDiagU R).toAlgebraHom ((cpDiagToU R).toAlgebraHom x) = x :=
  congrArg (fun g ↦ g.toAlgebraHom x) (@shuffleDGA2ToDiag_comp_diagTo R _ 8 (p1QU R) (p1DrinUData R)
    (p1DrinUIsPin R) (p1DrinU_pinFree R))
private lemma cp_hρL_L (a : (p1LocV R true).A) (j₁ i₁ : SuccIdx) :
    TwistEnd.val (cpTL R) ((cpRhoL R).toAlgebraHom ((cpILVU R).toAlgebraHom a)) j₁ i₁ =
      (cpILUU R).toAlgebraHom (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom a) j₁ i₁) :=
  @shuffleLeftHom_comp_inclL R _ (p1QU R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) a j₁ i₁
private lemma cp_hρL_R {m : ℤ} {b : (p1LocU R true).A} (hb : b ∈ (p1LocU R true).grading m) (j₁ i₁ : SuccIdx) :
    TwistEnd.val (cpTL R) ((cpRhoL R).toAlgebraHom ((cpIRVU R).toAlgebraHom b)) j₁ i₁ =
      if j₁ = i₁ then ((j₁.deg * m).negOnePow : ℤ) • ((cpTL R).f j₁ * (cpIRUU R).toAlgebraHom b) else 0 :=
  @shuffleLeftHom_comp_inclR R _ (p1QU R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) m b hb j₁ i₁
private lemma cp_hρR_L {m : ℤ} {a : (p1LocV R true).A} (ha : a ∈ (p1LocV R true).grading m) (j₂ i₂ : SuccIdx) :
    TwistEnd.val (cpTR R) ((cpRhoR R).toAlgebraHom ((cpILVV R).toAlgebraHom a)) j₂ i₂ =
      if j₂ = i₂ then ((j₂.deg * m).negOnePow : ℤ) • ((cpTR R).f j₂ * (cpILVU R).toAlgebraHom a) else 0 :=
  (congrArg (fun g ↦ TwistEnd.val (cpTR R) (g.toAlgebraHom a) j₂ i₂) (shuffleRightHom_comp_inclL (R := R))).trans
    (twistEndDiagHom_val (cpTR R) (cpILVU R) _ _ ha j₂ i₂)
private lemma cp_hρR_R (b : (p1LocV R true).A) (j₂ i₂ : SuccIdx) :
    TwistEnd.val (cpTR R) ((cpRhoR R).toAlgebraHom ((cpIRVV R).toAlgebraHom b)) j₂ i₂ =
      (cpIRVU R).toAlgebraHom (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom b) j₂ i₂) :=
  congrArg (fun g ↦ TwistEnd.val (cpTR R) (g.toAlgebraHom b) j₂ i₂) (shuffleRightHom_comp_inclR (R := R))
private lemma cp_hps_f (j : SuccIdx × SuccIdx) : (psSuccDataU R).f j =
    (cpToDiagU R).toAlgebraHom ((cpTL R).f j.1 * (cpIRUU R).toAlgebraHom ((p1SuccDataU R true).f j.2)) := by
  rcases j with ⟨j₁, j₂⟩
  change (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f j₁) *
      (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f j₂) =
    (cpToDiagU R).toAlgebraHom ((cpILUU R).toAlgebraHom ((p1SuccDataU R true).f j₁) * (cpIRUU R).toAlgebraHom ((p1SuccDataU R true).f j₂))
  rw [map_mul, cp_htdU_L, cp_htdU_R]
private lemma cp_hρL_comm_fR (j₂ j₁ i₁ : SuccIdx) :
    (cpILUU R).toAlgebraHom ((p1SuccDataU R true).f j₁) * (cpIRUU R).toAlgebraHom ((p1SuccDataU R true).f j₂) =
      (cpIRUU R).toAlgebraHom ((p1SuccDataU R true).f j₂) * (cpILUU R).toAlgebraHom ((p1SuccDataU R true).f j₁) := by
  have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QU R) (p1QU R) (p1DrinUData R) (p1DrinUData R)
    (p1DrinUIsPin R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (p1DrinU_pinFree R) _ _ _ _
    ((p1SuccDataU R true).f_mem j₁) ((p1SuccDataU R true).f_mem j₂) (Or.inl ((p1SuccDataU_pinFree R).1 j₁))
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h.symm
private lemma cp_deg (j : SuccIdx) : (p1SuccDataU R true).deg j = j.deg := rfl
private lemma cp_TL_deg (j : SuccIdx) : (cpTL R).deg j = j.deg := rfl
private lemma cp_TR_deg (j : SuccIdx) : (cpTR R).deg j = j.deg := rfl
private lemma cp_PS_deg (j : SuccIdx × SuccIdx) : (psSuccDataU R).deg j = j.1.deg + j.2.deg := rfl
private lemma cp_delta (j i : SuccIdx × SuccIdx) : (psSuccDataU R).δ j i =
    (if j.2 = i.2 then ((j.2.deg * (i.1.deg - j.1.deg + 1)).negOnePow : ℤ) •
      ((psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).δ j.1 i.1) *
        (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f j.2)) else 0) +
    (if j.1 = i.1 then ((j.1.deg).negOnePow : ℤ) •
      ((psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f j.1) *
        (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).δ j.2 i.2)) else 0) := by
  rcases j with ⟨j₁, j₂⟩; rcases i with ⟨i₁, i₂⟩
  change TwistCol.commProdDelta _ _ (j₁, j₂) (i₁, i₂) = _
  dsimp only [TwistCol.commProdDelta]
  congr 1
  · split_ifs with h <;> [subst h; rfl]; rfl
  · split_ifs with h <;> [subst h; rfl]; rfl

/-- `ring` after reading all degrees as `SuccIdx.deg`. -/
local macro "cpring" : tactic => `(tactic| first | (ring; done) |
  (simp (config := { zetaDelta := true }) only [cp_deg, cp_TL_deg, cp_TR_deg, cp_PS_deg, TwistCol.push]; ring; done) |
  (change ((_ : ℤ) = _); simp only [cp_deg, cp_TL_deg, cp_TR_deg, cp_PS_deg, TwistCol.push]; ring))

/-- The transfer data of the square successor. -/
private def cpData (R : Type) [CommRing R] :
    CPData R (p1LocU R true) (cpSVV R) (cpSVU R) (cpSUU R) (psShuffleU R) SuccIdx where
  T := p1SuccDataU R true
  iL := cpILUU R
  iR := cpIRUU R
  iRV := cpIRVU R
  t := cpToDiagU R
  t' := cpDiagToU R
  t't := cp_hdtU
  tt' := cp_htdU_dt
  ρL := cpRhoL R
  ρR := cpRhoR R
  P := psSuccDataU R
  ρL_iRV := fun hb j i ↦ cp_hρL_R hb j i
  comm_f := fun j₂ j₁ ↦ cp_hρL_comm_fR j₂ j₁ j₁
  comm_δ := fun i l j ↦ by
    have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QU R) (p1QU R) (p1DrinUData R) (p1DrinUData R)
      (p1DrinUIsPin R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (p1DrinU_pinFree R) _ _ _ _
      ((p1SuccDataU R true).δ_mem i l) ((p1SuccDataU R true).f_mem j) (Or.inl ((p1SuccDataU_pinFree R).2 i l))
    first
      | rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h.symm
      | rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h.symm
  P_deg := fun j ↦ cp_PS_deg j
  P_f := fun j ↦ cp_hps_f j
  P_δ := fun j i ↦ (cp_delta j i).trans (by
    simp only [← cp_htdU_L, ← cp_htdU_R, ← map_mul]; rfl)

private abbrev cpPhi (R : Type) [CommRing R] : (cpSVV R).Hom (TwistEnd.dga (psSuccDataU R)) := (cpData R).phi

private lemma cpPhi_eq (R : Type) [CommRing R] :
    cpPhi R = (psSuccHom R).comp (cpToDiagV R) := by
  let S_VV := cpSVV R; let S_VU := cpSVU R; let S_UU := cpSUU R
  let toDiagV := cpToDiagV R; let toDiagU := cpToDiagU R
  let ιLVV := cpILVV R; let ιRVV := cpIRVV R; let ιLVU := cpILVU R; let ιRVU := cpIRVU R
  let ιLUU := cpILUU R; let ιRUU := cpIRUU R
  let T_L := cpTL R; let T_R := cpTR R; let ρ_L := cpRhoL R; let ρ_R := cpRhoR R
  have htdU_L := cp_htdU_L (R := R); have htdU_R := cp_htdU_R (R := R)
  have htdV_L := cp_htdV_L (R := R); have htdV_R := cp_htdV_R (R := R)
  have hρL_L := cp_hρL_L (R := R); have hρL_R := @cp_hρL_R R _
  have hρR_L := @cp_hρR_L R _; have hρR_R := cp_hρR_R (R := R)
  have hρL_comm_fR := cp_hρL_comm_fR (R := R)
  let Φval : S_VV.A → SuccIdx × SuccIdx → SuccIdx × SuccIdx → (psShuffleU R).A := fun s j l ↦
    ((j.1.deg * j.2.deg + l.1.deg * l.2.deg).negOnePow : ℤ) •
      toDiagU.toAlgebraHom (TwistEnd.val T_L (ρ_L.toAlgebraHom (TwistEnd.val T_R (ρ_R.toAlgebraHom s) j.2 l.2)) j.1 l.1)
  refine @shuffleHom2_ext R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R) _ _ _ ?_ ?_
  · apply dgaHom_ext; apply AlgHom.ext; intro a
    induction a using DirectSum.Decomposition.inductionOn (p1LocV R true).grading with
    | zero => simp [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | @homogeneous m a =>
      refine TwistEnd.ext _ fun ⟨j₁, j₂⟩ ⟨l₁, l₂⟩ ↦ ?_
      change TwistEnd.val (psSuccDataU R) ((cpPhi R).toAlgebraHom (ιLVV.toAlgebraHom a.1)) (j₁, j₂) (l₁, l₂) =
        TwistEnd.val (psSuccDataU R) ((psSuccHom R).toAlgebraHom (toDiagV.toAlgebraHom (ιLVV.toAlgebraHom a.1))) (j₁, j₂) (l₁, l₂)
      dsimp only [cpPhi]
      change Φval (ιLVV.toAlgebraHom a.1) (j₁, j₂) (l₁, l₂) = _
      rw [show toDiagV.toAlgebraHom (ιLVV.toAlgebraHom a.1) = (psShuffleVInclL R).toAlgebraHom a.1 from htdV_L a.1,
        show (psSuccHom R).toAlgebraHom ((psShuffleVInclL R).toAlgebraHom a.1) = _ from
        congrArg (fun g ↦ g.toAlgebraHom a.1) (psSuccHom_comp_inclL R)]
      dsimp only [shuffleCommProdLeftHom, Φval]
      erw [TwistEnd.commProdLeftHom_apply_homog _ _ _ _ _ _ a.2]
      rw [TwistEnd.val_commProdLeftMat, hρR_L a.2]
      by_cases h2 : j₂ = l₂
      · subst h2; rw [ite_eq_left rfl, ite_eq_left rfl, map_zsmul, map_mul,
          show T_R.f j₂ = ιRVU.toAlgebraHom ((p1SuccDataU R true).f j₂) from rfl,
          TwistEnd.val_zsmul, te_val_mul', Finset.sum_eq_single j₁ (fun k _ hk ↦ by
            rw [hρL_R ((p1SuccDataU R true).f_mem j₂), ite_eq_right hk.symm, zero_mul]) (by simp),
          hρL_R ((p1SuccDataU R true).f_mem j₂), ite_eq_left rfl, mul_zero, Int.negOnePow_zero, Units.val_one,
          one_zsmul, hρL_L, show T_L.f j₁ = ιLUU.toAlgebraHom ((p1SuccDataU R true).f j₁) from rfl, hρL_comm_fR j₂ j₁ l₁, mul_assoc, ← map_mul ιLUU.toAlgebraHom,
          (((p1SuccHom R true).toAlgebraHom a.1).cut j₁ l₁).1, map_zsmul, map_mul, htdU_R, htdU_L, smul_smul]
        have hcomm := @shuffleInclL_comm_R R _ 8 (p1QU R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) _ _ _ _
          ((p1SuccHom R true).map_grading m a.1 a.2 j₁ l₁) ((p1SuccDataU R true).f_mem j₂)
          (Or.inr ((p1SuccDataU_pinFree R).1 j₂))
        rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at hcomm
        refine (congrArg (_ • ·) hcomm).trans (congrArg (· • _) ?_)
        rw [← Units.val_mul, ← Int.negOnePow_add]
        exact twistBim_negOnePow_eq_of_even ⟨j₂.deg * j₁.deg, by cpring⟩
      · simp [h2, map_zero, cp_val0]
  · apply dgaHom_ext; apply AlgHom.ext; intro b
    induction b using DirectSum.Decomposition.inductionOn (p1LocV R true).grading with
    | zero => simp [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | @homogeneous n b =>
      refine TwistEnd.ext _ fun ⟨j₁, j₂⟩ ⟨l₁, l₂⟩ ↦ ?_
      change TwistEnd.val (psSuccDataU R) ((cpPhi R).toAlgebraHom (ιRVV.toAlgebraHom b.1)) (j₁, j₂) (l₁, l₂) =
        TwistEnd.val (psSuccDataU R) ((psSuccHom R).toAlgebraHom (toDiagV.toAlgebraHom (ιRVV.toAlgebraHom b.1))) (j₁, j₂) (l₁, l₂)
      dsimp only [cpPhi]
      change Φval (ιRVV.toAlgebraHom b.1) (j₁, j₂) (l₁, l₂) = _
      rw [show toDiagV.toAlgebraHom (ιRVV.toAlgebraHom b.1) = (psShuffleVInclR R).toAlgebraHom b.1 from htdV_R b.1,
        show (psSuccHom R).toAlgebraHom ((psShuffleVInclR R).toAlgebraHom b.1) = _ from
        congrArg (fun g ↦ g.toAlgebraHom b.1) (psSuccHom_comp_inclR R)]
      dsimp only [shuffleCommProdRightHom, Φval]
      erw [TwistEnd.commProdRightHom_apply_homog _ _ _ _ _ _ b.2]
      rw [TwistEnd.val_commProdRightMat, hρR_R,
        hρL_R ((p1SuccHom R true).map_grading n b.1 b.2 j₂ l₂)]
      by_cases h1 : j₁ = l₁
      · subst h1; rw [ite_eq_left rfl, ite_eq_left rfl, map_zsmul, map_mul,
          show T_L.f j₁ = ιLUU.toAlgebraHom ((p1SuccDataU R true).f j₁) from rfl, htdU_L, htdU_R, smul_smul]
        refine congrArg (· • _) ?_
        rw [← Units.val_mul, ← Int.negOnePow_add]
        exact twistBim_negOnePow_eq_of_even ⟨j₁.deg * l₂.deg, by cpring⟩
      · simp [h1, map_zero]

/-- Step 3 of `psSucc_leftIdemCut_inHull_of_p1`: tensoring `leftIdemCut (shuffleLeftBim U₁) (e_{v₁} ⊗ e_{v₂})`
with `oppBim shuffleRightBim` over `S_VUᵒᵖ` is strictly isomorphic to the restriction of
`leftIdemCut (psSuccBim R) (toDiagU (e_{v₁} ⊗ e_{v₂}))` along `oppHom toDiagV`. -/
private def oppBim_tensor_leftIdemCut_commProd_iso (v₁ v₂ : Fin 8)
    (eU2 : (cpSUU R).A) (he0 : eU2 ∈ (cpSUU R).grading 0) (hei : eU2 * eU2 = eU2) (hed : (cpSUU R).d eU2 = 0)
    (ePS : (psShuffleU R).A) (hp0 : ePS ∈ (psShuffleU R).grading 0) (hpi : ePS * ePS = ePS) (hpd : (psShuffleU R).d ePS = 0)
    (heq : ePS = (cpToDiagU R).toAlgebraHom eU2) :
    tensorObj (oppBim (shuffleRightBim (R := R)))
        (leftIdemCut (cpBL R) eU2 he0 hei hed) ≅
      restrictScalars (oppHom (cpToDiagV R)) (leftIdemCut (psSuccBim R) ePS hp0 hpi hpd) := by
  subst heq
  exact (cpData R).iso (cpToDiagV R) (psSuccHom R) (cpPhi_eq R) eU2 he0 hei hed hp0 hpi hpd

/-- Enlarging the list of generating idempotents. -/
private lemma hull_regen {A : DifferentialGradedAlgebra.{0, 0} R} {n m : ℕ} {eA : Fin n → A.A} {hA0 hAi hAd}
    {eB : Fin m → A.A} {hB0 hBi hBd} (hgen : ∀ i : Fin n, ∃ j : Fin m, eA i = eB j)
    {X : DifferentialGradedModule.{0, 0, 0} A}
    (hX : InVertexCellHull eA hA0 hAi hAd ((toDerivedCategory' A).obj X)) :
    InVertexCellHull eB hB0 hBi hBd ((toDerivedCategory' A).obj X) :=
  dgaIso_inVertexCellHull (X := X) (Y := X) A.idHom A.idHom (by apply dgaHom_ext; rfl) (by apply dgaHom_ext; rfl) hgen
    ⟨Iso.refl X⟩ hX

private lemma shuffleLiftPair2_congr {n₁ n₂ : ℕ} {Q₁ : Quiver.{0} (Fin n₁)} {Q₂ : Quiver.{0} (Fin n₂)}
    {D₁ : QuiverDGData R (n := n₁)} {D₂ : QuiverDGData R (n := n₂)}
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    {hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e)}
    {hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e)}
    {E : DifferentialGradedAlgebra.{0, 0} R} {f₁ f₁' : D₁.algebra.Hom E} {f₂ f₂' : D₂.algebra.Hom E}
    (h₁ : f₁ = f₁') (h₂ : f₂ = f₂') (hc) (hc') :
    shuffleLiftPair2 D₁ D₂ isPin₁ isPin₂ (hpf₁ := hpf₁) (hpf₂ := hpf₂) f₁ f₂ hc =
      shuffleLiftPair2 D₁ D₂ isPin₁ isPin₂ (hpf₁ := hpf₁) (hpf₂ := hpf₂) f₁' f₂' hc' := by
  subst h₁; subst h₂; rfl

private lemma twistEndDiagHom_eq {A E : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α]
    [DecidableEq α] (T : TwistCol.Data E α) (φ : A.Hom E) (h₁ h₂ h₁' h₂') :
    PuncturedSquare.twistEndDiagHom T φ h₁ h₂ = Crossing.twistEndDiagHom T φ h₁' h₂' := by
  apply dgaHom_ext
  refine AlgHom.ext fun a ↦ ?_
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | @homogeneous m a =>
    refine TwistEnd.ext T fun j i ↦ ?_
    rw [PuncturedSquare.twistEndDiagHom_apply_homog T φ _ _ a.2, Crossing.twistEndDiagHom_val T φ _ _ a.2]
    split_ifs with h
    · rw [h]
    · rfl

/-- The two descriptions of the left-coordinate successor homomorphism agree. -/
theorem shuffleSuccHom1_eq_shuffleLeftHom {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e)) :
    shuffleSuccHom1 R D₂ isPin₂ hpf₂ = shuffleLeftHom D₂ isPin₂ hpf₂ := by
  unfold shuffleSuccHom1 shuffleLeftHom
  exact shuffleLiftPair2_congr rfl (twistEndDiagHom_eq _ _ _ _ _ _) _ _

/-- The left-coordinate map is a quasi-isomorphism once its derived unit is invertible. -/
theorem shuffleLeftHomQI_of_unit {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (hu : IsIso (adjD (shuffleSuccBim1 R D₂ isPin₂ hpf₂)).unit) :
    ShuffleLeftHomQI D₂ isPin₂ hpf₂ := by
  have h := (twistEnd_unit_regular_iff_quasiIso (shuffleSuccData1 R D₂ isPin₂ hpf₂) SuccIdx.wt
    (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) (shuffleSuccHom1 R D₂ isPin₂ hpf₂)).mp
      (by have : IsIso (adjD (TwistEnd.bimodule (shuffleSuccData1 R D₂ isPin₂ hpf₂)
            (shuffleSuccHom1 R D₂ isPin₂ hpf₂))).unit := hu
          exact NatIso.isIso_app_of_isIso _ _)
  rw [shuffleSuccHom1_eq_shuffleLeftHom] at h
  exact h

/-- The two structure maps of the left-coordinate successor are quasi-isomorphisms once the
one-coordinate successor is a derived Morita bimodule. -/
theorem shuffleLeftHomQI_of_equiv
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (hFF0 : ∀ (X Z : derivedCategory' (p1LocU R true)),
      Function.Bijective (fun f : (derivedRestriction (p1LocForgetU R)).obj X ⟶
          (derivedRestriction (p1LocForgetU R)).obj Z ↦ (rHomD (p1SuccBim R false)).map f)) :
    @ShuffleLeftHomQI R _ (p1QU R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) ∧
      @ShuffleLeftHomQI R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R) := by
  obtain ⟨_, hwUF⟩ := p1Drin_isWeighted R false (p1TestsU R false)
  obtain ⟨_, hwVF⟩ := p1Drin_isWeighted R false (p1TestsV R false)
  obtain ⟨_, hwU⟩ := p1Drin_isWeighted R true (p1TestsU R true)
  obtain ⟨_, hwV⟩ := p1Drin_isWeighted R true (p1TestsV R true)
  have hU := @shuffleSuccBim1_equiv R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10) (p1TestsU R false))
    (@drinData R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10) (p1TestsU R false))
    (p1QU R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)
    (@SinglePinExt.toPinFreeSub R _ 8 (p1QU R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_singlePinExt R))
    (@SinglePinExt.toPinFreeSub R _ 8 (p1QV R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_singlePinExt R))
    (p1DrinU_singlePinExt R) _ hwUF _ hwU _ hwV _ hwU rfl rfl
    (p1LocU_kProj_over_false R) (p1LocV_kProj_over_false R) hEquiv1 hFF0
  have hV := @shuffleSuccBim1_equiv R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2) (p1TestsV R false))
    (@drinData R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2) (p1TestsV R false))
    (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
    (@SinglePinExt.toPinFreeSub R _ 8 (p1QU R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_singlePinExt R))
    (@SinglePinExt.toPinFreeSub R _ 8 (p1QV R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_singlePinExt R))
    (p1DrinV_singlePinExt R) _ hwVF _ hwU _ hwV _ hwV rfl rfl
    (p1LocU_kProj_over_false R) (p1LocV_kProj_over_false R) hEquiv1 hFF0
  exact ⟨@shuffleLeftHomQI_of_unit R _ (p1QU R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) hU.2,
    @shuffleLeftHomQI_of_unit R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R) hV.2⟩

/-- If every vertex-idempotent cut `leftIdemCut (p1SuccBim R true) (p1LocUHom R true e_i)` lies in
the vertex-cell hull of `(p1LocV R true)ᵒᵖ` generated by `p1LocVHom R true e_a`, and
the one-coordinate successor satisfies the two conclusions `hEquiv1` and `hFF0`, then every vertex-idempotent cut
`leftIdemCut (psSuccBim R) (psShuffleUHom R e_j)` lies in the vertex-cell hull of
`(psShuffleV R)ᵒᵖ` generated by `psShuffleVHom R e_i`. -/
theorem psSucc_leftIdemCut_inHull_of_p1
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (hFF0 : ∀ (X Z : derivedCategory' (p1LocU R true)),
      Function.Bijective (fun f : (derivedRestriction (p1LocForgetU R)).obj X ⟶
          (derivedRestriction (p1LocForgetU R)).obj Z ↦ (rHomD (p1SuccBim R false)).map f))
    (hp1_left : ∀ i : Fin 8,
      InVertexCellHull
        (fun a : Fin (p1PinFD R).oppFD.numVertices ↦
          (oppHom (p1LocVHom R true)).toAlgebraHom ((p1PinFD R).oppFD.idem a))
        (fun a ↦ (oppHom (p1LocVHom R true)).map_grading 0 _ ((p1PinFD R).oppFD.idem_deg0 a))
        (fun a ↦ (map_mul (oppHom (p1LocVHom R true)).toAlgebraHom _ _).symm.trans (congrArg _ ((p1PinFD R).oppFD.idem_self a)))
        (fun a ↦ ((oppHom (p1LocVHom R true)).map_d _).symm.trans
          ((congrArg (oppHom (p1LocVHom R true)).toAlgebraHom ((p1PinFD R).oppFD.idem_d a)).trans (map_zero _)))
        ((toDerivedCategory' (oppAlgebra (p1LocV R true))).obj
          (leftIdemCut (p1SuccBim R true)
            ((p1LocUHom R true).toAlgebraHom ((p1PinFD R).idem (i : Fin (p1PinFD R).numVertices)))
            ((p1LocUHom R true).map_grading 0 _ ((p1PinFD R).idem_deg0 _))
            (by rw [← map_mul]; exact congrArg _ ((p1PinFD R).idem_self (i : Fin (p1PinFD R).numVertices)))
            (by rw [← (p1LocUHom R true).map_d]; exact (congrArg _ ((p1PinFD R).idem_d (i : Fin (p1PinFD R).numVertices))).trans (map_zero _))))) :
    ∀ j : Fin 64,
      InVertexCellHull
        (fun i : Fin (puncturedSquareFD R).oppFD.numVertices ↦
          (oppHom (psShuffleVHom R)).toAlgebraHom ((puncturedSquareFD R).oppFD.idem i))
        (fun i ↦ (oppHom (psShuffleVHom R)).map_grading 0 _ ((puncturedSquareFD R).oppFD.idem_deg0 i))
        (fun i ↦ (map_mul (oppHom (psShuffleVHom R)).toAlgebraHom _ _).symm.trans (congrArg _ ((puncturedSquareFD R).oppFD.idem_self i)))
        (fun i ↦ ((oppHom (psShuffleVHom R)).map_d _).symm.trans
          ((congrArg (oppHom (psShuffleVHom R)).toAlgebraHom ((puncturedSquareFD R).oppFD.idem_d i)).trans (map_zero _)))
        ((toDerivedCategory' (oppAlgebra (psShuffleV R))).obj
          (leftIdemCut (psSuccBim R)
            ((psShuffleUHom R).toAlgebraHom ((puncturedSquareFD R).idem (j : Fin (puncturedSquareFD R).numVertices)))
            ((psShuffleUHom R).map_grading 0 _ ((puncturedSquareFD R).idem_deg0 _))
            (by rw [← map_mul]; exact congrArg _ ((puncturedSquareFD R).idem_self (j : Fin (puncturedSquareFD R).numVertices)))
            (by rw [← (psShuffleUHom R).map_d]; exact (congrArg _ ((puncturedSquareFD R).idem_d (j : Fin (puncturedSquareFD R).numVertices))).trans (map_zero _)))) := by
  have hp1_left' : ∀ i : Fin 8,
      InVertexCellHull
        (fun a : Fin 8 ↦ rev (p1LocV R true) (p1Ve R a))
        (fun a ↦ (rev_mem (p1LocV R true) 0 _).mpr (p1Ve_mem R a))
        (fun a ↦ rev_idem_deg0 _ (p1Ve_mem R a) (p1Ve_idem R a))
        (fun a ↦ by have h := (rev_d (p1LocV R true) (p1Ve R a : (p1LocV R true).A)).symm; rw [p1Ve_d_V a, map_zero] at h; exact h)
        ((toDerivedCategory' (oppAlgebra (p1LocV R true))).obj
          (leftIdemCut (p1SuccBim R true) (@vertexIdempotent R (Fin 8) _ (p1QU R) i)
            (p1Ue_props i).1 (p1Ue_props i).2.1 (p1Ue_props i).2.2)) := fun i ↦ by
    have heU : (p1LocUHom R true).toAlgebraHom ((p1PinFD R).idem (i : Fin (p1PinFD R).numVertices)) =
        @vertexIdempotent R (Fin 8) _ (p1QU R) i :=
      @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) i
    refine dgaIso_inVertexCellHull ((oppAlgebra (p1LocV R true)).idHom) ((oppAlgebra (p1LocV R true)).idHom)
      (by apply dgaHom_ext; rfl) (by apply dgaHom_ext; rfl)
      (fun a ↦ ⟨a.rev, by
        change (oppHom (p1LocVHom R true)).toAlgebraHom ((p1PinFD R).oppFD.idem a) = rev (p1LocV R true) (p1Ve R a.rev)
        change rev (p1LocV R true) ((p1LocVHom R true).toAlgebraHom ((rev (p1PinFD R).toDGA).symm
          (rev (p1PinFD R).toDGA ((p1PinFD R).idem a.rev)))) = _
        rw [(rev (p1PinFD R).toDGA).symm_apply_apply]
        exact congrArg (rev (p1LocV R true))
          (@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) a.rev)⟩)
      ⟨dgmIsoOfInv (M := restrictScalars (oppAlgebra (p1LocV R true)).idHom
          (leftIdemCut (p1SuccBim R true) (@vertexIdempotent R (Fin 8) _ (p1QU R) i)
            (p1Ue_props i).1 (p1Ue_props i).2.1 (p1Ue_props i).2.2))
        (N := leftIdemCut (p1SuccBim R true)
          ((p1LocUHom R true).toAlgebraHom ((p1PinFD R).idem (i : Fin (p1PinFD R).numVertices)))
          ((p1LocUHom R true).map_grading 0 _ ((p1PinFD R).idem_deg0 _))
          ((map_mul _ _ _).symm.trans (congrArg _ ((p1PinFD R).idem_self _)))
          (((p1LocUHom R true).map_d _).symm.trans ((congrArg _ ((p1PinFD R).idem_d _)).trans (map_zero _))))
        { toFun := { toFun := fun y ↦ ⟨y.1, heU.symm ▸ y.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          map_smul := fun _ _ ↦ rfl
          map_grading := fun _ _ h ↦ h
          map_d := LinearMap.ext fun _ ↦ rfl }
        { toFun := fun y ↦ ⟨y.1, heU ▸ y.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ h ↦ h)⟩ (hp1_left i)
  obtain ⟨hqU, hqV⟩ := shuffleLeftHomQI_of_equiv (R := R) hEquiv1 hFF0
  intro j
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := (finProdFinEquiv (m := 8) (n := 8)).surjective j
  let S_VV := @shuffleDGA2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)
  let S_VU := @shuffleDGA2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
    (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R)
  let S_UU := @shuffleDGA2 R _ 8 8 (p1QU R) (p1QU R) (p1DrinUData R) (p1DrinUData R)
    (p1DrinUIsPin R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (p1DrinU_pinFree R)
  let toDiagV : S_VV.Hom (psShuffleV R) :=
    @shuffleDGA2ToDiag R _ 8 (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
  let diagToV : (psShuffleV R).Hom S_VV :=
    @shuffleDiagToDGA2 R _ 8 (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
  let toDiagU : S_UU.Hom (psShuffleU R) :=
    @shuffleDGA2ToDiag R _ 8 (p1QU R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)
  let ιLVV := @shuffleInclL2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)
  let ιRVV := @shuffleInclR2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)
  let ιLUU := @shuffleInclL2 R _ 8 8 (p1QU R) (p1QU R) (p1DrinUData R) (p1DrinUData R)
    (p1DrinUIsPin R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (p1DrinU_pinFree R)
  let ιRUU := @shuffleInclR2 R _ 8 8 (p1QU R) (p1QU R) (p1DrinUData R) (p1DrinUData R)
    (p1DrinUIsPin R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (p1DrinU_pinFree R)
  have hpVV : ∀ a b : Fin 8,
      ιLVV.toAlgebraHom (p1Ve R a) * ιRVV.toAlgebraHom (p1Ve R b) ∈ S_VV.grading 0 ∧
      (ιLVV.toAlgebraHom (p1Ve R a) * ιRVV.toAlgebraHom (p1Ve R b)) *
        (ιLVV.toAlgebraHom (p1Ve R a) * ιRVV.toAlgebraHom (p1Ve R b)) =
        ιLVV.toAlgebraHom (p1Ve R a) * ιRVV.toAlgebraHom (p1Ve R b) ∧
      S_VV.d (ιLVV.toAlgebraHom (p1Ve R a) * ιRVV.toAlgebraHom (p1Ve R b)) = 0 := fun a b ↦
    prod_idem_props _ _
      (ιLVV.map_grading 0 _ (p1Ve_mem R a)) ((map_mul _ _ _).symm.trans (congrArg _ (p1Ve_idem R a)))
      ((ιLVV.map_d _).symm.trans ((congrArg _ (p1Ve_d_V a)).trans (map_zero _)))
      (ιRVV.map_grading 0 _ (p1Ve_mem R b)) ((map_mul _ _ _).symm.trans (congrArg _ (p1Ve_idem R b)))
      ((ιRVV.map_d _).symm.trans ((congrArg _ (p1Ve_d_V b)).trans (map_zero _)))
      (by
        have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
          (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R) _ _ _ _
          (p1Ve_mem R a) (p1Ve_mem R b) (Or.inr (HasPinCount.vertexIdempotent (R := R) (Q := p1QV R) (p1DrinVIsPin R) b))
        simpa using h)
  obtain ⟨wtU, hwU⟩ := p1Drin_exists_weighted (R := R) true (p1TestsU R true)
  have hL := @shuffleLeftCut_inHull R _ (p1QU R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)
    wtU hwU v₁ v₂ hEquiv1 hqU (hp1_left' v₁)
  have hR_qi : ∀ {X X'}, ∀ f : X ⟶ X', QuasiIso ((forgetToCochainComplex (oppAlgebra S_VU)).map f) →
      QuasiIso ((forgetToCochainComplex (oppAlgebra S_VV)).map ((tensorCompFunctor (oppBim (shuffleRightBim (R := R)))).map f)) :=
    fun f hf ↦ oppBim_tensorPreservesQI (shuffleRightBim (R := R))
      (TwistCol.leftOrthogonal (shuffleRightData (R := R)) SuccIdx.wt fun j i h ↦
        p1SuccDataU_wt R true j i (fun h0 ↦ h (by
          change (@shuffleInclR2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
            (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R)).toAlgebraHom
            ((p1SuccDataU R true).δ j i) = 0
          rw [h0, map_zero]))) f hf
  let eVV64 (p : Fin 64) : (oppAlgebra S_VV).A :=
    rev S_VV (ιLVV.toAlgebraHom (p1Ve R ((finProdFinEquiv (m := 8) (n := 8)).symm p).1) *
      ιRVV.toAlgebraHom (p1Ve R ((finProdFinEquiv (m := 8) (n := 8)).symm p).2))
  have hIn64 := InVertexCellHull.map_triangulated
    (idem₂ := eVV64)
    (hid0₂ := fun p ↦ (rev_mem S_VV 0 _).mpr (hpVV _ _).1)
    (hidi₂ := fun p ↦ rev_idem_deg0 _ (hpVV _ _).1 (hpVV _ _).2.1)
    (hidd₂ := fun p ↦ by rw [← rev_d S_VV, (hpVV _ _).2.2, map_zero])
    (derivedTensorFunctor (oppBim (shuffleRightBim (R := R))))
    (fun a ↦ by
      have hRa := shuffleRightCut_inHull a v₂ hEquiv1 hqV (hp1_left' v₂)
      have hpVU := prod_idem_props ((cpILVU R).toAlgebraHom (p1Ve R a))
        ((cpIRVU R).toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1QU R) v₂))
        ((cpILVU R).map_grading 0 _ (p1Ve_mem R a)) ((map_mul _ _ _).symm.trans (congrArg _ (p1Ve_idem R a)))
        (((cpILVU R).map_d _).symm.trans ((congrArg _ (p1Ve_d_V a)).trans (map_zero _)))
        ((cpIRVU R).map_grading 0 _ (p1Ue_props v₂).1) ((map_mul _ _ _).symm.trans (congrArg _ (p1Ue_props v₂).2.1))
        (((cpIRVU R).map_d _).symm.trans ((congrArg _ (p1Ue_props v₂).2.2).trans (map_zero _)))
        (by
          have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
            (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R) _ _ _ _
            (p1Ve_mem R a) (p1Ue_props v₂).1 (Or.inr (HasPinCount.vertexIdempotent (R := R) (Q := p1QU R) (p1DrinUIsPin R) v₂))
          simpa using h)
      refine InVertexCellHull.of_iso
        ((derivedTensorIsoOfPreservesQI _ hR_qi _) ≪≫
          (toDerivedCategory' _).mapIso (oppBim_tensor_idemProj_iso (shuffleRightBim (R := R)) _ hpVU.1 hpVU.2.1 hpVU.2.2
            (rev_idem_deg0 _ hpVU.1 hpVU.2.1))).symm
        (hull_regen (fun b ↦ ⟨finProdFinEquiv (a, b), ?_⟩) hRa)
      change _ = rev S_VV (ιLVV.toAlgebraHom (p1Ve R ((finProdFinEquiv (m := 8) (n := 8)).symm (finProdFinEquiv (a, b))).1) *
          ιRVV.toAlgebraHom (p1Ve R ((finProdFinEquiv (m := 8) (n := 8)).symm (finProdFinEquiv (a, b))).2))
      rw [Equiv.symm_apply_apply])
    hL
  have heU_eq : (psShuffleUHom R).toAlgebraHom ((puncturedSquareFD R).idem (finProdFinEquiv (v₁, v₂))) =
      toDiagU.toAlgebraHom (ιLUU.toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1QU R) v₁) *
        ιRUU.toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1QU R) v₂)) := by
    rw [show (puncturedSquareFD R).idem (finProdFinEquiv (v₁, v₂)) = psIdem R (finProdFinEquiv (v₁, v₂)) from rfl,
      psShuffleUHom_idem, map_mul,
      cp_htdU_L,
      cp_htdU_R]
    exact (@shuffleInclL_idem_mul_inclR_idem R _ 8 (p1QU R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) v₁ v₂).symm
  refine dgaIso_inVertexCellHull (oppHom toDiagV) (oppHom diagToV)
    (by exact (oppHom_comp _ _).symm.trans ((congrArg oppHom (@shuffleDiagToDGA2_comp_toDiag R _ 8 (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R))).trans (oppHom_id _)))
    (by exact (oppHom_comp _ _).symm.trans ((congrArg oppHom (@shuffleDGA2ToDiag_comp_diagTo R _ 8 (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R))).trans (oppHom_id _)))
    (fun p ↦ ⟨p.rev, by
      change rev (psShuffleV R) (toDiagV.toAlgebraHom ((rev S_VV).symm (eVV64 p))) =
        rev (psShuffleV R) ((psShuffleVHom R).toAlgebraHom ((rev (puncturedSquareFD R).toDGA).symm
          (rev (puncturedSquareFD R).toDGA ((puncturedSquareFD R).idem p.rev.rev))))
      rw [(rev S_VV).symm_apply_apply, (rev (puncturedSquareFD R).toDGA).symm_apply_apply, Fin.rev_rev,
        map_mul,
        cp_htdV_L,
        cp_htdV_R]
      congr 1
      have h := psShuffleVHom_idem R ((finProdFinEquiv (m := 8) (n := 8)).symm p).1 ((finProdFinEquiv (m := 8) (n := 8)).symm p).2
      rw [Equiv.apply_symm_apply] at h
      exact (@shuffleInclL_idem_mul_inclR_idem R _ 8 (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R) _ _).trans h.symm⟩)
    ⟨(oppBim_tensor_leftIdemCut_commProd_iso v₁ v₂ _ _ _ _ _ _ _ _ heU_eq).symm⟩
    (InVertexCellHull.of_iso (derivedTensorIsoOfPreservesQI _ hR_qi _) hIn64)

end OppBimHullCommSec

end IntegralARC.Crossing
