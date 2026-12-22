/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.Successor
public import IntegralARC.ProjectiveLine.PredStrict
public import IntegralARC.ProjectiveLine.DivisionPSDiv

/-! # Entries of the successor homomorphism

The matrices of the labels and of the five elements `dInf, lam3, lam2, mu2, mu0` under `p1SuccHom R true`
are images under `p1LocForgetU R` of the matrices without `η`. -/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol

variable (R : Type) [CommRing R]

/-- The records of the successor. -/
abbrev succNuF : SuccNuFullData R false := mkSuccNuFull R false (p1SuccNuRel3 R) (p1SuccGamma R)

lemma p1SuccHomF_qV (x : pathAlgebra R (P1V false)) : (p1SuccHomF R).toAlgebraHom (qV R false x) =
    (p1SuccBaseHom R false (succNuF R)).toAlgebraHom x :=
  @DrinSolution.incl R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
    (p1TestsV R false) _ _ (p1SuccSolF R) x

lemma p1SuccHomF_lab (l : P1Label) (hl : l.isPin = false) : (p1SuccHomF R).toAlgebraHom (qV R false (pA R l hl)) =
    p1SuccLabelImg R false (succNuF R) l :=
  (p1SuccHomF_qV R _).trans (p1SuccBaseHom_pA R false _ l hl)

lemma succHomT_forget (x : (p1LocV R false).A) : (p1SuccHom R true).toAlgebraHom ((p1LocForgetV R).toAlgebraHom x) =
    p1SuccForgetAlg R ((p1SuccHomF R).toAlgebraHom x) :=
  congrArg (fun g ↦ g.toAlgebraHom x) (p1SuccHom_forget R)

/-- The matrix of a label other than `η`. -/
theorem succHomT_lab (l : P1Label) (hl : l.isPin = false) : (p1SuccHom R true).toAlgebraHom (p1V R (pA R l hl)) =
    p1SuccForgetAlg R (p1SuccLabelImg R false (succNuF R) l) := by
  rw [← forget_lab R l hl, succHomT_forget, p1SuccHomF_lab]

/-- The two homomorphisms agree on the five elements at infinity. -/
theorem succHomF_inf : (nuInfF R).In
    (AlgHom.equalizer (p1SuccHomF R).toAlgebraHom (succHom0 R).toAlgebraHom) := by
  refine nuInfF_in R _ (fun v ↦ ?_) (fun l hl h6 ↦ ?_) (fun k a b ↦ ?_)
  · exact (p1SuccHomF_qV R _).trans (((succPhi_agree R _ (p1SuccGamma R) (succGamma0 R)).vert v).trans
      (succHom0_qV R _).symm)
  · exact (p1SuccHomF_qV R _).trans (((succPhi_agree R _ (p1SuccGamma R) (succGamma0 R)).lab l hl h6).trans
      (succHom0_qV R _).symm)
  · exact (@DrinSolution.gen R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
      (p1TestsV R false) _ _ (p1SuccSolF R) k a b).trans
      (@DrinSolution.gen R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
      (p1TestsV R false) _ _ (succSol0 R) k a b).symm

/-- The five elements at infinity over `p1LocV R true`. -/
def nuInfE : ℕ → (vAlg R).A
  | 0 => (nuInfT R).dInf
  | 1 => (nuInfT R).lam3
  | 2 => (nuInfT R).lam2
  | 3 => (nuInfT R).mu2
  | _ => (nuInfT R).mu0

/-- Their matrices. -/
def infCol : ℕ → SMatU R false
  | 0 => (succCols R).dI
  | 1 => (succCols R).l3
  | 2 => (succCols R).l2
  | 3 => (succCols R).m2
  | _ => (succCols R).m0

theorem succHomT_inf (j : ℕ) : (p1SuccHom R true).toAlgebraHom (nuInfE R j) = p1SuccForgetAlg R (infCol R j) := by
  have h := succHomF_inf R
  match j with
  | 0 => exact (succHomT_forget R _).trans (congrArg _ h.dInf)
  | 1 => exact (succHomT_forget R _).trans (congrArg _ h.lam3)
  | 2 => exact (succHomT_forget R _).trans (congrArg _ h.lam2)
  | 3 => exact (succHomT_forget R _).trans (congrArg _ h.mu2)
  | _ + 4 => exact (succHomT_forget R _).trans (congrArg _ h.mu0)

lemma val_forgetAlg (M : SMatU R false) (a i : SuccIdx) : TwistEnd.val (p1SuccDataU R true) (p1SuccForgetAlg R M) a i =
    (p1LocForgetU R).toAlgebraHom (TwistEnd.val (p1SuccDataU R false) M a i) := rfl

lemma uS_val_mul (M N : TwistEnd.Mat (uS R)) (a i : SuccIdx) : TwistEnd.val (uS R) (M * N) a i =
    ∑ c : SuccIdx, TwistEnd.val (uS R) M a c * TwistEnd.val (uS R) N c i := rfl

lemma succHomT_e (v : Fin 8) (a i : SuccIdx) :
    TwistEnd.val (uS R) ((p1SuccHom R true).toAlgebraHom (p1V R (eP1 R v))) a i =
      if a = i ∧ a.vert = v then (uS R).f a else 0 :=
  p1SuccHom_idem R true v a i

/-- An entry outside the vertices of `x` vanishes. -/
lemma succHomT_zero {x : (vAlg R).A} {v w : Fin 8} (h1 : p1V R (eP1 R v) * x = x) (h2 : x * p1V R (eP1 R w) = x)
    {a i : SuccIdx} (h : ¬ (a.vert = v ∧ i.vert = w)) :
    TwistEnd.val (uS R) ((p1SuccHom R true).toAlgebraHom x) a i = 0 := by
  by_cases ha : a.vert = v
  · have hi : ¬ i.vert = w := fun hi ↦ h ⟨ha, hi⟩
    rw [← h2, map_mul]
    refine (uS_val_mul R _ _ _ _).trans (Finset.sum_eq_zero fun c _ ↦ ?_)
    have h3 : TwistEnd.val (uS R) ((p1SuccHom R true).toAlgebraHom (p1V R (eP1 R w))) c i = 0 :=
      (succHomT_e R w c i).trans (ite_eq_right fun hc : c = i ∧ c.vert = w ↦ hi (hc.1 ▸ hc.2))
    rw [h3, mul_zero]
  · rw [← h1, map_mul]
    refine (uS_val_mul R _ _ _ _).trans (Finset.sum_eq_zero fun c _ ↦ ?_)
    have h3 : TwistEnd.val (uS R) ((p1SuccHom R true).toAlgebraHom (p1V R (eP1 R v))) a c = 0 :=
      (succHomT_e R v a c).trans (ite_eq_right fun hc : a = c ∧ a.vert = v ↦ ha hc.2)
    rw [h3, zero_mul]

end IntegralARC.ProjectiveLine
