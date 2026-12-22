/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredRelAbq

/-! # The comparison complex of the predecessor with the values at `∞` fixed

The eight-slot complex on `P ⊕ R̃(-1)`, including the cells of `c`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open DifferentialGradedModule hiding shift cone
open scoped BigOperators

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)

/-- The `p1r` row of `d (predH1) = 0`. -/
lemma predH1_p1r_d (l : R0Idx) :
    p1V R (yP R) * pVal R (predH1 R D H) .p1x l.1 + -(p1V R (xP R) * pVal R (predH1 R D H) .p1y l.1) +
      -(vAlg R).d (pVal R (predH1 R D H) .p1r l.1) =
    ∑ s : R0Idx, pVal R (predH1 R D H) .p1r s.1 * p1PredDelta R D s.1 l.1 := by
  have h : pVal R (pD R (predH1 R D H)) .p1r l.1 =
      (∑ i : PredIdx, p1PredDelta R D .p1r i * pVal R (predH1 R D H) i l.1) +
        ((1 : ℤ).negOnePow : ℤ) • (vAlg R).d (pVal R (predH1 R D H) .p1r l.1) -
        ((0 : ℤ).negOnePow : ℤ) • (∑ i : PredIdx, pVal R (predH1 R D H) .p1r i * p1PredDelta R D i l.1) :=
    TwistEnd.val_dLin_homog (p1PredData R D) (predH1_mem R D H) .p1r l.1
  rw [pD_predH1] at h
  have hL : ∑ i : PredIdx, p1PredDelta R D .p1r i * pVal R (predH1 R D H) i l.1 =
      p1V R (yP R) * pVal R (predH1 R D H) .p1x l.1 - p1V R (xP R) * pVal R (predH1 R D H) .p1y l.1 := by
    rw [Finset.sum_eq_add .p1x .p1y (by decide) (fun i _ hi ↦ by
      rw [show p1PredDelta R D .p1r i = 0 by
        cases i <;> first | exact absurd rfl hi.1 | exact absurd rfl hi.2 | rfl, zero_mul]) (by simp) (by simp)]
    simp [p1PredDelta, neg_mul, sub_eq_add_neg]
  have hR : ∑ i : PredIdx, pVal R (predH1 R D H) .p1r i * p1PredDelta R D i l.1 =
      ∑ s : R0Idx, pVal R (predH1 R D H) .p1r s.1 * p1PredDelta R D s.1 l.1 :=
    sum_subtype_of_zero (fun i : PredIdx ↦ i.vert = 2)
      (fun i ↦ pVal R (predH1 R D H) .p1r i * p1PredDelta R D i l.1)
      fun i hi ↦ by rw [p1PredDelta_vert R D i l.1 (fun h ↦ hi (h.trans l.2)), mul_zero]
  change (0 : (vAlg R).A) = _ at h
  rw [hL, hR, show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl,
    one_zsmul, neg_one_zsmul] at h
  exact (fun {M : Type} [AddCommGroup M] {a b c d : M} (h' : 0 = a - b + -c - d) ↦
    (eq_of_sub_eq_zero (by rw [h']; abel) : a + -b + -c = d)) h

/-- Index type for `P ⊕ R̃(-1)` (`v0 = P₀`, `v1 = P₁`, `v2 = R̃(-1)₀`, `v3 = R̃₀`). -/
abbrev CmpFullIdx := Unit ⊕ Unit ⊕ PredRm1Idx ⊕ R0Idx

instance : DecidableEq CmpFullIdx := instDecidableEqSum

@[reducible] def cmpFullVert : CmpFullIdx → Fin 8
  | .inl () => 0 | .inr (.inl ()) => 1 | .inr (.inr (.inl _)) => 2 | .inr (.inr (.inr _)) => 3

@[reducible] def cmpFullBase : CmpFullIdx → Fin 8
  | .inl () => 0 | .inr (.inl ()) => 1
  | .inr (.inr (.inl p)) => p.base
  | .inr (.inr (.inr i)) => i.1.base

@[reducible] def cmpFullDeg : CmpFullIdx → ℤ
  | .inl () | .inr (.inl ()) => 0
  | .inr (.inr (.inl p)) => p.deg
  | .inr (.inr (.inr i)) => i.1.deg

def cmpFullDelta : CmpFullIdx → CmpFullIdx → (vAlg R).A
  | .inr (.inr (.inl p)), .inr (.inr (.inl q)) => predRm1Delta R D p q
  | .inr (.inr (.inr i)), .inr (.inr (.inr l)) => p1PredDelta R D i.1 l.1
  | _, _ => 0

def cmpFullData : Data (vAlg R) CmpFullIdx where
  deg := cmpFullDeg
  f x := eV R (cmpFullBase x)
  f_mem x := eV_mem R _
  f_idem x := eV_idem R _
  f_d x := eV_d R _
  δ := cmpFullDelta R D
  δ_mem x y := by
    rcases x with ⟨⟩ | ⟨⟩ | p | i <;> rcases y with ⟨⟩ | ⟨⟩ | q | l <;> first
      | exact Submodule.zero_mem _
      | exact (predRm1Data R D).δ_mem p q
      | exact (predR0Data R D).δ_mem i l
  δ_left x y := by
    rcases x with ⟨⟩ | ⟨⟩ | p | i <;> rcases y with ⟨⟩ | ⟨⟩ | q | l <;> first
      | exact mul_zero _
      | exact (predRm1Data R D).δ_left p q
      | exact (predR0Data R D).δ_left i l
  δ_right x y := by
    rcases x with ⟨⟩ | ⟨⟩ | p | i <;> rcases y with ⟨⟩ | ⟨⟩ | q | l <;> first
      | exact zero_mul _
      | exact (predRm1Data R D).δ_right p q
      | exact (predR0Data R D).δ_right i l
  mc x y := by
    change (∑ z : CmpFullIdx, _) + _ = 0
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rcases x with ⟨⟩ | ⟨⟩ | p | i <;> rcases y with ⟨⟩ | ⟨⟩ | q | l <;>
      simp only [cmpFullDelta, cmpFullDeg, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
        vd_zero, smul_zero, Fintype.sum_unique]
    · exact (predRm1Data R D).mc p q
    · exact (predR0Data R D).mc i l

lemma cmpFullDelta_vert (x y : CmpFullIdx) (h : cmpFullVert x ≠ cmpFullVert y) :
    (cmpFullData R D).δ x y = 0 := by
  rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | exact absurd rfl h

def mkFullMat (f : CmpFullIdx → CmpFullIdx → (vAlg R).A)
    (hl : ∀ x y, eV R (cmpFullBase x) * f x y = f x y)
    (hr : ∀ x y, f x y * eV R (cmpFullBase y) = f x y) :
    TwistEnd.Mat (cmpFullData R D) :=
  ⟨f, fun x y ↦ ⟨hl x y, hr x y⟩⟩

def cmpFullXP : TwistEnd.Mat (cmpFullData R D) :=
  mkFullMat R D (fun x y ↦ match x, y with | .inl (), .inr (.inl ()) => p1V R (xP R) | _, _ => 0)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      first | exact mul_zero _ | exact (VSpec.ofC0 (c0_xP R)).left)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      first | exact zero_mul _ | exact (VSpec.ofC0 (c0_xP R)).right)

def cmpFullYP : TwistEnd.Mat (cmpFullData R D) :=
  mkFullMat R D (fun x y ↦ match x, y with | .inl (), .inr (.inl ()) => p1V R (yP R) | _, _ => 0)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      first | exact mul_zero _ | exact (VSpec.ofC0 (c0_yP R)).left)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      first | exact zero_mul _ | exact (VSpec.ofC0 (c0_yP R)).right)

def cmpFullXR : TwistEnd.Mat (cmpFullData R D) :=
  mkFullMat R D (fun x y ↦ match x, y with
    | .inr (.inr (.inl (.r0x i))), .inr (.inr (.inr l)) => if i = l then eV R i.1.base else 0 | _, _ => 0)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | (i | _ | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      (dsimp only; first | exact mul_zero _ | (split_ifs <;> first | exact eV_idem R _ | exact mul_zero _)))
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | (i | _ | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      (dsimp only; first | exact zero_mul _ | (split_ifs with h <;> first | (subst h; exact eV_idem R _) | exact zero_mul _)))

def cmpFullYR : TwistEnd.Mat (cmpFullData R D) :=
  mkFullMat R D (fun x y ↦ match x, y with
    | .inr (.inr (.inl (.r0y i))), .inr (.inr (.inr l)) => if i = l then eV R i.1.base else 0 | _, _ => 0)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | (_ | i | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      (dsimp only; first | exact mul_zero _ | (split_ifs <;> first | exact eV_idem R _ | exact mul_zero _)))
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | (_ | i | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      (dsimp only; first | exact zero_mul _ | (split_ifs with h <;> first | (subst h; exact eV_idem R _) | exact zero_mul _)))

def cmpFullH1 : TwistEnd.Mat (cmpFullData R D) :=
  mkFullMat R D (fun x y ↦ match x, y with
    | .inr (.inl ()), .inr (.inr (.inl p)) => eH0 R D H p | _, _ => 0)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | p | _ <;>
      first | exact mul_zero _ | exact (eH0_spec R D H _).left)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | p | _ <;>
      first | exact zero_mul _ | exact (eH0_spec R D H _).right)

def cmpFullH0 : TwistEnd.Mat (cmpFullData R D) :=
  mkFullMat R D (fun x y ↦ match x, y with
    | .inl (), .inr (.inr (.inr i)) => pVal R (predH1 R D H) .p1r i.1 | _, _ => 0)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | i <;>
      first | exact mul_zero _ | exact ((predH1 R D H).cut .p1r i.1).1)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | i <;>
      first | exact zero_mul _ | exact ((predH1 R D H).cut .p1r i.1).2)

set_option maxHeartbeats 800000 in
lemma cmpFull_d_H0 :
    TwistEnd.dLin (cmpFullData R D) (cmpFullH0 R D H) =
      cmpFullYP R D * cmpFullH1 R D H * cmpFullXR R D - cmpFullXP R D * cmpFullH1 R D H * cmpFullYR R D := by
  have hm0 : cmpFullH0 R D H ∈ TwistEnd.gr (cmpFullData R D) (-1) := fun x y ↦ by
    rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | i <;> first
      | exact Submodule.zero_mem _
      | (have hm : pVal R (predH1 R D H) .p1r i.1 ∈ (vAlg R).grading (i.1.deg - 1) := (show (0:ℤ) + i.1.deg - 1 = i.1.deg - 1 by ring) ▸ predH1_mem R D H .p1r i.1; exact (show i.1.deg - 1 = -1 + i.1.deg - 0 by ring) ▸ hm)
  refine TwistEnd.ext _ fun x y ↦ ?_
  rw [TwistEnd.val_dLin_homog _ hm0 x y, show ((-1 : ℤ).negOnePow : ℤ) = -1 from rfl]
  change (∑ z : CmpFullIdx, (cmpFullData R D).δ x z * (cmpFullH0 R D H).mat z y) +
      sgn (cmpFullData R D) x • (vAlg R).d ((cmpFullH0 R D H).mat x y) -
      (-1 : ℤ) • (∑ z : CmpFullIdx, (cmpFullH0 R D H).mat x z * (cmpFullData R D).δ z y) =
    (∑ w : CmpFullIdx, (∑ z : CmpFullIdx, (cmpFullYP R D).mat x z * (cmpFullH1 R D H).mat z w) * (cmpFullXR R D).mat w y) -
    (∑ w : CmpFullIdx, (∑ z : CmpFullIdx, (cmpFullXP R D).mat x z * (cmpFullH1 R D H).mat z w) * (cmpFullYR R D).mat w y)
  have hL0 : ∀ a b : CmpFullIdx,
      a ≠ .inl () ∨ (match b with | .inr (.inr (.inr _)) => false | _ => true) = true →
      (∑ z : CmpFullIdx, (cmpFullData R D).δ a z * (cmpFullH0 R D H).mat z b) +
        sgn (cmpFullData R D) a • (vAlg R).d ((cmpFullH0 R D H).mat a b) -
        (-1 : ℤ) • (∑ z : CmpFullIdx, (cmpFullH0 R D H).mat a z * (cmpFullData R D).δ z b) =
      (∑ w : CmpFullIdx, (∑ z : CmpFullIdx, (cmpFullYP R D).mat a z * (cmpFullH1 R D H).mat z w) * (cmpFullXR R D).mat w b) -
      (∑ w : CmpFullIdx, (∑ z : CmpFullIdx, (cmpFullXP R D).mat a z * (cmpFullH1 R D H).mat z w) * (cmpFullYR R D).mat w b) := by
    intro a b hab
    have h1 : ∀ z, (cmpFullData R D).δ a z * (cmpFullH0 R D H).mat z b = 0 := fun z ↦ by
      rcases a with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases z with ⟨⟩ | ⟨⟩ | _ | _ <;> first | exact zero_mul _ | exact mul_zero _
    have h2 : (cmpFullH0 R D H).mat a b = 0 := by
      rcases a with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases b with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | (rcases hab with h | h; exact absurd rfl h; exact Bool.noConfusion h)
    have h3 : ∀ z, (cmpFullH0 R D H).mat a z * (cmpFullData R D).δ z b = 0 := fun z ↦ by
      rcases a with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases z with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases b with ⟨⟩ | ⟨⟩ | _ | _ <;>
        first | exact zero_mul _ | exact mul_zero _ | (rcases hab with h | h; exact absurd rfl h; exact Bool.noConfusion h)
    have h4 : ∀ w, (∑ z : CmpFullIdx, (cmpFullYP R D).mat a z * (cmpFullH1 R D H).mat z w) * (cmpFullXR R D).mat w b = 0 := fun w ↦ by
      rcases a with ⟨⟩ | ⟨⟩ | _ | _
      · rcases b with ⟨⟩ | ⟨⟩ | _ | _
        · rcases w with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> exact mul_zero _
        · rcases w with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> exact mul_zero _
        · rcases w with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> exact mul_zero _
        · rcases hab with h | h; exact absurd rfl h; exact Bool.noConfusion h
      all_goals rw [Finset.sum_eq_zero (fun z _ ↦ by rcases z with ⟨⟩ | ⟨⟩ | _ | _ <;> exact zero_mul _), zero_mul]
    have h5 : ∀ w, (∑ z : CmpFullIdx, (cmpFullXP R D).mat a z * (cmpFullH1 R D H).mat z w) * (cmpFullYR R D).mat w b = 0 := fun w ↦ by
      rcases a with ⟨⟩ | ⟨⟩ | _ | _
      · rcases b with ⟨⟩ | ⟨⟩ | _ | _
        · rcases w with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> exact mul_zero _
        · rcases w with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> exact mul_zero _
        · rcases w with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> exact mul_zero _
        · rcases hab with h | h; exact absurd rfl h; exact Bool.noConfusion h
      all_goals rw [Finset.sum_eq_zero (fun z _ ↦ by rcases z with ⟨⟩ | ⟨⟩ | _ | _ <;> exact zero_mul _), zero_mul]
    simp only [Finset.sum_eq_zero (fun z _ ↦ h1 z), Finset.sum_eq_zero (fun z _ ↦ h3 z),
      Finset.sum_eq_zero (fun w _ ↦ h4 w), Finset.sum_eq_zero (fun w _ ↦ h5 w),
      h2, vd_zero, smul_zero, add_zero, sub_zero]
  rcases x with ⟨⟩ | ⟨⟩ | p | i
  · rcases y with ⟨⟩ | ⟨⟩ | q | l
    · exact hL0 _ _ (Or.inr rfl)
    · exact hL0 _ _ (Or.inr rfl)
    · exact hL0 _ _ (Or.inr rfl)
    · have hch := predH1_p1r_d R D H l
      rw [show (∑ z : CmpFullIdx, (cmpFullData R D).δ (.inl ()) z * (cmpFullH0 R D H).mat z (.inr (.inr (.inr l)))) = 0 from
          Finset.sum_eq_zero fun z _ ↦ by rcases z with ⟨⟩ | ⟨⟩ | _ | _ <;> exact zero_mul _,
        show sgn (cmpFullData R D) (.inl ()) = 1 from rfl, one_zsmul, zero_add,
        show (∑ z : CmpFullIdx, (cmpFullH0 R D H).mat (.inl ()) z * (cmpFullData R D).δ z (.inr (.inr (.inr l)))) =
          ∑ s : R0Idx, pVal R (predH1 R D H) .p1r s.1 * p1PredDelta R D s.1 l.1 from by
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp only [Fintype.sum_unique, cmpFullH0, mkFullMat, cmpFullData, cmpFullDelta, zero_mul, Finset.sum_const_zero, zero_add],
        neg_one_zsmul, sub_neg_eq_add]
      have hR1 : (∑ w : CmpFullIdx, (∑ z : CmpFullIdx, (cmpFullYP R D).mat (.inl ()) z * (cmpFullH1 R D H).mat z w) * (cmpFullXR R D).mat w (.inr (.inr (.inr l)))) =
          p1V R (yP R) * pVal R (predH1 R D H) .p1x l.1 := by
        rw [Finset.sum_eq_single (.inr (.inr (.inl (.r0x l)))) (fun w _ hw ↦ by
          rcases w with ⟨⟩ | ⟨⟩ | (r | _ | _) | _ <;> first | exact mul_zero _ | (dsimp only [cmpFullXR, mkFullMat]; rw [ite_eq_right (fun h ↦ hw (by rw [h])), mul_zero])) (by simp),
          Finset.sum_eq_single (.inr (.inl ())) (fun z _ hz ↦ by
            rcases z with ⟨⟩ | ⟨⟩ | _ | _ <;> first | exact zero_mul _ | exact absurd rfl hz) (by simp)]
        dsimp only [cmpFullYP, cmpFullH1, cmpFullXR, mkFullMat, eH0 ]
        rw [ite_eq_left rfl, mul_assoc]; exact congrArg (p1V R (yP R) * ·) ((predH1 R D H).cut .p1x l.1).2
      have hR2 : (∑ w : CmpFullIdx, (∑ z : CmpFullIdx, (cmpFullXP R D).mat (.inl ()) z * (cmpFullH1 R D H).mat z w) * (cmpFullYR R D).mat w (.inr (.inr (.inr l)))) =
          p1V R (xP R) * pVal R (predH1 R D H) .p1y l.1 := by
        rw [Finset.sum_eq_single (.inr (.inr (.inl (.r0y l)))) (fun w _ hw ↦ by
          rcases w with ⟨⟩ | ⟨⟩ | (_ | r | _) | _ <;> first | exact mul_zero _ | (dsimp only [cmpFullYR, mkFullMat]; rw [ite_eq_right (fun h ↦ hw (by rw [h])), mul_zero])) (by simp),
          Finset.sum_eq_single (.inr (.inl ())) (fun z _ hz ↦ by
            rcases z with ⟨⟩ | ⟨⟩ | _ | _ <;> first | exact zero_mul _ | exact absurd rfl hz) (by simp)]
        dsimp only [cmpFullXP, cmpFullH1, cmpFullYR, mkFullMat, eH0 ]
        rw [ite_eq_left rfl, mul_assoc]; exact congrArg (p1V R (xP R) * ·) ((predH1 R D H).cut .p1y l.1).2
      rw [hR1, hR2]
      exact (fun {M : Type} [AddCommGroup M] {a b c d : M} (h' : a + -b + -c = d) ↦
        (by rw [← h']; abel : c + d = a - b)) hch
  · exact hL0 _ _ (Or.inl (by simp))
  · exact hL0 _ _ (Or.inl (by simp))
  · exact hL0 _ _ (Or.inl (by simp))

set_option maxHeartbeats 800000 in
/-- The 12-slot `rel3` data on `P ⊕ R̃(-1)`. -/
def cmpFullRel3SlotData : SlotData (cmpFullData R D) 8 cmpFullVert 12 :=
  mkRel3SlotData R cmpFullVert (cmpFullXP R D) (cmpFullYP R D) (cmpFullXR R D) (cmpFullYR R D)
    (cmpFullH1 R D H) (cmpFullH0 R D H)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      first | exact Submodule.zero_mem _ | exact (VSpec.ofC0 (c0_xP R)).mem)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      first | exact Submodule.zero_mem _ | exact (VSpec.ofC0 (c0_yP R)).mem)
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | (i | _ | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      first | exact Submodule.zero_mem _ | (dsimp only [TwistEnd.val, cmpFullXR, mkFullMat, cmpFullData, cmpFullDeg ]; split_ifs with h <;> first | (subst h; rw [zero_add, sub_self]; exact eV_mem R _) | exact Submodule.zero_mem _))
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | (_ | i | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      first | exact Submodule.zero_mem _ | (dsimp only [TwistEnd.val, cmpFullYR, mkFullMat, cmpFullData, cmpFullDeg ]; split_ifs with h <;> first | (subst h; rw [zero_add, sub_self]; exact eV_mem R _) | exact Submodule.zero_mem _))
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | p | _ <;>
      first | exact Submodule.zero_mem _ | (dsimp only [TwistEnd.val, cmpFullH1, mkFullMat, cmpFullData, cmpFullDeg]; rw [zero_add, sub_zero]; exact (eH0_spec R D H _).mem))
    (fun x y ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | i <;>
      first | exact Submodule.zero_mem _ | (have hm : pVal R (predH1 R D H) .p1r i.1 ∈ (vAlg R).grading (i.1.deg - 1) := (show (0:ℤ) + i.1.deg - 1 = i.1.deg - 1 by ring) ▸ predH1_mem R D H .p1r i.1; exact (show i.1.deg - 1 = -1 + i.1.deg - 0 by ring) ▸ hm))
    (TwistEnd.ext _ fun x y ↦ by
      rw [TwistEnd.val_dLin_homog _ (show cmpFullXP R D ∈ TwistEnd.gr _ 0 from fun x y ↦ by
        rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
          first | exact Submodule.zero_mem _ | exact (VSpec.ofC0 (c0_xP R)).mem)]
      change _ = 0
      rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
        simp only [Fintype.sum_sum_type, cmpFullXP, mkFullMat, cmpFullData, cmpFullDelta,
          TwistEnd.val, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, sub_zero,
          vd_zero, smul_zero, p1V_d, (c0_xP (withPin := true) R).closed, p1V_zero, Fintype.sum_unique])
    (TwistEnd.ext _ fun x y ↦ by
      rw [TwistEnd.val_dLin_homog _ (show cmpFullYP R D ∈ TwistEnd.gr _ 0 from fun x y ↦ by
        rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
          first | exact Submodule.zero_mem _ | exact (VSpec.ofC0 (c0_yP R)).mem)]
      change _ = 0
      rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
        simp only [Fintype.sum_sum_type, cmpFullYP, mkFullMat, cmpFullData, cmpFullDelta,
          TwistEnd.val, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, sub_zero,
          vd_zero, smul_zero, p1V_d, (c0_yP (withPin := true) R).closed, p1V_zero, Fintype.sum_unique])
    (TwistEnd.ext _ fun x y ↦ by
      rw [TwistEnd.val_dLin_homog _ (show cmpFullXR R D ∈ TwistEnd.gr _ 0 from fun x y ↦ by
        rcases x with ⟨⟩ | ⟨⟩ | (i | _ | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
          first | exact Submodule.zero_mem _ | (dsimp only [TwistEnd.val, cmpFullXR, mkFullMat, cmpFullData, cmpFullDeg ]; split_ifs with h <;> first | (subst h; rw [zero_add, sub_self]; exact eV_mem R _) | exact Submodule.zero_mem _))]
      change _ = 0
      rcases x with ⟨⟩ | ⟨⟩ | (i | _ | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, sum_predRm1Idx, cmpFullXR, mkFullMat, cmpFullData, cmpFullDelta,
          predRm1Delta , TwistEnd.val, zero_mul, mul_zero, Finset.sum_const_zero,
          add_zero, zero_add, sub_zero, vd_zero, smul_zero]
      rw [Finset.sum_eq_single l (fun a _ ha ↦ by rw [ite_eq_right ha, mul_zero]) (by simp),
          Finset.sum_eq_single i (fun a _ ha ↦ by rw [ite_eq_right ha.symm, zero_mul]) (by simp),
          ite_eq_left rfl, ite_eq_left rfl, show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul,
          (p1PredDelta_spec R D i.1 l.1).right, (p1PredDelta_spec R D i.1 l.1).left]
      split_ifs <;> simp [eV_d, vd_zero, sub_self])
    (TwistEnd.ext _ fun x y ↦ by
      rw [TwistEnd.val_dLin_homog _ (show cmpFullYR R D ∈ TwistEnd.gr _ 0 from fun x y ↦ by
        rcases x with ⟨⟩ | ⟨⟩ | (_ | i | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
          first | exact Submodule.zero_mem _ | (dsimp only [TwistEnd.val, cmpFullYR, mkFullMat, cmpFullData, cmpFullDeg ]; split_ifs with h <;> first | (subst h; rw [zero_add, sub_self]; exact eV_mem R _) | exact Submodule.zero_mem _))]
      change _ = 0
      rcases x with ⟨⟩ | ⟨⟩ | (_ | i | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, sum_predRm1Idx, cmpFullYR, mkFullMat, cmpFullData, cmpFullDelta,
          predRm1Delta , TwistEnd.val, zero_mul, mul_zero, Finset.sum_const_zero,
          add_zero, zero_add, sub_zero, vd_zero, smul_zero]
      rw [Finset.sum_eq_single l (fun a _ ha ↦ by rw [ite_eq_right ha, mul_zero]) (by simp),
          Finset.sum_eq_single i (fun a _ ha ↦ by rw [ite_eq_right ha.symm, zero_mul]) (by simp),
          ite_eq_left rfl, ite_eq_left rfl, show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul,
          (p1PredDelta_spec R D i.1 l.1).right, (p1PredDelta_spec R D i.1 l.1).left]
      split_ifs <;> simp [eV_d, vd_zero, sub_self])
    (TwistEnd.ext _ fun x y ↦ by
      rw [TwistEnd.val_dLin_homog _ (show cmpFullH1 R D H ∈ TwistEnd.gr _ 0 from fun x y ↦ by
        rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | p | _ <;>
          first | exact Submodule.zero_mem _ | (dsimp only [TwistEnd.val, cmpFullH1, mkFullMat, cmpFullData, cmpFullDeg]; rw [zero_add, sub_zero]; exact (eH0_spec R D H _).mem))]
      change _ = 0
      rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | q | _ <;>
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, cmpFullH1, mkFullMat, cmpFullData, cmpFullDelta,
          cmpFullDeg, TwistEnd.val, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
          sub_zero, vd_zero, smul_zero, sgn, show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul]
      exact sub_eq_zero.mpr (eH0_d R D H q))
    (cmpFull_d_H0 R D H)
    (fun x y h ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | exact h.elim (fun h1 ↦ absurd rfl h1) (fun h2 ↦ absurd rfl h2))
    (fun x y h ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | exact h.elim (fun h1 ↦ absurd rfl h1) (fun h2 ↦ absurd rfl h2))
    (fun x y h ↦ by rcases x with ⟨⟩ | ⟨⟩ | (i | _ | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;> first | rfl | exact h.elim (fun h1 ↦ absurd rfl h1) (fun h2 ↦ absurd rfl h2))
    (fun x y h ↦ by rcases x with ⟨⟩ | ⟨⟩ | (_ | i | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;> first | rfl | exact h.elim (fun h1 ↦ absurd rfl h1) (fun h2 ↦ absurd rfl h2))
    (fun x y h ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | exact h.elim (fun h1 ↦ absurd rfl h1) (fun h2 ↦ absurd rfl h2))
    (fun x y h ↦ by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | exact h.elim (fun h1 ↦ absurd rfl h1) (fun h2 ↦ absurd rfl h2))

/-- The eight-slot datum on `P ⊕ R̃(-1)`. -/
def cmpFullRelSlotData : SlotData (cmpFullData R D) 8 cmpFullVert 8 :=
  relSlotData (cmpFullRel3SlotData R D H) rfl rfl (mkRel3SlotMat_supp R _ _ _ _ _ _)
    (mul_assoc (cmpFullYP R D) (cmpFullH1 R D H) (cmpFullXR R D)).symm

end IntegralARC.ProjectiveLine
