/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredRelCmp
public import IntegralARC.ProjectiveLine.PredNuGamma

/-! # Acyclicity of the full eight-slot comparison complex of the predecessor

The cells of `c` form a subcomplex, an invertible integer `18 × 18` block at the vertex `4`.
The quotient is `predRelAbqCx_acyclic`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open DifferentialGradedModule hiding shift cone
open scoped BigOperators

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)

/-- Index type of the full eight-slot complex. -/
abbrev PredRelIdx := { p : Fin 8 × CmpFullIdx // cmpFullVert p.2 = relSlotVert p.1 }

/-- The full eight-slot complex on `P ⊕ R̃(-1)`. -/
def predRelTotal : Data (vAlg R) PredRelIdx :=
  induceSlot (cmpFullData R D) 8 cmpFullVert (cmpFullRelSlotData R D H) (cmpFullDelta_vert R D)

/-- The `c`-cells. -/
@[reducible] def isCFull : CmpFullIdx → Bool
  | .inr (.inr (.inl p)) => isCRm1 p
  | .inr (.inr (.inr i)) => isCIdx i.1
  | _ => false

lemma eH0_zero_of_isCRm1 (p : PredRm1Idx) (hp : isCRm1 p = true) : eH0 R D H p = 0 :=
  eH0_zero_of_isC R D H p hp

/-- Entries of the slot matrices. -/
def predRelVal (a b : Fin 8) (x y : CmpFullIdx) : (vAlg R).A :=
  match a.1, b.1, x, y with
  | 0, 2, .inl (), .inr (.inl ()) => -p1V R (yP R)
  | 1, 2, .inl (), .inr (.inl ()) => -p1V R (xP R)
  | 0, 3, .inl (), .inr (.inr (.inl p)) | 1, 4, .inl (), .inr (.inr (.inl p)) =>
      p1V R (xP R) * eH0 R D H p
  | 1, 5, .inl (), .inr (.inr (.inl p)) => p1V R (yP R) * eH0 R D H p
  | 0, 6, .inl (), .inr (.inr (.inr i)) => pVal R (predH1 R D H) .p1r i.1
  | 1, 7, .inl (), .inr (.inr (.inr i)) => -pVal R (predH1 R D H) .p1r i.1
  | 2, 6, .inr (.inl ()), .inr (.inr (.inr l)) => eH0 R D H (.r0x l)
  | 3, 6, .inr (.inr (.inl (.r0y i))), .inr (.inr (.inr l)) => if i = l then eV R i.1.base else 0
  | 4, 6, .inr (.inr (.inl (.r0x i))), .inr (.inr (.inr l)) => if i = l then eV R i.1.base else 0
  | 4, 7, .inr (.inr (.inl (.r0y i))), .inr (.inr (.inr l)) => -if i = l then eV R i.1.base else 0
  | 5, 7, .inr (.inr (.inl (.r0x i))), .inr (.inr (.inr l)) => if i = l then eV R i.1.base else 0
  | _, _, _, _ => 0

lemma cmpFull_x_h1 (M : TwistEnd.Mat (cmpFullData R D)) (z : (vAlg R).A)
    (hM : ∀ x w, TwistEnd.val _ M x w =
      match x, w with | .inl (), .inr (.inl ()) => z | _, _ => 0) (x y : CmpFullIdx) :
    TwistEnd.val (cmpFullData R D) (M * cmpFullH1 R D H) x y =
      match x, y with
      | .inl (), .inr (.inr (.inl p)) => z * eH0 R D H p
      | _, _ => 0 := by
  change ∑ w : CmpFullIdx, TwistEnd.val _ M x w * TwistEnd.val _ (cmpFullH1 R D H) w y = _
  simp_rw [hM]
  rw [Finset.sum_eq_single (.inr (.inl ())) (fun w _ hw ↦ by
    rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases w with ⟨⟩ | ⟨⟩ | _ | _ <;>
      first | exact zero_mul _ | exact absurd rfl hw) (by simp)]
  rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
    first | rfl | exact zero_mul _ | exact mul_zero _

lemma cmpFull_h1_xr (x y : CmpFullIdx) :
    TwistEnd.val (cmpFullData R D) (cmpFullH1 R D H * cmpFullXR R D) x y =
      match x, y with
      | .inr (.inl ()), .inr (.inr (.inr l)) => eH0 R D H (.r0x l)
      | _, _ => 0 := by
  change ∑ w : CmpFullIdx, TwistEnd.val _ (cmpFullH1 R D H) x w * TwistEnd.val _ (cmpFullXR R D) w y = _
  rcases y with ⟨⟩ | ⟨⟩ | _ | l
  case inr.inr.inr =>
    rw [Finset.sum_eq_single (.inr (.inr (.inl (.r0x l)))) (fun w _ hw ↦ by
      rcases w with ⟨⟩ | ⟨⟩ | (r | _ | _) | _ <;> first
        | exact mul_zero _
        | (dsimp only [TwistEnd.val, cmpFullXR, mkFullMat]
           rw [ite_eq_right (fun h ↦ hw (by rw [h])), mul_zero])) (by simp)]
    rcases x with ⟨⟩ | ⟨⟩ | _ | _
    case inr.inl =>
      dsimp only [TwistEnd.val, cmpFullXR, cmpFullH1, mkFullMat]
      rw [ite_eq_left rfl]; exact (eH0_spec R D H (.r0x l)).right
    all_goals exact zero_mul _
  all_goals
    rw [Finset.sum_eq_zero fun w _ ↦ by
      rcases w with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> exact mul_zero _]
    rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rfl

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
lemma cmpFullRel_val (a b : Fin 8) (x y : CmpFullIdx) :
    TwistEnd.val (cmpFullData R D) ((cmpFullRelSlotData R D H).mat a b) x y =
      predRelVal R D H a b x y := by
  have hXP := cmpFull_x_h1 R D H (cmpFullXP R D) (p1V R (xP R)) (fun x w ↦ by
    rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases w with ⟨⟩ | ⟨⟩ | _ | _ <;> rfl) x y
  have hYP := cmpFull_x_h1 R D H (cmpFullYP R D) (p1V R (yP R)) (fun x w ↦ by
    rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases w with ⟨⟩ | ⟨⟩ | _ | _ <;> rfl) x y
  have hXR := cmpFull_h1_xr R D H x y
  change TwistEnd.val (cmpFullData R D) (relSlotMat (mkRel3SlotMat R (cmpFullXP R D) (cmpFullYP R D)
    (cmpFullXR R D) (cmpFullYR R D) (cmpFullH1 R D H) (cmpFullH0 R D H)) a b) x y = _
  rw [show relSlotMat (mkRel3SlotMat R (cmpFullXP R D) (cmpFullYP R D)
      (cmpFullXR R D) (cmpFullYR R D) (cmpFullH1 R D H) (cmpFullH0 R D H)) a b =
      (match a.1, b.1 with
        | 0, 2 => -cmpFullYP R D | 0, 3 => cmpFullXP R D * cmpFullH1 R D H | 0, 6 => cmpFullH0 R D H
        | 1, 2 => -cmpFullXP R D | 1, 4 => cmpFullXP R D * cmpFullH1 R D H
        | 1, 5 => cmpFullYP R D * cmpFullH1 R D H | 1, 7 => -cmpFullH0 R D H
        | 2, 6 => cmpFullH1 R D H * cmpFullXR R D | 3, 6 => cmpFullYR R D | 4, 6 => cmpFullXR R D
        | 4, 7 => -cmpFullYR R D | 5, 7 => cmpFullXR R D
        | _, _ => 0 : TwistEnd.Mat (cmpFullData R D)) from by fin_cases a <;> fin_cases b <;> rfl]
  rcases a with ⟨an, han⟩; rcases b with ⟨bn, hbn⟩
  interval_cases an <;> interval_cases bn <;> first
    | rfl
    | (refine Eq.trans hXP ?_; rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;> rfl)
    | (refine Eq.trans hYP ?_; rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;> rfl)
    | (refine Eq.trans hXR ?_; rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;> rfl)
    | (rcases x with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
        first | rfl | exact (neg_zero : -(0 : (vAlg R).A) = 0))

lemma predRelTotal_δ (p q : PredRelIdx) :
    (predRelTotal R D H).δ p q =
      (if p.1.1 = q.1.1 then ((relSlotDeg p.1.1).negOnePow : ℤ) • cmpFullDelta R D p.1.2 q.1.2 else 0) +
        predRelVal R D H p.1.1 q.1.1 p.1.2 q.1.2 := by
  rw [← cmpFullRel_val]; rfl

lemma predRel_isC_hp (p q : PredRelIdx) (hq : isCFull q.1.2 = true) (hp : ¬ isCFull p.1.2 = true) :
    (predRelTotal R D H).δ p q = 0 := by
  rw [predRelTotal_δ]
  rcases p with ⟨⟨a, x⟩, hx⟩; rcases q with ⟨⟨b, y⟩, hy⟩
  dsimp only at hp hq ⊢
  have h1 : cmpFullDelta R D x y = 0 := by
    rcases x with ⟨⟩ | ⟨⟩ | p | i <;> rcases y with ⟨⟩ | ⟨⟩ | q | l <;> first
      | rfl
      | exact isCRm1_hp R D p q hq hp
      | exact isCIdx_hp R D i.1 l.1 hq hp
  have h2 : predRelVal R D H a b x y = 0 := by
    have hne : ∀ i l : R0Idx, ¬ isCIdx i.1 = true → isCIdx l.1 = true → ¬ i = l :=
      fun i l hi hl h ↦ hi (h ▸ hl)
    unfold predRelVal; split <;> first
      | rfl
      | exact absurd hq (by decide)
      | (rw [eH0_zero_of_isCRm1 R D H _ hq, mul_zero])
      | exact eH0_zero_of_isCRm1 R D H _ hq
      | exact pVal_predH1_noC R D H _ _ hq
      | (rw [pVal_predH1_noC R D H _ _ hq, neg_zero])
      | exact ite_eq_right (hne _ _ hp hq)
      | (rw [ite_eq_right (hne _ _ hp hq), neg_zero])
  rw [h1, h2, smul_zero, ite_self, zero_add]

section Abq

/-- Embed the cells without `c`. -/
@[reducible] def cmpAbqToFull : CmpAbqIdx → CmpFullIdx
  | .inl () => .inl ()
  | .inr (.inl ()) => .inr (.inl ())
  | .inr (.inr (.inl p)) => .inr (.inr (.inl (rm1AbqToRm1 p)))
  | .inr (.inr (.inr i)) => .inr (.inr (.inr (abqR0ToR0 i)))

lemma cmpAbqToFull_not_isC (x : CmpAbqIdx) : ¬ isCFull (cmpAbqToFull x) = true := by
  rcases x with ⟨⟩ | ⟨⟩ | (i | i | j) | i
  · exact Bool.false_ne_true
  · exact Bool.false_ne_true
  · exact i.1.2
  · exact i.1.2
  · exact j.1.2
  · exact i.1.2

/-- The cells without `c`. -/
def abqCellEquiv : CmpAbqIdx ≃ { x : CmpFullIdx // ¬ isCFull x = true } where
  toFun x := ⟨cmpAbqToFull x, cmpAbqToFull_not_isC x⟩
  invFun := fun ⟨x, hx⟩ ↦ match x, hx with
    | .inl (), _ => .inl ()
    | .inr (.inl ()), _ => .inr (.inl ())
    | .inr (.inr (.inl (.r0x i))), h => .inr (.inr (.inl (.inl ⟨⟨i.1, h⟩, i.2⟩)))
    | .inr (.inr (.inl (.r0y i))), h => .inr (.inr (.inl (.inr (.inl ⟨⟨i.1, h⟩, i.2⟩))))
    | .inr (.inr (.inl (.r0r j))), h => .inr (.inr (.inl (.inr (.inr ⟨⟨j.1, h⟩, j.2⟩))))
    | .inr (.inr (.inr i)), h => .inr (.inr (.inr ⟨⟨i.1, h⟩, i.2⟩))
  left_inv x := by rcases x with ⟨⟩ | ⟨⟩ | (i | i | j) | i <;> rfl
  right_inv := fun ⟨x, hx⟩ ↦ by rcases x with ⟨⟩ | ⟨⟩ | (i | i | j) | i <;> rfl

lemma cmpAbqToFull_vert (x : CmpAbqIdx) : cmpFullVert (cmpAbqToFull x) = cmpAbqVert x := by
  rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rfl

/-- The slot cells without `c`. -/
def abqSlotEquiv : { p : Fin 8 × CmpAbqIdx // cmpAbqVert p.2 = relSlotVert p.1 } ≃
    { p : PredRelIdx // ¬ isCFull p.1.2 = true } where
  toFun p := ⟨⟨(p.1.1, cmpAbqToFull p.1.2), (cmpAbqToFull_vert p.1.2).trans p.2⟩,
    cmpAbqToFull_not_isC p.1.2⟩
  invFun p := ⟨(p.1.1.1, abqCellEquiv.symm ⟨p.1.1.2, p.2⟩), by
    rw [← cmpAbqToFull_vert,
      show cmpAbqToFull (abqCellEquiv.symm ⟨p.1.1.2, p.2⟩) = p.1.1.2 from
        congrArg Subtype.val (abqCellEquiv.apply_symm_apply ⟨p.1.1.2, p.2⟩)]
    exact p.1.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (abqCellEquiv.symm_apply_apply p.1.2))
  right_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl
    (congrArg Subtype.val (abqCellEquiv.apply_symm_apply ⟨p.1.1.2, p.2⟩))))

lemma cmpAbqRel_val (a b : Fin 8) (x y : CmpAbqIdx) :
    TwistEnd.val (cmpAbqData R D) ((cmpAbqRelSlotData R D H).mat a b) x y =
      predRelVal R D H a b (cmpAbqToFull x) (cmpAbqToFull y) := by
  have hinj : Function.Injective cmpAbqToFull := fun x y h ↦
    abqCellEquiv.injective (Subtype.ext h)
  have hout : ∀ w : CmpFullIdx, w ∉ Set.range cmpAbqToFull → isCFull w = true := fun w hw ↦ by
    by_contra h
    exact hw ⟨abqCellEquiv.symm ⟨w, h⟩, congrArg Subtype.val (abqCellEquiv.apply_symm_apply ⟨w, h⟩)⟩
  -- products restrict when the middle cells without `c` suffice
  have hprod : ∀ (X Y : TwistEnd.Mat (cmpAbqData R D)) (X' Y' : TwistEnd.Mat (cmpFullData R D)),
      (∀ u v, TwistEnd.val _ X u v = TwistEnd.val _ X' (cmpAbqToFull u) (cmpAbqToFull v)) →
      (∀ u v, TwistEnd.val _ Y u v = TwistEnd.val _ Y' (cmpAbqToFull u) (cmpAbqToFull v)) →
      (∀ u w, isCFull w = true → TwistEnd.val _ X' (cmpAbqToFull u) w = 0) →
      TwistEnd.val (cmpAbqData R D) (X * Y) x y =
        TwistEnd.val (cmpFullData R D) (X' * Y') (cmpAbqToFull x) (cmpAbqToFull y) :=
    fun X Y X' Y' hX hY h0 ↦ by
      change ∑ w, TwistEnd.val _ X x w * TwistEnd.val _ Y w y =
        ∑ w, TwistEnd.val _ X' (cmpAbqToFull x) w * TwistEnd.val _ Y' w (cmpAbqToFull y)
      exact Fintype.sum_of_injective cmpAbqToFull hinj _ _
        (fun w hw ↦ by rw [h0 x w (hout w hw), zero_mul]) (fun w ↦ by rw [hX, hY])
  have hXP : ∀ u v, TwistEnd.val _ (cmpAbqXP R D) u v =
      TwistEnd.val _ (cmpFullXP R D) (cmpAbqToFull u) (cmpAbqToFull v) := fun u v ↦ by
    rcases u with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases v with ⟨⟩ | ⟨⟩ | _ | _ <;> rfl
  have hYP : ∀ u v, TwistEnd.val _ (cmpAbqYP R D) u v =
      TwistEnd.val _ (cmpFullYP R D) (cmpAbqToFull u) (cmpAbqToFull v) := fun u v ↦ by
    rcases u with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases v with ⟨⟩ | ⟨⟩ | _ | _ <;> rfl
  have hH1 : ∀ u v, TwistEnd.val _ (cmpAbqH1 R D H) u v =
      TwistEnd.val _ (cmpFullH1 R D H) (cmpAbqToFull u) (cmpAbqToFull v) := fun u v ↦ by
    rcases u with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases v with ⟨⟩ | ⟨⟩ | _ | _ <;> rfl
  have hif : ∀ i l : AbqR0, (if i = l then eV R i.1.1.base else 0) =
      if abqR0ToR0 i = abqR0ToR0 l then eV R i.1.1.base else 0 := fun i l ↦
    if_congr ⟨fun h ↦ by rw [h], fun h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : R0Idx ↦ z.1) h))⟩ rfl rfl
  have hXR : ∀ u v, TwistEnd.val _ (cmpAbqXR R D) u v =
      TwistEnd.val _ (cmpFullXR R D) (cmpAbqToFull u) (cmpAbqToFull v) := fun u v ↦ by
    rcases u with ⟨⟩ | ⟨⟩ | (i | _ | _) | _ <;> rcases v with ⟨⟩ | ⟨⟩ | _ | l <;>
      first | rfl | exact hif i l
  have hYR : ∀ u v, TwistEnd.val _ (cmpAbqYR R D) u v =
      TwistEnd.val _ (cmpFullYR R D) (cmpAbqToFull u) (cmpAbqToFull v) := fun u v ↦ by
    rcases u with ⟨⟩ | ⟨⟩ | (_ | i | _) | _ <;> rcases v with ⟨⟩ | ⟨⟩ | _ | l <;>
      first | rfl | exact hif i l
  have hH0 : ∀ u v, TwistEnd.val _ (cmpAbqH0 R D H) u v =
      TwistEnd.val _ (cmpFullH0 R D H) (cmpAbqToFull u) (cmpAbqToFull v) := fun u v ↦ by
    rcases u with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases v with ⟨⟩ | ⟨⟩ | _ | _ <;> rfl
  have h0XP : ∀ u w, isCFull w = true → TwistEnd.val _ (cmpFullXP R D) (cmpAbqToFull u) w = 0 :=
    fun u w hw ↦ by
      rcases u with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases w with ⟨⟩ | ⟨⟩ | _ | _ <;>
        first | rfl | exact absurd hw Bool.false_ne_true
  have h0YP : ∀ u w, isCFull w = true → TwistEnd.val _ (cmpFullYP R D) (cmpAbqToFull u) w = 0 :=
    fun u w hw ↦ by
      rcases u with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases w with ⟨⟩ | ⟨⟩ | _ | _ <;>
        first | rfl | exact absurd hw Bool.false_ne_true
  have h0H1 : ∀ u w, isCFull w = true → TwistEnd.val _ (cmpFullH1 R D H) (cmpAbqToFull u) w = 0 :=
    fun u w hw ↦ by
      rcases u with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases w with ⟨⟩ | ⟨⟩ | _ | _ <;>
        first | rfl | exact eH0_zero_of_isCRm1 R D H _ hw | exact absurd hw Bool.false_ne_true
  have hneg : ∀ (X : TwistEnd.Mat (cmpAbqData R D)) (X' : TwistEnd.Mat (cmpFullData R D)),
      (∀ u v, TwistEnd.val _ X u v = TwistEnd.val _ X' (cmpAbqToFull u) (cmpAbqToFull v)) →
      TwistEnd.val (cmpAbqData R D) (-X) x y =
        TwistEnd.val (cmpFullData R D) (-X') (cmpAbqToFull x) (cmpAbqToFull y) :=
    fun X X' h ↦ congrArg Neg.neg (h x y)
  rw [← cmpFullRel_val]
  change TwistEnd.val (cmpAbqData R D) (relSlotMat (mkRel3SlotMat R (cmpAbqXP R D) (cmpAbqYP R D)
      (cmpAbqXR R D) (cmpAbqYR R D) (cmpAbqH1 R D H) (cmpAbqH0 R D H)) a b) x y =
    TwistEnd.val (cmpFullData R D) (relSlotMat (mkRel3SlotMat R (cmpFullXP R D) (cmpFullYP R D)
      (cmpFullXR R D) (cmpFullYR R D) (cmpFullH1 R D H) (cmpFullH0 R D H)) a b) _ _
  unfold relSlotMat; split
  case h_1 => exact hneg _ _ hYP
  case h_2 | h_5 => exact hprod _ _ _ _ hXP hH1 h0XP
  case h_3 => exact hH0 _ _
  case h_4 => exact hneg _ _ hXP
  case h_6 => exact hprod _ _ _ _ hYP hH1 h0YP
  case h_7 => exact hneg _ _ hH0
  case h_8 => exact hprod _ _ _ _ hH1 hXR h0H1
  case h_9 => exact hYR _ _
  case h_10 | h_12 => exact hXR _ _
  case h_11 => exact hneg _ _ hYR
  case h_13 => rfl

lemma predRel_quot_acyclic :
    IsAcyclic (quotBy (predRelTotal R D H) (fun p ↦ isCFull p.1.2 = true)
      (predRel_isC_hp R D H)) := by
  refine isAcyclic_of_reindex_p abqSlotEquiv (isAcyclic_of_congr
    (T₁ := induceSlot (cmpAbqData R D) 8 cmpAbqVert (cmpAbqRelSlotData R D H) (cmpAbqDelta_vert R D))
    ?_ ?_ ?_ (predRelAbqCx_acyclic R D H))
  · rintro ⟨⟨a, x⟩, hx⟩; rcases x with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> rfl
  · rintro ⟨⟨a, x⟩, hx⟩; rcases x with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> rfl
  · rintro ⟨⟨a, x⟩, hx⟩ ⟨⟨b, y⟩, hy⟩
    refine Eq.trans ?_ (predRelTotal_δ R D H (abqSlotEquiv ⟨(a, x), hx⟩).1
      (abqSlotEquiv ⟨(b, y), hy⟩).1).symm
    change (if a = b then ((relSlotDeg a).negOnePow : ℤ) • cmpAbqDelta R D x y else 0) +
        TwistEnd.val (cmpAbqData R D) ((cmpAbqRelSlotData R D H).mat a b) x y =
      (if a = b then ((relSlotDeg a).negOnePow : ℤ) • cmpFullDelta R D (cmpAbqToFull x) (cmpAbqToFull y)
        else 0) + predRelVal R D H a b (cmpAbqToFull x) (cmpAbqToFull y)
    rw [cmpAbqRel_val, show cmpAbqDelta R D x y = cmpFullDelta R D (cmpAbqToFull x) (cmpAbqToFull y) from by
      rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;> rfl]

end Abq

section CPart

/-- Rows of the `c`-block: slot, `x` or `y`, position. -/
abbrev CRow := Fin 3 × Fin 2 × Fin 3
/-- Columns of the `c`-block. -/
abbrev CCol := (Fin 3 × Fin 4) ⊕ (Fin 2 × Fin 3)

/-- Numbering of the rows. -/
def cRowEquiv : Fin 18 ≃ CRow where
  toFun i := (⟨i.1 / 6, by omega⟩, ⟨i.1 / 3 % 2, by omega⟩, ⟨i.1 % 3, by omega⟩)
  invFun p := ⟨6 * p.1.1 + 3 * p.2.1.1 + p.2.2.1, by omega⟩
  left_inv := by decide
  right_inv := by decide

/-- Numbering of the columns. -/
def cColEquiv : Fin 18 ≃ CCol where
  toFun i := if h : i.1 < 12 then .inl (⟨i.1 / 4, by omega⟩, ⟨i.1 % 4, by omega⟩)
    else .inr (⟨(i.1 - 12) / 3, by omega⟩, ⟨i.1 % 3, by omega⟩)
  invFun
    | .inl p => ⟨4 * p.1.1 + p.2.1, by omega⟩
    | .inr p => ⟨12 + 3 * p.1.1 + p.2.1, by omega⟩
  left_inv := by decide
  right_inv := by decide

/-- Entries of the `c`-block. -/
def cBlock : CRow → CCol → ℤ
  | (a, q, k), .inl (b, l) =>
      if a = b then (if q = 0 then (if l = k.succ then -1 else 0)
        else (if l = k.castSucc then 1 else 0)) else 0
  | (a, q, k), .inr (b, l) =>
      if k = l then
        (match a.1, q.1, b.1 with
          | 0, 1, 0 | 1, 0, 0 | 2, 0, 1 => 1
          | 1, 1, 1 => -1
          | _, _, _ => 0) else 0

private def cMat (i j : Fin 18) : ℤ := cBlock (cRowEquiv i) (cColEquiv j)

private def cInv (i j : Fin 18) : ℤ :=
  match i.1, j.1 with
  | 0, 3 | 4, 9 | 4, 12 | 4, 16 | 5, 10 | 5, 13 | 5, 17 | 6, 0 | 6, 4 | 7, 1 | 7, 5 | 8, 15 |
    9, 16 | 10, 17 | 11, 0 | 11, 4 | 12, 6 | 12, 10 | 12, 13 | 12, 17 | 13, 0 | 13, 4 | 14, 1 |
    14, 5 | 15, 12 | 15, 16 | 16, 13 | 16, 17 | 17, 0 | 17, 4 => 1
  | 0, 6 | 0, 10 | 0, 13 | 0, 17 | 1, 0 | 2, 1 | 3, 2 | 6, 7 | 7, 8 | 11, 7 | 11, 11 | 11, 14 |
    17, 7 | 17, 11 => -1
  | _, _ => 0

/-- Slots `3, 4, 5`. -/
@[reducible] def slotMid (a : Fin 3) : Fin 8 := ⟨a.1 + 3, by omega⟩
/-- Slots `6, 7`. -/
@[reducible] def slotTop (a : Fin 2) : Fin 8 := ⟨a.1 + 6, by omega⟩

/-- The cell of a row. -/
def cRowCell : CRow → Fin 8 × CmpFullIdx
  | (a, 0, k) => (slotMid a, .inr (.inr (.inl (.r0x ⟨.r0c k, rfl⟩))))
  | (a, 1, k) => (slotMid a, .inr (.inr (.inl (.r0y ⟨.r0c k, rfl⟩))))

/-- The cell of a column. -/
def cColCell : CCol → Fin 8 × CmpFullIdx
  | .inl (a, l) => (slotMid a, .inr (.inr (.inl (.r0r ⟨.r1c l, rfl⟩))))
  | .inr (b, k) => (slotTop b, .inr (.inr (.inr ⟨.r0c k, rfl⟩)))

/-- Position of a cell of `c` at the vertex `2`. -/
def r0cPos : PredIdx → Fin 3
  | .r0c k => k
  | _ => 0

/-- Position of a cell of `c` at the vertex `3`. -/
def r1cPos : PredIdx → Fin 4
  | .r1c k => k
  | _ => 0

/-- The numbering of the `c`-cells. -/
def cCellEquiv : CRow ⊕ CCol ≃ { p : PredRelIdx // isCFull p.1.2 = true } where
  toFun
    | .inl r => ⟨⟨cRowCell r, by rcases r with ⟨a, q, k⟩; fin_cases a <;> fin_cases q <;> rfl⟩,
        by rcases r with ⟨a, q, k⟩; fin_cases q <;> rfl⟩
    | .inr c => ⟨⟨cColCell c, by rcases c with ⟨a, k⟩ | ⟨a, k⟩ <;> fin_cases a <;> rfl⟩,
        by rcases c with ⟨a, k⟩ | ⟨a, k⟩ <;> rfl⟩
  invFun p := match p.1.1.2 with
    | .inr (.inr (.inl (.r0x i))) => .inl (⟨(p.1.1.1.1 - 3) % 3, by omega⟩, 0, r0cPos i.1)
    | .inr (.inr (.inl (.r0y i))) => .inl (⟨(p.1.1.1.1 - 3) % 3, by omega⟩, 1, r0cPos i.1)
    | .inr (.inr (.inl (.r0r j))) => .inr (.inl (⟨(p.1.1.1.1 - 3) % 3, by omega⟩, r1cPos j.1))
    | .inr (.inr (.inr i)) => .inr (.inr (⟨(p.1.1.1.1 - 6) % 2, by omega⟩, r0cPos i.1))
    | _ => .inl 0
  left_inv x := by
    rcases x with ⟨a, q, k⟩ | ⟨a, k⟩ | ⟨a, k⟩
    · fin_cases a <;> fin_cases q <;> rfl
    · fin_cases a <;> rfl
    · fin_cases a <;> rfl
  right_inv := fun ⟨⟨⟨a, x⟩, hx⟩, hc⟩ ↦ by
    rcases x with ⟨⟩ | ⟨⟩ | (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, hi⟩
    · exact absurd hc Bool.false_ne_true
    · exact absurd hc Bool.false_ne_true
    all_goals
      cases i <;> first
        | exact absurd hc Bool.false_ne_true
        | (simp [PredIdx.vert] at hi; done)
        | (fin_cases a <;> first
            | exact absurd hx (by dsimp only [cmpFullVert, relSlotVert]; decide)
            | rfl)

lemma p1PredDelta_r0c_r0c (k l : Fin 3) : p1PredDelta R D (.r0c k) (.r0c l) = 0 := rfl
lemma p1PredDelta_r1c_r1c (k l : Fin 4) : p1PredDelta R D (.r1c k) (.r1c l) = 0 := rfl

lemma predRel_c_row_col (r : CRow) (c : CCol) :
    (predRelTotal R D H).δ (cCellEquiv (.inl r)).1 (cCellEquiv (.inr c)).1 = cBlock r c • eV R 4 := by
  rw [predRelTotal_δ]
  have hif : ∀ k l : Fin 3, (if (⟨.r0c k, rfl⟩ : R0Idx) = ⟨.r0c l, rfl⟩ then eV R (PredIdx.r0c k).base else 0) =
      (if k = l then (1 : ℤ) else 0) • eV R 4 := fun k l ↦ by
    by_cases h : k = l
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, one_zsmul]
    · rw [ite_eq_right h, zero_zsmul, ite_eq_right fun e ↦ h (PredIdx.r0c.inj (congrArg Subtype.val e))]
  have hY := pVal_predYR_r0c R (D := D)
  have hX := pVal_predXR_r0c R (D := D)
  rcases r with ⟨a, q, k⟩; rcases c with ⟨b, l⟩ | ⟨b, l⟩
  · have h2 : ∀ x y, predRelVal R D H (slotMid a) (slotMid b) (.inr (.inr (.inl x))) (.inr (.inr (.inl y))) = 0 :=
      fun x y ↦ by fin_cases a <;> fin_cases b <;> cases x <;> rfl
    by_cases hab : a = b
    · subst hab
      have hs : ((relSlotDeg (slotMid a)).negOnePow : ℤ) = -1 := by fin_cases a <;> rfl
      fin_cases q
      · change (if slotMid a = slotMid a then ((relSlotDeg (slotMid a)).negOnePow : ℤ) •
            pVal R (predYR R D) (.r0c k) (.r1c l) else 0) + predRelVal R D H (slotMid a) (slotMid a)
            (.inr (.inr (.inl (.r0x ⟨.r0c k, rfl⟩))))
            (.inr (.inr (.inl (.r0r ⟨.r1c l, rfl⟩)))) =
          (if a = a then (if l = k.succ then (-1 : ℤ) else 0) else 0) • eV R 4
        rw [h2, hY, hs, ite_eq_left rfl, ite_eq_left rfl, add_zero]
        split_ifs <;> simp
      · change (if slotMid a = slotMid a then ((relSlotDeg (slotMid a)).negOnePow : ℤ) •
            -pVal R (predXR R D) (.r0c k) (.r1c l) else 0) + predRelVal R D H (slotMid a) (slotMid a)
            (.inr (.inr (.inl (.r0y ⟨.r0c k, rfl⟩))))
            (.inr (.inr (.inl (.r0r ⟨.r1c l, rfl⟩)))) =
          (if a = a then (if l = k.castSucc then (1 : ℤ) else 0) else 0) • eV R 4
        rw [h2, hX, hs, ite_eq_left rfl, ite_eq_left rfl, add_zero]
        split_ifs <;> simp
    · have hab' : ¬ slotMid a = slotMid b := fun h ↦ hab (Fin.ext (by
        have := congrArg Fin.val h; dsimp only at this; omega))
      have hz : cBlock (a, q, k) (.inl (b, l)) = 0 := ite_eq_right hab
      rw [hz, zero_zsmul]
      fin_cases q
      · change (if slotMid a = slotMid b then _ else 0) + predRelVal R D H (slotMid a) (slotMid b)
            (.inr (.inr (.inl (.r0x ⟨.r0c k, rfl⟩))))
            (.inr (.inr (.inl (.r0r ⟨.r1c l, rfl⟩)))) = 0
        rw [h2, ite_eq_right hab', add_zero]
      · change (if slotMid a = slotMid b then _ else 0) + predRelVal R D H (slotMid a) (slotMid b)
            (.inr (.inr (.inl (.r0y ⟨.r0c k, rfl⟩))))
            (.inr (.inr (.inl (.r0r ⟨.r1c l, rfl⟩)))) = 0
        rw [h2, ite_eq_right hab', add_zero]
  · have hab' : ¬ slotMid a = slotTop b := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    fin_cases a <;> fin_cases q <;> fin_cases b <;>
      (refine (congrArg₂ (· + ·) (ite_eq_right (by decide +revert)) rfl).trans ((zero_add _).trans ?_)) <;>
      first
        | exact hif k l
        | (refine (congrArg Neg.neg (hif k l)).trans ?_
           change _ = (if k = l then (-1 : ℤ) else 0) • eV R 4
           split_ifs <;> simp)
        | (change (0 : (vAlg R).A) = (if k = l then (0 : ℤ) else 0) • eV R 4; simp)

lemma predRel_c_row_row (r s : CRow) :
    (predRelTotal R D H).δ (cCellEquiv (.inl r)).1 (cCellEquiv (.inl s)).1 = 0 := by
  rw [predRelTotal_δ]
  rcases r with ⟨a, q, k⟩; rcases s with ⟨b, q', l⟩
  have h1 : cmpFullDelta R D (cCellEquiv (.inl (a, q, k))).1.1.2 (cCellEquiv (.inl (b, q', l))).1.1.2 = 0 := by
    fin_cases q <;> fin_cases q' <;> rfl
  have h2 : predRelVal R D H (cCellEquiv (.inl (a, q, k))).1.1.1 (cCellEquiv (.inl (b, q', l))).1.1.1
      (cCellEquiv (.inl (a, q, k))).1.1.2 (cCellEquiv (.inl (b, q', l))).1.1.2 = 0 := by
    fin_cases a <;> fin_cases b <;> fin_cases q <;> fin_cases q' <;> rfl
  rw [h1, h2, smul_zero, ite_self, add_zero]

lemma predRel_c_col (c : CCol) (x : CRow ⊕ CCol) :
    (predRelTotal R D H).δ (cCellEquiv (.inr c)).1 (cCellEquiv x).1 = 0 := by
  rw [predRelTotal_δ]
  have h1 : cmpFullDelta R D (cCellEquiv (.inr c)).1.1.2 (cCellEquiv x).1.1.2 = 0 := by
    rcases c with ⟨a, k⟩ | ⟨a, k⟩ <;> rcases x with ⟨b, q, l⟩ | ⟨b, l⟩ | ⟨b, l⟩ <;> (try fin_cases q) <;>
      first | rfl | exact (neg_zero : -(0 : (vAlg R).A) = 0)
  have h2 : predRelVal R D H (cCellEquiv (.inr c)).1.1.1 (cCellEquiv x).1.1.1
      (cCellEquiv (.inr c)).1.1.2 (cCellEquiv x).1.1.2 = 0 := by
    rcases c with ⟨a, k⟩ | ⟨a, k⟩ <;> rcases x with ⟨b, q, l⟩ | ⟨b, l⟩ | ⟨b, l⟩ <;> (try fin_cases q) <;>
      fin_cases a <;> fin_cases b <;> rfl
  rw [h1, h2, smul_zero, ite_self, add_zero]

lemma predRel_sub_acyclic :
    IsAcyclic (subBy (predRelTotal R D H) (fun p ↦ isCFull p.1.2 = true)
      (predRel_isC_hp R D H)) := by
  refine isAcyclic_of_reindex_p ((Equiv.sumCongr cRowEquiv cColEquiv).trans cCellEquiv)
    (isAcyclic_of_congr
      (T₁ := intMatCol (eV R 4) (eV_mem R 4) (eV_idem R 4) (eV_d R 4) (1 + (PredIdx.r0c 0).deg) cMat)
      ?_ ?_ ?_
      (isAcyclic_of_intMatInv (eV R 4) (eV_mem R 4) (eV_idem R 4) (eV_d R 4) _ cMat cInv
        (by decide +kernel) (by decide +kernel)))
  · rintro (i | i)
    · change _ = relSlotDeg (cRowCell (cRowEquiv i)).1 + cmpFullDeg (cRowCell (cRowEquiv i)).2
      rcases cRowEquiv i with ⟨a, q, k⟩
      fin_cases a <;> fin_cases q <;> rfl
    · change _ = relSlotDeg (cColCell (cColEquiv i)).1 + cmpFullDeg (cColCell (cColEquiv i)).2
      rcases cColEquiv i with ⟨a, k⟩ | ⟨a, k⟩ <;> fin_cases a <;> rfl
  · rintro (i | i)
    · change _ = eV R (cmpFullBase (cRowCell (cRowEquiv i)).2)
      rcases cRowEquiv i with ⟨a, q, k⟩
      fin_cases q <;> rfl
    · change _ = eV R (cmpFullBase (cColCell (cColEquiv i)).2)
      rcases cColEquiv i with ⟨a, k⟩ | ⟨a, k⟩ <;> rfl
  · rintro (i | i) (j | j)
    · exact (predRel_c_row_row R D H (cRowEquiv i) (cRowEquiv j)).symm
    · exact (predRel_c_row_col R D H (cRowEquiv i) (cColEquiv j)).symm
    · exact (predRel_c_col R D H (cColEquiv i) (.inl (cRowEquiv j))).symm
    · exact (predRel_c_col R D H (cColEquiv i) (.inr (cColEquiv j))).symm

end CPart

/-- The full eight-slot comparison complex of the predecessor is acyclic. -/
theorem predRelTotal_isAcyclic : IsAcyclic (predRelTotal R D H) :=
  isAcyclic_of_split _ _ (predRel_isC_hp R D H) (predRel_sub_acyclic R D H) (predRel_quot_acyclic R D H)

end IntegralARC.ProjectiveLine
