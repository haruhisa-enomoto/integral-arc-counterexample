/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.RelSlot
public import IntegralARC.ProjectiveLine.PredNuCmp

/-! # The comparison complex of the predecessor with the values at `∞` fixed, modulo `c`

The eight-slot version (see `RelSlot.lean`) of `p1Rel3Cx_acyclic` and `predCmpAbqCx_acyclic`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open DifferentialGradedModule hiding shift cone
open scoped BigOperators

variable (R : Type) [CommRing R]

lemma mkRel3SlotMat_supp {ι : Type} [Fintype ι] [DecidableEq ι] {T : Data (vAlg R) ι}
    (xp yp xr yr h1 h0 : TwistEnd.Mat T) (a b : Fin 12) (h : rel3Supp a b = false) :
    mkRel3SlotMat R xp yp xr yr h1 h0 a b = 0 := by
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- The eight-slot datum on `P ⊕ P(1)`. -/
def p1RelSlotData : SlotData (p1CmpData R) 8 PredP1Idx.vert 8 :=
  relSlotData (p1Rel3SlotData R) rfl rfl (mkRel3SlotMat_supp R _ _ _ _ _ _)
    (mul_assoc (p1YP R) (p1H1 R) (p1XR R)).symm

private def p1D2Mat (r c : Fin 2) : ℤ :=
  match r.1, c.1 with | 0, 0 => 1 | 1, 1 => -1 | _, _ => 0

private def p1M4Mat (r c : Fin 4) : ℤ :=
  match r.1, c.1 with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 3 => -1 | 3, 2 => 1
  | _, _ => 0

private def p1M4Inv (r c : Fin 4) : ℤ :=
  match r.1, c.1 with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 3 => 1 | 3, 0 => 1 | 3, 2 => -1
  | _, _ => 0

set_option maxHeartbeats 1600000 in
/-- The 12-generator 8-slot complex on `P ⊕ P(1)` is acyclic. -/
theorem p1RelCx_acyclic :
    IsAcyclic (induceSlot (p1CmpData R) 8 PredP1Idx.vert (p1RelSlotData R) (p1CmpDelta_vert R)) := by
  let T := induceSlot (p1CmpData R) 8 PredP1Idx.vert (p1RelSlotData R) (p1CmpDelta_vert R)
  have hval : ∀ (a b : Fin 8) (u v : PredP1Idx),
      TwistEnd.val (p1CmpData R) ((p1RelSlotData R).mat a b) u v =
      match a.1, b.1 with
      | 0, 2 => if u = .p0 ∧ v = .p1 then -p1V R (yP R) else 0
      | 1, 2 => if u = .p0 ∧ v = .p1 then -p1V R (xP R) else 0
      | 0, 3 | 1, 4 => if u = .p0 ∧ v = .q0 then p1V R (xP R) else 0
      | 1, 5 => if u = .p0 ∧ v = .q0 then p1V R (yP R) else 0
      | 0, 6 => if u = .p0 ∧ v = .q1r then eV R 0 else 0
      | 1, 7 => if u = .p0 ∧ v = .q1r then -eV R 0 else 0
      | 2, 6 | 4, 6 | 5, 7 =>
          if (if a.1 ≤ 2 then u = .p1 else u = .q0) ∧ v = .q1x then eV R 1 else 0
      | 3, 6 => if u = .q0 ∧ v = .q1y then eV R 1 else 0
      | 4, 7 => if u = .q0 ∧ v = .q1y then -eV R 1 else 0
      | _, _ => 0 := by
    intro a b u v
    have hmul : ∀ (x y : TwistEnd.Mat (p1CmpData R)),
        TwistEnd.val (p1CmpData R) (x * y) u v =
          ∑ w : PredP1Idx, TwistEnd.val _ x u w * TwistEnd.val _ y w v := fun _ _ ↦ rfl
    have hneg : ∀ (x : TwistEnd.Mat (p1CmpData R)),
        TwistEnd.val (p1CmpData R) (-x) u v = -TwistEnd.val (p1CmpData R) x u v := fun _ ↦ rfl
    change TwistEnd.val (p1CmpData R) (relSlotMat (mkRel3SlotMat R (p1XP R) (p1YP R) (p1XR R) (p1YR R) (p1H1 R) (p1H0 R)) a b) u v = _
    rw [show relSlotMat (mkRel3SlotMat R (p1XP R) (p1YP R) (p1XR R) (p1YR R) (p1H1 R) (p1H0 R)) a b =
        (match a.1, b.1 with
          | 0, 2 => -p1YP R | 0, 3 => p1XP R * p1H1 R | 0, 6 => p1H0 R
          | 1, 2 => -p1XP R | 1, 4 => p1XP R * p1H1 R | 1, 5 => p1YP R * p1H1 R | 1, 7 => -p1H0 R
          | 2, 6 => p1H1 R * p1XR R | 3, 6 => p1YR R | 4, 6 => p1XR R | 4, 7 => -p1YR R | 5, 7 => p1XR R
          | _, _ => 0 : TwistEnd.Mat (p1CmpData R)) from by fin_cases a <;> fin_cases b <;> rfl]
    rcases a with ⟨an, han⟩; rcases b with ⟨bn, hbn⟩
    have hxpl : eV R 0 * p1V R (xP R) = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).left
    have hxpr : p1V R (xP R) * eV R 1 = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).right
    have hypl : eV R 0 * p1V R (yP R) = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).left
    have hypr : p1V R (yP R) * eV R 1 = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).right
    interval_cases an <;> interval_cases bn <;> (try dsimp only) <;>
      first | rfl | (simp only [hneg, hmul, p1XP, p1YP, p1XR, p1YR, p1H1, p1H0, p1S_val, PredP1Idx.base, eV_idem, hxpl, hxpr, hypl, hypr] <;> cases u <;> cases v <;> simp [eV_idem, hxpl, hxpr, hypl, hypr])
  have hp : ∀ p q : { p : Fin 8 × PredP1Idx // p.2.vert = (p1RelSlotData R).sv p.1 },
      q.1.2.base = 0 → ¬ p.1.2.base = 0 → T.δ p q = 0 := by
    rintro ⟨⟨a, u⟩, hu⟩ ⟨⟨b, v⟩, hv⟩ hqb hpb
    change (if a = b then _ else 0) + TwistEnd.val (p1CmpData R) ((p1RelSlotData R).mat a b) u v = 0
    have hd : p1CmpDelta R u v = 0 := by cases u <;> cases v <;> first | rfl | exact absurd rfl hpb | exact absurd hqb (by decide)
    rw [show (p1CmpData R).δ u v = 0 from hd, smul_zero, ite_self, zero_add, hval]
    have hu' : u ≠ .p0 := fun h ↦ by cases h; exact hpb rfl
    have hv' : v ≠ .q1x ∧ v ≠ .q1y := ⟨fun h ↦ by cases h; simp [PredP1Idx.base] at hqb, fun h ↦ by cases h; simp [PredP1Idx.base] at hqb⟩
    split <;> simp [hu', hv'.1, hv'.2]
  refine isAcyclic_of_split T (fun p ↦ p.1.2.base = 0) hp ?_ ?_
  · let mk0 : Fin 2 ⊕ Fin 2 → { p : Fin 8 × PredP1Idx // p.2.vert = (p1RelSlotData R).sv p.1 }
      | .inl 0 => ⟨(0, .p0), rfl⟩ | .inl 1 => ⟨(1, .p0), rfl⟩
      | .inr 0 => ⟨(6, .q1r), rfl⟩ | .inr 1 => ⟨(7, .q1r), rfl⟩
    let e0 : Fin 2 ⊕ Fin 2 ≃ { p : { p : Fin 8 × PredP1Idx // p.2.vert = (p1RelSlotData R).sv p.1 } // p.1.2.base = 0 } :=
      { toFun := fun x ↦ ⟨mk0 x, by rcases x with k | k <;> fin_cases k <;> rfl⟩
        invFun := fun ⟨⟨⟨a, u⟩, _⟩, _⟩ ↦ match a.1, u with
          | 0, .p0 => .inl 0 | 1, .p0 => .inl 1
          | 6, .q1r => .inr 0 | _, _ => .inr 1
        left_inv := fun x ↦ by rcases x with k | k <;> fin_cases k <;> rfl
        right_inv := fun ⟨⟨⟨a, u⟩, hu⟩, hb⟩ ↦ by
          rcases a with ⟨an, han⟩
          cases u with
          | p0 => interval_cases an <;> first
              | exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext rfl) rfl))
              | (exfalso; simp [PredP1Idx.vert, p1RelSlotData, relSlotData, relSlotVert] at hu)
          | q1r => interval_cases an <;> first
              | exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext rfl) rfl))
              | (exfalso; simp [PredP1Idx.vert, p1RelSlotData, relSlotData, relSlotVert] at hu)
          | _ => cases hb }
    have hf12 : (0 : Fin 8).1 = 0 ∧ (1 : Fin 8).1 = 1 ∧ (2 : Fin 8).1 = 2 ∧ (3 : Fin 8).1 = 3 ∧
      (4 : Fin 8).1 = 4 ∧ (5 : Fin 8).1 = 5 ∧ (6 : Fin 8).1 = 6 ∧ (7 : Fin 8).1 = 7 := by decide
    have he0d : ∀ u v : PredP1Idx, u.base = 0 → v.base = 0 → p1CmpDelta R u v = 0 := fun u v hu hv ↦ by
      cases u <;> cases v <;> first | rfl | exact absurd hu (by decide) | exact absurd hv (by decide)
    exact isAcyclic_of_reindex_p e0 (isAcyclic_of_congr
      (T₁ := intMatCol (eV R 0) (eV_mem R 0) (eV_idem R 0) (eV_d R 0) 2 p1D2Mat)
      (fun | .inl k => by fin_cases k <;> rfl | .inr k => by fin_cases k <;> rfl)
      (fun | .inl k => by fin_cases k <;> rfl | .inr k => by fin_cases k <;> rfl)
      (fun x y ↦ by
        change _ = (if _ then _ else 0) + TwistEnd.val (p1CmpData R) ((p1RelSlotData R).mat (e0 x).1.1.1 (e0 y).1.1.1) (e0 x).1.1.2 (e0 y).1.1.2
        rw [show (p1CmpData R).δ (e0 x).1.1.2 (e0 y).1.1.2 = 0 from he0d _ _ (e0 x).2 (e0 y).2,
          smul_zero, ite_self, zero_add, hval]
        rcases x with r | r <;> rcases y with c | c <;> fin_cases r <;> fin_cases c <;>
          simp only [intMatCol, p1D2Mat, e0, mk0, Equiv.coe_fn_mk, hf12, Fin.isValue,
            Fin.val_zero, Fin.val_one, Fin.val_two, Fin.mk_zero, Fin.mk_one,
            ↓reduceIte, reduceCtorEq, and_self, and_false, false_and, zero_zsmul, one_zsmul, neg_one_zsmul])
      (isAcyclic_of_intMatInv (eV R 0) (eV_mem R 0) (eV_idem R 0) (eV_d R 0) 2 p1D2Mat p1D2Mat
        (by decide) (by decide)))
  · let mk1 : Fin 4 ⊕ Fin 4 → { p : Fin 8 × PredP1Idx // p.2.vert = (p1RelSlotData R).sv p.1 }
      | .inl 0 => ⟨(2, .p1), rfl⟩ | .inl 1 => ⟨(3, .q0), rfl⟩
      | .inl 2 => ⟨(4, .q0), rfl⟩ | .inl 3 => ⟨(5, .q0), rfl⟩
      | .inr 0 => ⟨(6, .q1x), rfl⟩ | .inr 1 => ⟨(6, .q1y), rfl⟩
      | .inr 2 => ⟨(7, .q1x), rfl⟩ | .inr 3 => ⟨(7, .q1y), rfl⟩
    let e1 : Fin 4 ⊕ Fin 4 ≃ { p : { p : Fin 8 × PredP1Idx // p.2.vert = (p1RelSlotData R).sv p.1 } // ¬ p.1.2.base = 0 } :=
      { toFun := fun x ↦ ⟨mk1 x, by rcases x with k | k <;> fin_cases k <;> (dsimp only [mk1, PredP1Idx.base]; intro h; cases h)⟩
        invFun := fun ⟨⟨⟨a, u⟩, _⟩, _⟩ ↦ match a.1, u with
          | 2, .p1 => .inl 0 | 3, .q0 => .inl 1 | 4, .q0 => .inl 2 | 5, .q0 => .inl 3
          | 6, .q1x => .inr 0 | 6, .q1y => .inr 1 | 7, .q1x => .inr 2 | _, _ => .inr 3
        left_inv := fun x ↦ by rcases x with k | k <;> fin_cases k <;> rfl
        right_inv := fun ⟨⟨⟨a, u⟩, hu⟩, hb⟩ ↦ by
          rcases a with ⟨an, han⟩
          cases u <;> (try exact absurd rfl hb) <;> interval_cases an <;>
            first | exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext rfl) rfl)) | (simp [PredP1Idx.vert, p1RelSlotData, relSlotData, relSlotVert] at hu) }
    have hd0 : ∀ u v : PredP1Idx, u.base ≠ 0 → v.base ≠ 0 → p1CmpDelta R u v = 0 := fun u v hu hv ↦ by
      cases u <;> cases v <;> first | rfl | exact absurd rfl hu | exact absurd rfl hv
    have hf12 : (0 : Fin 8).1 = 0 ∧ (1 : Fin 8).1 = 1 ∧ (2 : Fin 8).1 = 2 ∧ (3 : Fin 8).1 = 3 ∧
      (4 : Fin 8).1 = 4 ∧ (5 : Fin 8).1 = 5 ∧ (6 : Fin 8).1 = 6 ∧ (7 : Fin 8).1 = 7 := by decide
    have htri : ∀ (a b : Fin 8) (u v : PredP1Idx),
        (2 ≤ a.1 ∧ b.1 ≤ 5) ∨ 6 ≤ a.1 →
        TwistEnd.val (p1CmpData R) ((p1RelSlotData R).mat a b) u v = 0 := fun a b u v h ↦ by
      rw [hval]; rcases a with ⟨an, _⟩; rcases b with ⟨bn, _⟩
      dsimp only at h ⊢
      interval_cases an <;> interval_cases bn <;> first | omega | rfl
    have he1_lo : ∀ r : Fin 4, 2 ≤ (e1 (.inl r)).1.1.1.1 ∧ (e1 (.inl r)).1.1.1.1 ≤ 5 := fun r ↦ by
      fin_cases r <;> dsimp only [e1, mk1, Equiv.coe_fn_mk] <;> simp only [hf12] <;> omega
    have he1_hi : ∀ r : Fin 4, 6 ≤ (e1 (.inr r)).1.1.1.1 := fun r ↦ by
      fin_cases r <;> dsimp only [e1, mk1, Equiv.coe_fn_mk] <;> simp only [hf12] <;> omega
    exact isAcyclic_of_reindex_p e1 (isAcyclic_of_congr
      (T₁ := intMatCol (eV R 1) (eV_mem R 1) (eV_idem R 1) (eV_d R 1) 1 p1M4Mat)
      (fun | .inl k => by fin_cases k <;> rfl | .inr k => by fin_cases k <;> rfl)
      (fun | .inl k => by fin_cases k <;> rfl | .inr k => by fin_cases k <;> rfl)
      (fun x y ↦ by
        change _ = (if _ then _ else 0) + TwistEnd.val (p1CmpData R) ((p1RelSlotData R).mat (e1 x).1.1.1 (e1 y).1.1.1) (e1 x).1.1.2 (e1 y).1.1.2
        rw [show (p1CmpData R).δ (e1 x).1.1.2 (e1 y).1.1.2 = 0 from hd0 _ _ (e1 x).2 (e1 y).2,
          smul_zero, ite_self, zero_add]
        rcases x with r | r <;> rcases y with c | c
        · rw [htri _ _ _ _ (Or.inl ⟨(he1_lo r).1, (he1_lo c).2⟩)]; rfl
        · rw [hval]; fin_cases r <;> fin_cases c <;>
            simp only [intMatCol, p1M4Mat, e1, mk1, Equiv.coe_fn_mk, hf12, Fin.isValue, Fin.val_zero,
              Fin.val_one, Fin.val_two, Fin.val_mk, Fin.mk_zero, Fin.mk_one, Nat.reduceLeDiff, ↓reduceIte,
              reduceCtorEq, and_self, and_false, false_and, zero_zsmul, one_zsmul, neg_one_zsmul]
        · rw [htri _ _ _ _ (Or.inr (he1_hi r))]; rfl
        · rw [htri _ _ _ _ (Or.inr (he1_hi r))]; rfl)
      (isAcyclic_of_intMatInv (eV R 1) (eV_mem R 1) (eV_idem R 1) (eV_d R 1) 1 p1M4Mat p1M4Inv
        (by decide) (by decide)))


variable (D : PredData R) (H : PredHData R D)

/-- The eight-slot datum on `P ⊕ R̃(-1)_{abq}`. -/
def cmpAbqRelSlotData : SlotData (cmpAbqData R D) 8 cmpAbqVert 8 :=
  relSlotData (cmpAbqRel3SlotData R D H) rfl rfl (mkRel3SlotMat_supp R _ _ _ _ _ _)
    (mul_assoc (cmpAbqYP R D) (cmpAbqH1 R D H) (cmpAbqXR R D)).symm

set_option maxHeartbeats 800000 in
/-- The 8-slot comparison complex on `P ⊕ R̃(-1)_{abq}` is acyclic. -/
theorem predRelAbqCx_acyclic :
    IsAcyclic (induceSlot (cmpAbqData R D) 8 cmpAbqVert (cmpAbqRelSlotData R D H) (cmpAbqDelta_vert R D)) := by
  have hv : ∀ j i, j.vert ≠ cmpAbqVert i → h1Phi R D H j i = 0 := fun j i h ↦ by
    cases j <;> rcases i with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | exact absurd rfl h
  have hsum6 : ∀ f : PredP1Idx → (vAlg R).A, ∑ b : PredP1Idx, f b = f .p0 + f .p1 + f .q0 + f .q1r + f .q1x + f .q1y :=
    fun f ↦ by change PredP1Idx.all.toFinset.sum f = _; rw [List.sum_toFinset _ (by decide)]; simp [PredP1Idx.all, add_assoc]
  have hmul : ∀ (A2 B2 : TwistEnd.Mat (p1CmpData R)) (A1 B1 : TwistEnd.Mat (cmpAbqData R D)),
      (∀ x y, ∑ i, TwistEnd.val _ A2 x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ A1 i y) →
      (∀ x y, ∑ i, TwistEnd.val _ B2 x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ B1 i y) →
      ∀ x y, ∑ i, TwistEnd.val _ (A2 * B2) x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ (A1 * B1) i y := by
    intro A2 B2 A1 B1 hA hB x y
    calc ∑ i, (∑ m, TwistEnd.val _ A2 x m * TwistEnd.val _ B2 m i) * h1Phi R D H i y
        = ∑ m, TwistEnd.val _ A2 x m * ∑ i, TwistEnd.val _ B2 m i * h1Phi R D H i y := by
            simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
      _ = ∑ i, (∑ m, TwistEnd.val _ A2 x m * h1Phi R D H m i) * TwistEnd.val _ B1 i y := by
            simp_rw [hB, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]; exact Finset.sum_comm
      _ = ∑ m, ∑ i, h1Phi R D H x m * (TwistEnd.val _ A1 m i * TwistEnd.val _ B1 i y) := by
            simp_rw [hA, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ = _ := by simp only [← Finset.mul_sum]; rfl
  have hneg : ∀ (A2 : TwistEnd.Mat (p1CmpData R)) (A1 : TwistEnd.Mat (cmpAbqData R D)) x y,
      (∑ i, TwistEnd.val _ A2 x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ A1 i y) →
      ∑ i, TwistEnd.val _ (-A2) x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ (-A1) i y := by
    intro A2 A1 x y h; change ∑ i, (-TwistEnd.val _ A2 x i) * _ = ∑ i, _ * (-TwistEnd.val _ A1 i y)
    simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, h]
  have hXP : ∀ x y, ∑ i, TwistEnd.val _ (p1XP R) x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ (cmpAbqXP R D) i y := fun x y ↦ by
    have hxpl : eV R 0 * p1V R (xP R) = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).left
    have hxpr : p1V R (xP R) * eV R 1 = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).right
    rw [hsum6, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    cases x <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      simp [p1XP, cmpAbqXP, p1S_val, mkCmpMat, h1Phi, TwistEnd.val, PredP1Idx.base, cmpAbqBase, hxpl, hxpr]
  have hYP : ∀ x y, ∑ i, TwistEnd.val _ (p1YP R) x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ (cmpAbqYP R D) i y := fun x y ↦ by
    have hypl : eV R 0 * p1V R (yP R) = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).left
    have hypr : p1V R (yP R) * eV R 1 = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).right
    rw [hsum6, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    cases x <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      simp [p1YP, cmpAbqYP, p1S_val, mkCmpMat, h1Phi, TwistEnd.val, PredP1Idx.base, cmpAbqBase, hypl, hypr]
  have hXR : ∀ x y, ∑ i, TwistEnd.val _ (p1XR R) x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ (cmpAbqXR R D) i y := fun x y ↦ by
    rw [hsum6, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    cases x <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      simp only [p1XR, cmpAbqXR, p1S_val, mkCmpMat, h1Phi, TwistEnd.val, PredP1Idx.base, eV_idem,
        reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_eq_single (.inl l) (fun r _ hr ↦ by rcases r with r | _ | _ <;> (dsimp only; first | (rw [ite_eq_right (fun h ↦ hr (by rw [h])), mul_zero]) | exact mul_zero _)) (by simp)]
    dsimp only [eH0, rm1AbqToRm1]; rw [ite_eq_left rfl]
    exact ((h2Map R D H).left .q0x l.1).trans ((h2Map R D H).right .q0x l.1).symm
  have hYR : ∀ x y, ∑ i, TwistEnd.val _ (p1YR R) x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ (cmpAbqYR R D) i y := fun x y ↦ by
    rw [hsum6, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    cases x <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      simp only [p1YR, cmpAbqYR, p1S_val, mkCmpMat, h1Phi, TwistEnd.val, PredP1Idx.base, eV_idem,
        reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_eq_single (.inr (.inl l)) (fun r _ hr ↦ by rcases r with _ | r | _ <;> (dsimp only; first | (rw [ite_eq_right (fun h ↦ hr (by rw [h])), mul_zero]) | exact mul_zero _)) (by simp)]
    dsimp only [eH0, rm1AbqToRm1]; rw [ite_eq_left rfl]
    exact ((h2Map R D H).left .q0y l.1).trans ((h2Map R D H).right .q0y l.1).symm
  have hH1 : ∀ x y, ∑ i, TwistEnd.val _ (p1H1 R) x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ (cmpAbqH1 R D H) i y := fun x y ↦ by
    rw [hsum6, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    cases x <;> rcases y with ⟨⟩ | ⟨⟩ | q | _ <;>
      simp only [p1H1, cmpAbqH1, p1S_val, mkCmpMat, h1Phi, TwistEnd.val, PredP1Idx.base, eV_idem,
        reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
  have hH0 : ∀ x y, ∑ i, TwistEnd.val _ (p1H0 R) x i * h1Phi R D H i y = ∑ i, h1Phi R D H x i * TwistEnd.val _ (cmpAbqH0 R D H) i y := fun x y ↦ by
    rw [hsum6, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    cases x <;> rcases y with ⟨⟩ | ⟨⟩ | _ | l <;>
      simp only [p1H0, cmpAbqH0, p1S_val, mkCmpMat, h1Phi, TwistEnd.val, PredP1Idx.base, eV_idem,
        reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
  refine isAcyclic_of_slotMap (cmpAbqRelSlotData R D H) (p1RelSlotData R)
    (cmpAbqDelta_vert R D) (p1CmpDelta_vert R) rfl rfl
    (relSlotMat_tri _) (relSlotMat_tri _)
    (h1Map R D H) hv ?_ (p1RelCx_acyclic R) ?_
  · intro a c j l _ _
    change ∑ i, TwistEnd.val _ (relSlotMat (mkRel3SlotMat R (p1XP R) (p1YP R) (p1XR R) (p1YR R) (p1H1 R) (p1H0 R)) a c) j i *
        h1Phi R D H i l =
      ∑ i, h1Phi R D H j i * TwistEnd.val _ (relSlotMat (mkRel3SlotMat R (cmpAbqXP R D) (cmpAbqYP R D) (cmpAbqXR R D)
        (cmpAbqYR R D) (cmpAbqH1 R D H) (cmpAbqH0 R D H)) a c) i l
    unfold relSlotMat; split
    case h_1 => exact hneg _ _ _ _ (hYP j l)
    case h_2 | h_5 => exact hmul _ _ _ _ hXP hH1 j l
    case h_3 => exact hH0 j l
    case h_4 => exact hneg _ _ _ _ (hXP j l)
    case h_6 => exact hmul _ _ _ _ hYP hH1 j l
    case h_7 => exact hneg _ _ _ _ (hH0 j l)
    case h_8 => exact hmul _ _ _ _ hH1 hXR j l
    case h_9 => exact hYR j l
    case h_10 | h_12 => exact hXR j l
    case h_11 => exact hneg _ _ _ _ (hYR j l)
    case h_13 =>
      exact (Finset.sum_eq_zero fun _ _ ↦ zero_mul _).trans (Finset.sum_eq_zero fun _ _ ↦ mul_zero _).symm
  · have hv0 : IsAcyclic (cone (vertSliceMap (cmpAbqDelta_vert R D) (p1CmpDelta_vert R) (h1Map R D H) hv 0)) :=
      isAcyclic_of_reindex_p
        { toFun := fun | .inl () => .inl ⟨.p0, rfl⟩ | .inr () => .inr ⟨.inl (), rfl⟩
          invFun := fun | .inl _ => .inl () | .inr _ => .inr ()
          left_inv := fun | .inl () | .inr () => rfl
          right_inv := fun | .inl ⟨u, hu⟩ => by cases u <;> first | rfl | simp [PredP1Idx.vert] at hu
                           | .inr ⟨x, hx⟩ => by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | simp [cmpAbqVert] at hx }
        (isAcyclic_of_congr (fun | .inl () | .inr () => rfl) (fun | .inl () | .inr () => rfl)
          (fun | .inl (), .inl () | .inl (), .inr () | .inr (), .inl () | .inr (), .inr () => by simp [cone, reindex, vertSlice, vertSliceMap, subBy, unitCol, h1Map, h1Phi, cmpAbqData, cmpAbqDelta, p1CmpData, p1CmpDelta])
          (isAcyclic_cone_id (unitCol R 0)))
    have hv1 : IsAcyclic (cone (vertSliceMap (cmpAbqDelta_vert R D) (p1CmpDelta_vert R) (h1Map R D H) hv 1)) :=
      isAcyclic_of_reindex_p
        { toFun := fun | .inl () => .inl ⟨.p1, rfl⟩ | .inr () => .inr ⟨.inr (.inl ()), rfl⟩
          invFun := fun | .inl _ => .inl () | .inr _ => .inr ()
          left_inv := fun | .inl () | .inr () => rfl
          right_inv := fun | .inl ⟨u, hu⟩ => by cases u <;> first | rfl | simp [PredP1Idx.vert] at hu
                           | .inr ⟨x, hx⟩ => by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | simp [cmpAbqVert] at hx }
        (isAcyclic_of_congr (fun | .inl () | .inr () => rfl) (fun | .inl () | .inr () => rfl)
          (fun | .inl (), .inl () | .inl (), .inr () | .inr (), .inl () | .inr (), .inr () => by simp [cone, reindex, vertSlice, vertSliceMap, subBy, unitCol, h1Map, h1Phi, cmpAbqData, cmpAbqDelta, p1CmpData, p1CmpDelta])
          (isAcyclic_cone_id (unitCol R 1)))
    have hv2 : IsAcyclic (cone (vertSliceMap (cmpAbqDelta_vert R D) (p1CmpDelta_vert R) (h1Map R D H) hv 2)) :=
      isAcyclic_of_reindex_p
        { toFun := fun | .inl () => .inl ⟨.q0, rfl⟩ | .inr p => .inr ⟨.inr (.inr (.inl p)), rfl⟩
          invFun := fun | .inl _ => .inl () | .inr ⟨.inr (.inr (.inl p)), _⟩ => .inr p | _ => .inl ()
          left_inv := fun | .inl () | .inr _ => rfl
          right_inv := fun | .inl ⟨u, hu⟩ => by cases u <;> first | rfl | simp [PredP1Idx.vert] at hu
                           | .inr ⟨x, hx⟩ => by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | simp [cmpAbqVert] at hx }
        (isAcyclic_of_congr (fun | .inl () | .inr _ => rfl) (fun | .inl () | .inr _ => rfl)
          (fun | .inl (), .inl () | .inl (), .inr _ | .inr _, .inl () | .inr _, .inr _ => rfl)
          (eH0Cone_acyclic R D H))
    have hv3 : IsAcyclic (cone (vertSliceMap (cmpAbqDelta_vert R D) (p1CmpDelta_vert R) (h1Map R D H) hv 3)) :=
      isAcyclic_of_reindex_p
        { toFun := fun
            | .inl ⟨.q0r, _⟩ => .inl ⟨.q1r, rfl⟩ | .inl ⟨.q0x, _⟩ => .inl ⟨.q1x, rfl⟩ | .inl _ => .inl ⟨.q1y, rfl⟩
            | .inr i => .inr ⟨.inr (.inr (.inr i)), rfl⟩
          invFun := fun
            | .inl ⟨.q1r, _⟩ => .inl ⟨.q0r, rfl⟩ | .inl ⟨.q1x, _⟩ => .inl ⟨.q0x, rfl⟩ | .inl _ => .inl ⟨.q0y, rfl⟩
            | .inr ⟨.inr (.inr (.inr i)), _⟩ => .inr i | _ => .inl ⟨.q0r, rfl⟩
          left_inv := fun
            | .inl ⟨u, hu⟩ => by cases u <;> first | rfl | simp [P2Idx.vert] at hu
            | .inr _ => rfl
          right_inv := fun
            | .inl ⟨u, hu⟩ => by cases u <;> first | rfl | simp [PredP1Idx.vert] at hu
            | .inr ⟨x, hx⟩ => by rcases x with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | simp [cmpAbqVert] at hx }
        (isAcyclic_of_congr
          (fun
            | .inl ⟨u, hu⟩ => by cases u <;> first | rfl | simp [P2Idx.vert] at hu
            | .inr _ => rfl)
          (fun
            | .inl ⟨u, hu⟩ => by cases u <;> first | rfl | simp [P2Idx.vert] at hu
            | .inr _ => rfl)
          (fun
            | .inl ⟨u, hu⟩, .inl ⟨w, hw⟩ => by cases u <;> (try simp [P2Idx.vert] at hu) <;> cases w <;> first | rfl | simp [P2Idx.vert] at hw
            | .inl ⟨u, hu⟩, .inr _ => by cases u <;> first | rfl | simp [P2Idx.vert] at hu
            | .inr _, .inl ⟨u, _⟩ => by cases u <;> rfl
            | .inr _, .inr _ => rfl)
          (h2Cone_v2_acyclic R D H))
    intro a; fin_cases a <;> first | exact hv0 | exact hv1 | exact hv2 | exact hv3


end IntegralARC.ProjectiveLine
