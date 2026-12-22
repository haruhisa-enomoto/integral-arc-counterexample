/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredRelAcyc
public import IntegralARC.Kernel.TwistSolve

/-! # Rows of the eight-slot comparison complex of the predecessor

The complex `predRelTotal` has a contraction (`exists_predRelContr`), and its rows are written out
for a vector with values in any algebra to which `(vAlg R).A` maps.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)

/-- Weight of a cell inside its slot. -/
def cmpFullWt : CmpFullIdx → ℕ
  | .inr (.inr (.inl (.r0x i))) | .inr (.inr (.inl (.r0y i))) => i.1.wt
  | .inr (.inr (.inl (.r0r j))) => 10 + j.1.wt
  | .inr (.inr (.inr i)) => i.1.wt
  | _ => 0

lemma predIdx_wt_lt (i : PredIdx) : i.wt < 10 := by cases i <;> simp [PredIdx.wt]

lemma cmpFullWt_lt (x : CmpFullIdx) : cmpFullWt x < 20 := by
  rcases x with ⟨⟩ | ⟨⟩ | (i | i | j) | i <;> dsimp only [cmpFullWt]
  · omega
  · omega
  · have := predIdx_wt_lt i.1; omega
  · have := predIdx_wt_lt i.1; omega
  · have := predIdx_wt_lt j.1; omega
  · have := predIdx_wt_lt i.1; omega

lemma cmpFullDelta_wt (x y : CmpFullIdx) (h : cmpFullDelta R D x y ≠ 0) : cmpFullWt x < cmpFullWt y := by
  rcases x with ⟨⟩ | ⟨⟩ | (i | i | j) | i <;> rcases y with ⟨⟩ | ⟨⟩ | (i' | i' | j') | i' <;>
    first
    | exact absurd rfl h
    | exact p1PredDelta_wt R D _ _ h
    | exact p1PredDelta_wt R D _ _ fun e ↦ h (by
        change -p1PredDelta R D j.1 j'.1 = 0; rw [e, neg_zero])
    | exact lt_of_lt_of_le (predIdx_wt_lt i.1) (Nat.le_add_right _ _)
    | exact Nat.add_lt_add_left (p1PredDelta_wt R D _ _ fun e ↦ h (by
        change -p1PredDelta R D j.1 j'.1 = 0; rw [e, neg_zero])) 10

lemma predRelTotal_wt (p q : PredRelIdx) (h : (predRelTotal R D H).δ p q ≠ 0) :
    20 * p.1.1.1 + cmpFullWt p.1.2 < 20 * q.1.1.1 + cmpFullWt q.1.2 := by
  by_contra hlt
  apply h
  rw [predRelTotal_δ]
  have h2 := cmpFullWt_lt p.1.2
  have h3 := cmpFullWt_lt q.1.2
  have hle : q.1.1 ≤ p.1.1 := by rw [Fin.le_iff_val_le_val]; omega
  have hv : predRelVal R D H p.1.1 q.1.1 p.1.2 q.1.2 = 0 := by
    rw [← cmpFullRel_val,
      show (cmpFullRelSlotData R D H).mat p.1.1 q.1.1 = 0 from relSlotMat_tri _ _ _ hle]; rfl
  rw [hv, add_zero]
  by_cases hab : p.1.1 = q.1.1
  · rw [ite_eq_left hab]
    have : cmpFullDelta R D p.1.2 q.1.2 = 0 := by
      by_contra hne
      have := cmpFullDelta_wt R D _ _ hne
      rw [hab] at hlt; omega
    rw [this, smul_zero]
  · exact ite_eq_right hab

/-- A contraction of the eight-slot comparison complex. -/
theorem exists_predRelContr :
    ∃ C : Contr (vAlg R) PredRelIdx, C.deg = (predRelTotal R D H).deg ∧
      C.f = (predRelTotal R D H).f ∧ C.δ = (predRelTotal R D H).δ :=
  exists_contr _ (fun p ↦ 20 * p.1.1.1 + cmpFullWt p.1.2) (predRelTotal_wt R D H)
    (predRelTotal_isAcyclic R D H)

/-! ### Cells -/

/-- The two cells at `P₀`. -/
@[reducible] def relP0 (a : Fin 2) : PredRelIdx :=
  ⟨(⟨a.1, by omega⟩, .inl ()), by fin_cases a <;> rfl⟩
/-- The cell at `P₁`. -/
@[reducible] def relP1 : PredRelIdx := ⟨(2, .inr (.inl ())), rfl⟩
/-- The cells at `R̃(-1)₀`. -/
@[reducible] def relM (a : Fin 3) (p : PredRm1Idx) : PredRelIdx :=
  ⟨(slotMid a, .inr (.inr (.inl p))), by fin_cases a <;> rfl⟩
/-- The cells at `R̃₀`. -/
@[reducible] def relT (a : Fin 2) (i : R0Idx) : PredRelIdx :=
  ⟨(slotTop a, .inr (.inr (.inr i))), by fin_cases a <;> rfl⟩

/-- All cells. -/
def predRelEquiv : Fin 2 ⊕ Unit ⊕ (Fin 3 × PredRm1Idx) ⊕ (Fin 2 × R0Idx) ≃ PredRelIdx where
  toFun
    | .inl a => relP0 a
    | .inr (.inl ()) => relP1
    | .inr (.inr (.inl p)) => relM p.1 p.2
    | .inr (.inr (.inr p)) => relT p.1 p.2
  invFun p := match p.1.2 with
    | .inl () => .inl ⟨p.1.1.1 % 2, by omega⟩
    | .inr (.inl ()) => .inr (.inl ())
    | .inr (.inr (.inl q)) => .inr (.inr (.inl (⟨(p.1.1.1 - 3) % 3, by omega⟩, q)))
    | .inr (.inr (.inr i)) => .inr (.inr (.inr (⟨(p.1.1.1 - 6) % 2, by omega⟩, i)))
  left_inv x := by
    rcases x with a | ⟨⟩ | ⟨a, p⟩ | ⟨a, i⟩
    · fin_cases a <;> rfl
    · rfl
    · fin_cases a <;> rfl
    · fin_cases a <;> rfl
  right_inv := fun ⟨⟨a, x⟩, hx⟩ ↦ by
    rcases x with ⟨⟩ | ⟨⟩ | p | i <;> fin_cases a <;> first
      | exact absurd hx (by dsimp only [cmpFullVert, relSlotVert]; decide)
      | rfl

lemma sum_predRelIdx {M : Type*} [AddCommMonoid M] (f : PredRelIdx → M) :
    ∑ p : PredRelIdx, f p = ∑ a : Fin 2, f (relP0 a) + (f relP1 +
      (∑ a : Fin 3, ∑ p : PredRm1Idx, f (relM a p) + ∑ a : Fin 2, ∑ i : R0Idx, f (relT a i))) := by
  rw [← predRelEquiv.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (Fintype.sum_unique _) rfl)

/-! ### Rows -/

section Rows

variable {E : Type} [Ring E] (φ : (vAlg R).A →+ E) (y : PredRelIdx → E)

/-- A row of the complex applied to `y`. -/
def predRelRow (p : PredRelIdx) : E := ∑ q, φ ((predRelTotal R D H).δ p q) * y q

lemma predRelRow_P0_0 :
    predRelRow R D H φ y (relP0 0) =
      -(φ (p1V R (yP R)) * y relP1) +
        (∑ p : PredRm1Idx, φ (p1V R (xP R) * eH0 R D H p) * y (relM 0 p) +
          ∑ i : R0Idx, φ (pVal R (predH1 R D H) .p1r i.1) * y (relT 0 i)) := by
  have h : ∀ q, (predRelTotal R D H).δ (relP0 0) q = predRelVal R D H 0 q.1.1 (.inl ()) q.1.2 := fun q ↦ by
    rw [predRelTotal_δ]
    rw [show cmpFullDelta R D (relP0 0).1.2 q.1.2 = 0 from rfl, smul_zero, ite_self, zero_add]; rfl
  unfold predRelRow
  simp_rw [h]
  rw [sum_predRelIdx, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_two]
  have z : ∀ e : E, φ (0 : (vAlg R).A) * e = 0 := fun e ↦ by rw [map_zero, zero_mul]
  have z1 : ∀ p, predRelVal R D H 0 (relM 1 p).1.1 (.inl ()) (relM 1 p).1.2 = 0 := fun _ ↦ rfl
  have z2 : ∀ p, predRelVal R D H 0 (relM 2 p).1.1 (.inl ()) (relM 2 p).1.2 = 0 := fun _ ↦ rfl
  have z3 : ∀ p, predRelVal R D H 0 (relT 1 p).1.1 (.inl ()) (relT 1 p).1.2 = 0 := fun _ ↦ rfl
  have z4 : predRelVal R D H 0 (relP0 0).1.1 (.inl ()) (relP0 0).1.2 = 0 := rfl
  have z5 : predRelVal R D H 0 (relP0 1).1.1 (.inl ()) (relP0 1).1.2 = 0 := rfl
  have e1 : predRelVal R D H 0 relP1.1.1 (.inl ()) relP1.1.2 = -p1V R (yP R) := rfl
  simp only [z1, z2, z3, z4, z5, e1, z, Finset.sum_const_zero, add_zero, zero_add, map_neg, neg_mul]
  rfl

lemma predRelRow_P0_1 :
    predRelRow R D H φ y (relP0 1) =
      -(φ (p1V R (xP R)) * y relP1) +
        (∑ p : PredRm1Idx, φ (p1V R (xP R) * eH0 R D H p) * y (relM 1 p) +
          ∑ p : PredRm1Idx, φ (p1V R (yP R) * eH0 R D H p) * y (relM 2 p) +
          -∑ i : R0Idx, φ (pVal R (predH1 R D H) .p1r i.1) * y (relT 1 i)) := by
  have h : ∀ q, (predRelTotal R D H).δ (relP0 1) q = predRelVal R D H 1 q.1.1 (.inl ()) q.1.2 := fun q ↦ by
    rw [predRelTotal_δ]
    rw [show cmpFullDelta R D (relP0 1).1.2 q.1.2 = 0 from rfl, smul_zero, ite_self, zero_add]; rfl
  unfold predRelRow
  simp_rw [h]
  rw [sum_predRelIdx, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_two]
  have z : ∀ e : E, φ (0 : (vAlg R).A) * e = 0 := fun e ↦ by rw [map_zero, zero_mul]
  have z1 : ∀ p, predRelVal R D H 1 (relM 0 p).1.1 (.inl ()) (relM 0 p).1.2 = 0 := fun _ ↦ rfl
  have z3 : ∀ p, predRelVal R D H 1 (relT 0 p).1.1 (.inl ()) (relT 0 p).1.2 = 0 := fun _ ↦ rfl
  have e3 : ∀ p, predRelVal R D H 1 (relT 1 p).1.1 (.inl ()) (relT 1 p).1.2 =
    -pVal R (predH1 R D H) .p1r p.1 := fun _ ↦ rfl
  have z4 : predRelVal R D H 1 (relP0 0).1.1 (.inl ()) (relP0 0).1.2 = 0 := rfl
  have z5 : predRelVal R D H 1 (relP0 1).1.1 (.inl ()) (relP0 1).1.2 = 0 := rfl
  have e1 : predRelVal R D H 1 relP1.1.1 (.inl ()) relP1.1.2 = -p1V R (xP R) := rfl
  simp only [z1, z3, z4, z5, e1, e3, z, Finset.sum_const_zero, add_zero, zero_add, map_neg, neg_mul,
    Finset.sum_neg_distrib]
  rfl

lemma predRelRow_P1 :
    predRelRow R D H φ y relP1 = ∑ i : R0Idx, φ (pVal R (predH1 R D H) .p1x i.1) * y (relT 0 i) := by
  have h : ∀ q, (predRelTotal R D H).δ relP1 q = predRelVal R D H 2 q.1.1 (.inr (.inl ())) q.1.2 := fun q ↦ by
    rw [predRelTotal_δ]
    rw [show cmpFullDelta R D relP1.1.2 q.1.2 = 0 from rfl, smul_zero, ite_self, zero_add]
  unfold predRelRow
  simp_rw [h]
  rw [sum_predRelIdx, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_two]
  have z : ∀ e : E, φ (0 : (vAlg R).A) * e = 0 := fun e ↦ by rw [map_zero, zero_mul]
  have z0 : ∀ p, predRelVal R D H 2 (relM 0 p).1.1 (.inr (.inl ())) (relM 0 p).1.2 = 0 := fun _ ↦ rfl
  have z1 : ∀ p, predRelVal R D H 2 (relM 1 p).1.1 (.inr (.inl ())) (relM 1 p).1.2 = 0 := fun _ ↦ rfl
  have z2 : ∀ p, predRelVal R D H 2 (relM 2 p).1.1 (.inr (.inl ())) (relM 2 p).1.2 = 0 := fun _ ↦ rfl
  have z3 : ∀ p, predRelVal R D H 2 (relT 1 p).1.1 (.inr (.inl ())) (relT 1 p).1.2 = 0 := fun _ ↦ rfl
  have z4 : predRelVal R D H 2 (relP0 0).1.1 (.inr (.inl ())) (relP0 0).1.2 = 0 := rfl
  have z5 : predRelVal R D H 2 (relP0 1).1.1 (.inr (.inl ())) (relP0 1).1.2 = 0 := rfl
  have e1 : predRelVal R D H 2 relP1.1.1 (.inr (.inl ())) relP1.1.2 = 0 := rfl
  simp only [z0, z1, z2, z3, z4, z5, e1, z, Finset.sum_const_zero, add_zero, zero_add]
  rfl

lemma predRelRow_T (a : Fin 2) (i : R0Idx) :
    predRelRow R D H φ y (relT a i) = ∑ l : R0Idx, φ (p1PredDelta R D i.1 l.1) * y (relT a l) := by
  have h : ∀ q, (predRelTotal R D H).δ (relT a i) q =
      if slotTop a = q.1.1 then cmpFullDelta R D (.inr (.inr (.inr i))) q.1.2 else 0 := fun q ↦ by
    rw [predRelTotal_δ]
    rw [show predRelVal R D H (relT a i).1.1 q.1.1 (relT a i).1.2 q.1.2 = 0 from by
        fin_cases a <;> rfl, add_zero,
      show ((relSlotDeg (relT a i).1.1).negOnePow : ℤ) = 1 from by fin_cases a <;> rfl, one_zsmul]
  unfold predRelRow
  simp_rw [h]
  rw [sum_predRelIdx]
  have z0 : ∀ p, cmpFullDelta R D (.inr (.inr (.inr i))) (.inr (.inr (.inl p))) = 0 := fun _ ↦ rfl
  have z4 : cmpFullDelta R D (.inr (.inr (.inr i))) (.inl ()) = 0 := rfl
  have z5 : cmpFullDelta R D (.inr (.inr (.inr i))) (.inr (.inl ())) = 0 := rfl
  simp only [z0, z4, z5, ite_self, map_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun q _ ↦ by
    rw [ite_eq_right (fun e ↦ hb (Fin.ext (by
      have := congrArg Fin.val e; dsimp only at this; omega))), map_zero, zero_mul]) (by simp)]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [ite_eq_left rfl]; rfl

/-- The Kronecker part of the rows at `R̃(-1)₀`. -/
def relKron (a : Fin 3) (p : PredRm1Idx) : E :=
  match a.1, p with
  | 0, .r0y r => y (relT 0 r)
  | 1, .r0x r => y (relT 0 r)
  | 1, .r0y r => -y (relT 1 r)
  | 2, .r0x r => y (relT 1 r)
  | _, _ => 0

lemma predRelRow_M (hy : ∀ a i, φ (eV R i.1.base) * y (relT a i) = y (relT a i))
    (a : Fin 3) (p : PredRm1Idx) :
    predRelRow R D H φ y (relM a p) =
      -∑ q : PredRm1Idx, φ (predRm1Delta R D p q) * y (relM a q) + relKron y a p := by
  have h : ∀ q, (predRelTotal R D H).δ (relM a p) q =
      (if slotMid a = q.1.1 then -cmpFullDelta R D (.inr (.inr (.inl p))) q.1.2 else 0) +
        predRelVal R D H (slotMid a) q.1.1 (.inr (.inr (.inl p))) q.1.2 := fun q ↦ by
    rw [predRelTotal_δ,
      show ((relSlotDeg (relM a p).1.1).negOnePow : ℤ) = -1 from by fin_cases a <;> rfl, neg_one_zsmul]
  have hite : ∀ (c : Fin 2) (i : R0Idx),
      ∑ l : R0Idx, φ (if i = l then eV R i.1.base else 0) * y (relT c l) = y (relT c i) := fun c i ↦ by
    rw [Finset.sum_eq_single i (fun l _ hl ↦ by rw [ite_eq_right hl.symm, map_zero, zero_mul]) (by simp),
      ite_eq_left rfl, hy]
  unfold predRelRow
  simp_rw [h, map_add, add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [sum_predRelIdx]
    have z0 : cmpFullDelta R D (.inr (.inr (.inl p))) (.inl ()) = 0 := rfl
    have z1 : cmpFullDelta R D (.inr (.inr (.inl p))) (.inr (.inl ())) = 0 := rfl
    have z2 : ∀ l, cmpFullDelta R D (.inr (.inr (.inl p))) (.inr (.inr (.inr l))) = 0 := fun _ ↦ rfl
    simp only [z0, z1, z2, neg_zero, ite_self, map_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun q _ ↦ by
      rw [ite_eq_right (fun e ↦ hb (Fin.ext (by
        have := congrArg Fin.val e; dsimp only at this; omega))), map_zero, zero_mul]) (by simp),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [ite_eq_left rfl, map_neg, neg_mul]; rfl
  · rw [sum_predRelIdx, Fin.sum_univ_two (f := fun b : Fin 2 ↦ ∑ i : R0Idx, _)]
    have z0 : ∀ b, predRelVal R D H (slotMid a) (relP0 b).1.1 (.inr (.inr (.inl p))) (relP0 b).1.2 = 0 :=
      fun b ↦ by fin_cases a <;> fin_cases b <;> rfl
    have z1 : predRelVal R D H (slotMid a) relP1.1.1 (.inr (.inr (.inl p))) relP1.1.2 = 0 := by
      fin_cases a <;> rfl
    have z2 : ∀ b l, predRelVal R D H (slotMid a) (relM b l).1.1 (.inr (.inr (.inl p))) (relM b l).1.2 = 0 :=
      fun b l ↦ by fin_cases a <;> fin_cases b <;> cases p <;> rfl
    simp only [z0, z1, z2, map_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have zs : ∀ c : Fin 2, ∑ l : R0Idx, φ (0 : (vAlg R).A) * y (relT c l) = 0 := fun c ↦
      Finset.sum_eq_zero fun l _ ↦ by rw [map_zero, zero_mul]
    have hn : ∀ (c : Fin 2) (i : R0Idx),
        ∑ l : R0Idx, φ (-if i = l then eV R i.1.base else 0) * y (relT c l) = -y (relT c i) := fun c i ↦ by
      rw [← hite c i, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [map_neg, neg_mul]
    fin_cases a <;> rcases p with r | r | j
    · exact (congrArg₂ (· + ·) (zs 0) (zs 1)).trans (add_zero _)
    · exact (congrArg₂ (· + ·) (hite 0 r) (zs 1)).trans (add_zero _)
    · exact (congrArg₂ (· + ·) (zs 0) (zs 1)).trans (add_zero _)
    · exact (congrArg₂ (· + ·) (hite 0 r) (zs 1)).trans (add_zero _)
    · exact (congrArg₂ (· + ·) (zs 0) (hn 1 r)).trans (zero_add _)
    · exact (congrArg₂ (· + ·) (zs 0) (zs 1)).trans (add_zero _)
    · exact (congrArg₂ (· + ·) (zs 0) (hite 1 r)).trans (zero_add _)
    · exact (congrArg₂ (· + ·) (zs 0) (zs 1)).trans (add_zero _)
    · exact (congrArg₂ (· + ·) (zs 0) (zs 1)).trans (add_zero _)

end Rows

end IntegralARC.ProjectiveLine
