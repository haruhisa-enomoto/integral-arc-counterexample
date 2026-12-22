/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredNuDbl
public import IntegralARC.ProjectiveLine.PredNuGamma

/-! # The predecessor of `ν` at `∞`

The last coefficient of the predecessor `ν̃` is homotopic to `c̃₃ · D + b̃₂ · D₂`, with the same
endomorphism `D` of `E` as for `ν` (`exists_predNuTildeInf`). The homotopy is the comparison homotopy
`γ : X ν̃ ≃ j^* ν` of `PredNuGamma` corrected by the factorization of `(ν₁, ν₂)` at the double
point over `∞`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

variable (R : Type) [CommRing R] (D : PredData R)

/-- Differential of a column on `R̃(-1)₀`. -/
def rm1D (x : PredRm1Idx → (vAlg R).A) (p : PredRm1Idx) : (vAlg R).A :=
  (∑ q : PredRm1Idx, predRm1Delta R D p q * x q) + ((p.deg).negOnePow : ℤ) • (vAlg R).d (x p)

private lemma np_0 : ((0 : ℤ).negOnePow : ℤ) = 1 := rfl
private lemma np_m1 : ((-1 : ℤ).negOnePow : ℤ) = -1 := rfl

private lemma rm1D_add (x y : PredRm1Idx → (vAlg R).A) (p : PredRm1Idx) :
    rm1D R D (fun q ↦ x q + y q) p = rm1D R D x p + rm1D R D y p := by
  simp only [rm1D, mul_add, Finset.sum_add_distrib, vd_add, smul_add]; abel

private lemma rm1D_sub (x y : PredRm1Idx → (vAlg R).A) (p : PredRm1Idx) :
    rm1D R D (fun q ↦ x q - y q) p = rm1D R D x p - rm1D R D y p := by
  simp only [rm1D, mul_sub, Finset.sum_sub_distrib, vd_sub, smul_sub]; abel

private lemma rm1D_mul {l : Fin 8} {m : ℤ} {x : PredRm1Idx → (vAlg R).A}
    (hx : ∀ p, VSpec R p.base l (m - p.deg) (x p)) (c : (vAlg R).A) (p : PredRm1Idx) :
    rm1D R D (fun q ↦ x q * c) p =
      rm1D R D x p * c + (m.negOnePow : ℤ) • (x p * (vAlg R).d c) := by
  have hs : ((p.deg).negOnePow : ℤ) * ((m - p.deg).negOnePow : ℤ) = (m.negOnePow : ℤ) := by
    rw [← Units.val_mul, ← Int.negOnePow_add]; congr 2; ring
  simp only [rm1D, ← mul_assoc, ← Finset.sum_mul, add_mul]
  rw [DGA.leibniz_left (vAlg R) (hx p).mem, smul_add, smul_smul, hs, smul_mul_assoc, add_assoc]

private lemma rm1D_row (p : PredRm1Idx) (b : Fin 17) (h3 : 3 ≤ b.1) (h15 : b.1 ≤ 15) :
    rm1D R D (fun q ↦ predJ0Row R D q b) p =
      predJ0Cocycle R D p b - (predJ0 R D p * p1V R (tri2_1In0 R b.1) +
        predJY R D p * p1V R (tri2_1In1 R b.1) + predJX R D p * p1V R (tri2_1In2 R b.1)) := by
  have h := drinRowContract_eq (T := predRm1Data R D) (k := .inl 8) (q := 0)
    (predJ0Cocycle_spec R D) (predJ0Cocycle_d R D) p b
  rw [np_0, one_zsmul] at h
  have hs : ∑ c : Fin 17, predJ0Row R D p c * p1V R (tri2_1Del (withPin := true) R c b) =
      predJ0 R D p * p1V R (tri2_1In0 R b.1) +
        predJY R D p * p1V R (tri2_1In1 R b.1) + predJX R D p * p1V R (tri2_1In2 R b.1) := by
    have hz : ∀ c : Fin 14, predJ0Row R D p c.succ.succ.succ *
        p1V R (tri2_1Del (withPin := true) R c.succ.succ.succ b) = 0 := fun c ↦ by
      rw [show tri2_1Del (withPin := true) R c.succ.succ.succ b = 0 by
        unfold tri2_1Del
        simp only [Fin.val_succ, show c.1 + 1 + 1 + 1 ≠ 0 by omega, show c.1 + 1 + 1 + 1 ≠ 1 by omega,
          show c.1 + 1 + 1 + 1 ≠ 2 by omega, show b.1 ≠ 16 by omega, false_and, and_false,
          ↓reduceIte], p1V_zero, mul_zero]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Finset.sum_eq_zero (fun c _ ↦ hz c), add_zero, ← add_assoc]
    have h0 : tri2_1Del (withPin := true) R 0 b = tri2_1In0 R b.1 := by
      unfold tri2_1Del
      simp only [Fin.isValue, Fin.val_zero, show b.1 ≠ 1 by omega, show b.1 ≠ 2 by omega, show b.1 ≠ 16 by omega,
        h3, h15, and_self, and_false, ↓reduceIte, zero_ne_one, OfNat.zero_ne_ofNat, false_and]
    have h1 : tri2_1Del (withPin := true) R 1 b = tri2_1In1 R b.1 := by
      unfold tri2_1Del
      simp only [Fin.isValue, Fin.val_one, show b.1 ≠ 16 by omega, h3, h15, and_self, and_false,
        ↓reduceIte, one_ne_zero, OfNat.one_ne_ofNat, false_and]
    have h2 : tri2_1Del (withPin := true) R 2 b = tri2_1In2 R b.1 := by
      unfold tri2_1Del
      simp only [Fin.isValue, show ((2 : Fin 17) : ℕ) = 2 from rfl, show b.1 ≠ 16 by omega, h3, h15, and_self, and_false,
        ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, false_and]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (fun z ↦ _ * p1V R z) h0)
      (congrArg (fun z ↦ _ * p1V R z) h1)) (congrArg (fun z ↦ _ * p1V R z) h2)
  rw [← hs]
  exact eq_sub_of_add_eq' h.symm

variable (H : PredHData R D) (N : PredNuRel3Data R D H) {U : PredNuInfData R}

/-- Correction of the comparison homotopy at the double point. -/
private def dblW (V : PredNuDblData R U) (p : PredRm1Idx) : (vAlg R).A :=
  predJ0Row R D p 14 * U.dInf + predJ0Row R D p 10 * V.D2 + predJ0Row R D p 15 * V.D1 +
    predJ0 R D p * V.LR + predJY R D p * U.lam3 + predJX R D p * V.L1

private lemma row_spec (b : Fin 17) (h3 : 3 ≤ b.1) (h15 : b.1 ≤ 15) (p : PredRm1Idx) :
    VSpec R p.base 4 (-2 - p.deg) (predJ0Row R D p b) := by
  have hs := predJ0Row_spec R D p b
  have hv : p1VV R (.inl 8) b = 4 := by
    change (if b.1 = 0 then 2 else if b.1 = 1 ∨ b.1 = 2 then 3 else if b.1 = 16 then 7 else 4) = 4
    simp [show b.1 ≠ 0 by omega, show b.1 ≠ 1 by omega, show b.1 ≠ 2 by omega, show b.1 ≠ 16 by omega]
  have hd : 0 - 1 + p1VDeg R (.inl 8) b - p.deg = -2 - p.deg := by
    change 0 - 1 + (if b.1 = 0 then 1 else if b.1 = 1 ∨ b.1 = 2 then 0 else if b.1 = 16 then -2 else -1) - p.deg = _
    simp [show b.1 ≠ 0 by omega, show b.1 ≠ 1 by omega, show b.1 ≠ 2 by omega, show b.1 ≠ 16 by omega]
  exact hv ▸ hs.cast_deg hd

private lemma dblW_spec (V : PredNuDblData R U) (p : PredRm1Idx) :
    VSpec R p.base 4 (-2 - p.deg) (dblW R D V p) :=
  (((((((row_spec R D 14 (by decide) (by decide) p).mul U.dInf_spec).cast_deg (by omega)).add
    (((row_spec R D 10 (by decide) (by decide) p).mul V.D2_spec).cast_deg (by omega))).add
    (((row_spec R D 15 (by decide) (by decide) p).mul V.D1_spec).cast_deg (by omega))).add
    (((predJ0_spec R D p).mul V.LR_spec).cast_deg (by omega))).add
    (((predJY_spec R D p).mul U.lam3_spec).cast_deg (by omega))).add
    (((predJX_spec R D p).mul V.L1_spec).cast_deg (by omega))

private def rowX : PredRm1Idx → (vAlg R).A
  | .r0x i => predJ1 R i
  | _ => 0

private def rowY : PredRm1Idx → (vAlg R).A
  | .r0y i => predJ1 R i
  | _ => 0

private lemma rm1D_predJX (p : PredRm1Idx) :
    rm1D R D (predJX R D) p = -rowX R p + predJ0 R D p * p1V R (xR R) := by
  refine (predJX_d R D p).trans (congrArg (· + _) ?_)
  cases p with
  | r0x i => rfl
  | r0y i => exact neg_zero.symm
  | r0r j => exact neg_zero.symm

private lemma rm1D_predJY (p : PredRm1Idx) :
    rm1D R D (predJY R D) p = rowY R p - predJ0 R D p * p1V R (yR R) := by
  refine (predJY_d R D p).trans (congrArg (· - _) ?_)
  cases p <;> rfl

private lemma rm1D_dblW (V : PredNuDblData R U) (p : PredRm1Idx) :
    rm1D R D (dblW R D V) p =
      predJ0Cocycle R D p 14 * U.dInf + predJ0Cocycle R D p 10 * V.D2 +
        predJ0Cocycle R D p 15 * V.D1 + cmpG0 R D 2 p +
        rowY R p * U.lam3 - rowX R p * V.L1 := by
  have h14 := rm1D_row R D p 14 (by decide) (by decide)
  have h10 := rm1D_row R D p 10 (by decide) (by decide)
  have h15 := rm1D_row R D p 15 (by decide) (by decide)
  rw [show tri2_1In1 (withPin := true) R (14 : Fin 17).1 = ac R 3 from rfl,
    show tri2_1In2 (withPin := true) R (14 : Fin 17).1 = ac R 2 from rfl] at h14
  rw [show tri2_1In2 (withPin := true) R (10 : Fin 17).1 = ab R 2 from rfl] at h10
  rw [show tri2_1In2 (withPin := true) R (15 : Fin 17).1 = ac R 3 from rfl] at h15
  have e14 : p1V R (tri2_1In0 R (14 : Fin 17).1) = -p1V R (acR R 3) := p1V_neg R _
  have e10 : p1V R (tri2_1In0 R (10 : Fin 17).1) = -p1V R (abR R 3) := p1V_neg R _
  have e15 : p1V R (tri2_1In0 R (15 : Fin 17).1) = -p1V R (acR R 4) := p1V_neg R _
  have e10' : p1V R (tri2_1In1 R (10 : Fin 17).1) = 0 := p1V_zero R
  have e15' : p1V R (tri2_1In1 R (15 : Fin 17).1) = 0 := p1V_zero R
  have hm2 := fun b h3 h15 ↦ rm1D_mul R D (m := -2) (row_spec R D b h3 h15)
  have h0 : rm1D R D (predJ0 R D) p = 0 := predJ0_d R D p
  have hJ0 := rm1D_mul R D (m := 0) (l := 2) (x := predJ0 R D)
    (fun q ↦ (predJ0_spec R D q).cast_deg (by omega)) V.LR p
  have hJY := rm1D_mul R D (m := -1) (l := 3) (x := predJY R D)
    (fun q ↦ predJY_spec R D q) U.lam3 p
  have hJX := rm1D_mul R D (m := -1) (l := 3) (x := predJX R D)
    (fun q ↦ predJX_spec R D q) V.L1 p
  change rm1D R D (fun q ↦ predJ0Row R D q 14 * U.dInf + predJ0Row R D q 10 * V.D2 +
    predJ0Row R D q 15 * V.D1 + predJ0 R D q * V.LR + predJY R D q * U.lam3 +
    predJX R D q * V.L1) p = _
  rw [rm1D_add, rm1D_add, rm1D_add, rm1D_add, rm1D_add, hm2 14 (by decide) (by decide),
    hm2 10 (by decide) (by decide), hm2 15 (by decide) (by decide), hJ0, hJY, hJX, h0, rm1D_predJY, rm1D_predJX,
    U.d_dInf, V.d_D1, V.d_D2, V.d_LR, U.d_lam3, V.d_L1]
  rw [e14] at h14
  rw [e10, e10'] at h10
  rw [e15, e15'] at h15
  rw [h14, h10, h15,
    show cmpG0 R D 2 p = predJ0 R D p * p1V R (avR R 2) - predJX R D p * p1V R (av R 1) -
      predJY R D p * p1V R (av R 2) from rfl]
  simp only [np_0, np_m1, one_zsmul, neg_one_zsmul, mul_zero, smul_zero, add_zero, zero_mul, zero_add, mul_neg, neg_mul,
    add_mul, sub_mul, mul_add, mul_sub, mul_assoc, sub_eq_add_neg, neg_add, neg_neg]
  abel

set_option maxHeartbeats 800000 in
/-- `ν̃₂ ≃ c̃₃ · D + b̃₂ · D₂`, together with the homotopy for `X ν̃₂`. -/
theorem exists_predNuTildeInf (V : PredNuDblData R U) (G : PredGammaData R D H N U) :
    ∃ (l3 : R1Idx → (vAlg R).A) (l2 : R0Idx → (vAlg R).A),
      (∀ j, VSpec R j.1.base 4 (-1 - j.1.deg) (l3 j)) ∧
      (∀ r, VSpec R r.1.base 4 (-2 - r.1.deg) (l2 r)) ∧
      (∀ j, (∑ l : R1Idx, p1PredDelta R D j.1 l.1 * l3 l) +
          ((j.1.deg).negOnePow : ℤ) • (vAlg R).d (l3 j) =
        pVal R (N.nu 2) j.1 .e - (if j.1 = .r1c 3 then U.dInf else 0) -
          (if j.1 = .r1b 2 then V.D2 else 0)) ∧
      (∀ r, (∑ l : R0Idx, p1PredDelta R D r.1 l.1 * l2 l) +
          ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (l2 r) =
        pVal R (N.nuR 3) r.1 .e - ∑ j : R1Idx, pVal R (predXR R D) r.1 j.1 * l3 j) := by
  let L : PredRm1Idx → (vAlg R).A := fun p ↦ G.g0 2 p - dblW R D V p
  have hL : ∀ p, rm1D R D L p = -(cmpF0 R D H N 2 p - cmpG0 R D 2 p) + cmpKron R G.g1 2 p -
      rm1D R D (dblW R D V) p := fun p ↦
    (rm1D_sub R D (G.g0 2) (dblW R D V) p).trans (congrArg (· - _) (G.d_g0 2 p))
  have hLs : ∀ p, VSpec R p.base 4 (-2 - p.deg) (L p) := fun p ↦
    (G.g0_spec 2 p).sub (dblW_spec R D V p)
  refine ⟨fun j ↦ L (.r0r j), fun r ↦ -L (.r0y r), fun j ↦ (hLs (.r0r j)).cast_deg ?_,
    fun r ↦ (hLs (.r0y r)).neg, fun j ↦ ?_, fun r ↦ ?_⟩
  · change -2 - (j.1.deg - 1) = _; ring
  · have h := hL (.r0r j)
    rw [rm1D_dblW] at h
    have hl : rm1D R D L (.r0r j) = -((∑ l : R1Idx, p1PredDelta R D j.1 l.1 * L (.r0r l)) +
        ((j.1.deg).negOnePow : ℤ) • (vAlg R).d (L (.r0r j))) := by
      unfold rm1D
      rw [sum_predRm1Idx]
      have hs : (((PredRm1Idx.r0r j).deg).negOnePow : ℤ) = -((j.1.deg).negOnePow : ℤ) := by
        change ((j.1.deg - 1).negOnePow : ℤ) = _
        rw [Int.negOnePow_sub, Int.negOnePow_one]; simp
      rw [hs]
      simp only [predRm1Delta, zero_mul, Finset.sum_const_zero, zero_add, neg_mul,
        Finset.sum_neg_distrib, neg_smul]
      abel
    have hc14 : predJ0Cocycle R D (.r0r j) 14 = if j.1 = .r1c 3 then -eV R 4 else 0 := rfl
    have hc10 : predJ0Cocycle R D (.r0r j) 10 = if j.1 = .r1b 2 then -eV R 4 else 0 := rfl
    have hc15 : predJ0Cocycle R D (.r0r j) 15 = 0 := rfl
    rw [hl, hc14, hc10, hc15, show cmpF0 R D H N 2 (.r0r j) = pVal R (N.nu 2) j.1 .e from rfl,
      show cmpKron R G.g1 2 (.r0r j) = 0 from rfl, show rowY R (.r0r j) = 0 from rfl,
      show rowX R (.r0r j) = 0 from rfl] at h
    have h' := congrArg Neg.neg h
    rw [neg_neg] at h'
    rw [h']
    have hD : (if j.1 = .r1c 3 then -eV R 4 else 0) * U.dInf =
        -(if j.1 = .r1c 3 then U.dInf else 0) := by
      split_ifs
      · rw [neg_mul, U.dInf_spec.left]
      · rw [zero_mul, neg_zero]
    have hD2 : (if j.1 = .r1b 2 then -eV R 4 else 0) * V.D2 =
        -(if j.1 = .r1b 2 then V.D2 else 0) := by
      split_ifs
      · rw [neg_mul, V.D2_spec.left]
      · rw [zero_mul, neg_zero]
    rw [hD, hD2]
    simp only [zero_mul]
    abel
  · have h := hL (.r0y r)
    rw [rm1D_dblW] at h
    have hl : rm1D R D L (.r0y r) = (∑ l : R0Idx, p1PredDelta R D r.1 l.1 * L (.r0y l)) -
        (∑ j : R1Idx, pVal R (predXR R D) r.1 j.1 * L (.r0r j)) +
        ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (L (.r0y r)) := by
      unfold rm1D
      rw [sum_predRm1Idx]
      simp only [predRm1Delta, zero_mul, Finset.sum_const_zero, zero_add, neg_mul,
        Finset.sum_neg_distrib]
      rw [← sub_eq_add_neg]
    have hc14 : predJ0Cocycle R D (.r0y r) 14 = -predJ1Row R r 10 := rfl
    have hc10 : predJ0Cocycle R D (.r0y r) 10 = 0 := rfl
    have hc15 : predJ0Cocycle R D (.r0y r) 15 = 0 := rfl
    have hk : cmpKron R G.g1 2 (.r0y r) = -(pVal R (N.nuR 3) r.1 .e + predJ1Row R r 10 * U.dInf -
        predJ1 R r * U.lam3) := congrArg Neg.neg (G.g1_two r)
    rw [hl, hc14, hc10, hc15, hk, show cmpF0 R D H N 2 (.r0y r) = 0 from rfl] at h
    change _ = -(0 - _) + _ - (_ + _ + _ + _ + predJ1 R r * U.lam3 - 0 * V.L1) at h
    have h' := congrArg Neg.neg h
    have hs : (∑ l : R0Idx, p1PredDelta R D r.1 l.1 * -L (.r0y l)) +
        ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (-L (.r0y r)) =
        -((∑ l : R0Idx, p1PredDelta R D r.1 l.1 * L (.r0y l)) -
        (∑ j : R1Idx, pVal R (predXR R D) r.1 j.1 * L (.r0r j)) +
        ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (L (.r0y r))) -
        ∑ j : R1Idx, pVal R (predXR R D) r.1 j.1 * L (.r0r j) := by
      simp only [mul_neg, Finset.sum_neg_distrib, vd_neg, smul_neg]; abel
    rw [hs, h']
    simp only [neg_mul, zero_mul]
    abel

end IntegralARC.ProjectiveLine
