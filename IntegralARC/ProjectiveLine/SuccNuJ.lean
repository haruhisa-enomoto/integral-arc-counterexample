/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccTri
public import IntegralARC.ProjectiveLine.SuccIota

/-! # Twisted-down complexes at `∞` and `R(-1)` for the successor `ν'` comparison

1. `tri1Inf` (`5` vertices: `P|_∞ → R|_∞ → E`) and `isAcyclic_tri1Inf` over `p1LocU R withPin`,
   obtained from `p1TestTri1_0` and `p1TestTri1_1` via a single Gaussian elimination and a 3-pair
   quotient.
2. `kInf` (`4` vertices: `R|_∞ --(b₂, c₃)--> E ⊕ E`) and `isAcyclic_kInf` over `p1LocU R withPin`,
   obtained from `p1TestP1Inf` and `tri1Inf` with zero Gaussian eliminations.
3. `rm1C0` (`6` vertices: `P(-1)_0 → R(-1)_0 → E²`) and `isAcyclic_rm1C0` over `p1LocU R withPin`,
   obtained from `p1TestTri1_0` and `tri1Inf` via a single Gaussian elimination and a 1-pair quotient.
4. Explicit scalar definitions and differential equations for the factorization map
   `j = (rm1J1, rm1J0, rm1JX, rm1JY) : R(-1) → R'`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

section Tri1Inf

variable (R : Type) [CommRing R] {withPin : Bool}

/-- Helper `subBy`/`quotBy` wrapper for a predicate `P : Fin s → Bool`. -/
private def equivTrue {α : Type} (P : α → Bool) : { i : α // P i = true } ≃ { i : α // P i } :=
  Equiv.refl _

/-- The 5-vertex complex `P|_∞ → R|_∞ → E` (`![0, 1, 2, 3, 4]`, degs `![1, 0, 0, -1, -2]`). -/
def tri1InfMat (j i : Fin 5) : pathAlgebra R (P1V withPin) :=
  match j.1, i.1 with
  | 0, 1 => -(xP R)
  | 0, 2 => -(yP R * ah1 R)
  | 0, 3 => ah0 R
  | 0, 4 => tri1Gamma R 3
  | 1, 3 => ah1 R * yR R
  | 1, 4 => -(tri1Beta R 3)
  | 2, 3 => -(xR R)
  | 2, 4 => acR R 4
  | 3, 4 => ac R 3
  | _, _ => 0

def tri1Inf (withPin : Bool) : Data (p1Alg R withPin) (Fin 5) :=
  mkP1Col 5 ![0, 1, 2, 3, 4] ![1, 0, 0, -1, -2] (tri1InfMat R)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact HasSpec.zero R
        | exact (c0_xP R).spec.neg
        | exact ((c0_yP R).mul (c0_h1 R)).spec.neg
        | exact HasSpec.ofLabel R .h0 rfl
        | exact hs_tri1Gamma R 3
        | exact ((c0_h1 R).mul (c0_yR R)).spec
        | exact (hs_tri1Beta R 3).neg
        | exact (c0_xR R).spec.neg
        | exact HasSpec.ofLabel R (.cR 4) rfl
        | exact (c0_ac R 3).spec)
    (fun j l ↦ by
      have h0 : dP1 (withPin := withPin) R 0 = 0 := map_zero _
      fin_cases j <;> fin_cases l <;>
        (simp only [Fin.sum_univ_five, tri1InfMat, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          Fin.val_ofNat, Nat.reduceMod, Fin.val_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, zero_mul, mul_zero, zero_add, add_zero, h0, map_neg,
          (c0_xP R).closed, ((c0_yP R).mul (c0_h1 R)).closed, ((c0_h1 R).mul (c0_yR R)).closed,
          (c0_xR R).closed, (c0_ac R 3).closed, dP1_pA, p1LabelBoundary, dP1_tri1Gamma,
          dP1_tri1Beta, tri1Alpha, neg_zero, smul_zero, mul_neg, neg_mul, neg_neg,
          Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg, Units.val_one, Units.val_neg,
          one_smul, neg_one_zsmul, mul_assoc]; try (simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg, Units.val_one, Units.val_neg,
            mul_assoc] <;> abel)))

/-- Auxiliary 7-vertex complex linking `tri1Inf` with `p1TestTri1_0` and `p1TestTri1_1`.
Vertices: `0 = a0(1,1), 1 = a1(2,0), 2 = b0(0,1), 3 = b1(1,0), 4 = b2(1,0), 5 = b3(3,-1), 6 = b7(4,-2)`. -/
private def tri1C7Mat (j i : Fin 7) : pathAlgebra R (P1V withPin) :=
  match j.1, i.1 with
  | 0, 1 => ah1 R
  | 0, 3 => eP1 R 1
  | 1, 5 => -(xR R)
  | 1, 6 => acR R 4
  | 2, 3 => yP R
  | 2, 4 => -(xP R)
  | 2, 5 => ah0 R
  | 2, 6 => tri1Gamma R 3
  | 3, 5 => ah1 R * xR R
  | 3, 6 => -(tri1Alpha R 3)
  | 4, 5 => ah1 R * yR R
  | 4, 6 => -(tri1Beta R 3)
  | 5, 6 => ac R 3
  | _, _ => 0

set_option maxHeartbeats 400000 in
private def tri1C7 (withPin : Bool) : Data (p1Alg R withPin) (Fin 7) :=
  mkP1Col 7 ![1, 2, 0, 1, 1, 3, 4] ![1, 0, 1, 0, 0, -1, -2] (tri1C7Mat R)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact HasSpec.zero R
        | exact (c0_h1 R).spec
        | exact hs_eP1 R 1
        | exact (c0_xR R).spec.neg
        | exact HasSpec.ofLabel R (.cR 4) rfl
        | exact (c0_yP R).spec
        | exact (c0_xP R).spec.neg
        | exact HasSpec.ofLabel R .h0 rfl
        | exact hs_tri1Gamma R 3
        | exact ((c0_h1 R).mul (c0_xR R)).spec
        | exact (hs_tri1Alpha R 3).neg
        | exact ((c0_h1 R).mul (c0_yR R)).spec
        | exact (hs_tri1Beta R 3).neg
        | exact (c0_ac R 3).spec)
    (fun j l ↦ by
      have h0 : dP1 (withPin := withPin) R 0 = 0 := map_zero _
      have he1_ax : eP1 (withPin := withPin) R 1 * (ah1 R * xR R) = ah1 R * xR R :=
        eP1_mul_left R ((c0_h1 R).mul (c0_xR R)).spec 1
      have he1_t3 : eP1 (withPin := withPin) R 1 * tri1Alpha R 3 = tri1Alpha R 3 :=
        eP1_mul_left R (hs_tri1Alpha R 3) 1
      have hd_hc4 : dP1 (withPin := withPin) R (ah1 R * acR R 4) = ah1 R * (xR R * ac R 3) := by
        rw [dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_pA]; rfl
      fin_cases j <;> fin_cases l <;>
        (simp only [Fin.sum_univ_seven, tri1C7Mat, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          Fin.val_ofNat, Nat.reduceMod, Fin.val_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, zero_mul, mul_zero, zero_add, add_zero, h0, map_neg,
          (c0_h1 R).closed, eP1_d, (c0_xR R).closed, (c0_yP R).closed, (c0_xP R).closed,
          ((c0_h1 R).mul (c0_xR R)).closed, ((c0_h1 R).mul (c0_yR R)).closed, (c0_ac R 3).closed,
          dP1_pA, p1LabelBoundary, dP1_tri1Gamma, dP1_tri1Alpha, dP1_tri1Beta, tri1Alpha, hd_hc4,
          mul_neg, neg_mul, neg_neg, neg_zero, smul_zero, he1_ax,
          show eP1 (withPin := withPin) R 1 * (ah1 R * acR R 4) = ah1 R * acR R 4 from he1_t3,
          Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg, Units.val_one, Units.val_neg,
          one_smul, neg_one_zsmul, mul_assoc]; try (simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg, Units.val_one, Units.val_neg,
            he1_ax, show eP1 (withPin := withPin) R 1 * (ah1 R * acR R 4) = ah1 R * acR R 4 from he1_t3,
            mul_assoc] <;> abel)))

/-- Generic upper-triangular sum `T₀ ⊕ T₁` with a cross-differential `δ₁₂ : ι₀ → ι₁ → A.A`. -/
private def mkUpperSum {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}
    {ι₀ ι₁ : Type} [Fintype ι₀] [Fintype ι₁]
    (T₀ : Data A ι₀) (T₁ : Data A ι₁) (δ₁₂ : ι₀ → ι₁ → A.A)
    (hmem : ∀ j i, δ₁₂ j i ∈ A.grading (T₁.deg i - T₀.deg j + 1))
    (hl : ∀ j i, T₀.f j * δ₁₂ j i = δ₁₂ j i)
    (hr : ∀ j i, δ₁₂ j i * T₁.f i = δ₁₂ j i)
    (hmc : ∀ j l, (∑ i, T₀.δ j i * δ₁₂ i l + ∑ i, δ₁₂ j i * T₁.δ i l) +
      ((T₀.deg j).negOnePow : ℤ) • A.d (δ₁₂ j l) = 0) : Data A (ι₀ ⊕ ι₁) where
  deg | .inl j => T₀.deg j | .inr j => T₁.deg j
  f | .inl j => T₀.f j | .inr j => T₁.f j
  f_mem | .inl j => T₀.f_mem j | .inr j => T₁.f_mem j
  f_idem | .inl j => T₀.f_idem j | .inr j => T₁.f_idem j
  f_d | .inl j => T₀.f_d j | .inr j => T₁.f_d j
  δ | .inl j, .inl i => T₀.δ j i | .inl j, .inr i => δ₁₂ j i | .inr _, .inl _ => 0 | .inr j, .inr i => T₁.δ j i
  δ_mem
    | .inl j, .inl i => T₀.δ_mem j i | .inl j, .inr i => hmem j i
    | .inr _, .inl _ => Submodule.zero_mem _ | .inr j, .inr i => T₁.δ_mem j i
  δ_left
    | .inl j, .inl i => T₀.δ_left j i | .inl j, .inr i => hl j i
    | .inr _, .inl _ => mul_zero _ | .inr j, .inr i => T₁.δ_left j i
  δ_right
    | .inl j, .inl i => T₀.δ_right j i | .inl j, .inr i => hr j i
    | .inr _, .inl _ => zero_mul _ | .inr j, .inr i => T₁.δ_right j i
  mc
    | .inl j, .inl l => by
        dsimp only; rw [Fintype.sum_sum_type,
          show (∑ i : ι₁, δ₁₂ j i * (0 : A.A)) = 0 from Finset.sum_eq_zero fun _ _ ↦ mul_zero _, add_zero]
        exact T₀.mc j l
    | .inl j, .inr l => by
        dsimp only; rw [Fintype.sum_sum_type]; exact hmc j l
    | .inr j, .inl l => by
        dsimp only; rw [Fintype.sum_sum_type,
          show (∑ i : ι₀, (0 : A.A) * T₀.δ i l) = 0 from Finset.sum_eq_zero fun _ _ ↦ zero_mul _,
          show (∑ i : ι₁, T₁.δ j i * (0 : A.A)) = 0 from Finset.sum_eq_zero fun _ _ ↦ mul_zero _,
          add_zero, map_zero, smul_zero, add_zero]
    | .inr j, .inr l => by
        dsimp only; rw [Fintype.sum_sum_type,
          show (∑ i : ι₀, (0 : A.A) * δ₁₂ i l) = 0 from Finset.sum_eq_zero fun _ _ ↦ zero_mul _, zero_add]
        exact T₁.mc j l

/-- Auxiliary cross-differential `p1TestTri1_0 → p1TestTri1_1`. -/
private def tri1Cross : Fin 5 → Fin 8 → pathAlgebra R (P1V withPin)
  | 0, 1 => eP1 R 1
  | 1, 3 => -(xR R)
  | 1, 7 => acR R 4
  | 2, 4 => eP1 R 4
  | 3, 5 => eP1 R 4
  | 4, 6 => eP1 R 4
  | _, _ => 0

set_option maxHeartbeats 800000 in
/-- Auxiliary 13-vertex cone `p1TestTri1_0 → p1TestTri1_1` (`inl = Tri1_0`, `inr = Tri1_1`). -/
private def tri1C13 (withPin : Bool) : Data (p1Alg R withPin) (Fin 5 ⊕ Fin 8) :=
  let T0 := @DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestTri1_0 R withPin)
  let T1 := @DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestTri1_1 R withPin)
  mkUpperSum T0 T1 (tri1Cross (withPin := withPin) R)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact Submodule.zero_mem _ | exact (hs_eP1 R 1).deg | exact (c0_xR R).spec.neg.deg
        | exact (HasSpec.ofLabel R (.cR 4) rfl).deg | exact (hs_eP1 R 4).deg)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact mul_zero _ | exact (hs_eP1 R 1).left | exact (c0_xR R).spec.neg.left
        | exact (HasSpec.ofLabel R (.cR 4) rfl).left | exact (hs_eP1 R 4).left)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact zero_mul _ | exact (hs_eP1 R 1).right | exact (c0_xR R).spec.neg.right
        | exact (HasSpec.ofLabel R (.cR 4) rfl).right | exact (hs_eP1 R 4).right)
    (fun j l ↦ by
      have he1_ax : eP1 (withPin := withPin) R 1 * (ah1 R * xR R) = ah1 R * xR R :=
        eP1_mul_left R ((c0_h1 R).mul (c0_xR R)).spec 1
      have he1_a : ∀ k : Fin 4, eP1 (withPin := withPin) R 1 * tri1Alpha R k = tri1Alpha R k :=
        fun k ↦ eP1_mul_left R (hs_tri1Alpha R k) 1
      have he4_r : ∀ k : Fin 3, ar1 (withPin := withPin) R k * eP1 R 4 = ar1 R k :=
        fun k ↦ mul_eP1_right R (HasSpec.ofLabel R (.rel1 k) rfl) 4
      have he4_c : ∀ k : Fin 4, (xR (withPin := withPin) R * ac R k) * eP1 R 4 = xR R * ac R k :=
        fun k ↦ mul_eP1_right R ((c0_xR R).mul (c0_ac R k)).spec 4
      have he1_r : ∀ k : Fin 3, eP1 (withPin := withPin) R 1 * ar1 R k = ar1 R k :=
        fun k ↦ eP1_mul_left R (HasSpec.ofLabel R (.rel1 k) rfl) 1
      have he1_hc4 : eP1 (withPin := withPin) R 1 * (ah1 R * acR R 4) = ah1 R * acR R 4 :=
        eP1_mul_left R ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 4) rfl)) 1
      let d0 (a b : Fin 5) : pathAlgebra R (P1V withPin) :=
        @DrinfeldTest.δ R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestTri1_0 R withPin) a b
      let d1 (a b : Fin 8) : pathAlgebra R (P1V withPin) :=
        @DrinfeldTest.δ R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestTri1_1 R withPin) a b
      by_cases hj2 : j.1 ≥ 2
      · have h1 : ∀ i : Fin 5, d0 j i = 0 := fun i ↦ by fin_cases j <;> (try (dsimp only at hj2; omega)) <;> rfl
        have h2 : ∀ (a : Fin 8), 4 ≤ a.1 → d1 a l = 0 := fun a ha ↦ by
          fin_cases a <;> (try (dsimp only at ha; omega)) <;> fin_cases l <;> rfl
        have hs1 : ∑ i : Fin 5, d0 j i * tri1Cross (withPin := withPin) R i l = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [h1 i, zero_mul]
        have hs2 : ∑ i : Fin 8, tri1Cross (withPin := withPin) R j i * d1 i l = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi : 4 ≤ i.1
          · rw [h2 i hi, mul_zero]
          · have hz : tri1Cross (withPin := withPin) R j i = 0 := by
              fin_cases j <;> (try (dsimp only at hj2; omega)) <;>
                fin_cases i <;> (try (dsimp only at hi; omega)) <;> rfl
            rw [hz, zero_mul]
        have h3 : dP1 (withPin := withPin) R (tri1Cross (withPin := withPin) R j l) = 0 := by
          fin_cases j <;> (try (dsimp only at hj2; omega)) <;> fin_cases l <;> first | exact map_zero _ | exact eP1_d R 4
        have hgoal : (∑ i : Fin 5, d0 j i * tri1Cross R i l + ∑ i : Fin 8, tri1Cross R j i * d1 i l) +
            ((T0.deg j).negOnePow : ℤ) • dP1 R (tri1Cross R j l) = 0 := by
          rw [hs1, hs2, h3, smul_zero, add_zero, add_zero]
        exact hgoal
      · have hgoal : (∑ i : Fin 5, d0 j i * tri1Cross R i l + ∑ i : Fin 8, tri1Cross R j i * d1 i l) +
            ((T0.deg j).negOnePow : ℤ) • dP1 R (tri1Cross R j l) = 0 := by
          fin_cases j <;> (try (dsimp only at hj2; omega)) <;> fin_cases l <;>
            (simp [d0, d1, T0, DrinfeldTest.toTwistCol, Fin.sum_univ_five, Fin.sum_univ_eight,
              tri1Cross, p1TestTri1_0, p1TestTri1_1, mkP1Test, eP1_d, (c0_xR R).closed, dP1_pA,
              p1LabelBoundary, tri1Alpha, he1_ax, he1_r 0, he1_r 1, he1_r 2, he1_hc4,
              he4_r 0, he4_r 1, he4_r 2, he4_c 0, he4_c 1, he4_c 2, Int.negOnePow,
              Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_assoc]; try abel)
        exact hgoal)

private def isTri1C7 : Fin 5 ⊕ Fin 8 → Prop
  | .inl 0 | .inl 1 | .inr 0 | .inr 1 | .inr 2 | .inr 3 | .inr 7 => True
  | _ => False

private instance : DecidablePred isTri1C7
  | .inl 0 | .inl 1 | .inr 0 | .inr 1 | .inr 2 | .inr 3 | .inr 7 => isTrue trivial
  | .inl 2 | .inl 3 | .inl 4 | .inr 4 | .inr 5 | .inr 6 => isFalse id

set_option maxHeartbeats 400000 in
/-- `tri1Inf` is acyclic over `p1LocU R withPin`. -/
theorem isAcyclic_tri1Inf (withPin : Bool) :
    IsAcyclic (push (p1LocUHom R withPin) (tri1Inf R withPin)) := by
  let f := p1LocUHom R withPin
  let P13 := push f (tri1C13 R withPin)
  have hp_inl : ∀ j i : Fin 5 ⊕ Fin 8, i.isLeft → ¬ j.isLeft → P13.δ j i = 0 := by
    rintro (_ | _) (_ | _) hi hj
    · exact absurd rfl hj
    · exact absurd hi (by simp)
    · exact f.toAlgebraHom.map_zero
    · exact absurd hi (by simp)
  have hsub0 : IsAcyclic (subBy P13 (fun x ↦ x.isLeft) hp_inl) := by
    let e : { x : Fin 5 ⊕ Fin 8 // x.isLeft } ≃ Fin 5 :=
      { toFun := fun | ⟨.inl a, _⟩ => a | ⟨.inr _, h⟩ => nomatch h
        invFun := fun a ↦ ⟨.inl a, rfl⟩
        left_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, h⟩ => nomatch h
        right_inv := fun _ ↦ rfl }
    refine isAcyclic_of_congr (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_)
      (isAcyclic_reindex e (p1TestU_acyclic R withPin 5))
    · rcases x with ⟨_ | _, h⟩; rfl; exact nomatch h
    · rcases x with ⟨_ | _, h⟩; rfl; exact nomatch h
    · rcases x with ⟨_ | _, hx⟩
      · rcases y with ⟨_ | _, hy⟩
        · rfl
        · exact nomatch hy
      · exact nomatch hx
  have hquot1 : IsAcyclic (quotBy P13 (fun x ↦ x.isLeft) hp_inl) := by
    let e : { x : Fin 5 ⊕ Fin 8 // ¬ x.isLeft } ≃ Fin 8 :=
      { toFun := fun | ⟨.inl _, h⟩ => absurd rfl h | ⟨.inr a, _⟩ => a
        invFun := fun a ↦ ⟨.inr a, by simp⟩
        left_inv := fun | ⟨.inl _, h⟩ => absurd rfl h | ⟨.inr _, _⟩ => rfl
        right_inv := fun _ ↦ rfl }
    refine isAcyclic_of_congr (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_)
      (isAcyclic_reindex e (p1TestU_acyclic R withPin 6))
    · rcases x with ⟨_ | _, h⟩; exact absurd rfl h; rfl
    · rcases x with ⟨_ | _, h⟩; exact absurd rfl h; rfl
    · rcases x with ⟨_ | _, hx⟩; exact absurd rfl hx
      rcases y with ⟨_ | _, hy⟩; exact absurd rfl hy; rfl
  have hC13 : IsAcyclic P13 := isAcyclic_of_split P13 _ hp_inl hsub0 hquot1
  have hp_c7 : ∀ j i : Fin 5 ⊕ Fin 8, isTri1C7 i → ¬ isTri1C7 j → P13.δ j i = 0 := by
    rintro (j | j) (i | i) hi hj <;> fin_cases j <;> fin_cases i <;>
      first | exact hi.elim | exact absurd trivial hj | exact (congrArg f.toAlgebraHom rfl).trans f.toAlgebraHom.map_zero
  have hquot_pair : IsAcyclic (quotBy P13 isTri1C7 hp_c7) := by
    let bwd : Fin 3 ⊕ Fin 3 → { x : Fin 5 ⊕ Fin 8 // ¬ isTri1C7 x }
      | .inl 0 => ⟨.inl 2, by intro h; cases h⟩
      | .inl 1 => ⟨.inl 3, by intro h; cases h⟩
      | .inl 2 => ⟨.inl 4, by intro h; cases h⟩
      | .inr 0 => ⟨.inr 4, by intro h; cases h⟩
      | .inr 1 => ⟨.inr 5, by intro h; cases h⟩
      | .inr 2 => ⟨.inr 6, by intro h; cases h⟩
    let fwd : { x : Fin 5 ⊕ Fin 8 // ¬ isTri1C7 x } → Fin 3 ⊕ Fin 3 := fun ⟨x, hx⟩ ↦
      match x, hx with
      | .inl 2, _ => .inl 0 | .inl 3, _ => .inl 1 | .inl 4, _ => .inl 2
      | .inr 4, _ => .inr 0 | .inr 5, _ => .inr 1 | .inr 6, _ => .inr 2
      | .inl 0, hx | .inl 1, hx | .inr 0, hx | .inr 1, hx | .inr 2, hx | .inr 3, hx | .inr 7, hx =>
          absurd trivial hx
    let ep : { x : Fin 5 ⊕ Fin 8 // ¬ isTri1C7 x } ≃ Fin 3 ⊕ Fin 3 :=
      { toFun := fwd, invFun := bwd
        left_inv := fun ⟨x, hx⟩ ↦ by rcases x with j | j <;> fin_cases j <;> first | rfl | exact absurd trivial hx
        right_inv := fun x ↦ by
          rcases x with r | v
          · fin_cases r <;> rfl
          · fin_cases v <;> rfl }
    have hPM : IsAcyclic (reindex (quotBy P13 isTri1C7 hp_c7) ep.symm) :=
      isAcyclic_pairMatch _ (fun _ : Fin 3 ↦ 1)
        (fun r ↦ by fin_cases r <;> rfl) (fun r ↦ by fin_cases r <;> rfl)
        (fun r v ↦ by fin_cases r <;> fin_cases v <;> exact f.toAlgebraHom.map_zero)
        (fun r v ↦ by
          fin_cases r <;> fin_cases v <;>
            first | exact (one_smul ℤ _).symm | exact f.toAlgebraHom.map_zero)
    exact isAcyclic_of_congr (fun _ ↦ by simp [reindex]) (fun _ ↦ by simp [reindex]) (fun _ _ ↦ by simp [reindex])
      (isAcyclic_reindex ep hPM)
  have hsub7 : IsAcyclic (subBy P13 isTri1C7 hp_c7) := isAcyclic_sub_of_split P13 _ hp_c7 hC13 hquot_pair
  let bwd7 : Fin 7 → { x : Fin 5 ⊕ Fin 8 // isTri1C7 x }
    | 0 => ⟨.inl 0, trivial⟩ | 1 => ⟨.inl 1, trivial⟩ | 2 => ⟨.inr 0, trivial⟩
    | 3 => ⟨.inr 1, trivial⟩ | 4 => ⟨.inr 2, trivial⟩ | 5 => ⟨.inr 3, trivial⟩ | 6 => ⟨.inr 7, trivial⟩
  let fwd7 : { x : Fin 5 ⊕ Fin 8 // isTri1C7 x } → Fin 7 := fun ⟨x, hx⟩ ↦
    match x, hx with
    | .inl 0, _ => 0 | .inl 1, _ => 1 | .inr 0, _ => 2 | .inr 1, _ => 3
    | .inr 2, _ => 4 | .inr 3, _ => 5 | .inr 7, _ => 6
    | .inl 2, hx | .inl 3, hx | .inl 4, hx | .inr 4, hx | .inr 5, hx | .inr 6, hx => False.elim hx
  let e7 : Fin 7 ≃ { x : Fin 5 ⊕ Fin 8 // isTri1C7 x } :=
    { toFun := bwd7, invFun := fwd7
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by rcases x with j | j <;> fin_cases j <;> first | rfl | exact False.elim hx }
  have hC7 : IsAcyclic (push f (tri1C7 R withPin)) := by
    refine isAcyclic_of_congr (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
      (fun j i ↦ by fin_cases j <;> fin_cases i <;> rfl) (isAcyclic_reindex e7 hsub7)
  have hG := (isAcyclic_of_gaussian_unit (push f (tri1C7 R withPin)) 0 3 (by decide) rfl rfl
    f.toAlgebraHom.map_zero f.toAlgebraHom.map_zero f.toAlgebraHom.map_zero 1 (one_smul ℤ _).symm).mp hC7
  let bwd5 : Fin 5 → { i : Fin 7 // i ≠ 0 ∧ i ≠ 3 }
    | 0 => ⟨2, by decide, by decide⟩ | 1 => ⟨4, by decide, by decide⟩ | 2 => ⟨1, by decide, by decide⟩
    | 3 => ⟨5, by decide, by decide⟩ | 4 => ⟨6, by decide, by decide⟩
  let fwd5 : { i : Fin 7 // i ≠ 0 ∧ i ≠ 3 } → Fin 5 := fun ⟨i, hi⟩ ↦
    match i, hi with
    | 2, _ => 0 | 4, _ => 1 | 1, _ => 2 | 5, _ => 3 | 6, _ => 4
    | 0, hi => absurd rfl hi.1 | 3, hi => absurd rfl hi.2
  let e5 : Fin 5 ≃ { i : Fin 7 // i ≠ 0 ∧ i ≠ 3 } :=
    { toFun := bwd5, invFun := fwd5
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> first | rfl | exact absurd rfl hi.1 | exact absurd rfl hi.2 }
  have hf_zero : f.toAlgebraHom (0 : pathAlgebra R (P1V withPin)) = 0 := f.toAlgebraHom.map_zero
  have hf_mul : ∀ x y : pathAlgebra R (P1V withPin), f.toAlgebraHom (x * y) = f.toAlgebraHom x * f.toAlgebraHom y :=
    fun x y ↦ f.toAlgebraHom.map_mul x y
  have hf_sub : ∀ x y : pathAlgebra R (P1V withPin), f.toAlgebraHom (x - y) = f.toAlgebraHom x - f.toAlgebraHom y :=
    fun x y ↦ f.toAlgebraHom.map_sub x y
  refine isAcyclic_of_congr (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;>
        (dsimp only [reindex, gaussian, push, tri1C7, tri1Inf, mkP1Col, tri1C7Mat, tri1InfMat,
           e5, bwd5, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk];
         simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, Nat.reduceMod,
           Units.val_one, one_smul, hf_zero, zero_mul, mul_zero, sub_zero, zero_sub];
         first
           | rfl
           | exact hf_zero.symm
           | (rw [← hf_mul, ← hf_mul]
              exact (congrArg (fun x ↦ -f.toAlgebraHom x) (show yP (withPin := withPin) R * eP1 R 1 * ah1 R = yP R * ah1 R by
                rw [mul_eP1_right R (c0_yP R).spec 1])).trans (map_neg f.toAlgebraHom (yP R * ah1 R)).symm)))
    (isAcyclic_reindex e5 hG)

end Tri1Inf

section KInfAndRm1C0

variable (R : Type) [CommRing R] {withPin : Bool}

/-- The 4-vertex splitting complex `R|_∞ --(b₂, c₃)--> E ⊕ E`. -/
def kInfMat (j i : Fin 4) : pathAlgebra R (P1V withPin) :=
  match j.1, i.1 with
  | 0, 1 => -(xR R)
  | 1, 2 => ab R 2
  | 0, 2 => abR R 3
  | 1, 3 => ac R 3
  | 0, 3 => acR R 4
  | _, _ => 0

def kInf (withPin : Bool) : Data (p1Alg R withPin) (Fin 4) :=
  mkP1Col 4 ![2, 3, 4, 4] ![0, -1, -2, -2] (kInfMat R)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact HasSpec.zero R
        | exact (c0_xR R).spec.neg
        | exact (c0_ab R 2).spec
        | exact HasSpec.ofLabel R (.abvR 1 3) rfl
        | exact (c0_ac R 3).spec
        | exact HasSpec.ofLabel R (.cR 4) rfl)
    (fun j l ↦ by
      have h0 : dP1 (withPin := withPin) R 0 = 0 := map_zero _
      fin_cases j <;> fin_cases l <;>
        (simp only [Fin.sum_univ_four, kInfMat, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          Fin.val_ofNat, Nat.reduceMod, Fin.val_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, zero_mul, mul_zero, zero_add, add_zero, h0, map_neg,
          (c0_xR R).closed, (c0_ab R 2).closed, (c0_ac R 3).closed, dP1_pA, p1LabelBoundary,
          neg_zero, smul_zero, neg_mul, Int.negOnePow_zero, Units.val_one, one_smul];
          try (simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg,
            Units.val_one, Units.val_neg, mul_assoc] <;> abel)))

private def kInfC7Mat : Fin 7 → Fin 7 → pathAlgebra R (P1V withPin)
  -- `0, 1, 2 = P1Inf (signed)`; `3, 4, 5, 6 = kInf`
  | j, i => match j.1, i.1 with
    | 0, 1 => -(xP R)
    | 1, 2 => pb1 R
    | 0, 2 => -(spb2 R)
    | 0, 3 => -(yP R * ah1 R)
    | 0, 4 => ah0 R
    | 0, 6 => tri1Gamma R 3
    | 1, 4 => ah1 R * yR R
    | 1, 5 => ah1 R * abR R 2
    | 1, 6 => -(tri1Beta R 3)
    | 2, 5 => -(eP1 R 4)
    | 3, 4 => -(xR R)
    | 3, 5 => abR R 3
    | 3, 6 => acR R 4
    | 4, 5 => ab R 2
    | 4, 6 => ac R 3
    | _, _ => 0

set_option maxHeartbeats 400000 in
private def kInfC7 (withPin : Bool) : Data (p1Alg R withPin) (Fin 7) :=
  mkP1Col 7 ![0, 1, 4, 2, 3, 4, 4] ![1, 0, -1, 0, -1, -2, -2] (kInfC7Mat R)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact HasSpec.zero R
        | exact (c0_xP R).spec.neg
        | exact (c0_pb1 R).spec
        | exact (hs_spb2 R).neg
        | exact ((c0_yP R).mul (c0_h1 R)).spec.neg
        | exact HasSpec.ofLabel R .h0 rfl
        | exact hs_tri1Gamma R 3
        | exact ((c0_h1 R).mul (c0_yR R)).spec
        | exact (c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)
        | exact (hs_tri1Beta R 3).neg
        | exact (hs_eP1 R 4).neg
        | exact (c0_xR R).spec.neg
        | exact HasSpec.ofLabel R (.abvR 1 3) rfl
        | exact HasSpec.ofLabel R (.cR 4) rfl
        | exact (c0_ab R 2).spec
        | exact (c0_ac R 3).spec)
    (fun j l ↦ by
      have h0 : dP1 (withPin := withPin) R 0 = 0 := map_zero _
      have hpb1_e : pb1 (withPin := withPin) R * eP1 R 4 = pb1 R := mul_eP1_right R (c0_pb1 R).spec 4
      have hspb2_e : spb2 (withPin := withPin) R * eP1 R 4 = spb2 R := mul_eP1_right R (hs_spb2 R) 4
      have hhb2 : dP1 (withPin := withPin) R (ah1 R * abR R 2) =
          ah1 R * xR R * ab R 1 - ah1 R * yR R * ab R 2 := by
        rw [dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_pA]
        simp only [p1LabelBoundary, mul_sub, mul_assoc]
      fin_cases j <;> fin_cases l <;>
        (simp only [Fin.sum_univ_seven, kInfC7Mat, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          Fin.val_ofNat, Nat.reduceMod, Fin.val_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, zero_mul, mul_zero, zero_add, add_zero, h0, map_neg,
          (c0_xP R).closed, (c0_pb1 R).closed, ((c0_yP R).mul (c0_h1 R)).closed,
          ((c0_h1 R).mul (c0_yR R)).closed, eP1_d, (c0_xR R).closed, (c0_ab R 2).closed,
          (c0_ac R 3).closed, dP1_spb2, dP1_pA, p1LabelBoundary, dP1_tri1Gamma, dP1_tri1Beta,
          hhb2, hpb1_e, hspb2_e, tri1Alpha, mul_neg, neg_mul, neg_neg, neg_zero,
          smul_zero, show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl,
          Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg, Units.val_one, Units.val_neg,
          one_smul, neg_one_zsmul, mul_assoc]; try (simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg, Units.val_one, Units.val_neg,
            hpb1_e, hspb2_e, hhb2, dP1_spb2, pb1, spb2, mul_assoc] <;> abel)))

private def isKInfTri : Fin 7 → Prop
  | 0 | 1 | 3 | 4 | 6 => True
  | _ => False

private instance : DecidablePred isKInfTri
  | 0 | 1 | 3 | 4 | 6 => isTrue trivial
  | 2 | 5 => isFalse id

set_option maxHeartbeats 400000 in
/-- `kInf` (`R|_∞ --(b₂, c₃)--> E ⊕ E`) is acyclic over `p1LocU R withPin`. -/
theorem isAcyclic_kInf (withPin : Bool) :
    IsAcyclic (push (p1LocUHom R withPin) (kInf R withPin)) := by
  let f := p1LocUHom R withPin
  let P7 := push f (kInfC7 R withPin)
  have hp1 : ∀ j i : Fin 7, isKInfTri i → ¬ isKInfTri j → P7.δ j i = 0 := by
    intro j i hi hj; fin_cases j <;> fin_cases i <;>
      first | exact absurd trivial hj | exact hi.elim | exact (congrArg f.toAlgebraHom rfl).trans f.toAlgebraHom.map_zero
  have hsubT : IsAcyclic (subBy P7 isKInfTri hp1) := by
    let bwd : Fin 5 → { i : Fin 7 // isKInfTri i }
      | 0 => ⟨0, trivial⟩ | 1 => ⟨1, trivial⟩ | 2 => ⟨3, trivial⟩ | 3 => ⟨4, trivial⟩ | 4 => ⟨6, trivial⟩
    let fwd : { i : Fin 7 // isKInfTri i } → Fin 5 := fun ⟨i, hi⟩ ↦
      match i, hi with | 0, _ => 0 | 1, _ => 1 | 3, _ => 2 | 4, _ => 3 | 6, _ => 4 | 2, hi | 5, hi => False.elim hi
    let e : { i : Fin 7 // isKInfTri i } ≃ Fin 5 :=
      { toFun := fwd, invFun := bwd
        left_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> first | rfl | exact False.elim hi
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    refine isAcyclic_of_congr (fun ⟨i, hi⟩ ↦ by fin_cases i <;> first | rfl | exact False.elim hi)
      (fun ⟨i, hi⟩ ↦ by fin_cases i <;> first | rfl | exact False.elim hi)
      (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by fin_cases j <;> (try exact False.elim hj) <;> fin_cases i <;> first | rfl | exact False.elim hi)
      (isAcyclic_reindex e (isAcyclic_tri1Inf R withPin))
  have hquotP : IsAcyclic (quotBy P7 isKInfTri hp1) := by
    let bwd : Fin 1 ⊕ Fin 1 → { i : Fin 7 // ¬ isKInfTri i }
      | .inl 0 => ⟨2, by intro h; cases h⟩ | .inr 0 => ⟨5, by intro h; cases h⟩
    let fwd : { i : Fin 7 // ¬ isKInfTri i } → Fin 1 ⊕ Fin 1 := fun ⟨i, hi⟩ ↦
      match i, hi with
      | 2, _ => .inl 0 | 5, _ => .inr 0
      | 0, hi | 1, hi | 3, hi | 4, hi | 6, hi => absurd trivial hi
    let e : { i : Fin 7 // ¬ isKInfTri i } ≃ Fin 1 ⊕ Fin 1 :=
      { toFun := fwd, invFun := bwd
        left_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> first | rfl | exact absurd trivial hi
        right_inv := fun x ↦ by
          rcases x with r | v
          · fin_cases r; rfl
          · fin_cases v; rfl }
    have hPM : IsAcyclic (reindex (quotBy P7 isKInfTri hp1) e.symm) :=
      isAcyclic_pairMatch _ (fun _ : Fin 1 ↦ -1)
        (fun r ↦ by fin_cases r; rfl) (fun r ↦ by fin_cases r; rfl)
        (fun r v ↦ by fin_cases r; fin_cases v; exact f.toAlgebraHom.map_zero)
        (fun r v ↦ by fin_cases r; fin_cases v; exact (map_neg f.toAlgebraHom (eP1 R 4)).trans (neg_one_zsmul _).symm)
    exact isAcyclic_of_congr (fun _ ↦ by simp [reindex]) (fun _ ↦ by simp [reindex]) (fun _ _ ↦ by simp [reindex])
      (isAcyclic_reindex e hPM)
  have hC7 : IsAcyclic P7 := isAcyclic_of_split P7 isKInfTri hp1 hsubT hquotP
  have hp2 : ∀ j i : Fin 7, i.1 < 3 → ¬ j.1 < 3 → P7.δ j i = 0 := by
    intro j i hi hj; fin_cases j <;> fin_cases i <;> first | (dsimp only at *; omega) | exact f.toAlgebraHom.map_zero
  have hsubP : IsAcyclic (subBy P7 (fun i ↦ i.1 < 3) hp2) := by
    let e : { i : Fin 7 // i.1 < 3 } ≃ Fin 3 :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i.1, hi⟩
        invFun := fun i ↦ ⟨⟨i.1, by omega⟩, i.2⟩
        left_inv := fun ⟨i, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let sgn : Fin 3 → ℤˣ := fun | 0 => -1 | _ => 1
    have hf0 : f.toAlgebraHom (0 : (p1Alg R withPin).A) = 0 := f.toAlgebraHom.map_zero
    have hf_neg : ∀ x : pathAlgebra R (P1V withPin), -f.toAlgebraHom x = f.toAlgebraHom (-x) :=
      fun x ↦ (map_neg f.toAlgebraHom x).symm
    refine isAcyclic_of_congr
      (fun ⟨i, hi⟩ ↦ by fin_cases i <;> first | rfl | exact absurd hi (by decide))
      (fun ⟨i, hi⟩ ↦ by fin_cases i <;> first | rfl | exact absurd hi (by decide))
      (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
        fin_cases j <;> (try exact absurd hj (by decide)) <;> fin_cases i <;> (try exact absurd hi (by decide))
        · change (1 : ℤ) • f.toAlgebraHom (0 : (p1Alg R withPin).A) = f.toAlgebraHom (0 : (p1Alg R withPin).A); rw [hf0, smul_zero]
        · exact (neg_one_zsmul _).trans (hf_neg (xP R))
        · exact (neg_one_zsmul _).trans (hf_neg (spb2 R))
        · change (-1 : ℤ) • f.toAlgebraHom (0 : (p1Alg R withPin).A) = f.toAlgebraHom (0 : (p1Alg R withPin).A); rw [hf0, smul_zero]
        · change (1 : ℤ) • f.toAlgebraHom (0 : (p1Alg R withPin).A) = f.toAlgebraHom (0 : (p1Alg R withPin).A); rw [hf0, smul_zero]
        · exact one_smul ℤ _
        · change (-1 : ℤ) • f.toAlgebraHom (0 : (p1Alg R withPin).A) = f.toAlgebraHom (0 : (p1Alg R withPin).A); rw [hf0, smul_zero]
        · change (1 : ℤ) • f.toAlgebraHom (0 : (p1Alg R withPin).A) = f.toAlgebraHom (0 : (p1Alg R withPin).A); rw [hf0, smul_zero]
        · change (1 : ℤ) • f.toAlgebraHom (0 : (p1Alg R withPin).A) = f.toAlgebraHom (0 : (p1Alg R withPin).A); rw [hf0, smul_zero])
      (isAcyclic_reindex e (isAcyclic_changeSign sgn (p1TestU_acyclic R withPin 2)))
  have hquotK : IsAcyclic (quotBy P7 (fun i ↦ i.1 < 3) hp2) := isAcyclic_quot_of_split P7 _ hp2 hC7 hsubP
  let eK : Fin 4 ≃ { i : Fin 7 // ¬ i.1 < 3 } :=
    { toFun := fun i ↦ ⟨⟨3 + i.1, by omega⟩, by dsimp; omega⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨i.1 - 3, by omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp; omega)
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext (by dsimp; omega)) }
  exact isAcyclic_of_congr (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> rfl) (isAcyclic_reindex eK hquotK)

/-- The 6-vertex complex `P(-1)_0 → R(-1)_0 → E²`
(`![0, 2, 2, 3, 4, 4]`, degs `![1, 0, 0, -1, -1, -1]`). -/
def rm1C0Mat (j i : Fin 6) : pathAlgebra R (P1V withPin) :=
  match j.1, i.1 with
  | 0, 1 => -(xP R * ah1 R)
  | 0, 2 => -(yP R * ah1 R)
  | 0, 3 => ah0 R
  | 0, 4 => xP R * ar1 R 0
  | 0, 5 => xP R * ar1 R 1
  | 1, 3 => yR R
  | 1, 4 => -(xR R * ac R 0)
  | 1, 5 => -(xR R * ac R 1)
  | 2, 3 => -(xR R)
  | _, _ => 0

def rm1C0 (withPin : Bool) : Data (p1Alg R withPin) (Fin 6) :=
  mkP1Col 6 ![0, 2, 2, 3, 4, 4] ![1, 0, 0, -1, -1, -1] (rm1C0Mat R)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact HasSpec.zero R
        | exact ((c0_xP R).mul (c0_h1 R)).spec.neg
        | exact ((c0_yP R).mul (c0_h1 R)).spec.neg
        | exact HasSpec.ofLabel R .h0 rfl
        | exact (c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 _) rfl)
        | exact (c0_yR R).spec
        | exact ((c0_xR R).mul (c0_ac R _)).spec.neg
        | exact (c0_xR R).spec.neg)
    (fun j l ↦ by
      have h0 : dP1 (withPin := withPin) R 0 = 0 := map_zero _
      have hxr : ∀ k : Fin 3, dP1 (withPin := withPin) R (xP R * ar1 R k) = xP R * ah1 R * xR R * ac R k.castSucc := by
        intro k
        fin_cases k
        · rw [dP1_mul_deg0 R (c0_xP R).spec (c0_xP R).closed, dP1_pA]; simp [p1LabelBoundary, mul_assoc]
        · rw [dP1_mul_deg0 R (c0_xP R).spec (c0_xP R).closed, dP1_pA]; simp [p1LabelBoundary, mul_assoc]
        · rw [dP1_mul_deg0 R (c0_xP R).spec (c0_xP R).closed, dP1_pA]; simp [p1LabelBoundary, mul_assoc]
      fin_cases j <;> fin_cases l <;>
        (simp only [Fin.sum_univ_six, rm1C0Mat, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          Fin.val_ofNat, Nat.reduceMod, Fin.val_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, zero_mul, mul_zero, zero_add, add_zero, h0, map_neg, hxr,
          ((c0_xP R).mul (c0_h1 R)).closed, ((c0_yP R).mul (c0_h1 R)).closed, (c0_yR R).closed,
          (c0_xR R).closed, ((c0_xR R).mul (c0_ac R _)).closed, dP1_pA, p1LabelBoundary,
          mul_neg, neg_mul, neg_neg, neg_zero, smul_zero,
          Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg, Units.val_one, Units.val_neg,
          one_smul, neg_one_zsmul, mul_assoc]; try (simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg, Units.val_one, Units.val_neg,
            mul_assoc] <;> abel)))

private def rm1C8Mat (j i : Fin 8) : pathAlgebra R (P1V withPin) :=
  -- `0 = b0(1,1), 1 = b1(2,0), 2 = b2(4,-1), 3 = b3(4,-1), 4 = t0(0,1), 5 = t1(1,0), 6 = t2(2,0), 7 = t3(3,-1)`
  match j.1, i.1 with
  | 0, 1 => ah1 R
  | 0, 2 => ar1 R 0
  | 0, 3 => ar1 R 1
  | 0, 5 => eP1 R 1
  | 1, 2 => xR R * ac R 0
  | 1, 3 => xR R * ac R 1
  | 1, 7 => -(yR R)
  | 4, 5 => -(xP R)
  | 4, 6 => -(yP R * ah1 R)
  | 4, 7 => ah0 R
  | 5, 7 => ah1 R * yR R
  | 6, 7 => -(xR R)
  | _, _ => 0

set_option maxHeartbeats 400000 in
private def rm1C8 (withPin : Bool) : Data (p1Alg R withPin) (Fin 8) :=
  mkP1Col 8 ![1, 2, 4, 4, 0, 1, 2, 3] ![1, 0, -1, -1, 1, 0, 0, -1] (rm1C8Mat R)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact HasSpec.zero R
        | exact (c0_h1 R).spec
        | exact HasSpec.ofLabel R (.rel1 _) rfl
        | exact hs_eP1 R 1
        | exact ((c0_xR R).mul (c0_ac R _)).spec
        | exact (c0_yR R).spec.neg
        | exact (c0_xP R).spec.neg
        | exact ((c0_yP R).mul (c0_h1 R)).spec.neg
        | exact HasSpec.ofLabel R .h0 rfl
        | exact ((c0_h1 R).mul (c0_yR R)).spec
        | exact (c0_xR R).spec.neg)
    (fun j l ↦ by
      have h0 : dP1 (withPin := withPin) R 0 = 0 := map_zero _
      have he1_ay : eP1 (withPin := withPin) R 1 * (ah1 R * yR R) = ah1 R * yR R :=
        eP1_mul_left R ((c0_h1 R).mul (c0_yR R)).spec 1
      fin_cases j <;> fin_cases l <;>
        (simp only [Fin.sum_univ_eight, rm1C8Mat, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          Fin.val_ofNat, Nat.reduceMod, Fin.val_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, zero_mul, mul_zero, zero_add, add_zero, h0, map_neg, eP1_d,
          (c0_h1 R).closed, ((c0_xR R).mul (c0_ac R _)).closed, (c0_yR R).closed,
          (c0_xP R).closed, ((c0_yP R).mul (c0_h1 R)).closed, ((c0_h1 R).mul (c0_yR R)).closed,
          (c0_xR R).closed, dP1_pA, p1LabelBoundary, he1_ay, mul_neg, neg_mul, neg_neg,
          neg_zero, smul_zero, show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl,
          Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg, Units.val_one, Units.val_neg,
          one_smul, neg_one_zsmul, mul_assoc]; try (simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg, Units.val_one, Units.val_neg,
            he1_ay, mul_assoc] <;> abel)))

private def rm1Cross : Fin 5 → Fin 5 → pathAlgebra R (P1V withPin)
  | 0, 1 => eP1 R 1
  | 1, 3 => -(yR R)
  | 1, 4 => -(acR R 3)
  | 4, 4 => eP1 R 4
  | _, _ => 0

set_option maxHeartbeats 400000 in
private def rm1C10 (withPin : Bool) : Data (p1Alg R withPin) (Fin 5 ⊕ Fin 5) :=
  let T0 := @DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestTri1_0 R withPin)
  let T1 := tri1Inf R withPin
  mkUpperSum T0 T1 (rm1Cross (withPin := withPin) R)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact Submodule.zero_mem _ | exact (hs_eP1 R 1).deg | exact (c0_yR R).spec.neg.deg
        | exact (HasSpec.ofLabel R (.cR 3) rfl).neg.deg | exact (hs_eP1 R 4).deg)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact mul_zero _ | exact (hs_eP1 R 1).left | exact (c0_yR R).spec.neg.left
        | exact (HasSpec.ofLabel R (.cR 3) rfl).neg.left | exact (hs_eP1 R 4).left)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact zero_mul _ | exact (hs_eP1 R 1).right | exact (c0_yR R).spec.neg.right
        | exact (HasSpec.ofLabel R (.cR 3) rfl).neg.right | exact (hs_eP1 R 4).right)
    (fun j l ↦ by
      have he1_ay : eP1 (withPin := withPin) R 1 * (ah1 R * yR R) = ah1 R * yR R :=
        eP1_mul_left R ((c0_h1 R).mul (c0_yR R)).spec 1
      have he1_b3 : eP1 (withPin := withPin) R 1 * tri1Beta R 3 = tri1Beta R 3 :=
        eP1_mul_left R (hs_tri1Beta R 3) 1
      have he4_r2 : ar1 (withPin := withPin) R 2 * eP1 R 4 = ar1 R 2 :=
        mul_eP1_right R (HasSpec.ofLabel R (.rel1 2) rfl) 4
      have he4_c2 : (xR (withPin := withPin) R * ac R 2) * eP1 R 4 = xR R * ac R 2 :=
        mul_eP1_right R ((c0_xR R).mul (c0_ac R 2)).spec 4
      have he1_r2 : eP1 (withPin := withPin) R 1 * ar1 R 2 = ar1 R 2 :=
        eP1_mul_left R (HasSpec.ofLabel R (.rel1 2) rfl) 1
      have he1_hc3 : eP1 (withPin := withPin) R 1 * (ah1 R * acR R 3) = ah1 R * acR R 3 :=
        eP1_mul_left R ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 3) rfl)) 1
      let d0 (a b : Fin 5) : pathAlgebra R (P1V withPin) :=
        @DrinfeldTest.δ R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestTri1_0 R withPin) a b
      have hgoal : (∑ i : Fin 5, d0 j i * rm1Cross R i l + ∑ i : Fin 5, rm1Cross R j i * tri1InfMat R i l) +
          ((T0.deg j).negOnePow : ℤ) • dP1 R (rm1Cross R j l) = 0 := by
        fin_cases j <;> fin_cases l <;>
          (simp [d0, T0, DrinfeldTest.toTwistCol, Fin.sum_univ_five, rm1Cross, p1TestTri1_0,
            mkP1Test, tri1InfMat, eP1_d, (c0_yR R).closed, dP1_pA, p1LabelBoundary,
            he1_ay, he1_r2, he1_hc3, he4_r2, he4_c2, tri1Beta, mul_add, mul_sub, Int.negOnePow,
            Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_assoc]; try abel)
      exact hgoal)

set_option maxHeartbeats 800000 in
/-- `rm1C0` (`P(-1)_0 → R(-1)_0 → E²`) is acyclic over `p1LocU R withPin`. -/
theorem isAcyclic_rm1C0 (withPin : Bool) :
    IsAcyclic (push (p1LocUHom R withPin) (rm1C0 R withPin)) := by
  let f := p1LocUHom R withPin
  let P10 := push f (rm1C10 R withPin)
  have hp_inl : ∀ j i : Fin 5 ⊕ Fin 5, i.isLeft → ¬ j.isLeft → P10.δ j i = 0 := by
    rintro (_ | _) (_ | _) hi hj
    · exact absurd rfl hj
    · exact absurd hi (by simp)
    · exact f.toAlgebraHom.map_zero
    · exact absurd hi (by simp)
  have hsub0 : IsAcyclic (subBy P10 (fun x ↦ x.isLeft) hp_inl) := by
    let e : { x : Fin 5 ⊕ Fin 5 // x.isLeft } ≃ Fin 5 :=
      { toFun := fun | ⟨.inl a, _⟩ => a | ⟨.inr _, h⟩ => nomatch h
        invFun := fun a ↦ ⟨.inl a, rfl⟩
        left_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, h⟩ => nomatch h
        right_inv := fun _ ↦ rfl }
    refine isAcyclic_of_congr (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_)
      (isAcyclic_reindex e (p1TestU_acyclic R withPin 5))
    · rcases x with ⟨_ | _, h⟩; rfl; exact nomatch h
    · rcases x with ⟨_ | _, h⟩; rfl; exact nomatch h
    · rcases x with ⟨_ | _, hx⟩
      · rcases y with ⟨_ | _, hy⟩
        · rfl
        · exact nomatch hy
      · exact nomatch hx
  have hquot1 : IsAcyclic (quotBy P10 (fun x ↦ x.isLeft) hp_inl) := by
    let e : { x : Fin 5 ⊕ Fin 5 // ¬ x.isLeft } ≃ Fin 5 :=
      { toFun := fun | ⟨.inl _, h⟩ => absurd rfl h | ⟨.inr a, _⟩ => a
        invFun := fun a ↦ ⟨.inr a, by simp⟩
        left_inv := fun | ⟨.inl _, h⟩ => absurd rfl h | ⟨.inr _, _⟩ => rfl
        right_inv := fun _ ↦ rfl }
    refine isAcyclic_of_congr (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_)
      (isAcyclic_reindex e (isAcyclic_tri1Inf R withPin))
    · rcases x with ⟨_ | _, h⟩; exact absurd rfl h; rfl
    · rcases x with ⟨_ | _, h⟩; exact absurd rfl h; rfl
    · rcases x with ⟨_ | _, hx⟩
      · exact absurd rfl hx
      · rcases y with ⟨_ | _, hy⟩
        · exact absurd rfl hy
        · rfl
  have hC10 : IsAcyclic P10 := isAcyclic_of_split P10 _ hp_inl hsub0 hquot1
  let isC8 : Fin 5 ⊕ Fin 5 → Prop := fun x ↦ x ≠ .inl 4 ∧ x ≠ .inr 4
  have hp8 : ∀ j i : Fin 5 ⊕ Fin 5, isC8 i → ¬ isC8 j → P10.δ j i = 0 := by
    rintro (j | j) (i | i) hi hj <;> fin_cases j <;> fin_cases i <;>
      first | exact f.toAlgebraHom.map_zero | (exfalso; exact hj ⟨by decide, by decide⟩) |
        (exfalso; exact hi.1 rfl) | (exfalso; exact hi.2 rfl)
  have hquot_p : IsAcyclic (quotBy P10 isC8 hp8) := by
    let bwd : Fin 1 ⊕ Fin 1 → { x : Fin 5 ⊕ Fin 5 // ¬ isC8 x }
      | .inl 0 => ⟨.inl 4, fun h ↦ h.1 rfl⟩ | .inr 0 => ⟨.inr 4, fun h ↦ h.2 rfl⟩
    let fwd : { x : Fin 5 ⊕ Fin 5 // ¬ isC8 x } → Fin 1 ⊕ Fin 1 := fun ⟨x, hx⟩ ↦
      if x = .inl 4 then .inl 0 else .inr 0
    let ep : { x : Fin 5 ⊕ Fin 5 // ¬ isC8 x } ≃ Fin 1 ⊕ Fin 1 :=
      { toFun := fwd, invFun := bwd
        left_inv := fun ⟨x, hx⟩ ↦ by rcases x with j | j <;> fin_cases j <;> first | rfl | exact absurd ⟨by decide, by decide⟩ hx
        right_inv := fun x ↦ by
          rcases x with r | v
          · fin_cases r; rfl
          · fin_cases v; rfl }
    have hPM : IsAcyclic (reindex (quotBy P10 isC8 hp8) ep.symm) :=
      isAcyclic_pairMatch _ (fun _ : Fin 1 ↦ 1)
        (fun r ↦ by fin_cases r; rfl) (fun r ↦ by fin_cases r; rfl)
        (fun r v ↦ by fin_cases r; fin_cases v; exact f.toAlgebraHom.map_zero)
        (fun r v ↦ by fin_cases r; fin_cases v; exact (one_smul ℤ _).symm)
    exact isAcyclic_of_congr (fun _ ↦ by simp [reindex]) (fun _ ↦ by simp [reindex]) (fun _ _ ↦ by simp [reindex])
      (isAcyclic_reindex ep hPM)
  have hsub8 : IsAcyclic (subBy P10 isC8 hp8) := isAcyclic_sub_of_split P10 isC8 hp8 hC10 hquot_p
  let bwd8 : Fin 8 → { x : Fin 5 ⊕ Fin 5 // isC8 x }
    | i => if h : i.1 < 4 then ⟨.inl ⟨i.1, by omega⟩,
            ⟨fun h' ↦ by have hv := congrArg (fun x : Fin 5 ⊕ Fin 5 ↦ match x with | .inl k => k.1 | .inr _ => 5) h'; dsimp at hv; omega,
             by simp⟩⟩
           else ⟨.inr ⟨i.1 - 4, by omega⟩,
            ⟨by simp,
             fun h' ↦ by have hv := congrArg (fun x : Fin 5 ⊕ Fin 5 ↦ match x with | .inr k => k.1 | .inl _ => 5) h'; dsimp at hv; omega⟩⟩
  let fwd8 : { x : Fin 5 ⊕ Fin 5 // isC8 x } → Fin 8
    | ⟨.inl j, hj⟩ => ⟨j.1, by have : j.1 ≠ 4 := fun h ↦ hj.1 (congrArg Sum.inl (Fin.ext h)); omega⟩
    | ⟨.inr j, hj⟩ => ⟨4 + j.1, by have : j.1 ≠ 4 := fun h ↦ hj.2 (congrArg Sum.inr (Fin.ext h)); omega⟩
  let e8 : Fin 8 ≃ { x : Fin 5 ⊕ Fin 5 // isC8 x } :=
    { toFun := bwd8, invFun := fwd8
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by rcases x with j | j <;> fin_cases j <;> first | rfl | exact absurd rfl hx.1 | exact absurd rfl hx.2 }
  have hC8 : IsAcyclic (push f (rm1C8 R withPin)) :=
    isAcyclic_of_congr (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
      (fun j i ↦ by fin_cases j <;> fin_cases i <;> rfl) (isAcyclic_reindex e8 hsub8)
  have hG := (isAcyclic_of_gaussian_unit (push f (rm1C8 R withPin)) 0 5 (by decide) rfl rfl
    f.toAlgebraHom.map_zero f.toAlgebraHom.map_zero f.toAlgebraHom.map_zero 1 (one_smul ℤ _).symm).mp hC8
  let bwd6 : Fin 6 → { i : Fin 8 // i ≠ 0 ∧ i ≠ 5 }
    | 0 => ⟨4, by decide, by decide⟩ | 1 => ⟨1, by decide, by decide⟩ | 2 => ⟨6, by decide, by decide⟩
    | 3 => ⟨7, by decide, by decide⟩ | 4 => ⟨2, by decide, by decide⟩ | 5 => ⟨3, by decide, by decide⟩
  let fwd6 : { i : Fin 8 // i ≠ 0 ∧ i ≠ 5 } → Fin 6 := fun ⟨i, hi⟩ ↦
    match i, hi with
    | 4, _ => 0 | 1, _ => 1 | 6, _ => 2 | 7, _ => 3 | 2, _ => 4 | 3, _ => 5
    | 0, hi => absurd rfl hi.1 | 5, hi => absurd rfl hi.2
  let e6 : Fin 6 ≃ { i : Fin 8 // i ≠ 0 ∧ i ≠ 5 } :=
    { toFun := bwd6, invFun := fwd6
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> first | rfl | exact absurd rfl hi.1 | exact absurd rfl hi.2 }
  let sgn6 : Fin 6 → ℤˣ := fun | 1 => -1 | _ => 1
  have hf_zero : f.toAlgebraHom (0 : pathAlgebra R (P1V withPin)) = 0 := f.toAlgebraHom.map_zero
  have hf_mul : ∀ x y : pathAlgebra R (P1V withPin), f.toAlgebraHom (x * y) = f.toAlgebraHom x * f.toAlgebraHom y :=
    fun x y ↦ f.toAlgebraHom.map_mul x y
  have hf_neg : ∀ x : pathAlgebra R (P1V withPin), -f.toAlgebraHom x = f.toAlgebraHom (-x) :=
    fun x ↦ (f.toAlgebraHom.map_neg x).symm
  have hxp_e1 : -xP (withPin := withPin) R * eP1 R 1 = -xP R := mul_eP1_right R (c0_xP R).spec.neg 1
  have hfv : (3 : Fin 8).1 = 3 ∧ (4 : Fin 8).1 = 4 ∧ (5 : Fin 8).1 = 5 ∧ (6 : Fin 8).1 = 6 ∧ (7 : Fin 8).1 = 7 ∧
      (3 : Fin 6).1 = 3 ∧ (4 : Fin 6).1 = 4 ∧ (5 : Fin 6).1 = 5 := by decide
  refine isAcyclic_of_congr (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;>
        (dsimp only [changeSign, sgn6, reindex, gaussian, push, rm1C8, rm1C0, mkP1Col,
          rm1C8Mat, rm1C0Mat, e6, bwd6, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk];
         simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
           hfv.1, hfv.2.1, hfv.2.2.1, hfv.2.2.2.1, hfv.2.2.2.2.1,
           hfv.2.2.2.2.2.1, hfv.2.2.2.2.2.2.1, hfv.2.2.2.2.2.2.2,
           Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
           mul_one, one_mul, Units.val_one, Units.val_neg, one_smul, neg_one_zsmul, smul_zero,
           hf_zero, zero_mul, mul_zero, sub_zero, zero_sub, neg_zero, neg_neg, hf_neg];
         first
           | rfl
           | exact hf_zero.symm
           | (rw [← hf_mul, ← hf_mul]; erw [hxp_e1]; simp only [neg_mul, neg_neg, hf_neg]; rfl)))
    (isAcyclic_changeSign sgn6 (isAcyclic_reindex e6 hG))

end KInfAndRm1C0

end IntegralARC.ProjectiveLine
