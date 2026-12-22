/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccNuCmp
public import IntegralARC.ProjectiveLine.SuccNuRel6

/-! # Existence of `γ : ν' ∘ j ≈ X ∘ ν` and full successor `SuccNuFullData` (Lemma 3.8)

Given `D : SuccNuRel3Data R withPin`, constructs the degree-`0` cocycle `z = zJ - zX` in the
43-vertex comparison complex `nuCmpTotal R withPin` over `p1LocU R withPin` by adjusting `D.rel3`
and `D.rel3S` with `rm1HDiff1`, `rm1HDiff0`, and `nuJX`, applies
`exists_rm1_solution_of_cocycle` (killing all `E(1)` components via `isAcyclic_kInf` and
`kronO2E2InfInv`) to extract `SuccGammaData R withPin D`, and plugs the result into `mkSuccNuFull`
(and `succNuFullForget` for `withPin = true`).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

section XRel3

variable (R : Type) [CommRing R] {withPin : Bool}

/-- `P(-1)₁ → E` component of `X ∘ rel3` (`k = 0, 1`, deg `-1`, `4 ⟶ 0`). -/
def xRel3 (k : Fin 2) : pathAlgebra R (P1V withPin) :=
  xP R * ar3 R k

/-- `P(-1)₀ → E` component of `X ∘ rel3S` (`k : Fin 3`, `p : Fin 3`, deg `-2 - p0Deg p`). -/
def xRel3S (k p : Fin 3) : pathAlgebra R (P1V withPin) :=
  match k.1, p.1 with
  | 0, 0 => pA R (.rel3S 0) rfl
  | 0, 2 => -ar3 R 0
  | 1, 0 => pA R (.rel3S 1) rfl
  | 1, 2 => ar3 R 1
  | 2, 0 => pA R (.rel3S 2) rfl
  | 2, 2 => ah1 R * avR R 3
  | _, _ => 0

lemma xRel3_spec (k : Fin 2) : HasSpec (withPin := withPin) R 0 4 (-1) (xRel3 R k) :=
  (c0_xP R).spec.mul (HasSpec.ofLabel R (.rel3 k) rfl)

lemma xRel3S_spec (k p : Fin 3) :
    HasSpec R (P1V.of withPin (p0Base p)) (P1V.of withPin 4) (-2 - p0Deg p) (xRel3S R k p) := by
  fin_cases k <;> fin_cases p <;> dsimp only [xRel3S, p0Base, p0Deg] <;> first
    | exact HasSpec.zero R
    | exact HasSpec.ofLabel R (.rel3S _) rfl
    | exact (HasSpec.ofLabel R (.rel3 0) rfl).neg
    | exact HasSpec.ofLabel R (.rel3 1) rfl
    | exact (c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 2 3) rfl)

lemma d_xRel3 (k : Fin 2) :
    dP1 (withPin := withPin) R (xRel3 R k) =
      xP R * ah1 R * xNu1 R k.castSucc - (if k = 0 then xP R * aM R else 0) := by
  fin_cases k
  · unfold xRel3 xNu1
    rw [dP1_mul_deg0 R (c0_xP R).spec (c0_xP R).closed, dP1_pA]
    simp [p1LabelBoundary, mul_sub, mul_assoc]
  · unfold xRel3 xNu1
    rw [dP1_mul_deg0 R (c0_xP R).spec (c0_xP R).closed, dP1_pA]
    simp [p1LabelBoundary, mul_assoc]

lemma d_xRel3S (k p : Fin 3) :
    dP1 (withPin := withPin) R (xRel3S R k p) =
      match k.1, p.1 with
      | 0, 0 => yP R * ar3 R 0 - (ah0 R * av R 0 + xP R * ah1 R * avR R 0 - aMR R false)
      | 0, 2 => -(ah1 R * xR R * av R 0 - aM R)
      | 1, 0 => xP R * ar3 R 0 - yP R * ar3 R 1 - (-(ah0 R * av R 1) + xP R * ah1 R * avR R 1 - aMR R true)
      | 1, 2 => ah1 R * xR R * av R 1
      | 2, 0 => xP R * ar3 R 1 - (-(ah0 R * av R 2) + xP R * ah1 R * avR R 2 + yP R * ah1 R * avR R 3)
      | 2, 2 => ah1 R * (xR R * av R 2)
      | _, _ => 0 := by
  fin_cases k <;> fin_cases p <;> simp only [xRel3S, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] <;> first
    | exact map_zero _
    | (rw [dP1_pA]; rfl)
    | (rw [map_neg, dP1_pA]; rfl)
    | (rw [dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_pA]; rfl)

end XRel3

section Gamma

variable (R : Type) [CommRing R] {withPin : Bool}

private lemma p1U_zero' : p1U (withPin := withPin) R 0 = 0 :=
  (p1LocUHom R withPin).toAlgebraHom.map_zero

private lemma p1U_neg' (x : pathAlgebra R (P1V withPin)) : p1U R (-x) = -p1U R x :=
  (p1LocUHom R withPin).toAlgebraHom.map_neg x

private lemma p1U_add' (x y : pathAlgebra R (P1V withPin)) : p1U R (x + y) = p1U R x + p1U R y :=
  (p1LocUHom R withPin).toAlgebraHom.map_add x y

private lemma p1U_sub' (x y : pathAlgebra R (P1V withPin)) : p1U R (x - y) = p1U R x - p1U R y :=
  (p1LocUHom R withPin).toAlgebraHom.map_sub x y

private lemma p1U_zsmul' (z : ℤ) (x : pathAlgebra R (P1V withPin)) : p1U R (z • x) = z • p1U R x :=
  map_zsmul (p1LocUHom R withPin).toAlgebraHom z x

private lemma p1U_sum' {α : Type*} (s : Finset α) (g : α → pathAlgebra R (P1V withPin)) :
    p1U R (∑ a ∈ s, g a) = ∑ a ∈ s, p1U R (g a) :=
  map_sum (p1LocUHom R withPin).toAlgebraHom g s

private lemma p1U_d' (x : pathAlgebra R (P1V withPin)) :
    (p1LocU R withPin).d (p1U R x) = p1U R (dP1 R x) :=
  ((p1LocUHom R withPin).map_d x).symm

private lemma uOf_zero' : uOf R (0 : SMat (withPin := withPin) R) = 0 :=
  (sToUHom R).toAlgebraHom.map_zero

private lemma sum_succIdx' {M : Type*} [AddCommMonoid M] (f : SuccIdx → M) :
    ∑ l : SuccIdx, f l =
      f .p0x + f .p0y + f .p0r + f .p1 +
      f (.r0a 0) + f (.r0a 1) + f (.r0b 0) + f (.r0b 1) +
        f (.r0c 0) + f (.r0c 1) + f (.r0c 2) + f .r0q +
      f (.r1a 0) + f (.r1a 1) + f (.r1a 2) + f (.r1b 0) + f (.r1b 1) + f (.r1b 2) +
        f (.r1c 0) + f (.r1c 1) + f (.r1c 2) + f (.r1c 3) + f .r1q +
      f .e + f .h + f .q0 + f .q1r + f .q1x + f .q1y := by
  change SuccIdx.all.toFinset.sum f = _
  rw [List.sum_toFinset _ SuccIdx.nodup_all]
  simp only [SuccIdx.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

private lemma sum_rm1EIdx' {M : Type*} [AddCommMonoid M] (f : Rm1EIdx → M) :
    ∑ i : Rm1EIdx, f i =
      f .p0x + f .p0y + f .p0r + f .p1 +
      f .r0x + f .r0y + f .r0r + f .r1 +
      f (.e0 0) + f (.e0 1) + f (.e1 0) + f (.e1 1) + f (.e1 2) := by
  change Rm1EIdx.all.toFinset.sum f = _
  rw [List.sum_toFinset _ Rm1EIdx.nodup_all]
  simp only [Rm1EIdx.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

private lemma val_sDU_col {m : ℤ} {M : SMatU R withPin}
    (hM : M ∈ TwistEnd.gr (p1SuccDataU R withPin) m) (j : SuccIdx) :
    TwistEnd.val _ (sDU R M) j .e =
      (∑ i : SuccIdx, p1U R (p1SuccDelta R withPin j i) * TwistEnd.val _ M i .e) +
      (j.deg.negOnePow : ℤ) • (p1LocU R withPin).d (TwistEnd.val _ M j .e) := by
  have h := TwistEnd.val_dLin_homog (p1SuccDataU R withPin) hM j .e
  have h0 : ∑ i : SuccIdx, TwistEnd.val (p1SuccDataU R withPin) M j i *
      (p1SuccDataU R withPin).δ i .e = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have : p1SuccDelta R withPin i .e = 0 := by cases i <;> rfl
      change _ * p1U R (p1SuccDelta R withPin i .e) = 0
      rw [this, p1U_zero', mul_zero]
  rw [h, h0, smul_zero, sub_zero]; rfl

private lemma sDU_uOf (M : SMat (withPin := withPin) R) :
    sDU R (uOf R M) = uOf R (sD R M) :=
  ((sToUHom R).map_d M).symm

private lemma uOf_mem {m : ℤ} {M : SMat (withPin := withPin) R}
    (hM : M ∈ TwistEnd.gr (p1SuccData R withPin) m) :
    uOf R M ∈ TwistEnd.gr (p1SuccDataU R withPin) m :=
  (sToUHom R).map_grading m M hM

private lemma uOf_mul (M N : SMat (withPin := withPin) R) :
    uOf R (M * N) = uOf R M * uOf R N :=
  (sToUHom R).toAlgebraHom.map_mul M N

private lemma uOf_add (M N : SMat (withPin := withPin) R) :
    uOf R (M + N) = uOf R M + uOf R N :=
  (sToUHom R).toAlgebraHom.map_add M N

private lemma uOf_sub (M N : SMat (withPin := withPin) R) :
    uOf R (M - N) = uOf R M - uOf R N :=
  (sToUHom R).toAlgebraHom.map_sub M N

private lemma sDU_mul0 {M N : SMatU R withPin}
    (hM : M ∈ TwistEnd.gr (p1SuccDataU R withPin) 0) :
    sDU R (M * N) = sDU R M * N + M * sDU R N := by
  have h := DGA.leibniz_left (TwistEnd.dga (p1SuccDataU R withPin)) hM N
  change sDU R (M * N) = sDU R M * N + ((0 : ℤ).negOnePow : ℤ) • (M * sDU R N) at h
  rwa [Int.negOnePow_zero, Units.val_one, one_smul] at h

private lemma sDU_mul_m1 {M N : SMatU R withPin}
    (hM : M ∈ TwistEnd.gr (p1SuccDataU R withPin) (-1)) :
    sDU R (M * N) = sDU R M * N - M * sDU R N := by
  have h := DGA.leibniz_left (TwistEnd.dga (p1SuccDataU R withPin)) hM N
  change sDU R (M * N) = sDU R M * N + ((-1 : ℤ).negOnePow : ℤ) • (M * sDU R N) at h
  rwa [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul,
    ← sub_eq_add_neg] at h

private lemma sDU_mul_m2 {M N : SMatU R withPin}
    (hM : M ∈ TwistEnd.gr (p1SuccDataU R withPin) (-2)) :
    sDU R (M * N) = sDU R M * N + M * sDU R N := by
  have h := DGA.leibniz_left (TwistEnd.dga (p1SuccDataU R withPin)) hM N
  change sDU R (M * N) = sDU R M * N + ((-2 : ℤ).negOnePow : ℤ) • (M * sDU R N) at h
  rwa [show ((-2 : ℤ).negOnePow : ℤ) = 1 by decide, one_smul] at h

private lemma val_uOf_sSingle_mul {a b j : SuccIdx} {x : pathAlgebra R (P1V withPin)} {d : ℤ}
    (hx : HasSpec R (P1V.of withPin a.base) (P1V.of withPin b.base) d x) (M : SMatU R withPin) :
    TwistEnd.val (p1SuccDataU R withPin) (uOf R (sSingle R a b x) * M) j .e =
      if j = a then p1U R x * TwistEnd.val _ M b .e else 0 := by
  change ∑ l : SuccIdx, p1U R (sVal R (sSingle R a b x) j l) * TwistEnd.val _ M l .e = _
  rw [Finset.sum_eq_single b (fun l _ hl ↦ by
    rw [val_sSingle_spec R hx, ite_eq_right (fun ⟨_, h⟩ ↦ hl h),
      p1U_zero', zero_mul]) (by simp),
    val_sSingle_spec R hx]
  by_cases hja : j = a
  · subst hja; simp
  · simp [hja, p1U_zero']

private lemma val_uOf_mul_left (M : SMat (withPin := withPin) R) (N : SMatU R withPin) (j : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) (uOf R M * N) j .e =
      ∑ l : SuccIdx, p1U R (sVal R M j l) * TwistEnd.val _ N l .e := rfl

private lemma val_rm1CompH1_mul (N : SMatU R withPin) (f : Fin 3 → (p1LocU R withPin).A)
    (hf : ∀ a, f a = ∑ l : SuccIdx, p1U R (rm1J0 R a l) * TwistEnd.val _ N l .e) :
    TwistEnd.val (p1SuccDataU R withPin) (uOf R (rm1CompH1 R) * N) .p1 .e =
      ∑ a : Fin 3, p1U R (rm1H1 R a) * f a := by
  simp_rw [hf, Finset.mul_sum, ← mul_assoc, ← p1U_mul]
  rw [Finset.sum_comm, val_uOf_mul_left]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_mul, ← p1U_sum']
  congr 2
  unfold rm1CompH1 rm1CompP1R0
  rw [sVal_sum, Finset.sum_eq_single l (fun i _ hi ↦ by
    rw [val_sSingle, ite_eq_right fun ⟨_, h⟩ ↦ hi h.symm]) (by simp),
    val_sSingle, ite_eq_left ⟨rfl, rfl⟩, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hs := (rm1H1_spec (withPin := withPin) R a).mul (rm1J0_spec R a l)
  exact (congrArg (· * eP1 R l.base) hs.left).trans hs.right

private lemma d_sum_rm1H1_nuJX (D : SuccNuRel3Data R withPin) (k : Fin 3) :
    (p1LocU R withPin).d (∑ a : Fin 3, p1U R (rm1H1 R a) * nuJX D k a) =
      TwistEnd.val (p1SuccDataU R withPin) (uOf R (rm1CompH1 R) * (uOf R (succXR R) * D.nu k)) .p1 .e -
      p1U R (xP R * ah1 R) * nuJ1 D k := by
  let U := p1LocU R withPin
  have hterm : ∀ a : Fin 3, U.d (p1U R (rm1H1 R a) * nuJX D k a) =
      p1U R (∑ b : Fin 3, rm1H1 R b * rm1Delta0 R b a) * nuJX D k a +
      ((rm1Deg0 a).negOnePow : ℤ) • (p1U R (rm1H1 R a) * U.d (nuJX D k a)) := fun a ↦ by
    rw [DGA.leibniz_left U (p1U_mem R (rm1H1_spec R a).deg)]
    change (p1LocU R withPin).d (p1U R (rm1H1 R a)) * nuJX D k a +
      ((rm1Deg0 a).negOnePow : ℤ) • (p1U R (rm1H1 R a) * U.d (nuJX D k a)) = _
    rw [p1U_d', d_rm1H1]
  rw [map_sum]
  change ∑ a : Fin 3, U.d (p1U R (rm1H1 R a) * nuJX D k a) = _
  simp_rw [hterm, Finset.sum_add_distrib, p1U_sum',
    Finset.sum_mul, p1U_mul, mul_assoc]
  rw [Finset.sum_comm (f := fun a b ↦ p1U R (rm1H1 R b) * (p1U R (rm1Delta0 R b a) * nuJX D k a))]
  simp_rw [← Finset.mul_sum, ← mul_smul_comm, ← Finset.sum_add_distrib, ← mul_add]
  have hd_jx : ∀ a : Fin 3,
      (∑ b : Fin 3, p1U R (rm1Delta0 R a b) * nuJX D k b) +
        ((rm1Deg0 a).negOnePow : ℤ) • U.d (nuJX D k a) =
      (∑ l : SuccIdx, p1U R (rm1J0 R a l) * TwistEnd.val _ (uOf R (succXR R) * D.nu k) l .e) -
      p1U R (rm1XR0 R a) * nuJ1 D k := by
    intro a
    unfold nuJX nuJ1
    rw [map_sum]
    have hdj : ∀ l : SuccIdx, U.d (p1U R (rm1JX R a l) * TwistEnd.val _ (D.nu k) l .e) =
        p1U R (dP1 R (rm1JX R a l)) * TwistEnd.val _ (D.nu k) l .e +
        ((-1 + l.deg - rm1Deg0 a).negOnePow : ℤ) •
          (p1U R (rm1JX R a l) * U.d (TwistEnd.val _ (D.nu k) l .e)) := fun l ↦ by
      rw [DGA.leibniz_left U (p1U_mem R (rm1JX_spec R a l).deg), show U.d (p1U R (rm1JX R a l)) = p1U R (dP1 R (rm1JX R a l)) from p1U_d' R _]
    have hnu : ∀ l : SuccIdx, (l.deg.negOnePow : ℤ) • U.d (TwistEnd.val _ (D.nu k) l .e) =
        -(∑ i : SuccIdx, p1U R (p1SuccDelta R withPin l i) * TwistEnd.val _ (D.nu k) i .e) := fun l ↦ by
      have h := congrArg (TwistEnd.val (p1SuccDataU R withPin) · l .e) (D.d_nu k)
      rw [val_sDU_col R (D.nu_mem k) l, val_u_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    simp_rw [hdj, Finset.smul_sum, smul_add, smul_smul, ← smul_mul_assoc]
    have hsgn : ∀ l : SuccIdx, ((rm1Deg0 a).negOnePow : ℤ) * ((-1 + l.deg - rm1Deg0 a).negOnePow : ℤ) =
        -(l.deg.negOnePow : ℤ) := fun l ↦ by
      rw [← Units.val_mul, ← Int.negOnePow_add,
        show rm1Deg0 a + (-1 + l.deg - rm1Deg0 a) = l.deg + -1 by ring,
        Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
    simp_rw [hsgn, neg_smul, neg_mul, smul_mul_assoc, ← mul_smul_comm, hnu, mul_neg, neg_neg, Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    simp_rw [Finset.sum_comm (f := fun b l ↦ p1U R (rm1Delta0 R a b) * (p1U R (rm1JX R b l) * TwistEnd.val _ (D.nu k) l .e))]
    -- Align the `rm1JX * p1SuccDelta` sum by swapping `l` and `i`.
    rw [Finset.sum_comm (f := fun l i ↦ p1U R (rm1JX R a l) * (p1U R (p1SuccDelta R withPin l i) * TwistEnd.val _ (D.nu k) i .e))]
    simp_rw [← add_assoc, ← Finset.sum_add_distrib, ← mul_assoc, ← p1U_mul, ← Finset.sum_mul]
    have hxr_sum : ∑ l : SuccIdx, p1U R (rm1J0 R a l) * TwistEnd.val _ (uOf R (succXR R) * D.nu k) l .e =
        ∑ i : SuccIdx, (∑ l : SuccIdx, p1U R (rm1J0 R a l) * p1U R (sVal R (succXR R) l i)) *
          TwistEnd.val _ (D.nu k) i .e := by
      simp_rw [val_uOf_mul_left, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    rw [hxr_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_smul_comm, ← smul_mul_assoc, ← add_mul, ← sub_mul, ← p1U_mul,
      ← p1U_zsmul', ← p1U_sum', ← p1U_add', ← p1U_sub']
    rw [← p1U_zsmul', ← p1U_sum', ← p1U_add', ← p1U_add']
    exact congrArg (fun x ↦ p1U R x * TwistEnd.val _ (D.nu k) i .e) (d_rm1JX R a i)
  simp_rw [hd_jx, mul_sub, Finset.sum_sub_distrib]
  apply congrArg₂ (· - ·)
  · exact (val_rm1CompH1_mul R _ _ (fun _ ↦ rfl)).symm
  · rw [Fin.sum_univ_three]
    simp only [rm1H1, rm1XR0, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, one_ne_zero, show (2 : ℕ) ≠ 0 by decide,
      p1U_zero', mul_zero, zero_mul, add_zero]
    rw [(nuJ1_cut R (D := D) k).1, p1U_mul, mul_assoc]

/-- Adjusted `rel3` in `SMatU` subtracting the `rm1HDiff1` homotopy. -/
def r3Adj (D : SuccNuRel3Data R withPin) (k : Fin 2) : SMatU R withPin :=
  D.rel3 k - uOf R (rm1HDiff1 R) * uOf R (succXR R) * D.nu k.castSucc

/-- Adjusted `rel3S` in `SMatU` subtracting the `rm1HDiff0`/`rm1HDiff1` homotopies. -/
def r3SAdj (D : SuccNuRel3Data R withPin) (k : Fin 3) : SMatU R withPin :=
  match k.1 with
  | 0 => D.rel3S 0 + uOf R (rm1HDiff0 R) * D.nu 0 + uOf R (succXP R) * uOf R (rm1HDiff1 R) * D.nuR 0
  | 1 => D.rel3S 1 - uOf R (rm1HDiff0 R) * D.nu 1 + uOf R (succXP R) * uOf R (rm1HDiff1 R) * D.nuR 1
  | _ => D.rel3S 2 - uOf R (rm1HDiff0 R) * D.nu 2 + uOf R (succXP R) * uOf R (rm1HDiff1 R) * D.nuR 2 +
      uOf R (succYP R) * uOf R (rm1HDiff1 R) * D.nuR 3

private lemma r3Adj_mem (D : SuccNuRel3Data R withPin) (k : Fin 2) :
    r3Adj R D k ∈ TwistEnd.gr (p1SuccDataU R withPin) (-1) := by
  refine Submodule.sub_mem _ (D.rel3_mem k) ?_
  have h1 : uOf R (rm1HDiff1 (withPin := withPin) R) * uOf R (succXR R) ∈ TwistEnd.gr (p1SuccDataU R withPin) (-1) := by
    simpa using SetLike.mul_mem_graded (uOf_mem R (rm1HDiff1_mem R)) (uOf_mem R (succXR_mem R))
  have h2 := SetLike.mul_mem_graded h1 (D.nu_mem k.castSucc)
  simpa using h2

private lemma r3SAdj_mem (D : SuccNuRel3Data R withPin) (k : Fin 3) :
    r3SAdj R D k ∈ TwistEnd.gr (p1SuccDataU R withPin) (-2) := by
  have h0 : ∀ j, uOf R (rm1HDiff0 (withPin := withPin) R) * D.nu j ∈ TwistEnd.gr (p1SuccDataU R withPin) (-2) := fun j ↦ by
    simpa using SetLike.mul_mem_graded (uOf_mem R (rm1HDiff0_mem R)) (D.nu_mem j)
  have hx : ∀ j, uOf R (succXP (withPin := withPin) R) * uOf R (rm1HDiff1 R) * D.nuR j ∈ TwistEnd.gr (p1SuccDataU R withPin) (-2) := fun j ↦ by
    have h1 : uOf R (succXP (withPin := withPin) R) * uOf R (rm1HDiff1 R) ∈ TwistEnd.gr (p1SuccDataU R withPin) (-1) := by
      simpa using SetLike.mul_mem_graded (uOf_mem R (succXP_mem R)) (uOf_mem R (rm1HDiff1_mem R))
    simpa using SetLike.mul_mem_graded h1 (D.nuR_mem j)
  have hy : ∀ j, uOf R (succYP (withPin := withPin) R) * uOf R (rm1HDiff1 R) * D.nuR j ∈ TwistEnd.gr (p1SuccDataU R withPin) (-2) := fun j ↦ by
    have h1 : uOf R (succYP (withPin := withPin) R) * uOf R (rm1HDiff1 R) ∈ TwistEnd.gr (p1SuccDataU R withPin) (-1) := by
      simpa using SetLike.mul_mem_graded (uOf_mem R (succYP_mem R)) (uOf_mem R (rm1HDiff1_mem R))
    simpa using SetLike.mul_mem_graded h1 (D.nuR_mem j)
  fin_cases k <;> dsimp only [r3SAdj]
  · exact Submodule.add_mem _ (Submodule.add_mem _ (D.rel3S_mem 0) (h0 0)) (hx 0)
  · exact Submodule.add_mem _ (Submodule.sub_mem _ (D.rel3S_mem 1) (h0 1)) (hx 1)
  · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (D.rel3S_mem 2) (h0 2)) (hx 2)) (hy 3)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
private lemma sDU_r3SAdj (D : SuccNuRel3Data R withPin) (k : Fin 3) :
    sDU R (r3SAdj R D k) =
      match k.1 with
      | 0 => uOf R (succYP R) * r3Adj R D 0 -
          (uOf R (rm1CompH0 R) * D.nu 0 + uOf R (succXP R) * uOf R (rm1CompH1 R) * D.nuR 0 - uOf R (succMR R false))
      | 1 => uOf R (succXP R) * r3Adj R D 0 - uOf R (succYP R) * r3Adj R D 1 -
          (-(uOf R (rm1CompH0 R) * D.nu 1) + uOf R (succXP R) * uOf R (rm1CompH1 R) * D.nuR 1 - uOf R (succMR R true))
      | _ => uOf R (succXP R) * r3Adj R D 1 -
          (-(uOf R (rm1CompH0 R) * D.nu 2) + uOf R (succXP R) * uOf R (rm1CompH1 R) * D.nuR 2 +
            uOf R (succYP R) * uOf R (rm1CompH1 R) * D.nuR 3) := by
  have hd_h0 : ∀ j, sDU R (uOf R (rm1HDiff0 (withPin := withPin) R) * D.nu j) =
      uOf R (sD R (rm1HDiff0 R)) * D.nu j := fun j ↦ by
    rw [sDU_mul_m2 R (uOf_mem R (rm1HDiff0_mem R)), sDU_uOf, D.d_nu j, mul_zero, add_zero]
  have hd_xph1 : ∀ j, sDU R (uOf R (succXP (withPin := withPin) R) * uOf R (rm1HDiff1 R) * D.nuR j) =
      uOf R (succXP R) * uOf R (sD R (rm1HDiff1 R)) * D.nuR j -
      uOf R (succXP R) * uOf R (rm1HDiff1 R) * sDU R (D.nuR j) := fun j ↦ by
    have hm : uOf R (succXP (withPin := withPin) R) * uOf R (rm1HDiff1 R) ∈ TwistEnd.gr _ (-1) := by
      simpa using SetLike.mul_mem_graded (uOf_mem R (succXP_mem R)) (uOf_mem R (rm1HDiff1_mem R))
    rw [sDU_mul_m1 R hm, sDU_mul0 R (uOf_mem R (succXP_mem R)), sDU_uOf, sDU_uOf, sD_succXP,
      uOf_zero', zero_mul, zero_add]
  have hd_yph1 : ∀ j, sDU R (uOf R (succYP (withPin := withPin) R) * uOf R (rm1HDiff1 R) * D.nuR j) =
      uOf R (succYP R) * uOf R (sD R (rm1HDiff1 R)) * D.nuR j -
      uOf R (succYP R) * uOf R (rm1HDiff1 R) * sDU R (D.nuR j) := fun j ↦ by
    have hm : uOf R (succYP (withPin := withPin) R) * uOf R (rm1HDiff1 R) ∈ TwistEnd.gr _ (-1) := by
      simpa using SetLike.mul_mem_graded (uOf_mem R (succYP_mem R)) (uOf_mem R (rm1HDiff1_mem R))
    rw [sDU_mul_m1 R hm, sDU_mul0 R (uOf_mem R (succYP_mem R)), sDU_uOf, sDU_uOf, sD_succYP,
      uOf_zero', zero_mul, zero_add]
  have hh1 : uOf R (succH1 (withPin := withPin) R) = uOf R (rm1CompH1 R) + uOf R (sD R (rm1HDiff1 R)) := by
    rw [succH1_eq_rm1, uOf_add]
  have hh0 : uOf R (succH0 (withPin := withPin) R) = uOf R (rm1CompH0 R) +
      uOf R (succYP R) * uOf R (rm1HDiff1 R) * uOf R (succXR R) -
      uOf R (succXP R) * uOf R (rm1HDiff1 R) * uOf R (succYR R) +
      uOf R (sD R (rm1HDiff0 R)) := by
    rw [succH0_eq_rm1, uOf_add, uOf_sub, uOf_add, uOf_mul, uOf_mul, uOf_mul, uOf_mul]
  have sdu_add : ∀ A B : SMatU R withPin, sDU R (A + B) = sDU R A + sDU R B := map_add _
  have sdu_sub : ∀ A B : SMatU R withPin, sDU R (A - B) = sDU R A - sDU R B := map_sub _
  have hr0 : ∀ {A : Type} [Ring A] (YP XP XR YR H0 H1 D1 SD1 SD0 MR0 R0 N0 NR0 : A),
      YP * R0 - ((H0 + YP * D1 * XR - XP * D1 * YR + SD0) * N0 + XP * (H1 + SD1) * NR0 - MR0) +
        SD0 * N0 + (XP * SD1 * NR0 - XP * D1 * (YR * N0)) =
      YP * (R0 - D1 * XR * N0) - (H0 * N0 + XP * H1 * NR0 - MR0) := by
    intro A _; intros; simp only [sub_eq_add_neg, neg_add, neg_neg, mul_add, add_mul, mul_neg, neg_mul, mul_assoc]; abel
  have hr1 : ∀ {A : Type} [Ring A] (YP XP XR YR H0 H1 D1 SD1 SD0 MR1 R0 R1 N0 N1 NR1 : A),
      XP * R0 - YP * R1 - (-((H0 + YP * D1 * XR - XP * D1 * YR + SD0) * N1) + XP * (H1 + SD1) * NR1 - MR1) -
        SD0 * N1 + (XP * SD1 * NR1 - XP * D1 * (XR * N0 - YR * N1)) =
      XP * (R0 - D1 * XR * N0) - YP * (R1 - D1 * XR * N1) - (-(H0 * N1) + XP * H1 * NR1 - MR1) := by
    intro A _; intros; simp only [sub_eq_add_neg, neg_add, neg_neg, mul_add, add_mul, mul_neg, neg_mul, mul_assoc]; abel
  have hr2 : ∀ {A : Type} [Ring A] (YP XP XR YR H0 H1 D1 SD1 SD0 R1 N1 N2 NR2 NR3 : A),
      XP * R1 - (-((H0 + YP * D1 * XR - XP * D1 * YR + SD0) * N2) + XP * (H1 + SD1) * NR2 + YP * (H1 + SD1) * NR3) -
        SD0 * N2 + (XP * SD1 * NR2 - XP * D1 * (XR * N1 - YR * N2)) +
        (YP * SD1 * NR3 - YP * D1 * (XR * N2)) =
      XP * (R1 - D1 * XR * N1) - (-(H0 * N2) + XP * H1 * NR2 + YP * H1 * NR3) := by
    intro A _; intros; simp only [sub_eq_add_neg, neg_add, neg_neg, mul_add, add_mul, mul_neg, neg_mul, mul_assoc]; abel
  letI : Ring (SMatU R withPin) := (TwistEnd.dga (p1SuccDataU R withPin)).ring
  fin_cases k <;> simp only [r3SAdj, r3Adj, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  · rw [sdu_add, sdu_add, D.d_rel3S_0, hd_h0, hd_xph1, D.d_nuR0, hh1, hh0]
    exact @hr0 (SMatU R withPin) _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · rw [sdu_add, sdu_sub, D.d_rel3S_1, hd_h0, hd_xph1, D.d_nuR1, hh1, hh0]
    exact @hr1 (SMatU R withPin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · rw [sdu_add, sdu_add, sdu_sub, D.d_rel3S_2, hd_h0, hd_xph1, hd_yph1, D.d_nuR2, D.d_nuR3, hh1, hh0]
    exact @hr2 (SMatU R withPin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private lemma val_rm1CompH0_mul (D : SuccNuRel3Data R withPin) (k : Fin 3) (p : Fin 3) :
    TwistEnd.val (p1SuccDataU R withPin) (uOf R (rm1CompH0 R) * D.nu k) (p0Idx p) .e =
      (if p = 1 then ∑ a : Fin 3, p1U R (rm1H1 R a) * nuJX D k a else 0) -
      (if p = 0 then ∑ a : Fin 3, p1U R (rm1H1 R a) * nuJY D k a else 0) +
      p1U R (rm1H0 R p) * nuJ1 D k := by
  have hterm3 : TwistEnd.val (p1SuccDataU R withPin) (uOf R (rm1CompP0R1 R (rm1H0 R) (rm1J1 R)) * D.nu k) (p0Idx p) .e =
      p1U R (rm1H0 R p) * nuJ1 D k := by
    rw [val_uOf_mul_left, nuJ1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← mul_assoc, ← p1U_mul]; congr 2
    unfold rm1CompP0R1; rw [sVal_sum]
    rw [Finset.sum_eq_single p (fun q _ hq ↦ by
      rw [sVal_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [val_sSingle, ite_eq_right fun ⟨h, _⟩ ↦ hq (by fin_cases p <;> fin_cases q <;> first | rfl | cases h)]) (by simp),
      sVal_sum, Finset.sum_eq_single l (fun i _ hi ↦ by
        rw [val_sSingle, ite_eq_right fun ⟨_, h⟩ ↦ hi h.symm]) (by simp), val_sSingle, ite_eq_left ⟨rfl, rfl⟩]
    have hs := (rm1H0_spec (withPin := withPin) R p).mul (rm1J1_spec R l)
    fin_cases p <;> exact (congrArg (· * eP1 R l.base) hs.left).trans hs.right
  have h_ex (M : SMat (withPin := withPin) R) (a : Fin 3) (s : SuccIdx)
      (g : Fin 3 → SuccIdx → pathAlgebra R (P1V withPin)) (hs_idx : s = p0Idx a) (hs_base : s.base = 0)
      (hg : ∀ c l, HasSpec R (P1V.of withPin (rm1Base0 c)) (P1V.of withPin l.base) (-1 + l.deg - rm1Deg0 c) (g c l))
      (f : Fin 3 → (p1LocU R withPin).A) (hf : ∀ c, f c = ∑ l, p1U R (g c l) * TwistEnd.val _ (D.nu k) l .e)
      (hM : M = sSingle R s .p1 (eP1 R 0) * rm1CompP1R0 R (rm1H1 R) g) :
      TwistEnd.val (p1SuccDataU R withPin) (uOf R M * D.nu k) (p0Idx p) .e =
        if p = a then ∑ c : Fin 3, p1U R (rm1H1 R c) * f c else 0 := by
    rw [hM, val_uOf_mul_left]
    by_cases hpa : p = a
    · subst hpa; rw [ite_eq_left rfl]
      simp_rw [hf, Finset.mul_sum, ← mul_assoc, ← p1U_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_mul, ← p1U_sum']; congr 2
      unfold rm1CompP1R0; subst hs_idx
      rw [Finset.mul_sum, sVal_sum]
      refine Finset.sum_eq_single l (fun i _ hi ↦ ?_) (by simp) |>.trans ?_
      · rw [sSingle_mul, ite_eq_left rfl, val_sSingle, ite_eq_right fun ⟨_, h⟩ ↦ hi h.symm]
      · rw [sSingle_mul, ite_eq_left rfl, val_sSingle, ite_eq_left ⟨rfl, rfl⟩, hs_base]
        have he1 : eP1 (withPin := withPin) R 0 * eP1 R SuccIdx.p1.base = eP1 R 0 := eP1_idem R 0
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hs := (rm1H1_spec (withPin := withPin) R c).mul (hg c l)
        rw [he1, mul_assoc (eP1 R 0), hs.left, hs.right, hs.left]
    · rw [ite_eq_right hpa]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have h0 : sVal R (sSingle R s .p1 (eP1 R 0) * rm1CompP1R0 R (rm1H1 R) g) (p0Idx p) l = 0 := by
        unfold rm1CompP1R0; subst hs_idx
        simp only [Finset.mul_sum, sSingle_mul, ↓reduceIte, sVal_sum]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [val_sSingle, ite_eq_right fun ⟨h, _⟩ ↦ hpa (by fin_cases p <;> fin_cases a <;> first | rfl | cases h)]
      rw [h0, p1U_zero', zero_mul]
  unfold rm1CompH0
  rw [uOf_add, uOf_sub, add_mul, sub_mul]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· - ·)
      (h_ex _ 1 .p0y (rm1JX R) rfl rfl (rm1JX_spec R) (nuJX D k) (fun _ ↦ rfl) rfl)
      (h_ex _ 0 .p0x (rm1JY R) rfl rfl (rm1JY_spec R) (nuJY D k) (fun _ ↦ rfl) rfl))
    hterm3

private lemma val_succXP_mul_e (M : SMatU R withPin) (p : Fin 3)
    (hcut : ∀ l, TwistEnd.val (p1SuccDataU R withPin) M l .e * 1 = TwistEnd.val _ M l .e) :
    TwistEnd.val (p1SuccDataU R withPin) (uOf R (succXP R) * M) (p0Idx p) .e =
      if p = 0 then TwistEnd.val _ M .p1 .e else 0 := by
  rw [succXP, val_uOf_sSingle_mul R (hs_eP1 R 0) M]
  by_cases hp : p = 0
  · subst hp; rw [ite_eq_left rfl, ite_eq_left rfl]; exact (M.cut .p1 .e).1
  · have hne : p0Idx p ≠ .p0x := fun h ↦ hp (by fin_cases p <;> first | rfl | cases h)
    rw [ite_eq_right hp, ite_eq_right hne]

private lemma val_succYP_mul_e (M : SMatU R withPin) (p : Fin 3) :
    TwistEnd.val (p1SuccDataU R withPin) (uOf R (succYP R) * M) (p0Idx p) .e =
      if p = 1 then TwistEnd.val _ M .p1 .e else 0 := by
  rw [succYP, val_uOf_sSingle_mul R (hs_eP1 R 0) M]
  by_cases hp : p = 1
  · subst hp; rw [ite_eq_left rfl, ite_eq_left rfl]; exact (M.cut .p1 .e).1
  · have hne : p0Idx p ≠ .p0y := fun h ↦ hp (by fin_cases p <;> first | rfl | cases h)
    rw [ite_eq_right hp, ite_eq_right hne]

private def r1IdxE (k : Fin 3) : NuCmpIdx :=
  ⟨(⟨9 + k.1, by omega⟩, .r1), by fin_cases k <;> rfl⟩

private def r0IdxE (k : Fin 4) (a : Fin 3) : NuCmpIdx :=
  ⟨(⟨5 + k.1, by omega⟩, match a.1 with | 0 => .r0x | 1 => .r0y | _ => .r0r),
    by fin_cases k <;> fin_cases a <;> rfl⟩

private def p0IdxE (k p : Fin 3) : NuCmpIdx :=
  ⟨(⟨k.1, by omega⟩, match p.1 with | 0 => .p0x | 1 => .p0y | _ => .p0r),
    by fin_cases k <;> fin_cases p <;> rfl⟩

private def p1IdxE (k : Fin 2) : NuCmpIdx :=
  ⟨(⟨3 + k.1, by omega⟩, .p1), by fin_cases k <;> rfl⟩

private lemma nuCmp_sum_nonE (x : NuCmpIdx → (p1LocU R withPin).A)
    (hxE : ∀ q : NuCmpIdx, q.1.2.isE = true → x q = 0)
    (p : NuCmpIdx) (qs : List NuCmpIdx) (hnd : qs.Nodup)
    (hz : ∀ q : NuCmpIdx, q.1.2.isE = false → q ∉ qs → (nuCmpTotal R withPin).δ p q = 0) :
    ∑ q : NuCmpIdx, (push (p1LocUHom R withPin) (nuCmpTotal R withPin)).δ p q * x q =
      (qs.map fun q ↦ p1U R ((nuCmpTotal R withPin).δ p q) * x q).sum := by
  rw [← List.sum_toFinset _ hnd]
  refine (Finset.sum_subset (fun _ _ ↦ Finset.mem_univ _) fun q _ hq ↦ ?_).symm
  rw [List.mem_toFinset] at hq
  by_cases hE : q.1.2.isE = true
  · rw [hxE q hE, mul_zero]
  · change (p1LocUHom R withPin).toAlgebraHom ((nuCmpTotal R withPin).δ p q) * x q = 0
    have h0A : (p1LocUHom R withPin).toAlgebraHom (0 : (p1Alg R withPin).A) = 0 :=
      (p1LocUHom R withPin).toAlgebraHom.map_zero
    rw [hz q (Bool.eq_false_iff.mpr hE) hq, h0A, zero_mul]

private lemma d_nuCmp_r0 (x : (module (push (p1LocUHom R withPin) (nuCmpTotal R withPin))).M)
    (hxE : ∀ q : NuCmpIdx, q.1.2.isE = true → ent _ x q = 0)
    (k : Fin 4) (c : Fin 3) :
    ent _ ((module (push (p1LocUHom R withPin) (nuCmpTotal R withPin))).d x) (r0IdxE k c) =
      -((∑ b : Fin 3, p1U R (rm1Delta0 R c b) * ent _ x (r0IdxE k b)) +
        ((rm1Deg0 c).negOnePow : ℤ) • (p1LocU R withPin).d (ent _ x (r0IdxE k c))) +
      rm1KronDiff R (fun j ↦ ent _ x (r1IdxE j)) k c := by
  let T := push (p1LocUHom R withPin) (nuCmpTotal R withPin)
  rw [ent_d]
  have hs : ∑ q : NuCmpIdx, T.δ (r0IdxE k c) q * ent T x q =
      -(∑ b : Fin 3, p1U R (rm1Delta0 R c b) * ent T x (r0IdxE k b)) +
      rm1KronDiff R (fun j ↦ ent T x (r1IdxE j)) k c := by
    rw [nuCmp_sum_nonE R (ent T x) hxE (r0IdxE k c)
      [r0IdxE k 2, r1IdxE 0, r1IdxE 1, r1IdxE 2] (by fin_cases k <;> decide)]
    · have h0 := p1U_zero' (R := R) (withPin := withPin)
      have hneg := p1U_neg' (R := R) (withPin := withPin)
      have h0_A : (p1LocUHom R withPin).toAlgebraHom (0 : (p1Alg R withPin).A) = 0 :=
        (p1LocUHom R withPin).toAlgebraHom.map_zero
      have hneg_A : ∀ a : (p1Alg R withPin).A, (p1LocUHom R withPin).toAlgebraHom (-a) =
          -(p1LocUHom R withPin).toAlgebraHom a := (p1LocUHom R withPin).toAlgebraHom.map_neg
      have hadd_A : ∀ a b : (p1Alg R withPin).A, (p1LocUHom R withPin).toAlgebraHom (a + b) =
          (p1LocUHom R withPin).toAlgebraHom a + (p1LocUHom R withPin).toAlgebraHom b :=
        (p1LocUHom R withPin).toAlgebraHom.map_add
      have hzsm_A : ∀ (z : ℤ) (a : (p1Alg R withPin).A), (p1LocUHom R withPin).toAlgebraHom (z • a) =
          z • (p1LocUHom R withPin).toAlgebraHom a := fun z a ↦ map_zsmul (p1LocUHom R withPin).toAlgebraHom z a
      have hp_eq : ∀ a : pathAlgebra R (P1V withPin), p1U R a = (p1LocUHom R withPin).toAlgebraHom a := fun _ ↦ rfl
      fin_cases k <;> fin_cases c <;>
        (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_three,
           r0IdxE, r1IdxE, rm1Delta0, rm1KronDiff, rm1XR0, rm1YR0, Fin.isValue, Fin.val_zero,
           Fin.val_one, Fin.val_two, nuCmpTotal, induceSlot, nuCmpSlotData, nuCmpSlotMat,
           T, push, eVal_neg, eVal_zero, eVal_mkEMat, rm1EXR, rm1EYR, rm1EXRVal, rm1EYRVal,
           Fin.reduceFinMk, Fin.reduceEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte,
           show (5 : Fin 12).1 = 5 from rfl, show (6 : Fin 12).1 = 6 from rfl,
           show (7 : Fin 12).1 = 7 from rfl, show (8 : Fin 12).1 = 8 from rfl,
           show (9 : Fin 12).1 = 9 from rfl, show (10 : Fin 12).1 = 10 from rfl,
           show (11 : Fin 12).1 = 11 from rfl];
         simp only [rm1EData, rm1EDelta, rel3SlotDeg, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
           show (5 : Fin 12).1 = 5 from rfl, show (6 : Fin 12).1 = 6 from rfl,
           show (7 : Fin 12).1 = 7 from rfl, show (8 : Fin 12).1 = 8 from rfl,
           Int.negOnePow_one, Units.val_neg, Units.val_one, hp_eq,
           hadd_A, hzsm_A, hneg_A, h0_A,
           show (p1LocUHom R withPin).toAlgebraHom (0 : pathAlgebra R (P1V withPin)) = 0 from h0,
           show ∀ a : pathAlgebra R (P1V withPin), (p1LocUHom R withPin).toAlgebraHom (-a) = -(p1LocUHom R withPin).toAlgebraHom a from hneg];
         repeat (first | erw [hadd_A] | erw [hzsm_A] | erw [hneg_A] | erw [h0_A] | erw [h0] | erw [p1U_add'] | erw [p1U_zsmul'] | erw [p1U_neg'] | erw [p1U_zero']);
         try simp only [zero_mul, mul_zero, neg_mul, add_zero, zero_add,
           neg_one_zsmul, one_smul, smul_zero, neg_zero, neg_neg, sub_eq_add_neg];
         try abel)
    · intro ⟨⟨b, v⟩, hv⟩ hE hmem
      have h0_slot : ∀ {a : Fin 12}, a.1 = 5 + k.1 → b ≠ a → (b.1 < 9 ∨ 11 < b.1) →
          nuCmpSlotMat (withPin := withPin) R a b = 0 := by
        intro a ha _ hb; unfold nuCmpSlotMat; split <;> first | rfl | omega
      by_cases hbe : b = (r0IdxE k c).1.1
      · have hne2 : v ≠ .r0r := fun hv' ↦ hmem (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          left; exact Subtype.ext (Prod.ext (by subst hv'; exact hbe) hv'))
        have hba : (r0IdxE k c).1.1.1 = 5 + k.1 := by fin_cases k <;> fin_cases c <;> rfl
        have hm : nuCmpSlotMat (withPin := withPin) R (r0IdxE k c).1.1 b = 0 := by
          rw [hbe]; unfold nuCmpSlotMat; split <;> first | rfl | omega
        have hvr : v.vert = 2 := by rw [hv, hbe]; fin_cases k <;> fin_cases c <;> rfl
        have hd : rm1EDelta R withPin (r0IdxE k c).1.2 v = 0 := by
          cases v with
          | r0r => exact absurd rfl hne2
          | r0x | r0y => fin_cases c <;> rfl
          | e0 _ | e1 _ => simp [Rm1EIdx.isE] at hE
          | _ => simp [Rm1EIdx.vert] at hvr
        have hd_A : (rm1EData R withPin).δ (r0IdxE k c).1.2 v = 0 := hd
        change (if (r0IdxE k c).1.1 = b then
          ((rel3SlotDeg (r0IdxE k c).1.1).negOnePow : ℤ) • (rm1EData R withPin).δ (r0IdxE k c).1.2 v else 0) +
          TwistEnd.val (rm1EData R withPin) (nuCmpSlotMat R (r0IdxE k c).1.1 b) (r0IdxE k c).1.2 v = 0
        rw [hd_A, hm, smul_zero, ite_self]; exact add_zero (M := (p1Alg R withPin).A) 0
      · by_cases hb9 : 9 ≤ b.1 ∧ b.1 ≤ 11
        · have hb_cases : b = ⟨9, by decide⟩ ∨ b = ⟨10, by decide⟩ ∨ b = ⟨11, by decide⟩ := by
            rcases b with ⟨bv, hbv⟩; dsimp only at hb9
            obtain rfl | rfl | rfl : bv = 9 ∨ bv = 10 ∨ bv = 11 := by omega
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          have hvr : v.vert = 3 := by
            rw [hv]; rcases hb_cases with rfl | rfl | rfl <;> rfl
          have hvr1 : v = .r1 := by
            cases v with
            | r1 => rfl
            | e0 _ | e1 _ => simp [Rm1EIdx.isE] at hE
            | _ => simp [Rm1EIdx.vert] at hvr
          exfalso; apply hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          right
          rcases hb_cases with rfl | rfl | rfl
          · exact Or.inl (Subtype.ext (Prod.ext rfl hvr1))
          · exact Or.inr (Or.inl (Subtype.ext (Prod.ext rfl hvr1)))
          · exact Or.inr (Or.inr (Subtype.ext (Prod.ext rfl hvr1)))
        · have hm : nuCmpSlotMat (withPin := withPin) R (r0IdxE k c).1.1 b = 0 := by
            have hba : (r0IdxE k c).1.1.1 = 5 + k.1 := by fin_cases k <;> fin_cases c <;> rfl
            exact h0_slot hba hbe (by omega)
          change (if (r0IdxE k c).1.1 = b then _ else 0) +
            TwistEnd.val (rm1EData R withPin) (nuCmpSlotMat R (r0IdxE k c).1.1 b) (r0IdxE k c).1.2 v = 0
          rw [ite_eq_right (Ne.symm hbe), hm]; exact add_zero (M := (p1Alg R withPin).A) 0
  rw [hs]
  have hsgn : (sgn T (r0IdxE k c) : ℤ) = -((rm1Deg0 c).negOnePow : ℤ) := by
    fin_cases k <;> fin_cases c <;> rfl
  rw [hsgn, neg_smul]; abel

private lemma d_nuCmp_r1 (x : (module (push (p1LocUHom R withPin) (nuCmpTotal R withPin))).M)
    (hxE : ∀ q : NuCmpIdx, q.1.2.isE = true → ent _ x q = 0)
    (k : Fin 3) :
    ent _ ((module (push (p1LocUHom R withPin) (nuCmpTotal R withPin))).d x) (r1IdxE k) =
      (p1LocU R withPin).d (ent _ x (r1IdxE k)) := by
  let T := push (p1LocUHom R withPin) (nuCmpTotal R withPin)
  rw [ent_d]
  have hs : ∑ q : NuCmpIdx, T.δ (r1IdxE k) q * ent T x q = 0 := by
    rw [nuCmp_sum_nonE R (ent T x) hxE (r1IdxE k) [] (List.nodup_nil)]
    · rfl
    · intro ⟨⟨b, v⟩, hv⟩ hE _
      have ha : (r1IdxE k).1.1.1 ≥ 9 := by fin_cases k <;> decide
      have hm : nuCmpSlotMat (withPin := withPin) R (r1IdxE k).1.1 b = 0 := by
        unfold nuCmpSlotMat; split <;> first | rfl | omega
      have hd : rm1EDelta R withPin .r1 v = 0 := by
        cases v <;> first | rfl | simp [Rm1EIdx.isE] at hE
      have hd_A : (rm1EData R withPin).δ .r1 v = 0 := hd
      change (if (r1IdxE k).1.1 = b then
        ((rel3SlotDeg (r1IdxE k).1.1).negOnePow : ℤ) • (rm1EData R withPin).δ .r1 v else 0) +
        TwistEnd.val (rm1EData R withPin) (nuCmpSlotMat R (r1IdxE k).1.1 b) .r1 v = 0
      rw [hd_A, hm, smul_zero, ite_self]; exact add_zero (M := (p1Alg R withPin).A) 0
  rw [hs, zero_add, show (sgn T (r1IdxE k) : ℤ) = 1 from by fin_cases k <;> rfl, one_smul]

private lemma eVal_xph1' (u v : Rm1EIdx) :
    TwistEnd.val (rm1EData R withPin) (rm1EXP R * rm1EH1 R) u v =
      if u = .p0x then rm1EH1Val R .p1 v else 0 := by
  change ∑ i, eVal R (rm1EXP R) u i * eVal R (rm1EH1 R) i v = _
  rw [Finset.sum_eq_single .p1 (fun i _ hi ↦ by
    have : rm1EXPVal (withPin := withPin) R u i = 0 := by cases u <;> cases i <;> first | rfl | exact absurd rfl hi
    change rm1EXPVal R u i * _ = 0; rw [this, zero_mul]) (by simp)]
  by_cases hu : u = .p0x
  · subst hu; rw [ite_eq_left rfl]; exact (rm1EH1_spec R .p1 v).left
  · rw [ite_eq_right hu]
    have : rm1EXPVal (withPin := withPin) R u .p1 = 0 := by cases u <;> first | rfl | exact absurd rfl hu
    change rm1EXPVal R u .p1 * _ = 0; rw [this, zero_mul]

private lemma eVal_yph1' (u v : Rm1EIdx) :
    TwistEnd.val (rm1EData R withPin) (rm1EYP R * rm1EH1 R) u v =
      if u = .p0y then rm1EH1Val R .p1 v else 0 := by
  change ∑ i, eVal R (rm1EYP R) u i * eVal R (rm1EH1 R) i v = _
  rw [Finset.sum_eq_single .p1 (fun i _ hi ↦ by
    have : rm1EYPVal (withPin := withPin) R u i = 0 := by cases u <;> cases i <;> first | rfl | exact absurd rfl hi
    change rm1EYPVal R u i * _ = 0; rw [this, zero_mul]) (by simp)]
  by_cases hu : u = .p0y
  · subst hu; rw [ite_eq_left rfl]; exact (rm1EH1_spec R .p1 v).left
  · rw [ite_eq_right hu]
    have : rm1EYPVal (withPin := withPin) R u .p1 = 0 := by cases u <;> first | rfl | exact absurd rfl hu
    change rm1EYPVal R u .p1 * _ = 0; rw [this, zero_mul]

set_option maxHeartbeats 2400000 in
private lemma d_nuCmp_p0_sum (x : NuCmpIdx → (p1LocU R withPin).A)
    (hxE : ∀ q : NuCmpIdx, q.1.2.isE = true → x q = 0)
    (k p : Fin 3) :
    ∑ q : NuCmpIdx, (push (p1LocUHom R withPin) (nuCmpTotal R withPin)).δ (p0IdxE k p) q * x q =
      (∑ b : Fin 3, p1U R (p0Delta R p b) * x (p0IdxE k b)) +
      match k.1 with
      | 0 => -(if p = 1 then p1U R (eP1 R 0) * x (p1IdxE 0) else 0) +
          (if p = 0 then ∑ c : Fin 3, p1U R (rm1H1 R c) * x (r0IdxE 0 c) else 0) +
          p1U R (rm1H0 R p) * x (r1IdxE 0)
      | 1 => -(if p = 0 then p1U R (eP1 R 0) * x (p1IdxE 0) else 0) +
          (if p = 1 then p1U R (eP1 R 0) * x (p1IdxE 1) else 0) +
          (if p = 0 then ∑ c : Fin 3, p1U R (rm1H1 R c) * x (r0IdxE 1 c) else 0) -
          p1U R (rm1H0 R p) * x (r1IdxE 1)
      | _ => -(if p = 0 then p1U R (eP1 R 0) * x (p1IdxE 1) else 0) +
          (if p = 0 then ∑ c : Fin 3, p1U R (rm1H1 R c) * x (r0IdxE 2 c) else 0) +
          (if p = 1 then ∑ c : Fin 3, p1U R (rm1H1 R c) * x (r0IdxE 3 c) else 0) -
          p1U R (rm1H0 R p) * x (r1IdxE 2) := by
  have h0_A : (p1LocUHom R withPin).toAlgebraHom (0 : (p1Alg R withPin).A) = 0 :=
    (p1LocUHom R withPin).toAlgebraHom.map_zero
  have hneg_A : ∀ a : (p1Alg R withPin).A, (p1LocUHom R withPin).toAlgebraHom (-a) =
      -(p1LocUHom R withPin).toAlgebraHom a := (p1LocUHom R withPin).toAlgebraHom.map_neg
  have hadd_A : ∀ a b : (p1Alg R withPin).A, (p1LocUHom R withPin).toAlgebraHom (a + b) =
      (p1LocUHom R withPin).toAlgebraHom a + (p1LocUHom R withPin).toAlgebraHom b :=
    (p1LocUHom R withPin).toAlgebraHom.map_add
  have hzsm_A : ∀ (c : ℤ) (a : (p1Alg R withPin).A), (p1LocUHom R withPin).toAlgebraHom (c • a) =
      c • (p1LocUHom R withPin).toAlgebraHom a := fun c a ↦ map_zsmul (p1LocUHom R withPin).toAlgebraHom c a
  rw [nuCmp_sum_nonE R x hxE (p0IdxE k p)
    (match k.1 with
     | 0 => [p0IdxE 0 2, p1IdxE 0, r0IdxE 0 0, r0IdxE 0 1, r0IdxE 0 2, r1IdxE 0]
     | 1 => [p0IdxE 1 2, p1IdxE 0, p1IdxE 1, r0IdxE 1 0, r0IdxE 1 1, r0IdxE 1 2, r1IdxE 1]
     | _ => [p0IdxE 2 2, p1IdxE 1, r0IdxE 2 0, r0IdxE 2 1, r0IdxE 2 2, r0IdxE 3 0, r0IdxE 3 1, r0IdxE 3 2, r1IdxE 2])
    (by fin_cases k <;> decide)]
  · fin_cases k <;> fin_cases p <;>
      (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_three,
         p0IdxE, p1IdxE, r0IdxE, r1IdxE, p0Delta, rm1H1, rm1H0, Fin.isValue, Fin.val_zero,
         Fin.val_one, Fin.val_two, nuCmpTotal, induceSlot, nuCmpSlotData, nuCmpSlotMat,
         Fin.reduceFinMk, Fin.reduceEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte,
         show (3 : Fin 12).1 = 3 from rfl, show (4 : Fin 12).1 = 4 from rfl,
         show (3 : Fin 4).1 = 3 from rfl,
         show (5 : Fin 12).1 = 5 from rfl, show (6 : Fin 12).1 = 6 from rfl,
         show (7 : Fin 12).1 = 7 from rfl, show (8 : Fin 12).1 = 8 from rfl,
         show (9 : Fin 12).1 = 9 from rfl, show (10 : Fin 12).1 = 10 from rfl,
         show (11 : Fin 12).1 = 11 from rfl];
       simp only [eVal_xph1', eVal_yph1', eVal_neg, eVal_zero, reduceCtorEq, ↓reduceIte];
       simp only [rm1EXP, rm1EYP, rm1EH0, rm1EH1, eVal_mkEMat, rm1EXPVal, rm1EYPVal, rm1EH0Val, rm1EH1Val,
         reduceCtorEq, ↓reduceIte];
       simp only [rm1EData, rm1EDelta, rel3SlotDeg, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
         show ((2 : ℤ).negOnePow : ℤ) = 1 by decide, one_smul, smul_zero,
         p1U, hadd_A, hzsm_A, hneg_A, h0_A,
         show ∀ (a b : pathAlgebra R (P1V withPin)), (p1LocUHom R withPin).toAlgebraHom (a + b) = (p1LocUHom R withPin).toAlgebraHom a + (p1LocUHom R withPin).toAlgebraHom b from p1U_add' R,
         show ∀ (c : ℤ) (a : pathAlgebra R (P1V withPin)), (p1LocUHom R withPin).toAlgebraHom (c • a) = c • (p1LocUHom R withPin).toAlgebraHom a from p1U_zsmul' R,
         show ∀ (a : pathAlgebra R (P1V withPin)), (p1LocUHom R withPin).toAlgebraHom (-a) = -(p1LocUHom R withPin).toAlgebraHom a from p1U_neg' R,
         show (p1LocUHom R withPin).toAlgebraHom (0 : pathAlgebra R (P1V withPin)) = 0 from p1U_zero' R,
         zero_mul, mul_zero, neg_zero, neg_neg, neg_mul, mul_neg,
         add_zero, zero_add, sub_eq_add_neg, one_smul, neg_one_zsmul, smul_zero];
       repeat (first | erw [hadd_A] | erw [hzsm_A] | erw [hneg_A] | erw [h0_A]);
       try simp only [one_smul, neg_one_zsmul, smul_zero, add_zero, zero_add,
         neg_neg, neg_zero, zero_mul, mul_zero, neg_mul, mul_neg, sub_eq_add_neg, add_assoc];
       try rfl; try abel)
  · intro ⟨⟨b, v⟩, hv⟩ hE hmem
    have hbv : b = ⟨0, by decide⟩ ∨ b = ⟨1, by decide⟩ ∨ b = ⟨2, by decide⟩ ∨
        b = ⟨3, by decide⟩ ∨ b = ⟨4, by decide⟩ ∨ b = ⟨5, by decide⟩ ∨
        b = ⟨6, by decide⟩ ∨ b = ⟨7, by decide⟩ ∨ b = ⟨8, by decide⟩ ∨
        b = ⟨9, by decide⟩ ∨ b = ⟨10, by decide⟩ ∨ b = ⟨11, by decide⟩ := by
      rcases b with ⟨bv, hbv⟩; interval_cases bv <;> simp
    have hzero : ∀ (h1 : (p0IdxE k p).1.1 ≠ b) (h2 : nuCmpSlotMat (withPin := withPin) R (p0IdxE k p).1.1 b = 0),
        (nuCmpTotal R withPin).δ (p0IdxE k p) ⟨(b, v), hv⟩ = 0 := fun h1 h2 ↦ by
      change (if (p0IdxE k p).1.1 = b then _ else 0) +
        TwistEnd.val (rm1EData R withPin) (nuCmpSlotMat R (p0IdxE k p).1.1 b) (p0IdxE k p).1.2 v = 0
      rw [ite_eq_right h1, h2]; exact add_zero (M := (p1Alg R withPin).A) 0
    by_cases hkb : (p0IdxE k p).1.1 = b
    · have hm : nuCmpSlotMat (withPin := withPin) R (p0IdxE k p).1.1 b = 0 := by
        rw [← hkb]; have hk3 : (p0IdxE k p).1.1.1 < 3 := by fin_cases k <;> fin_cases p <;> decide
        unfold nuCmpSlotMat; split <;> first | rfl | omega
      have hne2 : v ≠ .p0r := fun hv' ↦ hmem (by
        have heq : (⟨(b, v), hv⟩ : NuCmpIdx) = p0IdxE k 2 :=
          Subtype.ext (Prod.ext (by fin_cases k <;> fin_cases p <;> exact hkb.symm) hv')
        rw [heq]; fin_cases k <;> exact List.mem_cons_self)
      have hvr : v.vert = 0 := by rw [hv, ← hkb]; fin_cases k <;> fin_cases p <;> rfl
      have hd : rm1EDelta R withPin (p0IdxE k p).1.2 v = 0 := by
        cases v with
        | p0r => exact absurd rfl hne2
        | p0x | p0y => fin_cases p <;> rfl
        | e0 _ | e1 _ => simp [Rm1EIdx.isE] at hE
        | _ => simp [Rm1EIdx.vert] at hvr
      have hd_A : (rm1EData R withPin).δ (p0IdxE k p).1.2 v = 0 := hd
      change (if (p0IdxE k p).1.1 = b then
        ((rel3SlotDeg (p0IdxE k p).1.1).negOnePow : ℤ) • (rm1EData R withPin).δ (p0IdxE k p).1.2 v else 0) +
        TwistEnd.val (rm1EData R withPin) (nuCmpSlotMat R (p0IdxE k p).1.1 b) (p0IdxE k p).1.2 v = 0
      rw [hd_A, hm, smul_zero, ite_self]; exact add_zero (M := (p1Alg R withPin).A) 0
    · by_cases hm0 : nuCmpSlotMat (withPin := withPin) R (p0IdxE k p).1.1 b = 0
      · exact hzero hkb hm0
      · exfalso; apply hm0
        have hk3 : (p0IdxE k p).1.1.1 = k.1 := by fin_cases k <;> fin_cases p <;> rfl
        have hk_cases : k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ := by
          rcases k with ⟨kv, hkv⟩; interval_cases kv <;> simp
        rcases hbv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hk_cases with rfl | rfl | rfl <;>
          first
            | (fin_cases p <;> rfl)
            | (exfalso; apply hmem; cases v <;>
                first
                  | (simp [Rm1EIdx.vert, rel3SlotVert] at hv; done)
                  | (simp [Rm1EIdx.isE] at hE; done)
                  | (simp only [p0IdxE, p1IdxE, r0IdxE, r1IdxE, Fin.val_mk, Fin.isValue,
                       Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
                       List.mem_cons, List.not_mem_nil, or_false, Subtype.mk.injEq,
                       Prod.mk.injEq, Fin.mk.injEq, reduceCtorEq, Nat.add_zero, Nat.reduceAdd,
                       and_true, true_and, or_true, true_or]; done))

private lemma d_nuCmp_p1 (x : (module (push (p1LocUHom R withPin) (nuCmpTotal R withPin))).M)
    (hxE : ∀ q : NuCmpIdx, q.1.2.isE = true → ent _ x q = 0) (k : Fin 2) :
    ent _ ((module (push (p1LocUHom R withPin) (nuCmpTotal R withPin))).d x) (p1IdxE k) =
      p1U R (xP R * ah1 R) * ent _ x (r1IdxE k.castSucc) -
        (p1LocU R withPin).d (ent _ x (p1IdxE k)) := by
  let T := push (p1LocUHom R withPin) (nuCmpTotal R withPin)
  have hδ_h1xr : eVal R (rm1EH1 R * rm1EXR R) .p1 .r1 = xP (withPin := withPin) R * ah1 R := by
    change ∑ i, eVal R (rm1EH1 R) .p1 i * eVal R (rm1EXR R) i .r1 = _
    rw [Finset.sum_eq_single .r0x (fun i _ hi ↦ by
      cases i <;> first | exact absurd rfl hi | (simp [rm1EH1, rm1EXR, eVal_mkEMat, rm1EH1Val, rm1EXRVal])) (by simp)]
    simp [rm1EH1, rm1EXR, eVal_mkEMat, rm1EH1Val, rm1EXRVal,
      mul_eP1_right R ((c0_xP R).mul (c0_h1 R)).spec 2]
  rw [ent_d, nuCmp_sum_nonE R (ent T x) hxE (p1IdxE k) [r1IdxE k.castSucc] (List.nodup_singleton _)]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hδ : (nuCmpTotal R withPin).δ (p1IdxE k) (r1IdxE k.castSucc) = xP R * ah1 R := by
      fin_cases k
      · exact (zero_add _).trans hδ_h1xr
      · exact (zero_add _).trans hδ_h1xr
    have hsgn : (sgn T (p1IdxE k) : ℤ) = -1 := by fin_cases k <;> rfl
    change p1U R ((nuCmpTotal R withPin).δ (p1IdxE k) (r1IdxE k.castSucc)) *
      ent T x (r1IdxE k.castSucc) + (sgn T (p1IdxE k) : ℤ) • (p1LocU R withPin).d (ent T x (p1IdxE k)) = _
    rw [hδ, hsgn, neg_one_zsmul, ← sub_eq_add_neg]; rfl
  · intro ⟨⟨b, v⟩, hv⟩ hE hmem
    have hb3 : (p1IdxE k).1.1.1 = 3 + k.1 := by fin_cases k <;> rfl
    by_cases hbe : (p1IdxE k).1.1 = b
    · have hvr : v = .p1 := by
        rw [← hbe] at hv; have : rel3SlotVert (p1IdxE k).1.1 = 1 := by fin_cases k <;> rfl
        rw [this] at hv; cases v <;> first | rfl | simp [Rm1EIdx.vert] at hv
      have hm : nuCmpSlotMat (withPin := withPin) R (p1IdxE k).1.1 b = 0 := by
        rw [← hbe]; unfold nuCmpSlotMat; split <;> first | rfl | omega
      subst hvr; change (if (p1IdxE k).1.1 = b then ((rel3SlotDeg (p1IdxE k).1.1).negOnePow : ℤ) • (0 : (p1Alg R withPin).A) else 0) +
        TwistEnd.val (rm1EData R withPin) (nuCmpSlotMat R (p1IdxE k).1.1 b) .p1 .p1 = 0
      rw [smul_zero, ite_self, hm]; exact add_zero (M := (p1Alg R withPin).A) 0
    · have hmat : nuCmpSlotMat (withPin := withPin) R (p1IdxE k).1.1 b = 0 := by
        by_cases hmatch : (p1IdxE k).1.1.1 + 6 = b.1
        · exfalso; apply hmem; simp only [List.mem_cons, List.not_mem_nil, or_false]
          have hbe' : b = (r1IdxE k.castSucc).1.1 := Fin.ext (by fin_cases k <;> dsimp [p1IdxE, r1IdxE] at hmatch ⊢ <;> omega)
          have hvr : v.vert = 3 := by rw [hv, hbe']; fin_cases k <;> rfl
          have hvr1 : v = .r1 := by
            cases v with | r1 => rfl | e0 _ | e1 _ => simp [Rm1EIdx.isE] at hE | _ => simp [Rm1EIdx.vert] at hvr
          exact Subtype.ext (Prod.ext hbe' hvr1)
        · unfold nuCmpSlotMat; split <;> first | rfl | omega
      change (if (p1IdxE k).1.1 = b then _ else 0) +
        TwistEnd.val (rm1EData R withPin) (nuCmpSlotMat R (p1IdxE k).1.1 b) .p1 v = 0
      rw [ite_eq_right hbe, hmat]; exact add_zero (M := (p1Alg R withPin).A) 0

/-- The closed degree `0` element `w = ν'₂(b₂) - t q₁₂ ν'R₃(q)` which controls `ν' ∘ j` at `∞`. -/
def succInfW (D : SuccNuRel3Data R withPin) : (p1LocU R withPin).A :=
  TwistEnd.val _ (D.nu 2) (.r1b 2) .e - p1U R (at_ R * aq1 R 2) * TwistEnd.val _ (D.nuR 3) .r0q .e

/-- The `P(-1)₁`-part of `ν' ∘ j - X ∘ ν`. -/
def succZP1 (D : SuccNuRel3Data R withPin) (k : Fin 2) : (p1LocU R withPin).A :=
  TwistEnd.val _ (r3Adj R D k) .p1 .e - (∑ a : Fin 3, p1U R (rm1H1 R a) * nuJX D k.castSucc a) -
    p1U R (xRel3 R k)

/-- The `P(-1)₀`-part of `ν' ∘ j - X ∘ ν`. -/
def succZP0 (D : SuccNuRel3Data R withPin) (k p : Fin 3) : (p1LocU R withPin).A :=
  TwistEnd.val _ (r3SAdj R D k) (p0Idx p) .e - p1U R (xRel3S R k p)

/-- The contribution of `γ` and of the cells on `P(-1)₁` to the equations on `P(-1)₀`. -/
def succGammaP0Row (g1 : Fin 3 → (p1LocU R withPin).A) (g0 : Fin 4 → Fin 3 → (p1LocU R withPin).A)
    (c1 : Fin 2 → (p1LocU R withPin).A) (k p : Fin 3) : (p1LocU R withPin).A :=
  match k.1 with
  | 0 => -(if p = 1 then p1U R (eP1 R 0) * c1 0 else 0) -
      (if p = 0 then ∑ c : Fin 3, p1U R (rm1H1 R c) * g0 0 c else 0) +
      p1U R (rm1H0 R p) * g1 0
  | 1 => -(if p = 0 then p1U R (eP1 R 0) * c1 0 else 0) +
      (if p = 1 then p1U R (eP1 R 0) * c1 1 else 0) -
      (if p = 0 then ∑ c : Fin 3, p1U R (rm1H1 R c) * g0 1 c else 0) -
      p1U R (rm1H0 R p) * g1 1
  | _ => -(if p = 0 then p1U R (eP1 R 0) * c1 1 else 0) -
      (if p = 0 then ∑ c : Fin 3, p1U R (rm1H1 R c) * g0 2 c else 0) -
      (if p = 1 then ∑ c : Fin 3, p1U R (rm1H1 R c) * g0 3 c else 0) -
      p1U R (rm1H0 R p) * g1 2

/-- **Normalization of `γ`.** The two boundary equations of `SuccGammaData` leave a choice of a
closed map `R(-1) → E` of degree `-1`. The paper fixes it by two conditions: the restriction of
`γ` to `P(-1)` is the given homotopy, up to the cells `c1`, `c0`; and at `∞` the homotopy is the
one given by a nullhomotopy `κ` of `succInfW`. -/
structure SuccGammaNorm (D : SuccNuRel3Data R withPin) (G : SuccGammaData R withPin D) where
  κ : (p1LocU R withPin).A
  κ_mem : κ ∈ (p1LocU R withPin).grading (-1)
  κ_cut : p1U R (eP1 R 4) * κ = κ ∧ κ * p1U R (eP1 R 4) = κ
  d_κ : (p1LocU R withPin).d κ = succInfW R D
  g0_y : G.g0 3 1 = -(p1U R (abR R 3) * κ)
  g0_r : G.g0 3 2 = -(p1U R (ab R 2) * κ)
  c1 : Fin 2 → (p1LocU R withPin).A
  c0 : Fin 3 → Fin 3 → (p1LocU R withPin).A
  c1_mem : ∀ k, c1 k ∈ (p1LocU R withPin).grading (-2)
  c1_cut : ∀ k, p1U R (eP1 R 0) * c1 k = c1 k ∧ c1 k * p1U R (eP1 R 4) = c1 k
  c0_mem : ∀ k p, c0 k p ∈ (p1LocU R withPin).grading (-3 - p0Deg p)
  c0_cut : ∀ k p, p1U R (eP1 R (p0Base p)) * c0 k p = c0 k p ∧ c0 k p * p1U R (eP1 R 4) = c0 k p
  d_c1 : ∀ k, (p1LocU R withPin).d (c1 k) =
    p1U R (xP R * ah1 R) * G.g1 k.castSucc - succZP1 R D k
  d_c0 : ∀ k p, (∑ b : Fin 3, p1U R (p0Delta R p b) * c0 k b) +
      succGammaP0Row R G.g1 G.g0 c1 k p + ((p0Deg p).negOnePow : ℤ) • (p1LocU R withPin).d (c0 k p) =
    succZP0 R D k p

set_option maxHeartbeats 2000000 in
/-- Construct the normalized homotopy `γ : ν' ∘ j ≈ X ∘ ν` over `p1LocU R withPin` from any
`D : SuccNuRel3Data R withPin`. -/
theorem exists_succGamma_norm (withPin : Bool) (D : SuccNuRel3Data R withPin) :
    ∃ G : SuccGammaData R withPin D, Nonempty (SuccGammaNorm R D G) := by
  let f := p1LocUHom R withPin
  let U := p1LocU R withPin
  let T := push f (nuCmpTotal R withPin)
  have hf0 : p1U (withPin := withPin) R 0 = 0 := f.toAlgebraHom.map_zero
  have hf_neg : ∀ x : pathAlgebra R (P1V withPin), p1U R (-x) = -p1U R x := f.toAlgebraHom.map_neg
  have hf_sub : ∀ x y : pathAlgebra R (P1V withPin), p1U R (x - y) = p1U R x - p1U R y := f.toAlgebraHom.map_sub
  have hf_add : ∀ x y : pathAlgebra R (P1V withPin), p1U R (x + y) = p1U R x + p1U R y := f.toAlgebraHom.map_add
  have hf_d : ∀ x : pathAlgebra R (P1V withPin), U.d (p1U R x) = p1U R (dP1 R x) := fun x ↦ (f.map_d x).symm
  -- The `z = zJ - zX` entries in `nuCmpTotal`.
  let z1 (k : Fin 3) : U.A := nuJ1 D k - p1U R (xNu1 R k)
  let z0 (k : Fin 4) (a : Fin 3) : U.A := nuJ0Tot D k a - p1U R (xNu0 R k a)
  let zR3 (k : Fin 2) : U.A :=
    TwistEnd.val _ (r3Adj R D k) .p1 .e - (∑ a : Fin 3, p1U R (rm1H1 R a) * nuJX D k.castSucc a) -
      p1U R (xRel3 R k)
  let zR3S (k p : Fin 3) : U.A :=
    TwistEnd.val _ (r3SAdj R D k) (p0Idx p) .e - p1U R (xRel3S R k p)
  let zVal : NuCmpIdx → U.A := fun ⟨⟨a, u⟩, _⟩ ↦
    match a.1, u with
    | 0, .p0x => zR3S 0 0 | 0, .p0y => zR3S 0 1 | 0, .p0r => zR3S 0 2
    | 1, .p0x => zR3S 1 0 | 1, .p0y => zR3S 1 1 | 1, .p0r => zR3S 1 2
    | 2, .p0x => zR3S 2 0 | 2, .p0y => zR3S 2 1 | 2, .p0r => zR3S 2 2
    | 3, .p1 => zR3 0 | 4, .p1 => zR3 1
    | 5, .r0x => z0 0 0 | 5, .r0y => z0 0 1 | 5, .r0r => z0 0 2
    | 6, .r0x => z0 1 0 | 6, .r0y => z0 1 1 | 6, .r0r => z0 1 2
    | 7, .r0x => z0 2 0 | 7, .r0y => z0 2 1 | 7, .r0r => z0 2 2
    | 8, .r0x => z0 3 0 | 8, .r0y => z0 3 1 | 8, .r0r => z0 3 2
    | 9, .r1 => z1 0 | 10, .r1 => z1 1 | 11, .r1 => z1 2
    | _, _ => 0
  have hz1_cut : ∀ k, p1U R (eP1 R 2) * z1 k = z1 k := fun k ↦ by
    dsimp only [z1]; rw [mul_sub, (nuJ1_cut R (D := D) k).1, ← p1U_mul,
      show eP1 R 2 * xNu1 R k = xNu1 R k from (xNu1_spec R k).left]
  have hz0_cut : ∀ k a, p1U R (eP1 R (rm1Base0 a)) * z0 k a = z0 k a := fun k a ↦ by
    dsimp only [z0]; rw [mul_sub, (nuJ0Tot_cut R (D := D) k a).1, ← p1U_mul,
      show eP1 R (rm1Base0 a) * xNu0 R k a = xNu0 R k a from (xNu0_spec R k a).left]
  have hzR3_cut : ∀ k, p1U R (eP1 R 0) * zR3 k = zR3 k := fun k ↦ by
    dsimp only [zR3]; rw [mul_sub, mul_sub,
      show p1U R (eP1 R 0) * TwistEnd.val _ (r3Adj R D k) .p1 .e = _ from ((r3Adj R D k).cut .p1 .e).1,
      Finset.mul_sum, ← p1U_mul,
      show eP1 R 0 * xRel3 R k = xRel3 R k from (xRel3_spec R k).left]
    congr 2; refine Finset.sum_congr rfl fun a _ ↦ by rw [← mul_assoc, ← p1U_mul, (rm1H1_spec R a).left]
  have hzR3S_cut : ∀ k p, p1U R (eP1 R (p0Base p)) * zR3S k p = zR3S k p := fun k p ↦ by
    dsimp only [zR3S]; rw [mul_sub, ← p1U_mul, (xRel3S_spec R k p).left]
    have hc := ((r3SAdj R D k).cut (p0Idx p) .e).1
    fin_cases p <;> exact congrArg (· - _) hc
  have hz_left : ∀ p : NuCmpIdx, T.f p * zVal p = zVal p := fun ⟨⟨a, u⟩, hu⟩ ↦ by
    have ha : a = ⟨0, by decide⟩ ∨ a = ⟨1, by decide⟩ ∨ a = ⟨2, by decide⟩ ∨ a = ⟨3, by decide⟩ ∨
        a = ⟨4, by decide⟩ ∨ a = ⟨5, by decide⟩ ∨ a = ⟨6, by decide⟩ ∨ a = ⟨7, by decide⟩ ∨
        a = ⟨8, by decide⟩ ∨ a = ⟨9, by decide⟩ ∨ a = ⟨10, by decide⟩ ∨ a = ⟨11, by decide⟩ := by
      rcases a with ⟨av, hav⟩; interval_cases av <;> simp
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases u <;> (try simp [Rm1EIdx.vert, rel3SlotVert] at hu)
    · exact hzR3S_cut 0 0
    · exact hzR3S_cut 0 1
    · exact hzR3S_cut 0 2
    · exact hzR3S_cut 1 0
    · exact hzR3S_cut 1 1
    · exact hzR3S_cut 1 2
    · exact hzR3S_cut 2 0
    · exact hzR3S_cut 2 1
    · exact hzR3S_cut 2 2
    · exact hzR3_cut 0
    · exact hzR3_cut 1
    · exact hz0_cut 0 0
    · exact hz0_cut 0 1
    · exact hz0_cut 0 2
    · exact mul_zero _
    · exact hz0_cut 1 0
    · exact hz0_cut 1 1
    · exact hz0_cut 1 2
    · exact mul_zero _
    · exact hz0_cut 2 0
    · exact hz0_cut 2 1
    · exact hz0_cut 2 2
    · exact mul_zero _
    · exact hz0_cut 3 0
    · exact hz0_cut 3 1
    · exact hz0_cut 3 2
    · exact mul_zero _
    · exact hz1_cut 0
    · exact mul_zero _
    · exact hz1_cut 1
    · exact mul_zero _
    · exact hz1_cut 2
    · exact mul_zero _
  let z : (module T).M := (⟨zVal, hz_left⟩ : sub T)
  have hz1_mem : ∀ k, z1 k ∈ U.grading 0 := fun k ↦
    Submodule.sub_mem _ (nuJ1_mem R (D := D) k) (p1U_mem R (xNu1_spec R k).deg)
  have hz0_mem : ∀ k a, z0 k a ∈ U.grading (-1 - rm1Deg0 a) := fun k a ↦
    Submodule.sub_mem _ (nuJ0Tot_mem R (D := D) k a) (p1U_mem R (xNu0_spec R k a).deg)
  have hzR3_mem : ∀ k, zR3 k ∈ U.grading (-1) := fun k ↦ by
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (r3Adj_mem R D k .p1 .e) ?_) (p1U_mem R (xRel3_spec R k).deg)
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    have hm := SetLike.mul_mem_graded (p1U_mem R (rm1H1_spec R a).deg) (nuJX_mem R (D := D) k.castSucc a)
    convert hm using 2; ring
  have hzR3S_mem : ∀ k p, zR3S k p ∈ U.grading (-2 - p0Deg p) := fun k p ↦ by
    refine Submodule.sub_mem _ ?_ (p1U_mem R (xRel3S_spec R k p).deg)
    have hm := r3SAdj_mem R D k (p0Idx p) .e
    fin_cases p <;> exact hm
  have hz_mem : z ∈ (module T).grading 0 := fun ⟨⟨a, u⟩, hu⟩ ↦ by
    have ha : a = ⟨0, by decide⟩ ∨ a = ⟨1, by decide⟩ ∨ a = ⟨2, by decide⟩ ∨ a = ⟨3, by decide⟩ ∨
        a = ⟨4, by decide⟩ ∨ a = ⟨5, by decide⟩ ∨ a = ⟨6, by decide⟩ ∨ a = ⟨7, by decide⟩ ∨
        a = ⟨8, by decide⟩ ∨ a = ⟨9, by decide⟩ ∨ a = ⟨10, by decide⟩ ∨ a = ⟨11, by decide⟩ := by
      rcases a with ⟨av, hav⟩; interval_cases av <;> simp
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases u <;> (try simp [Rm1EIdx.vert, rel3SlotVert] at hu)
    · exact hzR3S_mem 0 0
    · exact hzR3S_mem 0 1
    · exact hzR3S_mem 0 2
    · exact hzR3S_mem 1 0
    · exact hzR3S_mem 1 1
    · exact hzR3S_mem 1 2
    · exact hzR3S_mem 2 0
    · exact hzR3S_mem 2 1
    · exact hzR3S_mem 2 2
    · exact hzR3_mem 0
    · exact hzR3_mem 1
    · exact hz0_mem 0 0
    · exact hz0_mem 0 1
    · exact hz0_mem 0 2
    · exact Submodule.zero_mem _
    · exact hz0_mem 1 0
    · exact hz0_mem 1 1
    · exact hz0_mem 1 2
    · exact Submodule.zero_mem _
    · exact hz0_mem 2 0
    · exact hz0_mem 2 1
    · exact hz0_mem 2 2
    · exact Submodule.zero_mem _
    · exact hz0_mem 3 0
    · exact hz0_mem 3 1
    · exact hz0_mem 3 2
    · exact Submodule.zero_mem _
    · exact hz1_mem 0
    · exact Submodule.zero_mem _
    · exact hz1_mem 1
    · exact Submodule.zero_mem _
    · exact hz1_mem 2
    · exact Submodule.zero_mem _
  -- Helper for evaluating `U.d (zR3 k)`.
  have hd_zR3 : ∀ k : Fin 2, U.d (zR3 k) = p1U R (xP R * ah1 R) * z1 k.castSucc := fun k ↦ by
    dsimp only [zR3, z1]
    rw [map_sub, map_sub, d_sum_rm1H1_nuJX, hf_d, d_xRel3]
    have hdr3 : U.d (TwistEnd.val _ (r3Adj R D k) .p1 .e) =
        TwistEnd.val _ (uOf R (rm1CompH1 R) * (uOf R (succXR R) * D.nu k.castSucc)) .p1 .e -
        (if k = 0 then p1U R (xP R * aM R) else 0) := by
      have hc := val_sDU_col R (r3Adj_mem R D k) .p1
      have hs : ∑ i : SuccIdx, p1U R (p1SuccDelta R withPin .p1 i) * TwistEnd.val _ (r3Adj R D k) i .e = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have : p1SuccDelta R withPin .p1 i = 0 := by cases i <;> rfl
          rw [this, hf0, zero_mul]
      rw [hs, zero_add, show ((SuccIdx.deg .p1).negOnePow : ℤ) = 1 from rfl, one_smul] at hc
      rw [← hc]
      have hd_adj : sDU R (r3Adj R D k) =
          uOf R (rm1CompH1 R) * (uOf R (succXR R) * D.nu k.castSucc) -
          (if k = 0 then uOf R (succM R) else 0) := by
        unfold r3Adj
        have hm : uOf R (rm1HDiff1 (withPin := withPin) R) * uOf R (succXR R) ∈ TwistEnd.gr _ (-1) := by
          simpa using SetLike.mul_mem_graded (uOf_mem R (rm1HDiff1_mem R)) (uOf_mem R (succXR_mem R))
        have sdu_sub : ∀ A B : SMatU R withPin, sDU R (A - B) = sDU R A - sDU R B := map_sub _
        rw [sdu_sub, sDU_mul_m1 R hm, sDU_mul_m1 R (uOf_mem R (rm1HDiff1_mem R)), sDU_uOf, sDU_uOf,
          sD_succXR, uOf_zero', mul_zero, sub_zero, D.d_nu, mul_zero, sub_zero]
        have hh1 : uOf R (succH1 (withPin := withPin) R) = uOf R (rm1CompH1 R) + uOf R (sD R (rm1HDiff1 R)) := by
          rw [succH1_eq_rm1, uOf_add]
        fin_cases k
        · rw [Fin.zero_eta, D.d_rel3_0, hh1]
          simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.reduceCastSucc, add_mul, mul_assoc]
          rw [sub_sub, add_comm (uOf R (succM R)), ← sub_sub, add_sub_cancel_right]
        · rw [Fin.mk_one, D.d_rel3_1, hh1]
          simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.reduceCastSucc, add_mul, mul_assoc,
            sub_zero, add_sub_cancel_right]
      rw [hd_adj, val_u_sub]
      congr 1; fin_cases k
      · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
        change p1U R (sVal R (succM R) .p1 .e) = _; unfold succM
        rw [val_sSingle_spec (a := .p1) (b := .e) R ((c0_xP R).mul (c0_aM R)).spec]; simp
      · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; rfl
    rw [hdr3]; fin_cases k
    · rw [Fin.zero_eta, ite_eq_left rfl, ite_eq_left rfl]
      simp only [Fin.isValue, Fin.reduceCastSucc, Fin.val_zero, d_xRel3, hf_sub, hf0, mul_sub, sub_zero, add_zero]
      repeat (first | erw [p1U_mul] | erw [(p1LocUHom R withPin).toAlgebraHom.map_mul])
      exact (show ∀ A B C M : U.A, (A - M) - (A - B) - (C - M) = B - C from fun _ _ _ _ ↦ by abel) _ _ _ _
    · rw [Fin.mk_one, ite_eq_right (by decide), ite_eq_right (by decide)]
      simp only [Fin.isValue, Fin.reduceCastSucc, Fin.val_one, d_xRel3, hf_sub, hf0, mul_sub, sub_zero, add_zero]
      repeat (first | erw [p1U_mul] | erw [(p1LocUHom R withPin).toAlgebraHom.map_mul])
      exact (show ∀ A B C : U.A, A - (A - B) - C = B - C from fun _ _ _ ↦ by abel) _ _ _
  -- Cocycle condition `d z = 0`.
  have hdz : (module T).d z = 0 := by
    refine ent_ext T (funext fun ⟨⟨a, u⟩, hu⟩ ↦ ?_)
    have h0_A : (p1LocUHom R withPin).toAlgebraHom (0 : (p1Alg R withPin).A) = 0 :=
      (p1LocUHom R withPin).toAlgebraHom.map_zero
    have hadd_A : ∀ x y : (p1Alg R withPin).A, (p1LocUHom R withPin).toAlgebraHom (x + y) =
        (p1LocUHom R withPin).toAlgebraHom x + (p1LocUHom R withPin).toAlgebraHom y :=
      (p1LocUHom R withPin).toAlgebraHom.map_add
    have hzsm_A : ∀ (c : ℤ) (x : (p1Alg R withPin).A), (p1LocUHom R withPin).toAlgebraHom (c • x) =
        c • (p1LocUHom R withPin).toAlgebraHom x := fun c x ↦ map_zsmul (p1LocUHom R withPin).toAlgebraHom c x
    have hneg_A : ∀ x : (p1Alg R withPin).A, (p1LocUHom R withPin).toAlgebraHom (-x) =
        -(p1LocUHom R withPin).toAlgebraHom x := (p1LocUHom R withPin).toAlgebraHom.map_neg
    have hzE' : ∀ q : NuCmpIdx, q.1.2.isE = true → ent T z q = 0 := fun ⟨⟨b, v⟩, _⟩ hE ↦ by
      cases v with | e0 _ | e1 _ => (fin_cases b <;> rfl) | _ => simp [Rm1EIdx.isE] at hE
    have hdz_r1 : ∀ k : Fin 3, ent T ((module T).d z) (r1IdxE k) = 0 := fun k ↦ by
      rw [d_nuCmp_r1 R z hzE' k]
      have hz1e : ent (push (p1LocUHom R withPin) (nuCmpTotal R withPin)) z (r1IdxE k) = z1 k := by
        fin_cases k <;> rfl
      rw [hz1e]; change U.d (z1 k) = 0
      dsimp only [z1]; rw [map_sub, d_nuJ1, hf_d, d_xNu1, hf0, sub_self]
    have hd0 : ∀ (k : Fin 4) (c : Fin 3),
        (∑ b : Fin 3, p1U R (rm1Delta0 R c b) * z0 k b) + ((rm1Deg0 c).negOnePow : ℤ) • U.d (z0 k c) =
          rm1KronDiff R z1 k c := fun k c ↦ by
      dsimp only [z0, z1]
      simp_rw [mul_sub, Finset.sum_sub_distrib, map_sub, smul_sub]
      have hx : (∑ b : Fin 3, p1U R (rm1Delta0 R c b) * p1U R (xNu0 R k b)) +
          ((rm1Deg0 c).negOnePow : ℤ) • U.d (p1U R (xNu0 R k c)) = p1U R (xNu0Diff R k c) := by
        simp only [← p1U_mul, hf_d, ← p1U_zsmul', ← p1U_sum', ← hf_add]
        rw [← p1U_zsmul', ← hf_add]
        exact congrArg (p1U R) (d_xNu0 R k c)
      rw [show ∀ p q r s : U.A, (p - q) + (r - s) = (p + r) - (q + s) from fun _ _ _ _ ↦ by abel,
        d_nuJ0Tot, hx]
      fin_cases k <;> simp [rm1KronDiff, xNu0Diff, mul_sub, hf_sub, p1U_mul] <;> abel
    have hr0_eq : ∀ k c, ent T ((module T).d z) (r0IdxE k c) = 0 := fun k c ↦ by
      rw [d_nuCmp_r0 R z hzE' k c]
      have heq1 : (fun j ↦ ent T z (r1IdxE j)) = z1 := funext fun j ↦ by fin_cases j <;> rfl
      have heq0 : ∀ b, ent T z (r0IdxE k b) = z0 k b := fun b ↦ by fin_cases k <;> fin_cases b <;> rfl
      change -((∑ b : Fin 3, p1U R (rm1Delta0 R c b) * ent T z (r0IdxE k b)) +
        ((rm1Deg0 c).negOnePow : ℤ) • U.d (ent T z (r0IdxE k c))) +
        rm1KronDiff R (fun j ↦ ent T z (r1IdxE j)) k c = 0
      simp_rw [heq1, heq0, hd0]; exact neg_add_cancel _
    have hdz_p1 : ∀ k : Fin 2, ent T ((module T).d z) (p1IdxE k) = 0 := fun k ↦ by
      have hz_eq : ent T z (r1IdxE k.castSucc) = z1 k.castSucc := by fin_cases k <;> rfl
      have hz_eq' : ent T z (p1IdxE k) = zR3 k := by fin_cases k <;> rfl
      rw [d_nuCmp_p1 R z hzE' k, hz_eq, hz_eq', hd_zR3 k]; exact sub_self _
    have hdz_p0 : ∀ (k p : Fin 3), ent T ((module T).d z) (p0IdxE k p) = 0 := by
      have hs_r3S : ∀ (k p : Fin 3),
          (∑ b : Fin 3, p1U R (p0Delta R p b) * TwistEnd.val _ (r3SAdj R D k) (p0Idx b) .e) +
            ((p0Deg p).negOnePow : ℤ) • U.d (TwistEnd.val _ (r3SAdj R D k) (p0Idx p) .e) =
          TwistEnd.val (p1SuccDataU R withPin) (sDU R (r3SAdj R D k)) (p0Idx p) .e := fun k p ↦ by
        rw [val_sDU_col R (r3SAdj_mem R D k) (p0Idx p)]
        refine congrArg₂ (· + ·) ?_ (by fin_cases p <;> rfl)
        fin_cases p
        · rw [Fin.sum_univ_three, Finset.sum_eq_single .p0r (fun i _ hi ↦ by
            have : p1SuccDelta R withPin .p0x i = 0 := by cases i <;> first | rfl | exact absurd rfl hi
            rw [this, hf0, zero_mul]) (by simp)]
          simp [p0Delta, p0Idx, p1SuccDelta, hf0]
        · rw [Fin.sum_univ_three, Finset.sum_eq_single .p0r (fun i _ hi ↦ by
            have : p1SuccDelta R withPin .p0y i = 0 := by cases i <;> first | rfl | exact absurd rfl hi
            rw [this, hf0, zero_mul]) (by simp)]
          simp [p0Delta, p0Idx, p1SuccDelta, hf0]
        · rw [Fin.sum_univ_three, Finset.sum_eq_zero (fun i _ ↦ by
            have : p1SuccDelta R withPin .p0r i = 0 := by cases i <;> rfl
            rw [this, hf0, zero_mul])]
          simp [p0Delta, p0Idx, hf0]
      have hmr_val : ∀ (b : Bool) (p : Fin 3),
          TwistEnd.val (p1SuccDataU R withPin) (uOf R (succMR R b)) (p0Idx p) .e =
            p1U R (match b, p.1 with
              | false, 0 => aMR R false
              | false, 2 => -aM R
              | true, 0 => aMR R true
              | _, _ => 0) := fun b p ↦ by
        change p1U R (sVal R (succMR R b) (p0Idx p) .e) = _
        congr 1; cases b <;> fin_cases p <;> unfold succMR <;>
          simp only [p0Idx, sVal_add, val_sSingle, reduceCtorEq, and_self, and_false, false_and,
            ↓reduceIte, add_zero, zero_add, SuccIdx.base, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
          try rfl
        · exact (congrArg (· * eP1 R 4) (HasSpec.ofLabel (withPin := withPin) R (.mnR 0 false) rfl).left).trans (HasSpec.ofLabel R (.mnR 0 false) rfl).right
        · exact (congrArg (· * eP1 R 4) (HasSpec.ofLabel (withPin := withPin) R (.mn 0) rfl).neg.left).trans (HasSpec.ofLabel R (.mn 0) rfl).neg.right
        · exact (congrArg (· * eP1 R 4) (HasSpec.ofLabel (withPin := withPin) R (.mnR 0 true) rfl).left).trans (HasSpec.ofLabel R (.mnR 0 true) rfl).right
      have hxp_h1 : ∀ (j : Fin 4) (p : Fin 3),
          TwistEnd.val (p1SuccDataU R withPin) (uOf R (succXP R) * (uOf R (rm1CompH1 R) * D.nuR j)) (p0Idx p) .e =
            if p = 0 then ∑ c : Fin 3, p1U R (rm1H1 R c) * nuJ0 D j c else 0 := fun j p ↦ by
        rw [val_succXP_mul_e R _ p (fun _ ↦ mul_one _), val_rm1CompH1_mul R _ (nuJ0 D j) (fun _ ↦ rfl)]
      have hyp_h1 : ∀ (j : Fin 4) (p : Fin 3),
          TwistEnd.val (p1SuccDataU R withPin) (uOf R (succYP R) * (uOf R (rm1CompH1 R) * D.nuR j)) (p0Idx p) .e =
            if p = 1 then ∑ c : Fin 3, p1U R (rm1H1 R c) * nuJ0 D j c else 0 := fun j p ↦ by
        rw [val_succYP_mul_e R _ p, val_rm1CompH1_mul R _ (nuJ0 D j) (fun _ ↦ rfl)]
      have hsum_h1_sub : ∀ (f₁ f₂ : Fin 3 → U.A),
          (∑ c : Fin 3, p1U R (rm1H1 R c) * (f₁ c - f₂ c)) =
          (∑ c : Fin 3, p1U R (rm1H1 R c) * f₁ c) - (∑ c : Fin 3, p1U R (rm1H1 R c) * f₂ c) :=
        fun f₁ f₂ ↦ by simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hsum_h1_add : ∀ (f₁ f₂ : Fin 3 → U.A),
          (∑ c : Fin 3, p1U R (rm1H1 R c) * (f₁ c + f₂ c)) =
          (∑ c : Fin 3, p1U R (rm1H1 R c) * f₁ c) + (∑ c : Fin 3, p1U R (rm1H1 R c) * f₂ c) :=
        fun f₁ f₂ ↦ by simp_rw [mul_add, Finset.sum_add_distrib]
      have hsum_p0 : ∀ (k p : Fin 3), ent T ((module T).d z) (p0IdxE k p) = 0 := fun k p ↦ by
        rw [ent_d]
        have hqs : ∑ q : NuCmpIdx, T.δ (p0IdxE k p) q * ent T z q =
            (∑ b : Fin 3, p1U R (p0Delta R p b) * zR3S k b) +
            match k.1 with
            | 0 => -(if p = 1 then p1U R (eP1 R 0) * zR3 0 else 0) +
                (if p = 0 then ∑ c : Fin 3, p1U R (rm1H1 R c) * z0 0 c else 0) +
                p1U R (rm1H0 R p) * z1 0
            | 1 => -(if p = 0 then p1U R (eP1 R 0) * zR3 0 else 0) +
                (if p = 1 then p1U R (eP1 R 0) * zR3 1 else 0) +
                (if p = 0 then ∑ c : Fin 3, p1U R (rm1H1 R c) * z0 1 c else 0) -
                p1U R (rm1H0 R p) * z1 1
            | _ => -(if p = 0 then p1U R (eP1 R 0) * zR3 1 else 0) +
                (if p = 0 then ∑ c : Fin 3, p1U R (rm1H1 R c) * z0 2 c else 0) +
                (if p = 1 then ∑ c : Fin 3, p1U R (rm1H1 R c) * z0 3 c else 0) -
                p1U R (rm1H0 R p) * z1 2 := by
          have h := d_nuCmp_p0_sum R (ent T z) hzE' k p
          have hp0 : ∀ a b, ent T z (p0IdxE a b) = zR3S a b := fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl
          have hp1 : ∀ a, ent T z (p1IdxE a) = zR3 a := fun a ↦ by fin_cases a <;> rfl
          have hr0 : ∀ a b, ent T z (r0IdxE a b) = z0 a b := fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl
          have hr1 : ∀ a, ent T z (r1IdxE a) = z1 a := fun a ↦ by fin_cases a <;> rfl
          simp_rw [hp0, hp1, hr0, hr1] at h
          exact h
        rw [hqs]
        have hsgn : (sgn T (p0IdxE k p) : ℤ) = ((p0Deg p).negOnePow : ℤ) := by
          fin_cases k <;> fin_cases p <;> rfl
        have hzeq : ent T z (p0IdxE k p) = zR3S k p := by fin_cases k <;> fin_cases p <;> rfl
        have hcomb : (∑ b : Fin 3, p1U R (p0Delta R p b) * zR3S k b) +
            ((p0Deg p).negOnePow : ℤ) • U.d (zR3S k p) =
            TwistEnd.val (p1SuccDataU R withPin) (sDU R (r3SAdj R D k)) (p0Idx p) .e -
            ((∑ b : Fin 3, p1U R (p0Delta R p b) * p1U R (xRel3S R k b)) +
              ((p0Deg p).negOnePow : ℤ) • p1U R (dP1 R (xRel3S R k p))) := by
          dsimp only [zR3S]
          simp_rw [mul_sub, Finset.sum_sub_distrib, map_sub, smul_sub, hf_d, ← hs_r3S k p]; abel
        rw [hsgn, hzeq, show ∀ a b c : U.A, (a + b) + c = (a + c) + b from fun _ _ _ ↦ by abel,
          hcomb, sDU_r3SAdj, hzR3_cut 0, hzR3_cut 1]
        have hval_add : ∀ (M N : SMatU R withPin) (i : SuccIdx),
            TwistEnd.val (p1SuccDataU R withPin) (M + N) i .e =
              TwistEnd.val _ M i .e + TwistEnd.val _ N i .e := fun _ _ _ ↦ rfl
        have hval_neg : ∀ (M : SMatU R withPin) (i : SuccIdx),
            TwistEnd.val (p1SuccDataU R withPin) (-M) i .e = -TwistEnd.val _ M i .e := fun _ _ ↦ rfl
        have hch1 : ∀ j, TwistEnd.val (p1SuccDataU R withPin) (uOf R (rm1CompH1 R) * D.nuR j) .p1 .e =
            ∑ c : Fin 3, p1U R (rm1H1 R c) * nuJ0 D j c :=
          fun j ↦ val_rm1CompH1_mul R _ (nuJ0 D j) (fun _ ↦ rfl)
        fin_cases k <;> fin_cases p <;>
          (simp only [d_xRel3S];
           simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq, ↓reduceIte,
             show (3 : Fin 4).1 = 3 from rfl,
             hval_add, val_u_sub, hval_neg, mul_assoc (uOf R (succXP R)), mul_assoc (uOf R (succYP R)),
             val_succXP_mul_e R _ _ (fun _ ↦ mul_one _), val_succYP_mul_e R, val_rm1CompH0_mul R,
             hch1, hxp_h1, hyp_h1, hmr_val, p0Delta, p0Deg, xRel3S, zR3, z0, z1, nuJ0Tot,
             xRel3, xNu0, xNu1, rm1H1, rm1H0, Fin.sum_univ_three, Fin.reduceCastSucc,
             hsum_h1_sub, hsum_h1_add, mul_sub, mul_add, sub_mul, add_mul,
             Int.negOnePow_zero, Int.negOnePow_neg, Int.negOnePow_one, Units.val_one, Units.val_neg,
             one_smul, neg_one_zsmul, hf0, hf_neg, hf_add, hf_sub, p1U_mul,
             zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg,
             neg_mul, mul_neg, sub_eq_add_neg, mul_assoc, neg_add, add_assoc, smul_add];
           dsimp only [T, U, f];
           try simp only [smul_add, neg_one_zsmul, neg_add, neg_neg, zero_add, add_zero, add_assoc];
           try abel_nf)
        · exact (show ∀ a b c d e f g h : U.A,
            0 + (0 + (a + (b + (-1 : ℤ) • c) + ((-1 : ℤ) • (d + (e + (-1 : ℤ) • f)) +
              (g + (h + (0 + ((-1 : ℤ) • a + ((-1 : ℤ) • b + (c + (d + (e + ((-1 : ℤ) • f +
                ((-1 : ℤ) • g + (-1 : ℤ) • h))))))))))))) = 0 from fun _ _ _ _ _ _ _ _ ↦ by abel) _ _ _ _ _ _ _ _
        · exact (show ∀ a b c d e : U.A,
            a + ((-1 : ℤ) • (b + (c + (-1 : ℤ) • d)) + (0 + (0 + ((-1 : ℤ) • e +
              (-1 : ℤ) • ((-1 : ℤ) • b + ((-1 : ℤ) • c + (d + ((-1 : ℤ) • e + a)))))))) = 0
            from fun _ _ _ _ _ ↦ by abel) _ _ _ _ _
        · exact (show ∀ a b c d e f g h i j k' l m : U.A,
            a + (0 + (0 + ((-1 : ℤ) • (b + (c + (-1 : ℤ) • d)) + ((-1 : ℤ) • (e + (f + (-1 : ℤ) • g)) +
              ((-1 : ℤ) • h + ((-1 : ℤ) • i + (j + ((-1 : ℤ) • ((-1 : ℤ) • h + (a + ((-1 : ℤ) • k' +
                ((-1 : ℤ) • l + m)))) + (0 + (b + (c + ((-1 : ℤ) • d + (e + (f + ((-1 : ℤ) • g +
                  (i + ((-1 : ℤ) • j + ((-1 : ℤ) • k' + ((-1 : ℤ) • l + m))))))))))))))))))) = 0
            from fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by abel) _ _ _ _ _ _ _ _ _ _ _ _ _
        · exact (show ∀ a b c d e : U.A,
            0 + ((-1 : ℤ) • a + (b + (c + (-1 : ℤ) • d) + (0 + (0 + (e + (0 + ((-1 : ℤ) • b +
              ((-1 : ℤ) • c + (d + ((-1 : ℤ) • e + a)))))))))) = 0
            from fun _ _ _ _ _ ↦ by abel) _ _ _ _ _
        · exact (show ∀ a b c d e f g h i j k' l m : U.A,
            a + (0 + ((-1 : ℤ) • (b + (c + (-1 : ℤ) • d)) + ((-1 : ℤ) • (e + (f + (-1 : ℤ) • g)) +
              (0 + ((-1 : ℤ) • h + ((-1 : ℤ) • i + (j + ((-1 : ℤ) • ((-1 : ℤ) • h + (a + ((-1 : ℤ) • k' +
                ((-1 : ℤ) • l + m)))) + (b + (c + ((-1 : ℤ) • d + (e + (f + ((-1 : ℤ) • g +
                  (i + ((-1 : ℤ) • j + ((-1 : ℤ) • k' + ((-1 : ℤ) • l + m)))))))))))))))))) = 0
            from fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by abel) _ _ _ _ _ _ _ _ _ _ _ _ _
        · exact (show ∀ a b c d e f g : U.A,
            0 + (a + (b + (-1 : ℤ) • c) + (0 + (0 + ((-1 : ℤ) • (d + (e + (-1 : ℤ) • f)) +
              (g + (0 + (0 + ((-1 : ℤ) • a + ((-1 : ℤ) • b + (c + (d + (e + ((-1 : ℤ) • f +
                (-1 : ℤ) • g))))))))))))) = 0
            from fun _ _ _ _ _ _ _ ↦ by abel) _ _ _ _ _ _ _
      exact hsum_p0
    cases u with
    | e0 k | e1 k =>
      rw [ent_d, hzE' _ rfl, map_zero, smul_zero, add_zero]
      exact Finset.sum_eq_zero fun q _ ↦ by
        by_cases hq : q.1.2.isE = true
        · rw [hzE' q hq, mul_zero]
        · change (p1LocUHom R withPin).toAlgebraHom ((nuCmpTotal R withPin).δ ⟨(a, _), hu⟩ q) * _ = 0
          rw [nuCmpTotal_δ_e_zero, h0_A, zero_mul]
          · rfl
          · exact Bool.eq_false_iff.mpr hq
    | r1 =>
      fin_cases a <;> (try simp [Rm1EIdx.vert, rel3SlotVert] at hu)
      · exact hdz_r1 0
      · exact hdz_r1 1
      · exact hdz_r1 2
    | r0x =>
      fin_cases a <;> (try simp [Rm1EIdx.vert, rel3SlotVert] at hu)
      · exact hr0_eq 0 0
      · exact hr0_eq 1 0
      · exact hr0_eq 2 0
      · exact hr0_eq 3 0
    | r0y =>
      fin_cases a <;> (try simp [Rm1EIdx.vert, rel3SlotVert] at hu)
      · exact hr0_eq 0 1
      · exact hr0_eq 1 1
      · exact hr0_eq 2 1
      · exact hr0_eq 3 1
    | r0r =>
      fin_cases a <;> (try simp [Rm1EIdx.vert, rel3SlotVert] at hu)
      · exact hr0_eq 0 2
      · exact hr0_eq 1 2
      · exact hr0_eq 2 2
      · exact hr0_eq 3 2
    | p1 =>
      fin_cases a <;> (try simp [Rm1EIdx.vert, rel3SlotVert] at hu)
      · exact hdz_p1 0
      · exact hdz_p1 1
    | p0x =>
      fin_cases a <;> (try simp [Rm1EIdx.vert, rel3SlotVert] at hu)
      · exact hdz_p0 0 0
      · exact hdz_p0 1 0
      · exact hdz_p0 2 0
    | p0y =>
      fin_cases a <;> (try simp [Rm1EIdx.vert, rel3SlotVert] at hu)
      · exact hdz_p0 0 1
      · exact hdz_p0 1 1
      · exact hdz_p0 2 1
    | p0r =>
      fin_cases a <;> (try simp [Rm1EIdx.vert, rel3SlotVert] at hu)
      · exact hdz_p0 0 2
      · exact hdz_p0 1 2
      · exact hdz_p0 2 2
  -- Construct `w` for the `r0y8`/`r0r8` hypothesis.
  let w : U.A := TwistEnd.val _ (D.nu 2) (.r1b 2) .e - p1U R (at_ R * aq1 R 2) * TwistEnd.val _ (D.nuR 3) .r0q .e
  have hw_mem : w ∈ U.grading 0 := by
    refine Submodule.sub_mem _ (D.nu_mem 2 (.r1b 2) .e) ?_
    have hm := SetLike.mul_mem_graded (p1U_mem R ((c0_t R).mul (c0_aq1 R 2)).spec.deg) (D.nuR_mem 3 .r0q .e)
    exact hm
  have hw_left : p1U R (eP1 R 4) * w = w := by
    dsimp only [w]; rw [mul_sub,
      show p1U R (eP1 R 4) * TwistEnd.val _ (D.nu 2) (.r1b 2) .e = _ from ((D.nu 2).cut (.r1b 2) .e).1,
      ← mul_assoc, ← p1U_mul,
      show eP1 R 4 * (at_ R * aq1 R 2) = at_ R * aq1 R 2 from ((c0_t R).mul (c0_aq1 R 2)).spec.left]
  have hdw : U.d w = 0 := by
    have h1 := congrArg (TwistEnd.val (p1SuccDataU R withPin) · (.r1b 2) .e) (D.d_nu 2)
    rw [val_sDU_col R (D.nu_mem 2) (.r1b 2), val_u_zero,
      Finset.sum_eq_single .r1q (fun i _ hi ↦ by
        have : p1SuccDelta R withPin (.r1b 2) i = 0 := by cases i <;> first | rfl | exact absurd rfl hi
        rw [this, hf0, zero_mul]) (by simp),
      show p1SuccDelta R withPin (.r1b 2) .r1q = at_ R * aq1 R 2 * xQ R from rfl,
      show ((SuccIdx.deg (.r1b 2)).negOnePow : ℤ) = 1 from rfl, one_smul] at h1
    have h2 := congrArg (TwistEnd.val (p1SuccDataU R withPin) · .r0q .e) D.d_nuR3
    rw [val_sDU_col R (D.nuR_mem 3) .r0q,
      Finset.sum_eq_zero (fun i _ ↦ by
        have : p1SuccDelta R withPin .r0q i = 0 := by cases i <;> rfl
        rw [this, hf0, zero_mul]), zero_add,
      show ((SuccIdx.deg .r0q).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul, val_uOf_mul_left,
      Finset.sum_eq_single .r1q (fun i _ hi ↦ by
        have : sVal R (succXR (withPin := withPin) R) .r0q i = 0 := by
          unfold succXR; simp only [sVal_add, sVal_sum, val_sSingle, Fin.sum_univ_two, Fin.sum_univ_three,
            reduceCtorEq, false_and, ↓reduceIte, add_zero, zero_add]
          rw [ite_eq_right fun ⟨_, h⟩ ↦ hi h]
        rw [this, hf0, zero_mul]) (by simp),
      show sVal R (succXR (withPin := withPin) R) .r0q .r1q = xQ R by
        unfold succXR; simp only [sVal_add, sVal_sum, val_sSingle, Fin.sum_univ_two, Fin.sum_univ_three,
          reduceCtorEq, false_and, ↓reduceIte, add_zero, zero_add, and_self]
        exact (congrArg (· * eP1 R 7) (c0_xQ R).spec.left).trans (c0_xQ R).spec.right] at h2
    dsimp only [w]
    rw [map_sub, DGA.leibniz_left U (p1U_mem R ((c0_t R).mul (c0_aq1 R 2)).spec.deg),
      hf_d, ((c0_t R).mul (c0_aq1 R 2)).closed, hf0, zero_mul, zero_add,
      Int.negOnePow_zero, Units.val_one, one_smul, show U.d (TwistEnd.val _ (D.nuR 3) .r0q .e) =
        -(p1U R (xQ R) * TwistEnd.val _ (D.nu 2) .r1q .e) from by rw [← neg_neg (U.d _), h2],
      mul_neg, sub_neg_eq_add, ← mul_assoc, ← p1U_mul, add_comm]
    exact h1
  have hz_r0y : ent T z r0y8 = p1U R (abR R 3) * w := by
    change (nuJ0 D 3 1 - nuJX D 2 1) - p1U R (xNu0 R 3 1) = _
    rw [show xNu0 (withPin := withPin) R 3 1 = 0 from rfl, hf0, sub_zero]
    unfold nuJ0 nuJX
    rw [Finset.sum_eq_single .r0q (fun l _ hl ↦ by
        have : rm1J0 (withPin := withPin) R 1 l = 0 := by cases l <;> first | rfl | exact absurd rfl hl
        rw [this, hf0, zero_mul]) (by simp),
      Finset.sum_eq_single (.r1b 2) (fun l _ hl ↦ by
        have : rm1JX (withPin := withPin) R 1 l = 0 := by
          cases l with | r1b k => (fin_cases k <;> first | rfl | exact absurd rfl hl) | _ => rfl
        rw [this, hf0, zero_mul]) (by simp)]
    simp only [rm1J0, rm1JX, w, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      hf_neg, p1U_mul, mul_sub, neg_mul, mul_assoc]; abel
  have hz_r0r : ent T z r0r8 = p1U R (ab R 2) * w := by
    change (nuJ0 D 3 2 - nuJX D 2 2) - p1U R (xNu0 R 3 2) = _
    rw [show xNu0 (withPin := withPin) R 3 2 = 0 from rfl, hf0, sub_zero]
    unfold nuJ0 nuJX
    rw [Finset.sum_eq_single .r0q (fun l _ hl ↦ by
        have : rm1J0 (withPin := withPin) R 2 l = 0 := by cases l <;> first | rfl | exact absurd rfl hl
        rw [this, hf0, zero_mul]) (by simp),
      Finset.sum_eq_single (.r1b 2) (fun l _ hl ↦ by
        have : rm1JX (withPin := withPin) R 2 l = 0 := by
          cases l with | r1b k => (fin_cases k <;> first | rfl | exact absurd rfl hl) | _ => rfl
        rw [this, hf0, zero_mul]) (by simp)]
    simp only [rm1J0, rm1JX, w, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      hf_neg, p1U_mul, mul_sub, neg_mul, mul_assoc]; abel
  have hzE' : ∀ q : NuCmpIdx, q.1.2.isE = true → ent T z q = 0 := fun ⟨⟨b, v⟩, _⟩ hE ↦ by
    cases v with | e0 _ | e1 _ => fin_cases b <;> rfl | _ => simp [Rm1EIdx.isE] at hE
  obtain ⟨y, hy_mem, hdy, hyE, κ, hκ_mem, hκ_left, hdκ, hκy, hκr⟩ := exists_rm1_solution_of_cocycle R withPin z hz_mem hdz
    hzE' w hw_mem hw_left hdw hz_r0y hz_r0r
  have he4_mem : p1U R (eP1 R 4) ∈ U.grading 0 := p1U_mem R (hs_eP1 R 4).deg
  have he4_d : U.d (p1U R (eP1 R 4)) = 0 := (hf_d _).trans (by rw [eP1_d, hf0])
  have hd_mul_e4 : ∀ {q : ℤ} {x : U.A}, x ∈ U.grading q → U.d (x * p1U R (eP1 R 4)) = U.d x * p1U R (eP1 R 4) := by
    intro q x hx; rw [DGA.leibniz_left U hx, he4_d, mul_zero, smul_zero, add_zero]
  have hz1_r : ∀ k, z1 k * p1U R (eP1 R 4) = z1 k := fun k ↦ by
    dsimp only [z1]; rw [sub_mul, (nuJ1_cut R (D := D) k).2, ← p1U_mul,
      show xNu1 R k * eP1 R 4 = xNu1 R k from (xNu1_spec R k).right]
  have hz0_r : ∀ k a, z0 k a * p1U R (eP1 R 4) = z0 k a := fun k a ↦ by
    dsimp only [z0]; rw [sub_mul, (nuJ0Tot_cut R (D := D) k a).2, ← p1U_mul,
      show xNu0 R k a * eP1 R 4 = xNu0 R k a from (xNu0_spec R k a).right]
  let G : SuccGammaData R withPin D := {
    g1 := fun k ↦ ent T y (r1IdxE k) * p1U R (eP1 R 4)
    g0 := fun k a ↦ -(ent T y (r0IdxE k a)) * p1U R (eP1 R 4)
    g1_mem := fun k ↦ by
      have hm := SetLike.mul_mem_graded ((mem_grading_iff T).mp hy_mem (r1IdxE k)) he4_mem
      rw [add_zero] at hm
      fin_cases k <;> exact hm
    g1_cut := fun k ↦ ⟨by rw [← mul_assoc]; exact congrArg (· * _) (f_ent T y (r1IdxE k)),
      by rw [mul_assoc, ← p1U_mul, eP1_idem]⟩
    g0_mem := fun k a ↦ by
      have hm := SetLike.mul_mem_graded (Submodule.neg_mem _ ((mem_grading_iff T).mp hy_mem (r0IdxE k a))) he4_mem
      rw [add_zero] at hm
      fin_cases k <;> fin_cases a <;> exact hm
    g0_cut := fun k a ↦ ⟨by rw [← mul_assoc, mul_neg]; exact congrArg (fun x ↦ -x * _) (by
      have := f_ent T y (r0IdxE k a); fin_cases k <;> fin_cases a <;> exact this),
      by rw [mul_assoc, ← p1U_mul, eP1_idem]⟩
    d_g1 := fun k ↦ by
      have h := congrArg (ent T · (r1IdxE k)) hdy
      rw [d_nuCmp_r1 R y hyE k] at h
      rw [hd_mul_e4 ((mem_grading_iff T).mp hy_mem (r1IdxE k)), h]
      have hz : ent T z (r1IdxE k) = z1 k := by fin_cases k <;> rfl
      rw [hz, hz1_r k]
    d_g0 := fun k a ↦ by
      have h := congrArg (ent T · (r0IdxE k a)) hdy
      rw [d_nuCmp_r0 R y hyE k a] at h
      have h' := congrArg (· * p1U R (eP1 R 4)) h
      have hz : ent T z (r0IdxE k a) = z0 k a := by fin_cases k <;> fin_cases a <;> rfl
      rw [hz, hz0_r k a] at h'
      rw [hd_mul_e4 (Submodule.neg_mem _ ((mem_grading_iff T).mp hy_mem (r0IdxE k a))), map_neg]
      simp only [mul_neg, neg_mul, smul_neg, ← smul_mul_assoc, ← mul_assoc, ← Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      have hkr : rm1KronDiff R (fun j ↦ ent T y (r1IdxE j)) k a * p1U R (eP1 R 4) =
          rm1KronDiff R (fun j ↦ ent T y (r1IdxE j) * p1U R (eP1 R 4)) k a := by
        fin_cases k <;> simp [rm1KronDiff, sub_mul, mul_assoc]
      rw [add_mul, hkr] at h'
      change _ = z0 k a - rm1KronDiff R (fun j ↦ ent T y (r1IdxE j) * p1U R (eP1 R 4)) k a
      rw [← h']; simp only [T, U, neg_add, add_mul, neg_mul, smul_mul_assoc, Finset.sum_mul, Finset.sum_neg_distrib]; abel
  }
  have hval_r : ∀ (M : SMatU R withPin) (i : SuccIdx),
      TwistEnd.val (p1SuccDataU R withPin) M i .e * p1U R (eP1 R 4) = TwistEnd.val _ M i .e :=
    fun M i ↦ (M.cut i .e).2
  have he4e4 : p1U R (eP1 R 4) * p1U R (eP1 R 4) = p1U (withPin := withPin) R (eP1 R 4) := by
    rw [← p1U_mul, eP1_idem]
  have hZ1 : ∀ k, zR3 k * p1U R (eP1 R 4) = zR3 k := fun k ↦ by
    dsimp only [zR3]
    rw [sub_mul, sub_mul, hval_r, Finset.sum_mul, ← p1U_mul,
      show xRel3 R k * eP1 R 4 = xRel3 R k from (xRel3_spec R k).right]
    simp_rw [mul_assoc, (nuJX_cut R (D := D) _ _).2]
  have hZ0 : ∀ k p, zR3S k p * p1U R (eP1 R 4) = zR3S k p := fun k p ↦ by
    dsimp only [zR3S]
    rw [sub_mul, hval_r, ← p1U_mul, show xRel3S R k p * eP1 R 4 = xRel3S R k p from (xRel3S_spec R k p).right]
  have hw_right : w * p1U R (eP1 R 4) = w := by
    dsimp only [w]; rw [sub_mul, hval_r, mul_assoc, hval_r]
  refine ⟨G, ⟨{
    κ := κ * p1U R (eP1 R 4)
    κ_mem := by simpa using SetLike.mul_mem_graded hκ_mem he4_mem
    κ_cut := ⟨by rw [← mul_assoc]; exact congrArg (· * _) hκ_left, by rw [mul_assoc, he4e4]⟩
    d_κ := by rw [hd_mul_e4 hκ_mem, hdκ]; exact hw_right
    g0_y := by
      change -(ent T y r0y8) * p1U R (eP1 R 4) = _
      rw [hκy, neg_mul, mul_assoc]
    g0_r := by
      change -(ent T y r0r8) * p1U R (eP1 R 4) = _
      rw [hκr, neg_mul, mul_assoc]
    c1 := fun k ↦ ent T y (p1IdxE k) * p1U R (eP1 R 4)
    c0 := fun k p ↦ ent T y (p0IdxE k p) * p1U R (eP1 R 4)
    c1_mem := fun k ↦ by
      have hm := SetLike.mul_mem_graded ((mem_grading_iff T).mp hy_mem (p1IdxE k)) he4_mem
      rw [add_zero] at hm
      fin_cases k <;> exact hm
    c1_cut := fun k ↦ ⟨by
      rw [← mul_assoc]; exact congrArg (· * _) (by
        have := f_ent T y (p1IdxE k); fin_cases k <;> exact this),
      by rw [mul_assoc, he4e4]⟩
    c0_mem := fun k p ↦ by
      have hm := SetLike.mul_mem_graded ((mem_grading_iff T).mp hy_mem (p0IdxE k p)) he4_mem
      rw [add_zero] at hm
      fin_cases k <;> fin_cases p <;> exact hm
    c0_cut := fun k p ↦ ⟨by
      rw [← mul_assoc]; exact congrArg (· * _) (by
        have := f_ent T y (p0IdxE k p); fin_cases k <;> fin_cases p <;> exact this),
      by rw [mul_assoc, he4e4]⟩
    d_c1 := fun k ↦ by
      have h := congrArg (ent T · (p1IdxE k)) hdy
      rw [d_nuCmp_p1 R y hyE k] at h
      have hz : ent T z (p1IdxE k) = zR3 k := by fin_cases k <;> rfl
      rw [hz] at h
      rw [hd_mul_e4 ((mem_grading_iff T).mp hy_mem (p1IdxE k))]
      change _ = _ * (ent T y (r1IdxE k.castSucc) * p1U R (eP1 R 4)) - zR3 k
      rw [← hZ1 k, ← h, sub_mul, mul_assoc]; abel
    d_c0 := fun k p ↦ by
      have h := congrArg (ent T · (p0IdxE k p)) hdy
      rw [ent_d, d_nuCmp_p0_sum R (ent T y) hyE k p] at h
      have hz : ent T z (p0IdxE k p) = zR3S k p := by fin_cases k <;> fin_cases p <;> rfl
      have hsgn : (sgn T (p0IdxE k p) : ℤ) = ((p0Deg p).negOnePow : ℤ) := by
        fin_cases k <;> fin_cases p <;> rfl
      rw [hz, hsgn] at h
      rw [hd_mul_e4 ((mem_grading_iff T).mp hy_mem (p0IdxE k p))]
      change _ = zR3S k p
      rw [← hZ0 k p, ← h]
      fin_cases k <;>
        simp only [succGammaP0Row, G, Fin.sum_univ_three, add_mul, sub_mul, neg_mul, mul_neg,
          ite_mul, zero_mul, mul_assoc, smul_mul_assoc] <;> split_ifs <;> abel }⟩⟩

/-- The homotopy `γ : ν' ∘ j ≈ X ∘ ν` exists. -/
theorem exists_succGamma (withPin : Bool) (D : SuccNuRel3Data R withPin) :
    Nonempty (SuccGammaData R withPin D) :=
  let ⟨G, _⟩ := exists_succGamma_norm R withPin D
  ⟨G⟩

/-- Existence of the full localized successor `SuccNuFullData R false` (and hence `withPin = true`
via `succNuFullForget R`), given acyclicity of `rel3C0` and `rel3C1` over `p1LocU R false`. -/
theorem exists_succNuFull
    (hC0 : IsAcyclic (push (p1LocUHom R false) (rel3C0 R false)))
    (hC1 : IsAcyclic (push (p1LocUHom R false) (rel3C1 R false))) :
    Nonempty (SuccNuFullData R false) := by
  obtain ⟨D⟩ := exists_succNuRel3 R false hC0 hC1
  obtain ⟨G⟩ := exists_succGamma R false D
  exact ⟨mkSuccNuFull R false D G⟩

end Gamma

end IntegralARC.ProjectiveLine
