/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccNuJ

/-! # The test at `∞` after splitting `ν`

Let `f : p1Alg → B` be a map of DG algebras inverting the tests of `𝒰` and suppose that
`ν|_∞` is homotopic to `c|_∞ · D' + b|_∞ · b'` over `B`. Then the test `p1TestUInf` is equivalent to
acyclicity of the three-term complex `tInf3` with entry `(1 + D') q₀ - V`.

This is used for the successor over `p1LocU` and for the predecessor over `p1LocV`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra
  IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

section Helpers

variable {R : Type} [CommRing R] {withPin : Bool}
  {B : DifferentialGradedAlgebra.{0, 0} R} (f : (p1Alg R withPin).Hom B)

/-- Image in `B` of an element of the path algebra. -/
abbrev fU (x : pathAlgebra R (P1V withPin)) : B.A := f.toAlgebraHom x

private lemma u_zero : fU f 0 = 0 := f.toAlgebraHom.map_zero

private lemma u_zeroA : f.toAlgebraHom (0 : (p1Alg R withPin).A) = 0 := f.toAlgebraHom.map_zero

private lemma u_neg (x : pathAlgebra R (P1V withPin)) : fU f (-x) = -fU f x :=
  f.toAlgebraHom.map_neg x

private lemma u_add (x y : pathAlgebra R (P1V withPin)) : fU f (x + y) = fU f x + fU f y :=
  f.toAlgebraHom.map_add x y

private lemma u_sub (x y : pathAlgebra R (P1V withPin)) : fU f (x - y) = fU f x - fU f y :=
  f.toAlgebraHom.map_sub x y

private lemma u_mul (x y : pathAlgebra R (P1V withPin)) : fU f (x * y) = fU f x * fU f y :=
  f.toAlgebraHom.map_mul x y

private lemma u_d (x : pathAlgebra R (P1V withPin)) : B.d (fU f x) = fU f (dP1 R x) :=
  (f.map_d x).symm

lemma fU_mem {d : ℤ} {x : pathAlgebra R (P1V withPin)} (hx : x ∈ (p1Alg R withPin).grading d) :
    fU f x ∈ B.grading d := f.map_grading d x hx

private lemma u_c0_d {a b : P1V withPin} {x : pathAlgebra R (P1V withPin)}
    (hx : Closed0 R a b x) : B.d (fU f x) = 0 :=
  (u_d f x).trans (by rw [hx.closed, u_zero])

private lemma u_d_mul_m1 {x y : B.A} (hx : x ∈ B.grading (-1)) :
    B.d (x * y) = B.d x * y - x * B.d y := by
  rw [DGA.leibniz_left B hx,
    show ((-1 : ℤ).negOnePow : ℤ) = -1 by decide, neg_one_zsmul, sub_eq_add_neg]

private lemma u_d_mul_m2 {x y : B.A} (hx : x ∈ B.grading (-2)) :
    B.d (x * y) = B.d x * y + x * B.d y := by
  rw [DGA.leibniz_left B hx,
    show ((-2 : ℤ).negOnePow : ℤ) = 1 by decide, one_zsmul]

private lemma u_d_mul_right0 {m : ℤ} {x y : B.A}
    (hx : x ∈ B.grading m) (hdy : B.d y = 0) :
    B.d (x * y) = B.d x * y := by
  rw [DGA.leibniz_left B hx, hdy, mul_zero, smul_zero, add_zero]

private lemma u_left_spec {a b : P1V withPin} {d : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R a b d x) (va : Fin 8) (hva : a = P1V.of withPin va) :
    fU f (eP1 R va) * fU f x = fU f x := by
  rw [← u_mul]; exact congrArg (fU f) (eP1_mul_left R (hva ▸ hx) va)

private lemma u_right_spec {a b : P1V withPin} {d : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R a b d x) (vb : Fin 8) (hvb : b = P1V.of withPin vb) :
    fU f x * fU f (eP1 R vb) = fU f x := by
  rw [← u_mul]; exact congrArg (fU f) (mul_eP1_right R (hvb ▸ hx) vb)

private lemma isAcyclic_of_reindex {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {T : Data A ι} (e : ι' ≃ ι) (h : IsAcyclic (reindex T e)) : IsAcyclic T :=
  isAcyclic_of_congr (fun i ↦ by simp [reindex]) (fun i ↦ by simp [reindex])
    (fun j i ↦ by simp [reindex]) (isAcyclic_reindex e.symm h)

private lemma np_0 : ((0 : ℤ).negOnePow : ℤ) = 1 := rfl
private lemma np_1 : ((1 : ℤ).negOnePow : ℤ) = -1 := rfl
private lemma np_m1 : ((-1 : ℤ).negOnePow : ℤ) = -1 := rfl
private lemma np_m2 : ((-2 : ℤ).negOnePow : ℤ) = 1 := rfl

private lemma eq_neg_of_neg_eq {G : Type} [AddGroup G] {a b : G} (h : -a = b) : a = -b := by
  rw [← neg_neg a, h]

private lemma gr_mul_eq {B : DifferentialGradedAlgebra.{0, 0} R} {d1 d2 d : ℤ} {x y : B.A}
    (hx : x ∈ B.grading d1) (hy : y ∈ B.grading d2) (h : d1 + d2 = d) :
    x * y ∈ B.grading d :=
  h ▸ SetLike.mul_mem_graded hx hy

end Helpers

section AlphaBeta

variable (R : Type) [CommRing R] {withPin : Bool}

/-- `t q₀` at `∞`. -/
abbrev αInf : pathAlgebra R (P1V withPin) := at_ R * aq0 R 2 * yQ R
/-- `t V` at `∞`. -/
abbrev βInf : pathAlgebra R (P1V withPin) := at_ R * aV R 3 * yQ R

lemma c0_αInf : Closed0 (withPin := withPin) R 4 7 (αInf R) :=
  ((c0_t R).mul (c0_aq0 R 2)).mul (c0_yQ R)

lemma c0_βInf : Closed0 (withPin := withPin) R 4 7 (βInf R) :=
  ((c0_t R).mul (c0_aV R 3)).mul (c0_yQ R)

end AlphaBeta

section InfReduction

variable {R : Type} [CommRing R] {withPin : Bool}
  {B : DifferentialGradedAlgebra.{0, 0} R} (f : (p1Alg R withPin).Hom B)

/-- A twisted complex over `B` on vertices of the diagram. -/
def mkUCol (n : ℕ) (v : Fin n → Fin 8) (deg : Fin n → ℤ)
    (δ : Fin n → Fin n → B.A)
    (hmem : ∀ j i, δ j i ∈ B.grading (deg i - deg j + 1))
    (hl : ∀ j i, fU f (eP1 R (v j)) * δ j i = δ j i)
    (hr : ∀ j i, δ j i * fU f (eP1 R (v i)) = δ j i)
    (hmc : ∀ j l, ∑ i, δ j i * δ i l + ((deg j).negOnePow : ℤ) • B.d (δ j l) = 0) :
    Data B (Fin n) where
  deg := deg
  f i := fU f (eP1 R (v i))
  f_mem i := fU_mem f (eP1_mem R (v i))
  f_idem i := by rw [← u_mul, eP1_idem]
  f_d i := by exact (u_d f (eP1 R (v i))).trans (by rw [eP1_d, u_zero])
  δ := δ
  δ_mem := hmem
  δ_left := hl
  δ_right := hr
  mc := hmc

/-- The 3-vertex complex `E_c (4, 0), Q₀ (6, 0) --((D' + e₄) α - β, xQ)--> Q₁ (7, -1)`. -/
def tInf3 (D' : B.A)
    (hD_mem : D' ∈ B.grading 0) (hD_l : fU f (eP1 R 4) * D' = D')
    (hD_d : B.d D' = 0) : Data B (Fin 3) :=
  let g := D' * fU f (αInf R) + fU f (αInf R) - fU f (βInf R)
  have hg_mem : g ∈ B.grading 0 :=
    Submodule.sub_mem _
      (Submodule.add_mem _ (by simpa using SetLike.mul_mem_graded hD_mem (fU_mem f (c0_αInf R).spec.deg))
        (fU_mem f (c0_αInf R).spec.deg))
      (fU_mem f (c0_βInf R).spec.deg)
  have hg_l : fU f (eP1 R 4) * g = g := by
    dsimp only [g]; rw [mul_sub, mul_add, ← mul_assoc, hD_l,
      u_left_spec f (c0_αInf R).spec 4 rfl, u_left_spec f (c0_βInf R).spec 4 rfl]
  have hg_r : g * fU f (eP1 R 7) = g := by
    dsimp only [g]; rw [sub_mul, add_mul, mul_assoc,
      u_right_spec f (c0_αInf R).spec 7 rfl, u_right_spec f (c0_βInf R).spec 7 rfl]
  have hg_d : B.d g = 0 := by
    dsimp only [g]; rw [map_sub, map_add, u_d_mul_right0 hD_mem (u_c0_d f (c0_αInf R)),
      hD_d, zero_mul, u_c0_d f (c0_αInf R), u_c0_d f (c0_βInf R), add_zero, sub_zero]
  mkUCol f 3 ![4, 6, 7] ![0, 0, -1]
    (fun j i ↦ match j.1, i.1 with | 0, 2 => g | 1, 2 => fU f (xQ R) | _, _ => 0)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact Submodule.zero_mem _ | exact hg_mem | exact fU_mem f (c0_xQ R).spec.deg)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact mul_zero _ | exact hg_l | exact u_left_spec f (c0_xQ R).spec 6 rfl)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact zero_mul _ | exact hg_r | exact u_right_spec f (c0_xQ R).spec 7 rfl)
    (fun j l ↦ by
      fin_cases j <;> fin_cases l <;>
        simp [Fin.sum_univ_three, hg_d, u_c0_d f (c0_xQ R)])

/-- Modified `p1TestUInf` replacing `ν|_∞` by `c|_∞ · D' + b|_∞ · b'`. -/
def uInfMod (D' b' : B.A)
    (hD_mem : D' ∈ B.grading 0) (hD_d : B.d D' = 0)
    (hb_mem : b' ∈ B.grading 0) (hb_d : B.d b' = 0) :
    Data B (Fin 5) :=
  let g := D' * fU f (αInf R) + fU f (αInf R) - fU f (βInf R)
  have hg_mem : g ∈ B.grading 0 :=
    Submodule.sub_mem _
      (Submodule.add_mem _ (by simpa using SetLike.mul_mem_graded hD_mem (fU_mem f (c0_αInf R).spec.deg))
        (fU_mem f (c0_αInf R).spec.deg))
      (fU_mem f (c0_βInf R).spec.deg)
  have hg_r : g * fU f (eP1 R 7) = g := by
    dsimp only [g]; rw [sub_mul, add_mul, mul_assoc,
      u_right_spec f (c0_αInf R).spec 7 rfl, u_right_spec f (c0_βInf R).spec 7 rfl]
  have hg_d : B.d g = 0 := by
    dsimp only [g]; rw [map_sub, map_add, u_d_mul_right0 hD_mem (u_c0_d f (c0_αInf R)),
      hD_d, zero_mul, u_c0_d f (c0_αInf R), u_c0_d f (c0_βInf R), add_zero, sub_zero]
  have hba_mem : b' * fU f (αInf R) ∈ B.grading 0 := by
    simpa using SetLike.mul_mem_graded hb_mem (fU_mem f (c0_αInf R).spec.deg)
  have hba_d : B.d (b' * fU f (αInf R)) = 0 := by
    rw [u_d_mul_right0 hb_mem (u_c0_d f (c0_αInf R)), hb_d, zero_mul]
  let f1 := fU f (ab R 2) * (b' * fU f (αInf R)) + fU f (ac R 3) * g
  let f0 := fU f (abR R 3) * (b' * fU f (αInf R)) + fU f (acR R 4) * g
  have hf1_d : B.d f1 = 0 := by
    dsimp only [f1]; rw [map_add,
      u_d_mul_right0 (fU_mem f (c0_ab R 2).spec.deg) hba_d, u_c0_d f (c0_ab R 2), zero_mul,
      u_d_mul_right0 (fU_mem f (c0_ac R 3).spec.deg) hg_d, u_c0_d f (c0_ac R 3), zero_mul, add_zero]
  have hf0_d : B.d f0 = fU f (xR R) * f1 := by
    dsimp only [f0, f1]; rw [map_add,
      u_d_mul_right0 (fU_mem f (HasSpec.ofLabel R (.abvR 1 3) rfl).deg) hba_d,
      u_d_mul_right0 (fU_mem f (HasSpec.ofLabel R (.cR 4) rfl).deg) hg_d,
      u_d, u_d, dP1_pA R (.abvR 1 3) rfl, dP1_pA R (.cR 4) rfl]
    simp [p1LabelBoundary, u_mul, mul_add, mul_assoc]
  mkUCol f 5 ![2, 3, 5, 6, 7] ![1, 0, -1, 0, -1]
    (fun j i ↦ match j.1, i.1 with
      | 0, 1 => fU f (xR R)
      | 1, 2 => fU f (ab R 2 * at_ R)
      | 0, 2 => fU f (abR R 3 * at_ R)
      | 1, 4 => f1
      | 0, 4 => f0
      | 3, 4 => fU f (xQ R)
      | _, _ => 0)
    (fun j i ↦ by
      split
      · case h_1 hj hi => rw [show j = 0 from Fin.ext hj, show i = 1 from Fin.ext hi]; exact fU_mem f (c0_xR R).spec.deg
      · case h_2 hj hi => rw [show j = 1 from Fin.ext hj, show i = 2 from Fin.ext hi]; exact fU_mem f ((c0_ab R 2).mul (c0_t R)).spec.deg
      · case h_3 hj hi => rw [show j = 0 from Fin.ext hj, show i = 2 from Fin.ext hi]; exact fU_mem f ((HasSpec.ofLabel R (.abvR 1 3) rfl).mul (c0_t R).spec).deg
      · case h_4 hj hi => rw [show j = 1 from Fin.ext hj, show i = 4 from Fin.ext hi]; exact Submodule.add_mem _ (gr_mul_eq (fU_mem f (c0_ab R 2).spec.deg) hba_mem rfl) (gr_mul_eq (fU_mem f (c0_ac R 3).spec.deg) hg_mem rfl)
      · case h_5 hj hi => rw [show j = 0 from Fin.ext hj, show i = 4 from Fin.ext hi]; exact Submodule.add_mem _ (gr_mul_eq (fU_mem f (HasSpec.ofLabel R (.abvR 1 3) rfl).deg) hba_mem rfl) (gr_mul_eq (fU_mem f (HasSpec.ofLabel R (.cR 4) rfl).deg) hg_mem rfl)
      · case h_6 hj hi => rw [show j = 3 from Fin.ext hj, show i = 4 from Fin.ext hi]; exact fU_mem f (c0_xQ R).spec.deg
      · exact Submodule.zero_mem _)
    (fun j i ↦ by
      split
      · case h_1 hj hi => rw [show j = 0 from Fin.ext hj]; exact u_left_spec f (c0_xR R).spec 2 rfl
      · case h_2 hj hi => rw [show j = 1 from Fin.ext hj]; exact u_left_spec f ((c0_ab R 2).mul (c0_t R)).spec 3 rfl
      · case h_3 hj hi => rw [show j = 0 from Fin.ext hj]; exact u_left_spec f ((HasSpec.ofLabel R (.abvR 1 3) rfl).mul (c0_t R).spec) 2 rfl
      · case h_4 hj hi =>
          rw [show j = 1 from Fin.ext hj]; change fU f (eP1 R 3) * f1 = f1; dsimp only [f1]
          rw [mul_add, ← mul_assoc (fU f (eP1 R 3)), u_left_spec f (c0_ab R 2).spec 3 rfl,
            ← mul_assoc (fU f (eP1 R 3)), u_left_spec f (c0_ac R 3).spec 3 rfl]
      · case h_5 hj hi =>
          rw [show j = 0 from Fin.ext hj]; change fU f (eP1 R 2) * f0 = f0; dsimp only [f0]
          rw [mul_add, ← mul_assoc (fU f (eP1 R 2)), u_left_spec f (HasSpec.ofLabel R (.abvR 1 3) rfl) 2 rfl,
            ← mul_assoc (fU f (eP1 R 2)), u_left_spec f (HasSpec.ofLabel R (.cR 4) rfl) 2 rfl]
      · case h_6 hj hi => rw [show j = 3 from Fin.ext hj]; exact u_left_spec f (c0_xQ R).spec 6 rfl
      · exact mul_zero _)
    (fun j i ↦ by
      split
      · case h_1 hj hi => rw [show i = 1 from Fin.ext hi]; exact u_right_spec f (c0_xR R).spec 3 rfl
      · case h_2 hj hi => rw [show i = 2 from Fin.ext hi]; exact u_right_spec f ((c0_ab R 2).mul (c0_t R)).spec 5 rfl
      · case h_3 hj hi => rw [show i = 2 from Fin.ext hi]; exact u_right_spec f ((HasSpec.ofLabel R (.abvR 1 3) rfl).mul (c0_t R).spec) 5 rfl
      · case h_4 hj hi =>
          rw [show i = 4 from Fin.ext hi]; change f1 * fU f (eP1 R 7) = f1; dsimp only [f1]
          rw [add_mul, mul_assoc (fU f (ab R 2)), mul_assoc b', u_right_spec f (c0_αInf R).spec 7 rfl, mul_assoc, hg_r]
      · case h_5 hj hi =>
          rw [show i = 4 from Fin.ext hi]; change f0 * fU f (eP1 R 7) = f0; dsimp only [f0]
          rw [add_mul, mul_assoc (fU f (abR R 3)), mul_assoc b', u_right_spec f (c0_αInf R).spec 7 rfl, mul_assoc, hg_r]
      · case h_6 hj hi => rw [show i = 4 from Fin.ext hi]; exact u_right_spec f (c0_xQ R).spec 7 rfl
      · exact zero_mul _)
    (fun j l ↦ by
      have habR_d : B.d (fU f (abR R 3 * at_ R)) = fU f (xR R) * fU f (ab R 2 * at_ R) := by
        rw [u_d, dP1_mul_right_closed R (HasSpec.ofLabel R (.abvR 1 3) rfl) (c0_t R).closed, dP1_pA]
        simp [p1LabelBoundary, u_mul, mul_assoc]
      fin_cases j <;> fin_cases l <;>
        simp [Fin.sum_univ_five, u_c0_d f (c0_xR R), u_c0_d f ((c0_ab R 2).mul (c0_t R)),
          u_c0_d f (c0_xQ R), habR_d, hf1_d, hf0_d, neg_one_zsmul])

lemma uInfMod_acyclic
    (hT9 : IsAcyclic (push f
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin 9))))
    (D' b' p1 p0 : B.A)
    (hD_mem : D' ∈ B.grading 0) (hD_d : B.d D' = 0)
    (hb_mem : b' ∈ B.grading 0) (hb_d : B.d b' = 0)
    (hp1_mem : p1 ∈ B.grading (-1)) (hp0_mem : p0 ∈ B.grading (-2))
    (hp1_l : fU f (eP1 R 3) * p1 = p1) (hp0_l : fU f (eP1 R 2) * p0 = p0)
    (hdp1 : B.d p1 = fU f (ac R 3) * D' + fU f (ab R 2) * b' - fU f (av R 2))
    (hdp0 : fU f (xR R) * p1 - B.d p0 = fU f (acR R 4) * D' + fU f (abR R 3) * b' - fU f (avR R 3)) :
    IsAcyclic (uInfMod f D' b' hD_mem hD_d hb_mem hb_d) := by
  let M := uInfMod f D' b' hD_mem hD_d hb_mem hb_d
  let T : Data B (Fin 5) := push (f)
    (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin 9))
  let q1 := p1 * fU f (αInf R)
  let q0 := p0 * fU f (αInf R)
  have hq1_mem : q1 ∈ B.grading (-1) := by
    simpa using SetLike.mul_mem_graded hp1_mem (fU_mem f (c0_αInf R).spec.deg)
  have hq0_mem : q0 ∈ B.grading (-2) := by
    simpa using SetLike.mul_mem_graded hp0_mem (fU_mem f (c0_αInf R).spec.deg)
  have hdq1 : T.δ 1 4 + B.d q1 = M.δ 1 4 := by
    change fU f (uInfF R) + B.d (p1 * fU f (αInf R)) =
      fU f (ab R 2) * (b' * fU f (αInf R)) + fU f (ac R 3) * (D' * fU f (αInf R) + fU f (αInf R) - fU f (βInf R))
    rw [u_d_mul_right0 hp1_mem (u_c0_d f (c0_αInf R)), hdp1]
    unfold uInfF αInf βInf
    simp only [u_add, u_sub, u_neg, u_mul, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul,
      neg_neg, mul_assoc, sub_eq_add_neg, neg_add]; abel
  have hdq0 : T.δ 0 4 + fU f (xR R) * q1 - B.d q0 = M.δ 0 4 := by
    change fU f (uInfH R) + fU f (xR R) * (p1 * fU f (αInf R)) - B.d (p0 * fU f (αInf R)) =
      fU f (abR R 3) * (b' * fU f (αInf R)) + fU f (acR R 4) * (D' * fU f (αInf R) + fU f (αInf R) - fU f (βInf R))
    rw [u_d_mul_right0 hp0_mem (u_c0_d f (c0_αInf R)), ← mul_assoc, add_sub_assoc, ← sub_mul, hdp0]
    unfold uInfH αInf βInf
    simp only [u_add, u_sub, u_neg, u_mul, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul,
      neg_neg, mul_assoc, sub_eq_add_neg, neg_add]; abel
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let x' : (module T).M :=
    (⟨fun | 0 => ent M x 0 + q0 * ent M x 4 | 1 => ent M x 1 + q1 * ent M x 4 | i => ent M x i,
      fun i ↦ by
        fin_cases i
        · change T.f 0 * (ent M x 0 + q0 * ent M x 4) = ent M x 0 + q0 * ent M x 4; dsimp only [q0]
          rw [mul_add, show T.f 0 * ent M x 0 = ent M x 0 from f_ent M x 0,
            ← mul_assoc (T.f 0), ← mul_assoc (T.f 0),
            show T.f 0 * p0 = p0 from hp0_l]
        · change T.f 1 * (ent M x 1 + q1 * ent M x 4) = ent M x 1 + q1 * ent M x 4; dsimp only [q1]
          rw [mul_add, show T.f 1 * ent M x 1 = ent M x 1 from f_ent M x 1,
            ← mul_assoc (T.f 1), ← mul_assoc (T.f 1),
            show T.f 1 * p1 = p1 from hp1_l]
        · exact f_ent M x 2
        · exact f_ent M x 3
        · exact f_ent M x 4⟩ : sub T)
  have hx4 : B.d (ent M x 4) = 0 := by
    have h := congrArg (ent M · 4) hdx; rw [ent_d, Fin.sum_univ_five] at h
    change 0 * ent M x 0 + 0 * ent M x 1 + 0 * ent M x 2 + 0 * ent M x 3 + 0 * ent M x 4 +
      (-1 : ℤ) • B.d (ent M x 4) = 0 at h
    simpa only [zero_mul, zero_add, neg_one_zsmul, neg_eq_zero] using h
  have hx' : x' ∈ (module T).grading (m + 1) := fun i ↦ by
    fin_cases i
    · refine Submodule.add_mem _ ((mem_grading_iff M).mp hx 0) ?_
      have hm := SetLike.mul_mem_graded hq0_mem ((mem_grading_iff M).mp hx 4)
      rwa [show -2 + (m + 1 - M.deg 4) = m + 1 - T.deg 0 by change -2 + (m + 1 - -1) = m + 1 - 1; omega] at hm
    · refine Submodule.add_mem _ ((mem_grading_iff M).mp hx 1) ?_
      have hm := SetLike.mul_mem_graded hq1_mem ((mem_grading_iff M).mp hx 4)
      rwa [show -1 + (m + 1 - M.deg 4) = m + 1 - T.deg 1 by change -1 + (m + 1 - -1) = m + 1 - 0; omega] at hm
    · exact (mem_grading_iff M).mp hx 2
    · exact (mem_grading_iff M).mp hx 3
    · exact (mem_grading_iff M).mp hx 4
  have hdx' : (module T).d x' = 0 := ent_ext T (funext fun i ↦ by
    have hi := congrArg (ent M · i) hdx; rw [ent_d, Fin.sum_univ_five] at hi ⊢
    fin_cases i
    · change 0 * ent M x 0 + fU f (xR R) * ent M x 1 + fU f (abR R 3 * at_ R) * ent M x 2 +
        0 * ent M x 3 + M.δ 0 4 * ent M x 4 + (-1 : ℤ) • B.d (ent M x 0) = 0 at hi
      simp only [zero_mul, zero_add, add_zero, neg_one_zsmul] at hi
      change fU f 0 * (ent M x 0 + q0 * ent M x 4) + fU f (xR R) * (ent M x 1 + q1 * ent M x 4) +
        fU f (abR R 3 * at_ R) * ent M x 2 + fU f 0 * ent M x 3 + fU f (uInfH R) * ent M x 4 +
        (-1 : ℤ) • B.d (ent M x 0 + q0 * ent M x 4) = 0
      simp only [u_zero, zero_mul, zero_add, add_zero, neg_one_zsmul]
      rw [mul_add, map_add, u_d_mul_m2 hq0_mem, hx4, mul_zero, add_zero]
      have hre : fU f (xR R) * ent M x 1 + fU f (xR R) * (q1 * ent M x 4) +
          fU f (abR R 3 * at_ R) * ent M x 2 + fU f (uInfH R) * ent M x 4 +
          -(B.d (ent M x 0) + B.d q0 * ent M x 4) =
          fU f (xR R) * ent M x 1 + fU f (abR R 3 * at_ R) * ent M x 2 +
          M.δ 0 4 * ent M x 4 + -B.d (ent M x 0) := by
        rw [← hdq0]; change _ = fU f (xR R) * ent M x 1 + fU f (abR R 3 * at_ R) * ent M x 2 +
          (fU f (uInfH R) + fU f (xR R) * q1 - B.d q0) * ent M x 4 + -B.d (ent M x 0)
        simp only [add_mul, sub_mul, neg_mul, mul_assoc, sub_eq_add_neg, neg_add]; abel
      rw [hre]; exact hi
    · change 0 * ent M x 0 + 0 * ent M x 1 + fU f (ab R 2 * at_ R) * ent M x 2 +
        0 * ent M x 3 + M.δ 1 4 * ent M x 4 + (1 : ℤ) • B.d (ent M x 1) = 0 at hi
      simp only [zero_mul, zero_add, add_zero, one_smul] at hi
      change fU f 0 * (ent M x 0 + q0 * ent M x 4) + fU f 0 * (ent M x 1 + q1 * ent M x 4) +
        fU f (ab R 2 * at_ R) * ent M x 2 + fU f 0 * ent M x 3 + fU f (uInfF R) * ent M x 4 +
        (1 : ℤ) • B.d (ent M x 1 + q1 * ent M x 4) = 0
      simp only [u_zero, zero_mul, zero_add, add_zero, one_smul]
      rw [map_add, u_d_mul_m1 hq1_mem, hx4, mul_zero, sub_zero]
      have hre : fU f (ab R 2 * at_ R) * ent M x 2 + fU f (uInfF R) * ent M x 4 +
          (B.d (ent M x 1) + B.d q1 * ent M x 4) =
          fU f (ab R 2 * at_ R) * ent M x 2 + M.δ 1 4 * ent M x 4 + B.d (ent M x 1) := by
        rw [← hdq1]; change _ = fU f (ab R 2 * at_ R) * ent M x 2 +
          (fU f (uInfF R) + B.d q1) * ent M x 4 + B.d (ent M x 1)
        simp only [add_mul]; abel
      rw [hre]; exact hi
    · change 0 * ent M x 0 + 0 * ent M x 1 + 0 * ent M x 2 + 0 * ent M x 3 + 0 * ent M x 4 +
        (-1 : ℤ) • B.d (ent M x 2) = 0 at hi
      change fU f 0 * (ent M x 0 + q0 * ent M x 4) + fU f 0 * (ent M x 1 + q1 * ent M x 4) +
        fU f 0 * ent M x 2 + fU f 0 * ent M x 3 + fU f 0 * ent M x 4 +
        (-1 : ℤ) • B.d (ent M x 2) = 0
      simpa only [u_zero, zero_mul, zero_add] using hi
    · change 0 * ent M x 0 + 0 * ent M x 1 + 0 * ent M x 2 + 0 * ent M x 3 + fU f (xQ R) * ent M x 4 +
        (1 : ℤ) • B.d (ent M x 3) = 0 at hi
      change fU f 0 * (ent M x 0 + q0 * ent M x 4) + fU f 0 * (ent M x 1 + q1 * ent M x 4) +
        fU f 0 * ent M x 2 + fU f 0 * ent M x 3 + fU f (xQ R) * ent M x 4 +
        (1 : ℤ) • B.d (ent M x 3) = 0
      simpa only [u_zero, zero_mul, zero_add] using hi
    · change fU f 0 * (ent M x 0 + q0 * ent M x 4) + fU f 0 * (ent M x 1 + q1 * ent M x 4) +
        fU f 0 * ent M x 2 + fU f 0 * ent M x 3 + fU f 0 * ent M x 4 +
        (-1 : ℤ) • B.d (ent M x 4) = 0
      simp only [u_zero, zero_mul, zero_add, hx4, smul_zero])
  have hT_ac : IsAcyclic T := hT9
  obtain ⟨u, hu_mem, hdu⟩ := DifferentialGradedModule.exists_d_eq_of_acyclic hT_ac m x' hx' hdx'
  have hu4 : B.d (ent T u 4) = -ent M x 4 := by
    have h : ent T ((module T).d u) 4 = ent T x' 4 := congrArg (ent T · 4) hdu
    rw [ent_d, Fin.sum_univ_five] at h
    change fU f 0 * ent T u 0 + fU f 0 * ent T u 1 + fU f 0 * ent T u 2 + fU f 0 * ent T u 3 +
      fU f 0 * ent T u 4 + (-1 : ℤ) • B.d (ent T u 4) = ent M x 4 at h
    simp only [u_zero, zero_mul, zero_add, add_zero, neg_one_zsmul] at h
    exact eq_neg_of_neg_eq h
  let y : (module M).M :=
    (⟨fun | 0 => ent T u 0 - q0 * ent T u 4 | 1 => ent T u 1 - q1 * ent T u 4 | i => ent T u i,
      fun i ↦ by
        fin_cases i
        · change M.f 0 * (ent T u 0 - q0 * ent T u 4) = ent T u 0 - q0 * ent T u 4; dsimp only [q0]
          rw [mul_sub, show M.f 0 * ent T u 0 = ent T u 0 from f_ent T u 0,
            ← mul_assoc (M.f 0), ← mul_assoc (M.f 0),
            show M.f 0 * p0 = p0 from hp0_l]
        · change M.f 1 * (ent T u 1 - q1 * ent T u 4) = ent T u 1 - q1 * ent T u 4; dsimp only [q1]
          rw [mul_sub, show M.f 1 * ent T u 1 = ent T u 1 from f_ent T u 1,
            ← mul_assoc (M.f 1), ← mul_assoc (M.f 1),
            show M.f 1 * p1 = p1 from hp1_l]
        · exact f_ent T u 2
        · exact f_ent T u 3
        · exact f_ent T u 4⟩ : sub M)
  refine ⟨y, fun i ↦ ?_, ent_ext M (funext fun i ↦ ?_)⟩
  · fin_cases i
    · exact Submodule.sub_mem _ ((mem_grading_iff T).mp hu_mem 0)
        (gr_mul_eq hq0_mem (show ent T u 4 ∈ B.grading (m - -1) from (mem_grading_iff T).mp hu_mem 4) (by change -2 + (m - -1) = m - 1; omega))
    · exact Submodule.sub_mem _ ((mem_grading_iff T).mp hu_mem 1)
        (gr_mul_eq hq1_mem (show ent T u 4 ∈ B.grading (m - -1) from (mem_grading_iff T).mp hu_mem 4) (by change -1 + (m - -1) = m - 0; omega))
    · exact (mem_grading_iff T).mp hu_mem 2
    · exact (mem_grading_iff T).mp hu_mem 3
    · exact (mem_grading_iff T).mp hu_mem 4
  · have hi : ent T ((module T).d u) i = ent T x' i := congrArg (ent T · i) hdu
    rw [ent_d, Fin.sum_univ_five] at hi ⊢
    fin_cases i
    · change fU f 0 * ent T u 0 + fU f (xR R) * ent T u 1 + fU f (abR R 3 * at_ R) * ent T u 2 +
        fU f 0 * ent T u 3 + fU f (uInfH R) * ent T u 4 +
        (-1 : ℤ) • B.d (ent T u 0) = ent M x 0 + q0 * ent M x 4 at hi
      simp only [u_zero, zero_mul, zero_add, add_zero, neg_one_zsmul] at hi
      change 0 * ent M y 0 + fU f (xR R) * (ent T u 1 - q1 * ent T u 4) +
        fU f (abR R 3 * at_ R) * ent T u 2 + 0 * ent T u 3 + M.δ 0 4 * ent T u 4 +
        (-1 : ℤ) • B.d (ent T u 0 - q0 * ent T u 4) = ent M x 0
      simp only [zero_mul, zero_add, add_zero, neg_one_zsmul]
      rw [mul_sub, map_sub, u_d_mul_m2 hq0_mem, hu4, ← hdq0]
      change fU f (xR R) * ent T u 1 - fU f (xR R) * (q1 * ent T u 4) +
        fU f (abR R 3 * at_ R) * ent T u 2 +
        (fU f (uInfH R) + fU f (xR R) * q1 - B.d q0) * ent T u 4 +
        -(B.d (ent T u 0) - (B.d q0 * ent T u 4 + q0 * -ent M x 4)) = ent M x 0
      simp only [add_mul, sub_mul, mul_neg, neg_mul, mul_assoc, sub_eq_add_neg, neg_add, neg_neg]
      rw [show fU f (xR R) * ent T u 1 + -(fU f (xR R) * (q1 * ent T u 4)) +
        fU f (abR R 3 * at_ R) * ent T u 2 +
        (fU f (uInfH R) * ent T u 4 + fU f (xR R) * (q1 * ent T u 4) + -(B.d q0 * ent T u 4)) +
        (-(B.d (ent T u 0)) + (B.d q0 * ent T u 4 + -(q0 * ent M x 4))) =
        (fU f (xR R) * ent T u 1 + fU f (abR R 3 * at_ R) * ent T u 2 +
          fU f (uInfH R) * ent T u 4 + -(B.d (ent T u 0))) + -(q0 * ent M x 4) by abel, hi]
      abel
    · change fU f 0 * ent T u 0 + fU f 0 * ent T u 1 + fU f (ab R 2 * at_ R) * ent T u 2 +
        fU f 0 * ent T u 3 + fU f (uInfF R) * ent T u 4 +
        (1 : ℤ) • B.d (ent T u 1) = ent M x 1 + q1 * ent M x 4 at hi
      simp only [u_zero, zero_mul, zero_add, add_zero, one_smul] at hi
      change 0 * ent M y 0 + 0 * ent M y 1 + fU f (ab R 2 * at_ R) * ent T u 2 +
        0 * ent T u 3 + M.δ 1 4 * ent T u 4 +
        (1 : ℤ) • B.d (ent T u 1 - q1 * ent T u 4) = ent M x 1
      simp only [zero_mul, zero_add, add_zero, one_smul]
      rw [map_sub, u_d_mul_m1 hq1_mem, hu4, ← hdq1]
      change fU f (ab R 2 * at_ R) * ent T u 2 + (fU f (uInfF R) + B.d q1) * ent T u 4 +
        (B.d (ent T u 1) - (B.d q1 * ent T u 4 - q1 * -ent M x 4)) = ent M x 1
      simp only [add_mul, mul_neg, sub_neg_eq_add]
      rw [show fU f (ab R 2 * at_ R) * ent T u 2 +
        (fU f (uInfF R) * ent T u 4 + B.d q1 * ent T u 4) +
        (B.d (ent T u 1) - (B.d q1 * ent T u 4 + q1 * ent M x 4)) =
        (fU f (ab R 2 * at_ R) * ent T u 2 + fU f (uInfF R) * ent T u 4 +
          B.d (ent T u 1)) - q1 * ent M x 4 by abel, hi]
      abel
    · change fU f 0 * ent T u 0 + fU f 0 * ent T u 1 + fU f 0 * ent T u 2 + fU f 0 * ent T u 3 +
        fU f 0 * ent T u 4 + (-1 : ℤ) • B.d (ent T u 2) = ent M x 2 at hi
      change 0 * ent M y 0 + 0 * ent M y 1 + 0 * ent T u 2 + 0 * ent T u 3 + 0 * ent T u 4 +
        (-1 : ℤ) • B.d (ent T u 2) = ent M x 2
      simpa only [u_zero, zero_mul, zero_add] using hi
    · change fU f 0 * ent T u 0 + fU f 0 * ent T u 1 + fU f 0 * ent T u 2 + fU f 0 * ent T u 3 +
        fU f (xQ R) * ent T u 4 + (1 : ℤ) • B.d (ent T u 3) = ent M x 3 at hi
      change 0 * ent M y 0 + 0 * ent M y 1 + 0 * ent T u 2 + 0 * ent T u 3 + fU f (xQ R) * ent T u 4 +
        (1 : ℤ) • B.d (ent T u 3) = ent M x 3
      simpa only [u_zero, zero_mul, zero_add] using hi
    · change 0 * ent M y 0 + 0 * ent M y 1 + 0 * ent T u 2 + 0 * ent T u 3 + 0 * ent T u 4 +
        (-1 : ℤ) • B.d (ent T u 4) = ent M x 4
      simp only [zero_mul, zero_add, neg_one_zsmul, hu4, neg_neg]

/-- The 5-vertex complex `E_b(4, 0), E_c(4, 0), H(5, -1), Q₀(6, 0), Q₁(7, -1)` linking
`uInfMod` and `tInf3` via `kInf` and `TInv`. -/
def tInf5 (D' b' : B.A)
    (hD_mem : D' ∈ B.grading 0) (hD_l : fU f (eP1 R 4) * D' = D')
    (hD_d : B.d D' = 0)
    (hb_mem : b' ∈ B.grading 0) (hb_l : fU f (eP1 R 4) * b' = b')
    (hb_d : B.d b' = 0) : Data B (Fin 5) :=
  let g := D' * fU f (αInf R) + fU f (αInf R) - fU f (βInf R)
  have hg_mem : g ∈ B.grading 0 :=
    Submodule.sub_mem _
      (Submodule.add_mem _ (by simpa using SetLike.mul_mem_graded hD_mem (fU_mem f (c0_αInf R).spec.deg))
        (fU_mem f (c0_αInf R).spec.deg))
      (fU_mem f (c0_βInf R).spec.deg)
  have hg_l : fU f (eP1 R 4) * g = g := by
    dsimp only [g]; rw [mul_sub, mul_add, ← mul_assoc, hD_l,
      u_left_spec f (c0_αInf R).spec 4 rfl, u_left_spec f (c0_βInf R).spec 4 rfl]
  have hg_r : g * fU f (eP1 R 7) = g := by
    dsimp only [g]; rw [sub_mul, add_mul, mul_assoc,
      u_right_spec f (c0_αInf R).spec 7 rfl, u_right_spec f (c0_βInf R).spec 7 rfl]
  have hg_d : B.d g = 0 := by
    dsimp only [g]; rw [map_sub, map_add, u_d_mul_right0 hD_mem (u_c0_d f (c0_αInf R)),
      hD_d, zero_mul, u_c0_d f (c0_αInf R), u_c0_d f (c0_βInf R), add_zero, sub_zero]
  mkUCol f 5 ![4, 4, 5, 6, 7] ![0, 0, -1, 0, -1]
    (fun j i ↦ match j.1, i.1 with
      | 0, 2 => fU f (at_ R)
      | 0, 4 => b' * fU f (αInf R)
      | 1, 4 => g
      | 3, 4 => fU f (xQ R)
      | _, _ => 0)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact Submodule.zero_mem _
        | exact fU_mem f (c0_t R).spec.deg
        | exact (by simpa using SetLike.mul_mem_graded hb_mem (fU_mem f (c0_αInf R).spec.deg))
        | exact hg_mem
        | exact fU_mem f (c0_xQ R).spec.deg)
    (fun j i ↦ by
      have hba_l : fU f (eP1 R 4) * (b' * fU f (αInf R)) = b' * fU f (αInf R) := by
        rw [← mul_assoc, hb_l]
      fin_cases j <;> fin_cases i <;>
        (dsimp only; first
          | exact mul_zero _
          | exact u_left_spec f (c0_t R).spec 4 rfl
          | exact hba_l
          | exact hg_l
          | exact u_left_spec f (c0_xQ R).spec 6 rfl))
    (fun j i ↦ by
      have hba_r : b' * fU f (αInf R) * fU f (eP1 R 7) = b' * fU f (αInf R) := by
        rw [mul_assoc, u_right_spec f (c0_αInf R).spec 7 rfl]
      fin_cases j <;> fin_cases i <;>
        (dsimp only; first
          | exact zero_mul _
          | exact u_right_spec f (c0_t R).spec 5 rfl
          | exact hba_r
          | exact hg_r
          | exact u_right_spec f (c0_xQ R).spec 7 rfl))
    (fun j l ↦ by
      have hba_d : B.d (b' * fU f (αInf R)) = 0 := by
        rw [u_d_mul_right0 hb_mem (u_c0_d f (c0_αInf R)), hb_d, zero_mul]
      fin_cases j <;> fin_cases l <;>
        simp [Fin.sum_univ_five, u_c0_d f (c0_t R), hba_d, hg_d, u_c0_d f (c0_xQ R)])

set_option maxHeartbeats 1600000 in
lemma tInf3_acyclic
    (hT0 : IsAcyclic (push f
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin 0))))
    (hK : IsAcyclic (push f (kInf R withPin)))
    (D' b' : B.A)
    (hD_mem : D' ∈ B.grading 0) (hD_l : fU f (eP1 R 4) * D' = D')
    (hD_d : B.d D' = 0)
    (hb_mem : b' ∈ B.grading 0) (hb_l : fU f (eP1 R 4) * b' = b')
    (hb_d : B.d b' = 0)
    (hM : IsAcyclic (uInfMod f D' b' hD_mem hD_d hb_mem hb_d)) :
    IsAcyclic (tInf3 f D' hD_mem hD_l hD_d) := by
  let T5 := tInf5 f D' b' hD_mem hD_l hD_d hb_mem hb_l hb_d
  let M := uInfMod f D' b' hD_mem hD_d hb_mem hb_d
  let F : MapData T5 M :=
    { φ := fun j i ↦ match j.1, i.1 with
        | 0, 0 => fU f (abR R 3) | 1, 0 => fU f (ab R 2)
        | 0, 1 => fU f (acR R 4) | 1, 1 => fU f (ac R 3)
        | 2, 2 => fU f (eP1 R 5) | 3, 3 => fU f (eP1 R 6) | 4, 4 => fU f (eP1 R 7)
        | _, _ => 0
      mem := fun j i ↦ by
        split
        · case h_1 hj hi => rw [show j = 0 from Fin.ext hj, show i = 0 from Fin.ext hi]; exact fU_mem f (HasSpec.ofLabel R (.abvR 1 3) rfl).deg
        · case h_2 hj hi => rw [show j = 1 from Fin.ext hj, show i = 0 from Fin.ext hi]; exact fU_mem f (c0_ab R 2).spec.deg
        · case h_3 hj hi => rw [show j = 0 from Fin.ext hj, show i = 1 from Fin.ext hi]; exact fU_mem f (HasSpec.ofLabel R (.cR 4) rfl).deg
        · case h_4 hj hi => rw [show j = 1 from Fin.ext hj, show i = 1 from Fin.ext hi]; exact fU_mem f (c0_ac R 3).spec.deg
        · case h_5 hj hi => rw [show j = 2 from Fin.ext hj, show i = 2 from Fin.ext hi]; exact fU_mem f (eP1_mem R 5)
        · case h_6 hj hi => rw [show j = 3 from Fin.ext hj, show i = 3 from Fin.ext hi]; exact fU_mem f (eP1_mem R 6)
        · case h_7 hj hi => rw [show j = 4 from Fin.ext hj, show i = 4 from Fin.ext hi]; exact fU_mem f (eP1_mem R 7)
        · exact Submodule.zero_mem _
      left := fun j i ↦ by
        split
        · case h_1 hj _ => rw [show j = 0 from Fin.ext hj]; exact u_left_spec f (HasSpec.ofLabel R (.abvR 1 3) rfl) 2 rfl
        · case h_2 hj _ => rw [show j = 1 from Fin.ext hj]; exact u_left_spec f (c0_ab R 2).spec 3 rfl
        · case h_3 hj _ => rw [show j = 0 from Fin.ext hj]; exact u_left_spec f (HasSpec.ofLabel R (.cR 4) rfl) 2 rfl
        · case h_4 hj _ => rw [show j = 1 from Fin.ext hj]; exact u_left_spec f (c0_ac R 3).spec 3 rfl
        · case h_5 hj _ => rw [show j = 2 from Fin.ext hj]; exact (u_mul f _ _).symm.trans (congrArg (fU f) (eP1_idem R 5))
        · case h_6 hj _ => rw [show j = 3 from Fin.ext hj]; exact (u_mul f _ _).symm.trans (congrArg (fU f) (eP1_idem R 6))
        · case h_7 hj _ => rw [show j = 4 from Fin.ext hj]; exact (u_mul f _ _).symm.trans (congrArg (fU f) (eP1_idem R 7))
        · exact mul_zero _
      right := fun j i ↦ by
        split
        · case h_1 _ hi => rw [show i = 0 from Fin.ext hi]; exact u_right_spec f (HasSpec.ofLabel R (.abvR 1 3) rfl) 4 rfl
        · case h_2 _ hi => rw [show i = 0 from Fin.ext hi]; exact u_right_spec f (c0_ab R 2).spec 4 rfl
        · case h_3 _ hi => rw [show i = 1 from Fin.ext hi]; exact u_right_spec f (HasSpec.ofLabel R (.cR 4) rfl) 4 rfl
        · case h_4 _ hi => rw [show i = 1 from Fin.ext hi]; exact u_right_spec f (c0_ac R 3).spec 4 rfl
        · case h_5 _ hi => rw [show i = 2 from Fin.ext hi]; exact (u_mul f _ _).symm.trans (congrArg (fU f) (eP1_idem R 5))
        · case h_6 _ hi => rw [show i = 3 from Fin.ext hi]; exact (u_mul f _ _).symm.trans (congrArg (fU f) (eP1_idem R 6))
        · case h_7 _ hi => rw [show i = 4 from Fin.ext hi]; exact (u_mul f _ _).symm.trans (congrArg (fU f) (eP1_idem R 7))
        · exact zero_mul _
      chain := fun j l ↦ by
        have hg_r : (D' * fU f (αInf R) + fU f (αInf R) - fU f (βInf R)) * fU f (eP1 R 7) =
            D' * fU f (αInf R) + fU f (αInf R) - fU f (βInf R) := by
          rw [sub_mul, add_mul, mul_assoc, u_right_spec f (c0_αInf R).spec 7 rfl,
            u_right_spec f (c0_βInf R).spec 7 rfl]
        have he_d : ∀ v : Fin 8, B.d (fU f (eP1 R v)) = 0 :=
          fun v ↦ (u_d f (eP1 R v)).trans (by rw [eP1_d, u_zero])
        fin_cases j <;> fin_cases l <;>
          simp only [T5, M, tInf5, uInfMod, mkUCol, sgn, Fin.sum_univ_five, Fin.isValue,
            Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).1 = 3 from rfl,
            show (4 : Fin 5).1 = 4 from rfl, Fin.val_mk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            np_0, np_1, np_m1, one_smul, neg_one_zsmul, zero_mul, mul_zero, add_zero, zero_add,
            map_zero, smul_zero, he_d, u_c0_d f (c0_ab R 2), u_c0_d f (c0_ac R 3)]
        · rw [u_d, dP1_pA R (.abvR 1 3) rfl, p1LabelBoundary, u_mul,
            show ((![1, 0, -1, 0, -1] : Fin 5 → ℤ) ⟨0, by decide⟩).negOnePow = -1 from rfl,
            Units.val_neg, Units.val_one, neg_one_zsmul, add_neg_cancel]
        · rw [u_d, dP1_pA R (.cR 4) rfl, p1LabelBoundary, u_mul,
            show ((![1, 0, -1, 0, -1] : Fin 5 → ℤ) ⟨0, by decide⟩).negOnePow = -1 from rfl,
            Units.val_neg, Units.val_one, neg_one_zsmul, add_neg_cancel]
        · rw [u_right_spec f ((HasSpec.ofLabel R (.abvR 1 3) rfl).mul (c0_t R).spec) 5 rfl, u_mul]
        · rw [add_mul, mul_assoc (fU f (abR R 3)), mul_assoc (b'), u_right_spec f (c0_αInf R).spec 7 rfl,
            mul_assoc (fU f (acR R 4)), hg_r]
        · rw [u_right_spec f ((c0_ab R 2).mul (c0_t R)).spec 5 rfl, u_mul]
        · rw [add_mul, mul_assoc (fU f (ab R 2)), mul_assoc (b'), u_right_spec f (c0_αInf R).spec 7 rfl,
            mul_assoc (fU f (ac R 3)), hg_r]
        · rw [u_right_spec f (c0_xQ R).spec 7 rfl, u_left_spec f (c0_xQ R).spec 6 rfl] }
  have hT5 : IsAcyclic T5 := by
    refine isAcyclic_of_cone F hM ?_
    let p : Fin 5 ⊕ Fin 5 → Bool
      | .inl k | .inr k => decide (k.1 < 2)
    have hp : ∀ j i : Fin 5 ⊕ Fin 5, p i = true → ¬ p j = true → (cone F).δ j i = 0 := by
      rintro (⟨j, hj'⟩ | ⟨j, hj'⟩) (⟨i, hi'⟩ | ⟨i, hi'⟩) hi hj <;>
        (dsimp only [p] at hi hj; rw [decide_eq_true_eq] at hi hj)
      · interval_cases i <;> interval_cases j <;> rfl
      · interval_cases i <;> interval_cases j <;> rfl
      · rfl
      · interval_cases i <;> interval_cases j <;> exact neg_zero
    refine isAcyclic_of_split (cone F) (fun x ↦ p x = true) hp ?_ ?_
    · let eK : { x : Fin 5 ⊕ Fin 5 // p x = true } ≃ Fin 4 :=
        { toFun := fun ⟨x, _⟩ ↦ match x with
            | .inl k => if k.1 = 0 then 0 else 1
            | .inr k => if k.1 = 0 then 2 else 3
          invFun := fun k ↦ match k.1 with
            | 0 => ⟨.inl 0, rfl⟩ | 1 => ⟨.inl 1, rfl⟩ | 2 => ⟨.inr 0, rfl⟩ | _ => ⟨.inr 1, rfl⟩
          left_inv := fun ⟨x, hx⟩ ↦ by rcases x with ⟨a, ha⟩ | ⟨a, ha⟩ <;> (dsimp only [p] at hx; rw [decide_eq_true_eq] at hx; interval_cases a <;> rfl)
          right_inv := fun k ↦ by fin_cases k <;> rfl }
      let ε : Fin 4 → ℤˣ := fun k ↦ match k.1 with | 0 | 1 => 1 | _ => -1
      have hzA : (f).toAlgebraHom (0 : (p1Alg R withPin).A) = 0 := u_zeroA f
      have hzP : fU f 0 = 0 := u_zero f
      refine isAcyclic_of_congr
        (T₁ := reindex (changeSign (shift (push (f) (kInf R withPin)) 1) ε) eK)
        (fun ⟨x, hx⟩ ↦ by rcases x with ⟨a, ha⟩ | ⟨a, ha⟩ <;> (dsimp only [p] at hx; rw [decide_eq_true_eq] at hx; interval_cases a <;> rfl))
        (fun ⟨x, hx⟩ ↦ by rcases x with ⟨a, ha⟩ | ⟨a, ha⟩ <;> (dsimp only [p] at hx; rw [decide_eq_true_eq] at hx; interval_cases a <;> rfl))
        (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
          rcases j with ⟨j, hj'⟩ | ⟨j, hj'⟩ <;> rcases i with ⟨i, hi'⟩ | ⟨i, hi'⟩ <;>
            (dsimp only [p] at hj hi; rw [decide_eq_true_eq] at hj hi; interval_cases j <;> interval_cases i)
          all_goals
            dsimp only [reindex, changeSign, shift, push, kInf, kInfMat, mkP1Col, subBy, cone,
              F, M, T5, uInfMod, tInf5, mkUCol, eK, ε, Equiv.coe_fn_mk]
            simp only [Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
              mul_one, one_mul, neg_mul, mul_neg, neg_neg, one_zsmul, neg_one_zsmul,
              Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
              ↓reduceIte, Nat.reduceEqDiff, hzP, hzA, neg_zero, zsmul_zero]
          all_goals first
            | rfl
            | exact (congrArg Neg.neg (u_neg f (xR R))).trans (neg_neg _))
        (isAcyclic_reindex eK (isAcyclic_changeSign ε (isAcyclic_shift 1 (hK))))
    · let eP : Fin 3 ⊕ Fin 3 ≃ { x : Fin 5 ⊕ Fin 5 // ¬ p x = true } :=
        { toFun
            | .inl 0 => ⟨.inl 2, by simp [p]⟩ | .inl 1 => ⟨.inl 3, by simp [p]⟩ | .inl 2 => ⟨.inl 4, by simp [p]⟩
            | .inr 0 => ⟨.inr 2, by simp [p]⟩ | .inr 1 => ⟨.inr 3, by simp [p]⟩ | .inr 2 => ⟨.inr 4, by simp [p]⟩
          invFun := fun ⟨x, _⟩ ↦ match x with
            | .inl 2 => .inl 0 | .inl 3 => .inl 1 | .inl 4 => .inl 2
            | .inr 2 => .inr 0 | .inr 3 => .inr 1 | .inr 4 => .inr 2 | _ => .inl 0
          left_inv := fun x ↦ by rcases x with a | a <;> fin_cases a <;> rfl
          right_inv := fun ⟨x, hx⟩ ↦ by rcases x with a | a <;> fin_cases a <;> first | rfl | (simp [p] at hx; done) }
      refine isAcyclic_of_reindex eP (isAcyclic_pairMatch _ (fun _ ↦ 1)
        (fun a ↦ by fin_cases a <;> rfl) (fun a ↦ by fin_cases a <;> rfl)
        (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
        (fun a b ↦ by fin_cases a <;> fin_cases b <;> first | exact (one_zsmul _).symm | rfl))
  let q : Fin 5 → Bool | 0 | 2 => true | _ => false
  have hq : ∀ j i : Fin 5, q i = true → ¬ q j = true → T5.δ j i = 0 := by
    intro j i hi hj; fin_cases i <;> fin_cases j <;>
      first | (simp [q] at hi; done) | (simp [q] at hj; done) | rfl
  have hSub : IsAcyclic (subBy T5 (fun i ↦ q i = true) hq) := by
    let eT : { i : Fin 5 // q i = true } ≃ Fin 2 :=
      { toFun := fun ⟨i, _⟩ ↦ if i.1 = 0 then 0 else 1
        invFun := fun k ↦ if k.1 = 0 then ⟨0, rfl⟩ else ⟨2, rfl⟩
        left_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> first | rfl | (simp [q] at hi; done)
        right_inv := fun k ↦ by fin_cases k <;> rfl }
    refine isAcyclic_of_congr
      (T₁ := reindex (push (f)
        (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin 0))) eT)
      (fun ⟨i, hi⟩ ↦ by fin_cases i <;> first | rfl | (simp [q] at hi; done))
      (fun ⟨i, hi⟩ ↦ by fin_cases i <;> first | rfl | (simp [q] at hi; done))
      (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
        fin_cases j <;> fin_cases i <;>
          first | (simp [q] at hj; done) | (simp [q] at hi; done) | exact u_zeroA f | rfl)
      (isAcyclic_reindex eT (hT0))
  let e3 : Fin 3 ≃ { i : Fin 5 // ¬ q i = true } :=
    { toFun | 0 => ⟨1, by simp [q]⟩ | 1 => ⟨3, by simp [q]⟩ | 2 => ⟨4, by simp [q]⟩
      invFun := fun ⟨i, _⟩ ↦ match i.1 with | 1 => 0 | 3 => 1 | _ => 2
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> first | rfl | (simp [q] at hi; done) }
  exact isAcyclic_of_congr
    (fun k ↦ by fin_cases k <;> rfl) (fun k ↦ by fin_cases k <;> rfl)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> rfl)
    (isAcyclic_reindex e3 (isAcyclic_quot_of_split T5 (fun i ↦ q i = true) hq hT5 hSub))

end InfReduction

end IntegralARC.ProjectiveLine
