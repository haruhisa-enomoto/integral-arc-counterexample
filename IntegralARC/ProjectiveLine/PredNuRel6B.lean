/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredNuRel6

/-! # `ι`-comparison homotopy `iotaDiff0` on `P₀` (Proposition 3.9, Step 4)

Constructs the degree-`0` chain map `eIota0 : P₀ → R̃(-1)₀` given by
`(xP * predIota00 .p0, yP * predIota01 .p0, -(predIota1 .p1r + yP * predIotaRX .p0 - xP * predIotaRY .p0))`
and the `Tri2_1` homotopy `iotaDiff0` (`iotaDiff0`, `iotaDiff0Y`, `iotaDiff0X`) comparing
`eIota0 * (j₀, jY, jX)` against `(aiota00, -(yP * iotaDiff1 - aiotaRY), xP * iotaDiff00 + R6.z0_0 * yR - aiotaR0)`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded IntegralARC.Lift IntegralARC.Kernel
  IntegralARC.Kernel.TwistCol
open scoped BigOperators

section IotaDiff0

variable (R : Type) [CommRing R] (D : PredData R) (I : PredIotaData R D)
  (U : PredNuInfData R) (R6 : PredRel6Data R D I U)

private lemma np0_r6b : ((Int.negOnePow 0 : ℤˣ) : ℤ) = 1 := rfl
private lemma npm1_r6b : ((Int.negOnePow (-1) : ℤˣ) : ℤ) = -1 := rfl

private lemma vspec_sum_r6b {ι : Type} [Fintype ι] {l r : Fin 8} {d : ℤ} {f : ι → (vAlg R).A}
    (hf : ∀ i, VSpec R l r d (f i)) : VSpec R l r d (∑ i, f i) :=
  ⟨by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hf i).left,
   by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (hf i).right,
   Submodule.sum_mem _ fun i _ ↦ (hf i).mem⟩

/-- Degree-`0` chain map `eIota0 : P₀ → R̃(-1)₀`. -/
def eIota0 (p : PredRm1Idx) : (vAlg R).A :=
  match p with
  | .r0x r => p1V R (xP R) * pVal R (predIota00 R D I) .p0 r.1
  | .r0y r => p1V R (yP R) * pVal R (predIota01 R D I) .p0 r.1
  | .r0r s => -(pVal R (predIota1 R D I) .p1r s.1 +
      p1V R (yP R) * pVal R (predIotaRX R D) .p0 s.1 -
      p1V R (xP R) * pVal R (predIotaRY R D) .p0 s.1)

lemma eIota0_spec (p : PredRm1Idx) : VSpec R 0 p.base p.deg (eIota0 R D I p) := by
  have hxP := (VSpec.ofC0 (c0_xP R))
  have hyP := (VSpec.ofC0 (c0_yP R))
  cases p with
  | r0x r => exact (hxP.mul (iotaDiff00_phi_spec R D I r)).cast_deg (by ring)
  | r0y r =>
    have h01 : VSpec R 1 r.1.base r.1.deg (pVal R (predIota01 R D I) .p0 r.1) :=
      ⟨((predIota01 R D I).cut .p0 r.1).1, ((predIota01 R D I).cut .p0 r.1).2,
        by have := predIota01_mem R D I .p0 r.1
           change pVal R (predIota01 R D I) .p0 r.1 ∈ (vAlg R).grading (0 + r.1.deg - 0) at this
           rwa [show 0 + r.1.deg - 0 = r.1.deg by omega] at this⟩
    exact (hyP.mul h01).cast_deg (by ring)
  | r0r s =>
    have h1 : VSpec R 0 s.1.base (s.1.deg - 1) (pVal R (predIota1 R D I) .p1r s.1) :=
      ⟨((predIota1 R D I).cut .p1r s.1).1, ((predIota1 R D I).cut .p1r s.1).2,
        by have := predIota1_mem R D I .p1r s.1
           change pVal R (predIota1 R D I) .p1r s.1 ∈ (vAlg R).grading (0 + s.1.deg - 1) at this
           rwa [show 0 + s.1.deg - 1 = s.1.deg - 1 by omega] at this⟩
    have hrx : VSpec R 1 s.1.base (s.1.deg - 1) (pVal R (predIotaRX R D) .p0 s.1) :=
      ⟨((predIotaRX R D).cut .p0 s.1).1, ((predIotaRX R D).cut .p0 s.1).2,
        by have := predIotaRX_mem R D .p0 s.1
           change pVal R (predIotaRX R D) .p0 s.1 ∈ (vAlg R).grading (-1 + s.1.deg - 0) at this
           rwa [show (-1 : ℤ) + s.1.deg - 0 = s.1.deg - 1 by omega] at this⟩
    have hry : VSpec R 1 s.1.base (s.1.deg - 1) (pVal R (predIotaRY R D) .p0 s.1) :=
      ⟨((predIotaRY R D).cut .p0 s.1).1, ((predIotaRY R D).cut .p0 s.1).2,
        by have := predIotaRY_mem R D .p0 s.1
           change pVal R (predIotaRY R D) .p0 s.1 ∈ (vAlg R).grading (-1 + s.1.deg - 0) at this
           rwa [show (-1 : ℤ) + s.1.deg - 0 = s.1.deg - 1 by omega] at this⟩
    exact ((h1.add ((hyP.mul hrx).cast_deg (by ring))).sub ((hxP.mul hry).cast_deg (by ring))).neg

lemma eIota0_d (q : PredRm1Idx) :
    (vAlg R).d (eIota0 R D I q) = ∑ p : PredRm1Idx, eIota0 R D I p * predRm1Delta R D p q := by
  have hxP := VClosed0.ofC0 (c0_xP (withPin := true) R)
  have hyP := VClosed0.ofC0 (c0_yP (withPin := true) R)
  rw [sum_predRm1Idx]
  cases q with
  | r0x r =>
    simp only [eIota0, predRm1Delta, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [vd_mul0_cl R hxP.spec.mem hxP.closed, iotaDiff00_phi_d R D I r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ (mul_assoc ..).symm
  | r0y r =>
    simp only [eIota0, predRm1Delta, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    have h := eIota01_d R D I (.r0x r)
    rw [sum_predRm1Idx] at h
    simp only [eIota01, predRm1Delta, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at h
    rw [vd_mul0_cl R hyP.spec.mem hyP.closed, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ (mul_assoc ..).symm
  | r0r s =>
    have h1 := congrArg (fun M ↦ pVal R M .p1r s.1) (pD_predIota1 R D I)
    have hrx := congrArg (fun M ↦ pVal R M .p0 s.1) (pD_predIotaRX R D I)
    have hry := congrArg (fun M ↦ pVal R M .p0 s.1) (pD_predIotaRY R D I)
    change TwistEnd.val (p1PredData R D) (TwistEnd.dLin (p1PredData R D) (predIota1 R D I)) .p1r s.1 = 0 at h1
    change TwistEnd.val (p1PredData R D) (TwistEnd.dLin (p1PredData R D) (predIotaRX R D)) .p0 s.1 = _ at hrx
    change TwistEnd.val (p1PredData R D) (TwistEnd.dLin (p1PredData R D) (predIotaRY R D)) .p0 s.1 = _ at hry
    rw [TwistEnd.val_dLin_homog (p1PredData R D) (predIota1_mem R D I) .p1r s.1] at h1
    rw [TwistEnd.val_dLin_homog (p1PredData R D) (predIotaRX_mem R D) .p0 s.1] at hrx
    rw [TwistEnd.val_dLin_homog (p1PredData R D) (predIotaRY_mem R D) .p0 s.1] at hry
    have hL1 : ∑ i : PredIdx, p1PredDelta R D .p1r i * pVal R (predIota1 R D I) i s.1 =
        p1V R (yP R) * pVal R (predIota1 R D I) .p1x s.1 - p1V R (xP R) * pVal R (predIota1 R D I) .p1y s.1 := by
      rw [Finset.sum_eq_add .p1x .p1y (by decide) (fun i _ hi ↦ by
        rw [show p1PredDelta R D .p1r i = 0 by cases i with | p1x => exact absurd rfl hi.1 | p1y => exact absurd rfl hi.2 | _ => rfl, zero_mul]) (by simp) (by simp)]
      simp only [p1PredDelta, p1V_neg, neg_mul, ← sub_eq_add_neg]
    have hLp0 : ∀ M : PMat R D, ∑ i : PredIdx, p1PredDelta R D .p0 i * pVal R M i s.1 = 0 := fun M ↦
      Finset.sum_eq_zero fun i _ ↦ by rw [show p1PredDelta R D .p0 i = 0 by cases i <;> rfl, zero_mul]
    have hRr : ∀ (a : PredIdx) (M : PMat R D), ∑ i : PredIdx, pVal R M a i * p1PredDelta R D i s.1 =
        ∑ t : R1Idx, pVal R M a t.1 * p1PredDelta R D t.1 s.1 := fun a M ↦
      sum_subtype_of_zero (fun i : PredIdx ↦ i.vert = 3) _ fun i hi ↦ by
        rw [p1PredDelta_vert R D i s.1 (s.2.symm ▸ hi), mul_zero]
    have hPX : pVal R (predXP R D * predIota1 R D I) .p0 s.1 = pVal R (predIota1 R D I) .p1x s.1 := by
      change ∑ i : PredIdx, pVal R (predXP R D) .p0 i * pVal R (predIota1 R D I) i s.1 = _
      rw [Finset.sum_eq_single .p1x (fun i _ hi ↦ by unfold predXP; rw [val_pSingle, ite_eq_right (fun ⟨_, h⟩ ↦ hi h), zero_mul]) (by simp)]
      unfold predXP; rw [val_pSingle, ite_eq_left ⟨rfl, rfl⟩, eV_idem, show PredIdx.p0.base = PredIdx.p1x.base from rfl, eV_idem]; exact ((predIota1 R D I).cut .p1x s.1).1
    have hPY : pVal R (predYP R D * predIota1 R D I) .p0 s.1 = pVal R (predIota1 R D I) .p1y s.1 := by
      change ∑ i : PredIdx, pVal R (predYP R D) .p0 i * pVal R (predIota1 R D I) i s.1 = _
      rw [Finset.sum_eq_single .p1y (fun i _ hi ↦ by unfold predYP; rw [val_pSingle, ite_eq_right (fun ⟨_, h⟩ ↦ hi h), zero_mul]) (by simp)]
      unfold predYP; rw [val_pSingle, ite_eq_left ⟨rfl, rfl⟩, eV_idem, show PredIdx.p0.base = PredIdx.p1y.base from rfl, eV_idem]; exact ((predIota1 R D I).cut .p1y s.1).1
    have h01X : pVal R (predIota01 R D I * predXR R D) .p0 s.1 =
        ∑ r : R0Idx, pVal R (predIota01 R D I) .p0 r.1 * pVal R (predXR R D) r.1 s.1 :=
      sum_subtype_of_zero (fun r : PredIdx ↦ r.vert = 2)
        (fun r ↦ pVal R (predIota01 R D I) .p0 r * pVal R (predXR R D) r s.1) fun r hr ↦ by
        rw [pVal_predXR_cut R r s.1 (Or.inl hr), mul_zero]
    have h00Y : pVal R (predIota00 R D I * predYR R D) .p0 s.1 =
        ∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * pVal R (predYR R D) r.1 s.1 :=
      sum_subtype_of_zero (fun r : PredIdx ↦ r.vert = 2)
        (fun r ↦ pVal R (predIota00 R D I) .p0 r * pVal R (predYR R D) r s.1) fun r hr ↦ by
        rw [pVal_predYR_cut R r s.1 (Or.inl hr), mul_zero]
    change (∑ i : PredIdx, p1PredDelta R D .p1r i * pVal R (predIota1 R D I) i s.1) +
      ((1 : ℤ).negOnePow : ℤ) • (vAlg R).d (pVal R (predIota1 R D I) .p1r s.1) -
      ((0 : ℤ).negOnePow : ℤ) • (∑ i : PredIdx, pVal R (predIota1 R D I) .p1r i * p1PredDelta R D i s.1) = 0 at h1
    rw [show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl, np0_r6b, neg_one_zsmul, one_zsmul, hL1, hRr] at h1
    change (∑ i : PredIdx, p1PredDelta R D .p0 i * pVal R (predIotaRX R D) i s.1) +
      ((0 : ℤ).negOnePow : ℤ) • (vAlg R).d (pVal R (predIotaRX R D) .p0 s.1) -
      ((-1 : ℤ).negOnePow : ℤ) • (∑ i : PredIdx, pVal R (predIotaRX R D) .p0 i * p1PredDelta R D i s.1) = _ at hrx
    change (∑ i : PredIdx, p1PredDelta R D .p0 i * pVal R (predIotaRY R D) i s.1) +
      ((0 : ℤ).negOnePow : ℤ) • (vAlg R).d (pVal R (predIotaRY R D) .p0 s.1) -
      ((-1 : ℤ).negOnePow : ℤ) • (∑ i : PredIdx, pVal R (predIotaRY R D) .p0 i * p1PredDelta R D i s.1) = _ at hry
    rw [np0_r6b, npm1_r6b, one_zsmul, neg_one_zsmul, hLp0, hRr, pVal_sub, hPX, h01X, zero_add, sub_neg_eq_add] at hrx
    rw [np0_r6b, npm1_r6b, one_zsmul, neg_one_zsmul, hLp0, hRr, pVal_sub, hPY, h00Y, zero_add, sub_neg_eq_add] at hry
    have hd1 : (vAlg R).d (pVal R (predIota1 R D I) .p1r s.1) =
        p1V R (yP R) * pVal R (predIota1 R D I) .p1x s.1 - p1V R (xP R) * pVal R (predIota1 R D I) .p1y s.1 -
        ∑ t : R1Idx, pVal R (predIota1 R D I) .p1r t.1 * p1PredDelta R D t.1 s.1 := by
      exact (fun {G : Type} [AddCommGroup G] {a d b : G} (h : a + -d - b = 0) ↦
        (eq_of_sub_eq_zero (by rw [show d - (a - b) = -(a + -d - b) by abel, h, neg_zero]) : d = a - b)) h1
    have hdrx := eq_sub_of_add_eq hrx
    have hdry := eq_sub_of_add_eq hry
    dsimp only [eIota0, predRm1Delta]
    rw [vd_neg, vd_sub, vd_add, hd1, vd_mul0_cl R hyP.spec.mem hyP.closed, hdrx,
      vd_mul0_cl R hxP.spec.mem hxP.closed, hdry]
    simp only [mul_add, mul_sub, mul_neg, neg_mul, neg_neg, add_mul, sub_mul,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, mul_assoc]; abel

/-- `l = 0` counterpart of `iotaDiff00E` (`c : Fin 12`, deg `-2`, `4 ⟶ 0`). -/
def iotaDiff0ZE (c : Fin 12) : (vAlg R).A :=
  match c.1 with
  | 1 => -(R6.z0_0 * p1V R (aaR R 0))
  | 2 => R6.z0_0 * p1V R (aaR R 1) + R6.z0_1 * p1V R (aa R 0)
  | 3 => R6.z0_0 * p1V R (aaR R 2) + R6.z0_1 * p1V R (aa R 1) + D.inf.wSecond.h₀
  | 4 => -(R6.z0_0 * p1V R (abR R 0))
  | 5 => R6.z0_0 * p1V R (abR R 1) + R6.z0_1 * p1V R (ab R 0)
  | 6 => R6.z0_0 * p1V R (abR R 2) + R6.z0_1 * p1V R (ab R 1)
  | 7 => -(R6.z0_0 * p1V R (acR R 0))
  | 8 => R6.z0_0 * p1V R (acR R 1) + R6.z0_1 * p1V R (ac R 0)
  | 9 => R6.z0_0 * p1V R (acR R 2) + R6.z0_1 * p1V R (ac R 1)
  | 10 => R6.z0_0 * p1V R (acR R 3) + R6.z0_1 * p1V R (ac R 2) + (hc2Null R).h₀
  | _ => 0

def iotaDiff0Beta (a : Fin 17) : (vAlg R).A :=
  match a.1 with
  | 0 => p1V R (aiota00 R)
  | 1 => p1V R (yP R) * iotaDiff1 R D I - p1V R (aiotaRY R)
  | 2 => -(p1V R (xP R) * iotaDiff00 R D I U R6 + R6.z0_0 * p1V R (yR R) - p1V R (aiotaR0 R))
  | 16 => p1V R (yP R) * iotaDiff1Row R D I 11 * p1V R (xQ R) -
      p1V R (xP R) * iotaDiff00Row R D I U R6 11 * p1V R (yQ R) +
      (∑ c : Fin 12, (p1V R (xP R) * iotaDiff00Row R D I U R6 c + iotaDiff0ZE R D I U R6 c) * p1V R (tri2Corr16 R c.1)) +
      I.r2IL.w₀ + R6.r2_diff.v₀ * p1V R (yQ R) - cancelT_dp0 R (hc2tNull R) * p1V R (aV R 3 * yQ R)
  | k =>
      (if h1 : 1 ≤ tri2In1Map k ∧ tri2In1Map k ≤ 10 then
        -(p1V R (yP R) * iotaDiff1Row R D I ⟨tri2In1Map k, by omega⟩) else 0) +
      (if h2 : 1 ≤ tri2In2Map k ∧ tri2In2Map k ≤ 10 then
        p1V R (xP R) * iotaDiff00Row R D I U R6 ⟨tri2In2Map k, by omega⟩ +
          iotaDiff0ZE R D I U R6 ⟨tri2In2Map k, by omega⟩ else 0) +
      (if k = 7 then -D.zero.u.h₀ else 0)

def iotaDiff0Cocycle (_ : Unit) (a : Fin 17) : (vAlg R).A :=
  (∑ p : PredRm1Idx, eIota0 R D I p * predJ0Row R D p a) - iotaDiff0Beta R D I U R6 a

/-- Explicit `Tri2_1` homotopy rows comparing `eIota0 * (j₀, jY, jX)` to
`(aiota00, -(yP * iotaDiff1 - aiotaRY), xP * iotaDiff00 + R6.z0_0 * yR - aiotaR0)`. -/
def iotaDiff0Row (b : Fin 17) : (vAlg R).A :=
  -drinRowContract R (.inl 8) (iotaDiff0Cocycle R D I U R6) PUnit.unit b

def iotaDiff0 : (vAlg R).A := iotaDiff0Row R D I U R6 0
def iotaDiff0Y : (vAlg R).A := iotaDiff0Row R D I U R6 1
def iotaDiff0X : (vAlg R).A := iotaDiff0Row R D I U R6 2

private lemma iotaDiff0ZE_spec (c : Fin 12) : VSpec R 0 4 (-2) (iotaDiff0ZE R D I U R6 c) := by
  have h0 : ∀ {x : PA R}, HasSpec R 2 4 (-1) x → VSpec R 0 4 (-2) (R6.z0_0 * p1V R x) :=
    fun hx ↦ R6.z0_0_spec.mul (VSpec.ofHS hx)
  have h1s : ∀ {x : PA R}, Closed0 R 3 4 x → VSpec R 0 4 (-2) (R6.z0_1 * p1V R x) :=
    fun hx ↦ (R6.z0_1_spec.mul (VSpec.ofC0 hx)).cast_deg (by ring)
  rcases c with ⟨cn, hcn⟩; interval_cases cn <;> dsimp only [iotaDiff0ZE]
  · exact VSpec.zero
  · exact (h0 (HasSpec.ofLabel R (.abvR 0 0) rfl)).neg
  · exact (h0 (HasSpec.ofLabel R (.abvR 0 1) rfl)).add (h1s (c0_aa R 0))
  · exact ((h0 (HasSpec.ofLabel R (.abvR 0 2) rfl)).add (h1s (c0_aa R 1))).add D.inf.wSecond.h₀_spec
  · exact (h0 (HasSpec.ofLabel R (.abvR 1 0) rfl)).neg
  · exact (h0 (HasSpec.ofLabel R (.abvR 1 1) rfl)).add (h1s (c0_ab R 0))
  · exact (h0 (HasSpec.ofLabel R (.abvR 1 2) rfl)).add (h1s (c0_ab R 1))
  · exact (h0 (HasSpec.ofLabel R (.cR 0) rfl)).neg
  · exact (h0 (HasSpec.ofLabel R (.cR 1) rfl)).add (h1s (c0_ac R 0))
  · exact (h0 (HasSpec.ofLabel R (.cR 2) rfl)).add (h1s (c0_ac R 1))
  · exact ((h0 (HasSpec.ofLabel R (.cR 3) rfl)).add (h1s (c0_ac R 2))).add (hc2Null R).h₀_spec
  · exact VSpec.zero

private lemma iotaDiff0ZE_d (c : Fin 12) (h1 : 1 ≤ c.1) (h2 : c.1 ≤ 10) :
    (vAlg R).d (iotaDiff0ZE R D I U R6 c) =
      p1V R (xP R) * iotaDiff00E R D I U R6 c +
      R6.z0_0 * p1V R (yR R * tri2_0In R c.1) +
      match c.1 with
      | 1 => p1V R (aiota01 R * aaR R 0)
      | 2 => p1V R (-(aiota01 R * aaR R 1) + aiotaRX R * aa R 0)
      | 3 => p1V R (-(aiota01 R * aaR R 2) + aiotaRX R * aa R 1 + sw1 R)
      | 4 => p1V R (aiota01 R * abR R 0)
      | 5 => p1V R (-(aiota01 R * abR R 1) + aiotaRX R * ab R 0) + p1V R (xP R) * D.zero.u.h₁
      | 6 => p1V R (-(aiota01 R * abR R 2) + aiotaRX R * ab R 1)
      | 7 => p1V R (aiota01 R * acR R 0)
      | 8 => p1V R (-(aiota01 R * acR R 1) + aiotaRX R * ac R 0)
      | 9 => p1V R (-(aiota01 R * acR R 2) + aiotaRX R * ac R 1)
      | _ => p1V R (-(aiota01 R * acR R 3) + aiotaRX R * ac R 2 + sc2i R) := by
  have hd0 : ∀ (lblR : P1Label) (lbl0 : PA R) (hpin : lblR.isPin = false),
      dP1 (withPin := true) R (pA R lblR hpin) = yR R * lbl0 →
      (vAlg R).d (-(R6.z0_0 * p1V R (pA R lblR hpin))) =
        p1V R (xP R) * -(R6.z1_0 * p1V R (pA R lblR hpin)) +
        R6.z0_0 * p1V R (yR R * lbl0) + p1V R (aiota01 R * pA R lblR hpin) := fun lblR lbl0 _ hdr ↦ by
    rw [vd_neg, vd_mul_m1 R R6.z0_0_spec.mem, R6.dz0_0, p1V_d, hdr]
    simp only [p1V_mul, sub_mul, mul_neg, neg_mul, neg_neg, mul_assoc]; abel
  have hds : ∀ (lblR : P1Label) (lbl0 lbl1 : PA R) (hpin : lblR.isPin = false),
      dP1 (withPin := true) R (pA R lblR hpin) = xR R * lbl0 - yR R * lbl1 →
      Closed0 R 3 4 lbl0 →
      (vAlg R).d (R6.z0_0 * p1V R (pA R lblR hpin) + R6.z0_1 * p1V R lbl0) =
        p1V R (xP R) * (R6.z1_0 * p1V R (pA R lblR hpin) + R6.z1_1 * p1V R lbl0) +
        R6.z0_0 * p1V R (yR R * lbl1) + p1V R (-(aiota01 R * pA R lblR hpin) + aiotaRX R * lbl0) := by
    intro lblR lbl0 lbl1 _ hdr hc0
    rw [vd_add, vd_mul_m1 R R6.z0_0_spec.mem, R6.dz0_0, p1V_d, hdr,
      vd_mul_rcl R R6.z0_1_spec.mem (VClosed0.ofC0 hc0).closed, R6.dz0_1]
    simp only [p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]; abel
  rcases c with ⟨cn, hcn⟩; simp only [Fin.val_mk] at h1 h2 ⊢
  interval_cases cn
  · exact hd0 (.abvR 0 0) (aa R 0) rfl (by rw [dp_pA]; rfl)
  · exact hds (.abvR 0 1) (aa R 0) (aa R 1) rfl (by rw [dp_pA]; rfl) (c0_aa R 0)
  · simp only [iotaDiff0ZE, iotaDiff00E, Fin.val_mk]; rw [vd_add, hds (.abvR 0 2) (aa R 1) (aa R 2) rfl (by rw [dp_pA]; rfl) (c0_aa R 1), D.inf.wSecond.dh₀]
    simp only [tri2_0In, p1V_add, mul_sub]; abel
  · exact hd0 (.abvR 1 0) (ab R 0) rfl (by rw [dp_pA]; rfl)
  · simp only [iotaDiff0ZE, iotaDiff00E, Fin.val_mk]; rw [hds (.abvR 1 1) (ab R 0) (ab R 1) rfl (by rw [dp_pA]; rfl) (c0_ab R 0)]
    simp only [tri2_0In, mul_sub]; abel
  · exact hds (.abvR 1 2) (ab R 1) (ab R 2) rfl (by rw [dp_pA]; rfl) (c0_ab R 1)
  · exact hd0 (.cR 0) (ac R 0) rfl (by rw [dp_pA]; rfl)
  · exact hds (.cR 1) (ac R 0) (ac R 1) rfl (by rw [dp_pA]; rfl) (c0_ac R 0)
  · exact hds (.cR 2) (ac R 1) (ac R 2) rfl (by rw [dp_pA]; rfl) (c0_ac R 1)
  · simp only [iotaDiff0ZE, iotaDiff00E, Fin.val_mk]; rw [vd_add, hds (.cR 3) (ac R 2) (ac R 3) rfl (by rw [dp_pA]; rfl) (c0_ac R 2), (hc2Null R).dh₀]
    simp only [tri2_0In, p1V_add, mul_sub]; abel

private lemma pVal_predIota1_p1r_r1 (s : R1Idx) :
    pVal R (predIota1 R D I) .p1r s.1 = match s.1 with
      | .r1a 0 => p1V R (sw0 R) | .r1a 1 => p1V R (sw1y R) | .r1a 2 => p1V R (sw2m R)
      | .r1b 0 => p1V R (su1y R) | .r1b 1 => p1V R (su2m R) | .r1b 2 => -p1V R (su1 R)
      | .r1c 0 => p1V R (sc0i R) | .r1c 1 => p1V R (sc1i R) | .r1c 2 => p1V R (sc2m R) | .r1c 3 => p1V R (sc3m R)
      | .r1qx => eV R 0 * io1Kr1 R D I * eV R 6 | .r1qy => io1Kr2 R D I | .r1qr => eV R 0 * io1Wr R D I * eV R 7
      | _ => 0 := by
  have he : ∀ {v : Fin 8} {d : ℤ} {x : (vAlg R).A}, VSpec R 0 v d x → eV R 0 * x * eV R v = x :=
    fun hx ↦ by rw [hx.left, hx.right]
  have he4 : ∀ {x : PA R}, HasSpec R 0 4 (-1) x → eV R 0 * p1V R x * eV R 4 = p1V R x :=
    fun hx ↦ he (VSpec.ofHS hx)
  have hkr2 : VSpec R 0 6 (-2) (io1Kr2 R D I) := by
    unfold io1Kr2
    exact (I.r2IL.k₀_spec.sub (VSpec.ofHS ((HasSpec.ofLabel R .iotaRY rfl).mul (HasSpec.ofLabel R .rel2 rfl)))).add
      (D.zero.u.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 0))))
  have hsy0 : ∀ {a b : PA R}, Closed0 R 3 4 a → HasSpec R 2 4 (-1) b → HasSpec R 0 4 (-1) (ioSY0 R a b) :=
    fun ha hb ↦ ((HasSpec.ofLabel R .iotaRY rfl).mul ha.spec).neg.add ((c0_iota00 R).spec.mul hb)
  have hsy1 : ∀ {a b c d : PA R}, Closed0 R 3 4 a → Closed0 R 3 4 b → HasSpec R 2 4 (-1) c → HasSpec R 2 4 (-1) d → HasSpec R 0 4 (-1) (ioSY1 R a b c d) :=
    fun ha hb hc hd ↦ ((((HasSpec.ofLabel R .iotaRY rfl).mul hb.spec).neg.sub ((c0_iota00 R).spec.mul hd)).add ((HasSpec.ofLabel R .iotaR0 rfl).mul ha.spec)).add ((c0_iota01 R).spec.mul hc)
  have hsm : ∀ {a b c d e : PA R}, Closed0 R 3 4 a → Closed0 R 3 4 b → Closed0 R 3 4 c → HasSpec R 2 4 (-1) d → HasSpec R 2 4 (-1) e → HasSpec R 0 4 (-1) (ioSMid R a b c d e) :=
    fun ha hb hc hd he' ↦ (((((HasSpec.ofLabel R .iotaRX rfl).mul ha.spec).sub ((HasSpec.ofLabel R .iotaRY rfl).mul hb.spec)).sub ((c0_iota01 R).spec.mul hd)).add ((HasSpec.ofLabel R .iotaR0 rfl).mul hc.spec)).sub ((c0_iota00 R).spec.mul he')
  unfold predIota1 mkP1Mat
  simp only [pVal_add, val_pSingle, PredIdx.base, reduceCtorEq, false_and, true_and, ↓reduceIte, add_zero, zero_add]
  rcases s with ⟨s, hs⟩
  cases s with
  | r1a k =>
    fin_cases k <;> simp only [reduceCtorEq, PredIdx.r1a.injEq, Fin.isValue, Fin.reduceEq, Fin.mk_zero, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, ↓reduceIte, add_zero, zero_add]
    · exact he4 (hs_sw0 R)
    · exact he4 (hsy1 (c0_aa R 0) (c0_aa R 1) (HasSpec.ofLabel R (.abvR 0 0) rfl) (HasSpec.ofLabel R (.abvR 0 1) rfl))
    · exact he4 (hsm (c0_aa R 0) (c0_aa R 2) (c0_aa R 1) (HasSpec.ofLabel R (.abvR 0 1) rfl) (HasSpec.ofLabel R (.abvR 0 2) rfl))
  | r1b k =>
    fin_cases k <;> simp only [reduceCtorEq, PredIdx.r1b.injEq, Fin.isValue, Fin.reduceEq, Fin.mk_zero, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, ↓reduceIte, add_zero, zero_add]
    · exact he4 (hsy1 (c0_ab R 0) (c0_ab R 1) (HasSpec.ofLabel R (.abvR 1 0) rfl) (HasSpec.ofLabel R (.abvR 1 1) rfl))
    · exact he4 (hsm (c0_ab R 0) (c0_ab R 2) (c0_ab R 1) (HasSpec.ofLabel R (.abvR 1 1) rfl) (HasSpec.ofLabel R (.abvR 1 2) rfl))
    · rw [mul_neg, neg_mul]; exact congrArg Neg.neg (he4 (hs_su1 R))
  | r1c k =>
    fin_cases k <;> simp only [reduceCtorEq, PredIdx.r1c.injEq, Fin.isValue, Fin.reduceEq, Fin.mk_zero, Fin.mk_one, show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, ↓reduceIte, add_zero, zero_add]
    · exact he4 (hsy0 (c0_ac R 0) (HasSpec.ofLabel R (.cR 0) rfl))
    · exact he4 (hsy1 (c0_ac R 0) (c0_ac R 1) (HasSpec.ofLabel R (.cR 0) rfl) (HasSpec.ofLabel R (.cR 1) rfl))
    · exact he4 (hsm (c0_ac R 0) (c0_ac R 2) (c0_ac R 1) (HasSpec.ofLabel R (.cR 1) rfl) (HasSpec.ofLabel R (.cR 2) rfl))
    · exact he4 (hsm (c0_ac R 1) (c0_ac R 3) (c0_ac R 2) (HasSpec.ofLabel R (.cR 2) rfl) (HasSpec.ofLabel R (.cR 3) rfl))
  | r1qx | r1qr => simp only [reduceCtorEq, ↓reduceIte, add_zero, zero_add]
  | r1qy => simp only [reduceCtorEq, ↓reduceIte, add_zero, zero_add]; exact he hkr2
  | _ => simp [PredIdx.vert] at hs

private lemma iotaDiff0_r0r_eval (s : R1Idx) :
    -eIota0 R D I (.r0r s) = match s.1 with
      | .r1a 0 => p1V R (sw0 R)
      | .r1a 1 => p1V R (sw1y R) - p1V R (yP R) * D.inf.wSecond.h₁
      | .r1a 2 => p1V R (sw2m R) - p1V R (yP R) * D.inf.wFirst.h₁
      | .r1b 0 => p1V R (su1y R)
      | .r1b 1 => p1V R (su2m R) - p1V R (yP R) * D.inf.u.h₁ + p1V R (xP R) * D.zero.u.h₁
      | .r1b 2 => -p1V R (su1 R)
      | .r1c 0 => p1V R (sc0i R)
      | .r1c 1 => p1V R (sc1i R)
      | .r1c 2 => p1V R (sc2m R) - p1V R (yP R) * (hc2Null R).h₁
      | .r1c 3 => p1V R (sc3m R) - p1V R (yP R) * (hc3Null R D.inf.p0).h₁
      | .r1qx => eV R 0 * io1Kr1 R D I * eV R 6
      | .r1qy => io1Kr2 R D I
      | .r1qr => eV R 0 * io1Wr R D I * eV R 7
      | _ => 0 := by
  have he : ∀ {d : ℤ} {x : (vAlg R).A}, VSpec R 1 4 d x → eV R 1 * x * eV R 4 = x :=
    fun hx ↦ by rw [hx.left, hx.right]
  dsimp only [eIota0]; rw [neg_neg, pVal_predIota1_p1r_r1 R D I s]
  unfold predIotaRX predIotaRY
  simp only [pVal_add, val_pSingle, PredIdx.base, true_and]
  rcases s with ⟨s, hs⟩
  cases s with
  | r1a k | r1b k => fin_cases k <;> simp only [reduceCtorEq, PredIdx.r1a.injEq, PredIdx.r1b.injEq, Fin.isValue, Fin.reduceEq, Fin.mk_zero, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, ↓reduceIte, add_zero, zero_add, sub_zero, zero_sub, mul_zero, mul_neg, neg_mul, he D.inf.wSecond.h₁_spec, he D.inf.wFirst.h₁_spec, he D.inf.u.h₁_spec, he D.zero.u.h₁_spec, sub_neg_eq_add, ← sub_eq_add_neg]
  | r1c k => fin_cases k <;> simp only [reduceCtorEq, PredIdx.r1c.injEq, Fin.isValue, Fin.reduceEq, Fin.mk_zero, Fin.mk_one, show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, ↓reduceIte, add_zero, zero_add, sub_zero, zero_sub, mul_zero, mul_neg, neg_mul, he (hc2Null R).h₁_spec, he (hc3Null R D.inf.p0).h₁_spec, ← sub_eq_add_neg]
  | r1qx | r1qy | r1qr => simp only [reduceCtorEq, ↓reduceIte, add_zero, zero_add, sub_zero, mul_zero]
  | _ => simp [PredIdx.vert] at hs

private lemma iotaDiff0Cocycle_spec (_ : Unit) (a : Fin 17) :
    VSpec R 0 (p1VV R (.inl 8) a) (-1 + p1VDeg R (.inl 8) a - (unitCol R 0).deg PUnit.unit)
      (iotaDiff0Cocycle R D I U R6 PUnit.unit a) := by
  refine (vspec_sum_r6b R fun p ↦ ((eIota0_spec R D I p).mul (predJ0Row_spec R D p a)).cast_deg (by dsimp only [unitCol]; ring)).sub ?_
  have hxP := VSpec.ofC0 (c0_xP R)
  have hyP := VSpec.ofC0 (c0_yP R)
  have h1m : ∀ c : Fin 12, 1 ≤ c.1 → c.1 ≤ 10 → VSpec R 0 4 (-2) (p1V R (yP R) * iotaDiff1Row R D I c) := fun c h1 h2 ↦ by
    have hs := iotaDiff1Row_spec R D I c
    have hv : p1VV R (.inl 7) c = 4 := by change (if c.1 = 0 then 3 else if c.1 = 11 then 6 else 4) = 4; simp [show c.1 ≠ 0 by omega, show c.1 ≠ 11 by omega]
    have hd : p1VDeg R (.inl 7) c = 0 := by change (if c.1 = 0 then 1 else if c.1 = 11 then -1 else 0) = 0; simp [show c.1 ≠ 0 by omega, show c.1 ≠ 11 by omega]
    rw [hv, hd] at hs; exact (hyP.mul hs).cast_deg (by ring)
  have h0m : ∀ c : Fin 12, 1 ≤ c.1 → c.1 ≤ 10 → VSpec R 0 4 (-2) (p1V R (xP R) * iotaDiff00Row R D I U R6 c + iotaDiff0ZE R D I U R6 c) := fun c h1 h2 ↦ by
    have hs := iotaDiff00Row_spec R D I U R6 c
    have hv : p1VV R (.inl 7) c = 4 := by change (if c.1 = 0 then 3 else if c.1 = 11 then 6 else 4) = 4; simp [show c.1 ≠ 0 by omega, show c.1 ≠ 11 by omega]
    have hd : p1VDeg R (.inl 7) c = 0 := by change (if c.1 = 0 then 1 else if c.1 = 11 then -1 else 0) = 0; simp [show c.1 ≠ 0 by omega, show c.1 ≠ 11 by omega]
    rw [hv, hd] at hs; exact ((hxP.mul hs).cast_deg (by ring)).add (iotaDiff0ZE_spec R D I U R6 c)
  rcases a with ⟨an, han⟩
  interval_cases an <;>
    dsimp only [iotaDiff0Beta, tri2In1Map, tri2In2Map, p1VV, p1VDeg, p1TestsV, p1TestsU, p1TestTri2_1, mkP1Test, unitCol]
  · exact (VSpec.ofC0 (c0_iota00 R)).cast_deg (by omega)
  · exact (((hyP.mul (iotaDiff1_spec R D I)).cast_deg (by change (0 : ℤ) + -1 = -1; rfl)).sub (VSpec.ofHS (HasSpec.ofLabel R .iotaRY rfl))).cast_deg (by change (-1 : ℤ) = (-1 + 0) - 0; rfl)
  · exact ((((hxP.mul (iotaDiff00_spec R D I U R6)).cast_deg (by change (0 : ℤ) + -1 = -1; rfl)).add ((R6.z0_0_spec.mul (VSpec.ofC0 (c0_yR R))).cast_deg (by change (-1 : ℤ) + 0 = -1; rfl))).sub
      (VSpec.ofHS (HasSpec.ofLabel R .iotaR0 rfl))).neg.cast_deg (by change (-1 : ℤ) = (-1 + 0) - 0; rfl)
  · exact (((h1m 1 (by decide) (by decide)).neg.add VSpec.zero).add VSpec.zero).cast_deg (by omega)
  · exact (((h1m 2 (by decide) (by decide)).neg.add (h0m 1 (by decide) (by decide))).add VSpec.zero).cast_deg (by omega)
  · exact (((h1m 3 (by decide) (by decide)).neg.add (h0m 2 (by decide) (by decide))).add VSpec.zero).cast_deg (by omega)
  · exact ((VSpec.zero.add (h0m 3 (by decide) (by decide))).add VSpec.zero).cast_deg (by omega)
  · exact (((h1m 4 (by decide) (by decide)).neg.add VSpec.zero).add D.zero.u.h₀_spec.neg).cast_deg (by omega)
  · exact (((h1m 5 (by decide) (by decide)).neg.add (h0m 4 (by decide) (by decide))).add VSpec.zero).cast_deg (by omega)
  · exact (((h1m 6 (by decide) (by decide)).neg.add (h0m 5 (by decide) (by decide))).add VSpec.zero).cast_deg (by omega)
  · exact ((VSpec.zero.add (h0m 6 (by decide) (by decide))).add VSpec.zero).cast_deg (by omega)
  · exact (((h1m 7 (by decide) (by decide)).neg.add VSpec.zero).add VSpec.zero).cast_deg (by omega)
  · exact (((h1m 8 (by decide) (by decide)).neg.add (h0m 7 (by decide) (by decide))).add VSpec.zero).cast_deg (by omega)
  · exact (((h1m 9 (by decide) (by decide)).neg.add (h0m 8 (by decide) (by decide))).add VSpec.zero).cast_deg (by omega)
  · exact (((h1m 10 (by decide) (by decide)).neg.add (h0m 9 (by decide) (by decide))).add VSpec.zero).cast_deg (by omega)
  · exact ((VSpec.zero.add (h0m 10 (by decide) (by decide))).add VSpec.zero).cast_deg (by omega)
  · have hy11 : VSpec R 0 6 (-3) (p1V R (yP R) * iotaDiff1Row R D I 11) := (hyP.mul (iotaDiff1Row_spec R D I 11)).cast_deg (by change (0 : ℤ) + (-2 + -1) = -3; rfl)
    have hx11 : VSpec R 0 6 (-3) (p1V R (xP R) * iotaDiff00Row R D I U R6 11) := (hxP.mul (iotaDiff00Row_spec R D I U R6 11)).cast_deg (by change (0 : ℤ) + (-2 + -1) = -3; rfl)
    exact (((((hy11.mul (VSpec.ofC0 (c0_xQ R))).sub (hx11.mul (VSpec.ofC0 (c0_yQ R)))).add
      (vspec_sum_r6b R fun c ↦ by
        rcases c with ⟨cn, hcn⟩
        by_cases hm : 1 ≤ cn ∧ cn ≤ 10
        · exact ((h0m ⟨cn, hcn⟩ hm.1 hm.2).mul (VSpec.ofHS (tri2Corr16_spec R cn))).cast_deg (by change (-2 : ℤ) + -1 = -3 + 0; rfl)
        · have hz : tri2Corr16 R cn = 0 := by interval_cases cn <;> first | rfl | omega
          rw [show (⟨cn, hcn⟩ : Fin 12).1 = cn from rfl, hz, p1V_zero, mul_zero]; exact VSpec.zero)).add
      I.r2IL.w₀_spec).add (R6.r2_diff.v₀_spec.mul (VSpec.ofC0 (c0_yQ R))) |>.sub
      ((cancelT_dp0_spec R (VSpec.ofHS (hs_sc2i R)) (hc2tNull R)).mul (VSpec.ofC0 ((c0_aV R 3).mul (c0_yQ R))))).cast_deg (by omega)

private lemma predJ0Row_d_r6b (p : PredRm1Idx) (b : Fin 17) :
    (∑ q : PredRm1Idx, predRm1Delta R D p q * predJ0Row R D q b) +
      ((p.deg).negOnePow : ℤ) • (vAlg R).d (predJ0Row R D p b) =
      predJ0Cocycle R D p b - ∑ c : Fin 17, predJ0Row R D p c * p1V R (tri2_1Del R c b) := by
  have h := drinRowContract_eq (T := predRm1Data R D) (k := .inl 8) (q := 0)
    (predJ0Cocycle_spec R D) (predJ0Cocycle_d R D) p b
  rw [np0_r6b, one_zsmul] at h; exact eq_sub_of_add_eq' h.symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private lemma iotaDiff0Cocycle_d (_ : Unit) (c : Fin 17) :
    (∑ j : PUnit, (unitCol R 0).δ PUnit.unit j * iotaDiff0Cocycle R D I U R6 j c) +
      (((unitCol R 0).deg PUnit.unit).negOnePow : ℤ) • (vAlg R).d (iotaDiff0Cocycle R D I U R6 PUnit.unit c) =
      ((-1 : ℤ).negOnePow : ℤ) • ∑ a : Fin 17, iotaDiff0Cocycle R D I U R6 PUnit.unit a *
        p1VDrinDelta R (.inl 8) a c := by
  let ψ0 : Fin 17 → (vAlg R).A := fun a ↦ ∑ p : PredRm1Idx, eIota0 R D I p * predJ0Row R D p a
  have hdψ0 : (vAlg R).d (ψ0 c) =
      (∑ p : PredRm1Idx, eIota0 R D I p * predJ0Cocycle R D p c) -
        ∑ a : Fin 17, ψ0 a * p1V R (tri2_1Del R a c) := by
    dsimp only [ψ0]; rw [map_sum]
    have hstep : ∀ p : PredRm1Idx, (vAlg R).d (eIota0 R D I p * predJ0Row R D p c) =
        (∑ q : PredRm1Idx, eIota0 R D I q * predRm1Delta R D q p * predJ0Row R D p c) +
          eIota0 R D I p * (((p.deg).negOnePow : ℤ) • (vAlg R).d (predJ0Row R D p c)) := fun p ↦ by
      rw [DGA.leibniz_left (vAlg R) (eIota0_spec R D I p).mem, eIota0_d R D I p, Finset.sum_mul, ← mul_smul_comm]
    simp_rw [hstep, Finset.sum_add_distrib]; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_add,
      predJ0Row_d_r6b R D, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]; simp_rw [Finset.sum_mul, mul_assoc]
  have hL : (∑ j : PUnit, (unitCol R 0).δ PUnit.unit j * iotaDiff0Cocycle R D I U R6 j c) +
      (((unitCol R 0).deg PUnit.unit).negOnePow : ℤ) • (vAlg R).d (iotaDiff0Cocycle R D I U R6 PUnit.unit c) =
      (vAlg R).d (ψ0 c) - (vAlg R).d (iotaDiff0Beta R D I U R6 c) := by
    simp only [unitCol, zero_mul, Finset.sum_const_zero, zero_add, np0_r6b, one_zsmul]
    exact vd_sub R (ψ0 c) (iotaDiff0Beta R D I U R6 c)
  have hR : ((-1 : ℤ).negOnePow : ℤ) • ∑ a : Fin 17, iotaDiff0Cocycle R D I U R6 PUnit.unit a *
      p1VDrinDelta R (.inl 8) a c =
      (∑ a : Fin 17, iotaDiff0Beta R D I U R6 a * p1V R (tri2_1Del R a c)) -
        ∑ a : Fin 17, ψ0 a * p1V R (tri2_1Del R a c) := by
    rw [npm1_r6b, neg_one_zsmul]
    change -(∑ a : Fin 17, (ψ0 a - iotaDiff0Beta R D I U R6 a) * p1V R (tri2_1Del R a c)) = _
    simp only [sub_mul, Finset.sum_sub_distrib, neg_sub]
  rw [hL, hdψ0, hR]
  suffices hβ : (vAlg R).d (iotaDiff0Beta R D I U R6 c) =
      (∑ p : PredRm1Idx, eIota0 R D I p * predJ0Cocycle R D p c) -
        ∑ a : Fin 17, iotaDiff0Beta R D I U R6 a * p1V R (tri2_1Del R a c) by rw [hβ]; abel
  have hxP := VClosed0.ofC0 (c0_xP (withPin := true) R)
  have hyP := VClosed0.ofC0 (c0_yP (withPin := true) R)
  let h1r := iotaDiff1Row R D I
  let h0r := iotaDiff00Row R D I U R6
  have hsum12 : ∀ g : Fin 12 → (vAlg R).A,
      ∑ a : Fin 12, g a = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 :=
    fun g ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
  have hsum17 : ∀ g : Fin 17 → (vAlg R).A,
      ∑ a : Fin 17, g a = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 +
        g 11 + g 12 + g 13 + g 14 + g 15 + g 16 :=
    fun g ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
  have hdel_mid : ∀ (f : Fin 12 → (vAlg R).A) (m : Fin 12), 1 ≤ m.1 → m.1 ≤ 10 →
      ∑ a : Fin 12, f a * p1V R (tri2_0Del R a m) = f 0 * p1V R (tri2_0In R m.1) := fun f m _ h2 ↦ by
    rw [Finset.sum_eq_single 0 (fun a _ ha ↦ by
      rw [show tri2_0Del R a m = 0 by change (if a.1 = 0 ∧ m.1 = 11 then _ else if a.1 = 0 then _ else if m.1 = 11 then _ else 0) = 0; simp [show a.1 ≠ 0 from fun h' ↦ ha (Fin.ext h'), show m.1 ≠ 11 by omega], p1V_zero, mul_zero]) (by simp)]
    congr 2; change (if 0 = 0 ∧ m.1 = 11 then _ else if 0 = 0 then tri2_0In R m.1 else _) = _; simp [show m.1 ≠ 11 by omega]
  have hdy : ∀ m : Fin 12, 1 ≤ m.1 → m.1 ≤ 10 →
      (vAlg R).d (p1V R (yP R) * h1r m) =
        (∑ r : R0Idx, p1V R (yP R) * pVal R (predIota01 R D I) .p0 r.1 * predJ1Row R r m) -
        p1V R (yP R) * iotaDiff1E R D PUnit.unit m + p1V R (yP R) * iotaDiff1 R D I * p1V R (tri2_0In R m.1) := fun m h1 h2 ↦ by
    rw [vd_mul0_cl R hyP.spec.mem hyP.closed, iotaDiff1Row_d R D I m, hdel_mid h1r m h1 h2]
    simp only [tri2_0DiffCocycle, show m.1 ≠ 0 by omega, show m.1 ≠ 11 by omega, ↓reduceIte,
      mul_add, mul_sub, Finset.mul_sum, mul_assoc]; rfl
  have hdx : ∀ m : Fin 12, 1 ≤ m.1 → m.1 ≤ 10 →
      (vAlg R).d (p1V R (xP R) * h0r m) =
        (∑ r : R0Idx, p1V R (xP R) * pVal R (predIota00 R D I) .p0 r.1 * predJ1Row R r m) -
        p1V R (xP R) * iotaDiff00E R D I U R6 m + p1V R (xP R) * iotaDiff00 R D I U R6 * p1V R (tri2_0In R m.1) := fun m h1 h2 ↦ by
    rw [vd_mul0_cl R hxP.spec.mem hxP.closed, iotaDiff00Row_d R D I U R6 m, hdel_mid h0r m h1 h2]
    have hb : iotaDiff00Beta R D I U R6 m = iotaDiff00E R D I U R6 m := by dsimp only [iotaDiff00Beta]; split <;> first | omega | rfl
    simp only [iotaDiff00Cocycle, hb, mul_add, mul_sub, Finset.mul_sum, mul_assoc]; rfl
  have hr0r_at : ∀ (t : R1Idx), t.1.base = 4 →
      ∑ s : R1Idx, eIota0 R D I (.r0r s) * (if s.1 = t.1 then -eV R 4 else 0) = -eIota0 R D I (.r0r t) := fun t hb ↦ by
    rw [sum_r1Idx_single t _ fun s hs ↦ by rw [ite_eq_right hs, mul_zero], ite_eq_left rfl, mul_neg]
    exact congrArg Neg.neg (by have := (eIota0_spec R D I (.r0r t)).right; rwa [show (PredRm1Idx.r0r t).base = 4 from hb] at this)
  have hf12 : (0 : Fin 12).1 = 0 ∧ (1 : Fin 12).1 = 1 ∧ (2 : Fin 12).1 = 2 ∧ (3 : Fin 12).1 = 3 ∧
      (4 : Fin 12).1 = 4 ∧ (5 : Fin 12).1 = 5 ∧ (6 : Fin 12).1 = 6 ∧ (7 : Fin 12).1 = 7 ∧
      (8 : Fin 12).1 = 8 ∧ (9 : Fin 12).1 = 9 ∧ (10 : Fin 12).1 = 10 ∧ (11 : Fin 12).1 = 11 := by decide
  have hf17 : (0 : Fin 17).1 = 0 ∧ (1 : Fin 17).1 = 1 ∧ (2 : Fin 17).1 = 2 ∧ (3 : Fin 17).1 = 3 ∧
      (4 : Fin 17).1 = 4 ∧ (5 : Fin 17).1 = 5 ∧ (6 : Fin 17).1 = 6 ∧ (7 : Fin 17).1 = 7 ∧
      (8 : Fin 17).1 = 8 ∧ (9 : Fin 17).1 = 9 ∧ (10 : Fin 17).1 = 10 ∧ (11 : Fin 17).1 = 11 ∧
      (12 : Fin 17).1 = 12 ∧ (13 : Fin 17).1 = 13 ∧ (14 : Fin 17).1 = 14 ∧ (15 : Fin 17).1 = 15 ∧
      (16 : Fin 17).1 = 16 := by decide
  have hmk12 : (⟨1, by omega⟩ : Fin 12) = 1 ∧ (⟨2, by omega⟩ : Fin 12) = 2 ∧
      (⟨3, by omega⟩ : Fin 12) = 3 ∧ (⟨4, by omega⟩ : Fin 12) = 4 ∧
      (⟨5, by omega⟩ : Fin 12) = 5 ∧ (⟨6, by omega⟩ : Fin 12) = 6 ∧
      (⟨7, by omega⟩ : Fin 12) = 7 ∧ (⟨8, by omega⟩ : Fin 12) = 8 ∧
      (⟨9, by omega⟩ : Fin 12) = 9 ∧ (⟨10, by omega⟩ : Fin 12) = 10 := by decide
  have hmid : ∀ (k : Fin 17), 3 ≤ k.1 → k.1 ≤ 15 →
      (vAlg R).d ((if h2 : 1 ≤ tri2In2Map k.1 ∧ tri2In2Map k.1 ≤ 10 then iotaDiff0ZE R D I U R6 ⟨tri2In2Map k.1, by omega⟩ else 0) +
        (if k.1 = 7 then -D.zero.u.h₀ else 0)) =
      (∑ s : R1Idx, eIota0 R D I (.r0r s) * predJ0Cocycle R D (.r0r s) k) -
      (if h1 : 1 ≤ tri2In1Map k.1 ∧ tri2In1Map k.1 ≤ 10 then p1V R (yP R) * iotaDiff1E R D PUnit.unit ⟨tri2In1Map k.1, by omega⟩ else 0) +
      (if h2 : 1 ≤ tri2In2Map k.1 ∧ tri2In2Map k.1 ≤ 10 then p1V R (xP R) * iotaDiff00E R D I U R6 ⟨tri2In2Map k.1, by omega⟩ else 0) -
      p1V R (aiota00 R) * p1V R (tri2_1In0 R k.1) + p1V R (aiotaRY R) * p1V R (tri2_1In1 R k.1) +
      (R6.z0_0 * p1V R (yR R) - p1V R (aiotaR0 R)) * p1V R (tri2_1In2 R k.1) →
      (vAlg R).d (iotaDiff0Beta R D I U R6 k) =
        (∑ p : PredRm1Idx, eIota0 R D I p * predJ0Cocycle R D p k) -
          ∑ a : Fin 17, iotaDiff0Beta R D I U R6 a * p1V R (tri2_1Del R a k) := fun k h1 h2 hek ↦ by
    have hRk : ∑ a : Fin 17, iotaDiff0Beta R D I U R6 a * p1V R (tri2_1Del R a k) =
        p1V R (aiota00 R) * p1V R (tri2_1In0 R k.1) +
        (p1V R (yP R) * iotaDiff1 R D I - p1V R (aiotaRY R)) * p1V R (tri2_1In1 R k.1) -
        (p1V R (xP R) * iotaDiff00 R D I U R6 + R6.z0_0 * p1V R (yR R) - p1V R (aiotaR0 R)) * p1V R (tri2_1In2 R k.1) := by
      rw [hsum17]; rcases k with ⟨kn, hkn⟩; simp only [Fin.val_mk] at h1 h2 ⊢
      simp only [iotaDiff0Beta, tri2_1Del, hf17, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
        h1, h2, show kn ≠ 0 by omega, show kn ≠ 1 by omega,
        show kn ≠ 2 by omega, show kn ≠ 16 by omega, Nat.reduceEqDiff, Nat.reduceLeDiff,
        and_self, true_and, and_true, and_false, false_and, ↓reduceIte,
        p1V_zero, p1V_neg, mul_zero, mul_neg, add_zero, zero_add, neg_mul, sub_eq_add_neg]
    rw [hRk]
    have hdy' := hdy; dsimp only [h1r] at hdy'
    have hdx' := hdx; dsimp only [h0r] at hdx'
    have he0x : ∀ r : R0Idx, eIota0 R D I (.r0x r) = p1V R (xP R) * pVal R (predIota00 R D I) .p0 r.1 := fun _ ↦ rfl
    have he0y : ∀ r : R0Idx, eIota0 R D I (.r0y r) = p1V R (yP R) * pVal R (predIota01 R D I) .p0 r.1 := fun _ ↦ rfl
    rcases k with ⟨kn, hkn⟩; simp only [Fin.val_mk] at h1 h2 hek ⊢
    interval_cases kn <;>
      (simp only [iotaDiff0Beta, tri2In1Map, tri2In2Map, ↓reduceDIte, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, and_false, false_and, Fin.val_mk] at hek ⊢
       simp only [vd_add, vd_neg, vd_zero, hf12, Fin.val_mk, Fin.mk_one,
         show (⟨2, by omega⟩ : Fin 12) = 2 from rfl, show (⟨3, by omega⟩ : Fin 12) = 3 from rfl,
         show (⟨4, by omega⟩ : Fin 12) = 4 from rfl, show (⟨5, by omega⟩ : Fin 12) = 5 from rfl,
         show (⟨6, by omega⟩ : Fin 12) = 6 from rfl, show (⟨7, by omega⟩ : Fin 12) = 7 from rfl,
         show (⟨8, by omega⟩ : Fin 12) = 8 from rfl, show (⟨9, by omega⟩ : Fin 12) = 9 from rfl,
         show (⟨10, by omega⟩ : Fin 12) = 10 from rfl,
         hdy' 1 (by decide) (by decide), hdy' 2 (by decide) (by decide), hdy' 3 (by decide) (by decide),
         hdy' 4 (by decide) (by decide), hdy' 5 (by decide) (by decide), hdy' 6 (by decide) (by decide),
         hdy' 7 (by decide) (by decide), hdy' 8 (by decide) (by decide), hdy' 9 (by decide) (by decide),
         hdy' 10 (by decide) (by decide),
         hdx' 1 (by decide) (by decide), hdx' 2 (by decide) (by decide), hdx' 3 (by decide) (by decide),
         hdx' 4 (by decide) (by decide), hdx' 5 (by decide) (by decide), hdx' 6 (by decide) (by decide),
         hdx' 7 (by decide) (by decide), hdx' 8 (by decide) (by decide), hdx' 9 (by decide) (by decide),
         hdx' 10 (by decide) (by decide),
         sum_predRm1Idx, he0x, he0y, predJ0Cocycle, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
         mul_neg, Finset.sum_neg_distrib, tri2_1In1, tri2_1In2, tri2_0In, p1V_zero,
         add_mul, sub_mul, neg_mul, neg_add, neg_sub, neg_neg] at hek ⊢
       exact (fun {G : Type} [AddCommGroup G] {a b l r : G} (h : a = b) (h2 : l - a = r - b) ↦
         (eq_of_sub_eq_zero (by rw [show l - r = (l - a) - (r - b) + (a - b) by abel, h2, h]; abel) : l = r)) hek (by abel))
  rcases c with ⟨cn, hcn⟩
  interval_cases cn
  · simp only [iotaDiff0Beta, (VClosed0.ofC0 (c0_iota00 R)).closed, sum_predRm1Idx, eIota0, predJ0Cocycle, hsum17, tri2_1Del, hf17,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
      Nat.reduceEqDiff, Nat.reduceLeDiff, true_and, and_false, false_and, ↓reduceIte, p1V_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, sub_self]
  · change (vAlg R).d (p1V R (yP R) * iotaDiff1 R D I - p1V R (aiotaRY R)) = _
    rw [vd_sub, vd_mul0_cl R hyP.spec.mem hyP.closed, iotaDiff1_d, p1V_d, dp_pA, sum_predRm1Idx, hsum17]
    simp only [iotaDiff0Beta, eIota0, predJ0Cocycle, tri2_1Del, hf17, p1LabelBoundary, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceEqDiff, Nat.reduceLeDiff, true_and, and_self,
      and_false, false_and, ↓reduceIte, p1V_zero, p1V_sub, p1V_mul, mul_zero, zero_mul, mul_sub,
      Finset.mul_sum, Finset.sum_const_zero, add_zero, zero_add, mul_assoc]; abel
  · change (vAlg R).d (-(p1V R (xP R) * iotaDiff00 R D I U R6 + R6.z0_0 * p1V R (yR R) - p1V R (aiotaR0 R))) = _
    rw [vd_neg, vd_sub, vd_add, vd_mul0_cl R hxP.spec.mem hxP.closed, iotaDiff00_d,
      vd_mul_rcl R R6.z0_0_spec.mem (VClosed0.ofC0 (c0_yR R)).closed, R6.dz0_0, p1V_d, dp_pA, sum_predRm1Idx, hsum17]
    simp only [iotaDiff0Beta, eIota0, predJ0Cocycle, tri2_1Del, hf17, p1LabelBoundary, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceEqDiff, Nat.reduceLeDiff, true_and, and_self,
      and_false, false_and, ↓reduceIte, p1V_zero, p1V_neg, p1V_sub, p1V_mul, mul_zero, zero_mul, mul_sub,
      sub_mul, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_neg_distrib, Finset.sum_const_zero,
      add_zero, zero_add, mul_assoc]; abel
  · exact hmid 3 (by decide) (by decide) (by
      simp only [hf17, hf12, hmk12, tri2In1Map, tri2In2Map, ↓reduceDIte, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, and_false, false_and, add_zero, zero_add, vd_zero, iotaDiff1E, tri2_1In0, tri2_1In1, tri2_1In2, p1V_zero, mul_zero]
      rw [show (∑ s : R1Idx, eIota0 R D I (.r0r s) * predJ0Cocycle R D (.r0r s) 3) = -eIota0 R D I (.r0r ⟨.r1a 0, rfl⟩) from hr0r_at ⟨.r1a 0, rfl⟩ rfl, iotaDiff0_r0r_eval]
      simp only [sw0, p1V_add, p1V_sub, p1V_neg, p1V_mul]; abel)
  · exact hmid 4 (by decide) (by decide) (by
      simp only [hf17, hf12, hmk12, tri2In1Map, tri2In2Map, ↓reduceDIte, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, add_zero, iotaDiff0ZE_d R D I U R6 1 (by decide) (by decide), iotaDiff1E, tri2_1In0, tri2_1In1, tri2_1In2, tri2_0In, p1V_neg, p1V_mul, mul_neg, sub_mul, mul_assoc]
      rw [show (∑ s : R1Idx, eIota0 R D I (.r0r s) * predJ0Cocycle R D (.r0r s) 4) = -eIota0 R D I (.r0r ⟨.r1a 1, rfl⟩) from hr0r_at ⟨.r1a 1, rfl⟩ rfl, iotaDiff0_r0r_eval]
      simp only [sw1y, ioSY1, p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_assoc]; abel)
  · exact hmid 5 (by decide) (by decide) (by
      simp only [hf17, hf12, hmk12, tri2In1Map, tri2In2Map, ↓reduceDIte, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, add_zero, iotaDiff0ZE_d R D I U R6 2 (by decide) (by decide), iotaDiff1E, tri2_1In0, tri2_1In1, tri2_1In2, tri2_0In, p1V_neg, p1V_add, p1V_mul, mul_neg, sub_mul, mul_assoc]
      rw [show (∑ s : R1Idx, eIota0 R D I (.r0r s) * predJ0Cocycle R D (.r0r s) 5) = -eIota0 R D I (.r0r ⟨.r1a 2, rfl⟩) from hr0r_at ⟨.r1a 2, rfl⟩ rfl, iotaDiff0_r0r_eval]
      simp only [sw2m, ioSMid, p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_assoc]; abel)
  · exact hmid 6 (by decide) (by decide) (by
      simp only [hf17, hf12, hmk12, tri2In1Map, tri2In2Map, ↓reduceDIte, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, and_false, false_and, add_zero, iotaDiff0ZE_d R D I U R6 3 (by decide) (by decide), predJ0Cocycle, mul_zero, Finset.sum_const_zero, tri2_1In0, tri2_1In1, tri2_1In2, tri2_0In, p1V_zero, p1V_neg, p1V_add, p1V_mul, mul_neg, sub_mul, mul_assoc]
      simp only [sw1, p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_assoc]; abel)
  · exact hmid 7 (by decide) (by decide) (by
      simp only [hf17, hf12, hmk12, tri2In1Map, tri2In2Map, ↓reduceDIte, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, and_false, false_and, zero_add, add_zero, vd_neg, D.zero.u.dh₀, iotaDiff1E, predJ0Cocycle, mul_zero, Finset.sum_const_zero, tri2_1In0, tri2_1In1, tri2_1In2, p1V_zero, mul_neg]
      simp only [su0, p1V_add, p1V_sub, p1V_neg, p1V_mul]; abel)
  · exact hmid 8 (by decide) (by decide) (by
      simp only [hf17, hf12, hmk12, tri2In1Map, tri2In2Map, ↓reduceDIte, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, add_zero, iotaDiff0ZE_d R D I U R6 4 (by decide) (by decide), iotaDiff1E, tri2_1In0, tri2_1In1, tri2_1In2, tri2_0In, p1V_neg, p1V_mul, mul_neg, mul_zero, sub_mul, mul_assoc]
      rw [show (∑ s : R1Idx, eIota0 R D I (.r0r s) * predJ0Cocycle R D (.r0r s) 8) = -eIota0 R D I (.r0r ⟨.r1b 0, rfl⟩) from hr0r_at ⟨.r1b 0, rfl⟩ rfl, iotaDiff0_r0r_eval]
      simp only [su1y, ioSY1, p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_assoc]; abel)
  · exact hmid 9 (by decide) (by decide) (by
      simp only [hf17, hf12, hmk12, tri2In1Map, tri2In2Map, ↓reduceDIte, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, add_zero, iotaDiff0ZE_d R D I U R6 5 (by decide) (by decide), iotaDiff1E, tri2_1In0, tri2_1In1, tri2_1In2, tri2_0In, p1V_neg, p1V_add, p1V_mul, mul_neg, sub_mul, mul_assoc]
      rw [show (∑ s : R1Idx, eIota0 R D I (.r0r s) * predJ0Cocycle R D (.r0r s) 9) = -eIota0 R D I (.r0r ⟨.r1b 1, rfl⟩) from hr0r_at ⟨.r1b 1, rfl⟩ rfl, iotaDiff0_r0r_eval]
      simp only [su2m, ioSMid, p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_assoc]; abel)
  · exact hmid 10 (by decide) (by decide) (by
      simp only [hf17, hf12, hmk12, tri2In1Map, tri2In2Map, ↓reduceDIte, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, and_false, false_and, add_zero, iotaDiff0ZE_d R D I U R6 6 (by decide) (by decide), tri2_1In0, tri2_1In1, tri2_1In2, tri2_0In, p1V_zero, p1V_neg, p1V_add, p1V_mul, mul_zero, mul_neg, sub_mul, mul_assoc]
      rw [show (∑ s : R1Idx, eIota0 R D I (.r0r s) * predJ0Cocycle R D (.r0r s) 10) = -eIota0 R D I (.r0r ⟨.r1b 2, rfl⟩) from hr0r_at ⟨.r1b 2, rfl⟩ rfl, iotaDiff0_r0r_eval]
      simp only [su1, p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_assoc]; abel)
  · exact hmid 11 (by decide) (by decide) (by
      simp only [hf17, hf12, hmk12, tri2In1Map, tri2In2Map, ↓reduceDIte, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, and_false, false_and, add_zero, zero_add, vd_zero, iotaDiff1E, tri2_1In0, tri2_1In1, tri2_1In2, p1V_zero, mul_zero]
      rw [show (∑ s : R1Idx, eIota0 R D I (.r0r s) * predJ0Cocycle R D (.r0r s) 11) = -eIota0 R D I (.r0r ⟨.r1c 0, rfl⟩) from hr0r_at ⟨.r1c 0, rfl⟩ rfl, iotaDiff0_r0r_eval]
      simp only [sc0i, ioSY0, p1V_add, p1V_sub, p1V_neg, p1V_mul]; abel)
  · exact hmid 12 (by decide) (by decide) (by
      simp only [hf17, hf12, hmk12, tri2In1Map, tri2In2Map, ↓reduceDIte, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, add_zero, iotaDiff0ZE_d R D I U R6 7 (by decide) (by decide), iotaDiff1E, tri2_1In0, tri2_1In1, tri2_1In2, tri2_0In, p1V_neg, p1V_mul, mul_neg, mul_zero, sub_mul, mul_assoc]
      rw [show (∑ s : R1Idx, eIota0 R D I (.r0r s) * predJ0Cocycle R D (.r0r s) 12) = -eIota0 R D I (.r0r ⟨.r1c 1, rfl⟩) from hr0r_at ⟨.r1c 1, rfl⟩ rfl, iotaDiff0_r0r_eval]
      simp only [sc1i, ioSY1, p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_assoc]; abel)
  · exact hmid 13 (by decide) (by decide) (by
      simp only [hf17, hf12, hmk12, tri2In1Map, tri2In2Map, ↓reduceDIte, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, add_zero, iotaDiff0ZE_d R D I U R6 8 (by decide) (by decide), iotaDiff1E, tri2_1In0, tri2_1In1, tri2_1In2, tri2_0In, p1V_neg, p1V_add, p1V_mul, mul_neg, sub_mul, mul_assoc]
      rw [show (∑ s : R1Idx, eIota0 R D I (.r0r s) * predJ0Cocycle R D (.r0r s) 13) = -eIota0 R D I (.r0r ⟨.r1c 2, rfl⟩) from hr0r_at ⟨.r1c 2, rfl⟩ rfl, iotaDiff0_r0r_eval]
      simp only [sc2m, ioSMid, p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_assoc]; abel)
  · exact hmid 14 (by decide) (by decide) (by
      simp only [hf17, hf12, hmk12, tri2In1Map, tri2In2Map, ↓reduceDIte, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, add_zero, iotaDiff0ZE_d R D I U R6 9 (by decide) (by decide), iotaDiff1E, tri2_1In0, tri2_1In1, tri2_1In2, tri2_0In, p1V_neg, p1V_add, p1V_mul, mul_neg, sub_mul, mul_assoc]
      rw [show (∑ s : R1Idx, eIota0 R D I (.r0r s) * predJ0Cocycle R D (.r0r s) 14) = -eIota0 R D I (.r0r ⟨.r1c 3, rfl⟩) from hr0r_at ⟨.r1c 3, rfl⟩ rfl, iotaDiff0_r0r_eval]
      simp only [sc3m, ioSMid, p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_assoc]; abel)
  · exact hmid 15 (by decide) (by decide) (by
      simp only [hf17, hf12, hmk12, tri2In1Map, tri2In2Map, ↓reduceDIte, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, and_false, false_and, add_zero, iotaDiff0ZE_d R D I U R6 10 (by decide) (by decide), predJ0Cocycle, mul_zero, Finset.sum_const_zero, tri2_1In0, tri2_1In1, tri2_1In2, tri2_0In, p1V_zero, p1V_neg, p1V_add, p1V_mul, mul_neg, sub_mul, mul_assoc]
      simp only [sc2i, p1V_add, p1V_sub, p1V_neg, p1V_mul, mul_assoc]; abel)
  · -- `cn = 16`
    have hdel11 : ∀ f : Fin 12 → (vAlg R).A,
        ∑ m : Fin 12, f m * p1V R (tri2_0Del R m 11) =
          f 0 * p1V R (ar2 R) + ∑ m : Fin 12, f m * (if 1 ≤ m.1 ∧ m.1 ≤ 10 then p1V R (tri2_0Out R m.1) else 0) := fun f ↦ by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun m : Fin 12 ↦ f m * (if 1 ≤ m.1 ∧ m.1 ≤ 10 then p1V R (tri2_0Out R m.1) else 0)),
        ite_eq_right (by decide), mul_zero, zero_add]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 1
      by_cases hm11 : m.succ.1 = 11
      · rw [ite_eq_right (by omega), show m.succ = 11 from Fin.ext hm11, show tri2_0Del R 11 11 = 0 from rfl, p1V_zero]
      · rw [ite_eq_left (by simp only [Fin.val_succ] at hm11 ⊢; omega)]; congr 1
    have hdy11 : (vAlg R).d (p1V R (yP R) * h1r 11) =
        (∑ r : R0Idx, p1V R (yP R) * pVal R (predIota01 R D I) .p0 r.1 * predJ1Row R r 11) +
          p1V R (yP R) * iotaDiff1 R D I * p1V R (ar2 R) +
          ∑ m : Fin 12, p1V R (yP R) * h1r m * (if 1 ≤ m.1 ∧ m.1 ≤ 10 then p1V R (tri2_0Out R m.1) else 0) := by
      rw [vd_mul0_cl R hyP.spec.mem hyP.closed, iotaDiff1Row_d R D I 11, hdel11]
      simp only [tri2_0DiffCocycle, hf12, h1r, iotaDiff1, Nat.reduceEqDiff, ↓reduceIte, sub_zero, mul_add, Finset.mul_sum, mul_assoc]; abel
    have hdx11 : (vAlg R).d (p1V R (xP R) * h0r 11) =
        (∑ r : R0Idx, p1V R (xP R) * pVal R (predIota00 R D I) .p0 r.1 * predJ1Row R r 11) -
          p1V R (xP R) * iotaDiff00K11 R D I U R6 + p1V R (xP R) * iotaDiff00 R D I U R6 * p1V R (ar2 R) +
          ∑ m : Fin 12, p1V R (xP R) * h0r m * (if 1 ≤ m.1 ∧ m.1 ≤ 10 then p1V R (tri2_0Out R m.1) else 0) := by
      rw [vd_mul0_cl R hxP.spec.mem hxP.closed, iotaDiff00Row_d R D I U R6 11, hdel11]
      simp only [iotaDiff00Cocycle, iotaDiff00Beta, hf12, h0r, iotaDiff00, mul_add, mul_sub, Finset.mul_sum, mul_assoc]; abel
    have hqr1 : ∑ r : R0Idx, p1V R (xP R) * pVal R (predIota00 R D I) .p0 r.1 * (if r.1 = .r0qr 1 then -eV R 7 else 0) =
        -(p1V R (xP R) * ioR2 R D I) := by
      rw [sum_r0Idx_single ⟨.r0qr 1, rfl⟩ _ fun r hr ↦ by rw [ite_eq_right hr, mul_zero], ite_eq_left rfl, mul_neg]
      have h' : pVal R (predIota00 R D I) .p0 (.r0qr 1) = ioR2 R D I := by simpa using pVal_predIota00_r0 R D I ⟨.r0qr 1, rfl⟩
      rw [h', mul_assoc]; congr 2
      exact (I.r2IL.w₁_spec.neg.sub (D.zero.u.h₁_spec.mul (VSpec.ofHS ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl))))).right
    have hrr16 : ∑ s : R1Idx, eIota0 R D I (.r0r s) * predJ0Cocycle R D (.r0r s) 16 =
        -(io1Kr2 R D I * p1V R (xQ R)) + p1V R (su1 R * at_ R) * D.inf.q1.h₇ := by
      rw [Finset.sum_eq_add ⟨.r1qy, rfl⟩ ⟨.r1b 2, rfl⟩ (by decide) (fun ⟨l, hl⟩ _ hne ↦ by
        have : predJ0Cocycle R D (.r0r ⟨l, hl⟩) 16 = 0 := by
          dsimp only [predJ0Cocycle]; cases l with
          | r1qy => exact absurd rfl hne.1
          | r1b k => fin_cases k <;> dsimp only <;> first | rfl | exact absurd rfl hne.2
          | _ => rfl
        rw [this, mul_zero]) (by simp) (by simp)]
      have hq := neg_eq_iff_eq_neg.mp (iotaDiff0_r0r_eval R D I ⟨.r1qy, rfl⟩)
      have hb := neg_eq_iff_eq_neg.mp (iotaDiff0_r0r_eval R D I ⟨.r1b 2, rfl⟩)
      simp only [predJ0Cocycle, Fin.isValue, show (16 : Fin 17).1 = 16 from rfl] at hq hb ⊢
      rw [hq, hb]
      simp only [neg_neg, neg_mul, p1V_mul, mul_assoc]
    have hterm : ∀ m : Fin 12, 1 ≤ m.1 → m.1 ≤ 10 →
        (vAlg R).d ((p1V R (xP R) * h0r m + iotaDiff0ZE R D I U R6 m) * p1V R (tri2Corr16 R m.1)) =
          ((vAlg R).d (p1V R (xP R) * h0r m) + (vAlg R).d (iotaDiff0ZE R D I U R6 m)) * p1V R (tri2Corr16 R m.1) +
          (p1V R (xP R) * h0r m + iotaDiff0ZE R D I U R6 m) * p1V R (dP1 R (tri2Corr16 R m.1)) := fun m h1 h2 ↦ by
      have hm : p1V R (xP R) * h0r m + iotaDiff0ZE R D I U R6 m ∈ (vAlg R).grading (-2) := by
        have hs := iotaDiff00Row_spec R D I U R6 m
        have hv : p1VV R (.inl 7) m = 4 := by change (if m.1 = 0 then 3 else if m.1 = 11 then 6 else 4) = 4; simp [show m.1 ≠ 0 by omega, show m.1 ≠ 11 by omega]
        have hd : p1VDeg R (.inl 7) m = 0 := by change (if m.1 = 0 then 1 else if m.1 = 11 then -1 else 0) = 0; simp [show m.1 ≠ 0 by omega, show m.1 ≠ 11 by omega]
        rw [hv, hd] at hs; exact ((hxP.spec.mul hs).cast_deg (by ring)).add (iotaDiff0ZE_spec R D I U R6 m) |>.mem
      rw [DGA.leibniz_left (vAlg R) hm, vd_add, show ((-2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul, p1V_d]
    have htp0 := cancelT_dp0_d R (VSpec.ofC0 (c0_c2i R)) (VSpec.ofHS (hs_sc2i R))
      (VClosed0.ofC0 (c0_c2i R)).closed (by rw [p1V_d, d_sc2i, p1V_mul]) (hc2tNull R)
    rw [show (hc2tNull R).h₀ = -p1V R (pA R (.rel5S 2) rfl) from p1V_neg R _,
      show ((hc2tNull R).cancelT _ _ _ _).h₀ = (hc2Null R).h₀ from rfl] at htp0
    have hr2il_c0 : (rel2I_lin_path R).c₀ = p1V R (aiota00 R * pA R .rel2S rfl -
        blk0 R (aa R 0) (aaR R 0) * at_ R * aq0R R 0 + blkS R (aa R 0) (aa R 1) (aaR R 1) * at_ R * aq0R R 1 -
        blk0 R (ab R 0) (abR R 0) * at_ R * aq1R R 0 + blkS R (ab R 0) (ab R 1) (abR R 1) * at_ R * aq1R R 1 +
        blk0 R (ac R 0) (acR R 0) * at_ R * aVR R 0 - blkS R (ac R 0) (ac R 1) (acR R 1) * at_ R * aVR R 1 -
        blkS R (ac R 1) (ac R 2) (acR R 2) * at_ R * aVR R 2) := rfl
    have hdw0 : (vAlg R).d I.r2IL.w₀ =
        p1V R (aiota00 R * pA R .rel2S rfl -
          blk0 R (aa R 0) (aaR R 0) * at_ R * aq0R R 0 + blkS R (aa R 0) (aa R 1) (aaR R 1) * at_ R * aq0R R 1 -
          blk0 R (ab R 0) (abR R 0) * at_ R * aq1R R 0 + blkS R (ab R 0) (ab R 1) (abR R 1) * at_ R * aq1R R 1 +
          blk0 R (ac R 0) (acR R 0) * at_ R * aVR R 0 - blkS R (ac R 0) (ac R 1) (acR R 1) * at_ R * aVR R 1 -
          blkS R (ac R 1) (ac R 2) (acR R 2) * at_ R * aVR R 2) +
        I.r2I.k₀ * p1V R (yQ R) + p1V R (su1 R * at_ R) * D.inf.q1.h₇ -
        p1V R (pA R (.rel5S 2) rfl) * p1V R (aV R 3 * yQ R) -
        D.inf.wSecond.h₀ * p1V R (at_ R * aq0 R 2 * yQ R) -
        I.r2IL.k₀ * p1V R (xQ R) + p1V R (xP R) * I.r2IL.w₁ := I.r2IL.dw₀
    simp only [iotaDiff0Beta, Fin.val_mk]
    rw [vd_sub, vd_add, vd_add, vd_add, vd_sub,
      vd_mul_rcl R ((hyP.spec.mul (iotaDiff1Row_spec R D I 11)).cast_deg (by change (0 : ℤ) + (-2 + -1) = -3; rfl)).mem (VClosed0.ofC0 (c0_xQ R)).closed,
      vd_mul_rcl R ((hxP.spec.mul (iotaDiff00Row_spec R D I U R6 11)).cast_deg (by change (0 : ℤ) + (-2 + -1) = -3; rfl)).mem (VClosed0.ofC0 (c0_yQ R)).closed,
      map_sum, hdw0,
      vd_mul_rcl R R6.r2_diff.v₀_spec.mem (VClosed0.ofC0 (c0_yQ R)).closed, R6.r2_diff.dv₀,
      vd_mul_rcl R (cancelT_dp0_spec R (VSpec.ofHS (hs_sc2i R)) (hc2tNull R)).mem (VClosed0.ofC0 ((c0_aV R 3).mul (c0_yQ R))).closed, htp0,
      sum_predRm1Idx, hsum17, hsum12]
    dsimp only [h1r] at hdy11; dsimp only [h0r] at hdx11 hterm
    have hdx' := hdx; dsimp only [h0r] at hdx'
    rw [hdy11, hdx11,
      hterm 1 (by decide) (by decide), hterm 2 (by decide) (by decide),
      hterm 4 (by decide) (by decide), hterm 5 (by decide) (by decide),
      hterm 7 (by decide) (by decide), hterm 8 (by decide) (by decide),
      hterm 9 (by decide) (by decide),
      hdx' 1 (by decide) (by decide), hdx' 2 (by decide) (by decide),
      hdx' 4 (by decide) (by decide), hdx' 5 (by decide) (by decide),
      hdx' 7 (by decide) (by decide), hdx' 8 (by decide) (by decide),
      hdx' 9 (by decide) (by decide),
      iotaDiff0ZE_d R D I U R6 1 (by decide) (by decide), iotaDiff0ZE_d R D I U R6 2 (by decide) (by decide),
      iotaDiff0ZE_d R D I U R6 4 (by decide) (by decide), iotaDiff0ZE_d R D I U R6 5 (by decide) (by decide),
      iotaDiff0ZE_d R D I U R6 7 (by decide) (by decide), iotaDiff0ZE_d R D I U R6 8 (by decide) (by decide),
      iotaDiff0ZE_d R D I U R6 9 (by decide) (by decide)]
    rw [show (⟨16, hcn⟩ : Fin 17) = 16 from rfl, hrr16]
    have hqr1' : ∑ r : R0Idx, p1V R (xP R) * (pVal R (predIota00 R D I) .p0 r.1 * (if r.1 = .r0qr 1 then -eV R 7 else 0)) =
        -(p1V R (xP R) * ioR2 R D I) := by simpa only [mul_assoc] using hqr1
    have ht := c0_t (withPin := true) R
    simp only [hf12, hf17,
      eIota0, predJ0Cocycle, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      hqr1, hqr1', hsum12, iotaDiff0Beta, iotaDiff0ZE, iotaDiff00K11, ioR2, io1Wy, io1Kr2,
      tri2In1Map, tri2In2Map, tri2_1Del, tri2_1Out, tri2_1Corr2, tri2_0In, tri2_0Out, tri2Corr16,
      rel2R2, rel2R3, blk0, blkS,
      dp_c0_m R ht, map_neg, dp_pA, p1LabelBoundary,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
      Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, ↓reduceDIte, and_self, and_false, false_and, true_and,
      p1V_zero, p1V_add, p1V_sub, p1V_neg, p1V_mul, zero_mul, mul_zero, vd_zero,
      add_mul, sub_mul, mul_sub, neg_mul, neg_add, neg_neg, zero_add, add_zero,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    abel

lemma iotaDiff0Row_spec (b : Fin 17) :
    VSpec R 0 (p1VV R (.inl 8) b) (-2 + p1VDeg R (.inl 8) b) (iotaDiff0Row R D I U R6 b) :=
  ((drinRowContract_spec (T := unitCol R 0) (k := .inl 8) (q := -1)
    (iotaDiff0Cocycle_spec R D I U R6) PUnit.unit b).neg).cast_deg (by dsimp only [unitCol]; ring)

lemma iotaDiff0_spec : VSpec R 0 2 (-1) (iotaDiff0 R D I U R6) :=
  (iotaDiff0Row_spec R D I U R6 0).cast_deg (by change (-2 : ℤ) + 1 = -1; rfl)

lemma iotaDiff0Y_spec : VSpec R 0 3 (-2) (iotaDiff0Y R D I U R6) :=
  (iotaDiff0Row_spec R D I U R6 1).cast_deg (by change (-2 : ℤ) + 0 = -2; rfl)

lemma iotaDiff0X_spec : VSpec R 0 3 (-2) (iotaDiff0X R D I U R6) :=
  (iotaDiff0Row_spec R D I U R6 2).cast_deg (by change (-2 : ℤ) + 0 = -2; rfl)

lemma iotaDiff0Row_d (b : Fin 17) :
    (vAlg R).d (iotaDiff0Row R D I U R6 b) =
      iotaDiff0Cocycle R D I U R6 PUnit.unit b + ∑ c : Fin 17, iotaDiff0Row R D I U R6 c * p1V R (tri2_1Del R c b) := by
  have h := drinRowContract_eq (T := unitCol R 0) (k := .inl 8) (q := -1)
    (iotaDiff0Cocycle_spec R D I U R6) (iotaDiff0Cocycle_d R D I U R6) PUnit.unit b
  simp only [unitCol, zero_mul, Finset.sum_const_zero, zero_add, np0_r6b, npm1_r6b, one_zsmul, neg_one_zsmul] at h
  rw [show (fun _ : Unit ↦ iotaDiff0Cocycle R D I U R6 PUnit.unit) = iotaDiff0Cocycle R D I U R6 from funext fun () ↦ rfl] at h
  change iotaDiff0Cocycle R D I U R6 () b =
    (∑ c : Fin 17, drinRowContract R (.inl 8) (iotaDiff0Cocycle R D I U R6) () c * p1V R (tri2_1Del R c b)) +
      (-((vAlg R).d (drinRowContract R (.inl 8) (iotaDiff0Cocycle R D I U R6) () b))) at h
  dsimp only [iotaDiff0Row]; simp only [vd_neg, neg_mul, Finset.sum_neg_distrib]
  exact (fun {G : Type} [AddCommGroup G] {x s d : G} (h' : x = s + -d) ↦
    (eq_of_sub_eq_zero (by rw [show -d - (x + -s) = (s + -d) - x by abel, ← h', sub_self]) : -d = x + -s)) h

lemma iotaDiff0_d :
    (vAlg R).d (iotaDiff0 R D I U R6) =
      (∑ p : PredRm1Idx, eIota0 R D I p * predJ0 R D p) - p1V R (aiota00 R) := by
  have h := iotaDiff0Row_d R D I U R6 0
  have hs : ∑ c : Fin 17, iotaDiff0Row R D I U R6 c * p1V R (tri2_1Del R c 0) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      rw [show tri2_1Del R c 0 = 0 by unfold tri2_1Del; simp only [Fin.isValue, Fin.val_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, false_and, and_false, ↓reduceIte], p1V_zero, mul_zero]
  rw [hs, add_zero] at h; exact h

lemma iotaDiff0Y_d :
    (vAlg R).d (iotaDiff0Y R D I U R6) =
      (∑ p : PredRm1Idx, eIota0 R D I p * predJY R D p) - (p1V R (yP R) * iotaDiff1 R D I - p1V R (aiotaRY R)) +
        iotaDiff0 R D I U R6 * p1V R (yR R) := by
  have h := iotaDiff0Row_d R D I U R6 1
  have hs : ∑ c : Fin 17, iotaDiff0Row R D I U R6 c * p1V R (tri2_1Del R c 1) = iotaDiff0 R D I U R6 * p1V R (yR R) := by
    rw [Finset.sum_eq_single 0 (fun c _ hc ↦ by
      rw [show tri2_1Del R c 1 = 0 by unfold tri2_1Del; simp [show c.1 ≠ 0 from fun h' ↦ hc (Fin.ext h')],
        p1V_zero, mul_zero]) (by simp)]
    rfl
  rw [hs] at h; exact h

lemma iotaDiff0X_d :
    (vAlg R).d (iotaDiff0X R D I U R6) =
      (∑ p : PredRm1Idx, eIota0 R D I p * predJX R D p) +
        (p1V R (xP R) * iotaDiff00 R D I U R6 + R6.z0_0 * p1V R (yR R) - p1V R (aiotaR0 R)) -
        iotaDiff0 R D I U R6 * p1V R (xR R) := by
  have h := iotaDiff0Row_d R D I U R6 2
  have hs : ∑ c : Fin 17, iotaDiff0Row R D I U R6 c * p1V R (tri2_1Del R c 2) = -(iotaDiff0 R D I U R6 * p1V R (xR R)) := by
    rw [Finset.sum_eq_single 0 (fun c _ hc ↦ by
      rw [show tri2_1Del R c 2 = 0 by unfold tri2_1Del; simp [show c.1 ≠ 0 from fun h' ↦ hc (Fin.ext h')],
        p1V_zero, mul_zero]) (by simp)]
    change iotaDiff0 R D I U R6 * p1V R (-xR R) = _; rw [p1V_neg, mul_neg]
  rw [hs] at h; change _ = (_ - (-_)) + _ at h; rw [sub_neg_eq_add, ← sub_eq_add_neg] at h
  exact h

end IotaDiff0

end IntegralARC.ProjectiveLine
