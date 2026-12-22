/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredNuGamma
public import IntegralARC.ProjectiveLine.PredNuRel6B

/-! # Full predecessor `(ν̃, ν̃R, rel3̃, rel3̃S, rel6̃, rel6̃S)` package (Proposition 3.9, Step 4)

Combines `PredNuRel3Data` (`PredRel3.lean`), the normalized comparison homotopy `PredGammaData`
(`PredNuGamma.lean`), and the `ι`-comparison homotopies `iotaDiff1` / `iotaDiff00` / `iotaDiff01` /
`iotaDiff0` plus point-`∞` 2-cells `PredRel6Data` (`PredNuRel6Data.lean`, `PredNuRel6.lean`,
`PredNuRel6B.lean`) to assemble `PredNuFullData R D H I` (mirroring `SuccNuFullData` in
`SuccBaseHom.lean`) and prove `exists_predNuFull` and `exists_predFullWithNu`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded IntegralARC.Lift IntegralARC.Kernel
  IntegralARC.Kernel.TwistCol
open scoped BigOperators

/-! ## Section 1: `PredNuFullData` structure -/

section Defs

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D) (I : PredIotaData R D)

/-- Full package of localized `(ν̃, ν̃R, rel3̃, rel3̃S, rel6̃, rel6̃S)` matrices in `PMat R D`
satisfying all degrees, idempotent cuts, and `p1LabelBoundary` equations (with `predAR = 0` and
`predIotaR0 = 0`). -/
structure PredNuFullData : Type where
  nu : Fin 3 → PMat R D
  nuR : Fin 4 → PMat R D
  rel3 : Fin 2 → PMat R D
  rel3S : Fin 3 → PMat R D
  rel6 : Fin 3 → PMat R D
  rel6S : Fin 5 → PMat R D
  nu_mem : ∀ k, nu k ∈ TwistEnd.gr (p1PredData R D) 0
  nuR_mem : ∀ k, nuR k ∈ TwistEnd.gr (p1PredData R D) (-1)
  rel3_mem : ∀ k, rel3 k ∈ TwistEnd.gr (p1PredData R D) (-1)
  rel3S_mem : ∀ k, rel3S k ∈ TwistEnd.gr (p1PredData R D) (-2)
  rel6_mem : ∀ k, rel6 k ∈ TwistEnd.gr (p1PredData R D) (-1)
  rel6S_mem : ∀ k, rel6S k ∈ TwistEnd.gr (p1PredData R D) (-2)
  nu_cut : ∀ k, pIdem R 3 * nu k = nu k ∧ nu k * pIdem R 4 = nu k
  nuR_cut : ∀ k, pIdem R 2 * nuR k = nuR k ∧ nuR k * pIdem R 4 = nuR k
  rel3_cut : ∀ k, pIdem R 1 * rel3 k = rel3 k ∧ rel3 k * pIdem R 4 = rel3 k
  rel3S_cut : ∀ k, pIdem R 0 * rel3S k = rel3S k ∧ rel3S k * pIdem R 4 = rel3S k
  rel6_cut : ∀ k, pIdem R 1 * rel6 k = rel6 k ∧ rel6 k * pIdem R 5 = rel6 k
  rel6S_cut : ∀ k, pIdem R 0 * rel6S k = rel6S k ∧ rel6S k * pIdem R 5 = rel6S k
  d_nu : ∀ k, pD R (nu k) = 0
  d_nuR0 : pD R (nuR 0) = predYR R D * nu 0
  d_nuR1 : pD R (nuR 1) = predXR R D * nu 0 - predYR R D * nu 1
  d_nuR2 : pD R (nuR 2) = predXR R D * nu 1 - predYR R D * nu 2
  d_nuR3 : pD R (nuR 3) = predXR R D * nu 2
  d_rel3_0 : pD R (rel3 0) = predH1 R D H * predXR R D * nu 0 - predM R D
  d_rel3_1 : pD R (rel3 1) = predH1 R D H * predXR R D * nu 1
  d_rel3S_0 : pD R (rel3S 0) = predYP R D * rel3 0 -
    (predH0 R D * nu 0 + predXP R D * predH1 R D H * nuR 0 - predMR R D false)
  d_rel3S_1 : pD R (rel3S 1) = predXP R D * rel3 0 - predYP R D * rel3 1 -
    (-(predH0 R D * nu 1) + predXP R D * predH1 R D H * nuR 1 - predMR R D true)
  d_rel3S_2 : pD R (rel3S 2) = predXP R D * rel3 1 -
    (-(predH0 R D * nu 2) + predXP R D * predH1 R D H * nuR 2 +
      predYP R D * predH1 R D H * nuR 3)
  d_rel6_0 : pD R (rel6 0) =
    predIota1 R D I * (predA R D 0 - nu 0) * predT R D - predPa0 R D * predG R D
  d_rel6_1 : pD R (rel6 1) =
    predIota1 R D I * (predA R D 1 - nu 1) * predT R D + predM R D * predG R D
  d_rel6_2 : pD R (rel6 2) =
    predIota1 R D I * (predA R D 2 - nu 2) * predT R D - predPa1 R D * predG R D
  d_rel6S_0 : pD R (rel6S 0) = predYP R D * rel6 0 -
    (-(predIotaRY R D * (predA R D 0 - nu 0) * predT R D) +
      predIota00 R D I * (-nuR 0) * predT R D - predSpa0 R D * predG R D)
  d_rel6S_1 : pD R (rel6S 1) = predYP R D * rel6 1 -
    (-(predIotaRY R D * (predA R D 1 - nu 1) * predT R D) -
      predIota00 R D I * (-nuR 1) * predT R D +
      predIotaR0 R D * (predA R D 0 - nu 0) * predT R D +
      predIota01 R D I * (-nuR 0) * predT R D + predMR R D false * predG R D)
  d_rel6S_2 : pD R (rel6S 2) = predXP R D * rel6 1 -
    (-(predIotaRX R D * (predA R D 1 - nu 1) * predT R D) +
      predIota01 R D I * (-nuR 2) * predT R D -
      predIotaR0 R D * (predA R D 2 - nu 2) * predT R D +
      predIota00 R D I * (-nuR 3) * predT R D + predMR R D true * predG R D)
  d_rel6S_3 : pD R (rel6S 3) = predXP R D * rel6 2 -
    (-(predIotaRX R D * (predA R D 2 - nu 2) * predT R D) +
      predIota01 R D I * (-nuR 3) * predT R D - predSpa2 R D * predG R D)
  d_rel6S_4 : pD R (rel6S 4) = predXP R D * rel6 0 - predYP R D * rel6 2 -
    (-(predIotaRX R D * (predA R D 0 - nu 0) * predT R D) +
      predIotaRY R D * (predA R D 2 - nu 2) * predT R D +
      predIota01 R D I * (-nuR 1) * predT R D -
      predIotaR0 R D * (predA R D 1 - nu 1) * predT R D +
      predIota00 R D I * (-nuR 2) * predT R D - predSpa1 R D * predG R D)

end Defs

/-! ## Section 2: Pairing helpers and `mkPredNuFull` -/

section Build

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D) (I : PredIotaData R D)
  (U : PredNuInfData R)

lemma np0_nu : ((0 : ℤ).negOnePow : ℤ) = 1 := rfl
lemma pVal_zero_nu (R : Type) [CommRing R] {D : PredData R} (i j : PredIdx) :
    pVal R (0 : PMat R D) i j = 0 := rfl
lemma np1_nu : ((1 : ℤ).negOnePow : ℤ) = -1 := rfl
lemma npm1_nu : ((-1 : ℤ).negOnePow : ℤ) = -1 := rfl

lemma vspec_sum_nu {ι : Type} [Fintype ι] {l r : Fin 8} {d : ℤ} {f : ι → (vAlg R).A}
    (hf : ∀ i, VSpec R l r d (f i)) : VSpec R l r d (∑ i, f i) :=
  ⟨by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hf i).left,
   by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (hf i).right,
   Submodule.sum_mem _ fun i _ ↦ (hf i).mem⟩

lemma val_pIdem_mul_left (v : Fin 8) (M : PMat R D) (j l : PredIdx) :
    pVal R (pIdem R v * M) j l = if j.vert = v then pVal R M j l else 0 := by
  change ∑ i : PredIdx, pVal R (pIdem R v) j i * pVal R M i l = _
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [val_pIdem, ite_eq_right (fun h ↦ hi h.1.symm), zero_mul]) (by simp), val_pIdem]
  by_cases h : j.vert = v
  · rw [ite_eq_left ⟨rfl, h⟩, ite_eq_left h]; exact (M.cut j l).1
  · rw [ite_eq_right (fun h' ↦ h h'.2), ite_eq_right h, zero_mul]

lemma val_mul_pIdem_right (v : Fin 8) (M : PMat R D) (j l : PredIdx) :
    pVal R (M * pIdem R v) j l = if l.vert = v then pVal R M j l else 0 := by
  change ∑ i : PredIdx, pVal R M j i * pVal R (pIdem R v) i l = _
  rw [Finset.sum_eq_single l (fun i _ hi ↦ by rw [val_pIdem, ite_eq_right (fun h ↦ hi h.1), mul_zero]) (by simp), val_pIdem]
  by_cases h : l.vert = v
  · rw [ite_eq_left ⟨rfl, h⟩, ite_eq_left h]; exact (M.cut j l).2
  · rw [ite_eq_right (fun h' ↦ h h'.2), ite_eq_right h, mul_zero]

/-- `d(∑ i, φ i * ψ i)` when `φ` is a degree-`0` closed row (`d φ = φ * δ`). -/
private lemma vd_pair_closed {ι : Type} [Fintype ι]
    {deg : ι → ℤ} {δ : ι → ι → (vAlg R).A} {φ ψ : ι → (vAlg R).A}
    (hφ : ∀ i, φ i ∈ (vAlg R).grading (deg i))
    (hdφ : ∀ i, (vAlg R).d (φ i) = ∑ j, φ j * δ j i) :
    (vAlg R).d (∑ i, φ i * ψ i) =
      ∑ i, φ i * ((∑ j, δ i j * ψ j) + ((deg i).negOnePow : ℤ) • (vAlg R).d (ψ i)) := by
  rw [map_sum]
  have h1 : ∀ i, (vAlg R).d (φ i * ψ i) =
      (∑ j, φ j * δ j i * ψ i) + φ i * (((deg i).negOnePow : ℤ) • (vAlg R).d (ψ i)) := fun i ↦ by
    rw [DGA.leibniz_left (vAlg R) (hφ i), hdφ i, Finset.sum_mul, ← mul_smul_comm]
  simp_rw [h1, Finset.sum_add_distrib, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp_rw [← Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_add]

lemma d_pair_r0_g1 (N : PredNuRel3Data R D H) (G : PredGammaData R D H N U)
    (M : PMat R D) (hM : M ∈ TwistEnd.gr (p1PredData R D) 0) (hdM : pD R M = 0)
    (k : Fin 3) :
    (vAlg R).d (∑ r : R0Idx, pVal R M .p0 r.1 * G.g1 k r) =
      pVal R (M * predXR R D * N.nu k) .p0 .e -
      (∑ r : R0Idx, pVal R M .p0 r.1 * predJ1 R r) * p1V R (av R k) := by
  have hdφ : ∀ r : R0Idx, (vAlg R).d (pVal R M .p0 r.1) =
      ∑ s : R0Idx, pVal R M .p0 s.1 * p1PredDelta R D s.1 r.1 := fun r ↦ by
    have h := congrArg (fun X ↦ pVal R X .p0 r.1) hdM
    change TwistEnd.val (p1PredData R D) (TwistEnd.dLin (p1PredData R D) M) .p0 r.1 = 0 at h
    rw [TwistEnd.val_dLin_homog (p1PredData R D) hM .p0 r.1, show sgn (p1PredData R D) .p0 = 1 from rfl, one_zsmul] at h
    have hL0 : ∑ q : PredIdx, (p1PredData R D).δ .p0 q * TwistEnd.val (p1PredData R D) M q r.1 = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by rw [show (p1PredData R D).δ .p0 q = 0 from by cases q <;> rfl, zero_mul]
    have hR0 := sum_subtype_of_zero (fun s : PredIdx ↦ s.vert = 2)
      (fun s ↦ pVal R M .p0 s * p1PredDelta R D s r.1) fun s hs ↦ by
        rw [p1PredDelta_vert R D s r.1 (r.2.symm ▸ hs), mul_zero]
    rw [hL0, zero_add, np0_nu, one_zsmul] at h; rw [← hR0]; exact sub_eq_zero.mp h
  rw [vd_pair_closed R (deg := fun r : R0Idx ↦ r.1.deg) (δ := fun r s ↦ p1PredDelta R D r.1 s.1)
    (fun r ↦ by have := hM .p0 r.1; change _ ∈ (vAlg R).grading (0 + r.1.deg - 0) at this; rwa [zero_add, sub_zero] at this) hdφ]
  simp_rw [G.d_g1, cmpF1, cmpG1, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  congr 1; rw [mul_assoc]
  exact (sum_subtype_of_zero (fun r : PredIdx ↦ r.vert = 2)
    (fun r ↦ pVal R M .p0 r * pVal R (predXR R D * N.nu k) r .e) fun r hr ↦ by
    have : pVal R (predXR R D * N.nu k) r .e = 0 := by
      change ∑ j : PredIdx, pVal R (predXR R D) r j * pVal R (N.nu k) j .e = 0
      exact Finset.sum_eq_zero fun j _ ↦ by rw [pVal_predXR_cut R r j (Or.inl hr), zero_mul]
    rw [this, mul_zero]).symm

lemma d_pair_rm1_g0 (N : PredNuRel3Data R D H) (G : PredGammaData R D H N U)
    {l : Fin 8} (e : PredRm1Idx → (vAlg R).A)
    (he : ∀ p, VSpec R l p.base p.deg (e p))
    (hde : ∀ p, (vAlg R).d (e p) = ∑ q : PredRm1Idx, e q * predRm1Delta R D q p)
    (k : Fin 4) :
    (vAlg R).d (∑ p : PredRm1Idx, e p * G.g0 k p) =
      -(∑ p : PredRm1Idx, e p * cmpF0 R D H N k p) +
      (∑ p : PredRm1Idx, e p * cmpG0 R D k p) +
      (∑ p : PredRm1Idx, e p * cmpKron R G.g1 k p) := by
  rw [vd_pair_closed R (deg := PredRm1Idx.deg) (δ := predRm1Delta R D) (fun p ↦ (he p).mem) hde]
  simp only [G.d_g0, mul_add, mul_neg, mul_sub, sub_eq_add_neg, neg_add, neg_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]

lemma pVal_mul_pIdem_single {a b c : PredIdx} (v : Fin 8) (hb : b.vert = v)
    (M : PMat R D) (N : PMat R D) (hM : M * pIdem R v = M) :
    pVal R (M * N) a c = ∑ i : { x : PredIdx // x.vert = v }, pVal R M a i.1 * pVal R N i.1 c := by
  change ∑ x : PredIdx, pVal R M a x * pVal R N x c = _
  exact sum_subtype_of_zero (fun x : PredIdx ↦ x.vert = v) _ fun x hx ↦ by
    have := congrArg (fun X ↦ pVal R X a x) hM
    rw [val_mul_pIdem_right, ite_eq_right hx] at this; rw [← this, zero_mul]

lemma mkP1Mat_e_mul_h (fx fy s c : (vAlg R).A) (hc : VSpec R 4 5 0 c) :
    mkP1Mat R D .e fx fy s * pSingle R .e .h c = mkP1Mat R D .h (fx * c) (fy * c) (s * c) := by
  unfold mkP1Mat; simp only [add_mul, pSingle_mul, PredIdx.base, ↓reduceIte, mul_assoc, hc.left]

lemma pSingle_p0_e_mul_h (x c : (vAlg R).A) (hc : VSpec R 4 5 0 c) :
    pSingle R (D := D) .p0 .e x * pSingle R (D := D) .e .h c = pSingle R .p0 .h (x * c) := by
  rw [pSingle_mul, ite_eq_left rfl, show PredIdx.e.base = 4 from rfl, mul_assoc, hc.left]

lemma pred_e_col_mul_t (X : PMat R D) (a : PredIdx) :
    pVal R (X * predT R D) a .h = pVal R X a .e * p1V R (at_ R) := by
  change ∑ j : PredIdx, pVal R X a j * pVal R (predT R D) j .h = _
  rw [Finset.sum_eq_single .e (fun j _ hj ↦ by unfold predT; rw [val_pSingle, ite_eq_right (fun ⟨h, _⟩ ↦ hj h), mul_zero]) (by simp)]
  unfold predT
  rw [val_pSingle, ite_eq_left ⟨rfl, rfl⟩,
    show eV R PredIdx.e.base * p1V R (at_ R) = p1V R (at_ R) from (VSpec.ofC0 (c0_t R)).left,
    show p1V R (at_ R) * eV R PredIdx.h.base = p1V R (at_ R) from (VSpec.ofC0 (c0_t R)).right]

lemma pVal_predT_eq_zero (X : PMat R D) (a l : PredIdx) (hl : l ≠ .h) :
    pVal R (X * predT R D) a l = 0 := by
  change ∑ j : PredIdx, pVal R X a j * pVal R (predT R D) j l = 0
  exact Finset.sum_eq_zero fun j _ ↦ by unfold predT; rw [val_pSingle, ite_eq_right (fun ⟨_, h⟩ ↦ hl h), mul_zero]

lemma mkP1_h_cut (fx fy s : (vAlg R).A) :
    pIdem R 1 * mkP1Mat R D .h fx fy s = mkP1Mat R D .h fx fy s ∧
    mkP1Mat R D .h fx fy s * pIdem R 5 = mkP1Mat R D .h fx fy s := by
  constructor
  · unfold mkP1Mat; simp only [mul_add, pIdem_mul_pSingle_left, PredIdx.vert, ↓reduceIte]
  · unfold mkP1Mat; simp only [add_mul, pSingle_mul_pIdem_right, PredIdx.vert, ↓reduceIte]

lemma pSingle_p0_h_cut (x : (vAlg R).A) :
    pIdem R 0 * pSingle R (D := D) .p0 .h x = pSingle R .p0 .h x ∧
    pSingle R (D := D) .p0 .h x * pIdem R 5 = pSingle R .p0 .h x := by
  constructor
  · simp only [pIdem_mul_pSingle_left, PredIdx.vert, ↓reduceIte]
  · simp only [pSingle_mul_pIdem_right, PredIdx.vert, ↓reduceIte]

lemma pD_mkP1_h {fx fy s : (vAlg R).A}
    (hfx : VSpec R 1 5 (-1) fx) (hfy : VSpec R 1 5 (-1) fy) (hs : VSpec R 0 5 (-2) s) :
    pD R (mkP1Mat R D .h fx fy s) =
      mkP1Mat R D .h ((vAlg R).d fx) ((vAlg R).d fy)
        (p1V R (yP R) * fx - p1V R (xP R) * fy - (vAlg R).d s) := by
  unfold mkP1Mat; simp only [pD_add]
  rw [dLin_pSingle R (a := .p1x) (b := .h) hfx, dLin_pSingle R (a := .p1y) (b := .h) hfy,
    dLin_pSingle R (a := .p1r) (b := .h) hs]
  have hL : ∀ (a : PredIdx) (x : (vAlg R).A), a = .p1x ∨ a = .p1y ∨ a = .p1r →
      ∑ j : PredIdx, pSingle R (D := D) j .h (p1PredDelta R D j a * x) =
        pSingle R .p1r .h (p1PredDelta R D .p1r a * x) := fun a x ha ↦
    Finset.sum_eq_single PredIdx.p1r (fun j _ hj ↦ by
      rw [show p1PredDelta R D j a = 0 from by
          rcases ha with rfl | rfl | rfl <;>
            (by_cases hjv : j.vert = 1
             · cases j with | p1r => exact absurd rfl hj | p1x | p1y => rfl | _ => simp [PredIdx.vert] at hjv
             · exact p1PredDelta_vert R D j _ hjv), zero_mul, pSingle_zero]) (by simp)
  have hRh : ∀ a x, ∑ l : PredIdx, pSingle R (D := D) a l (x * p1PredDelta R D .h l) = 0 :=
    fun a x ↦ Finset.sum_eq_zero fun l _ ↦ by rw [show p1PredDelta R D .h l = 0 from by cases l <;> rfl, mul_zero, pSingle_zero]
  rw [hL .p1x _ (Or.inl rfl), hL .p1y _ (Or.inr (Or.inl rfl)), hL .p1r _ (Or.inr (Or.inr rfl))]
  simp only [hRh, PredIdx.deg, np0_nu, np1_nu, npm1_nu, one_zsmul, neg_one_zsmul, smul_zero, sub_zero,
    show p1PredDelta R D .p1r .p1x = p1V R (yP R) from rfl,
    show p1PredDelta R D .p1r .p1y = -p1V R (xP R) from rfl,
    show p1PredDelta R D .p1r .p1r = 0 from rfl,
    zero_mul, neg_mul, pSingle_zero, pSingle_sub, pSingle_neg, add_zero, zero_add]
  abel

lemma pD_pSingle_p0_h {x : (vAlg R).A} (hx : VSpec R 1 5 (-2) x) :
    pD R (pSingle R (D := D) .p0 .h x) = pSingle R .p0 .h ((vAlg R).d x) := by
  rw [dLin_pSingle R (a := .p0) (b := .h) hx]
  have hL : ∑ j : PredIdx, pSingle R (D := D) j .h (p1PredDelta R D j .p0 * x) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [show p1PredDelta R D j .p0 = 0 by
        by_contra h; have := p1PredDelta_wt R D j .p0 h; simp [PredIdx.wt] at this, zero_mul, pSingle_zero]
  have hR : ∑ l : PredIdx, pSingle R (D := D) .p0 l (x * p1PredDelta R D .h l) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by cases l <;> simp [p1PredDelta, pSingle_zero]
  simp only [hL, hR, PredIdx.deg, np0_nu, one_zsmul, smul_zero, zero_add, sub_zero]

lemma pSingle_p0_h_spec {x : (vAlg R).A} (hx : VSpec R 1 5 (-2) x) :
    pSingle R (D := D) .p0 .h x ∈ TwistEnd.gr (p1PredData R D) (-2) :=
  pSingle_mem_spec R hx (by rfl)

lemma pVal_predT_p1_zero (X : PMat R D) (j l : PredIdx) (hj : j ≠ .p1x ∧ j ≠ .p1y ∧ j ≠ .p1r)
    (hX : ∀ i, pVal R X j i = 0) : pVal R (X * predT R D) j l = 0 := by
  change ∑ b : PredIdx, pVal R X j b * pVal R (predT R D) b l = 0
  exact Finset.sum_eq_zero fun b _ ↦ by rw [hX b, zero_mul]

lemma pVal_eq_pSingle_p0_h {x : (vAlg R).A} (hx : VSpec R 1 5 (-1) x) (M : PMat R D)
    (h0 : ∀ j l, (j ≠ .p0 ∨ l ≠ .h) → pVal R M j l = 0)
    (hval : x = pVal R M .p0 .h) : pSingle R (D := D) .p0 .h x = M := by
  apply pVal_ext R; intro j l
  by_cases h : j = .p0 ∧ l = .h
  · rcases h with ⟨rfl, rfl⟩; rw [val_pSingle, ite_eq_left ⟨rfl, rfl⟩, PredIdx.base, PredIdx.base, hx.left, hx.right, hval]
  · rw [val_pSingle, ite_eq_right (fun h' ↦ h ⟨h'.1, h'.2⟩), h0 j l (by tauto)]

set_option maxHeartbeats 1600000 in
/-- Construct `PredNuFullData R D H I` from `(N, G)` and `R6`. -/
def mkPredNuFull (R6 : PredRel6Data R D I U) (N : PredNuRel3Data R D H) (G : PredGammaData R D H N U) :
    PredNuFullData R D H I := by
  have ht := VClosed0.ofC0 (c0_t (withPin := true) R)
  have hg := VClosed0.ofC0 (c0_g (withPin := true) R)
  have hxP := VClosed0.ofC0 (c0_xP (withPin := true) R)
  have hyP := VClosed0.ofC0 (c0_yP (withPin := true) R)
  let t := p1V R (at_ R)
  let p01 : R0Idx → (vAlg R).A := fun r ↦ pVal R (predIota01 R D I) .p0 r.1
  let p00 : R0Idx → (vAlg R).A := fun r ↦ pVal R (predIota00 R D I) .p0 r.1
  let pRX : R1Idx → (vAlg R).A := fun j ↦ pVal R (predIotaRX R D) .p0 j.1
  let pRY : R1Idx → (vAlg R).A := fun j ↦ pVal R (predIotaRY R D) .p0 j.1
  let nuV : Fin 3 → R1Idx → (vAlg R).A := fun k j ↦ pVal R (N.nu k) j.1 .e
  let nuRV : Fin 4 → R0Idx → (vAlg R).A := fun k r ↦ pVal R (N.nuR k) r.1 .e
  let d1 := iotaDiff1 R D I; let d00 := iotaDiff00 R D I U R6
  let d01 := iotaDiff01 R D I U R6; let d01X := iotaDiff01X R D I U R6; let d01Y := iotaDiff01Y R D I U R6
  let d0 := iotaDiff0 R D I U R6; let d0X := iotaDiff0X R D I U R6; let d0Y := iotaDiff0Y R D I U R6
  let fx : Fin 3 → (vAlg R).A := fun k ↦
    p1V R (ar6 R k) - (d1 * p1V R (av R k) + (∑ r : R0Idx, p01 r * G.g1 k r) - ∑ j : R1Idx, pRX j * nuV k j) * t
  let fy : Fin 3 → (vAlg R).A := fun k ↦ match k.1 with
    | 0 => ((∑ j : R1Idx, pRY j * nuV 0 j) - ∑ r : R0Idx, p00 r * nuRV 0 r) * t
    | 1 => ((∑ j : R1Idx, pRY j * nuV 1 j) + (∑ r : R0Idx, p00 r * nuRV 1 r) - ∑ r : R0Idx, p01 r * nuRV 0 r) * t
    | _ => fx 0 - ((∑ j : R1Idx, pRX j * nuV 0 j) - (∑ j : R1Idx, pRY j * nuV 2 j) -
        (∑ r : R0Idx, p01 r * nuRV 1 r) - ∑ r : R0Idx, p00 r * nuRV 2 r) * t
  let fr : Fin 3 → (vAlg R).A := fun k ↦ match k.1 with
    | 0 => p1V R (pA R (.rel6S 0) rfl) +
        (-(∑ p : PredRm1Idx, eIota0 R D I p * G.g0 0 p) + d0 * p1V R (avR R 0) + d0Y * p1V R (av R 0)) * t
    | 1 => p1V R (pA R (.rel6S 1) rfl) +
        ((∑ p : PredRm1Idx, eIota0 R D I p * G.g0 1 p) - p1V R (xP R) * (∑ p : PredRm1Idx, eIota01 R D I p * G.g0 0 p) -
          d0 * p1V R (avR R 1) + d0X * p1V R (av R 0) + d0Y * p1V R (av R 1) +
          p1V R (xP R) * (d01 * p1V R (avR R 0) + d01Y * p1V R (av R 0)) + R6.z0_0 * p1V R (avR R 0)) * t
    | _ => -(p1V R (pA R (.rel6S 4) rfl)) +
        ((∑ p : PredRm1Idx, eIota0 R D I p * G.g0 2 p) + p1V R (xP R) * (∑ p : PredRm1Idx, eIota01 R D I p * G.g0 1 p) -
          d0 * p1V R (avR R 2) + d0X * p1V R (av R 1) + d0Y * p1V R (av R 2) -
          p1V R (xP R) * (d01 * p1V R (avR R 1) - d01X * p1V R (av R 0) - d01Y * p1V R (av R 1)) -
          R6.z0_0 * p1V R (avR R 1) - R6.z0_1 * p1V R (av R 0)) * t
  let s2 : (vAlg R).A := R6.r6_1.h₁ +
    (-(∑ p : PredRm1Idx, eIota01 R D I p * G.g0 2 p) + d00 * U.lam3 - iotaDiff00Row R D I U R6 10 * U.dInf +
      d01 * p1V R (avR R 2) - d01X * p1V R (av R 1) - d01Y * p1V R (av R 2)) * t
  let s3 : (vAlg R).A := R6.r6_2.h₁ + (d1 * U.lam3 - iotaDiff1Row R D I 10 * U.dInf) * t
  let r6 : Fin 3 → PMat R D := fun k ↦ mkP1Mat R D .h (fx k) (fy k) (fr k)
  let r6S : Fin 5 → PMat R D := fun k ↦ match k.1 with
    | 2 => pSingle R .p0 .h s2
    | 3 => pSingle R .p0 .h s3
    | _ => 0
  have hnuV_s : ∀ k j, VSpec R j.1.base 4 (-j.1.deg) (nuV k j) := fun k j ↦
    ⟨((N.nu k).cut j.1 .e).1, ((N.nu k).cut j.1 .e).2,
      by have := N.nu_mem k j.1 .e; change _ ∈ (vAlg R).grading (0 + 0 - j.1.deg) at this; rwa [zero_add, zero_sub] at this⟩
  have hnuRV_s : ∀ k r, VSpec R r.1.base 4 (-1 - r.1.deg) (nuRV k r) := fun k r ↦
    ⟨((N.nuR k).cut r.1 .e).1, ((N.nuR k).cut r.1 .e).2,
      by have := N.nuR_mem k r.1 .e; change _ ∈ (vAlg R).grading (-1 + 0 - r.1.deg) at this; rwa [add_zero] at this⟩
  have hp01_s : ∀ r, VSpec R 1 r.1.base r.1.deg (p01 r) := fun r ↦ eIota01_spec R D I (.r0x r)
  have hp00_s : ∀ r, VSpec R 1 r.1.base r.1.deg (p00 r) := fun r ↦ iotaDiff00_phi_spec R D I r
  have hpRX_s : ∀ j, VSpec R 1 j.1.base (j.1.deg - 1) (pRX j) := fun j ↦
    ⟨((predIotaRX R D).cut .p0 j.1).1, ((predIotaRX R D).cut .p0 j.1).2,
      by have := predIotaRX_mem R D .p0 j.1; change _ ∈ (vAlg R).grading (-1 + j.1.deg - 0) at this; rwa [show (-1 : ℤ) + j.1.deg - 0 = j.1.deg - 1 by omega] at this⟩
  have hpRY_s : ∀ j, VSpec R 1 j.1.base (j.1.deg - 1) (pRY j) := fun j ↦
    ⟨((predIotaRY R D).cut .p0 j.1).1, ((predIotaRY R D).cut .p0 j.1).2,
      by have := predIotaRY_mem R D .p0 j.1; change _ ∈ (vAlg R).grading (-1 + j.1.deg - 0) at this; rwa [show (-1 : ℤ) + j.1.deg - 0 = j.1.deg - 1 by omega] at this⟩
  have hfx_s : ∀ k, VSpec R 1 5 (-1) (fx k) := fun k ↦
    VSpec.sub
      (VSpec.ofHS (HasSpec.ofLabel R (.rel6 k) rfl) : VSpec R 1 5 (-1) _)
      ((VSpec.mul
        ((VSpec.add
          ((iotaDiff1_spec R D I).mul (VSpec.ofC0 (c0_av R k)) |>.cast_deg (d₂ := -1) (by omega))
          (vspec_sum_nu R (d := -1) fun r ↦ ((hp01_s r).mul (G.g1_spec k r)).cast_deg (by omega))).sub
          (vspec_sum_nu R (d := -1) fun j ↦ ((hpRX_s j).mul (hnuV_s k j)).cast_deg (by omega)))
        ht.spec).cast_deg (by omega))
  have hfy_s : ∀ k, VSpec R 1 5 (-1) (fy k) := fun k ↦ by
    have sRX : ∀ i, VSpec R 1 4 (-1) (∑ j, pRX j * nuV i j) := fun i ↦ vspec_sum_nu R fun j ↦ ((hpRX_s j).mul (hnuV_s i j)).cast_deg (by ring)
    have sRY : ∀ i, VSpec R 1 4 (-1) (∑ j, pRY j * nuV i j) := fun i ↦ vspec_sum_nu R fun j ↦ ((hpRY_s j).mul (hnuV_s i j)).cast_deg (by ring)
    have s00 : ∀ i, VSpec R 1 4 (-1) (∑ r, p00 r * nuRV i r) := fun i ↦ vspec_sum_nu R fun r ↦ ((hp00_s r).mul (hnuRV_s i r)).cast_deg (by ring)
    have s01 : ∀ i, VSpec R 1 4 (-1) (∑ r, p01 r * nuRV i r) := fun i ↦ vspec_sum_nu R fun r ↦ ((hp01_s r).mul (hnuRV_s i r)).cast_deg (by ring)
    fin_cases k
    · exact ((sRY 0).sub (s00 0)).mul ht.spec
    · exact (((sRY 1).add (s00 1)).sub (s01 0)).mul ht.spec
    · exact (hfx_s 0).sub (((((sRX 0).sub (sRY 2)).sub (s01 1)).sub (s00 2)).mul ht.spec)
  have hfr_s : ∀ k, VSpec R 0 5 (-2) (fr k) := fun k ↦ by
    have se0 : ∀ i, VSpec R 0 4 (-2) (∑ p, eIota0 R D I p * G.g0 i p) := fun i ↦ vspec_sum_nu R fun p ↦ ((eIota0_spec R D I p).mul (G.g0_spec i p)).cast_deg (by ring)
    have se01 : ∀ i, VSpec R 0 4 (-2) (p1V R (xP R) * ∑ p, eIota01 R D I p * G.g0 i p) := fun i ↦ (hxP.spec.mul (vspec_sum_nu R (d := -2) fun p ↦ ((eIota01_spec R D I p).mul (G.g0_spec i p)).cast_deg (by ring))).cast_deg (by ring)
    have hvR : ∀ i, VSpec R 0 4 (-2) (d0 * p1V R (avR R i)) := fun i ↦ (iotaDiff0_spec R D I U R6).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 i) rfl))
    have hvX : ∀ i, VSpec R 0 4 (-2) (d0X * p1V R (av R i)) := fun i ↦ ((iotaDiff0X_spec R D I U R6).mul (VSpec.ofC0 (c0_av R i))).cast_deg (by ring)
    have hvY : ∀ i, VSpec R 0 4 (-2) (d0Y * p1V R (av R i)) := fun i ↦ ((iotaDiff0Y_spec R D I U R6).mul (VSpec.ofC0 (c0_av R i))).cast_deg (by ring)
    have h1R : ∀ i, VSpec R 1 4 (-2) (d01 * p1V R (avR R i)) := fun i ↦ (iotaDiff01_spec R D I U R6).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 i) rfl))
    have h1X : ∀ i, VSpec R 1 4 (-2) (d01X * p1V R (av R i)) := fun i ↦ ((iotaDiff01X_spec R D I U R6).mul (VSpec.ofC0 (c0_av R i))).cast_deg (by ring)
    have h1Y : ∀ i, VSpec R 1 4 (-2) (d01Y * p1V R (av R i)) := fun i ↦ ((iotaDiff01Y_spec R D I U R6).mul (VSpec.ofC0 (c0_av R i))).cast_deg (by ring)
    fin_cases k
    · exact (VSpec.ofHS (HasSpec.ofLabel R (.rel6S 0) rfl)).add ((((se0 0).neg.add (hvR 0)).add (hvY 0)).mul ht.spec)
    · exact (VSpec.ofHS (HasSpec.ofLabel R (.rel6S 1) rfl)).add
        ((((((((se0 1).sub (se01 0)).sub (hvR 1)).add (hvX 0)).add (hvY 1)).add
          ((hxP.spec.mul ((h1R 0).add (h1Y 0))).cast_deg (by ring))).add
          (R6.z0_0_spec.mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 0) rfl)))).mul ht.spec)
    · exact (VSpec.ofHS (HasSpec.ofLabel R (.rel6S 4) rfl)).neg.add
        (((((((((se0 2).add (se01 1)).sub (hvR 2)).add (hvX 1)).add (hvY 2)).sub
          ((hxP.spec.mul (((h1R 1).sub (h1X 0)).sub (h1Y 1))).cast_deg (by ring))).sub
          (R6.z0_0_spec.mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 1) rfl)))).sub
          ((R6.z0_1_spec.mul (VSpec.ofC0 (c0_av R 0))).cast_deg (by ring))).mul ht.spec)
  have hs2_s : VSpec R 1 5 (-2) s2 := by
    have h10 : VSpec R 1 4 (-2) (iotaDiff00Row R D I U R6 10) := (iotaDiff00Row_spec R D I U R6 10).cast_deg (by change (-2 : ℤ) + 0 = -2; rfl)
    exact R6.r6_1.h₁_spec.add
      (((((((vspec_sum_nu R fun p ↦ ((eIota01_spec R D I p).mul (G.g0_spec 2 p)).cast_deg (by ring)).neg.add
        ((iotaDiff00_spec R D I U R6).mul U.lam3_spec)).sub
        ((h10.mul U.dInf_spec).cast_deg (by ring))).add
        ((iotaDiff01_spec R D I U R6).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 2) rfl)))).sub
        (((iotaDiff01X_spec R D I U R6).mul (VSpec.ofC0 (c0_av R 1))).cast_deg (by ring))).sub
        (((iotaDiff01Y_spec R D I U R6).mul (VSpec.ofC0 (c0_av R 2))).cast_deg (by ring))).mul ht.spec)
  have hs3_s : VSpec R 1 5 (-2) s3 := by
    have h10 : VSpec R 1 4 (-2) (iotaDiff1Row R D I 10) := (iotaDiff1Row_spec R D I 10).cast_deg (by change (-2 : ℤ) + 0 = -2; rfl)
    exact R6.r6_2.h₁_spec.add
      ((((iotaDiff1_spec R D I).mul U.lam3_spec).sub ((h10.mul U.dInf_spec).cast_deg (by ring))).mul ht.spec)
  have h10_1_d : (vAlg R).d (iotaDiff1Row R D I 10) =
      (∑ r : R0Idx, p01 r * predJ1Row R r 10) + (hc3Null R D.inf.p0).h₁ + d1 * p1V R (ac R 3) := by
    have h := iotaDiff1Row_d R D I 10
    have hs : ∑ c : Fin 12, iotaDiff1Row R D I c * p1V R (tri2_0Del R c 10) = d1 * p1V R (ac R 3) := by
      rw [Finset.sum_eq_single 0 (fun c _ hc ↦ by
        rw [show tri2_0Del R c 10 = 0 by change (if c.1 = 0 ∧ 10 = 11 then _ else if c.1 = 0 then _ else if 10 = 11 then _ else 0) = 0; simp [show c.1 ≠ 0 from fun h' ↦ hc (Fin.ext h')], p1V_zero, mul_zero]) (by simp)]
      rfl
    rw [hs] at h; simpa only [tri2_0DiffCocycle, iotaDiff1E, show (10 : Fin 12).1 = 10 from rfl, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte, sub_neg_eq_add] using h
  have hmul_nu : ∀ (X : PMat R D) (a : PredIdx) (k : Fin 3),
      pVal R (X * N.nu k) a .e = ∑ j : R1Idx, pVal R X a j.1 * nuV k j := fun X a k ↦ by
    change ∑ j : PredIdx, pVal R X a j * pVal R (N.nu k) j .e = _
    exact sum_subtype_of_zero (fun j : PredIdx ↦ j.vert = 3) _ fun j hj ↦ by
      have := congrArg (fun M ↦ pVal R M j .e) (N.nu_cut k).1
      rw [val_pIdem_mul_left, if_neg hj] at this; rw [← this, mul_zero]
  have hmul_nuR : ∀ (X : PMat R D) (a : PredIdx) (k : Fin 4),
      pVal R (X * N.nuR k) a .e = ∑ r : R0Idx, pVal R X a r.1 * nuRV k r := fun X a k ↦ by
    change ∑ r : PredIdx, pVal R X a r * pVal R (N.nuR k) r .e = _
    exact sum_subtype_of_zero (fun r : PredIdx ↦ r.vert = 2) _ fun r hr ↦ by
      have := congrArg (fun M ↦ pVal R M r .e) (N.nuR_cut k).1
      rw [val_pIdem_mul_left, if_neg hr] at this; rw [← this, mul_zero]
  have hmul_t : ∀ (X : PMat R D) (a : PredIdx),
      pVal R (X * predT R D) a .h = pVal R X a .e * t := fun X a ↦
    pred_e_col_mul_t R D X a
  have hd_mat : ∀ (X Y : PMat R D) {mx my : ℤ} (a : PredIdx),
      X ∈ TwistEnd.gr (p1PredData R D) mx → Y ∈ TwistEnd.gr (p1PredData R D) my →
      a = .p0 →
      (vAlg R).d (pVal R (X * Y) a .e) =
        pVal R (pD R X * Y) a .e + (mx.negOnePow : ℤ) • pVal R (X * pD R Y) a .e := fun X Y {mx my} a hX hY ha ↦ by
    subst ha
    have h := congrArg (fun M ↦ pVal R M .p0 .e) (DGA.leibniz_left (TwistEnd.dga (p1PredData R D)) hX Y)
    change pVal R (pD R (X * Y)) .p0 .e = _ at h
    rw [val_pD_homog R (SetLike.mul_mem_graded hX hY) .p0 .e, show (PredIdx.p0.deg.negOnePow : ℤ) = 1 from rfl, one_zsmul] at h
    have hL : ∑ i : PredIdx, p1PredDelta R D .p0 i * pVal R (X * Y) i .e = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [show p1PredDelta R D .p0 i = 0 by cases i <;> rfl, zero_mul]
    have hR : ∑ i : PredIdx, pVal R (X * Y) .p0 i * p1PredDelta R D i .e = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [show p1PredDelta R D i .e = 0 from by
          by_cases h : i.vert = 4
          · cases i with | e => rfl | _ => simp [PredIdx.vert] at h
          · exact p1PredDelta_vert R D i .e h, mul_zero]
    rw [hL, hR, zero_add, smul_zero, sub_zero] at h; exact h
  have hsum_rx : ∀ k, (∑ j : R1Idx, pRX j * nuV k j) = pVal R (predIotaRX R D * N.nu k) .p0 .e :=
    fun k ↦ (hmul_nu (predIotaRX R D) .p0 k).symm
  have hsum_ry : ∀ k, (∑ j : R1Idx, pRY j * nuV k j) = pVal R (predIotaRY R D * N.nu k) .p0 .e :=
    fun k ↦ (hmul_nu (predIotaRY R D) .p0 k).symm
  have hsum_00 : ∀ k, (∑ r : R0Idx, p00 r * nuRV k r) = pVal R (predIota00 R D I * N.nuR k) .p0 .e :=
    fun k ↦ (hmul_nuR (predIota00 R D I) .p0 k).symm
  have hsum_01 : ∀ k, (∑ r : R0Idx, p01 r * nuRV k r) = pVal R (predIota01 R D I * N.nuR k) .p0 .e :=
    fun k ↦ (hmul_nuR (predIota01 R D I) .p0 k).symm
  have hpx_i1 : ∀ k, pVal R (predXP R D * predIota1 R D I * N.nu k) .p0 .e = pVal R (predIota1 R D I * N.nu k) .p1x .e := fun k ↦ by
    rw [mul_assoc]; change ∑ i : PredIdx, pVal R (predXP R D) .p0 i * pVal R (predIota1 R D I * N.nu k) i .e = _
    rw [Finset.sum_eq_single .p1x (fun i _ hi ↦ by unfold predXP; rw [val_pSingle, ite_eq_right (fun ⟨_, h⟩ ↦ hi h), zero_mul]) (by simp)]
    unfold predXP; rw [val_pSingle, ite_eq_left ⟨rfl, rfl⟩,
      show eV R PredIdx.p0.base * eV R PredIdx.p0.base = eV R 1 from eV_idem R 1,
      show eV R 1 * eV R PredIdx.p1x.base = eV R PredIdx.p1x.base from eV_idem R 1]
    exact ((predIota1 R D I * N.nu k).cut .p1x .e).1
  have hpy_i1 : ∀ k, pVal R (predYP R D * predIota1 R D I * N.nu k) .p0 .e = pVal R (predIota1 R D I * N.nu k) .p1y .e := fun k ↦ by
    rw [mul_assoc]; change ∑ i : PredIdx, pVal R (predYP R D) .p0 i * pVal R (predIota1 R D I * N.nu k) i .e = _
    rw [Finset.sum_eq_single .p1y (fun i _ hi ↦ by unfold predYP; rw [val_pSingle, ite_eq_right (fun ⟨_, h⟩ ↦ hi h), zero_mul]) (by simp)]
    unfold predYP; rw [val_pSingle, ite_eq_left ⟨rfl, rfl⟩,
      show eV R PredIdx.p0.base * eV R PredIdx.p0.base = eV R 1 from eV_idem R 1,
      show eV R 1 * eV R PredIdx.p1y.base = eV R PredIdx.p1y.base from eV_idem R 1]
    exact ((predIota1 R D I * N.nu k).cut .p1y .e).1
  have hiota_a : ∀ k : Fin 3, predIota1 R D I * predA R D k = match k with
    | 0 => mkP1Mat R D .e (p1V R (w0 R)) 0 (p1V R (sw0 R))
    | 1 => mkP1Mat R D .e (p1V R (w1 R)) 0 (p1V R (sw1y R))
    | 2 => mkP1Mat R D .e (p1V R (w2 R)) (p1V R (w0 R)) (p1V R (sw2m R)) := fun k ↦ by
    have he : ∀ (a : PredIdx) (x : (vAlg R).A), pSingle R (D := D) a .e (x * eV R 4) = pSingle R a .e x := fun a x ↦
      pVal_ext R fun j l ↦ by simp only [val_pSingle]; split_ifs <;> first | rfl | simp [mul_assoc, eV_idem]
    unfold predIota1 predA mkP1Mat
    fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, add_mul, pSingle_mul,
      PredIdx.base, reduceCtorEq, PredIdx.r1a.injEq, Fin.reduceEq, ↓reduceIte, add_zero, zero_add, he, pSingle_zero]
  have hdfx : ∀ k : Fin 3, (vAlg R).d (fx k) =
      (p1V R (aiota1 R * aa R k) - pVal R (predIota1 R D I * N.nu k) .p1x .e) * t -
      (match k with | 0 => p1V R (pa0 R) | 1 => -p1V R (aM R) | 2 => p1V R (pa1 R)) * p1V R (ag R) := fun k ↦ by
    dsimp only [fx]
    have hmem : d1 * p1V R (av R k) + (∑ r : R0Idx, p01 r * G.g1 k r) - ∑ j : R1Idx, pRX j * nuV k j ∈ (vAlg R).grading (-1) :=
      (((iotaDiff1_spec R D I).mul (VSpec.ofC0 (c0_av R k)) |>.cast_deg (by ring)).add
        (vspec_sum_nu R fun r ↦ ((hp01_s r).mul (G.g1_spec k r)).cast_deg (by ring))).sub
        (vspec_sum_nu R fun j ↦ ((hpRX_s j).mul (hnuV_s k j)).cast_deg (by ring)) |>.mem
    rw [vd_sub, vd_mul_rcl R hmem ht.closed, vd_sub, vd_add,
      vd_mul_rcl R (iotaDiff1_spec R D I).mem (VClosed0.ofC0 (c0_av R k)).closed, iotaDiff1_d,
      d_pair_r0_g1 R D H U N G (predIota01 R D I) (predIota01_mem R D I) (pD_predIota01 R D I) k,
      hsum_rx, hd_mat (predIotaRX R D) (N.nu k) .p0 (predIotaRX_mem R D) (N.nu_mem k) rfl,
      pD_predIotaRX R D I, N.d_nu k, mul_zero, pVal_zero_nu, smul_zero, add_zero,
      show (predIota01 R D I * predXR R D - predXP R D * predIota1 R D I) * N.nu k =
        predIota01 R D I * predXR R D * N.nu k - predXP R D * predIota1 R D I * N.nu k from sub_mul _ _ _,
      pVal_sub, hpx_i1]
    rw [p1V_d, dp_pA]
    fin_cases k <;> dsimp only <;>
      simp only [t, Fin.mk_zero, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl,
        p1LabelBoundary, p1V_add, p1V_sub, p1V_mul,
        add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_assoc] <;> abel
  have hdfy : ∀ k : Fin 3, (vAlg R).d (fy k) =
      ((match k with | 0 => 0 | 1 => 0 | 2 => p1V R (w0 R)) - pVal R (predIota1 R D I * N.nu k) .p1y .e) * t -
      (match k with | 0 => 0 | 1 => 0 | 2 => p1V R (pa0 R)) * p1V R (ag R) := fun k ↦ by
    have hd_rx : ∀ i, (vAlg R).d (∑ j, pRX j * nuV i j) =
        pVal R (predIota01 R D I * predXR R D * N.nu i) .p0 .e - pVal R (predIota1 R D I * N.nu i) .p1x .e := fun i ↦ by
      rw [hsum_rx, hd_mat (predIotaRX R D) (N.nu i) .p0 (predIotaRX_mem R D) (N.nu_mem i) rfl,
        pD_predIotaRX R D I, N.d_nu i, mul_zero, pVal_zero_nu, smul_zero, add_zero, sub_mul, pVal_sub, hpx_i1]
    have hd_ry : ∀ i, (vAlg R).d (∑ j, pRY j * nuV i j) =
        pVal R (predIota00 R D I * predYR R D * N.nu i) .p0 .e - pVal R (predIota1 R D I * N.nu i) .p1y .e := fun i ↦ by
      rw [hsum_ry, hd_mat (predIotaRY R D) (N.nu i) .p0 (predIotaRY_mem R D) (N.nu_mem i) rfl,
        pD_predIotaRY R D I, N.d_nu i, mul_zero, pVal_zero_nu, smul_zero, add_zero, sub_mul, pVal_sub, hpy_i1]
    have hd_00 : ∀ i, (vAlg R).d (∑ r, p00 r * nuRV i r) = pVal R (predIota00 R D I * pD R (N.nuR i)) .p0 .e := fun i ↦ by
      rw [hsum_00, hd_mat (predIota00 R D I) (N.nuR i) .p0 (predIota00_mem R D I) (N.nuR_mem i) rfl,
        pD_predIota00 R D I, zero_mul, pVal_zero_nu, zero_add, np0_nu, one_zsmul]
    have hd_01 : ∀ i, (vAlg R).d (∑ r, p01 r * nuRV i r) = pVal R (predIota01 R D I * pD R (N.nuR i)) .p0 .e := fun i ↦ by
      rw [hsum_01, hd_mat (predIota01 R D I) (N.nuR i) .p0 (predIota01_mem R D I) (N.nuR_mem i) rfl,
        pD_predIota01 R D I, zero_mul, pVal_zero_nu, zero_add, np0_nu, one_zsmul]
    have hcomm : predIota00 R D I * predXR R D = predIota01 R D I * predYR R D := by
      have h := pD_predIotaR0 R D I; rw [predIotaR0, pD_zero] at h; exact sub_eq_zero.mp h.symm
    fin_cases k <;> dsimp only
    · simp only [fy, Fin.mk_zero, Fin.val_zero]
      rw [vd_mul_rcl R ((vspec_sum_nu R (d := -1) fun j ↦ ((hpRY_s j).mul (hnuV_s 0 j)).cast_deg (by ring)).sub
        (vspec_sum_nu R (d := -1) fun r ↦ ((hp00_s r).mul (hnuRV_s 0 r)).cast_deg (by ring))).mem ht.closed,
        vd_sub, hd_ry 0, hd_00 0, N.d_nuR0, ← mul_assoc]
      simp only [t, zero_mul, sub_zero, zero_sub, sub_self, sub_eq_add_neg]; abel
    · simp only [fy, Fin.mk_one, Fin.val_one]
      rw [vd_mul_rcl R (((vspec_sum_nu R (d := -1) fun j ↦ ((hpRY_s j).mul (hnuV_s 1 j)).cast_deg (by ring)).add
        (vspec_sum_nu R (d := -1) fun r ↦ ((hp00_s r).mul (hnuRV_s 1 r)).cast_deg (by ring))).sub
        (vspec_sum_nu R (d := -1) fun r ↦ ((hp01_s r).mul (hnuRV_s 0 r)).cast_deg (by ring))).mem ht.closed,
        vd_sub, vd_add, hd_ry 1, hd_00 1, hd_01 0, N.d_nuR1, N.d_nuR0, mul_sub, pVal_sub,
        ← mul_assoc, ← mul_assoc, ← mul_assoc, hcomm]
      simp only [t, zero_mul, sub_zero, zero_sub]; abel
    · simp only [fy, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, Fin.val_two]
      rw [vd_sub, hdfx 0, vd_mul_rcl R (((((vspec_sum_nu R (d := -1) fun j ↦ ((hpRX_s j).mul (hnuV_s 0 j)).cast_deg (by ring)).sub
        (vspec_sum_nu R (d := -1) fun j ↦ ((hpRY_s j).mul (hnuV_s 2 j)).cast_deg (by ring))).sub
        (vspec_sum_nu R (d := -1) fun r ↦ ((hp01_s r).mul (hnuRV_s 1 r)).cast_deg (by ring))).sub
        (vspec_sum_nu R (d := -1) fun r ↦ ((hp00_s r).mul (hnuRV_s 2 r)).cast_deg (by ring)))).mem ht.closed,
        vd_sub, vd_sub, vd_sub, hd_rx 0, hd_ry 2, hd_01 1, hd_00 2, N.d_nuR1, N.d_nuR2,
        mul_sub, mul_sub, pVal_sub, pVal_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, hcomm]
      simp only [w0, sub_mul]; abel
  have hd_pair_g0_0 := d_pair_rm1_g0 R D H U N G (eIota0 R D I) (eIota0_spec R D I) (eIota0_d R D I)
  have hd_pair_g0_01 := d_pair_rm1_g0 R D H U N G (eIota01 R D I) (eIota01_spec R D I) (eIota01_d R D I)
  have heIota0_F0 : ∀ k : Fin 4, ∑ p : PredRm1Idx, eIota0 R D I p * cmpF0 R D H N k p =
      p1V R (xP R) * (∑ r : R0Idx, p00 r * nuRV k r) -
      match k.1 with
      | 0 => -(pVal R (predIota1 R D I * N.nu 0) .p1r .e + p1V R (yP R) * (∑ j, pRX j * nuV 0 j) - p1V R (xP R) * (∑ j, pRY j * nuV 0 j))
      | 1 => pVal R (predIota1 R D I * N.nu 1) .p1r .e + p1V R (yP R) * (∑ j, pRX j * nuV 1 j) - p1V R (xP R) * (∑ j, pRY j * nuV 1 j)
      | 2 => pVal R (predIota1 R D I * N.nu 2) .p1r .e + p1V R (yP R) * (∑ j, pRX j * nuV 2 j) - p1V R (xP R) * (∑ j, pRY j * nuV 2 j)
      | _ => 0 := fun k ↦ by
    rw [sum_predRm1Idx]
    fin_cases k <;> dsimp only <;> simp only [eIota0, cmpF0, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
      show (3 : Fin 4).1 = 3 from rfl, p00, pRX, pRY, nuV, nuRV,
      mul_zero, Finset.sum_const_zero, add_zero, sub_zero, mul_neg, neg_mul, neg_neg, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc,
      ← hmul_nu (predIota1 R D I) .p1r] <;> abel
  have hd_g1_two_sum : ∀ (φ : R0Idx → (vAlg R).A),
      ∑ r : R0Idx, φ r * (G.g1 2 r - nuRV 3 r) =
        (∑ r : R0Idx, φ r * predJ1Row R r 10) * U.dInf - (∑ r : R0Idx, φ r * predJ1 R r) * U.lam3 := fun φ ↦ by
    simp only [G.g1_two, cmpK1, nuRV, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]; abel
  have hd_fr0 : (vAlg R).d (fr 0) = p1V R (yP R) * fx 0 - p1V R (xP R) * fy 0 +
      (pVal R (predIota1 R D I * N.nu 0) .p1r .e - p1V R (sw0 R)) * t + p1V R (spa0 R) * p1V R (ag R) := by
    simp only [fr, fx, fy, Fin.val_zero]
    have hm : -(∑ p, eIota0 R D I p * G.g0 0 p) + d0 * p1V R (avR R 0) + d0Y * p1V R (av R 0) ∈ (vAlg R).grading (-2) :=
      (((vspec_sum_nu R fun p ↦ ((eIota0_spec R D I p).mul (G.g0_spec 0 p)).cast_deg (by ring)).neg.add
        ((iotaDiff0_spec R D I U R6).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 0) rfl)))).add
        (((iotaDiff0Y_spec R D I U R6).mul (VSpec.ofC0 (c0_av R 0))).cast_deg (by ring))).mem
    rw [vd_add, p1V_d, dp_pA, vd_mul_rcl R hm ht.closed, vd_add, vd_add, vd_neg, hd_pair_g0_0 0,
      heIota0_F0 0, vd_mul_m1 R (iotaDiff0_spec R D I U R6).mem, iotaDiff0_d, p1V_d, dp_pA,
      vd_mul_rcl R (iotaDiff0Y_spec R D I U R6).mem (VClosed0.ofC0 (c0_av R 0)).closed, iotaDiff0Y_d]
    simp only [t, d1, d00, d01, d01X, d01Y, d0, d0X, d0Y, p01, p00, pRX, pRY, nuV, nuRV,
      sum_predRm1Idx, eIota0, cmpG0, cmpKron, p1LabelBoundary, sw0,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, mul_add, mul_sub,
      neg_mul, mul_neg, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_mul, mul_assoc]; abel
  have hd_fr1 : (vAlg R).d (fr 1) = p1V R (yP R) * fx 1 - p1V R (xP R) * fy 1 +
      (pVal R (predIota1 R D I * N.nu 1) .p1r .e - p1V R (sw1y R)) * t - p1V R (aMR R false) * p1V R (ag R) := by
    simp only [fr, fx, fy, Fin.val_one]
    rw [vd_add, p1V_d, dp_pA, vd_mul_rcl R (m := -2) (by
      have se0 := vspec_sum_nu R (d := -2) fun p ↦ ((eIota0_spec R D I p).mul (G.g0_spec 1 p)).cast_deg (by ring)
      have se01 : VSpec R 0 4 (-2) (p1V R (xP R) * ∑ p, eIota01 R D I p * G.g0 0 p) :=
        (hxP.spec.mul (vspec_sum_nu R (d := -2) fun p ↦ ((eIota01_spec R D I p).mul (G.g0_spec 0 p)).cast_deg (by ring))).cast_deg (by ring)
      exact ((((((se0.sub se01).sub ((iotaDiff0_spec R D I U R6).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 1) rfl)))).add
        ((iotaDiff0X_spec R D I U R6).mul (VSpec.ofC0 (c0_av R 0)) |>.cast_deg (by ring))).add
        ((iotaDiff0Y_spec R D I U R6).mul (VSpec.ofC0 (c0_av R 1)) |>.cast_deg (by ring))).add
        ((hxP.spec.mul (((iotaDiff01_spec R D I U R6).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 0) rfl))).add
          ((iotaDiff01Y_spec R D I U R6).mul (VSpec.ofC0 (c0_av R 0)) |>.cast_deg (by ring)))).cast_deg (by ring))).add
        (R6.z0_0_spec.mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 0) rfl)))).mem) ht.closed,
      vd_add, vd_add, vd_add, vd_add, vd_sub, vd_sub, hd_pair_g0_0 1, heIota0_F0 1,
      vd_mul0_cl R hxP.spec.mem hxP.closed, hd_pair_g0_01 0,
      vd_mul_m1 R (iotaDiff0_spec R D I U R6).mem, iotaDiff0_d, p1V_d, dp_pA,
      vd_mul_rcl R (iotaDiff0X_spec R D I U R6).mem (VClosed0.ofC0 (c0_av R 0)).closed, iotaDiff0X_d,
      vd_mul_rcl R (iotaDiff0Y_spec R D I U R6).mem (VClosed0.ofC0 (c0_av R 1)).closed, iotaDiff0Y_d,
      vd_mul0_cl R hxP.spec.mem hxP.closed, vd_add,
      vd_mul_m1 R (iotaDiff01_spec R D I U R6).mem, iotaDiff01_d, p1V_d, dp_pA,
      vd_mul_rcl R (iotaDiff01Y_spec R D I U R6).mem (VClosed0.ofC0 (c0_av R 0)).closed, iotaDiff01Y_d,
      vd_mul_m1 R R6.z0_0_spec.mem, R6.dz0_0, p1V_d, dp_pA]
    simp only [t, d1, d00, d01, d01X, d01Y, d0, d0X, d0Y, p01, p00, pRX, pRY, nuV, nuRV,
      sum_predRm1Idx, eIota0, eIota01, cmpF0, cmpG0, cmpKron, p1LabelBoundary, sw1y, ioSY1,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, mul_add, mul_sub,
      neg_mul, mul_neg, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, Finset.sum_mul, mul_assoc]
    with_reducible abel
  have hd_fr2 : (vAlg R).d (fr 2) = p1V R (yP R) * fx 2 - p1V R (xP R) * fy 2 +
      (pVal R (predIota1 R D I * N.nu 2) .p1r .e - p1V R (sw2m R)) * t - p1V R (spa1 R) * p1V R (ag R) := by
    simp only [fr, fx, fy, Fin.val_two]
    rw [vd_add, vd_neg, p1V_d, dp_pA, vd_mul_rcl R (m := -2) (by
      have se0 := vspec_sum_nu R (d := -2) fun p ↦ ((eIota0_spec R D I p).mul (G.g0_spec 2 p)).cast_deg (by ring)
      have se01 : VSpec R 0 4 (-2) (p1V R (xP R) * ∑ p, eIota01 R D I p * G.g0 1 p) :=
        (hxP.spec.mul (vspec_sum_nu R (d := -2) fun p ↦ ((eIota01_spec R D I p).mul (G.g0_spec 1 p)).cast_deg (by ring))).cast_deg (by ring)
      exact (((((((se0.add se01).sub ((iotaDiff0_spec R D I U R6).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 2) rfl)))).add
        ((iotaDiff0X_spec R D I U R6).mul (VSpec.ofC0 (c0_av R 1)) |>.cast_deg (by ring))).add
        ((iotaDiff0Y_spec R D I U R6).mul (VSpec.ofC0 (c0_av R 2)) |>.cast_deg (by ring))).sub
        ((hxP.spec.mul ((((iotaDiff01_spec R D I U R6).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 1) rfl))).sub
          ((iotaDiff01X_spec R D I U R6).mul (VSpec.ofC0 (c0_av R 0)) |>.cast_deg (by ring))).sub
          ((iotaDiff01Y_spec R D I U R6).mul (VSpec.ofC0 (c0_av R 1)) |>.cast_deg (by ring)))).cast_deg (by ring))).sub
        (R6.z0_0_spec.mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 1) rfl)))).sub
        ((R6.z0_1_spec.mul (VSpec.ofC0 (c0_av R 0))).cast_deg (by ring))).mem) ht.closed,
      vd_sub, vd_sub, vd_sub, vd_add, vd_add, vd_sub, vd_add, hd_pair_g0_0 2, heIota0_F0 2,
      vd_mul0_cl R hxP.spec.mem hxP.closed, hd_pair_g0_01 1,
      vd_mul_m1 R (iotaDiff0_spec R D I U R6).mem, iotaDiff0_d, p1V_d, dp_pA,
      vd_mul_rcl R (iotaDiff0X_spec R D I U R6).mem (VClosed0.ofC0 (c0_av R 1)).closed, iotaDiff0X_d,
      vd_mul_rcl R (iotaDiff0Y_spec R D I U R6).mem (VClosed0.ofC0 (c0_av R 2)).closed, iotaDiff0Y_d,
      vd_mul0_cl R hxP.spec.mem hxP.closed, vd_sub, vd_sub,
      vd_mul_m1 R (iotaDiff01_spec R D I U R6).mem, iotaDiff01_d, p1V_d, dp_pA,
      vd_mul_rcl R (iotaDiff01X_spec R D I U R6).mem (VClosed0.ofC0 (c0_av R 0)).closed, iotaDiff01X_d,
      vd_mul_rcl R (iotaDiff01Y_spec R D I U R6).mem (VClosed0.ofC0 (c0_av R 1)).closed, iotaDiff01Y_d,
      vd_mul_m1 R R6.z0_0_spec.mem, R6.dz0_0, p1V_d, dp_pA,
      vd_mul_rcl R R6.z0_1_spec.mem (VClosed0.ofC0 (c0_av R 0)).closed, R6.dz0_1]
    simp only [t, d1, d00, d01, d01X, d01Y, d0, d0X, d0Y, p01, p00, pRX, pRY, nuV, nuRV,
      sum_predRm1Idx, eIota0, eIota01, cmpF0, cmpG0, cmpKron, p1LabelBoundary, sw2m, ioSMid,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, mul_add, mul_sub,
      neg_mul, mul_neg, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, Finset.sum_mul, mul_assoc]
    with_reducible abel
  have hp0_zero_of_pSingle : ∀ (X : PMat R D) (j l : PredIdx), j ≠ .p0 →
      (∀ i, pVal R X j i = 0) → pVal R (X * predT R D) j l = 0 := fun X j l _ hX ↦ by
    change ∑ i : PredIdx, pVal R X j i * pVal R (predT R D) i l = 0
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hX i, zero_mul]
  have hrow0_rx : ∀ j i, j ≠ .p0 → pVal R (predIotaRX R D) j i = 0 := fun j i hj ↦ by
    unfold predIotaRX; simp only [pVal_add, val_pSingle, hj, false_and, ↓reduceIte, add_zero]
  have hrow0_ry : ∀ j i, j ≠ .p0 → pVal R (predIotaRY R D) j i = 0 := fun j i hj ↦ by
    unfold predIotaRY; rw [val_pSingle, if_neg (fun h ↦ hj h.1)]
  have hrow0_00 : ∀ j i, j ≠ .p0 → pVal R (predIota00 R D I) j i = 0 := fun j i hj ↦ by
    unfold predIota00; simp only [pVal_add, val_pSingle, hj, false_and, ↓reduceIte, add_zero]
  have hrow0_01 : ∀ j i, j ≠ .p0 → pVal R (predIota01 R D I) j i = 0 := fun j i hj ↦ by
    unfold predIota01; simp only [pVal_add, val_pSingle, hj, false_and, ↓reduceIte, add_zero]
  have hrow0_mul : ∀ (A B : PMat R D) (j i : PredIdx), (∀ k, pVal R A j k = 0) → pVal R (A * B) j i = 0 :=
    fun A B j i hA ↦ by
      change ∑ k : PredIdx, pVal R A j k * pVal R B k i = 0
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hA k, zero_mul]
  have hrow1_i1 : ∀ j i, j ≠ .p1x → j ≠ .p1y → j ≠ .p1r → pVal R (predIota1 R D I) j i = 0 := fun j i hx hy hr ↦ by
    unfold predIota1 mkP1Mat; simp only [pVal_add, val_pSingle, hx, hy, hr, false_and, ↓reduceIte, add_zero]
  have hxp_mul_r6 : ∀ k, predXP R D * r6 k = pSingle R .p0 .h (fx k) := fun k ↦ by
    unfold predXP r6 mkP1Mat; simp only [mul_add, pSingle_mul, reduceCtorEq, ↓reduceIte, add_zero, zero_add,
      PredIdx.base, eV_idem, (hfx_s k).left, pSingle_zero]
  have hyp_mul_r6 : ∀ k, predYP R D * r6 k = pSingle R .p0 .h (fy k) := fun k ↦ by
    unfold predYP r6 mkP1Mat; simp only [mul_add, pSingle_mul, reduceCtorEq, ↓reduceIte, add_zero, zero_add,
      PredIdx.base, eV_idem, (hfy_s k).left, pSingle_zero]
  have hcheck_r6 : ∀ k : Fin 3,
      pD R (r6 k) = predIota1 R D I * (predA R D k - N.nu k) * predT R D -
        (match k with | 0 => predPa0 R D | 1 => -predM R D | 2 => predPa1 R D) * predG R D := fun k ↦ by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl <;>
    ( rw [pD_mkP1_h R D (hfx_s _) (hfy_s _) (hfr_s _),
        show predIota1 R D I * (predA R D _ - N.nu _) = predIota1 R D I * predA R D _ - predIota1 R D I * N.nu _ from mul_sub _ _ _,
        show (predIota1 R D I * predA R D _ - predIota1 R D I * N.nu _) * predT R D =
          predIota1 R D I * predA R D _ * predT R D - predIota1 R D I * N.nu _ * predT R D from sub_mul _ _ _,
        hiota_a _]
      apply pVal_ext R; intro j l
      have ht5 : p1V R (at_ R) * eV R 5 = p1V R (at_ R) := ht.spec.right
      have hg5 : p1V R (ag R) * eV R 5 = p1V R (ag R) := hg.spec.right
      have hmk0 : ∀ (u v w : (vAlg R).A), (j ≠ .p1x ∧ j ≠ .p1y ∧ j ≠ .p1r ∨ l ≠ .h) →
          pVal R (mkP1Mat R D .h u v w) j l = 0 := fun u v w h ↦ by
        unfold mkP1Mat; rcases h with ⟨hx, hy, hr⟩ | hl
        · simp only [pVal_add, val_pSingle, hx, hy, hr, false_and, ↓reduceIte, add_zero]
        · simp only [pVal_add, val_pSingle, hl, and_false, ↓reduceIte, add_zero]
      have hmk : ∀ (u v w : (vAlg R).A), (j = .p1x ∨ j = .p1y ∨ j = .p1r) →
          pVal R (mkP1Mat R D .h u v w) j .h = match j with
            | .p1x => eV R 1 * u * eV R 5 | .p1y => eV R 1 * v * eV R 5 | .p1r => eV R 0 * w * eV R 5 | _ => 0 :=
        fun u v w hj ↦ by rcases hj with rfl | rfl | rfl <;>
          simp [mkP1Mat, pVal_add, val_pSingle, PredIdx.base] )
    · rw [show mkP1Mat R D .e (p1V R (w0 R)) 0 (p1V R (sw0 R)) * predT R D =
            mkP1Mat R D .h (p1V R (w0 R) * t) (0 * t) (p1V R (sw0 R) * t) from mkP1Mat_e_mul_h R D _ _ _ _ ht.spec,
        show predPa0 R D * predG R D = mkP1Mat R D .h (p1V R (pa0 R) * p1V R (ag R)) (0 * p1V R (ag R)) (p1V R (spa0 R) * p1V R (ag R)) from mkP1Mat_e_mul_h R D _ _ _ _ hg.spec]
      by_cases hl : l = .h
      · subst hl
        by_cases hjp : j = .p1x ∨ j = .p1y ∨ j = .p1r
        · have hnu_l : ∀ a, eV R a.base * (pVal R (predIota1 R D I * N.nu 0) a .e * p1V R (at_ R)) =
              pVal R (predIota1 R D I * N.nu 0) a .e * p1V R (at_ R) := fun a ↦ by
            rw [← mul_assoc, show eV R a.base * pVal R (predIota1 R D I * N.nu 0) a .e = pVal R (predIota1 R D I * N.nu 0) a .e from ((predIota1 R D I * N.nu 0).cut a .e).1]
          simp only [pVal_sub, hmk _ _ _ hjp, hmul_t]
          rcases hjp with rfl | rfl | rfl <;>
            simp only [hdfx 0, hdfy 0, hd_fr0, w0, t, zero_mul, sub_zero, zero_sub,
              mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, mul_assoc, ht5, hg5,
              show eV R 1 * (pVal R (predIota1 R D I * N.nu 0) .p1x .e * p1V R (at_ R)) = _ from hnu_l .p1x,
              show eV R 1 * (pVal R (predIota1 R D I * N.nu 0) .p1y .e * p1V R (at_ R)) = _ from hnu_l .p1y,
              show eV R 0 * (pVal R (predIota1 R D I * N.nu 0) .p1r .e * p1V R (at_ R)) = _ from hnu_l .p1r,
              (hfx_s 0).left, (hfx_s 0).right, (hfy_s 0).left, (hfy_s 0).right] <;> abel
        · push Not at hjp
          rw [pVal_sub, pVal_sub, hmk0 _ _ _ (Or.inl hjp), hmk0 _ _ _ (Or.inl hjp), hmk0 _ _ _ (Or.inl hjp),
            hmul_t, hrow0_mul _ _ _ _ (fun _ ↦ hrow1_i1 j _ hjp.1 hjp.2.1 hjp.2.2), zero_mul, sub_zero, sub_zero]
      · rw [pVal_sub, pVal_sub, hmk0 _ _ _ (Or.inr hl), hmk0 _ _ _ (Or.inr hl), hmk0 _ _ _ (Or.inr hl),
          pVal_predT_eq_zero R D _ j l hl, sub_zero, sub_zero]
    · rw [show mkP1Mat R D .e (p1V R (w1 R)) 0 (p1V R (sw1y R)) * predT R D =
            mkP1Mat R D .h (p1V R (w1 R) * t) (0 * t) (p1V R (sw1y R) * t) from mkP1Mat_e_mul_h R D _ _ _ _ ht.spec,
        show (-predM R D) * predG R D = -(mkP1Mat R D .h (p1V R (aM R) * p1V R (ag R)) (0 * p1V R (ag R)) (p1V R (aMR R false) * p1V R (ag R))) by rw [neg_mul]; exact congrArg Neg.neg (mkP1Mat_e_mul_h R D _ _ _ _ hg.spec),
        sub_neg_eq_add]
      by_cases hl : l = .h
      · subst hl
        by_cases hjp : j = .p1x ∨ j = .p1y ∨ j = .p1r
        · have hnu_l : ∀ a, eV R a.base * (pVal R (predIota1 R D I * N.nu 1) a .e * p1V R (at_ R)) =
              pVal R (predIota1 R D I * N.nu 1) a .e * p1V R (at_ R) := fun a ↦ by
            rw [← mul_assoc, show eV R a.base * pVal R (predIota1 R D I * N.nu 1) a .e = pVal R (predIota1 R D I * N.nu 1) a .e from ((predIota1 R D I * N.nu 1).cut a .e).1]
          simp only [pVal_add, pVal_sub, hmk _ _ _ hjp, hmul_t]
          rcases hjp with rfl | rfl | rfl <;>
            simp only [hdfx 1, hdfy 1, hd_fr1, w1, t, zero_mul, mul_zero, sub_zero, zero_sub, add_zero,
              mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, mul_assoc, ht5, hg5,
              show eV R 1 * (pVal R (predIota1 R D I * N.nu 1) .p1x .e * p1V R (at_ R)) = _ from hnu_l .p1x,
              show eV R 1 * (pVal R (predIota1 R D I * N.nu 1) .p1y .e * p1V R (at_ R)) = _ from hnu_l .p1y,
              show eV R 0 * (pVal R (predIota1 R D I * N.nu 1) .p1r .e * p1V R (at_ R)) = _ from hnu_l .p1r,
              (hfx_s 1).left, (hfx_s 1).right, (hfy_s 1).left, (hfy_s 1).right] <;> abel
        · push Not at hjp
          rw [pVal_add, pVal_sub, hmk0 _ _ _ (Or.inl hjp), hmk0 _ _ _ (Or.inl hjp), hmk0 _ _ _ (Or.inl hjp),
            hmul_t, hrow0_mul _ _ _ _ (fun _ ↦ hrow1_i1 j _ hjp.1 hjp.2.1 hjp.2.2), zero_mul, sub_zero, add_zero]
      · rw [pVal_add, pVal_sub, hmk0 _ _ _ (Or.inr hl), hmk0 _ _ _ (Or.inr hl), hmk0 _ _ _ (Or.inr hl),
          pVal_predT_eq_zero R D _ j l hl, sub_zero, add_zero]
    · rw [show mkP1Mat R D .e (p1V R (w2 R)) (p1V R (w0 R)) (p1V R (sw2m R)) * predT R D =
            mkP1Mat R D .h (p1V R (w2 R) * t) (p1V R (w0 R) * t) (p1V R (sw2m R) * t) from mkP1Mat_e_mul_h R D _ _ _ _ ht.spec,
        show predPa1 R D * predG R D = mkP1Mat R D .h (p1V R (pa1 R) * p1V R (ag R)) (p1V R (pa0 R) * p1V R (ag R)) (-p1V R (spa1 R) * p1V R (ag R)) from mkP1Mat_e_mul_h R D _ _ _ _ hg.spec]
      by_cases hl : l = .h
      · subst hl
        by_cases hjp : j = .p1x ∨ j = .p1y ∨ j = .p1r
        · have hnu_l : ∀ a, eV R a.base * (pVal R (predIota1 R D I * N.nu 2) a .e * p1V R (at_ R)) =
              pVal R (predIota1 R D I * N.nu 2) a .e * p1V R (at_ R) := fun a ↦ by
            rw [← mul_assoc, show eV R a.base * pVal R (predIota1 R D I * N.nu 2) a .e = pVal R (predIota1 R D I * N.nu 2) a .e from ((predIota1 R D I * N.nu 2).cut a .e).1]
          simp only [pVal_sub, hmk _ _ _ hjp, hmul_t]
          rcases hjp with rfl | rfl | rfl <;>
            simp only [hdfx 2, hdfy 2, hd_fr2, w2, w0, t, zero_mul, sub_zero, zero_sub,
              mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, mul_assoc, ht5, hg5,
              show eV R 1 * (pVal R (predIota1 R D I * N.nu 2) .p1x .e * p1V R (at_ R)) = _ from hnu_l .p1x,
              show eV R 1 * (pVal R (predIota1 R D I * N.nu 2) .p1y .e * p1V R (at_ R)) = _ from hnu_l .p1y,
              show eV R 0 * (pVal R (predIota1 R D I * N.nu 2) .p1r .e * p1V R (at_ R)) = _ from hnu_l .p1r,
              (hfx_s 2).left, (hfx_s 2).right, (hfy_s 2).left, (hfy_s 2).right] <;> abel
        · push Not at hjp
          rw [pVal_sub, pVal_sub, hmk0 _ _ _ (Or.inl hjp), hmk0 _ _ _ (Or.inl hjp), hmk0 _ _ _ (Or.inl hjp),
            hmul_t, hrow0_mul _ _ _ _ (fun _ ↦ hrow1_i1 j _ hjp.1 hjp.2.1 hjp.2.2), zero_mul, sub_zero, sub_zero]
      · rw [pVal_sub, pVal_sub, hmk0 _ _ _ (Or.inr hl), hmk0 _ _ _ (Or.inr hl), hmk0 _ _ _ (Or.inr hl),
          pVal_predT_eq_zero R D _ j l hl, sub_zero, sub_zero]
  refine ⟨N.nu, N.nuR, N.rel3, N.rel3S, r6, r6S,
    N.nu_mem, N.nuR_mem, N.rel3_mem, N.rel3S_mem,
    fun k ↦ Submodule.add_mem _ (Submodule.add_mem _ (pSingle_mem_spec R (hfx_s k) (by change (-1 : ℤ) = -1 + 0 - 0; rfl))
      (pSingle_mem_spec R (hfy_s k) (by change (-1 : ℤ) = -1 + 0 - 0; rfl))) (pSingle_mem_spec R (hfr_s k) (by change (-2 : ℤ) = -1 + 0 - 1; rfl)),
    fun k ↦ by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by fin_cases k <;> simp) with rfl | rfl | rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · exact pSingle_mem_spec R hs2_s (by change (-2 : ℤ) = -2 + 0 - 0; rfl)
      · exact pSingle_mem_spec R hs3_s (by change (-2 : ℤ) = -2 + 0 - 0; rfl)
      · exact Submodule.zero_mem _,
    N.nu_cut, N.nuR_cut, N.rel3_cut, N.rel3S_cut,
    fun k ↦ mkP1_h_cut R D (fx k) (fy k) (fr k),
    fun k ↦ by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by fin_cases k <;> simp) with rfl | rfl | rfl | rfl | rfl
      · exact ⟨mul_zero _, zero_mul _⟩
      · exact ⟨mul_zero _, zero_mul _⟩
      · exact pSingle_p0_h_cut R D s2
      · exact pSingle_p0_h_cut R D s3
      · exact ⟨mul_zero _, zero_mul _⟩,
    N.d_nu, N.d_nuR0, N.d_nuR1, N.d_nuR2, N.d_nuR3,
    N.d_rel3_0, N.d_rel3_1, N.d_rel3S_0, N.d_rel3S_1, N.d_rel3S_2,
    hcheck_r6 0, by simpa only [neg_mul, sub_neg_eq_add] using hcheck_r6 1, hcheck_r6 2,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- `rel6S 0`
    have h0 : predIotaRY R D * predA R D 0 = 0 := by
      unfold predIotaRY predA; rw [pSingle_mul, if_neg (by decide)]
    rw [show r6S 0 = 0 from rfl, pD_zero, hyp_mul_r6 0, predSpa0, zero_mul, sub_zero, mul_sub, h0, zero_sub,
      show predIota00 R D I * -N.nuR 0 = -(predIota00 R D I * N.nuR 0) from mul_neg ..]
    rw [← show pSingle R (D := D) .p0 .h 0 = 0 from pSingle_zero R .p0 .h]
    refine pVal_eq_pSingle_p0_h R D VSpec.zero _ (fun j l hjl ↦ ?_) ?_
    · simp only [pVal_sub, pVal_add, pVal_neg, val_pSingle, neg_mul]
      rcases hjl with hj | hl
      · simp only [hj, false_and, ↓reduceIte, pVal_neg, hrow0_mul _ _ j l (fun _ ↦ hrow0_mul _ _ j _ (fun i ↦ hrow0_ry j i hj)),
          hrow0_mul _ _ j l (fun _ ↦ hrow0_mul _ _ j _ (fun i ↦ hrow0_00 j i hj)), neg_zero, add_zero, sub_zero]
      · simp only [hl, and_false, ↓reduceIte, pVal_neg, pVal_predT_eq_zero R D _ j l hl, neg_zero, add_zero, sub_zero]
    · simp only [pVal_sub, pVal_add, pVal_neg, val_pSingle, PredIdx.base, and_self, ↓reduceIte,
        (hfy_s 0).left, (hfy_s 0).right, hmul_t, hmul_nu, hmul_nuR]
      simp only [fy, Fin.val_zero, t, pRY, p00, nuV, nuRV, neg_mul, sub_mul]; with_reducible abel
  · -- `rel6S 1`
    have h0 : predIotaRY R D * predA R D 1 = 0 := by
      unfold predIotaRY predA; rw [pSingle_mul, if_neg (by decide)]
    rw [show r6S 1 = 0 from rfl, pD_zero, hyp_mul_r6 1, predIotaR0, predMR, zero_mul, zero_mul, zero_mul, add_zero, add_zero,
      mul_sub, h0, zero_sub,
      show predIota00 R D I * -N.nuR 1 = -(predIota00 R D I * N.nuR 1) from mul_neg ..,
      show predIota01 R D I * -N.nuR 0 = -(predIota01 R D I * N.nuR 0) from mul_neg ..]
    rw [← show pSingle R (D := D) .p0 .h 0 = 0 from pSingle_zero R .p0 .h]
    refine pVal_eq_pSingle_p0_h R D VSpec.zero _ (fun j l hjl ↦ ?_) ?_
    · simp only [pVal_sub, pVal_add, pVal_neg, val_pSingle, neg_mul]
      rcases hjl with hj | hl
      · simp only [hj, false_and, ↓reduceIte, pVal_neg, hrow0_mul _ _ j l (fun _ ↦ hrow0_mul _ _ j _ (fun i ↦ hrow0_ry j i hj)),
          hrow0_mul _ _ j l (fun _ ↦ hrow0_mul _ _ j _ (fun i ↦ hrow0_00 j i hj)),
          hrow0_mul _ _ j l (fun _ ↦ hrow0_mul _ _ j _ (fun i ↦ hrow0_01 j i hj)), neg_zero, add_zero, sub_zero]
      · simp only [hl, and_false, ↓reduceIte, pVal_neg, pVal_predT_eq_zero R D _ j l hl, neg_zero, add_zero, sub_zero]
    · simp only [pVal_sub, pVal_add, pVal_neg, val_pSingle, PredIdx.base, and_self, ↓reduceIte,
        (hfy_s 1).left, (hfy_s 1).right, hmul_t, hmul_nu, hmul_nuR]
      simp only [fy, Fin.val_one, t, pRY, p00, p01, nuV, nuRV, neg_mul, add_mul, sub_mul]; with_reducible abel
  · -- `rel6S 2`
    change pD R (pSingle R .p0 .h s2) = _
    rw [pD_pSingle_p0_h R D hs2_s]
    have hds2 : (vAlg R).d s2 =
        fx 1 - (D.inf.wSecond.h₁ + (∑ j, pRX j * nuV 1 j) - (∑ r, p01 r * nuRV 2 r) -
          ∑ r, p00 r * nuRV 3 r) * t - D.inf.m.h₁ * p1V R (ag R) := by
      dsimp only [s2, fx]
      have h10s : VSpec R 1 4 (-2) (iotaDiff00Row R D I U R6 10) := (iotaDiff00Row_spec R D I U R6 10).cast_deg (by change (-2 : ℤ) + 0 = -2; rfl)
      have hm : -(∑ p, eIota01 R D I p * G.g0 2 p) + d00 * U.lam3 - iotaDiff00Row R D I U R6 10 * U.dInf +
          d01 * p1V R (avR R 2) - d01X * p1V R (av R 1) - d01Y * p1V R (av R 2) ∈ (vAlg R).grading (-2) :=
        (((((vspec_sum_nu R (d := -2) fun p ↦ ((eIota01_spec R D I p).mul (G.g0_spec 2 p)).cast_deg (by ring)).neg.add
          (((iotaDiff00_spec R D I U R6).mul U.lam3_spec).cast_deg (by decide))).sub
          ((h10s.mul U.dInf_spec).cast_deg (by ring))).add
          (((iotaDiff01_spec R D I U R6).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 2) rfl))).cast_deg (by decide))).sub
          (((iotaDiff01X_spec R D I U R6).mul (VSpec.ofC0 (c0_av R 1))).cast_deg (by ring))).sub
          (((iotaDiff01Y_spec R D I U R6).mul (VSpec.ofC0 (c0_av R 2))).cast_deg (by ring)) |>.mem
      rw [vd_add, R6.r6_1.dh₁, vd_mul_rcl R hm ht.closed, vd_sub, vd_sub, vd_add, vd_sub, vd_add, vd_neg,
        hd_pair_g0_01 2, vd_mul_m1 R (iotaDiff00_spec R D I U R6).mem, iotaDiff00_d, U.d_lam3,
        vd_mul_rcl R h10s.mem U.d_dInf, iotaDiff00Row_10_d,
        vd_mul_m1 R (iotaDiff01_spec R D I U R6).mem, iotaDiff01_d, p1V_d, dp_pA,
        vd_mul_rcl R (iotaDiff01X_spec R D I U R6).mem (VClosed0.ofC0 (c0_av R 1)).closed, iotaDiff01X_d,
        vd_mul_rcl R (iotaDiff01Y_spec R D I U R6).mem (VClosed0.ofC0 (c0_av R 2)).closed, iotaDiff01Y_d]
      simp only [t, d1, d00, d01, d01X, d01Y, d0, d0X, d0Y, p01, p00, pRX, pRY, nuV, nuRV,
        rel6Inf1_B1, hv1Inf_h1, sum_predRm1Idx, eIota01, cmpF0, cmpG0, cmpKron, p1LabelBoundary,
        G.g1_two, cmpK1, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add, p1V_add, p1V_sub, p1V_neg, p1V_mul,
        add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_mul, mul_assoc]
      with_reducible abel
    have hrx1 : predIotaRX R D * predA R D 1 = pSingle R .p0 .e (-D.inf.wSecond.h₁) := by
      unfold predIotaRX predA; simp only [add_mul, pSingle_mul, reduceCtorEq, PredIdx.r1a.injEq,
        Fin.reduceEq, ↓reduceIte, add_zero, zero_add, PredIdx.base, D.inf.wSecond.h₁_spec.neg.right, pSingle_zero]
    rw [hds2, hxp_mul_r6 1, predIotaR0, zero_mul, zero_mul, sub_zero, mul_sub, hrx1,
      show (pSingle R (D := D) .p0 .e (-D.inf.wSecond.h₁) - predIotaRX R D * N.nu 1) * predT R D =
        pSingle R .p0 .e (-D.inf.wSecond.h₁) * predT R D - predIotaRX R D * N.nu 1 * predT R D from sub_mul _ _ _,
      predMR,
      show pSingle R (D := D) .p0 .e (-D.inf.wSecond.h₁) * predT R D = pSingle R .p0 .h (-D.inf.wSecond.h₁ * t) from pSingle_p0_e_mul_h R D _ _ ht.spec,
      show pSingle R (D := D) .p0 .e (D.inf.m.h₁) * predG R D = pSingle R .p0 .h (D.inf.m.h₁ * p1V R (ag R)) from pSingle_p0_e_mul_h R D _ _ hg.spec,
      show predIota01 R D I * -N.nuR 2 = -(predIota01 R D I * N.nuR 2) from mul_neg ..,
      show predIota00 R D I * -N.nuR 3 = -(predIota00 R D I * N.nuR 3) from mul_neg ..]
    refine pVal_eq_pSingle_p0_h R D (hds2 ▸ ⟨by have h := congrArg (vAlg R).d hs2_s.left; rwa [vd_mul0_cl R (eV_mem R 1) (eV_d R 1)] at h, by have h := congrArg (vAlg R).d hs2_s.right; rwa [vd_mul_rcl R hs2_s.mem (eV_d R 5)] at h, (vAlg R).d_mem (-2) s2 hs2_s.mem⟩) _ (fun j l hjl ↦ ?_) ?_
    · simp only [pVal_sub, pVal_add, pVal_neg, val_pSingle, neg_mul]
      rcases hjl with hj | hl
      · simp only [hj, false_and, ↓reduceIte, pVal_neg, hrow0_mul _ _ j l (fun _ ↦ hrow0_mul _ _ j _ (fun i ↦ hrow0_rx j i hj)),
          hrow0_mul _ _ j l (fun _ ↦ hrow0_mul _ _ j _ (fun i ↦ hrow0_00 j i hj)),
          hrow0_mul _ _ j l (fun _ ↦ hrow0_mul _ _ j _ (fun i ↦ hrow0_01 j i hj)), neg_zero, add_zero, sub_zero]
      · simp only [hl, and_false, ↓reduceIte, pVal_neg, pVal_predT_eq_zero R D _ j l hl, neg_zero, add_zero, sub_zero]
    · simp only [pVal_sub, pVal_add, pVal_neg, val_pSingle, PredIdx.base, and_self, ↓reduceIte,
        (hfx_s 1).left, (hfx_s 1).right, hmul_t, hmul_nu, hmul_nuR]
      simp only [t, neg_mul, mul_neg, mul_assoc,
        show p1V R (at_ R) * eV R 5 = p1V R (at_ R) from ht.spec.right,
        show p1V R (ag R) * eV R 5 = p1V R (ag R) from hg.spec.right,
        show eV R 1 * (D.inf.wSecond.h₁ * p1V R (at_ R)) = D.inf.wSecond.h₁ * p1V R (at_ R) by rw [← mul_assoc, D.inf.wSecond.h₁_spec.left],
        show eV R 1 * (D.inf.m.h₁ * p1V R (ag R)) = D.inf.m.h₁ * p1V R (ag R) by rw [← mul_assoc, D.inf.m.h₁_spec.left],
        pRX, pRY, p00, p01, nuV, nuRV, add_mul, sub_mul]; with_reducible abel
  · -- `rel6S 3`
    change pD R (pSingle R .p0 .h s3) = _
    rw [pD_pSingle_p0_h R D hs3_s]
    have hds3 : (vAlg R).d s3 =
        fx 2 - (D.inf.wFirst.h₁ + (∑ j, pRX j * nuV 2 j) - ∑ r, p01 r * nuRV 3 r) * t +
        D.inf.p0.h₁ * p1V R (ag R) := by
      dsimp only [s3, fx]
      have h10s : VSpec R 1 4 (-2) (iotaDiff1Row R D I 10) := (iotaDiff1Row_spec R D I 10).cast_deg (by change (-2 : ℤ) + 0 = -2; rfl)
      rw [vd_add, R6.r6_2.dh₁,
        vd_mul_rcl R (((iotaDiff1_spec R D I).mul U.lam3_spec).sub ((h10s.mul U.dInf_spec).cast_deg (by ring))).mem ht.closed,
        vd_sub, vd_mul_m1 R (iotaDiff1_spec R D I).mem, iotaDiff1_d, U.d_lam3,
        vd_mul_rcl R h10s.mem U.d_dInf, h10_1_d]
      simp only [t, d1, p01, p00, pRX, pRY, nuV, nuRV, rel6Inf2_B1, G.g1_two, cmpK1, add_mul, sub_mul, mul_add, mul_sub,
        p1V_add, p1V_sub, p1V_neg, p1V_mul, neg_mul, mul_neg, Finset.sum_neg_distrib,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]; with_reducible abel
    have hrx2 : predIotaRX R D * predA R D 2 = pSingle R .p0 .e (-D.inf.wFirst.h₁) := by
      unfold predIotaRX predA; simp only [add_mul, pSingle_mul, reduceCtorEq, PredIdx.r1a.injEq,
        Fin.reduceEq, ↓reduceIte, add_zero, zero_add, PredIdx.base, D.inf.wFirst.h₁_spec.neg.right, pSingle_zero]
    rw [hds3, hxp_mul_r6 2, mul_sub, hrx2,
      show (pSingle R (D := D) .p0 .e (-D.inf.wFirst.h₁) - predIotaRX R D * N.nu 2) * predT R D =
        pSingle R .p0 .e (-D.inf.wFirst.h₁) * predT R D - predIotaRX R D * N.nu 2 * predT R D from sub_mul _ _ _,
      predSpa2,
      show pSingle R (D := D) .p0 .e (-D.inf.wFirst.h₁) * predT R D = pSingle R .p0 .h (-D.inf.wFirst.h₁ * t) from pSingle_p0_e_mul_h R D _ _ ht.spec,
      show pSingle R (D := D) .p0 .e (D.inf.p0.h₁) * predG R D = pSingle R .p0 .h (D.inf.p0.h₁ * p1V R (ag R)) from pSingle_p0_e_mul_h R D _ _ hg.spec,
      show predIota01 R D I * -N.nuR 3 = -(predIota01 R D I * N.nuR 3) from mul_neg ..]
    refine pVal_eq_pSingle_p0_h R D (hds3 ▸ ⟨by have h := congrArg (vAlg R).d hs3_s.left; rwa [vd_mul0_cl R (eV_mem R 1) (eV_d R 1)] at h, by have h := congrArg (vAlg R).d hs3_s.right; rwa [vd_mul_rcl R hs3_s.mem (eV_d R 5)] at h, (vAlg R).d_mem (-2) s3 hs3_s.mem⟩) _ (fun j l hjl ↦ ?_) ?_
    · simp only [pVal_sub, pVal_add, pVal_neg, val_pSingle, neg_mul]
      rcases hjl with hj | hl
      · simp only [hj, false_and, ↓reduceIte, pVal_neg, hrow0_mul _ _ j l (fun _ ↦ hrow0_mul _ _ j _ (fun i ↦ hrow0_rx j i hj)),
          hrow0_mul _ _ j l (fun _ ↦ hrow0_mul _ _ j _ (fun i ↦ hrow0_01 j i hj)), neg_zero, add_zero, sub_zero]
      · simp only [hl, and_false, ↓reduceIte, pVal_neg, pVal_predT_eq_zero R D _ j l hl, neg_zero, add_zero, sub_zero]
    · simp only [pVal_sub, pVal_add, pVal_neg, val_pSingle, PredIdx.base, and_self, ↓reduceIte,
        (hfx_s 2).left, (hfx_s 2).right, hmul_t, hmul_nu, hmul_nuR]
      simp only [t, neg_mul, mul_neg, mul_assoc,
        show p1V R (at_ R) * eV R 5 = p1V R (at_ R) from ht.spec.right,
        show p1V R (ag R) * eV R 5 = p1V R (ag R) from hg.spec.right,
        show eV R 1 * (D.inf.wFirst.h₁ * p1V R (at_ R)) = D.inf.wFirst.h₁ * p1V R (at_ R) by rw [← mul_assoc, D.inf.wFirst.h₁_spec.left],
        show eV R 1 * (D.inf.p0.h₁ * p1V R (ag R)) = D.inf.p0.h₁ * p1V R (ag R) by rw [← mul_assoc, D.inf.p0.h₁_spec.left],
        pRX, pRY, p00, p01, nuV, nuRV, add_mul, sub_mul]; with_reducible abel
  · -- `rel6S 4`
    have h0x : predIotaRX R D * predA R D 0 = 0 := by
      unfold predIotaRX predA; simp only [add_mul, pSingle_mul, reduceCtorEq, PredIdx.r1a.injEq,
        Fin.reduceEq, ↓reduceIte, add_zero, zero_add, pSingle_zero]
    have h2y : predIotaRY R D * predA R D 2 = 0 := by
      unfold predIotaRY predA; rw [pSingle_mul, if_neg (by decide)]
    rw [show r6S 4 = 0 from rfl, pD_zero, hxp_mul_r6 0, hyp_mul_r6 2, predIotaR0, predSpa1,
      zero_mul, zero_mul, zero_mul, sub_zero, sub_zero, mul_sub, mul_sub, h0x, h2y, zero_sub, zero_sub,
      show predIota01 R D I * -N.nuR 1 = -(predIota01 R D I * N.nuR 1) from mul_neg ..,
      show predIota00 R D I * -N.nuR 2 = -(predIota00 R D I * N.nuR 2) from mul_neg ..]
    rw [← show pSingle R (D := D) .p0 .h 0 = 0 from pSingle_zero R .p0 .h]
    refine pVal_eq_pSingle_p0_h R D VSpec.zero _ (fun j l hjl ↦ ?_) ?_
    · simp only [pVal_sub, pVal_add, pVal_neg, val_pSingle, neg_mul]
      rcases hjl with hj | hl
      · simp only [hj, false_and, ↓reduceIte, pVal_neg, hrow0_mul _ _ j l (fun _ ↦ hrow0_mul _ _ j _ (fun i ↦ hrow0_rx j i hj)),
          hrow0_mul _ _ j l (fun _ ↦ hrow0_mul _ _ j _ (fun i ↦ hrow0_ry j i hj)),
          hrow0_mul _ _ j l (fun _ ↦ hrow0_mul _ _ j _ (fun i ↦ hrow0_00 j i hj)),
          hrow0_mul _ _ j l (fun _ ↦ hrow0_mul _ _ j _ (fun i ↦ hrow0_01 j i hj)), neg_zero, add_zero, sub_zero]
      · simp only [hl, and_false, ↓reduceIte, pVal_neg, pVal_predT_eq_zero R D _ j l hl, neg_zero, add_zero, sub_zero]
    · simp only [pVal_sub, pVal_add, pVal_neg, val_pSingle, PredIdx.base, and_self, ↓reduceIte,
        (hfx_s 0).left, (hfx_s 0).right, (hfy_s 2).left, (hfy_s 2).right, hmul_t, hmul_nu, hmul_nuR]
      simp only [fy, Fin.val_two, t, pRX, pRY, p00, p01, nuV, nuRV, neg_mul, add_mul, sub_mul]; with_reducible abel

/-- Existence of `PredNuFullData R D H I` given compatible `U : PredNuInfData R` and `R6`. -/
theorem exists_predNuFull (R6 : PredRel6Data R D I U) : Nonempty (PredNuFullData R D H I) := by
  obtain ⟨N⟩ := exists_predNuRel3 R D H
  obtain ⟨G⟩ := exists_predGamma R D H N U
  exact ⟨mkPredNuFull R D H I U R6 N G⟩

/-- Existence of a complete compatible `(D, H, R4, I, Nu)` predecessor package over `vAlg R`. -/
theorem exists_predFullWithNu (R : Type) [CommRing R] :
    Nonempty (Σ' D : PredData R,
      Σ' H : PredHData R D, PredRel4Data R D ×
        Σ' I : PredIotaData R D, PredNuFullData R D H I) := by
  obtain ⟨⟨D, H, R4, I, U, R6⟩⟩ := exists_predAllData R
  obtain ⟨NF⟩ := exists_predNuFull R D H I U R6
  exact ⟨⟨D, H, R4, I, NF⟩⟩

end Build

end IntegralARC.ProjectiveLine
