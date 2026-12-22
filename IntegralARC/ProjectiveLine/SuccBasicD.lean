/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccModel

/-! # Differential verification for the basic successor arrows (Construction 3.7)

Verifies the `d(arrow) = boundary` identities in `TwistEnd.dga (p1SuccData R withPin)` for
`kron`, `t`, `g`, `eta`, `a`, `b`, `c`, `q`, `qR`, `vz`, `vzR`, `mn`, `mnR`, `rel2`, and `rel2S`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

section Helpers

variable (R : Type) [CommRing R] {withPin : Bool}

/-- Shorthand for the differential in `SMat R`. -/
abbrev sD (M : SMat (withPin := withPin) R) : SMat (withPin := withPin) R :=
  TwistEnd.dLin (p1SuccData R withPin) M

/-- Left-delta sum `∑ j, E_{j, b}(δ_{j, a} * x)` evaluated directly. -/
lemma sum_sSingle_deltaL (a b : SuccIdx) (x : pathAlgebra R (P1V withPin)) :
    ∑ j : SuccIdx, sSingle R j b (p1SuccDelta R withPin j a * x) =
      match a with
      | .p0r => sSingle R .p0x b (yP R * x) + sSingle R .p0y b (-xP R * x)
      | .r0q => (∑ k : Fin 2, sSingle R (.r0a k) b (at_ R * aq0 R k.succ * x)) +
                (∑ k : Fin 2, sSingle R (.r0b k) b (at_ R * aq1 R k.castSucc * x)) +
                (∑ k : Fin 3, sSingle R (.r0c k) b (-(at_ R * aV R k.succ) * x))
      | .r1q => (∑ k : Fin 3, sSingle R (.r1a k) b (at_ R * aq0 R k * yQ R * x)) +
                (∑ k : Fin 3, sSingle R (.r1b k) b (at_ R * aq1 R k * xQ R * x)) +
                (∑ k : Fin 4, sSingle R (.r1c k) b (-(at_ R * aV R k * yQ R) * x))
      | .q1x => sSingle R .q1r b (yQ R * x)
      | .q1y => sSingle R .q1r b (-xQ R * x)
      | _ => 0 := by
  have hsum : ∀ f : SuccIdx → SMat (withPin := withPin) R, ∑ j : SuccIdx, f j =
      f .p0x + f .p0y + f .p0r + f .p1 +
      f (.r0a 0) + f (.r0a 1) + f (.r0b 0) + f (.r0b 1) +
        f (.r0c 0) + f (.r0c 1) + f (.r0c 2) + f .r0q +
      f (.r1a 0) + f (.r1a 1) + f (.r1a 2) + f (.r1b 0) + f (.r1b 1) + f (.r1b 2) +
        f (.r1c 0) + f (.r1c 1) + f (.r1c 2) + f (.r1c 3) + f .r1q +
      f .e + f .h + f .q0 + f .q1r + f .q1x + f .q1y := fun f ↦ by
    change (SuccIdx.all.toFinset).sum f = _
    rw [List.sum_toFinset _ SuccIdx.nodup_all]
    simp only [SuccIdx.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      add_assoc]
  rw [hsum]
  cases a <;>
    simp only [p1SuccDelta, zero_mul, sSingle_zero, add_zero, zero_add, Fin.sum_univ_two,
      Fin.sum_univ_three, Fin.sum_univ_four, add_assoc] <;> rfl

/-- Right-delta sum `∑ l, E_{a, l}(x * δ_{b, l})` evaluated directly. -/
lemma sum_sSingle_deltaR (a b : SuccIdx) (x : pathAlgebra R (P1V withPin)) :
    ∑ l : SuccIdx, sSingle R a l (x * p1SuccDelta R withPin b l) =
      match b with
      | .p0x => sSingle R a .p0r (x * yP R)
      | .p0y => sSingle R a .p0r (x * -xP R)
      | .r0a k => sSingle R a .r0q (x * (at_ R * aq0 R k.succ))
      | .r0b k => sSingle R a .r0q (x * (at_ R * aq1 R k.castSucc))
      | .r0c k => sSingle R a .r0q (x * -(at_ R * aV R k.succ))
      | .r1a k => sSingle R a .r1q (x * (at_ R * aq0 R k * yQ R))
      | .r1b k => sSingle R a .r1q (x * (at_ R * aq1 R k * xQ R))
      | .r1c k => sSingle R a .r1q (x * -(at_ R * aV R k * yQ R))
      | .q1r => sSingle R a .q1x (x * yQ R) + sSingle R a .q1y (x * -xQ R)
      | _ => 0 := by
  have hsum : ∀ f : SuccIdx → SMat (withPin := withPin) R, ∑ j : SuccIdx, f j =
      f .p0x + f .p0y + f .p0r + f .p1 +
      f (.r0a 0) + f (.r0a 1) + f (.r0b 0) + f (.r0b 1) +
        f (.r0c 0) + f (.r0c 1) + f (.r0c 2) + f .r0q +
      f (.r1a 0) + f (.r1a 1) + f (.r1a 2) + f (.r1b 0) + f (.r1b 1) + f (.r1b 2) +
        f (.r1c 0) + f (.r1c 1) + f (.r1c 2) + f (.r1c 3) + f .r1q +
      f .e + f .h + f .q0 + f .q1r + f .q1x + f .q1y := fun f ↦ by
    change (SuccIdx.all.toFinset).sum f = _
    rw [List.sum_toFinset _ SuccIdx.nodup_all]
    simp only [SuccIdx.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      add_assoc]
  rw [hsum]
  cases b <;>
    simp only [p1SuccDelta, mul_zero, sSingle_zero, add_zero, zero_add] <;> rfl

lemma sD_add (M N : SMat (withPin := withPin) R) : sD R (M + N) = sD R M + sD R N :=
  map_add (TwistEnd.dLin (p1SuccData R withPin)) M N

lemma eP1_mul_left {va vb : P1V withPin} {q : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R va vb q x) (v : Fin 8) (hv : va = P1V.of withPin v := by rfl) :
    eP1 R v * x = x := by subst hv; exact hx.left

lemma mul_eP1_right {va vb : P1V withPin} {q : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R va vb q x) (v : Fin 8) (hv : vb = P1V.of withPin v := by rfl) :
    x * eP1 R v = x := by subst hv; exact hx.right

lemma neg_one_smul_sMat (M : SMat (withPin := withPin) R) : (-1 : ℤ) • M = -M := neg_one_zsmul M

lemma hs_eP1 (v : Fin 8) :
    HasSpec (withPin := withPin) R (P1V.of withPin v) (P1V.of withPin v) 0 (eP1 R v) :=
  ⟨eP1_idem R v, eP1_idem R v, eP1_mem R v⟩

lemma sD_sSingle {a b : SuccIdx} {va vb : P1V withPin} {q : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R va vb q x)
    (hva : va = P1V.of withPin a.base := by rfl)
    (hvb : vb = P1V.of withPin b.base := by rfl) :
    sD R (sSingle R a b x) =
      (∑ j : SuccIdx, sSingle R j b (p1SuccDelta R withPin j a * x))
      + (a.deg.negOnePow : ℤ) • sSingle R a b (dP1 R x)
      - ((q - b.deg + a.deg).negOnePow : ℤ) • (∑ l : SuccIdx, sSingle R a l (x * p1SuccDelta R withPin b l)) := by
  subst hva hvb; exact dLin_sSingle R hx

lemma sMul_sSingle {a b c d : SuccIdx} {va vb : P1V withPin} {dx : ℤ}
    {x y : pathAlgebra R (P1V withPin)} (hx : HasSpec R va vb dx x)
    (hva : va = P1V.of withPin a.base := by rfl)
    (hvb : vb = P1V.of withPin b.base := by rfl) :
    sSingle R a b x * sSingle R c d y = if b = c then sSingle R a d (x * y) else 0 := by
  subst hva hvb; exact sSingle_mul_spec R hx

lemma sIdem_d (k : Fin 8) : sD R (sIdem (withPin := withPin) R k) = 0 := by
  refine sVal_ext R fun j l ↦ ?_
  have hd_eq : sVal R (sD R (sIdem R k)) j l =
      ∑ i, p1SuccDelta R withPin j i * sVal R (sIdem R k) i l +
        (j.deg.negOnePow : ℤ) • dP1 R (sVal R (sIdem R k) j l) -
        ((0 : ℤ).negOnePow : ℤ) • ∑ i, sVal R (sIdem R k) j i * p1SuccDelta R withPin i l :=
    TwistEnd.val_dLin_homog _ (sIdem_mem R k) j l
  rw [hd_eq]
  have hd : dP1 R (sVal R (sIdem (withPin := withPin) R k) j l) = 0 := by
    rw [val_sIdem]
    split_ifs
    · exact eP1_d R j.base
    · exact map_zero _
  have h1 : ∑ i, p1SuccDelta R withPin j i * sVal R (sIdem R k) i l =
      if l.vert = k then p1SuccDelta R withPin j l else 0 := by
    rw [Finset.sum_eq_single l (fun i _ hi ↦ by rw [val_sIdem, ite_eq_right (fun ⟨h, _⟩ ↦ hi h), mul_zero]) (by simp),
      val_sIdem]
    by_cases hv : l.vert = k
    · rw [ite_eq_left ⟨rfl, hv⟩, ite_eq_left hv, (p1SuccDelta_spec R withPin j l).right]
    · rw [ite_eq_right (fun ⟨_, h⟩ ↦ hv h), ite_eq_right hv, mul_zero]
  have h2 : ∑ i, sVal R (sIdem R k) j i * p1SuccDelta R withPin i l =
      if j.vert = k then p1SuccDelta R withPin j l else 0 := by
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [val_sIdem, ite_eq_right (fun ⟨h, _⟩ ↦ hi h.symm), zero_mul]) (by simp),
      val_sIdem]
    by_cases hv : j.vert = k
    · rw [ite_eq_left ⟨rfl, hv⟩, ite_eq_left hv, (p1SuccDelta_spec R withPin j l).left]
    · rw [ite_eq_right (fun ⟨_, h⟩ ↦ hv h), ite_eq_right hv, zero_mul]
  rw [hd, smul_zero, add_zero, h1, h2, Int.negOnePow_zero, Units.val_one, one_smul]
  by_cases hδ : p1SuccDelta R withPin j l = 0
  · rw [hδ, ite_self, ite_self, sub_self]; rfl
  · have hv : j.vert = l.vert := by
      unfold p1SuccDelta at hδ; split at hδ <;> first | exact (hδ rfl).elim | rfl
    rw [hv, sub_self]; rfl

end Helpers

/-! ## Section 2: Differential proofs for `kron`, `t`, `g`, `a`, `b`, `c`, `q`, `vz`, `mn`, `rel2` -/

section BasicDiffs

variable (R : Type) [CommRing R] {withPin : Bool}

lemma sD_succXP : sD R (succXP (withPin := withPin) R) = 0 := by
  rw [succXP, sD_sSingle R (hs_eP1 R 0), sum_sSingle_deltaL, sum_sSingle_deltaR, eP1_d]
  simp [sSingle_zero]

lemma sD_succYP : sD R (succYP (withPin := withPin) R) = 0 := by
  rw [succYP, sD_sSingle R (hs_eP1 R 0), sum_sSingle_deltaL, sum_sSingle_deltaR, eP1_d]
  simp [sSingle_zero]

lemma sD_succXQ : sD R (succXQ (withPin := withPin) R) = 0 := by
  rw [succXQ, sD_sSingle R (hs_eP1 R 7), sum_sSingle_deltaL, sum_sSingle_deltaR, eP1_d]
  simp [sSingle_zero]

lemma sD_succYQ : sD R (succYQ (withPin := withPin) R) = 0 := by
  rw [succYQ, sD_sSingle R (hs_eP1 R 7), sum_sSingle_deltaL, sum_sSingle_deltaR, eP1_d]
  simp [sSingle_zero]

lemma sD_succT : sD R (succT (withPin := withPin) R) = 0 := by
  rw [succT, sD_sSingle R (c0_t R).spec, sum_sSingle_deltaL, sum_sSingle_deltaR, (c0_t R).closed]
  simp [sSingle_zero]

lemma sD_succG : sD R (succG (withPin := withPin) R) = 0 := by
  rw [succG, sD_sSingle R (c0_g R).spec, sum_sSingle_deltaL, sum_sSingle_deltaR, (c0_g R).closed]
  simp [sSingle_zero]

lemma sD_succA (k : Fin 3) : sD R (succA (withPin := withPin) R k) = 0 := by
  rw [succA, sD_sSingle R (hs_eP1 R 4), sum_sSingle_deltaL, sum_sSingle_deltaR, eP1_d]
  simp [sSingle_zero]

lemma sD_succB (k : Fin 3) : sD R (succB (withPin := withPin) R k) = 0 := by
  rw [succB, sD_sSingle R (hs_eP1 R 4), sum_sSingle_deltaL, sum_sSingle_deltaR, eP1_d]
  simp [sSingle_zero]

lemma sD_succC (k : Fin 4) : sD R (succC (withPin := withPin) R k) = 0 := by
  rw [succC, sD_sSingle R (hs_eP1 R 4), sum_sSingle_deltaL, sum_sSingle_deltaR, eP1_d]
  simp [sSingle_zero]

lemma sD_succXR : sD R (succXR (withPin := withPin) R) = 0 := by
  unfold succXR
  simp only [map_add, map_sum,
    sD_sSingle R (a := .r0a _) (b := .r1a _) (hs_eP1 R 4),
    sD_sSingle R (a := .r0b _) (b := .r1b _) (hs_eP1 R 4),
    sD_sSingle R (a := .r0c _) (b := .r1c _) (hs_eP1 R 4),
    sD_sSingle R (a := .r0q) (b := .r1q) (c0_xQ R).spec,
    sD_sSingle R (a := .r0a _) (b := .r1q) ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 _) rfl)),
    sD_sSingle R (a := .r0c _) (b := .r1q) ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 _) rfl)).neg,
    sum_sSingle_deltaL, sum_sSingle_deltaR, eP1_d, (c0_xQ R).closed, sSingle_zero]
  simp only [SuccIdx.deg, sub_zero, add_zero, zero_sub, Int.negOnePow_zero, Int.negOnePow_neg,
    Int.negOnePow_one, Units.val_one, Units.val_neg, one_smul, neg_smul, smul_zero, sub_self,
    zero_add, sub_zero, map_neg, neg_mul, mul_neg, neg_neg, sSingle_neg, neg_one_smul_sMat,
    Fin.sum_univ_two, Fin.sum_univ_three, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    Fin.castSucc_one, Fin.succ_one_eq_two, Fin.reduceCastSucc, Fin.reduceSucc]
  simp only [dP1_mul_deg0 R (c0_t R).spec (c0_t R).closed, dP1_pA, p1LabelBoundary,
    mul_sub, sSingle_sub, sSingle_add, ← mul_assoc, eP1_mul_left R (c0_t R).spec 4, aV, aq0, aq1]
  abel

lemma sD_succYR : sD R (succYR (withPin := withPin) R) = 0 := by
  unfold succYR
  simp only [map_add, map_sum,
    sD_sSingle R (a := .r0a _) (b := .r1a _) (hs_eP1 R 4),
    sD_sSingle R (a := .r0b _) (b := .r1b _) (hs_eP1 R 4),
    sD_sSingle R (a := .r0c _) (b := .r1c _) (hs_eP1 R 4),
    sD_sSingle R (a := .r0q) (b := .r1q) (c0_yQ R).spec,
    sD_sSingle R (a := .r0b _) (b := .r1q) ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 _) rfl)).neg,
    sum_sSingle_deltaL, sum_sSingle_deltaR, eP1_d, (c0_yQ R).closed, sSingle_zero]
  simp only [SuccIdx.deg, sub_zero, add_zero, zero_sub, Int.negOnePow_zero, Int.negOnePow_neg,
    Int.negOnePow_one, Units.val_one, Units.val_neg, one_smul, neg_smul, smul_zero, sub_self,
    zero_add, sub_zero, map_neg, neg_mul, mul_neg, neg_neg, sSingle_neg, neg_one_smul_sMat,
    Fin.sum_univ_two, Fin.sum_univ_three, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    Fin.castSucc_one, Fin.succ_one_eq_two, Fin.reduceCastSucc, Fin.reduceSucc]
  simp only [dP1_mul_deg0 R (c0_t R).spec (c0_t R).closed, dP1_pA, p1LabelBoundary,
    mul_sub, sSingle_sub, sSingle_add, ← mul_assoc, eP1_mul_left R (c0_t R).spec 4, aV, aq0, aq1]
  abel

lemma sD_succQ0 (k : Fin 3) : sD R (succQ0 (withPin := withPin) R k) = 0 := by
  rw [succQ0, sD_sSingle R ((c0_aq0 R k).mul (c0_yQ R)).spec, sum_sSingle_deltaL, sum_sSingle_deltaR,
    ((c0_aq0 R k).mul (c0_yQ R)).closed]
  simp [sSingle_zero]

lemma sD_succQ1 (k : Fin 3) : sD R (succQ1 (withPin := withPin) R k) = 0 := by
  rw [succQ1, sD_sSingle R ((c0_aq1 R k).mul (c0_xQ R)).spec, sum_sSingle_deltaL, sum_sSingle_deltaR,
    ((c0_aq1 R k).mul (c0_xQ R)).closed]
  simp [sSingle_zero]

lemma sD_succV (k : Fin 4) : sD R (succV (withPin := withPin) R k) = 0 := by
  rw [succV, sD_sSingle R ((c0_aV R k).mul (c0_yQ R)).spec, sum_sSingle_deltaL, sum_sSingle_deltaR,
    ((c0_aV R k).mul (c0_yQ R)).closed]
  simp [sSingle_zero]

lemma sD_succZ (k : Fin 4) : sD R (succZ (withPin := withPin) R k) = 0 := by
  rw [succZ, sD_sSingle R ((c0_aZ R k).mul (c0_xQ R)).spec, sum_sSingle_deltaL, sum_sSingle_deltaR,
    ((c0_aZ R k).mul (c0_xQ R)).closed]
  simp [sSingle_zero]

lemma sD_succQ0R (k : Fin 2) :
    sD R (succQ0R (withPin := withPin) R k) = succQ0 R k.castSucc * succYQ R - succQ0 R k.succ * succXQ R := by
  fin_cases k <;> (
    dsimp only [succQ0R, succQ0, succYQ, succXQ, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Fin.castSucc_one, Fin.succ_one_eq_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceCastSucc, Fin.reduceSucc]
    rw [sD_add, sD_sSingle R (c0_aq0 R _).spec.neg, sD_sSingle R (HasSpec.ofLabel R (.qR 0 _) rfl),
      sMul_sSingle R ((c0_aq0 R _).mul (c0_yQ R)).spec, sMul_sSingle R ((c0_aq0 R _).mul (c0_yQ R)).spec,
      sum_sSingle_deltaL, sum_sSingle_deltaR, sum_sSingle_deltaL, sum_sSingle_deltaR]
    simp only [map_neg, (c0_aq0 R _).closed, neg_zero, dP1_pA, p1LabelBoundary, sSingle_zero,
      SuccIdx.deg, ↓reduceIte, mul_eP1_right R ((c0_aq0 R _).mul (c0_yQ R)).spec 7,
      zero_sub, add_zero, sub_zero, Int.negOnePow_zero, Int.negOnePow_neg, Int.negOnePow_one,
      Units.val_one, Units.val_neg, one_smul, neg_smul, neg_one_smul_sMat, smul_zero, zero_add,
      sub_neg_eq_add, neg_mul, mul_neg, neg_neg, sSingle_neg, sSingle_sub]
    abel)

lemma sD_succQ1R (k : Fin 2) :
    sD R (succQ1R (withPin := withPin) R k) = succQ1 R k.castSucc * succYQ R - succQ1 R k.succ * succXQ R := by
  fin_cases k <;> (
    dsimp only [succQ1R, succQ1, succYQ, succXQ, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Fin.castSucc_one, Fin.succ_one_eq_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceCastSucc, Fin.reduceSucc]
    rw [sD_add, sD_sSingle R (c0_aq1 R _).spec.neg, sD_sSingle R (HasSpec.ofLabel R (.qR 1 _) rfl),
      sMul_sSingle R ((c0_aq1 R _).mul (c0_xQ R)).spec, sMul_sSingle R ((c0_aq1 R _).mul (c0_xQ R)).spec,
      sum_sSingle_deltaL, sum_sSingle_deltaR, sum_sSingle_deltaL, sum_sSingle_deltaR]
    simp only [map_neg, (c0_aq1 R _).closed, neg_zero, dP1_pA, p1LabelBoundary, sSingle_zero,
      SuccIdx.deg, ↓reduceIte, mul_eP1_right R ((c0_aq1 R _).mul (c0_xQ R)).spec 7,
      zero_sub, add_zero, sub_zero, Int.negOnePow_zero, Int.negOnePow_neg, Int.negOnePow_one,
      Units.val_one, Units.val_neg, one_smul, neg_smul, neg_one_smul_sMat, smul_zero, zero_add,
      sub_neg_eq_add, neg_mul, mul_neg, neg_neg, sSingle_neg, sSingle_sub]
    abel)

lemma sD_succVR (k : Fin 3) :
    sD R (succVR (withPin := withPin) R k) = succV R k.castSucc * succYQ R - succV R k.succ * succXQ R := by
  fin_cases k <;> (
    dsimp only [succVR, succV, succYQ, succXQ, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Fin.castSucc_one, Fin.succ_one_eq_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceCastSucc, Fin.reduceSucc]
    rw [sD_add, sD_sSingle R (c0_aV R _).spec.neg, sD_sSingle R (HasSpec.ofLabel R (.vzR 0 _) rfl),
      sMul_sSingle R ((c0_aV R _).mul (c0_yQ R)).spec, sMul_sSingle R ((c0_aV R _).mul (c0_yQ R)).spec,
      sum_sSingle_deltaL, sum_sSingle_deltaR, sum_sSingle_deltaL, sum_sSingle_deltaR]
    simp only [map_neg, (c0_aV R _).closed, neg_zero, dP1_pA, p1LabelBoundary, sSingle_zero,
      SuccIdx.deg, ↓reduceIte, mul_eP1_right R ((c0_aV R _).mul (c0_yQ R)).spec 7,
      zero_sub, add_zero, sub_zero, Int.negOnePow_zero, Int.negOnePow_neg, Int.negOnePow_one,
      Units.val_one, Units.val_neg, one_smul, neg_smul, neg_one_smul_sMat, smul_zero, zero_add,
      sub_neg_eq_add, neg_mul, mul_neg, neg_neg, sSingle_neg, sSingle_sub]
    abel)

lemma sD_succZR (k : Fin 3) :
    sD R (succZR (withPin := withPin) R k) = succZ R k.castSucc * succYQ R - succZ R k.succ * succXQ R := by
  fin_cases k <;> (
    dsimp only [succZR, succZ, succYQ, succXQ, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Fin.castSucc_one, Fin.succ_one_eq_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceCastSucc, Fin.reduceSucc]
    rw [sD_add, sD_sSingle R (c0_aZ R _).spec.neg, sD_sSingle R (HasSpec.ofLabel R (.vzR 1 _) rfl),
      sMul_sSingle R ((c0_aZ R _).mul (c0_xQ R)).spec, sMul_sSingle R ((c0_aZ R _).mul (c0_xQ R)).spec,
      sum_sSingle_deltaL, sum_sSingle_deltaR, sum_sSingle_deltaL, sum_sSingle_deltaR]
    simp only [map_neg, (c0_aZ R _).closed, neg_zero, dP1_pA, p1LabelBoundary, sSingle_zero,
      SuccIdx.deg, ↓reduceIte, mul_eP1_right R ((c0_aZ R _).mul (c0_xQ R)).spec 7,
      zero_sub, add_zero, sub_zero, Int.negOnePow_zero, Int.negOnePow_neg, Int.negOnePow_one,
      Units.val_one, Units.val_neg, one_smul, neg_smul, neg_one_smul_sMat, smul_zero, zero_add,
      sub_neg_eq_add, neg_mul, mul_neg, neg_neg, sSingle_neg, sSingle_sub]
    abel)

lemma sD_succM : sD R (succM (withPin := withPin) R) = 0 := by
  rw [succM, sD_sSingle R ((c0_xP R).mul (c0_aM R)).spec, sum_sSingle_deltaL, sum_sSingle_deltaR,
    ((c0_xP R).mul (c0_aM R)).closed]
  simp [sSingle_zero]

lemma sD_succN : sD R (succN (withPin := withPin) R) = 0 := by
  rw [succN, sD_sSingle R ((c0_yP R).mul (c0_aN R)).spec, sum_sSingle_deltaL, sum_sSingle_deltaR,
    ((c0_yP R).mul (c0_aN R)).closed]
  simp [sSingle_zero]

lemma sD_succMR_false : sD R (succMR (withPin := withPin) R false) = succYP R * succM R := by
  unfold succMR succYP succM
  rw [sD_add, sD_sSingle R (HasSpec.ofLabel R (.mnR 0 false) rfl),
    sD_sSingle R (c0_aM R).spec.neg, sMul_sSingle R (hs_eP1 R 0),
    sum_sSingle_deltaL, sum_sSingle_deltaR, sum_sSingle_deltaL, sum_sSingle_deltaR]
  simp only [dP1_pA, map_neg, (c0_aM R).closed, neg_zero,
    sSingle_zero, SuccIdx.deg, ↓reduceIte, p1LabelBoundary, eP1_mul_left R ((c0_xP R).mul (c0_aM R)).spec 0,
    mul_neg, neg_mul, neg_neg, sSingle_neg, neg_one_smul_sMat, Int.negOnePow_zero, Int.negOnePow_neg,
    Int.negOnePow_one, Units.val_one, Units.val_neg, one_smul, neg_smul, smul_zero, zero_add,
    add_zero, sub_zero, zero_sub]
  change sSingle R .p0x .e (yP R * aM R) + (-sSingle R .p0x .e (yP R * aM R) + sSingle R .p0y .e (xP R * aM R)) = _
  abel

lemma sD_succMR_true : sD R (succMR (withPin := withPin) R true) = succXP R * succM R := by
  unfold succMR succXP succM
  rw [sD_sSingle R (HasSpec.ofLabel R (.mnR 0 true) rfl), sSingle_mul_spec R (hs_eP1 R 0)]
  simp only [sum_sSingle_deltaL, sum_sSingle_deltaR, dP1_pA, sSingle_zero, SuccIdx.deg, ↓reduceIte,
    p1LabelBoundary, eP1_mul_left R ((c0_xP R).mul (c0_aM R)).spec 0, Int.negOnePow_zero, Units.val_one,
    one_smul, smul_zero, zero_add, sub_zero]

lemma sD_succNR_false : sD R (succNR (withPin := withPin) R false) = succYP R * succN R := by
  unfold succNR succYP succN
  rw [sD_sSingle R (HasSpec.ofLabel R (.mnR 1 false) rfl), sSingle_mul_spec R (hs_eP1 R 0)]
  simp only [sum_sSingle_deltaL, sum_sSingle_deltaR, dP1_pA, sSingle_zero, SuccIdx.deg, ↓reduceIte,
    p1LabelBoundary, eP1_mul_left R ((c0_yP R).mul (c0_aN R)).spec 0, Int.negOnePow_zero, Units.val_one,
    one_smul, smul_zero, zero_add, sub_zero]

lemma sD_succNR_true : sD R (succNR (withPin := withPin) R true) = succXP R * succN R := by
  unfold succNR succXP succN
  rw [sD_add, sD_sSingle R (HasSpec.ofLabel R (.mnR 1 true) rfl),
    sD_sSingle R (c0_aN R).spec, sSingle_mul_spec R (hs_eP1 R 0)]
  simp only [sum_sSingle_deltaL, sum_sSingle_deltaR, dP1_pA, (c0_aN R).closed,
    sSingle_zero, SuccIdx.deg, ↓reduceIte, p1LabelBoundary, eP1_mul_left R ((c0_yP R).mul (c0_aN R)).spec 0,
    neg_mul, sSingle_neg, Int.negOnePow_zero, Int.negOnePow_neg, Int.negOnePow_one,
    Units.val_one, Units.val_neg, one_smul, neg_smul, smul_zero, zero_add, add_zero, sub_zero, zero_sub]
  abel

lemma sD_succRel2 :
    sD R (succRel2 (withPin := withPin) R) =
      (∑ k : Fin 3, succA R k * succT R * succQ0 R k) +
      (∑ k : Fin 3, succB R k * succT R * succQ1 R k) -
      (∑ k : Fin 4, succC R k * succT R * succV R k) := by
  unfold succRel2 succA succB succC succT succQ0 succQ1 succV
  rw [sD_sSingle R (hs_eP1 R 7)]
  simp only [sum_sSingle_deltaL, sum_sSingle_deltaR, eP1_d, sSingle_zero, smul_zero, add_zero,
    sub_zero, sMul_sSingle R (a := .r1a _) (b := .e) (hs_eP1 R 4),
    sMul_sSingle R (a := .r1b _) (b := .e) (hs_eP1 R 4),
    sMul_sSingle R (a := .r1c _) (b := .e) (hs_eP1 R 4),
    eP1_mul_left R (c0_t R).spec 4,
    sMul_sSingle R (a := .r1a _) (b := .h) (c0_t R).spec,
    sMul_sSingle R (a := .r1b _) (b := .h) (c0_t R).spec,
    sMul_sSingle R (a := .r1c _) (b := .h) (c0_t R).spec,
    ↓reduceIte, mul_assoc, mul_eP1_right R (c0_yQ R).spec 7, mul_eP1_right R (c0_xQ R).spec 7,
    neg_mul, sSingle_neg, Finset.sum_neg_distrib, sub_eq_add_neg, neg_zero, add_zero]

end BasicDiffs

end IntegralARC.ProjectiveLine
