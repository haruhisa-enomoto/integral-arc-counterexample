/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccBasicD

/-! # Pin arrow, idempotents, `rel2S`, memberships, and `h₁', h₀'` for `p1SuccData`

Completes the `ν`-free successor arrow setup for Construction 3.7:
1. Pin arrow `succEta` (`withPin = true`), its grading membership, and `sD_succEta`.
2. Idempotent orthogonality and partition of unity for `sIdem`.
3. `sD_succRel2S` and the 13 zero-syzygy equations for `succA`, `succB`, `succC` (`a'R = b'R = c'R = 0`).
4. Grading memberships for all basic successor arrows in `TwistEnd.gr (p1SuccData R withPin) m`.
5. Explicit `succH1` (deg `0`, `2 ⟶ 1`) and `succH0` (deg `-1`, `3 ⟶ 0`), their memberships,
   and their differential equations `sD_succH1 = 0`, `sD_succH0 = yP' h₁' xR' - xP' h₁' yR'`.
6. Composite identities for `p₀', p₁'`, their syzygies `sp₀', sp₁'`, and vanishing of `rel1', rel1'S`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

section Helpers

variable (R : Type) [CommRing R] {withPin : Bool}

lemma sSingle_mem_spec {a b : SuccIdx} {va vb : P1V withPin} {q m : ℤ}
    {x : pathAlgebra R (P1V withPin)} (hx : HasSpec R va vb q x)
    (hm : q = m + b.deg - a.deg := by rfl) :
    sSingle R a b x ∈ TwistEnd.gr (p1SuccData R withPin) m :=
  sSingle_mem R (hm ▸ hx.deg)

lemma dP1_mul_degNeg1 {j k : P1V withPin} {x y : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R j k (-1) x) :
    dP1 R (x * y) = dP1 R x * y - x * dP1 R y := by
  rw [dP1_mul R hx.deg, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul,
    sub_eq_add_neg]

lemma c0_pa1 : Closed0 (withPin := withPin) R 1 4 (pa1 R) :=
  ((c0_h1 R).mul (c0_xR R)).mul (c0_aa R 1)

lemma c0_pb0 : Closed0 (withPin := withPin) R 1 4 (pb0 R) :=
  ((c0_h1 R).mul (c0_xR R)).mul (c0_ab R 0)

lemma hs_spa1 : HasSpec (withPin := withPin) R 0 4 (-1) (spa1 R) :=
  ((HasSpec.ofLabel R .h0 rfl).mul (c0_aa R 1).spec).neg.add
    (((c0_xP R).mul (c0_h1 R)).spec.mul (HasSpec.ofLabel R (.abvR 0 1) rfl))

lemma hs_spa2 : HasSpec (withPin := withPin) R 0 4 (-1) (spa2 R) :=
  (((HasSpec.ofLabel R .h0 rfl).mul (c0_aa R 2).spec).neg.add
    (((c0_xP R).mul (c0_h1 R)).spec.mul (HasSpec.ofLabel R (.abvR 0 2) rfl))).add
    (((c0_yP R).mul (c0_h1 R)).spec.mul (HasSpec.ofLabel R (.abvR 0 3) rfl))

lemma hs_spb0 : HasSpec (withPin := withPin) R 0 4 (-1) (spb0 R) :=
  ((HasSpec.ofLabel R .h0 rfl).mul (c0_ab R 0).spec).add
    (((c0_xP R).mul (c0_h1 R)).spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl))

lemma hs_spb1 : HasSpec (withPin := withPin) R 0 4 (-1) (spb1 R) :=
  ((HasSpec.ofLabel R .h0 rfl).mul (c0_ab R 1).spec).neg.add
    (((c0_xP R).mul (c0_h1 R)).spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl))

lemma dP1_spa1 : dP1 (withPin := withPin) R (spa1 R) = xP R * pa0 R - yP R * pa1 R := by
  unfold spa1 pa0 pa1
  rw [map_add, map_neg,
    dP1_mul_right_closed R (HasSpec.ofLabel R .h0 rfl) (c0_aa R 1).closed,
    dP1_mul_deg0 R ((c0_xP R).mul (c0_h1 R)).spec ((c0_xP R).mul (c0_h1 R)).closed,
    dP1_pA, dP1_pA]
  simp only [p1LabelBoundary, mul_sub, sub_mul, mul_assoc]; abel

lemma dP1_spa2 : dP1 (withPin := withPin) R (spa2 R) = xP R * pa1 R := by
  unfold spa2 pa1
  rw [map_add, map_add, map_neg,
    dP1_mul_right_closed R (HasSpec.ofLabel R .h0 rfl) (c0_aa R 2).closed,
    dP1_mul_deg0 R ((c0_xP R).mul (c0_h1 R)).spec ((c0_xP R).mul (c0_h1 R)).closed,
    dP1_mul_deg0 R ((c0_yP R).mul (c0_h1 R)).spec ((c0_yP R).mul (c0_h1 R)).closed,
    dP1_pA, dP1_pA, dP1_pA]
  simp only [p1LabelBoundary, mul_sub, sub_mul, mul_assoc]; abel

lemma dP1_spb0 : dP1 (withPin := withPin) R (spb0 R) = yP R * pb0 R := by
  unfold spb0 pb0
  rw [map_add,
    dP1_mul_right_closed R (HasSpec.ofLabel R .h0 rfl) (c0_ab R 0).closed,
    dP1_mul_deg0 R ((c0_xP R).mul (c0_h1 R)).spec ((c0_xP R).mul (c0_h1 R)).closed,
    dP1_pA, dP1_pA]
  simp only [p1LabelBoundary, sub_mul, mul_assoc]; abel

lemma dP1_spb1 : dP1 (withPin := withPin) R (spb1 R) = xP R * pb0 R - yP R * pb1 R := by
  unfold spb1 pb0 pb1
  rw [map_add, map_neg,
    dP1_mul_right_closed R (HasSpec.ofLabel R .h0 rfl) (c0_ab R 1).closed,
    dP1_mul_deg0 R ((c0_xP R).mul (c0_h1 R)).spec ((c0_xP R).mul (c0_h1 R)).closed,
    dP1_pA, dP1_pA]
  simp only [p1LabelBoundary, mul_sub, sub_mul, mul_assoc]; abel

end Helpers

/-! ## Section 1: Pin arrow `succEta` (`withPin = true`) -/

section PinArrow

/-- The pin arrow `η : 5 ⟶ 4` in `P1V true`. -/
def mkEta : P1V.of true 5 ⟶ P1V.of true 4 := ⟨.eta, Or.inl rfl, rfl, rfl⟩

/-- Path-algebra generator for the pin arrow `η : 5 ⟶ 4` (deg `-1`, `withPin = true`). -/
def aEta (R : Type) [CommRing R] : pathAlgebra R (P1V true) :=
  ofArrow (k := R) (Q := P1V true) mkEta

lemma hs_aEta (R : Type) [CommRing R] :
    HasSpec (withPin := true) R (P1V.of true 4) (P1V.of true 5) (-1) (aEta R) where
  left := vertexIdempotent_mul_ofArrow_self (k := R) mkEta
  right := ofArrow_mul_vertexIdempotent_self (k := R) mkEta
  deg := ofArrow_mem_gradeBy (k := R) (p1DiagDeg (withPin := true)) mkEta

lemma dP1_aEta (R : Type) [CommRing R] : dP1 (withPin := true) R (aEta R) = ag R - at_ R :=
  liftDerivation_ofArrow R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
    (p1DiagBoundary_right (withPin := true) R) mkEta

/-- Successor pin arrow `η' : H' → E'` (`5 ⟶ 4`, deg `-1`). -/
def succEta (R : Type) [CommRing R] : SMat (withPin := true) R :=
  sSingle R .e .h (aEta R)

lemma succEta_mem (R : Type) [CommRing R] :
    succEta R ∈ TwistEnd.gr (p1SuccData R true) (-1) :=
  sSingle_mem_spec R (hs_aEta R)

lemma sD_succEta (R : Type) [CommRing R] : sD R (succEta R) = succG R - succT R := by
  rw [succEta, succG, succT, sD_sSingle R (hs_aEta R), sum_sSingle_deltaL, sum_sSingle_deltaR,
    dP1_aEta, sSingle_sub]
  simp [SuccIdx.deg]

end PinArrow

/-! ## Section 2: Idempotent relations for `sIdem` -/

section Idempotents

variable (R : Type) [CommRing R] {withPin : Bool}

lemma sIdem_mul_self (k : Fin 8) :
    sIdem (withPin := withPin) R k * sIdem R k = sIdem R k := by
  refine sVal_ext R fun j i ↦ ?_
  rw [sVal_mul,
    Finset.sum_eq_single j (fun l _ hl ↦ by
      rw [val_sIdem, ite_eq_right (fun ⟨h, _⟩ ↦ hl h.symm), zero_mul]) (by simp),
    val_sIdem, val_sIdem]
  by_cases hj : j.vert = k
  · rw [ite_eq_left ⟨rfl, hj⟩]
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left ⟨rfl, hj⟩, eP1_idem]
    · rw [ite_eq_right (fun ⟨h, _⟩ ↦ hji h), mul_zero]
  · rw [ite_eq_right (fun ⟨_, h⟩ ↦ hj h), zero_mul, ite_eq_right (fun ⟨_, h⟩ ↦ hj h)]

lemma sIdem_mul_of_ne {k₁ k₂ : Fin 8} (h : k₁ ≠ k₂) :
    sIdem (withPin := withPin) R k₁ * sIdem R k₂ = 0 := by
  refine sVal_ext R fun j i ↦ ?_
  rw [sVal_mul,
    Finset.sum_eq_single j (fun l _ hl ↦ by
      rw [val_sIdem, ite_eq_right (fun ⟨h', _⟩ ↦ hl h'.symm), zero_mul]) (by simp),
    val_sIdem, val_sIdem]
  by_cases hj : j.vert = k₁
  · have hj2 : j.vert ≠ k₂ := fun h2 ↦ h (hj.symm.trans h2)
    rw [ite_eq_left ⟨rfl, hj⟩, ite_eq_right (fun ⟨_, h2⟩ ↦ hj2 h2), mul_zero]; rfl
  · rw [ite_eq_right (fun ⟨_, h1⟩ ↦ hj h1), zero_mul]; rfl

lemma sum_sIdem : ∑ k : Fin 8, sIdem (withPin := withPin) R k = 1 := by
  refine sVal_ext R fun j i ↦ ?_
  rw [sVal_sum,
    Finset.sum_eq_single j.vert (fun k _ hk ↦ by
      rw [val_sIdem, ite_eq_right (fun ⟨_, h⟩ ↦ hk h.symm)]) (by simp),
    val_sIdem]
  change (if j = i ∧ j.vert = j.vert then eP1 R j.base else 0) =
    Matrix.diagonal (fun l : SuccIdx ↦ eP1 (withPin := withPin) R l.base) j i
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

end Idempotents

/-! ## Section 3: Zero-syzygy equations and `sD_succRel2S` -/

section Rel2S

variable (R : Type) [CommRing R] {withPin : Bool}

/-- Universal 3-term telescoping homotopy in `SMat`, mirroring `tele3`. -/
def succTele3 (φ : Fin 3 → SMat (withPin := withPin) R) (φR : Fin 4 → SMat (withPin := withPin) R)
    (s : SMat (withPin := withPin) R)
    (ψ : Fin 3 → SMat (withPin := withPin) R) (ψR : Fin 2 → SMat (withPin := withPin) R) :
    SMat (withPin := withPin) R :=
  φR 0 * s * ψ 0 * succXQ R - φR 3 * s * ψ 2 * succYQ R -
    (φR 1 * s * ψ 1 * succXQ R + succXR R * φ 0 * s * ψR 0) -
    (φR 2 * s * ψ 2 * succXQ R + succXR R * φ 1 * s * ψR 1)

/-- Universal 4-term telescoping homotopy in `SMat`, mirroring `tele4`. -/
def succTele4 (φ : Fin 4 → SMat (withPin := withPin) R) (φR : Fin 5 → SMat (withPin := withPin) R)
    (s : SMat (withPin := withPin) R)
    (ψ : Fin 4 → SMat (withPin := withPin) R) (ψR : Fin 3 → SMat (withPin := withPin) R) :
    SMat (withPin := withPin) R :=
  φR 0 * s * ψ 0 * succXQ R - φR 4 * s * ψ 3 * succYQ R -
    (φR 1 * s * ψ 1 * succXQ R + succXR R * φ 0 * s * ψR 0) -
    (φR 2 * s * ψ 2 * succXQ R + succXR R * φ 1 * s * ψR 1) -
    (φR 3 * s * ψ 3 * succXQ R + succXR R * φ 2 * s * ψR 2)

lemma succXR_mul_succA_castSucc (k : Fin 2) :
    succXR (withPin := withPin) R * succA R k.castSucc = sSingle R (.r0a k) .e (eP1 R 4) := by
  fin_cases k <;> (
    unfold succXR succA
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.reduceCastSucc, SuccIdx.r1a.injEq, Fin.isValue, Fin.reduceEq,
      add_zero, zero_add, eP1_idem])

lemma succYR_mul_succA_succ (k : Fin 2) :
    succYR (withPin := withPin) R * succA R k.succ = sSingle R (.r0a k) .e (eP1 R 4) := by
  fin_cases k <;> (
    unfold succYR succA
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceSucc, SuccIdx.r1a.injEq, Fin.isValue, Fin.reduceEq, add_zero, zero_add, eP1_idem])

lemma succXR_mul_succB_castSucc (k : Fin 2) :
    succXR (withPin := withPin) R * succB R k.castSucc = sSingle R (.r0b k) .e (eP1 R 4) := by
  fin_cases k <;> (
    unfold succXR succB
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte,
      Fin.castSucc_zero, Fin.castSucc_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceCastSucc, SuccIdx.r1b.injEq, Fin.isValue, Fin.reduceEq, add_zero, zero_add, eP1_idem])

lemma succYR_mul_succB_succ (k : Fin 2) :
    succYR (withPin := withPin) R * succB R k.succ = sSingle R (.r0b k) .e (eP1 R 4) := by
  fin_cases k <;> (
    unfold succYR succB
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceSucc, SuccIdx.r1b.injEq, Fin.isValue, Fin.reduceEq, add_zero, zero_add, eP1_idem])

lemma succXR_mul_succC_castSucc (k : Fin 3) :
    succXR (withPin := withPin) R * succC R k.castSucc = sSingle R (.r0c k) .e (eP1 R 4) := by
  fin_cases k <;> (
    unfold succXR succC
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceCastSucc, SuccIdx.r1c.injEq,
      Fin.isValue, Fin.reduceEq, add_zero, zero_add, eP1_idem])

lemma succYR_mul_succC_succ (k : Fin 3) :
    succYR (withPin := withPin) R * succC R k.succ = sSingle R (.r0c k) .e (eP1 R 4) := by
  fin_cases k <;> (
    unfold succYR succC
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceSucc, SuccIdx.r1c.injEq,
      Fin.isValue, Fin.reduceEq, add_zero, zero_add, eP1_idem])

lemma succYR_mul_succA_zero : succYR (withPin := withPin) R * succA R 0 = 0 := by
  unfold succYR succA
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte,
    Fin.reduceSucc, SuccIdx.r1a.injEq, Fin.isValue, Fin.reduceEq, add_zero, zero_add]

lemma succXR_succA_sub_succYR_succA (k : Fin 2) :
    succXR (withPin := withPin) R * succA R k.castSucc - succYR R * succA R k.succ = 0 := by
  rw [succXR_mul_succA_castSucc, succYR_mul_succA_succ, sub_self]

lemma succXR_mul_succA_two : succXR (withPin := withPin) R * succA R 2 = 0 := by
  unfold succXR succA
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte,
    Fin.reduceCastSucc, SuccIdx.r1a.injEq, Fin.isValue, Fin.reduceEq, add_zero, zero_add]

lemma succYR_mul_succB_zero : succYR (withPin := withPin) R * succB R 0 = 0 := by
  unfold succYR succB
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte,
    Fin.reduceSucc, SuccIdx.r1b.injEq, Fin.isValue, Fin.reduceEq, add_zero, zero_add]

lemma succXR_succB_sub_succYR_succB (k : Fin 2) :
    succXR (withPin := withPin) R * succB R k.castSucc - succYR R * succB R k.succ = 0 := by
  rw [succXR_mul_succB_castSucc, succYR_mul_succB_succ, sub_self]

lemma succXR_mul_succB_two : succXR (withPin := withPin) R * succB R 2 = 0 := by
  unfold succXR succB
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte,
    Fin.reduceCastSucc, SuccIdx.r1b.injEq, Fin.isValue, Fin.reduceEq, add_zero, zero_add]

lemma succYR_mul_succC_zero : succYR (withPin := withPin) R * succC R 0 = 0 := by
  unfold succYR succC
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte,
    Fin.reduceSucc, SuccIdx.r1c.injEq, Fin.isValue, Fin.reduceEq, add_zero, zero_add]

lemma succXR_succC_sub_succYR_succC (k : Fin 3) :
    succXR (withPin := withPin) R * succC R k.castSucc - succYR R * succC R k.succ = 0 := by
  rw [succXR_mul_succC_castSucc, succYR_mul_succC_succ, sub_self]

lemma succXR_mul_succC_three : succXR (withPin := withPin) R * succC R 3 = 0 := by
  unfold succXR succC
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte,
    Fin.reduceCastSucc, SuccIdx.r1c.injEq, Fin.isValue, Fin.reduceEq, add_zero, zero_add]

lemma sD_succRel2S :
    sD R (succRel2S (withPin := withPin) R) =
      succYR R * succRel2 R * succXQ R - succXR R * succRel2 R * succYQ R -
        (succTele3 R (succA R) (fun _ ↦ 0) (succT R) (succQ0 R) (succQ0R R) +
         succTele3 R (succB R) (fun _ ↦ 0) (succT R) (succQ1 R) (succQ1R R) -
         succTele4 R (succC R) (fun _ ↦ 0) (succT R) (succV R) (succVR R)) := by
  have hL : sD R (succRel2S (withPin := withPin) R) =
      (∑ k : Fin 2, sSingle R (.r0a k) .q1r (-(at_ R * aq0 R k.succ))) +
      (∑ k : Fin 2, sSingle R (.r0b k) .q1r (-(at_ R * aq1 R k.castSucc))) +
      (∑ k : Fin 3, sSingle R (.r0c k) .q1r (at_ R * aV R k.succ)) +
      sSingle R .r0q .q1x (yQ R) - sSingle R .r0q .q1y (xQ R) := by
    rw [succRel2S, sD_sSingle R (hs_eP1 R 6).neg, sum_sSingle_deltaL, sum_sSingle_deltaR,
      map_neg, eP1_d, neg_zero, sSingle_zero]
    have hpow : (((0 : ℤ) - 1 + -1).negOnePow : ℤ) = 1 := by decide
    simp only [SuccIdx.deg, hpow, one_smul, smul_zero, add_zero, mul_neg, neg_mul, neg_neg,
      mul_eP1_right R ((c0_t R).mul (c0_aq0 R _)).spec 6,
      mul_eP1_right R ((c0_t R).mul (c0_aq1 R _)).spec 6,
      mul_eP1_right R ((c0_t R).mul (c0_aV R _)).spec 6,
      eP1_mul_left R (c0_yQ R).spec 6, eP1_mul_left R (c0_xQ R).spec 6,
      sSingle_neg]
    abel
  have hYR : succYR (withPin := withPin) R * succRel2 R * succXQ R =
      sSingle R .r0q .q1x (yQ R) +
      sSingle R (.r0b 0) .q1x (-(at_ R * aq1R R 0)) +
      sSingle R (.r0b 1) .q1x (-(at_ R * aq1R R 1)) := by
    unfold succYR succRel2 succXQ
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte,
      eP1_idem, mul_eP1_right R (c0_yQ R).spec 7,
      mul_eP1_right R ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 _) rfl)).neg 7,
      add_zero, zero_add, add_assoc]
  have hXR : succXR (withPin := withPin) R * succRel2 R * succYQ R =
      sSingle R .r0q .q1y (xQ R) +
      sSingle R (.r0a 0) .q1y (at_ R * aq0R R 0) +
      sSingle R (.r0a 1) .q1y (at_ R * aq0R R 1) +
      sSingle R (.r0c 0) .q1y (-(at_ R * aVR R 0)) +
      sSingle R (.r0c 1) .q1y (-(at_ R * aVR R 1)) +
      sSingle R (.r0c 2) .q1y (-(at_ R * aVR R 2)) := by
    unfold succXR succRel2 succYQ
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte,
      eP1_idem, mul_eP1_right R (c0_xQ R).spec 7,
      mul_eP1_right R ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 _) rfl)) 7,
      mul_eP1_right R ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 _) rfl)).neg 7,
      add_zero, zero_add, add_assoc]
  have hA : ∀ k : Fin 2, succXR (withPin := withPin) R * succA R k.castSucc * succT R * succQ0R R k =
      sSingle R (.r0a k) .q1r (-(at_ R * aq0 R k.succ)) + sSingle R (.r0a k) .q1y (at_ R * aq0R R k) := by
    intro k
    rw [succXR_mul_succA_castSucc, succT, succQ0R, sMul_sSingle R (hs_eP1 R 4),
      ite_eq_left rfl, eP1_mul_left R (c0_t R).spec 4, mul_add,
      sMul_sSingle R (a := .r0a k) (b := .h) (c0_t R).spec,
      sMul_sSingle R (a := .r0a k) (b := .h) (c0_t R).spec]
    simp only [↓reduceIte, mul_neg]
  have hB : ∀ k : Fin 2, succXR (withPin := withPin) R * succB R k.castSucc * succT R * succQ1R R k =
      sSingle R (.r0b k) .q1r (-(at_ R * aq1 R k.castSucc)) + sSingle R (.r0b k) .q1x (at_ R * aq1R R k) := by
    intro k
    rw [succXR_mul_succB_castSucc, succT, succQ1R, sMul_sSingle R (hs_eP1 R 4),
      ite_eq_left rfl, eP1_mul_left R (c0_t R).spec 4, mul_add,
      sMul_sSingle R (a := .r0b k) (b := .h) (c0_t R).spec,
      sMul_sSingle R (a := .r0b k) (b := .h) (c0_t R).spec]
    simp only [↓reduceIte, mul_neg]
  have hC : ∀ k : Fin 3, succXR (withPin := withPin) R * succC R k.castSucc * succT R * succVR R k =
      sSingle R (.r0c k) .q1r (-(at_ R * aV R k.succ)) + sSingle R (.r0c k) .q1y (at_ R * aVR R k) := by
    intro k
    rw [succXR_mul_succC_castSucc, succT, succVR, sMul_sSingle R (hs_eP1 R 4),
      ite_eq_left rfl, eP1_mul_left R (c0_t R).spec 4, mul_add,
      sMul_sSingle R (a := .r0c k) (b := .h) (c0_t R).spec,
      sMul_sSingle R (a := .r0c k) (b := .h) (c0_t R).spec]
    simp only [↓reduceIte, mul_neg]
  rw [hL, hYR, hXR, succTele3, succTele3, succTele4]
  simp only [zero_mul, sub_zero, zero_add,
    show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
    show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
    show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl,
    show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl,
    show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl,
    hA, hB, hC, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, sSingle_neg]
  abel

end Rel2S

/-! ## Section 4: Degree memberships for basic successor arrows -/

section Memberships

variable (R : Type) [CommRing R] {withPin : Bool}

lemma succXP_mem : succXP (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) 0 :=
  sSingle_mem_spec R (hs_eP1 R 0)

lemma succYP_mem : succYP (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) 0 :=
  sSingle_mem_spec R (hs_eP1 R 0)

lemma succXQ_mem : succXQ (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) 0 :=
  sSingle_mem_spec R (hs_eP1 R 7)

lemma succYQ_mem : succYQ (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) 0 :=
  sSingle_mem_spec R (hs_eP1 R 7)

lemma succXR_mem : succXR (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) 0 := by
  unfold succXR
  refine add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
  · exact sum_mem fun _ _ ↦ sSingle_mem_spec R (hs_eP1 R 4)
  · exact sum_mem fun _ _ ↦ sSingle_mem_spec R (hs_eP1 R 4)
  · exact sum_mem fun _ _ ↦ sSingle_mem_spec R (hs_eP1 R 4)
  · exact sSingle_mem_spec R (c0_xQ R).spec
  · exact sum_mem fun k _ ↦
      sSingle_mem_spec R ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 k) rfl))
  · exact sum_mem fun k _ ↦
      sSingle_mem_spec R ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 k) rfl)).neg

lemma succYR_mem : succYR (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) 0 := by
  unfold succYR
  refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_
  · exact sum_mem fun _ _ ↦ sSingle_mem_spec R (hs_eP1 R 4)
  · exact sum_mem fun _ _ ↦ sSingle_mem_spec R (hs_eP1 R 4)
  · exact sum_mem fun _ _ ↦ sSingle_mem_spec R (hs_eP1 R 4)
  · exact sSingle_mem_spec R (c0_yQ R).spec
  · exact sum_mem fun k _ ↦
      sSingle_mem_spec R ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 k) rfl)).neg

lemma succT_mem : succT (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) 0 :=
  sSingle_mem_spec R (c0_t R).spec

lemma succG_mem : succG (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) 0 :=
  sSingle_mem_spec R (c0_g R).spec

lemma succA_mem (k : Fin 3) : succA (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) 0 :=
  sSingle_mem_spec R (hs_eP1 R 4)

lemma succB_mem (k : Fin 3) : succB (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) 0 :=
  sSingle_mem_spec R (hs_eP1 R 4)

lemma succC_mem (k : Fin 4) : succC (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) 0 :=
  sSingle_mem_spec R (hs_eP1 R 4)

lemma succQ0_mem (k : Fin 3) : succQ0 (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) 0 :=
  sSingle_mem_spec R ((c0_aq0 R k).mul (c0_yQ R)).spec

lemma succQ0R_mem (k : Fin 2) : succQ0R (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) (-1) :=
  add_mem (sSingle_mem_spec R (c0_aq0 R k.succ).spec.neg)
    (sSingle_mem_spec R (HasSpec.ofLabel R (.qR 0 k) rfl))

lemma succQ1_mem (k : Fin 3) : succQ1 (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) 0 :=
  sSingle_mem_spec R ((c0_aq1 R k).mul (c0_xQ R)).spec

lemma succQ1R_mem (k : Fin 2) : succQ1R (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) (-1) :=
  add_mem (sSingle_mem_spec R (c0_aq1 R k.castSucc).spec.neg)
    (sSingle_mem_spec R (HasSpec.ofLabel R (.qR 1 k) rfl))

lemma succV_mem (k : Fin 4) : succV (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) 0 :=
  sSingle_mem_spec R ((c0_aV R k).mul (c0_yQ R)).spec

lemma succVR_mem (k : Fin 3) : succVR (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) (-1) :=
  add_mem (sSingle_mem_spec R (c0_aV R k.succ).spec.neg)
    (sSingle_mem_spec R (HasSpec.ofLabel R (.vzR 0 k) rfl))

lemma succZ_mem (k : Fin 4) : succZ (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) 0 :=
  sSingle_mem_spec R ((c0_aZ R k).mul (c0_xQ R)).spec

lemma succZR_mem (k : Fin 3) : succZR (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) (-1) :=
  add_mem (sSingle_mem_spec R (c0_aZ R k.castSucc).spec.neg)
    (sSingle_mem_spec R (HasSpec.ofLabel R (.vzR 1 k) rfl))

lemma succM_mem : succM (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) 0 :=
  sSingle_mem_spec R ((c0_xP R).mul (c0_aM R)).spec

lemma succMR_mem (isX : Bool) : succMR (withPin := withPin) R isX ∈ TwistEnd.gr (p1SuccData R withPin) (-1) := by
  cases isX
  · exact add_mem (sSingle_mem_spec R (HasSpec.ofLabel R (.mnR 0 false) rfl))
      (sSingle_mem_spec R (c0_aM R).spec.neg)
  · exact sSingle_mem_spec R (HasSpec.ofLabel R (.mnR 0 true) rfl)

lemma succN_mem : succN (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) 0 :=
  sSingle_mem_spec R ((c0_yP R).mul (c0_aN R)).spec

lemma succNR_mem (isX : Bool) : succNR (withPin := withPin) R isX ∈ TwistEnd.gr (p1SuccData R withPin) (-1) := by
  cases isX
  · exact sSingle_mem_spec R (HasSpec.ofLabel R (.mnR 1 false) rfl)
  · exact add_mem (sSingle_mem_spec R (HasSpec.ofLabel R (.mnR 1 true) rfl))
      (sSingle_mem_spec R (c0_aN R).spec)

lemma succRel2_mem : succRel2 (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) (-1) :=
  sSingle_mem_spec R (hs_eP1 R 7)

lemma succRel2S_mem : succRel2S (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) (-2) :=
  sSingle_mem_spec R (hs_eP1 R 6).neg

end Memberships

/-! ## Section 5: Successor `h₁'` and `h₀'` -/

section SuccHArrows

variable (R : Type) [CommRing R] {withPin : Bool}

/-- The `(.p1, .r0q)` component of `succH1` at `6 ⟶ 0` (deg `-1`). -/
def succH1_r0q : pathAlgebra R (P1V withPin) :=
  yP R * ah1 R * xR R * ar2 R -
  spa0 R * at_ R * aq0 R 0 +
  spa1 R * at_ R * aq0 R 1 +
  (-(ah0 R * aa R 2) + xP R * ah1 R * aaR R 2) * at_ R * aq0 R 2 -
  yP R * ah1 R * abR R 3 * at_ R * aq1 R 2 +
  yP R * ar1 R 0 * at_ R * aV R 0 +
  yP R * ar1 R 1 * at_ R * aV R 1 +
  yP R * ar1 R 2 * at_ R * aV R 2 +
  yP R * ah1 R * acR R 4 * at_ R * aV R 3

lemma hs_succH1_r0q : HasSpec (withPin := withPin) R 0 6 (-1) (succH1_r0q R) := by
  unfold succH1_r0q
  have hx := ((c0_xP (withPin := withPin) R).mul (c0_h1 R)).spec
  have hy := ((c0_yP (withPin := withPin) R).mul (c0_h1 R)).spec
  have hyx := (((c0_yP (withPin := withPin) R).mul (c0_h1 R)).mul (c0_xR R)).spec
  refine ((((((((hyx.mul (HasSpec.ofLabel R .rel2 rfl)).sub
    (((hs_spa0 R).mul (c0_t R).spec).mul (c0_aq0 R 0).spec)).add
    (((hs_spa1 R).mul (c0_t R).spec).mul (c0_aq0 R 1).spec)).add
    (((((HasSpec.ofLabel R .h0 rfl).mul (c0_aa R 2).spec).neg.add
      (hx.mul (HasSpec.ofLabel R (.abvR 0 2) rfl))).mul (c0_t R).spec).mul (c0_aq0 R 2).spec)).sub
    (((hy.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).mul (c0_t R).spec).mul (c0_aq1 R 2).spec)).add
    ((((c0_yP R).spec.mul (HasSpec.ofLabel R (.rel1 0) rfl)).mul (c0_t R).spec).mul (c0_aV R 0).spec)).add
    ((((c0_yP R).spec.mul (HasSpec.ofLabel R (.rel1 1) rfl)).mul (c0_t R).spec).mul (c0_aV R 1).spec)).add
    ((((c0_yP R).spec.mul (HasSpec.ofLabel R (.rel1 2) rfl)).mul (c0_t R).spec).mul (c0_aV R 2).spec)).add
    (((hy.mul (HasSpec.ofLabel R (.cR 4) rfl)).mul (c0_t R).spec).mul (c0_aV R 3).spec)

lemma dP1_succH1_r0q :
    dP1 (withPin := withPin) R (succH1_r0q R) =
      xP R * pa0 R * at_ R * aq0 R 1 + xP R * pa1 R * at_ R * aq0 R 2 +
      yP R * pb0 R * at_ R * aq1 R 0 + yP R * pb1 R * at_ R * aq1 R 1 := by
  have hx := (c0_xP (withPin := withPin) R).mul (c0_h1 R)
  have hy := (c0_yP (withPin := withPin) R).mul (c0_h1 R)
  have hyx := hy.mul (c0_xR R)
  have ha2 : dP1 (withPin := withPin) R (-(ah0 R * aa R 2) + xP R * ah1 R * aaR R 2) =
      -(yP R * ah1 R * xR R * aa R 2) + xP R * pa1 R := by
    rw [map_add, map_neg,
      dP1_mul_right_closed R (HasSpec.ofLabel R .h0 rfl) (c0_aa R 2).closed,
      dP1_mul_deg0 R hx.spec hx.closed, dP1_pA, dP1_pA]
    simp only [p1LabelBoundary, pa1, mul_sub, sub_mul, mul_assoc]; abel
  have h1 : dP1 (withPin := withPin) R (yP R * ah1 R * xR R * ar2 R) =
      yP R * ah1 R * xR R * (dot3 R (aa R) (at_ R) (aq0 R) + dot3 R (ab R) (at_ R) (aq1 R) -
        dot4 R (ac R) (at_ R) (aV R)) := by
    rw [dP1_mul_deg0 R hyx.spec hyx.closed, dP1_ar2]
  have h2 : dP1 (withPin := withPin) R (spa0 R * at_ R * aq0 R 0) = yP R * pa0 R * at_ R * aq0 R 0 := by
    rw [mul_assoc, dP1_mul_right_closed R (hs_spa0 R) ((c0_t R).mul (c0_aq0 R 0)).closed,
      dP1_spa0, ← mul_assoc]
  have h3 : dP1 (withPin := withPin) R (spa1 R * at_ R * aq0 R 1) =
      (xP R * pa0 R - yP R * pa1 R) * at_ R * aq0 R 1 := by
    rw [mul_assoc, dP1_mul_right_closed R (hs_spa1 R) ((c0_t R).mul (c0_aq0 R 1)).closed,
      dP1_spa1, ← mul_assoc]
  have h4 : dP1 (withPin := withPin) R ((-(ah0 R * aa R 2) + xP R * ah1 R * aaR R 2) * at_ R * aq0 R 2) =
      (-(yP R * ah1 R * xR R * aa R 2) + xP R * pa1 R) * at_ R * aq0 R 2 := by
    have hs : HasSpec (withPin := withPin) R 0 4 (-1) (-(ah0 R * aa R 2) + xP R * ah1 R * aaR R 2) :=
      ((HasSpec.ofLabel R .h0 rfl).mul (c0_aa R 2).spec).neg.add
        (hx.spec.mul (HasSpec.ofLabel R (.abvR 0 2) rfl))
    rw [mul_assoc, dP1_mul_right_closed R hs ((c0_t R).mul (c0_aq0 R 2)).closed, ha2, ← mul_assoc]
  have h5 : dP1 (withPin := withPin) R (yP R * ah1 R * abR R 3 * at_ R * aq1 R 2) =
      yP R * ah1 R * xR R * ab R 2 * at_ R * aq1 R 2 := by
    rw [mul_assoc (yP R * ah1 R * abR R 3),
      dP1_mul_right_closed R (hy.spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl))
        ((c0_t R).mul (c0_aq1 R 2)).closed,
      dP1_mul_deg0 R hy.spec hy.closed, dP1_pA]
    simp only [p1LabelBoundary, mul_assoc]
  have hr : ∀ k : Fin 3, dP1 (withPin := withPin) R (yP R * ar1 R k * at_ R * aV R k.castSucc) =
      yP R * ah1 R * xR R * ac R k.castSucc * at_ R * aV R k.castSucc := fun k ↦ by
    rw [mul_assoc (yP R * ar1 R k),
      dP1_mul_right_closed R ((c0_yP R).spec.mul (HasSpec.ofLabel R (.rel1 k) rfl))
        ((c0_t R).mul (c0_aV R k.castSucc)).closed,
      dP1_mul_deg0 R (c0_yP R).spec (c0_yP R).closed, dP1_pA]
    fin_cases k <;> simp only [p1LabelBoundary, mul_assoc, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceCastSucc]
  have hc4 : dP1 (withPin := withPin) R (yP R * ah1 R * acR R 4 * at_ R * aV R 3) =
      yP R * ah1 R * xR R * ac R 3 * at_ R * aV R 3 := by
    rw [mul_assoc (yP R * ah1 R * acR R 4),
      dP1_mul_right_closed R (hy.spec.mul (HasSpec.ofLabel R (.cR 4) rfl))
        ((c0_t R).mul (c0_aV R 3)).closed,
      dP1_mul_deg0 R hy.spec hy.closed, dP1_pA]
    simp only [p1LabelBoundary, mul_assoc]
  unfold succH1_r0q
  simp only [map_add, map_sub]
  rw [h1, h2, h3, h4, h5, hc4,
    show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl,
    show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl,
    show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl,
    hr 0, hr 1, hr 2]
  simp only [dot3, dot4, pa0, pa1, pb0, pb1, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
    mul_neg, mul_assoc, Fin.reduceCastSucc]
  abel

/-- Successor map `h₁' : R'₀ → P'₁` (`2 ⟶ 1`, deg `0`). -/
def succH1 : SMat (withPin := withPin) R :=
  sSingle R .p1 (.r0a 0) (xP R * pa0 R) +
  sSingle R .p1 (.r0a 1) (xP R * pa1 R) +
  sSingle R .p1 (.r0b 0) (yP R * pb0 R) +
  sSingle R .p1 (.r0b 1) (yP R * pb1 R) +
  sSingle R .p1 .r0q (succH1_r0q R)

lemma succH1_mem : succH1 (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) 0 := by
  unfold succH1
  refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_
  · exact sSingle_mem_spec R ((c0_xP R).mul (c0_pa0 R)).spec
  · exact sSingle_mem_spec R ((c0_xP R).mul (c0_pa1 R)).spec
  · exact sSingle_mem_spec R ((c0_yP R).mul (c0_pb0 R)).spec
  · exact sSingle_mem_spec R ((c0_yP R).mul (c0_pb1 R)).spec
  · exact sSingle_mem_spec R (hs_succH1_r0q R)

lemma sD_succH1 : sD R (succH1 (withPin := withPin) R) = 0 := by
  unfold succH1
  simp only [map_add,
    sD_sSingle R (a := .p1) (b := .r0a 0) ((c0_xP R).mul (c0_pa0 R)).spec,
    sD_sSingle R (a := .p1) (b := .r0a 1) ((c0_xP R).mul (c0_pa1 R)).spec,
    sD_sSingle R (a := .p1) (b := .r0b 0) ((c0_yP R).mul (c0_pb0 R)).spec,
    sD_sSingle R (a := .p1) (b := .r0b 1) ((c0_yP R).mul (c0_pb1 R)).spec,
    sD_sSingle R (a := .p1) (b := .r0q) (hs_succH1_r0q R),
    sum_sSingle_deltaL, sum_sSingle_deltaR,
    ((c0_xP R).mul (c0_pa0 R)).closed, ((c0_xP R).mul (c0_pa1 R)).closed,
    ((c0_yP R).mul (c0_pb0 R)).closed, ((c0_yP R).mul (c0_pb1 R)).closed,
    dP1_succH1_r0q, sSingle_zero]
  simp only [SuccIdx.deg, sub_zero, add_zero, sub_self, Int.negOnePow_zero, Units.val_one,
    one_smul, smul_zero, zero_add, ← mul_assoc, sSingle_add, Fin.isValue,
    Fin.reduceSucc, Fin.reduceCastSucc]
  abel

/-- The `(.p0r, .r1q)` component of `succH0` at `7 ⟶ 1` (deg `-1`). -/
def succH0_r1q_r : pathAlgebra R (P1V withPin) :=
  -(ah1 R * xR R * ar2 R * yQ R) +
  ah1 R * aaR R 3 * at_ R * aq0 R 2 * yQ R +
  pb0 R * at_ R * aq1R R 0 +
  pb1 R * at_ R * aq1R R 1 +
  ah1 R * abR R 3 * at_ R * aq1 R 2 * yQ R -
  ar1 R 0 * at_ R * aV R 0 * yQ R -
  ar1 R 1 * at_ R * aV R 1 * yQ R -
  ar1 R 2 * at_ R * aV R 2 * yQ R -
  ah1 R * acR R 4 * at_ R * aV R 3 * yQ R

lemma hs_succH0_r1q_r : HasSpec (withPin := withPin) R 1 7 (-1) (succH0_r1q_r R) := by
  unfold succH0_r1q_r
  have hx := ((c0_h1 (withPin := withPin) R).mul (c0_xR R)).spec
  have t1 : HasSpec (withPin := withPin) R 1 7 (-1) (-(ah1 R * xR R * ar2 R * yQ R)) :=
    ((hx.mul (HasSpec.ofLabel R .rel2 rfl)).mul (c0_yQ R).spec).neg
  have t2 : HasSpec (withPin := withPin) R 1 7 (-1) (ah1 R * aaR R 3 * at_ R * aq0 R 2 * yQ R) :=
    (((((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 0 3) rfl)).mul (c0_t R).spec).mul (c0_aq0 R 2).spec).mul (c0_yQ R).spec)
  have t3 : HasSpec (withPin := withPin) R 1 7 (-1) (pb0 R * at_ R * aq1R R 0) :=
    ((c0_pb0 R).spec.mul (c0_t R).spec).mul (HasSpec.ofLabel R (.qR 1 0) rfl)
  have t4 : HasSpec (withPin := withPin) R 1 7 (-1) (pb1 R * at_ R * aq1R R 1) :=
    ((c0_pb1 R).spec.mul (c0_t R).spec).mul (HasSpec.ofLabel R (.qR 1 1) rfl)
  have t5 : HasSpec (withPin := withPin) R 1 7 (-1) (ah1 R * abR R 3 * at_ R * aq1 R 2 * yQ R) :=
    (((((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).mul (c0_t R).spec).mul (c0_aq1 R 2).spec).mul (c0_yQ R).spec)
  have tr : ∀ k : Fin 3, HasSpec (withPin := withPin) R 1 7 (-1) (ar1 R k * at_ R * aV R k.castSucc * yQ R) :=
    fun k ↦ (((HasSpec.ofLabel R (.rel1 k) rfl).mul (c0_t R).spec).mul (c0_aV R k.castSucc).spec).mul (c0_yQ R).spec
  have t9 : HasSpec (withPin := withPin) R 1 7 (-1) (ah1 R * acR R 4 * at_ R * aV R 3 * yQ R) :=
    (((((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 4) rfl)).mul (c0_t R).spec).mul (c0_aV R 3).spec).mul (c0_yQ R).spec)
  exact (((((((t1.add t2).add t3).add t4).add t5).sub (tr 0)).sub (tr 1)).sub (tr 2)).sub t9

lemma dP1_succH0_r1q_r :
    dP1 (withPin := withPin) R (succH0_r1q_r R) =
      -(pa0 R * at_ R * aq0 R 0 * yQ R + pa1 R * at_ R * aq0 R 1 * yQ R +
        pb0 R * at_ R * aq1 R 1 * xQ R + pb1 R * at_ R * aq1 R 2 * xQ R) := by
  have hx := (c0_h1 (withPin := withPin) R).mul (c0_xR R)
  have h1 : dP1 (withPin := withPin) R (ah1 R * xR R * ar2 R * yQ R) =
      ah1 R * xR R * (dot3 R (aa R) (at_ R) (aq0 R) + dot3 R (ab R) (at_ R) (aq1 R) -
        dot4 R (ac R) (at_ R) (aV R)) * yQ R := by
    rw [dP1_mul_right_closed R (hx.spec.mul (HasSpec.ofLabel R .rel2 rfl)) (c0_yQ R).closed,
      dP1_mul_deg0 R hx.spec hx.closed, dP1_ar2]
  have ha3 : dP1 (withPin := withPin) R (ah1 R * aaR R 3 * at_ R * aq0 R 2 * yQ R) =
      ah1 R * xR R * aa R 2 * at_ R * aq0 R 2 * yQ R := by
    rw [dP1_mul_right_closed R ((((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 0 3) rfl)).mul (c0_t R).spec).mul (c0_aq0 R 2).spec) (c0_yQ R).closed,
      dP1_mul_right_closed R (((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 0 3) rfl)).mul (c0_t R).spec) (c0_aq0 R 2).closed,
      dP1_mul_right_closed R ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 0 3) rfl)) (c0_t R).closed,
      dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_pA]
    simp only [p1LabelBoundary, mul_assoc]
  have hb0 : dP1 (withPin := withPin) R (pb0 R * at_ R * aq1R R 0) =
      pb0 R * at_ R * (aq1 R 0 * yQ R - aq1 R 1 * xQ R) := by
    rw [dP1_mul_deg0 R ((c0_pb0 R).mul (c0_t R)).spec ((c0_pb0 R).mul (c0_t R)).closed, dP1_pA]
    rfl
  have hb1 : dP1 (withPin := withPin) R (pb1 R * at_ R * aq1R R 1) =
      pb1 R * at_ R * (aq1 R 1 * yQ R - aq1 R 2 * xQ R) := by
    rw [dP1_mul_deg0 R ((c0_pb1 R).mul (c0_t R)).spec ((c0_pb1 R).mul (c0_t R)).closed, dP1_pA]
    rfl
  have hb3 : dP1 (withPin := withPin) R (ah1 R * abR R 3 * at_ R * aq1 R 2 * yQ R) =
      ah1 R * xR R * ab R 2 * at_ R * aq1 R 2 * yQ R := by
    rw [dP1_mul_right_closed R ((((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).mul (c0_t R).spec).mul (c0_aq1 R 2).spec) (c0_yQ R).closed,
      dP1_mul_right_closed R (((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).mul (c0_t R).spec) (c0_aq1 R 2).closed,
      dP1_mul_right_closed R ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)) (c0_t R).closed,
      dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_pA]
    simp only [p1LabelBoundary, mul_assoc]
  have hr : ∀ k : Fin 3, dP1 (withPin := withPin) R (ar1 R k * at_ R * aV R k.castSucc * yQ R) =
      ah1 R * xR R * ac R k.castSucc * at_ R * aV R k.castSucc * yQ R := fun k ↦ by
    rw [dP1_mul_right_closed R (((HasSpec.ofLabel R (.rel1 k) rfl).mul (c0_t R).spec).mul (c0_aV R k.castSucc).spec) (c0_yQ R).closed,
      dP1_mul_right_closed R ((HasSpec.ofLabel R (.rel1 k) rfl).mul (c0_t R).spec) (c0_aV R k.castSucc).closed,
      dP1_mul_right_closed R (HasSpec.ofLabel R (.rel1 k) rfl) (c0_t R).closed, dP1_pA]
    fin_cases k <;> simp only [p1LabelBoundary, mul_assoc, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceCastSucc]
  have hc4 : dP1 (withPin := withPin) R (ah1 R * acR R 4 * at_ R * aV R 3 * yQ R) =
      ah1 R * xR R * ac R 3 * at_ R * aV R 3 * yQ R := by
    rw [dP1_mul_right_closed R ((((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 4) rfl)).mul (c0_t R).spec).mul (c0_aV R 3).spec) (c0_yQ R).closed,
      dP1_mul_right_closed R (((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 4) rfl)).mul (c0_t R).spec) (c0_aV R 3).closed,
      dP1_mul_right_closed R ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 4) rfl)) (c0_t R).closed,
      dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_pA]
    simp only [p1LabelBoundary, mul_assoc]
  unfold succH0_r1q_r
  simp only [map_add, map_sub, map_neg]
  rw [h1, ha3, hb0, hb1, hb3, hc4,
    show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl,
    show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl,
    show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl,
    hr 0, hr 1, hr 2]
  simp only [dot3, dot4, pa0, pa1, pb0, pb1, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
    mul_neg, mul_assoc, Fin.reduceCastSucc]
  abel

/-- The `(.p0x, .r1q)` residual vanishes identically, so `succH0` has no `(.p0x, .r1q)` term. -/
lemma succH0_r1q_x_vanish :
    -(-(yP R * pb0 (withPin := withPin) R * at_ R * aq1R R 0) -
      yP R * pb1 R * at_ R * aq1R R 1 + succH1_r0q R * yQ R) -
    yP R * succH0_r1q_r R -
    (spa0 R * at_ R * aq0 R 0 * yQ R - spa1 R * at_ R * aq0 R 1 * yQ R -
      spa2 R * at_ R * aq0 R 2 * yQ R) = 0 := by
  unfold succH1_r0q succH0_r1q_r spa2
  simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, neg_neg, mul_assoc]
  abel

/-- The `(.p0y, .r1q)` component of `succH0` at `7 ⟶ 0` (deg `-2`). -/
def succH0_r1q_y : pathAlgebra R (P1V withPin) :=
  ah0 R * ar2 R * xQ R +
  xP R * ah1 R * pA R .rel2S rfl +
  pA R (.rel1S 0) rfl * at_ R * aV R 0 * xQ R -
  pA R (.rel1S 1) rfl * at_ R * aV R 1 * xQ R -
  pA R (.rel1S 2) rfl * at_ R * aV R 2 * xQ R -
  pA R (.rel1S 3) rfl * at_ R * aV R 3 * xQ R +
  xP R * ar1 R 0 * at_ R * aVR R 0 +
  xP R * ar1 R 1 * at_ R * aVR R 1 +
  xP R * ar1 R 2 * at_ R * aVR R 2

lemma hs_succH0_r1q_y : HasSpec (withPin := withPin) R 0 7 (-2) (succH0_r1q_y R) := by
  unfold succH0_r1q_y
  have hx := ((c0_xP (withPin := withPin) R).mul (c0_h1 R)).spec
  have h1 : HasSpec (withPin := withPin) R 0 7 (-2) (ah0 R * ar2 R * xQ R) :=
    ((HasSpec.ofLabel R .h0 rfl).mul (HasSpec.ofLabel R .rel2 rfl)).mul (c0_xQ R).spec
  have h2 : HasSpec (withPin := withPin) R 0 7 (-2) (xP R * ah1 R * pA R .rel2S rfl) :=
    hx.mul (HasSpec.ofLabel R .rel2S rfl)
  have hs : ∀ k : Fin 4, HasSpec (withPin := withPin) R 0 7 (-2) (pA R (.rel1S k) rfl * at_ R * aV R k * xQ R) :=
    fun k ↦ (((HasSpec.ofLabel R (.rel1S k) rfl).mul (c0_t R).spec).mul (c0_aV R k).spec).mul (c0_xQ R).spec
  have hr : ∀ k : Fin 3, HasSpec (withPin := withPin) R 0 7 (-2) (xP R * ar1 R k * at_ R * aVR R k) :=
    fun k ↦ (((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 k) rfl)).mul (c0_t R).spec).mul
      (HasSpec.ofLabel R (.vzR 0 k) rfl)
  exact (((((((h1.add h2).add (hs 0)).sub (hs 1)).sub (hs 2)).sub (hs 3)).add (hr 0)).add (hr 1)).add (hr 2)

lemma dP1_succH0_r1q_y :
    dP1 (withPin := withPin) R (succH0_r1q_y R) =
      (xP R * pa0 R * at_ R * aq0R R 0 + xP R * pa1 R * at_ R * aq0R R 1 + succH1_r0q R * xQ R) +
      xP R * succH0_r1q_r R -
      (spb0 R * at_ R * aq1 R 0 * xQ R - spb1 R * at_ R * aq1 R 1 * xQ R -
        spb2 R * at_ R * aq1 R 2 * xQ R) := by
  have hx := (c0_xP (withPin := withPin) R).mul (c0_h1 R)
  have h1 : dP1 (withPin := withPin) R (ah0 R * ar2 R * xQ R) =
      ((yP R * ah1 R * xR R - xP R * ah1 R * yR R) * ar2 R -
        ah0 R * (dot3 R (aa R) (at_ R) (aq0 R) + dot3 R (ab R) (at_ R) (aq1 R) -
          dot4 R (ac R) (at_ R) (aV R))) * xQ R := by
    rw [dP1_mul_right_closed R ((HasSpec.ofLabel R .h0 rfl).mul (HasSpec.ofLabel R .rel2 rfl)) (c0_xQ R).closed,
      dP1_mul_degNeg1 R (HasSpec.ofLabel R .h0 rfl), dP1_pA, dP1_ar2]
    rfl
  have h2 : dP1 (withPin := withPin) R (xP R * ah1 R * pA R .rel2S rfl) =
      xP R * ah1 R * (yR R * ar2 R * xQ R - xR R * ar2 R * yQ R -
        (tele3 R (aa R) (aaR R) (at_ R) (aq0 R) (aq0R R) +
         tele3 R (ab R) (abR R) (at_ R) (aq1 R) (aq1R R) -
         tele4 R (ac R) (acR R) (at_ R) (aV R) (aVR R))) := by
    rw [dP1_mul_deg0 R hx.spec hx.closed, dP1_ar2S]
  have hs : ∀ k : Fin 4, dP1 (withPin := withPin) R (pA R (.rel1S k) rfl * at_ R * aV R k * xQ R) =
      p1LabelBoundary R (.rel1S k) * at_ R * aV R k * xQ R := fun k ↦ by
    rw [dP1_mul_right_closed R (((HasSpec.ofLabel R (.rel1S k) rfl).mul (c0_t R).spec).mul (c0_aV R k).spec) (c0_xQ R).closed,
      dP1_mul_right_closed R ((HasSpec.ofLabel R (.rel1S k) rfl).mul (c0_t R).spec) (c0_aV R k).closed,
      dP1_mul_right_closed R (HasSpec.ofLabel R (.rel1S k) rfl) (c0_t R).closed, dP1_pA]
  have hr : ∀ k : Fin 3, dP1 (withPin := withPin) R (xP R * ar1 R k * at_ R * aVR R k) =
      xP R * ah1 R * xR R * ac R k.castSucc * at_ R * aVR R k -
      xP R * ar1 R k * at_ R * (aV R k.castSucc * yQ R - aV R k.succ * xQ R) := fun k ↦ by
    rw [dP1_mul_degNeg1 R (((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 k) rfl)).mul (c0_t R).spec),
      dP1_mul_right_closed R ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 k) rfl)) (c0_t R).closed,
      dP1_mul_deg0 R (c0_xP R).spec (c0_xP R).closed, dP1_pA, dP1_pA]
    fin_cases k <;> simp only [p1LabelBoundary, mul_assoc, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceCastSucc, Fin.reduceSucc]
  unfold succH0_r1q_y
  simp only [map_add, map_sub]
  rw [h1, h2, hs 0, hs 1, hs 2, hs 3, hr 0, hr 1, hr 2]
  unfold succH1_r0q succH0_r1q_r
  simp only [p1LabelBoundary, dot3, dot4, tele3, tele4, pa0, pa1, pb0, pb1,
    spa0, spa1, spb0, spb1, spb2,
    mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, neg_neg, mul_assoc,
    Fin.isValue, Fin.reduceCastSucc, Fin.reduceSucc]
  abel

/-- Successor homotopy `h₀' : R'₁ → P'₀` (`3 ⟶ 0`, deg `-1`). -/
def succH0 : SMat (withPin := withPin) R :=
  sSingle R .p0x (.r1a 0) (spa0 R) + sSingle R .p0r (.r1a 0) (-pa0 R) +
  sSingle R .p0x (.r1a 1) (-spa1 R) + sSingle R .p0r (.r1a 1) (-pa1 R) +
  sSingle R .p0x (.r1a 2) (-spa2 R) +
  sSingle R .p0y (.r1b 0) (spb0 R) +
  sSingle R .p0y (.r1b 1) (-spb1 R) + sSingle R .p0r (.r1b 1) (-pb0 R) +
  sSingle R .p0y (.r1b 2) (-spb2 R) + sSingle R .p0r (.r1b 2) (-pb1 R) +
  sSingle R .p0r .r1q (succH0_r1q_r R) + sSingle R .p0y .r1q (succH0_r1q_y R)

lemma succH0_mem : succH0 (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) (-1) := by
  unfold succH0
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact sSingle_mem_spec R (hs_spa0 R)
  · exact sSingle_mem_spec R (c0_pa0 R).spec.neg
  · exact sSingle_mem_spec R (hs_spa1 R).neg
  · exact sSingle_mem_spec R (c0_pa1 R).spec.neg
  · exact sSingle_mem_spec R (hs_spa2 R).neg
  · exact sSingle_mem_spec R (hs_spb0 R)
  · exact sSingle_mem_spec R (hs_spb1 R).neg
  · exact sSingle_mem_spec R (c0_pb0 R).spec.neg
  · exact sSingle_mem_spec R (hs_spb2 R).neg
  · exact sSingle_mem_spec R (c0_pb1 R).spec.neg
  · exact sSingle_mem_spec R (hs_succH0_r1q_r R)
  · exact sSingle_mem_spec R (hs_succH0_r1q_y R)

lemma sD_succH0 :
    sD R (succH0 (withPin := withPin) R) =
      succYP R * succH1 R * succXR R - succXP R * succH1 R * succYR R := by
  have hRHS_y : succYP (withPin := withPin) R * succH1 R * succXR R =
      sSingle R .p0y (.r1a 0) (xP R * pa0 R) +
      sSingle R .p0y (.r1a 1) (xP R * pa1 R) +
      sSingle R .p0y (.r1b 0) (yP R * pb0 R) +
      sSingle R .p0y (.r1b 1) (yP R * pb1 R) +
      sSingle R .p0y .r1q (xP R * pa0 R * at_ R * aq0R R 0) +
      sSingle R .p0y .r1q (xP R * pa1 R * at_ R * aq0R R 1) +
      sSingle R .p0y .r1q (succH1_r0q R * xQ R) := by
    unfold succYP succH1 succXR
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, mul_add, add_mul, sSingle_mul,
      reduceCtorEq, ↓reduceIte, SuccIdx.r0a.injEq, SuccIdx.r0b.injEq, Fin.isValue, Fin.reduceEq,
      Fin.reduceCastSucc, eP1_idem,
      eP1_mul_left R ((c0_xP R).mul (c0_pa0 R)).spec 0,
      eP1_mul_left R ((c0_xP R).mul (c0_pa1 R)).spec 0,
      eP1_mul_left R ((c0_yP R).mul (c0_pb0 R)).spec 0,
      eP1_mul_left R ((c0_yP R).mul (c0_pb1 R)).spec 0,
      eP1_mul_left R (hs_succH1_r0q R) 0,
      mul_eP1_right R ((c0_xP R).mul (c0_pa0 R)).spec 4,
      mul_eP1_right R ((c0_xP R).mul (c0_pa1 R)).spec 4,
      mul_eP1_right R ((c0_yP R).mul (c0_pb0 R)).spec 4,
      mul_eP1_right R ((c0_yP R).mul (c0_pb1 R)).spec 4,
      mul_eP1_right R (hs_succH1_r0q R) 6,
      add_zero, zero_add, mul_assoc]
    abel
  have hRHS_x : succXP (withPin := withPin) R * succH1 R * succYR R =
      sSingle R .p0x (.r1a 1) (xP R * pa0 R) +
      sSingle R .p0x (.r1a 2) (xP R * pa1 R) +
      sSingle R .p0x (.r1b 1) (yP R * pb0 R) +
      sSingle R .p0x (.r1b 2) (yP R * pb1 R) +
      sSingle R .p0x .r1q (-(yP R * pb0 R * at_ R * aq1R R 0)) +
      sSingle R .p0x .r1q (-(yP R * pb1 R * at_ R * aq1R R 1)) +
      sSingle R .p0x .r1q (succH1_r0q R * yQ R) := by
    unfold succXP succH1 succYR
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, mul_add, add_mul, sSingle_mul,
      reduceCtorEq, ↓reduceIte, SuccIdx.r0a.injEq, SuccIdx.r0b.injEq, Fin.isValue, Fin.reduceEq,
      Fin.reduceSucc, eP1_idem,
      eP1_mul_left R ((c0_xP R).mul (c0_pa0 R)).spec 0,
      eP1_mul_left R ((c0_xP R).mul (c0_pa1 R)).spec 0,
      eP1_mul_left R ((c0_yP R).mul (c0_pb0 R)).spec 0,
      eP1_mul_left R ((c0_yP R).mul (c0_pb1 R)).spec 0,
      eP1_mul_left R (hs_succH1_r0q R) 0,
      mul_eP1_right R ((c0_xP R).mul (c0_pa0 R)).spec 4,
      mul_eP1_right R ((c0_xP R).mul (c0_pa1 R)).spec 4,
      mul_eP1_right R ((c0_yP R).mul (c0_pb0 R)).spec 4,
      mul_eP1_right R ((c0_yP R).mul (c0_pb1 R)).spec 4,
      mul_eP1_right R (hs_succH1_r0q R) 6,
      add_zero, zero_add, mul_neg, mul_assoc]
    abel
  rw [hRHS_y, hRHS_x]
  have hx0 : sSingle (withPin := withPin) R .p0x .r1q
      (yP R * succH0_r1q_r R + spa0 R * at_ R * aq0 R 0 * yQ R - spa1 R * at_ R * aq0 R 1 * yQ R -
        spa2 R * at_ R * aq0 R 2 * yQ R) =
      -(sSingle R .p0x .r1q (-(yP R * pb0 R * at_ R * aq1R R 0) -
        yP R * pb1 R * at_ R * aq1R R 1 + succH1_r0q R * yQ R)) := by
    rw [← sSingle_neg]
    congr 1
    have h := congrArg Neg.neg (succH0_r1q_x_vanish R (withPin := withPin))
    rw [neg_zero] at h
    exact eq_of_sub_eq_zero (by rw [← h]; abel)
  unfold succH0
  simp only [map_add,
    sD_sSingle R (a := .p0x) (b := .r1a 0) (hs_spa0 R),
    sD_sSingle R (a := .p0r) (b := .r1a 0) (c0_pa0 R).spec.neg,
    sD_sSingle R (a := .p0x) (b := .r1a 1) (hs_spa1 R).neg,
    sD_sSingle R (a := .p0r) (b := .r1a 1) (c0_pa1 R).spec.neg,
    sD_sSingle R (a := .p0x) (b := .r1a 2) (hs_spa2 R).neg,
    sD_sSingle R (a := .p0y) (b := .r1b 0) (hs_spb0 R),
    sD_sSingle R (a := .p0y) (b := .r1b 1) (hs_spb1 R).neg,
    sD_sSingle R (a := .p0r) (b := .r1b 1) (c0_pb0 R).spec.neg,
    sD_sSingle R (a := .p0y) (b := .r1b 2) (hs_spb2 R).neg,
    sD_sSingle R (a := .p0r) (b := .r1b 2) (c0_pb1 R).spec.neg,
    sD_sSingle R (a := .p0r) (b := .r1q) (hs_succH0_r1q_r R),
    sD_sSingle R (a := .p0y) (b := .r1q) (hs_succH0_r1q_y R),
    sum_sSingle_deltaL, sum_sSingle_deltaR, map_neg,
    dP1_spa0, dP1_spa1, dP1_spa2, dP1_spb0, dP1_spb1, dP1_spb2,
    (c0_pa0 R).closed, (c0_pa1 R).closed, (c0_pb0 R).closed, (c0_pb1 R).closed,
    dP1_succH0_r1q_r, dP1_succH0_r1q_y, neg_zero, sSingle_zero]
  simp only [SuccIdx.deg,
    show (((-1 : ℤ) - 0 + 0).negOnePow : ℤ) = -1 from by decide,
    show (((0 : ℤ) - 0 + -1).negOnePow : ℤ) = -1 from by decide,
    show (((-1 : ℤ) - -1 + -1).negOnePow : ℤ) = -1 from by decide,
    show (((-2 : ℤ) - -1 + 0).negOnePow : ℤ) = -1 from by decide,
    show ((-1 : ℤ).negOnePow : ℤ) = -1 from by decide,
    Int.negOnePow_zero, Int.negOnePow_neg, Int.negOnePow_one, Units.val_one, Units.val_neg,
    one_smul, neg_one_smul_sMat, smul_zero,
    zero_add, add_zero, sub_neg_eq_add, sub_zero,
    mul_neg, neg_mul, neg_neg, sSingle_add, sSingle_sub, sSingle_neg, ← mul_assoc] at hx0 ⊢
  rw [← sub_eq_zero] at hx0 ⊢
  rw [← hx0]
  abel

end SuccHArrows

/-! ## Section 6: Composite `p₀', p₁'`, syzygies `sp₀', sp₁'`, and `rel1' = 0` -/

section Composites

variable (R : Type) [CommRing R] {withPin : Bool}

lemma succPa0_eq :
    succH1 (withPin := withPin) R * succXR R * succA R 0 = sSingle R .p1 .e (xP R * pa0 R) := by
  rw [mul_assoc, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, succXR_mul_succA_castSucc]
  unfold succH1
  simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r0a.injEq, Fin.isValue,
    Fin.reduceEq, eP1_idem, mul_eP1_right R ((c0_xP R).mul (c0_pa0 R)).spec 4, add_zero, zero_add]

lemma succPa1_eq :
    succH1 (withPin := withPin) R * succXR R * succA R 1 = sSingle R .p1 .e (xP R * pa1 R) := by
  rw [mul_assoc, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, succXR_mul_succA_castSucc]
  unfold succH1
  simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r0a.injEq, Fin.isValue,
    Fin.reduceEq, eP1_idem, mul_eP1_right R ((c0_xP R).mul (c0_pa1 R)).spec 4, add_zero, zero_add]

lemma succPb0_eq :
    succH1 (withPin := withPin) R * succXR R * succB R 0 = sSingle R .p1 .e (yP R * pb0 R) := by
  rw [mul_assoc, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, succXR_mul_succB_castSucc]
  unfold succH1
  simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r0b.injEq, Fin.isValue,
    Fin.reduceEq, eP1_idem, mul_eP1_right R ((c0_yP R).mul (c0_pb0 R)).spec 4, add_zero, zero_add]

lemma succPb1_eq :
    succH1 (withPin := withPin) R * succXR R * succB R 1 = sSingle R .p1 .e (yP R * pb1 R) := by
  rw [mul_assoc, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, succXR_mul_succB_castSucc]
  unfold succH1
  simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r0b.injEq, Fin.isValue,
    Fin.reduceEq, eP1_idem, mul_eP1_right R ((c0_yP R).mul (c0_pb1 R)).spec 4, add_zero, zero_add]

lemma succSpa0_eq :
    succH0 (withPin := withPin) R * succA R 0 =
      sSingle R .p0x .e (spa0 R) + sSingle R .p0r .e (-pa0 R) := by
  unfold succH0 succA
  simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1a.injEq, Fin.isValue,
    Fin.reduceEq, eP1_idem, mul_eP1_right R (hs_spa0 R) 4,
    mul_eP1_right R (c0_pa0 R).spec.neg 4, add_zero, zero_add]

lemma succSpa1_eq :
    succH0 (withPin := withPin) R * succA R 1 =
      sSingle R .p0x .e (-spa1 R) + sSingle R .p0r .e (-pa1 R) := by
  unfold succH0 succA
  simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1a.injEq, Fin.isValue,
    Fin.reduceEq, eP1_idem, mul_eP1_right R (hs_spa1 R).neg 4,
    mul_eP1_right R (c0_pa1 R).spec.neg 4, add_zero, zero_add]

lemma succSpa2_eq :
    succH0 (withPin := withPin) R * succA R 2 = sSingle R .p0x .e (-spa2 R) := by
  unfold succH0 succA
  simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1a.injEq, Fin.isValue,
    Fin.reduceEq, eP1_idem, mul_eP1_right R (hs_spa2 R).neg 4, add_zero, zero_add]

lemma succSpb0_eq :
    succH0 (withPin := withPin) R * succB R 0 = sSingle R .p0y .e (spb0 R) := by
  unfold succH0 succB
  simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1b.injEq, Fin.isValue,
    Fin.reduceEq, eP1_idem, mul_eP1_right R (hs_spb0 R) 4, add_zero, zero_add]

lemma succSpb1_eq :
    succH0 (withPin := withPin) R * succB R 1 =
      sSingle R .p0y .e (-spb1 R) + sSingle R .p0r .e (-pb0 R) := by
  unfold succH0 succB
  simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1b.injEq, Fin.isValue,
    Fin.reduceEq, eP1_idem, mul_eP1_right R (hs_spb1 R).neg 4,
    mul_eP1_right R (c0_pb0 R).spec.neg 4, add_zero, zero_add]

lemma succSpb2_eq :
    succH0 (withPin := withPin) R * succB R 2 =
      sSingle R .p0y .e (-spb2 R) + sSingle R .p0r .e (-pb1 R) := by
  unfold succH0 succB
  simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1b.injEq, Fin.isValue,
    Fin.reduceEq, eP1_idem, mul_eP1_right R (hs_spb2 R).neg 4,
    mul_eP1_right R (c0_pb1 R).spec.neg 4, add_zero, zero_add]

lemma succRel1_eq (k : Fin 3) :
    succH1 (withPin := withPin) R * succXR R * succC R k.castSucc = 0 := by
  rw [mul_assoc, succXR_mul_succC_castSucc]
  unfold succH1
  simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, add_zero]

lemma succRel1S_eq (k : Fin 4) :
    succH0 (withPin := withPin) R * succC R k = 0 := by
  unfold succH0 succC
  simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, add_zero]

end Composites

end IntegralARC.ProjectiveLine
