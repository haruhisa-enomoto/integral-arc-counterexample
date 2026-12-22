/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredRelRow

/-! # The predecessor `γ` with prescribed values at `∞`

`exists_predGamma_norm` fixes the cells `g1 2` and `g0 3`. Here the cells `c0 2` and
`c1 1 - eH0 · g0 2` also get prescribed values. The only condition is the equation for their
differentials. The correction is solved in the complex of the remaining cells, `predRelTotal`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D) (N : PredNuRel3Data R D H)
  (U : PredNuInfData R)

/-- The value of `d` on the prescribed part of `c1 1`. -/
def predInfC1 : (vAlg R).A :=
  -(cmpFP1 R D H N 1 - cmpGP1 R D H 1) +
    ∑ p : PredRm1Idx, eH0 R D H p * (cmpF0 R D H N 2 p - cmpG0 R D 2 p) +
    ∑ r : R0Idx, eH0 R D H (.r0y r) * cmpK1 R D H N U r

/-- The value of `d` on the prescribed `c0 2`, for a prescribed part `T1` of `c1 1`. -/
def predInfC0 (T1 : (vAlg R).A) : (vAlg R).A :=
  (cmpFP0 R D H N 2 - cmpGP0 R D H 2) + p1V R (xP R) * T1 -
    p1V R (yP R) * ∑ p : PredRm1Idx, eH0 R D H p * cmpK0 R D U p +
    ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * cmpK1 R D H N U r

/-- `d (eH0 · v)` for a vector `v` on `R̃(-1)₀`. -/
lemma d_eH0_mul (v : PredRm1Idx → (vAlg R).A) :
    (vAlg R).d (∑ p : PredRm1Idx, eH0 R D H p * v p) =
      ∑ p : PredRm1Idx, eH0 R D H p * ((∑ q : PredRm1Idx, predRm1Delta R D p q * v q) +
        ((p.deg).negOnePow : ℤ) • (vAlg R).d (v p)) := by
  rw [map_sum]
  have h1 : ∀ p, (vAlg R).d (eH0 R D H p * v p) =
      (∑ q : PredRm1Idx, eH0 R D H q * predRm1Delta R D q p * v p) +
        eH0 R D H p * (((p.deg).negOnePow : ℤ) • (vAlg R).d (v p)) := fun p ↦ by
    rw [vd_mul R (eH0_spec R D H p).mem, eH0_d, Finset.sum_mul, mul_smul_comm]
  simp_rw [h1, Finset.sum_add_distrib, mul_add, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm, Finset.sum_add_distrib]

lemma sum_eH0_kron (g1 : Fin 3 → R0Idx → (vAlg R).A) :
    ∑ p : PredRm1Idx, eH0 R D H p * cmpKron R g1 2 p =
      ∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * g1 1 r -
        ∑ r : R0Idx, eH0 R D H (.r0y r) * g1 2 r := by
  rw [sum_predRm1Idx]
  have h1 : ∀ r : R0Idx, cmpKron R g1 2 (.r0x r) = g1 1 r := fun _ ↦ rfl
  have h2 : ∀ r : R0Idx, cmpKron R g1 2 (.r0y r) = -g1 2 r := fun _ ↦ rfl
  have h3 : ∀ j : R1Idx, cmpKron R g1 2 (.r0r j) = 0 := fun _ ↦ rfl
  simp only [h1, h2, h3, mul_neg, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg]; rfl

lemma d_eH0_g0 (G : PredGammaData R D H N U) :
    (vAlg R).d (∑ p : PredRm1Idx, eH0 R D H p * G.g0 2 p) =
      -(∑ p : PredRm1Idx, eH0 R D H p * (cmpF0 R D H N 2 p - cmpG0 R D 2 p)) +
      (∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * G.g1 1 r -
        ∑ r : R0Idx, eH0 R D H (.r0y r) * cmpK1 R D H N U r) := by
  rw [d_eH0_mul]
  simp_rw [G.d_g0, mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
  rw [sum_eH0_kron]
  simp_rw [G.g1_two]

set_option maxHeartbeats 1600000 in
/-- The predecessor `γ` with prescribed values at `∞`. -/
theorem exists_predGamma_inf (T1 T0 : (vAlg R).A) (hT1 : VSpec R 1 4 (-2) T1)
    (hT0 : VSpec R 0 4 (-3) T0) (hd1 : (vAlg R).d T1 = predInfC1 R D H N U)
    (hd0 : (vAlg R).d T0 = predInfC0 R D H N U T1) :
    ∃ (G : PredGammaData R D H N U) (GN : PredGammaNorm R D H N G),
      GN.c1 1 = T1 + ∑ p : PredRm1Idx, eH0 R D H p * G.g0 2 p ∧ GN.c0 2 = T0 := by
  obtain ⟨G, ⟨GN⟩⟩ := exists_predGamma_norm R D H N U
  let s := ∑ p : PredRm1Idx, eH0 R D H p * G.g0 2 p
  let z := T1 + s - GN.c1 1
  have hs : VSpec R 1 4 (-2) s := by
    have h : ∀ p, VSpec R 1 4 (-2) (eH0 R D H p * G.g0 2 p) := fun p ↦
      ((eH0_spec R D H p).mul (G.g0_spec 2 p)).cast_deg (by ring)
    exact ⟨by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ (h p).left,
      by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ (h p).right,
      Submodule.sum_mem _ fun p _ ↦ (h p).mem⟩
  have hz : VSpec R 1 4 (-2) z := (hT1.add hs).sub (GN.c1_spec 1)
  have hds := d_eH0_g0 R D H N U G
  have hdz : (vAlg R).d z = 0 := by
    have hc := GN.d_c1 1
    rw [show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl] at hc
    dsimp only [z, s]
    rw [vd_sub, vd_add, hd1, hds, hc, predInfC1]; abel
  -- the correction
  obtain ⟨C, hCdeg, hCf, hCδ⟩ := exists_predRelContr R D H
  let x : PredRelIdx → Unit → (vAlg R).A := fun p _ ↦ if p = relP0 1 then -(p1V R (yP R) * z) else 0
  have hyz : VSpec R 0 4 (-2) (-(p1V R (yP R) * z)) :=
    (((VSpec.ofC0 (c0_yP R)).mul hz).cast_deg (by ring)).neg
  have hdyz : (vAlg R).d (-(p1V R (yP R) * z)) = 0 := by
    rw [vd_neg, vd_mul0_cl R (VSpec.ofC0 (c0_yP R)).mem (by rw [p1V_d, (c0_yP (withPin := true) R).closed, p1V_zero]),
      hdz, mul_zero, neg_zero]
  have hcol : ∀ p, (predRelTotal R D H).δ p (relP0 1) = 0 := fun p ↦ by
    rw [predRelTotal_δ]
    rcases p with ⟨⟨a, u⟩, hu⟩
    have h1 : cmpFullDelta R D u (.inl ()) = 0 := by rcases u with ⟨⟩ | ⟨⟩ | _ | _ <;> rfl
    have h2 : predRelVal R D H a 1 u (.inl ()) = 0 := by
      fin_cases a <;> rcases u with ⟨⟩ | ⟨⟩ | (_ | _ | _) | _ <;> rfl
    exact (congrArg₂ (· + ·) (by rw [h1, smul_zero, ite_self]) h2).trans (add_zero _)
  obtain ⟨y, hyM, hyL, hyR, hyd⟩ := C.exists_col_primitive (κ := Unit) (fun _ ↦ 0) (fun _ _ ↦ 0) (n := 0) x
    (fun p _ ↦ by
      dsimp only [x]; split_ifs with h
      · subst h; rw [hCdeg]; exact (show (-2 : ℤ) = 0 + 0 - (predRelTotal R D H).deg (relP0 1) from rfl) ▸ hyz.mem
      · exact Submodule.zero_mem _)
    (fun p _ ↦ by
      dsimp only [x]; split_ifs with h
      · subst h; rw [hCf]; exact hyz.left
      · exact mul_zero _)
    (fun p _ ↦ by
      rw [hCδ, Finset.sum_eq_zero (fun q _ ↦ by
        dsimp only [x]; split_ifs with h
        · subst h; rw [hcol, zero_mul]
        · exact mul_zero _)]
      have : ∀ u, (vAlg R).d (x p u) = 0 := fun u ↦ by
        dsimp only [x]; split_ifs
        · exact hdyz
        · exact vd_zero R
      simp only [this, mul_zero, Finset.sum_const_zero, smul_zero, add_zero])
  rw [hCdeg] at hyM hyd
  rw [hCf] at hyL
  rw [hCδ] at hyd
  have hspec : ∀ (p : PredRelIdx) (b : Fin 8) (d : ℤ), (predRelTotal R D H).f p = eV R b →
      -1 - (predRelTotal R D H).deg p = d → VSpec R b 4 d (y p ()) := fun p b d hb hd ↦
    ⟨hb ▸ hyL p (), hyR () (eV R 4) (fun q ↦ by
      dsimp only [x]; split_ifs
      · exact hyz.right
      · exact zero_mul _) p, by
      have := hyM p ()
      rwa [show (0 : ℤ) - 1 + 0 - (predRelTotal R D H).deg p = d from by rw [← hd]; ring] at this⟩
  have hrow : ∀ p : PredRelIdx, predRelRow R D H (AddMonoidHom.id _) (fun q ↦ y q ()) p +
      (((predRelTotal R D H).deg p).negOnePow : ℤ) • (vAlg R).d (y p ()) =
        if p = relP0 1 then -(p1V R (yP R) * z) else 0 := fun p ↦ by
    have h := hyd p ()
    simp only [mul_zero, Finset.sum_const_zero, smul_zero, add_zero] at h
    exact h
  -- the cells of the correction
  let e1 : Fin 2 → R0Idx → (vAlg R).A := fun a r ↦ y (relT a r) ()
  let e0 : Fin 3 → PredRm1Idx → (vAlg R).A := fun a p ↦ y (relM a p) ()
  have he1 : ∀ a r, VSpec R r.1.base 4 (-1 - r.1.deg) (e1 a r) := fun a r ↦
    hspec _ _ _ rfl (by
      rw [show (predRelTotal R D H).deg (relT a r) = 0 + r.1.deg from by fin_cases a <;> rfl]; ring)
  have he0 : ∀ a p, VSpec R p.base 4 (-2 - p.deg) (e0 a p) := fun a p ↦
    hspec _ _ _ rfl (by
      rw [show (predRelTotal R D H).deg (relM a p) = 1 + p.deg from by fin_cases a <;> rfl]; ring)
  have hye : VSpec R 1 4 (-2) (y relP1 ()) := hspec _ _ _ rfl rfl
  have hyp : ∀ a, VSpec R 0 4 (-3) (y (relP0 a) ()) := fun a ↦
    hspec _ _ _ rfl (by fin_cases a <;> rfl)
  have hT : ∀ a r, (∑ s : R0Idx, p1PredDelta R D r.1 s.1 * e1 a s) +
      ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (e1 a r) = 0 := fun a r ↦ by
    have h := hrow (relT a r)
    rw [predRelRow_T, show (predRelTotal R D H).deg (relT a r) = r.1.deg from by
      fin_cases a <;> exact zero_add _, ite_eq_right (fun h ↦ by
        have := congrArg (fun p : PredRelIdx ↦ p.1.2) h; cases this)] at h
    exact h
  have hM : ∀ a p, (∑ q : PredRm1Idx, predRm1Delta R D p q * e0 a q) +
      ((p.deg).negOnePow : ℤ) • (vAlg R).d (e0 a p) = relKron (fun q ↦ y q ()) a p := fun a p ↦ by
    have h := hrow (relM a p)
    rw [predRelRow_M R D H _ _ (fun b i ↦ (he1 b i).left), show (predRelTotal R D H).deg (relM a p) = 1 + p.deg from by
      fin_cases a <;> rfl, ite_eq_right (fun h ↦ by
        have := congrArg (fun p : PredRelIdx ↦ p.1.2) h; cases this),
      Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul, neg_smul] at h
    exact (fun {M : Type} [AddCommGroup M] {a b c : M} (h' : -a + b + -c = 0) ↦
      (eq_of_sub_eq_zero (by rw [← neg_eq_zero, ← h']; abel) : a + c = b)) h
  have hP1 : (vAlg R).d (y relP1 ()) = ∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * e1 0 r := by
    have h := hrow relP1
    rw [predRelRow_P1, show (((predRelTotal R D H).deg relP1).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul,
      ite_eq_right (fun h ↦ by
        have := congrArg (fun p : PredRelIdx ↦ p.1.2) h; cases this)] at h
    exact (eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h)).symm
  have hP0 := hrow (relP0 0)
  have hP0' := hrow (relP0 1)
  rw [predRelRow_P0_0, show (((predRelTotal R D H).deg (relP0 0)).negOnePow : ℤ) = 1 from rfl, one_zsmul,
    ite_eq_right (by decide)] at hP0
  rw [predRelRow_P0_1, show (((predRelTotal R D H).deg (relP0 1)).negOnePow : ℤ) = 1 from rfl, one_zsmul,
    ite_eq_left rfl] at hP0'
  simp only [AddMonoidHom.id_apply, mul_assoc, ← Finset.mul_sum] at hP0 hP0'
  let k1 : Fin 3 → R0Idx → (vAlg R).A := fun k r ↦ match k with | 0 => e1 0 r | 1 => e1 1 r | 2 => 0
  let k0 : Fin 4 → PredRm1Idx → (vAlg R).A := fun k p ↦
    match k with | 0 => e0 0 p | 1 => e0 1 p | 2 => e0 2 p | 3 => 0
  have hk1 : ∀ k r, VSpec R r.1.base 4 (-1 - r.1.deg) (k1 k r) := fun k r ↦ by
    fin_cases k
    exacts [he1 0 r, he1 1 r, VSpec.zero]
  have hk0 : ∀ k p, VSpec R p.base 4 (-2 - p.deg) (k0 k p) := fun k p ↦ by
    fin_cases k
    exacts [he0 0 p, he0 1 p, he0 2 p, VSpec.zero]
  have hdk1 : ∀ k r, (∑ s : R0Idx, p1PredDelta R D r.1 s.1 * k1 k s) +
      ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (k1 k r) = 0 := fun k r ↦ by
    fin_cases k
    · exact hT 0 r
    · exact hT 1 r
    · simp only [k1, mul_zero, Finset.sum_const_zero, vd_zero, smul_zero, add_zero]
  have hdk0 : ∀ k p, (∑ q : PredRm1Idx, predRm1Delta R D p q * k0 k q) +
      ((p.deg).negOnePow : ℤ) • (vAlg R).d (k0 k p) = cmpKron R k1 k p := fun k p ↦ by
    fin_cases k
    · exact (hM 0 p).trans (by rcases p with _ | _ | _ <;> rfl)
    · exact (hM 1 p).trans (by rcases p with _ | _ | _ <;> rfl)
    · exact (hM 2 p).trans (by
        rcases p with _ | _ | _
        · rfl
        · exact (neg_zero (G := (vAlg R).A)).symm
        · rfl)
    · simp only [k0, mul_zero, Finset.sum_const_zero, vd_zero, smul_zero, add_zero]
      rcases p with _ | _ | _ <;> rfl
  have hkron : ∀ k p, cmpKron R (fun k r ↦ G.g1 k r + k1 k r) k p =
      cmpKron R G.g1 k p + cmpKron R k1 k p := fun k p ↦ by
    fin_cases k <;> rcases p with r | r | j <;> first
      | rfl
      | exact (add_zero (0 : (vAlg R).A)).symm
      | exact neg_add _ _
  let G' : PredGammaData R D H N U :=
    { g1 := fun k r ↦ G.g1 k r + k1 k r
      g0 := fun k p ↦ G.g0 k p + k0 k p
      g1_spec := fun k r ↦ (G.g1_spec k r).add (hk1 k r)
      g0_spec := fun k p ↦ (G.g0_spec k p).add (hk0 k p)
      d_g1 := fun k r ↦ by
        simp only [mul_add, Finset.sum_add_distrib, vd_add, smul_add]
        exact (add_add_add_comm _ _ _ _).trans
          ((congrArg₂ (· + ·) (G.d_g1 k r) (hdk1 k r)).trans (add_zero _))
      d_g0 := fun k p ↦ by
        simp only [mul_add, Finset.sum_add_distrib, vd_add, smul_add]
        rw [hkron]
        exact (add_add_add_comm _ _ _ _).trans
          ((congrArg₂ (· + ·) (G.d_g0 k p) (hdk0 k p)).trans (add_assoc _ _ _))
      g1_two := fun r ↦ (add_zero _).trans (G.g1_two r)
      g0_three := fun p ↦ (add_zero _).trans (G.g0_three p) }
  have hc1 : T1 + ∑ p : PredRm1Idx, eH0 R D H p * G'.g0 2 p =
      GN.c1 1 + (z + ∑ p : PredRm1Idx, eH0 R D H p * e0 2 p) := by
    change T1 + ∑ p : PredRm1Idx, eH0 R D H p * (G.g0 2 p + e0 2 p) = _
    simp only [mul_add, Finset.sum_add_distrib, z, s]; abel
  let GN' : PredGammaNorm R D H N G' :=
    { c1 := fun k ↦ match k with
        | 0 => GN.c1 0 + y relP1 ()
        | 1 => T1 + ∑ p : PredRm1Idx, eH0 R D H p * G'.g0 2 p
      c0 := fun k ↦ match k with
        | 0 => GN.c0 0 + y (relP0 0) ()
        | 1 => GN.c0 1 + y (relP0 1) ()
        | 2 => T0
      c1_spec := fun k ↦ by
        fin_cases k
        · exact (GN.c1_spec 0).add hye
        · have h : ∀ p, VSpec R 1 4 (-2) (eH0 R D H p * e0 2 p) := fun p ↦
            ((eH0_spec R D H p).mul (he0 2 p)).cast_deg (by ring)
          have h' : VSpec R 1 4 (-2) (∑ p : PredRm1Idx, eH0 R D H p * e0 2 p) :=
            ⟨by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ (h p).left,
              by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ (h p).right,
              Submodule.sum_mem _ fun p _ ↦ (h p).mem⟩
          change VSpec R 1 4 (-2) (T1 + ∑ p : PredRm1Idx, eH0 R D H p * G'.g0 2 p)
          rw [hc1]
          exact (GN.c1_spec 1).add (hz.add h')
      c0_spec := fun k ↦ by
        fin_cases k
        · exact (GN.c0_spec 0).add (hyp 0)
        · exact (GN.c0_spec 1).add (hyp 1)
        · exact hT0
      d_c1 := fun k ↦ by
        fin_cases k
        · change (vAlg R).d (GN.c1 0 + y relP1 ()) =
            (∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * (G.g1 0 r + e1 0 r)) -
              (cmpFP1 R D H N 0 - cmpGP1 R D H 0)
          have h := GN.d_c1 0
          rw [show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl] at h
          rw [vd_add, h, hP1]
          simp only [mul_add, Finset.sum_add_distrib]; abel
        · change (vAlg R).d (T1 + ∑ p : PredRm1Idx, eH0 R D H p * G'.g0 2 p) =
            (∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * G'.g1 1 r) -
              (cmpFP1 R D H N 1 - cmpGP1 R D H 1)
          rw [vd_add, hd1, d_eH0_g0 R D H N U G', predInfC1]; abel
      d_c0 := fun k ↦ by
        fin_cases k
        · have h := GN.d_c0 0
          change (vAlg R).d (GN.c0 0) + (p1V R (xP R) * (∑ p : PredRm1Idx, eH0 R D H p * G.g0 0 p) +
            (-(p1V R (yP R) * GN.c1 0) + ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * G.g1 0 r)) =
              cmpFP0 R D H N 0 - cmpGP0 R D H 0 at h
          change (vAlg R).d (GN.c0 0 + y (relP0 0) ()) +
            (p1V R (xP R) * (∑ p : PredRm1Idx, eH0 R D H p * (G.g0 0 p + e0 0 p)) +
            (-(p1V R (yP R) * (GN.c1 0 + y relP1 ())) +
              ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * (G.g1 0 r + e1 0 r))) =
              cmpFP0 R D H N 0 - cmpGP0 R D H 0
          refine Eq.trans ?_ ((congrArg₂ (· + ·) h hP0).trans (add_zero _))
          simp only [mul_add, Finset.sum_add_distrib, vd_add, e0, e1]; abel
        · have h := GN.d_c0 1
          change (vAlg R).d (GN.c0 1) + (p1V R (xP R) * (∑ p : PredRm1Idx, eH0 R D H p * G.g0 1 p) +
            (-(p1V R (xP R) * GN.c1 0) + p1V R (yP R) * GN.c1 1 -
              ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * G.g1 1 r)) =
              cmpFP0 R D H N 1 - cmpGP0 R D H 1 at h
          change (vAlg R).d (GN.c0 1 + y (relP0 1) ()) +
            (p1V R (xP R) * (∑ p : PredRm1Idx, eH0 R D H p * (G.g0 1 p + e0 1 p)) +
            (-(p1V R (xP R) * (GN.c1 0 + y relP1 ())) +
              p1V R (yP R) * (T1 + ∑ p : PredRm1Idx, eH0 R D H p * G'.g0 2 p) -
              ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * (G.g1 1 r + e1 1 r))) =
              cmpFP0 R D H N 1 - cmpGP0 R D H 1
          rw [hc1]
          refine Eq.trans ?_ ((congrArg₂ (· + ·) h (eq_neg_iff_add_eq_zero.mp hP0')).trans (add_zero _))
          simp only [mul_add, Finset.sum_add_distrib, vd_add, e0, e1]; abel
        · change (vAlg R).d T0 + (p1V R (xP R) * (∑ p : PredRm1Idx, eH0 R D H p * G'.g0 2 p) +
            (-(p1V R (xP R) * (T1 + ∑ p : PredRm1Idx, eH0 R D H p * G'.g0 2 p)) +
              p1V R (yP R) * (∑ p : PredRm1Idx, eH0 R D H p * G'.g0 3 p) -
              ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * G'.g1 2 r)) =
              cmpFP0 R D H N 2 - cmpGP0 R D H 2
          rw [Finset.sum_congr rfl fun r _ ↦ congrArg (pVal R (predH1 R D H) .p1r r.1 * ·) (G'.g1_two r),
            Finset.sum_congr rfl fun p _ ↦ congrArg (eH0 R D H p * ·) (G'.g0_three p),
            hd0, predInfC0, mul_add]
          abel }
  exact ⟨G', GN', rfl, rfl⟩

end IntegralARC.ProjectiveLine
