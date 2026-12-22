/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Tables.NuInfData
public import IntegralARC.Kernel.DrinContr

/-! # Factorization of `ν` at infinity in the subalgebra without `rel6`

The elements `dInf, lam3, lam2, mu2, mu0` of `PredNuInfData` are constructed over `p1LocV R withPin`
for both values of `withPin`, inside every subalgebra that contains the labels other than `rel6` and
the Drinfeld generators. -/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded IntegralARC.Lift IntegralARC.Kernel
  IntegralARC.Kernel.LetterSys IntegralARC.Tables
open scoped BigOperators

variable (R : Type) [CommRing R] (withPin : Bool)

/-- The contraction of the `k`-th test by the Drinfeld generators. -/
abbrev vContr (k : Fin 10 ⊕ Fin 2) :=
  @DrinSolution.contr R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10 ⊕ Fin 2)
    (p1TestsV R withPin) (p1LocV R withPin) (p1LocVHom R withPin)
    (@drinSelf R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10 ⊕ Fin 2) (p1TestsV R withPin)) k

/-- The labels other than `rel6` in `p1LocV R withPin`. -/
abbrev vLab0 : ℕ → (p1LocV R withPin).A := L0.rho R withPin (p1LocV R withPin) (p1LocVHom R withPin)

private lemma below_T05 : ∀ i j : Fin 5, below 120 (T05.L (i * 5 + j)) = true := by decide +kernel
private lemma v_T05 : ∀ i : Fin 5, T05.v i < 120 := by decide +kernel

set_option maxRecDepth 100000 in
theorem exists_nuInfTable : ∃ ρ : ℕ → (p1LocV R withPin).A, (∀ a < 120, ρ a = vLab0 R withPin a) ∧
    NI.S.Good ρ 137 ∧ ρ 133 = WordPoly.eval ρ NI.P2 ∧ ρ 134 = WordPoly.eval ρ NI.P3 ∧
    ρ 135 = WordPoly.eval ρ NI.P4 ∧ ∀ A : Subalgebra R (p1LocV R withPin).A, (∀ a < 120, vLab0 R withPin a ∈ A) →
      (∀ k a b, (vContr R withPin k).H a b ∈ A) → ∀ a < 137, ρ a ∈ A := by
  have h0 : NI.S.Good (vLab0 R withPin) 120 := (L0.good R withPin _ (p1LocVHom R withPin)).congr NI.agree
  obtain ⟨ρ1, e1, g1, m1⟩ := h0.extend_col' (Nat.zero_le _) (free_relBound _ _ _ _) NI.closed120 NI.K0 NI.chk0
    (vContr R withPin (.inl 6)) (fun i ↦ T06.deg_eq R withPin _ (p1LocVHom R withPin) i)
    (fun i ↦ T06.v_eq R withPin _ (p1LocVHom R withPin) i)
    (fun i j ↦ T06.L_eq R withPin _ (p1LocVHom R withPin) i j)
  have L5 : ∀ i j : Fin 5, (vContr R withPin (.inl 5)).δ i j = WordPoly.eval ρ1 (NI.K1.L i j) := fun i j ↦ by
    refine (T05.L_eq R withPin _ (p1LocVHom R withPin) i j).trans (eval_congr e1 _ (below_T05 i j)).symm
  have v5 : ∀ i : Fin 5, (vContr R withPin (.inl 5)).f i = ρ1 (NI.K1.lc i) := fun i ↦ by
    refine (T05.v_eq R withPin _ (p1LocVHom R withPin) i).trans (e1 _ (v_T05 i)).symm
  obtain ⟨ρ2, e2, g2, m2⟩ := g1.extend_col' (Nat.zero_le _) (free_relBound _ _ _ _) NI.closed128 NI.K1 NI.chk1
    (vContr R withPin (.inl 5)) (fun i ↦ T05.deg_eq R withPin _ (p1LocVHom R withPin) i) v5 L5
  obtain ⟨ρ3, e3, v3, g3⟩ := g2.extend_def (Nat.zero_le _) (free_relBound _ _ _ _) NI.closed133 64 NI.P2 NI.chk2
  obtain ⟨ρ4, e4, v4, g4⟩ := g3.extend_def (Nat.zero_le _) (free_relBound _ _ _ _) NI.closed134 64 NI.P3 NI.chk3
  obtain ⟨ρ5, e5, v5, g5⟩ := g4.extend_def (Nat.zero_le _) (free_relBound _ _ _ _) NI.closed135 64 NI.P4 NI.chk4
  obtain ⟨ρ6, e6, v6, g6⟩ := g5.extend_def (Nat.zero_le _) (free_relBound _ _ _ _) NI.closed136 64 NI.P5 NI.chk5
  replace e3 : ∀ a < 133, ρ3 a = ρ2 a := e3
  replace e4 : ∀ a < 134, ρ4 a = ρ3 a := e4
  replace e5 : ∀ a < 135, ρ5 a = ρ4 a := e5
  replace e6 : ∀ a < 136, ρ6 a = ρ5 a := e6
  have b3 : below 133 NI.P2 = true := by decide +kernel
  have b4 : below 134 NI.P3 = true := by decide +kernel
  have b5 : below 135 NI.P4 = true := by decide +kernel
  refine ⟨ρ6, fun a ha ↦ ?_, g6, ?_, ?_, ?_, fun A hl hh ↦ ?_⟩
  · rw [e6 a (by omega), e5 a (by omega), e4 a (by omega), e3 a (by omega), e2 a (by change a < 128; omega), e1 a ha]
  · rw [e6 133 (by omega), e5 133 (by omega), e4 133 (by omega)]
    refine v3.trans (eval_congr (fun a ha ↦ ?_) _ b3).symm
    rw [e6 a (by omega), e5 a (by omega), e4 a (by omega), e3 a ha]
  · rw [e6 134 (by omega), e5 134 (by omega)]
    refine v4.trans (eval_congr (fun a ha ↦ ?_) _ b4).symm
    rw [e6 a (by omega), e5 a (by omega), e4 a ha]
  · rw [e6 135 (by omega)]
    refine v5.trans (eval_congr (fun a ha ↦ ?_) _ b5).symm
    rw [e6 a (by omega), e5 a ha]
  · have step : ∀ (n : ℕ) (ρ ρ' : ℕ → (p1LocV R withPin).A) (p : WordPoly.Poly), (∀ a < n, ρ' a = ρ a) →
        ρ' n = WordPoly.eval ρ p → below n p = true → (∀ a < n, ρ a ∈ A) → ∀ a < n + 1, ρ' a ∈ A :=
      fun n ρ ρ' p h1 h2 h3 h4 a ha ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h5 | rfl
        · rw [h1 a h5]; exact h4 a h5
        · rw [h2]; exact Good.eval_mem_subalgebra A h3 h4
    exact step 136 _ _ _ e6 v6 (by decide +kernel) <| step 135 _ _ _ e5 v5 (by decide +kernel) <|
      step 134 _ _ _ e4 v4 (by decide +kernel) <| step 133 _ _ _ e3 v3 (by decide +kernel) <|
      m2 A (m1 A hl (hh (.inl 6))) (hh (.inl 5))

/-- The image of a path in `p1LocV R withPin`. -/
abbrev qV (x : pathAlgebra R (P1V withPin)) : (p1LocV R withPin).A := (p1LocVHom R withPin).toAlgebraHom x

lemma qV_sub (x y : pathAlgebra R (P1V withPin)) : qV R withPin (x - y) = qV R withPin x - qV R withPin y :=
  (p1LocVHom R withPin).toAlgebraHom.map_sub x y
lemma qV_mul (x y : pathAlgebra R (P1V withPin)) : qV R withPin (x * y) = qV R withPin x * qV R withPin y :=
  (p1LocVHom R withPin).toAlgebraHom.map_mul x y

/-- Vertices and degree of an element of `p1LocV R withPin`. -/
structure QVSpec (j i : Fin 8) (d : ℤ) (x : (p1LocV R withPin).A) : Prop where
  left : qV R withPin (eP1 R j) * x = x
  right : x * qV R withPin (eP1 R i) = x
  mem : x ∈ (p1LocV R withPin).grading d

/-- The elements `dInf, lam3, lam2, mu2, mu0` over `p1LocV R withPin`. -/
structure NuInfVal : Type where
  dInf : (p1LocV R withPin).A
  lam3 : (p1LocV R withPin).A
  lam2 : (p1LocV R withPin).A
  mu2 : (p1LocV R withPin).A
  mu0 : (p1LocV R withPin).A
  dInf_spec : QVSpec R withPin 4 4 0 dInf
  lam3_spec : QVSpec R withPin 3 4 (-1) lam3
  lam2_spec : QVSpec R withPin 2 4 (-2) lam2
  mu2_spec : QVSpec R withPin 1 4 (-2) mu2
  mu0_spec : QVSpec R withPin 0 4 (-3) mu0
  d_dInf : (p1LocV R withPin).d dInf = 0
  d_lam3 : (p1LocV R withPin).d lam3 = qV R withPin (av R 2) - qV R withPin (ac R 3) * dInf
  d_lam2 : (p1LocV R withPin).d lam2 =
    qV R withPin (avR R 3) - qV R withPin (acR R 4) * dInf - qV R withPin (xR R) * lam3
  d_mu2 : (p1LocV R withPin).d mu2 = qV R withPin (ar3 R 1 - ah1 R * avR R 2) -
    qV R withPin (ah1 R * yR R) * lam3 - qV R withPin (tri1Beta R 3) * dInf
  d_mu0 : (p1LocV R withPin).d mu0 = qV R withPin (pA R (.rel3S 2) rfl) - qV R withPin (xP R) * mu2 +
    qV R withPin (yP R * ah1 R) * lam2 + qV R withPin (ah0 R) * lam3 - qV R withPin (tri1Gamma R 3) * dInf

/-- A subalgebra contains the five elements. -/
structure NuInfVal.In {R : Type} [CommRing R] {withPin : Bool} (I : NuInfVal R withPin)
    (A : Subalgebra R (p1LocV R withPin).A) : Prop where
  dInf : I.dInf ∈ A
  lam3 : I.lam3 ∈ A
  lam2 : I.lam2 ∈ A
  mu2 : I.mu2 ∈ A
  mu0 : I.mu0 ∈ A

/-- The labels `rel6` and `rel6S`. -/
def P1Label.isRel6 : P1Label → Bool
  | .rel6 _ => true
  | .rel6S _ => true
  | _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- The elements at infinity exist, and lie in every subalgebra that contains the vertices, the
labels other than `rel6, rel6S, η` and the Drinfeld generators. -/
theorem exists_nuInfVal : ∃ I : NuInfVal R withPin, ∀ A : Subalgebra R (p1LocV R withPin).A,
    (∀ v, qV R withPin (eP1 R v) ∈ A) →
    (∀ l (hl : l.isPin = false), l.isRel6 = false → qV R withPin (pA R l hl) ∈ A) →
    (∀ k a b, (vContr R withPin k).H a b ∈ A) → I.In A := by
  obtain ⟨ρ, h0, g, h3, h4, h5, hA⟩ := exists_nuInfTable R withPin
  have q30 : qV R withPin (av R 2) = ρ 30 := (h0 30 (by decide)).symm
  have q46 : qV R withPin (ac R 3) = ρ 46 := (h0 46 (by decide)).symm
  have q42 : qV R withPin (avR R 3) = ρ 42 := (h0 42 (by decide)).symm
  have q51 : qV R withPin (acR R 4) = ρ 51 := (h0 51 (by decide)).symm
  have q11 : qV R withPin (xR R) = ρ 11 := (h0 11 (by decide)).symm
  have q94 : qV R withPin (ar3 R 1) = ρ 94 := (h0 94 (by decide)).symm
  have q14 : qV R withPin (ah1 R) = ρ 14 := (h0 14 (by decide)).symm
  have q41 : qV R withPin (avR R 2) = ρ 41 := (h0 41 (by decide)).symm
  have q10 : qV R withPin (yR R) = ρ 10 := (h0 10 (by decide)).symm
  have q86 : qV R withPin (ar1 R 2) = ρ 86 := (h0 86 (by decide)).symm
  have q50 : qV R withPin (acR R 3) = ρ 50 := (h0 50 (by decide)).symm
  have q97 : qV R withPin (pA R (.rel3S 2) rfl) = ρ 97 := (h0 97 (by decide)).symm
  have q9 : qV R withPin (xP R) = ρ 9 := (h0 9 (by decide)).symm
  have q8 : qV R withPin (yP R) = ρ 8 := (h0 8 (by decide)).symm
  have q15 : qV R withPin (ah0 R) = ρ 15 := (h0 15 (by decide)).symm
  have q90 : qV R withPin (pA R (.rel1S 3) rfl) = ρ 90 := (h0 90 (by decide)).symm
  have d127 : (p1LocV R withPin).d (ρ 127) = WordPoly.eval ρ [] := g.d 127 (by decide)
  have d133 : (p1LocV R withPin).d (ρ 133) = WordPoly.eval ρ [(1, [30]), (-1, [46, 127])] := g.d 133 (by decide)
  have d134 : (p1LocV R withPin).d (ρ 134) = WordPoly.eval ρ [(1, [42]), (1, [11, 123]), (-1, [51, 127]), (1, [11, 43, 130]), (1, [11, 44, 131]), (1, [11, 45, 132])] := g.d 134 (by decide)
  have d135 : (p1LocV R withPin).d (ρ 135) = WordPoly.eval ρ [(1, [94]), (-1, [14, 41]), (-1, [86, 127]), (1, [14, 10, 123]), (1, [14, 50, 127]), (1, [14, 10, 43, 130]), (1, [14, 10, 44, 131]), (1, [14, 10, 45, 132])] := g.d 135 (by decide)
  have d136 : (p1LocV R withPin).d (ρ 136) = WordPoly.eval ρ [(1, [97]), (1, [9, 122]), (-1, [15, 123]), (-1, [90, 127]), (-1, [8, 14, 129]), (-1, [9, 84, 131]), (-1, [9, 85, 132]), (-1, [15, 43, 130]), (-1, [15, 44, 131]), (-1, [15, 45, 132]), (-1, [9, 14, 47, 130]), (1, [9, 14, 48, 131]), (1, [9, 14, 49, 132])] := g.d 136 (by decide)
  replace h3 : ρ 133 = WordPoly.eval ρ [(-1, [123]), (-1, [43, 130]), (-1, [44, 131]), (-1, [45, 132])] := h3
  replace h4 : ρ 134 = WordPoly.eval ρ [(-1, [129])] := h4
  replace h5 : ρ 135 = WordPoly.eval ρ [(-1, [122]), (1, [84, 131]), (1, [85, 132]), (1, [14, 47, 130]), (-1, [14, 48, 131]), (-1, [14, 49, 132])] := h5
  simp only [WordPoly.eval_cons, WordPoly.eval_nil, WordPoly.evalW_cons, WordPoly.evalW_nil, mul_one,
    one_zsmul, neg_one_zsmul, add_zero] at d127 d133 d134 d135 d136 h3 h4 h5
  have v : ∀ i : Fin 8, qV R withPin (eP1 R i) = ρ i := fun i ↦ by
    have : ∀ i : Fin 8, qV R withPin (eP1 R i) = vLab0 R withPin i := by intro i; fin_cases i <;> rfl
    exact (this i).trans (h0 i (by omega)).symm
  refine ⟨{ dInf := ρ 127, lam3 := ρ 133, lam2 := ρ 134, mu2 := ρ 135, mu0 := ρ 136
            dInf_spec := ⟨(congrArg (· * ρ 127) (v 4)).trans (g.left 127 (by decide)), (congrArg (ρ 127 * ·) (v 4)).trans (g.right 127 (by decide)), g.mem 127 (by decide)⟩
            lam3_spec := ⟨(congrArg (· * ρ 133) (v 3)).trans (g.left 133 (by decide)), (congrArg (ρ 133 * ·) (v 4)).trans (g.right 133 (by decide)), g.mem 133 (by decide)⟩
            lam2_spec := ⟨(congrArg (· * ρ 134) (v 2)).trans (g.left 134 (by decide)), (congrArg (ρ 134 * ·) (v 4)).trans (g.right 134 (by decide)), g.mem 134 (by decide)⟩
            mu2_spec := ⟨(congrArg (· * ρ 135) (v 1)).trans (g.left 135 (by decide)), (congrArg (ρ 135 * ·) (v 4)).trans (g.right 135 (by decide)), g.mem 135 (by decide)⟩
            mu0_spec := ⟨(congrArg (· * ρ 136) (v 0)).trans (g.left 136 (by decide)), (congrArg (ρ 136 * ·) (v 4)).trans (g.right 136 (by decide)), g.mem 136 (by decide)⟩
            d_dInf := d127, d_lam3 := ?_, d_lam2 := ?_, d_mu2 := ?_, d_mu0 := ?_ }, fun A hv hl hh ↦ ?_⟩
  · rw [q30, q46, d133]; abel
  · rw [q42, q51, q11, d134, h3]; noncomm_ring
  · dsimp only [tri1Beta]
    rw [qV_sub, qV_sub, qV_mul, qV_mul, qV_mul, q94, q14, q41, q10, q86, q50, d135, h3]; noncomm_ring
  · dsimp only [tri1Gamma]
    rw [qV_mul, q97, q9, q8, q14, q15, q90, d136, h3, h4, h5]; noncomm_ring
  · have hm := hA A (fun a ha ↦ ?_) hh
    · exact ⟨hm _ (by decide), hm _ (by decide), hm _ (by decide), hm _ (by decide), hm _ (by decide)⟩
    · interval_cases a
      iterate 8 exact hv _
      all_goals exact hl _ rfl rfl

end IntegralARC.ProjectiveLine
