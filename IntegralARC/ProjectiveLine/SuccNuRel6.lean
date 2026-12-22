/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccNuMap
public import IntegralARC.ProjectiveLine.SuccRel3
public import IntegralARC.ProjectiveLine.SuccPin
public import IntegralARC.ProjectiveLine.SuccBaseHom

/-! # Homotopy `γ : ν' ∘ j ≈ X ∘ ν`, successor `rel6'`, and pin-forgetting

Given `(ν', ν'R, rel3', rel3'S) : SuccNuRel3Data R withPin` over `p1LocU R withPin`, defines:
1. The composite `R(-1) → E` components `nuJ1`, `nuJ0`, `nuJX`, `nuJY`, `nuJ0Tot` of `ν' ∘ j`,
   together with the shifted original components `xNu1`, `xNu0` of `X ∘ ν`, their degrees,
   idempotent cuts, and exact differential equations (`d_nuJ1`, `d_nuJ0Tot`, `d_xNu0`).
2. `SuccGammaData R withPin D`, packaging the chain homotopy `γ = (g1, g0) : ν' ∘ j ≈ X ∘ ν`
   over `p1LocU R withPin`.
3. `mkSuccNuFull`, assembling `rel6'` and `rel6'S` (each split into an explicit `ν`-free `SMat`
   base plus a `γ`-correction) to produce `SuccNuFullData R withPin`.
4. `succNuFullForget`, pushing `SuccNuFullData R false` forward along `p1SuccForgetAlg R` to
   `SuccNuFullData R true`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

section NuJAndXNu

variable (R : Type) [CommRing R] {withPin : Bool}

lemma p1U_mul (x y : pathAlgebra R (P1V withPin)) :
    p1U R (x * y) = p1U R x * p1U R y :=
  (p1LocUHom R withPin).toAlgebraHom.map_mul x y

private lemma p1U_add (x y : pathAlgebra R (P1V withPin)) :
    p1U R (x + y) = p1U R x + p1U R y :=
  (p1LocUHom R withPin).toAlgebraHom.map_add x y

private lemma p1U_sub (x y : pathAlgebra R (P1V withPin)) :
    p1U R (x - y) = p1U R x - p1U R y :=
  (p1LocUHom R withPin).toAlgebraHom.map_sub x y

private lemma p1U_neg (x : pathAlgebra R (P1V withPin)) :
    p1U R (-x) = -p1U R x :=
  (p1LocUHom R withPin).toAlgebraHom.map_neg x

private lemma p1U_zero : p1U (withPin := withPin) R 0 = 0 :=
  (p1LocUHom R withPin).toAlgebraHom.map_zero

private lemma p1U_zsmul (z : ℤ) (x : pathAlgebra R (P1V withPin)) :
    p1U R (z • x) = z • p1U R x :=
  map_zsmul (p1LocUHom R withPin).toAlgebraHom z x

private lemma p1U_sum {α : Type*} (s : Finset α) (g : α → pathAlgebra R (P1V withPin)) :
    p1U R (∑ a ∈ s, g a) = ∑ a ∈ s, p1U R (g a) :=
  map_sum (p1LocUHom R withPin).toAlgebraHom g s

private lemma p1U_d (x : pathAlgebra R (P1V withPin)) :
    (p1LocU R withPin).d (p1U R x) = p1U R (dP1 R x) :=
  ((p1LocUHom R withPin).map_d x).symm

lemma p1U_mem {q : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : x ∈ gradeBy R (p1DiagDeg (withPin := withPin)) q) :
    p1U R x ∈ (p1LocU R withPin).grading q :=
  (p1LocUHom R withPin).map_grading q x hx

private lemma c0_av' (k : Fin 3) : Closed0 (withPin := withPin) R 3 4 (av R k) :=
  Closed0.ofLabel R (.abv 2 k) rfl rfl rfl

lemma val_u_zero (l i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) 0 l i = 0 := rfl

lemma val_u_sub (M N : SMatU R withPin) (l i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) (M - N) l i =
      TwistEnd.val (p1SuccDataU R withPin) M l i - TwistEnd.val (p1SuccDataU R withPin) N l i := rfl

private lemma np_0' : ((0 : ℤ).negOnePow : ℤ) = 1 := by decide
private lemma np_m1' : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
private lemma np_sq (z : ℤ) : (z.negOnePow : ℤ) * (z.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- Degree-`0` `R(-1)₁ → E` component of `ν' ∘ j`. -/
def nuJ1 {R : Type} [CommRing R] {withPin : Bool}
    (D : SuccNuRel3Data R withPin) (k : Fin 3) : (p1LocU R withPin).A :=
  ∑ l : SuccIdx, p1U R (rm1J1 R l) * TwistEnd.val _ (D.nu k) l .e

/-- Degree-`-1` `R(-1)₀ → E` component `ν'R ∘ j₀` of `ν' ∘ j`. -/
def nuJ0 {R : Type} [CommRing R] {withPin : Bool}
    (D : SuccNuRel3Data R withPin) (k : Fin 4) (a : Fin 3) : (p1LocU R withPin).A :=
  ∑ l : SuccIdx, p1U R (rm1J0 R a l) * TwistEnd.val _ (D.nuR k) l .e

/-- Degree-`-1` `R(-1)₀ → E` component `ν' ∘ j_X` of `ν' ∘ j`. -/
def nuJX {R : Type} [CommRing R] {withPin : Bool}
    (D : SuccNuRel3Data R withPin) (k : Fin 3) (a : Fin 3) : (p1LocU R withPin).A :=
  ∑ l : SuccIdx, p1U R (rm1JX R a l) * TwistEnd.val _ (D.nu k) l .e

/-- Degree-`-1` `R(-1)₀ → E` component `ν' ∘ j_Y` of `ν' ∘ j`. -/
def nuJY {R : Type} [CommRing R] {withPin : Bool}
    (D : SuccNuRel3Data R withPin) (k : Fin 3) (a : Fin 3) : (p1LocU R withPin).A :=
  ∑ l : SuccIdx, p1U R (rm1JY R a l) * TwistEnd.val _ (D.nu k) l .e

/-- Total `R(-1)₀ → E` component of `ν' ∘ j` (matching `d_xNu0` and `d_rel6S_0..4`). -/
def nuJ0Tot {R : Type} [CommRing R] {withPin : Bool}
    (D : SuccNuRel3Data R withPin) (k : Fin 4) (a : Fin 3) : (p1LocU R withPin).A :=
  match k.1 with
  | 0 => nuJ0 D 0 a - nuJY D 0 a
  | 1 => nuJ0 D 1 a - nuJX D 0 a + nuJY D 1 a
  | 2 => nuJ0 D 2 a - nuJX D 1 a + nuJY D 2 a
  | _ => nuJ0 D 3 a - nuJX D 2 a

/-- `R(-1)₁ → E` component of `X ∘ ν` (`xR * ν_k`, deg `0`, `4 ⟶ 2`). -/
def xNu1 (k : Fin 3) : pathAlgebra R (P1V withPin) :=
  xR R * av R k

/-- `R(-1)₀ → E` component of `X ∘ ν` (matching `d_xNu0` and `d_rel6S_0..4`). -/
def xNu0 (k : Fin 4) (a : Fin 3) : pathAlgebra R (P1V withPin) :=
  match k.1, a.1 with
  | 0, 0 => avR R 0
  | 0, 2 => -av R 0
  | 1, 0 => avR R 1
  | 1, 2 => av R 1
  | 2, 0 => avR R 2
  | 2, 2 => av R 2
  | 3, 0 => avR R 3
  | _, _ => 0

/-- Kronecker coboundary of `xNu1` along `rm1XR0, rm1YR0` in `pathAlgebra R (P1V withPin)`. -/
def xNu0Diff (k : Fin 4) (a : Fin 3) : pathAlgebra R (P1V withPin) :=
  match k.1 with
  | 0 => rm1YR0 R a * xNu1 R 0
  | 1 => rm1XR0 R a * xNu1 R 0 - rm1YR0 R a * xNu1 R 1
  | 2 => rm1XR0 R a * xNu1 R 1 - rm1YR0 R a * xNu1 R 2
  | _ => rm1XR0 R a * xNu1 R 2

/-- Kronecker coboundary of a triple `v : Fin 3 → (p1LocU R withPin).A` along `rm1XR0, rm1YR0`. -/
def rm1KronDiff (v : Fin 3 → (p1LocU R withPin).A) (k : Fin 4) (a : Fin 3) :
    (p1LocU R withPin).A :=
  match k.1 with
  | 0 => p1U R (rm1YR0 R a) * v 0
  | 1 => p1U R (rm1XR0 R a) * v 0 - p1U R (rm1YR0 R a) * v 1
  | 2 => p1U R (rm1XR0 R a) * v 1 - p1U R (rm1YR0 R a) * v 2
  | _ => p1U R (rm1XR0 R a) * v 2

theorem xNu1_spec (k : Fin 3) :
    HasSpec (withPin := withPin) R 2 4 0 (xNu1 R k) :=
  ((c0_xR R).mul (c0_av' R k)).spec

theorem d_xNu1 (k : Fin 3) : dP1 (withPin := withPin) R (xNu1 R k) = 0 :=
  ((c0_xR R).mul (c0_av' R k)).closed

theorem xNu0_spec (k : Fin 4) (a : Fin 3) :
    HasSpec R (P1V.of withPin (rm1Base0 a)) (P1V.of withPin 4) (-1 - rm1Deg0 a) (xNu0 R k a) := by
  fin_cases k <;> fin_cases a <;> dsimp only [xNu0, rm1Base0, rm1Deg0] <;> first
    | exact HasSpec.zero R
    | exact HasSpec.ofLabel R (.abvR 2 _) rfl
    | exact (c0_av' R _).spec
    | exact (c0_av' R _).spec.neg

theorem d_xNu0 (k : Fin 4) (a : Fin 3) :
    (∑ b : Fin 3, rm1Delta0 R a b * xNu0 R k b) +
      ((rm1Deg0 a).negOnePow : ℤ) • dP1 (withPin := withPin) R (xNu0 R k a) =
    xNu0Diff R k a := by
  have he2 : ∀ j : Fin 3, eP1 (withPin := withPin) R 2 * (xR R * av R j) = xR R * av R j :=
    fun j ↦ eP1_mul_left R (xNu1_spec R j) 2
  have hv0 : dP1 (withPin := withPin) R (avR R 0) = yR R * av R 0 := dP1_pA R (.abvR 2 0) rfl
  have hv1 : dP1 (withPin := withPin) R (avR R 1) = xR R * av R 0 - yR R * av R 1 :=
    dP1_pA R (.abvR 2 1) rfl
  have hv2 : dP1 (withPin := withPin) R (avR R 2) = xR R * av R 1 - yR R * av R 2 :=
    dP1_pA R (.abvR 2 2) rfl
  have hv3 : dP1 (withPin := withPin) R (avR R 3) = xR R * av R 2 := dP1_pA R (.abvR 2 3) rfl
  fin_cases k <;> fin_cases a <;>
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      rm1Delta0, rm1Deg0, rm1XR0, rm1YR0, xNu0, xNu0Diff,
      ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (0 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 1 by decide,
      np_0', np_m1', one_smul, neg_one_zsmul, zero_mul, mul_zero, add_zero, zero_add, sub_zero,
      zero_sub, map_zero, map_neg, neg_zero, hv0, hv1, hv2, hv3, (c0_av' R _).closed,
      xNu1, he2, mul_neg, neg_mul, neg_neg] <;>
    try abel

/-! ### Generic pairing helpers for `∑ l, p1U (f l) * val M l .e` -/

private lemma val_eq_zero_of_cut4 {M : SMatU R withPin}
    (hcut : M * uOf R (sIdem R 4) = M) {l i : SuccIdx} (hi : i ≠ .e) :
    TwistEnd.val (p1SuccDataU R withPin) M l i = 0 := by
  rw [← hcut]
  change ∑ r : SuccIdx, TwistEnd.val _ M l r * p1U R (sVal R (sIdem R 4) r i) = 0
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [val_sIdem]
  have hiv : i.vert ≠ 4 := by cases i <;> first | exact (hi rfl).elim | simp [SuccIdx.vert]
  rw [ite_eq_right (fun ⟨hri, hr4⟩ ↦ hiv (hri ▸ hr4)), p1U_zero, mul_zero]

private lemma pairU_mem {v : Fin 8} {qf m q : ℤ}
    {f : SuccIdx → pathAlgebra R (P1V withPin)} {M : SMatU R withPin}
    (hf : ∀ l, HasSpec R (P1V.of withPin v) (P1V.of withPin l.base) (qf + l.deg) (f l))
    (hM : M ∈ TwistEnd.gr (p1SuccDataU R withPin) m) (hq : qf + m = q) :
    (∑ l : SuccIdx, p1U R (f l) * TwistEnd.val _ M l .e) ∈ (p1LocU R withPin).grading q := by
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  have hmul := SetLike.mul_mem_graded (p1U_mem R (hf l).deg) (hM l .e)
  have hd : qf + l.deg + (m + (p1SuccDataU R withPin).deg .e - (p1SuccDataU R withPin).deg l) = q := by
    change qf + l.deg + (m + 0 - l.deg) = q; omega
  rwa [hd] at hmul

private lemma pairU_cut {v : Fin 8} {qf : ℤ}
    {f : SuccIdx → pathAlgebra R (P1V withPin)} {M : SMatU R withPin}
    (hf : ∀ l, HasSpec R (P1V.of withPin v) (P1V.of withPin l.base) (qf + l.deg) (f l)) :
    p1U R (eP1 R v) * (∑ l : SuccIdx, p1U R (f l) * TwistEnd.val _ M l .e) =
      (∑ l : SuccIdx, p1U R (f l) * TwistEnd.val _ M l .e) ∧
    (∑ l : SuccIdx, p1U R (f l) * TwistEnd.val _ M l .e) * p1U R (eP1 R 4) =
      (∑ l : SuccIdx, p1U R (f l) * TwistEnd.val _ M l .e) := by
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by rw [← mul_assoc, ← p1U_mul, (hf l).left]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by rw [mul_assoc]; exact congrArg _ (M.cut l .e).2

private lemma val_sDU_e {m : ℤ} {M : SMatU R withPin}
    (hM : M ∈ TwistEnd.gr (p1SuccDataU R withPin) m)
    (hcut : M * uOf R (sIdem R 4) = M) (l : SuccIdx) :
    TwistEnd.val _ (sDU R M) l .e =
      (∑ i : SuccIdx, p1U R (p1SuccDelta R withPin l i) * TwistEnd.val _ M i .e) +
      (l.deg.negOnePow : ℤ) • (p1LocU R withPin).d (TwistEnd.val _ M l .e) := by
  rw [TwistEnd.val_dLin_homog _ hM l .e]
  have h0 : ∑ i : SuccIdx, TwistEnd.val _ M l i * (p1SuccDataU R withPin).δ i .e = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = .e
    · subst hi
      change _ * p1U R (p1SuccDelta R withPin .e .e) = 0
      rw [show p1SuccDelta R withPin .e .e = 0 from rfl, p1U_zero, mul_zero]
    · rw [val_eq_zero_of_cut4 R hcut hi, zero_mul]
  rw [h0, smul_zero, sub_zero]; rfl

private lemma d_pairU {v : Fin 8} {qf m : ℤ}
    {f : SuccIdx → pathAlgebra R (P1V withPin)} {M : SMatU R withPin}
    (hf : ∀ l, HasSpec R (P1V.of withPin v) (P1V.of withPin l.base) (qf + l.deg) (f l))
    (hM : M ∈ TwistEnd.gr (p1SuccDataU R withPin) m)
    (hcut : M * uOf R (sIdem R 4) = M) :
    (p1LocU R withPin).d (∑ l : SuccIdx, p1U R (f l) * TwistEnd.val _ M l .e) =
      (∑ i : SuccIdx,
        p1U R (dP1 R (f i) - (qf.negOnePow : ℤ) • ∑ l : SuccIdx, f l * p1SuccDelta R withPin l i) *
          TwistEnd.val _ M i .e) +
      (qf.negOnePow : ℤ) • ∑ l : SuccIdx, p1U R (f l) * TwistEnd.val _ (sDU R M) l .e := by
  rw [map_sum]
  have hterm : ∀ l : SuccIdx,
      (p1LocU R withPin).d (p1U R (f l) * TwistEnd.val _ M l .e) =
        p1U R (dP1 R (f l)) * TwistEnd.val _ M l .e +
        (qf.negOnePow : ℤ) • (p1U R (f l) * TwistEnd.val _ (sDU R M) l .e) -
        (qf.negOnePow : ℤ) • (p1U R (f l) *
          ∑ i : SuccIdx, p1U R (p1SuccDelta R withPin l i) * TwistEnd.val _ M i .e) := fun l ↦ by
    rw [DGA.leibniz_left (p1LocU R withPin) (p1U_mem R (hf l).deg), p1U_d]
    have hsplit : ((qf + l.deg).negOnePow : ℤ) •
        (p1U R (f l) * (p1LocU R withPin).d (TwistEnd.val _ M l .e)) =
        (qf.negOnePow : ℤ) • (p1U R (f l) *
          ((l.deg.negOnePow : ℤ) • (p1LocU R withPin).d (TwistEnd.val _ M l .e))) := by
      rw [mul_smul_comm, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have hdm : (l.deg.negOnePow : ℤ) • (p1LocU R withPin).d (TwistEnd.val _ M l .e) =
        TwistEnd.val _ (sDU R M) l .e -
          ∑ i : SuccIdx, p1U R (p1SuccDelta R withPin l i) * TwistEnd.val _ M i .e :=
      eq_sub_of_add_eq' (val_sDU_e R hM hcut l).symm
    rw [hsplit, hdm, mul_sub, smul_sub, add_sub_assoc]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hswap : (qf.negOnePow : ℤ) •
      ∑ l : SuccIdx, p1U R (f l) *
        ∑ i : SuccIdx, p1U R (p1SuccDelta R withPin l i) * TwistEnd.val _ M i .e =
      ∑ i : SuccIdx,
        p1U R ((qf.negOnePow : ℤ) • ∑ l : SuccIdx, f l * p1SuccDelta R withPin l i) *
          TwistEnd.val _ M i .e := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [p1U_zsmul, p1U_sum, smul_mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ by rw [p1U_mul]
  rw [hswap]
  have hsub : ∀ i : SuccIdx,
      p1U R (dP1 R (f i) - (qf.negOnePow : ℤ) • ∑ l : SuccIdx, f l * p1SuccDelta R withPin l i) *
        TwistEnd.val _ M i .e =
      p1U R (dP1 R (f i)) * TwistEnd.val _ M i .e -
      p1U R ((qf.negOnePow : ℤ) • ∑ l : SuccIdx, f l * p1SuccDelta R withPin l i) *
        TwistEnd.val _ M i .e := fun i ↦ by rw [p1U_sub, sub_mul]
  simp_rw [hsub, Finset.sum_sub_distrib]
  abel

private lemma pairU_mul_uOf (f : SuccIdx → pathAlgebra R (P1V withPin))
    (A : SMat (withPin := withPin) R) (M : SMatU R withPin) :
    ∑ l : SuccIdx, p1U R (f l) * TwistEnd.val _ (uOf R A * M) l .e =
      ∑ i : SuccIdx, p1U R (∑ l : SuccIdx, f l * sVal R A l i) * TwistEnd.val _ M i .e := by
  change ∑ l : SuccIdx, p1U R (f l) * ∑ i : SuccIdx, p1U R (sVal R A l i) * TwistEnd.val _ M i .e = _
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [p1U_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ by rw [p1U_mul]

private lemma rm1J1_spec' (l : SuccIdx) :
    HasSpec R (P1V.of withPin 2) (P1V.of withPin l.base) (0 + l.deg) (rm1J1 R l) := by
  simpa using rm1J1_spec R l

private lemma rm1J0_spec' (a : Fin 3) (l : SuccIdx) :
    HasSpec R (P1V.of withPin (rm1Base0 a)) (P1V.of withPin l.base) (-rm1Deg0 a + l.deg)
      (rm1J0 R a l) := by
  have h := rm1J0_spec (withPin := withPin) R a l
  rwa [show l.deg - rm1Deg0 a = -rm1Deg0 a + l.deg by ring] at h

private lemma rm1JX_spec' (a : Fin 3) (l : SuccIdx) :
    HasSpec R (P1V.of withPin (rm1Base0 a)) (P1V.of withPin l.base) (-1 - rm1Deg0 a + l.deg)
      (rm1JX R a l) := by
  have h := rm1JX_spec (withPin := withPin) R a l
  rwa [show -1 + l.deg - rm1Deg0 a = -1 - rm1Deg0 a + l.deg by ring] at h

private lemma rm1JY_spec' (a : Fin 3) (l : SuccIdx) :
    HasSpec R (P1V.of withPin (rm1Base0 a)) (P1V.of withPin l.base) (-1 - rm1Deg0 a + l.deg)
      (rm1JY R a l) := by
  have h := rm1JY_spec (withPin := withPin) R a l
  rwa [show -1 + l.deg - rm1Deg0 a = -1 - rm1Deg0 a + l.deg by ring] at h

theorem nuJ1_mem {D : SuccNuRel3Data R withPin} (k : Fin 3) :
    nuJ1 D k ∈ (p1LocU R withPin).grading 0 :=
  pairU_mem R (rm1J1_spec' R) (D.nu_mem k) rfl

theorem nuJ1_cut {D : SuccNuRel3Data R withPin} (k : Fin 3) :
    p1U R (eP1 R 2) * nuJ1 D k = nuJ1 D k ∧ nuJ1 D k * p1U R (eP1 R 4) = nuJ1 D k :=
  pairU_cut R (rm1J1_spec' R)

theorem d_nuJ1 {D : SuccNuRel3Data R withPin} (k : Fin 3) :
    (p1LocU R withPin).d (nuJ1 D k) = 0 := by
  unfold nuJ1
  rw [d_pairU R (rm1J1_spec' R) (D.nu_mem k) (D.nu_cut k).2, D.d_nu k]
  simp only [np_0', one_smul]
  have h1 : ∀ i : SuccIdx,
      p1U R (dP1 (withPin := withPin) R (rm1J1 R i) - ∑ l, rm1J1 R l * p1SuccDelta R withPin l i) = 0 := by
    intro i; rw [d_rm1J1, sub_self, p1U_zero]
  simp [h1, val_u_zero]

theorem nuJ0_mem {D : SuccNuRel3Data R withPin} (k : Fin 4) (a : Fin 3) :
    nuJ0 D k a ∈ (p1LocU R withPin).grading (-1 - rm1Deg0 a) :=
  pairU_mem R (rm1J0_spec' R a) (D.nuR_mem k) (by ring)

theorem nuJ0_cut {D : SuccNuRel3Data R withPin} (k : Fin 4) (a : Fin 3) :
    p1U R (eP1 R (rm1Base0 a)) * nuJ0 D k a = nuJ0 D k a ∧
      nuJ0 D k a * p1U R (eP1 R 4) = nuJ0 D k a :=
  pairU_cut R (rm1J0_spec' R a)

theorem nuJX_mem {D : SuccNuRel3Data R withPin} (k : Fin 3) (a : Fin 3) :
    nuJX D k a ∈ (p1LocU R withPin).grading (-1 - rm1Deg0 a) :=
  pairU_mem R (rm1JX_spec' R a) (D.nu_mem k) (by ring)

theorem nuJX_cut {D : SuccNuRel3Data R withPin} (k : Fin 3) (a : Fin 3) :
    p1U R (eP1 R (rm1Base0 a)) * nuJX D k a = nuJX D k a ∧
      nuJX D k a * p1U R (eP1 R 4) = nuJX D k a :=
  pairU_cut R (rm1JX_spec' R a)

theorem nuJY_mem {D : SuccNuRel3Data R withPin} (k : Fin 3) (a : Fin 3) :
    nuJY D k a ∈ (p1LocU R withPin).grading (-1 - rm1Deg0 a) :=
  pairU_mem R (rm1JY_spec' R a) (D.nu_mem k) (by ring)

theorem nuJY_cut {D : SuccNuRel3Data R withPin} (k : Fin 3) (a : Fin 3) :
    p1U R (eP1 R (rm1Base0 a)) * nuJY D k a = nuJY D k a ∧
      nuJY D k a * p1U R (eP1 R 4) = nuJY D k a :=
  pairU_cut R (rm1JY_spec' R a)

theorem nuJ0Tot_mem {D : SuccNuRel3Data R withPin} (k : Fin 4) (a : Fin 3) :
    nuJ0Tot D k a ∈ (p1LocU R withPin).grading (-1 - rm1Deg0 a) := by
  fin_cases k
  · exact Submodule.sub_mem _ (nuJ0_mem R 0 a) (nuJY_mem R 0 a)
  · exact Submodule.add_mem _ (Submodule.sub_mem _ (nuJ0_mem R 1 a) (nuJX_mem R 0 a)) (nuJY_mem R 1 a)
  · exact Submodule.add_mem _ (Submodule.sub_mem _ (nuJ0_mem R 2 a) (nuJX_mem R 1 a)) (nuJY_mem R 2 a)
  · exact Submodule.sub_mem _ (nuJ0_mem R 3 a) (nuJX_mem R 2 a)

theorem nuJ0Tot_cut {D : SuccNuRel3Data R withPin} (k : Fin 4) (a : Fin 3) :
    p1U R (eP1 R (rm1Base0 a)) * nuJ0Tot D k a = nuJ0Tot D k a ∧
      nuJ0Tot D k a * p1U R (eP1 R 4) = nuJ0Tot D k a := by
  fin_cases k <;> simp only [nuJ0Tot]
  · exact ⟨by rw [mul_sub, (nuJ0_cut R 0 a).1, (nuJY_cut R 0 a).1],
           by rw [sub_mul, (nuJ0_cut R 0 a).2, (nuJY_cut R 0 a).2]⟩
  · exact ⟨by rw [mul_add, mul_sub, (nuJ0_cut R 1 a).1, (nuJX_cut R 0 a).1, (nuJY_cut R 1 a).1],
           by rw [add_mul, sub_mul, (nuJ0_cut R 1 a).2, (nuJX_cut R 0 a).2, (nuJY_cut R 1 a).2]⟩
  · exact ⟨by rw [mul_add, mul_sub, (nuJ0_cut R 2 a).1, (nuJX_cut R 1 a).1, (nuJY_cut R 2 a).1],
           by rw [add_mul, sub_mul, (nuJ0_cut R 2 a).2, (nuJX_cut R 1 a).2, (nuJY_cut R 2 a).2]⟩
  · exact ⟨by rw [mul_sub, (nuJ0_cut R 3 a).1, (nuJX_cut R 2 a).1],
           by rw [sub_mul, (nuJ0_cut R 3 a).2, (nuJX_cut R 2 a).2]⟩

private lemma d_nuJ0_gen {D : SuccNuRel3Data R withPin} (k : Fin 4) (a : Fin 3) :
    (∑ b : Fin 3, p1U R (rm1Delta0 R a b) * nuJ0 D k b) +
      ((rm1Deg0 a).negOnePow : ℤ) • (p1LocU R withPin).d (nuJ0 D k a) =
    ∑ l : SuccIdx, p1U R (rm1J0 R a l) * TwistEnd.val _ (sDU R (D.nuR k)) l .e := by
  have hd := d_pairU R (rm1J0_spec' R a) (D.nuR_mem k) (D.nuR_cut k).2
  change (p1LocU R withPin).d (nuJ0 D k a) = _ at hd
  rw [hd, smul_add, Finset.smul_sum, smul_smul,
    show ((rm1Deg0 a).negOnePow : ℤ) * (((-rm1Deg0 a).negOnePow : ℤ)) = 1 by
      rw [Int.negOnePow_neg]; exact np_sq _, one_smul]
  have h1 : ∀ i : SuccIdx,
      ((rm1Deg0 a).negOnePow : ℤ) •
        (p1U R (dP1 R (rm1J0 R a i) - ((-rm1Deg0 a).negOnePow : ℤ) •
          ∑ l : SuccIdx, rm1J0 R a l * p1SuccDelta R withPin l i) * TwistEnd.val _ (D.nuR k) i .e) =
      -(p1U R (∑ b : Fin 3, rm1Delta0 R a b * rm1J0 R b i) * TwistEnd.val _ (D.nuR k) i .e) := fun i ↦ by
    rw [← smul_mul_assoc, ← p1U_zsmul, smul_sub, smul_smul, Int.negOnePow_neg, np_sq, one_smul]
    have hdj : ((rm1Deg0 a).negOnePow : ℤ) • dP1 (withPin := withPin) R (rm1J0 R a i) -
        ∑ l : SuccIdx, rm1J0 R a l * p1SuccDelta R withPin l i =
        -∑ b : Fin 3, rm1Delta0 R a b * rm1J0 R b i := by
      have := d_rm1J0 (withPin := withPin) R a i
      rw [← this]; abel
    rw [hdj, p1U_neg, neg_mul]
  simp_rw [h1, Finset.sum_neg_distrib]
  have h2 : ∑ b : Fin 3, p1U R (rm1Delta0 R a b) * nuJ0 D k b =
      ∑ i : SuccIdx, p1U R (∑ b : Fin 3, rm1Delta0 R a b * rm1J0 R b i) * TwistEnd.val _ (D.nuR k) i .e := by
    unfold nuJ0
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [p1U_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [p1U_mul]
  rw [h2, ← add_assoc, add_neg_cancel, zero_add]

private lemma d_nuJXY_gen {D : SuccNuRel3Data R withPin} (k : Fin 3) (a : Fin 3)
    (J : Fin 3 → SuccIdx → pathAlgebra R (P1V withPin))
    (hJ : ∀ b i, HasSpec R (P1V.of withPin (rm1Base0 b)) (P1V.of withPin i.base)
      (-1 - rm1Deg0 b + i.deg) (J b i))
    (K : SMat (withPin := withPin) R) (r0 : pathAlgebra R (P1V withPin))
    (hdJ : ∀ i,
      (∑ b : Fin 3, rm1Delta0 R a b * J b i) +
        ((rm1Deg0 a).negOnePow : ℤ) • dP1 (withPin := withPin) R (J a i) +
        (∑ l : SuccIdx, J a l * p1SuccDelta R withPin l i) =
      (∑ l : SuccIdx, rm1J0 R a l * sVal R K l i) - r0 * rm1J1 R i) :
    (∑ b : Fin 3, p1U R (rm1Delta0 R a b) * ∑ l, p1U R (J b l) * TwistEnd.val _ (D.nu k) l .e) +
      ((rm1Deg0 a).negOnePow : ℤ) •
        (p1LocU R withPin).d (∑ l, p1U R (J a l) * TwistEnd.val _ (D.nu k) l .e) =
    (∑ i : SuccIdx, p1U R (∑ l, rm1J0 R a l * sVal R K l i) * TwistEnd.val _ (D.nu k) i .e) -
      p1U R r0 * nuJ1 D k := by
  rw [d_pairU R (hJ a) (D.nu_mem k) (D.nu_cut k).2, D.d_nu k]
  simp only [val_u_zero, mul_zero, Finset.sum_const_zero, smul_zero, add_zero]
  rw [Finset.smul_sum]
  have hsgn : ((rm1Deg0 a).negOnePow : ℤ) * ((-1 - rm1Deg0 a).negOnePow : ℤ) = -1 := by
    rw [← Units.val_mul, ← Int.negOnePow_add,
      show rm1Deg0 a + (-1 - rm1Deg0 a) = -1 by ring, Int.negOnePow_neg, Int.negOnePow_one]; rfl
  have h1 : ∀ i : SuccIdx,
      ((rm1Deg0 a).negOnePow : ℤ) •
        (p1U R (dP1 R (J a i) - ((-1 - rm1Deg0 a).negOnePow : ℤ) •
          ∑ l : SuccIdx, J a l * p1SuccDelta R withPin l i) * TwistEnd.val _ (D.nu k) i .e) =
      p1U R (((rm1Deg0 a).negOnePow : ℤ) • dP1 R (J a i) +
          ∑ l : SuccIdx, J a l * p1SuccDelta R withPin l i) * TwistEnd.val _ (D.nu k) i .e := fun i ↦ by
    rw [← smul_mul_assoc, ← p1U_zsmul, smul_sub, smul_smul, hsgn, neg_one_zsmul, sub_neg_eq_add]
  simp_rw [h1]
  have h2 : ∑ b : Fin 3, p1U R (rm1Delta0 R a b) * ∑ l, p1U R (J b l) * TwistEnd.val _ (D.nu k) l .e =
      ∑ i : SuccIdx, p1U R (∑ b : Fin 3, rm1Delta0 R a b * J b i) * TwistEnd.val _ (D.nu k) i .e := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [p1U_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [p1U_mul]
  rw [h2, ← Finset.sum_add_distrib]
  have h3 : ∀ i : SuccIdx,
      p1U R (∑ b : Fin 3, rm1Delta0 R a b * J b i) * TwistEnd.val _ (D.nu k) i .e +
      p1U R (((rm1Deg0 a).negOnePow : ℤ) • dP1 R (J a i) +
        ∑ l : SuccIdx, J a l * p1SuccDelta R withPin l i) * TwistEnd.val _ (D.nu k) i .e =
      p1U R (∑ l, rm1J0 R a l * sVal R K l i) * TwistEnd.val _ (D.nu k) i .e -
      p1U R r0 * (p1U R (rm1J1 R i) * TwistEnd.val _ (D.nu k) i .e) := fun i ↦ by
    rw [← add_mul, ← p1U_add, ← add_assoc, hdJ i, p1U_sub, sub_mul, p1U_mul, mul_assoc]
  simp_rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl

theorem d_nuJ0Tot {D : SuccNuRel3Data R withPin} (k : Fin 4) (a : Fin 3) :
    (∑ b : Fin 3, p1U R (rm1Delta0 R a b) * nuJ0Tot D k b) +
      ((rm1Deg0 a).negOnePow : ℤ) • (p1LocU R withPin).d (nuJ0Tot D k a) =
    rm1KronDiff R (nuJ1 D) k a := by
  have hdX : ∀ j : Fin 3,
      (∑ b : Fin 3, p1U R (rm1Delta0 R a b) * nuJX D j b) +
        ((rm1Deg0 a).negOnePow : ℤ) • (p1LocU R withPin).d (nuJX D j a) =
      (∑ i : SuccIdx, p1U R (∑ l, rm1J0 R a l * sVal R (succXR R) l i) * TwistEnd.val _ (D.nu j) i .e) -
        p1U R (rm1XR0 R a) * nuJ1 D j := fun j ↦
    d_nuJXY_gen R j a (rm1JX R) (rm1JX_spec' R) (succXR R) (rm1XR0 R a) (d_rm1JX R a)
  have hdY : ∀ j : Fin 3,
      (∑ b : Fin 3, p1U R (rm1Delta0 R a b) * nuJY D j b) +
        ((rm1Deg0 a).negOnePow : ℤ) • (p1LocU R withPin).d (nuJY D j a) =
      (∑ i : SuccIdx, p1U R (∑ l, rm1J0 R a l * sVal R (succYR R) l i) * TwistEnd.val _ (D.nu j) i .e) -
        p1U R (rm1YR0 R a) * nuJ1 D j := fun j ↦
    d_nuJXY_gen R j a (rm1JY R) (rm1JY_spec' R) (succYR R) (rm1YR0 R a) (d_rm1JY R a)
  have hlin2 : ∀ {G : Type} [AddCommGroup G] (s1 s2 d1 d2 : G),
      (s1 - s2) + (d1 - d2) = (s1 + d1) - (s2 + d2) := fun _ _ _ _ ↦ by abel
  have hlin3 : ∀ {G : Type} [AddCommGroup G] (s1 s2 s3 d1 d2 d3 : G),
      (s1 - s2 + s3) + (d1 - d2 + d3) = (s1 + d1) - (s2 + d2) + (s3 + d3) :=
    fun _ _ _ _ _ _ ↦ by abel
  fin_cases k
  · simp only [nuJ0Tot, rm1KronDiff, Fin.isValue, mul_sub, Finset.sum_sub_distrib,
      map_sub, smul_sub]
    rw [hlin2, d_nuJ0_gen R 0 a, D.d_nuR0, pairU_mul_uOf, hdY 0]; abel
  · simp only [nuJ0Tot, rm1KronDiff, Fin.isValue, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, map_add, map_sub, smul_add, smul_sub]
    rw [hlin3, d_nuJ0_gen R 1 a, D.d_nuR1]
    simp only [val_u_sub, mul_sub, Finset.sum_sub_distrib, pairU_mul_uOf]
    rw [hdX 0, hdY 1]; abel
  · simp only [nuJ0Tot, rm1KronDiff, Fin.isValue, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, map_add, map_sub, smul_add, smul_sub]
    rw [hlin3, d_nuJ0_gen R 2 a, D.d_nuR2]
    simp only [val_u_sub, mul_sub, Finset.sum_sub_distrib, pairU_mul_uOf]
    rw [hdX 1, hdY 2]; abel
  · simp only [nuJ0Tot, rm1KronDiff, Fin.isValue, mul_sub,
      Finset.sum_sub_distrib, map_sub, smul_sub]
    rw [hlin2, d_nuJ0_gen R 3 a, D.d_nuR3, pairU_mul_uOf, hdX 2]; abel

end NuJAndXNu

/-! ## Section 2: Homotopy data `SuccGammaData` -/

/-- Chain homotopy `γ = (g1, g0) : ν' ∘ j ≈ X ∘ ν` over `p1LocU R withPin`. -/
structure SuccGammaData (R : Type) [CommRing R] (withPin : Bool)
    (D : SuccNuRel3Data R withPin) where
  g1 : Fin 3 → (p1LocU R withPin).A
  g0 : Fin 4 → Fin 3 → (p1LocU R withPin).A
  g1_mem : ∀ k, g1 k ∈ (p1LocU R withPin).grading (-1)
  g1_cut : ∀ k, p1U R (eP1 R 2) * g1 k = g1 k ∧ g1 k * p1U R (eP1 R 4) = g1 k
  g0_mem : ∀ k a, g0 k a ∈ (p1LocU R withPin).grading (-2 - rm1Deg0 a)
  g0_cut : ∀ k a, p1U R (eP1 R (rm1Base0 a)) * g0 k a = g0 k a ∧
    g0 k a * p1U R (eP1 R 4) = g0 k a
  d_g1 : ∀ k, (p1LocU R withPin).d (g1 k) = nuJ1 D k - p1U R (xNu1 R k)
  d_g0 : ∀ k a,
    (∑ b : Fin 3, p1U R (rm1Delta0 R a b) * g0 k b) +
      ((rm1Deg0 a).negOnePow : ℤ) • (p1LocU R withPin).d (g0 k a) =
    (nuJ0Tot D k a - p1U R (xNu0 R k a)) - rm1KronDiff R g1 k a

/-! ## Section 3: Constructing `rel6'`, `rel6'S`, and `mkSuccNuFull` -/

section MkSuccNuFull

variable (R : Type) [CommRing R] {withPin : Bool}

abbrev uSingle (a b : SuccIdx) (x : (p1LocU R withPin).A) : SMatU R withPin :=
  TwistEnd.single (p1SuccDataU R withPin) a b x

lemma val_uSingle (a b j i : SuccIdx) (x : (p1LocU R withPin).A) :
    TwistEnd.val _ (uSingle R a b x) j i =
      if j = a ∧ i = b then p1U R (eP1 R a.base) * x * p1U R (eP1 R b.base) else 0 := rfl

lemma val_uSingle_cut {a b : SuccIdx} {x : (p1LocU R withPin).A}
    (hl : p1U R (eP1 R a.base) * x = x) (hr : x * p1U R (eP1 R b.base) = x) (j i : SuccIdx) :
    TwistEnd.val _ (uSingle R a b x) j i = if j = a ∧ i = b then x else 0 := by
  rw [val_uSingle, hl, hr]

lemma sToUMat_sSingle (a b : SuccIdx) (x : pathAlgebra R (P1V withPin)) :
    sToUMat R withPin (sSingle R a b x) = uSingle R a b (p1U R x) := by
  refine TwistEnd.ext _ fun j i ↦ ?_
  change p1U R (sVal R (sSingle R a b x) j i) = _
  rw [val_sSingle, val_uSingle]
  split_ifs
  · rw [p1U_mul, p1U_mul]
  · exact p1U_zero R

lemma uSingle_mem_of_deg {a b : SuccIdx} {q m : ℤ} {x : (p1LocU R withPin).A}
    (hx : x ∈ (p1LocU R withPin).grading q) (hm : q - b.deg + a.deg = m) :
    uSingle R a b x ∈ TwistEnd.gr (p1SuccDataU R withPin) m := by
  subst hm; exact TwistEnd.single_mem (p1SuccDataU R withPin) a b hx

lemma uSingle_cut {vL vR : Fin 8} {a b : SuccIdx}
    (ha : a.vert = vL := by rfl) (hb : b.vert = vR := by rfl) (x : (p1LocU R withPin).A) :
    sToUMat R withPin (sIdem R vL) * uSingle R a b x = uSingle R a b x ∧
      uSingle R a b x * sToUMat R withPin (sIdem R vR) = uSingle R a b x := by
  constructor
  · refine TwistEnd.ext _ fun j i ↦ ?_
    change ∑ l : SuccIdx, p1U R (sVal R (sIdem R vL) j l) * TwistEnd.val _ (uSingle R a b x) l i = _
    rw [Finset.sum_eq_single j (fun l _ hl ↦ by
      rw [val_sIdem, ite_eq_right (fun ⟨h, _⟩ ↦ hl h.symm), p1U_zero, zero_mul]) (by simp),
      val_sIdem, val_uSingle]
    by_cases h1 : j = a ∧ i = b
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [ha, and_self, ↓reduceIte, ← mul_assoc, ← p1U_mul, eP1_idem]
    · simp only [h1, ↓reduceIte, mul_zero]
  · refine TwistEnd.ext _ fun j i ↦ ?_
    change ∑ l : SuccIdx, TwistEnd.val _ (uSingle R a b x) j l * p1U R (sVal R (sIdem R vR) l i) = _
    rw [Finset.sum_eq_single i (fun l _ hl ↦ by
      rw [val_sIdem, ite_eq_right (fun ⟨h, _⟩ ↦ hl h), p1U_zero, mul_zero]) (by simp),
      val_sIdem, val_uSingle]
    by_cases h1 : j = a ∧ i = b
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [hb, and_self, ↓reduceIte, mul_assoc, ← p1U_mul, eP1_idem]
    · simp only [h1, ↓reduceIte, zero_mul]

lemma uCut_add {vL vR : Fin 8} {M N : SMatU R withPin}
    (hM : sToUMat R withPin (sIdem R vL) * M = M ∧ M * sToUMat R withPin (sIdem R vR) = M)
    (hN : sToUMat R withPin (sIdem R vL) * N = N ∧ N * sToUMat R withPin (sIdem R vR) = N) :
    sToUMat R withPin (sIdem R vL) * (M + N) = M + N ∧
      (M + N) * sToUMat R withPin (sIdem R vR) = M + N :=
  ⟨by rw [mul_add, hM.1, hN.1], by rw [add_mul, hM.2, hN.2]⟩

lemma uCut_sub {vL vR : Fin 8} {M N : SMatU R withPin}
    (hM : sToUMat R withPin (sIdem R vL) * M = M ∧ M * sToUMat R withPin (sIdem R vR) = M)
    (hN : sToUMat R withPin (sIdem R vL) * N = N ∧ N * sToUMat R withPin (sIdem R vR) = N) :
    sToUMat R withPin (sIdem R vL) * (M - N) = M - N ∧
      (M - N) * sToUMat R withPin (sIdem R vR) = M - N :=
  ⟨by rw [mul_sub, hM.1, hN.1], by rw [sub_mul, hM.2, hN.2]⟩

lemma uSingle_add (a b : SuccIdx) (x y : (p1LocU R withPin).A) :
    uSingle R a b (x + y) = uSingle R a b x + uSingle R a b y := by
  refine TwistEnd.ext _ fun j i ↦ ?_
  rw [TwistEnd.val_add, val_uSingle, val_uSingle, val_uSingle]
  split_ifs
  · rw [mul_add, add_mul]
  · rw [add_zero]

lemma uSingle_sub (a b : SuccIdx) (x y : (p1LocU R withPin).A) :
    uSingle R a b (x - y) = uSingle R a b x - uSingle R a b y := by
  refine TwistEnd.ext _ fun j i ↦ ?_
  rw [val_u_sub, val_uSingle, val_uSingle, val_uSingle]
  split_ifs
  · rw [mul_sub, sub_mul]
  · rw [sub_zero]

lemma uSingle_zero (a b : SuccIdx) : uSingle (withPin := withPin) R a b 0 = 0 := by
  refine TwistEnd.ext _ fun j i ↦ ?_
  rw [val_uSingle, mul_zero, zero_mul, ite_self]; rfl

lemma sToUMat_succXP_mul_uSingle_p1 (x : (p1LocU R withPin).A) :
    sToUMat R withPin (succXP R) * uSingle R .p1 .h x = uSingle R .p0x .h x := by
  refine TwistEnd.ext _ fun j i ↦ ?_
  change ∑ l : SuccIdx, p1U R (sVal R (succXP R) j l) * TwistEnd.val _ (uSingle R .p1 .h x) l i = _
  rw [Finset.sum_eq_single .p1 (fun l _ hl ↦ by
    rw [val_uSingle, ite_eq_right (fun ⟨h, _⟩ ↦ hl h), mul_zero]) (by simp)]
  rw [sVal_succXP_eq, val_uSingle, val_uSingle]
  by_cases hj : j = .p0x <;> by_cases hi : i = .h <;>
    simp only [hj, hi, and_self, and_false, false_and, ↓reduceIte, p1U_zero, zero_mul, mul_zero]
  rw [← mul_assoc, ← mul_assoc, ← p1U_mul, eP1_idem]

lemma sToUMat_succYP_mul_uSingle_p1 (x : (p1LocU R withPin).A) :
    sToUMat R withPin (succYP R) * uSingle R .p1 .h x = uSingle R .p0y .h x := by
  refine TwistEnd.ext _ fun j i ↦ ?_
  change ∑ l : SuccIdx, p1U R (sVal R (succYP R) j l) * TwistEnd.val _ (uSingle R .p1 .h x) l i = _
  rw [Finset.sum_eq_single .p1 (fun l _ hl ↦ by
    rw [val_uSingle, ite_eq_right (fun ⟨h, _⟩ ↦ hl h), mul_zero]) (by simp)]
  rw [sVal_succYP_eq, val_uSingle, val_uSingle]
  by_cases hj : j = .p0y <;> by_cases hi : i = .h <;>
    simp only [hj, hi, and_self, and_false, false_and, ↓reduceIte, p1U_zero, zero_mul, mul_zero]
  rw [← mul_assoc, ← mul_assoc, ← p1U_mul, eP1_idem]

def sG0Mat (M : Fin 3 → Fin 3 → pathAlgebra R (P1V withPin))
    (v : Fin 3 → pathAlgebra R (P1V withPin)) : SMat (withPin := withPin) R :=
  ∑ p : Fin 3, sSingle R (p0Idx p) .h (∑ a : Fin 3, M p a * v a * at_ R)

def uG0Mat (M : Fin 3 → Fin 3 → pathAlgebra R (P1V withPin))
    (v : Fin 3 → (p1LocU R withPin).A) : SMatU R withPin :=
  ∑ p : Fin 3, uSingle R (p0Idx p) .h (∑ a : Fin 3, p1U R (M p a) * v a * p1U R (at_ R))

lemma sToUMat_sG0Mat (M : Fin 3 → Fin 3 → pathAlgebra R (P1V withPin))
    (v : Fin 3 → pathAlgebra R (P1V withPin)) :
    sToUMat R withPin (sG0Mat R M v) = uG0Mat R M (fun a ↦ p1U R (v a)) := by
  unfold sG0Mat uG0Mat
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sToUMat_sSingle, p1U_sum]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ by rw [p1U_mul, p1U_mul]

lemma uG0Mat_add (M : Fin 3 → Fin 3 → pathAlgebra R (P1V withPin))
    (u v : Fin 3 → (p1LocU R withPin).A) :
    uG0Mat R M (fun a ↦ u a + v a) = uG0Mat R M u + uG0Mat R M v := by
  unfold uG0Mat
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← uSingle_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ by rw [mul_add, add_mul]

lemma uG0Mat_sub (M : Fin 3 → Fin 3 → pathAlgebra R (P1V withPin))
    (u v : Fin 3 → (p1LocU R withPin).A) :
    uG0Mat R M (fun a ↦ u a - v a) = uG0Mat R M u - uG0Mat R M v := by
  unfold uG0Mat
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← uSingle_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ by rw [mul_sub, sub_mul]

lemma uG0Mat_rm1Iota01_x (g : (p1LocU R withPin).A) :
    uG0Mat R (rm1Iota01 R) (fun a ↦ p1U R (rm1XR0 R a) * g) =
      uSingle R .p0x .h (p1U R (aiota01 R) * g * p1U R (at_ R)) := by
  have he : p1U (withPin := withPin) R (aiota01 R) * p1U R (eP1 R 2) = p1U R (aiota01 R) := by
    rw [← p1U_mul, mul_eP1_right R (c0_iota01 R).spec 2]
  unfold uG0Mat
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    p0Idx, rm1Iota01, rm1XR0, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
    p1U_zero, zero_mul, mul_zero, add_zero, uSingle_zero, ← mul_assoc, he]

lemma uG0Mat_rm1Iota01_y (g : (p1LocU R withPin).A) :
    uG0Mat R (rm1Iota01 R) (fun a ↦ p1U R (rm1YR0 R a) * g) =
      uSingle R .p0x .h (p1U R (aiota00 R) * g * p1U R (at_ R)) := by
  have he : p1U (withPin := withPin) R (aiota00 R) * p1U R (eP1 R 2) = p1U R (aiota00 R) := by
    rw [← p1U_mul, mul_eP1_right R (c0_iota00 R).spec 2]
  unfold uG0Mat
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    p0Idx, rm1Iota01, rm1YR0, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 1 by decide,
    p1U_zero, zero_mul, mul_zero, add_zero, zero_add, uSingle_zero, ← mul_assoc, he]

lemma uG0Mat_rm1Iota00_x (g : (p1LocU R withPin).A) :
    uG0Mat R (rm1Iota00 R) (fun a ↦ p1U R (rm1XR0 R a) * g) =
      uSingle R .p0x .h (p1U R (aiota00 R) * g * p1U R (at_ R)) := by
  have he : p1U (withPin := withPin) R (aiota00 R) * p1U R (eP1 R 2) = p1U R (aiota00 R) := by
    rw [← p1U_mul, mul_eP1_right R (c0_iota00 R).spec 2]
  unfold uG0Mat
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    p0Idx, rm1Iota00, rm1XR0, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
    p1U_zero, zero_mul, mul_zero, add_zero, uSingle_zero, ← mul_assoc, he]

lemma uG0Mat_rm1Iota00_y (g : (p1LocU R withPin).A) :
    uG0Mat R (rm1Iota00 R) (fun a ↦ p1U R (rm1YR0 R a) * g) =
      uSingle R .p0y .h (p1U R (aiota01 R) * g * p1U R (at_ R)) := by
  have he : p1U (withPin := withPin) R (aiota01 R) * p1U R (eP1 R 2) = p1U R (aiota01 R) := by
    rw [← p1U_mul, mul_eP1_right R (c0_iota01 R).spec 2]
  unfold uG0Mat
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    p0Idx, rm1Iota00, rm1YR0, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 1 by decide,
    p1U_zero, zero_mul, mul_zero, add_zero, zero_add, uSingle_zero, ← mul_assoc, he]

lemma sToUMat_rm1CompP1_mul_t (c : pathAlgebra R (P1V withPin))
    (J : SuccIdx → pathAlgebra R (P1V withPin))
    (hc : HasSpec (withPin := withPin) R 0 2 0 c)
    {M : SMatU R withPin} (hcut : M * uOf R (sIdem R 4) = M) :
    sToUMat R withPin (rm1CompP1 R c J) * M * sToUMat R withPin (succT R) =
      uSingle R .p1 .h (p1U R c * (∑ l : SuccIdx, p1U R (J l) * TwistEnd.val _ M l .e) * p1U R (at_ R)) := by
  refine TwistEnd.ext _ fun j i ↦ ?_
  rw [val_uSingle]
  change ∑ r : SuccIdx, (∑ l : SuccIdx,
      p1U R (sVal R (rm1CompP1 R c J) j l) * TwistEnd.val _ M l r) *
      p1U R (sVal R (succT R) r i) = _
  rw [Finset.sum_eq_single .e (fun r _ hr ↦ by
    rw [Finset.sum_eq_zero fun l _ ↦ by rw [val_eq_zero_of_cut4 R hcut hr, mul_zero],
      zero_mul]) (by simp)]
  have hrm : ∀ l : SuccIdx, sVal R (rm1CompP1 R c J) j l =
      if j = .p1 then c * J l * eP1 R l.base else 0 := fun l ↦ by
    unfold rm1CompP1
    rw [sVal_sum, Finset.sum_eq_single l (fun a _ ha ↦ by
      rw [val_sSingle, ite_eq_right (fun ⟨_, h⟩ ↦ ha h.symm)]) (by simp), val_sSingle]
    by_cases hj : j = .p1
    · subst hj; simp only [and_self, ↓reduceIte, SuccIdx.base, ← mul_assoc, eP1_mul_left R hc 0]
    · simp only [hj, false_and, ↓reduceIte]
  have ht : sVal (withPin := withPin) R (succT R) .e i = if i = .h then at_ R else 0 := by
    unfold succT
    rw [val_sSingle, eP1_mul_left R (c0_t R).spec 4, mul_eP1_right R (c0_t R).spec 5]; simp
  rw [ht]
  by_cases hj : j = .p1 <;> by_cases hi : i = .h
  · subst hj hi
    simp only [and_self, ↓reduceIte, hrm]
    have hL : p1U R (eP1 R 0) * (p1U R c *
        (∑ l : SuccIdx, p1U R (J l) * TwistEnd.val _ M l .e) * p1U R (at_ R)) * p1U R (eP1 R 5) =
        p1U R c * (∑ l : SuccIdx, p1U R (J l) * TwistEnd.val _ M l .e) * p1U R (at_ R) := by
      rw [← mul_assoc (p1U R (eP1 R 0)), ← mul_assoc (p1U R (eP1 R 0)), ← p1U_mul,
        eP1_mul_left R hc 0, mul_assoc, ← p1U_mul, mul_eP1_right R (c0_t R).spec 5]
    rw [show (SuccIdx.p1).base = 0 from rfl, show (SuccIdx.h).base = 5 from rfl, hL,
      Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [p1U_mul, p1U_mul, mul_assoc, mul_assoc]
    exact congrArg (fun z ↦ p1U R c * (p1U R (J l) * z)) (M.cut l .e).1
  · simp only [hj, hi, and_false, ↓reduceIte, p1U_zero, mul_zero]
  · simp only [hj, hrm, ↓reduceIte, p1U_zero, zero_mul, Finset.sum_const_zero, false_and]
  · simp only [hj, hi, and_false, ↓reduceIte, p1U_zero, mul_zero]

lemma sToUMat_rm1CompP0_mul_t (C : Fin 3 → Fin 3 → pathAlgebra R (P1V withPin))
    (hC : ∀ p r, HasSpec R (P1V.of withPin (p0Base p)) (P1V.of withPin (rm1Base0 r))
      (rm1Deg0 r - p0Deg p) (C p r))
    (J : Fin 3 → SuccIdx → pathAlgebra R (P1V withPin))
    {M : SMatU R withPin} (hcut : M * uOf R (sIdem R 4) = M) :
    sToUMat R withPin (rm1CompP0 R C J) * M * sToUMat R withPin (succT R) =
      uG0Mat R C (fun a ↦ ∑ l : SuccIdx, p1U R (J a l) * TwistEnd.val _ M l .e) := by
  refine TwistEnd.ext _ fun j i ↦ ?_
  unfold uG0Mat
  rw [TwistEnd.val_sum]
  change ∑ r : SuccIdx, (∑ l : SuccIdx,
      p1U R (sVal R (rm1CompP0 R C J) j l) * TwistEnd.val _ M l r) *
      p1U R (sVal R (succT R) r i) = _
  rw [Finset.sum_eq_single .e (fun r _ hr ↦ by
    rw [Finset.sum_eq_zero fun l _ ↦ by rw [val_eq_zero_of_cut4 R hcut hr, mul_zero],
      zero_mul]) (by simp)]
  have ht : sVal (withPin := withPin) R (succT R) .e i = if i = .h then at_ R else 0 := by
    unfold succT
    rw [val_sSingle, eP1_mul_left R (c0_t R).spec 4, mul_eP1_right R (c0_t R).spec 5]; simp
  rw [ht]
  have hrm : ∀ p : Fin 3, ∀ l : SuccIdx,
      sVal R (rm1CompP0 R C J) (p0Idx p) l = (∑ a : Fin 3, C p a * J a l) * eP1 R l.base := fun p l ↦ by
    unfold rm1CompP0
    simp only [sVal_sum]
    rw [Finset.sum_eq_single p (fun q _ hq ↦ Finset.sum_eq_zero fun a _ ↦ by
      rw [val_sSingle, ite_eq_right (fun ⟨h, _⟩ ↦ hq (by fin_cases p <;> fin_cases q <;> cases h <;> rfl))]) (by simp),
      Finset.sum_eq_single l (fun a _ ha ↦ by
        rw [val_sSingle, ite_eq_right (fun ⟨_, h⟩ ↦ ha h.symm)]) (by simp), val_sSingle]
    simp only [and_self, ↓reduceIte]
    have hL : eP1 R (p0Idx p).base * ∑ a : Fin 3, C p a * J a l = ∑ a : Fin 3, C p a * J a l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← mul_assoc]
      have : (p0Idx p).base = p0Base p := by fin_cases p <;> rfl
      rw [this, (hC p a).left]
    rw [hL]
  have hrm0 : (∀ p : Fin 3, j ≠ p0Idx p) → ∀ l, sVal R (rm1CompP0 R C J) j l = 0 := fun hj l ↦ by
    unfold rm1CompP0; simp only [sVal_sum]
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    rw [val_sSingle, ite_eq_right (fun ⟨h, _⟩ ↦ hj p h)]
  by_cases hi : i = .h
  · subst hi; simp only [↓reduceIte]
    have hp_case : ∀ p : Fin 3,
        (∑ l : SuccIdx, p1U R (sVal R (rm1CompP0 R C J) (p0Idx p) l) * TwistEnd.val _ M l .e) * p1U R (at_ R) =
        ∑ q : Fin 3, TwistEnd.val _ (uSingle R (p0Idx q) .h
          (∑ a : Fin 3, p1U R (C q a) * (∑ l : SuccIdx, p1U R (J a l) * TwistEnd.val _ M l .e) * p1U R (at_ R)))
          (p0Idx p) .h := fun p ↦ by
      rw [Finset.sum_eq_single p (fun q _ hq ↦ by
        rw [val_uSingle, ite_eq_right (fun ⟨h, _⟩ ↦ hq (by fin_cases p <;> fin_cases q <;> cases h <;> rfl))]) (by simp),
        val_uSingle]
      simp only [and_self, ↓reduceIte, hrm]
      have hL : p1U R (eP1 R (p0Idx p).base) *
          (∑ a : Fin 3, p1U R (C p a) * (∑ l : SuccIdx, p1U R (J a l) * TwistEnd.val _ M l .e) * p1U R (at_ R)) *
          p1U R (eP1 R 5) =
          (∑ a : Fin 3, p1U R (C p a) * ∑ l : SuccIdx, p1U R (J a l) * TwistEnd.val _ M l .e) * p1U R (at_ R) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hb : (p0Idx p).base = p0Base p := by fin_cases p <;> rfl
        rw [hb, ← mul_assoc (p1U R (eP1 R (p0Base p))), ← mul_assoc (p1U R (eP1 R (p0Base p))),
          ← p1U_mul, eP1_mul_left R (hC p a) (p0Base p), mul_assoc, ← p1U_mul,
          mul_eP1_right R (c0_t R).spec 5]
      rw [show (SuccIdx.h).base = 5 from rfl, hL]; congr 1
      simp_rw [p1U_mul, p1U_sum, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [p1U_mul, mul_assoc]
      exact congrArg (fun z ↦ p1U R (C p a) * (p1U R (J a l) * z)) (M.cut l .e).1
    by_cases hj : j = .p0x ∨ j = .p0y ∨ j = .p0r
    · rcases hj with rfl | rfl | rfl
      · exact hp_case 0
      · exact hp_case 1
      · exact hp_case 2
    · have hj' : ∀ p : Fin 3, j ≠ p0Idx p := fun p hp ↦
        hj (by fin_cases p <;> simp [p0Idx] at hp <;> simp [hp])
      simp only [hrm0 hj', p1U_zero, zero_mul, Finset.sum_const_zero]
      symm; refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [val_uSingle, ite_eq_right (fun ⟨h, _⟩ ↦ hj' p h)]
  · simp only [hi, ↓reduceIte, p1U_zero, mul_zero]
    symm; refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [val_uSingle, ite_eq_right (fun ⟨_, h⟩ ↦ hi h)]

lemma uG0Mat_mem (C : Fin 3 → Fin 3 → pathAlgebra R (P1V withPin))
    (hC : ∀ p r, HasSpec R (P1V.of withPin (p0Base p)) (P1V.of withPin (rm1Base0 r))
      (rm1Deg0 r - p0Deg p) (C p r))
    {d : ℤ} {v : Fin 3 → (p1LocU R withPin).A}
    (hv : ∀ a, v a ∈ (p1LocU R withPin).grading (d - rm1Deg0 a)) :
    uG0Mat R C v ∈ TwistEnd.gr (p1SuccDataU R withPin) d := by
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  have hs : (∑ a : Fin 3, p1U R (C p a) * v a * p1U R (at_ R)) ∈
      (p1LocU R withPin).grading (d - p0Deg p) := by
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    have hm := SetLike.mul_mem_graded (SetLike.mul_mem_graded (p1U_mem R (hC p a).deg) (hv a))
      (p1U_mem R (c0_t R).spec.deg)
    rwa [show rm1Deg0 a - p0Deg p + (d - rm1Deg0 a) + 0 = d - p0Deg p by ring] at hm
  exact uSingle_mem_of_deg R hs (by fin_cases p <;> simp [p0Idx, p0Deg])

lemma uG0Mat_cut (C : Fin 3 → Fin 3 → pathAlgebra R (P1V withPin))
    (v : Fin 3 → (p1LocU R withPin).A) :
    sToUMat R withPin (sIdem R 0) * uG0Mat R C v = uG0Mat R C v ∧
      uG0Mat R C v * sToUMat R withPin (sIdem R 5) = uG0Mat R C v := by
  unfold uG0Mat
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ (uSingle_cut R (vL := 0) (vR := 5)
      (by fin_cases p <;> rfl) rfl _).1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ (uSingle_cut R (vL := 0) (vR := 5)
      (by fin_cases p <;> rfl) rfl _).2

lemma dLin_single_of_delta_right_zero {k : Type} [CommRing k]
    {A : DifferentialGradedAlgebra.{0, 0} k} {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data A ι) (a b : ι) (q : ℤ) (x : A.A)
    (hx : x ∈ A.grading q) (hxl : T.f a * x = x) (hxr : x * T.f b = x)
    (hδb : ∀ l, T.δ b l = 0) :
    TwistEnd.dLin T (TwistEnd.single T a b x) =
      (∑ j : ι, TwistEnd.single T j b (T.δ j a * x)) +
        ((T.deg a).negOnePow : ℤ) • TwistEnd.single T a b (A.d x) := by
  have hm := TwistEnd.single_mem T a b hx
  have hdxL : T.f a * A.d x = A.d x := by
    have := DGA.leibniz_left A (T.f_mem a) x
    rw [hxl, T.f_d a, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul] at this
    exact this.symm
  have hdxR : A.d x * T.f b = A.d x := by
    have := DGA.leibniz_left A hx (T.f b)
    rw [hxr, T.f_d b, mul_zero, smul_zero, add_zero] at this
    exact this.symm
  have hv : ∀ u v y j l, TwistEnd.val T (TwistEnd.single T u v y) j l =
      if j = u ∧ l = v then T.f u * y * T.f v else 0 := fun _ _ _ _ _ ↦ rfl
  refine TwistEnd.ext T fun j l ↦ ?_
  rw [TwistEnd.val_dLin_homog T hm j l, TwistEnd.val_add, TwistEnd.val_sum, TwistEnd.val_zsmul]
  have s3 : ∑ i : ι, TwistEnd.val T (TwistEnd.single T a b x) j i * T.δ i l = 0 := by
    rw [Finset.sum_eq_single b (fun i _ hi ↦ by
      rw [hv, ite_eq_right (fun ⟨_, h⟩ ↦ hi h), zero_mul]) (by simp), hδb l, mul_zero]
  rw [s3, smul_zero, sub_zero]
  have s1 : ∑ i : ι, T.δ j i * TwistEnd.val T (TwistEnd.single T a b x) i l =
      ∑ r : ι, TwistEnd.val T (TwistEnd.single T r b (T.δ r a * x)) j l := by
    rw [Finset.sum_eq_single a (fun i _ hi ↦ by
      rw [hv, ite_eq_right (fun ⟨h, _⟩ ↦ hi h), mul_zero]) (by simp),
      Finset.sum_eq_single j (fun r _ hr ↦ by
        rw [hv, ite_eq_right (fun ⟨h, _⟩ ↦ hr h.symm)]) (by simp),
      hv, hv, hxl, hxr]
    by_cases hlb : l = b
    · subst hlb
      simp only [and_self, ↓reduceIte]
      rw [← mul_assoc (T.f j), T.δ_left j a, mul_assoc, hxr]
    · simp only [hlb, and_false, ↓reduceIte, mul_zero]
  have s2 : TwistCol.sgn T j • A.d (TwistEnd.val T (TwistEnd.single T a b x) j l) =
      ((T.deg a).negOnePow : ℤ) • TwistEnd.val T (TwistEnd.single T a b (A.d x)) j l := by
    rw [hv, hv, hxl, hxr, hdxL, hdxR]
    by_cases hjl : j = a ∧ l = b
    · rcases hjl with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
    · simp only [hjl, ↓reduceIte, map_zero, smul_zero]
  rw [s1, s2]

lemma uSingle_delta_p1 (j : SuccIdx) : p1SuccDelta R withPin j .p1 = 0 := by cases j <;> rfl
lemma uSingle_delta_p0x (j : SuccIdx) : p1SuccDelta R withPin j .p0x = 0 := by cases j <;> rfl
lemma uSingle_delta_p0y (j : SuccIdx) : p1SuccDelta R withPin j .p0y = 0 := by cases j <;> rfl
lemma uSingle_delta_h (l : SuccIdx) : (p1SuccDataU R withPin).δ .h l = 0 := by
  change p1U R (p1SuccDelta R withPin .h l) = 0
  rw [show p1SuccDelta R withPin .h l = 0 from rfl, p1U_zero]

lemma uSingle_sum_delta_zero (a : SuccIdx) (hδ : ∀ j, p1SuccDelta R withPin j a = 0)
    (x : (p1LocU R withPin).A) :
    ∑ j : SuccIdx, uSingle R j .h ((p1SuccDataU R withPin).δ j a * x) = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by
    change uSingle R j .h (p1U R (p1SuccDelta R withPin j a) * x) = 0
    rw [hδ j, p1U_zero, zero_mul, uSingle_zero]

lemma uSingle_sum_delta_p0r (x : (p1LocU R withPin).A) :
    ∑ j : SuccIdx, uSingle R j .h ((p1SuccDataU R withPin).δ j .p0r * x) =
      uSingle R .p0x .h (p1U R (yP R) * x) + uSingle R .p0y .h (p1U R (-xP R) * x) := by
  have hsum : ∀ f : SuccIdx → SMatU R withPin, ∑ j : SuccIdx, f j =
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
  have h0 : ∀ j : SuccIdx, p1SuccDelta R withPin j .p0r = 0 →
      uSingle R j .h ((p1SuccDataU R withPin).δ j .p0r * x) = 0 := fun j hj ↦ by
    change uSingle R j .h (p1U R (p1SuccDelta R withPin j .p0r) * x) = 0
    rw [hj, p1U_zero, zero_mul, uSingle_zero]
  simp only [h0 .p0r rfl, h0 .p1 rfl, h0 (.r0a _) rfl, h0 (.r0b _) rfl, h0 (.r0c _) rfl,
    h0 .r0q rfl, h0 (.r1a _) rfl, h0 (.r1b _) rfl, h0 (.r1c _) rfl, h0 .r1q rfl,
    h0 .e rfl, h0 .h rfl, h0 .q0 rfl, h0 .q1r rfl, h0 .q1x rfl, h0 .q1y rfl, add_zero]; rfl

lemma d_mul3_closed {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}
    {x y z : A.A} {qy : ℤ} (hx : x ∈ A.grading 0) (hy : y ∈ A.grading qy)
    (hdx : A.d x = 0) (hdz : A.d z = 0) :
    A.d (x * y * z) = x * A.d y * z := by
  rw [DGA.leibniz_left A (SetLike.mul_mem_graded hx hy), hdz, mul_zero, smul_zero, add_zero,
    DGA.leibniz_left A hx, hdx, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]

set_option maxHeartbeats 800000 in
lemma sDU_uG1 (g : (p1LocU R withPin).A) (hg : g ∈ (p1LocU R withPin).grading (-1)) :
    TwistEnd.dLin (p1SuccDataU R withPin) (uSingle R .p1 .h (p1U R (rm1Iota1 R) * g * p1U R (at_ R))) =
      uSingle R .p1 .h (p1U R (rm1Iota1 R) * (p1LocU R withPin).d g * p1U R (at_ R)) := by
  dsimp only [rm1Iota1]
  have hi := c0_iota01 (withPin := withPin) R
  have ht := c0_t (withPin := withPin) R
  have hx_mem : p1U R (aiota01 R) * g * p1U R (at_ R) ∈ (p1LocU R withPin).grading (-1) := by
    have := SetLike.mul_mem_graded (SetLike.mul_mem_graded (p1U_mem R hi.spec.deg) hg)
      (p1U_mem R ht.spec.deg)
    rwa [show (0 : ℤ) + -1 + 0 = -1 by ring] at this
  have hxL : (p1SuccDataU R withPin).f .p1 * (p1U R (aiota01 R) * g * p1U R (at_ R)) =
      p1U R (aiota01 R) * g * p1U R (at_ R) := by
    change p1U R (eP1 R 0) * _ = _
    rw [← mul_assoc, ← mul_assoc, ← p1U_mul, eP1_mul_left R hi.spec 0]
  have hxR : p1U R (aiota01 R) * g * p1U R (at_ R) * (p1SuccDataU R withPin).f .h =
      p1U R (aiota01 R) * g * p1U R (at_ R) := by
    change _ * p1U R (eP1 R 5) = _
    rw [mul_assoc, ← p1U_mul, mul_eP1_right R ht.spec 5]
  rw [dLin_single_of_delta_right_zero (p1SuccDataU R withPin) .p1 .h (-1) _ hx_mem hxL hxR
      (uSingle_delta_h R),
    uSingle_sum_delta_zero R .p1 (uSingle_delta_p1 R), zero_add,
    show (((p1SuccDataU R withPin).deg .p1).negOnePow : ℤ) = 1 from rfl, one_smul,
    d_mul3_closed (p1U_mem R hi.spec.deg) hg
      (by rw [p1U_d, hi.closed, p1U_zero]) (by rw [p1U_d, ht.closed, p1U_zero])]

lemma uSingle_neg (a b : SuccIdx) (x : (p1LocU R withPin).A) :
    uSingle R a b (-x) = -uSingle R a b x := by
  refine TwistEnd.ext _ fun j i ↦ ?_
  change TwistEnd.val _ (uSingle R a b (-x)) j i = -TwistEnd.val _ (uSingle R a b x) j i
  rw [val_uSingle, val_uSingle]
  split_ifs
  · rw [mul_neg, neg_mul]
  · rw [neg_zero]

set_option maxHeartbeats 800000 in
lemma sDU_uG0Mat (C : Fin 3 → Fin 3 → pathAlgebra R (P1V withPin))
    (hC : ∀ p r, HasSpec R (P1V.of withPin (p0Base p)) (P1V.of withPin (rm1Base0 r))
      (rm1Deg0 r - p0Deg p) (C p r))
    (hdC : ∀ p r, (∑ q : Fin 3, p0Delta R p q * C q r) +
        ((p0Deg p).negOnePow : ℤ) • dP1 (withPin := withPin) R (C p r) =
      ∑ s : Fin 3, C p s * rm1Delta0 R s r)
    {v : Fin 3 → (p1LocU R withPin).A}
    (hv : ∀ a, v a ∈ (p1LocU R withPin).grading (-2 - rm1Deg0 a)) :
    TwistEnd.dLin (p1SuccDataU R withPin) (uG0Mat R C v) = uG0Mat R C (fun a ↦
      (∑ b : Fin 3, p1U R (rm1Delta0 R a b) * v b) +
        ((rm1Deg0 a).negOnePow : ℤ) • (p1LocU R withPin).d (v a)) := by
  have hx_mem : ∀ p : Fin 3, (∑ a : Fin 3, p1U R (C p a) * v a * p1U R (at_ R)) ∈
      (p1LocU R withPin).grading (-2 - p0Deg p) := fun p ↦ Submodule.sum_mem _ fun a _ ↦ by
    have hm := SetLike.mul_mem_graded (SetLike.mul_mem_graded (p1U_mem R (hC p a).deg) (hv a))
      (p1U_mem R (c0_t R).spec.deg)
    rwa [show rm1Deg0 a - p0Deg p + (-2 - rm1Deg0 a) + 0 = -2 - p0Deg p by ring] at hm
  have hxL : ∀ p : Fin 3, (p1SuccDataU R withPin).f (p0Idx p) *
      (∑ a : Fin 3, p1U R (C p a) * v a * p1U R (at_ R)) =
      ∑ a : Fin 3, p1U R (C p a) * v a * p1U R (at_ R) := fun p ↦ by
    change p1U R (eP1 R (p0Idx p).base) * _ = _
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hb : (p0Idx p).base = p0Base p := by fin_cases p <;> rfl
    rw [hb, ← mul_assoc, ← mul_assoc, ← p1U_mul, eP1_mul_left R (hC p a) (p0Base p)]
  have hxR : ∀ p : Fin 3, (∑ a : Fin 3, p1U R (C p a) * v a * p1U R (at_ R)) *
      (p1SuccDataU R withPin).f .h =
      ∑ a : Fin 3, p1U R (C p a) * v a * p1U R (at_ R) := fun p ↦ by
    change _ * p1U R (eP1 R 5) = _
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ by
      rw [mul_assoc, ← p1U_mul, mul_eP1_right R (c0_t R).spec 5]
  have hd_entry : ∀ p : Fin 3,
      p1U R (p1SuccDelta R withPin (p0Idx p) .p0r) *
          (∑ a : Fin 3, p1U R (C 2 a) * v a * p1U R (at_ R)) +
        ((p0Deg p).negOnePow : ℤ) •
          (p1LocU R withPin).d (∑ a : Fin 3, p1U R (C p a) * v a * p1U R (at_ R)) =
      ∑ a : Fin 3, p1U R (C p a) *
        ((∑ b : Fin 3, p1U R (rm1Delta0 R a b) * v b) +
          ((rm1Deg0 a).negOnePow : ℤ) • (p1LocU R withPin).d (v a)) * p1U R (at_ R) := fun p ↦ by
    rw [map_sum, Finset.smul_sum]
    have hterm : ∀ a : Fin 3,
        ((p0Deg p).negOnePow : ℤ) • (p1LocU R withPin).d (p1U R (C p a) * v a * p1U R (at_ R)) =
        p1U R (((p0Deg p).negOnePow : ℤ) • dP1 R (C p a)) * v a * p1U R (at_ R) +
        p1U R (C p a) * (((rm1Deg0 a).negOnePow : ℤ) • (p1LocU R withPin).d (v a)) *
          p1U R (at_ R) := fun a ↦ by
      rw [DGA.leibniz_left (p1LocU R withPin)
            (SetLike.mul_mem_graded (p1U_mem R (hC p a).deg) (hv a)),
          p1U_d, (c0_t R).closed, p1U_zero, mul_zero, smul_zero, add_zero,
          DGA.leibniz_left (p1LocU R withPin) (p1U_mem R (hC p a).deg), p1U_d,
          add_mul, smul_add, ← smul_mul_assoc, ← smul_mul_assoc,
          ← p1U_zsmul, ← smul_mul_assoc, smul_smul,
          show ((p0Deg p).negOnePow : ℤ) * ((rm1Deg0 a - p0Deg p).negOnePow : ℤ) =
            ((rm1Deg0 a).negOnePow : ℤ) by
            rw [← Units.val_mul, ← Int.negOnePow_add,
              show p0Deg p + (rm1Deg0 a - p0Deg p) = rm1Deg0 a by ring],
          mul_smul_comm]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hdel : p1U R (p1SuccDelta R withPin (p0Idx p) .p0r) *
        ∑ a : Fin 3, p1U R (C 2 a) * v a * p1U R (at_ R) =
        ∑ a : Fin 3, p1U R (∑ q : Fin 3, p0Delta R p q * C q a) * v a * p1U R (at_ R) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hq : ∑ q : Fin 3, p0Delta (withPin := withPin) R p q * C q a =
          p1SuccDelta R withPin (p0Idx p) .p0r * C 2 a := by
        rw [Fin.sum_univ_three]; fin_cases p <;> simp [p0Delta, p1SuccDelta]
      rw [hq, p1U_mul]; simp only [mul_assoc]
    rw [hdel, ← add_assoc, ← Finset.sum_add_distrib]
    have hcomb : ∑ a : Fin 3,
        (p1U R (∑ q : Fin 3, p0Delta R p q * C q a) * v a * p1U R (at_ R) +
         p1U R (((p0Deg p).negOnePow : ℤ) • dP1 R (C p a)) * v a * p1U R (at_ R)) =
        ∑ a : Fin 3, p1U R (C p a) * (∑ b : Fin 3, p1U R (rm1Delta0 R a b) * v b) *
          p1U R (at_ R) := by
      have hstep : ∀ a : Fin 3,
          p1U R (∑ q : Fin 3, p0Delta R p q * C q a) * v a * p1U R (at_ R) +
          p1U R (((p0Deg p).negOnePow : ℤ) • dP1 R (C p a)) * v a * p1U R (at_ R) =
          ∑ s : Fin 3, p1U R (C p s) * (p1U R (rm1Delta0 R s a) * v a) * p1U R (at_ R) := fun a ↦ by
        rw [← add_mul, ← add_mul, ← p1U_add, hdC p a, p1U_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ by rw [p1U_mul, mul_assoc (p1U R (C p s))]
      simp_rw [hstep]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
    rw [hcomb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by rw [mul_add, add_mul]
  unfold uG0Mat
  conv_lhs => rw [map_sum, Fin.sum_univ_three]
  conv_rhs => rw [Fin.sum_univ_three]
  dsimp only [p0Idx]
  rw [dLin_single_of_delta_right_zero (p1SuccDataU R withPin) .p0x .h _ _ (hx_mem 0) (hxL 0) (hxR 0) (uSingle_delta_h R),
    dLin_single_of_delta_right_zero (p1SuccDataU R withPin) .p0y .h _ _ (hx_mem 1) (hxL 1) (hxR 1) (uSingle_delta_h R),
    dLin_single_of_delta_right_zero (p1SuccDataU R withPin) .p0r .h _ _ (hx_mem 2) (hxL 2) (hxR 2) (uSingle_delta_h R),
    uSingle_sum_delta_zero R .p0x (uSingle_delta_p0x R),
    uSingle_sum_delta_zero R .p0y (uSingle_delta_p0y R),
    uSingle_sum_delta_p0r R]
  simp only [zero_add, show (((p1SuccDataU R withPin).deg .p0x).negOnePow : ℤ) = 1 from rfl,
    show (((p1SuccDataU R withPin).deg .p0y).negOnePow : ℤ) = 1 from rfl,
    show (((p1SuccDataU R withPin).deg .p0r).negOnePow : ℤ) = -1 from rfl,
    one_smul, neg_one_zsmul]
  have h0 := hd_entry 0; have h1 := hd_entry 1; have h2 := hd_entry 2
  simp only [p0Idx, p1SuccDelta, p0Deg, Fin.val_zero, Fin.val_one, Fin.val_two,
    np_0', np_m1', one_smul, neg_one_zsmul, p1U_zero, zero_mul, zero_add] at h0 h1 h2
  rw [← h0, ← h1, ← h2, uSingle_add, uSingle_add, uSingle_neg]; abel

/-! ### Explicit `ν`-free `rel6Base` and `rel6SBase` in `SMat R` -/

lemma sMulSpec {a b c d : SuccIdx} {va vb : P1V withPin} {dx : ℤ}
    {x y : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R va vb dx x) (hvb : vb = P1V.of withPin b.base := by rfl) :
    sSingle R a b x * sSingle R c d y = if b = c then sSingle R a d (x * y) else 0 := by
  rw [sSingle_mul, mul_eP1_right R hx b.base hvb]

lemma rm1CompP1_mul_succA_t (c : pathAlgebra R (P1V withPin))
    (J : SuccIdx → pathAlgebra R (P1V withPin)) (k : Fin 3) :
    rm1CompP1 R c J * succA R k * succT R = sSingle R .p1 .h (c * J (.r1a k) * at_ R) := by
  have hat : succA (withPin := withPin) R k * succT R = sSingle R (.r1a k) .h (at_ R) := by
    unfold succA succT
    rw [sMulSpec R (hs_eP1 R 4), ite_eq_left rfl, eP1_mul_left R (c0_t R).spec 4]
  rw [mul_assoc, hat, rm1CompP1, Finset.sum_mul,
    Finset.sum_eq_single (.r1a k) (fun i _ hi ↦ by rw [sSingle_mul, ite_eq_right hi]) (by simp),
    sSingle_mul, ite_eq_left rfl, show (SuccIdx.r1a k).base = 4 from rfl, mul_assoc,
    eP1_mul_left R (c0_t R).spec 4]

lemma rm1CompP0_mul_succA_t (C : Fin 3 → Fin 3 → pathAlgebra R (P1V withPin))
    (J : Fin 3 → SuccIdx → pathAlgebra R (P1V withPin)) (k : Fin 3) :
    rm1CompP0 R C J * succA R k * succT R = sG0Mat R C (fun a ↦ J a (.r1a k)) := by
  have hat : succA (withPin := withPin) R k * succT R = sSingle R (.r1a k) .h (at_ R) := by
    unfold succA succT
    rw [sMulSpec R (hs_eP1 R 4), ite_eq_left rfl, eP1_mul_left R (c0_t R).spec 4]
  rw [mul_assoc, hat, rm1CompP0, sG0Mat, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul,
    Finset.sum_eq_single (.r1a k) (fun i _ hi ↦ by rw [sSingle_mul, ite_eq_right hi]) (by simp),
    sSingle_mul, ite_eq_left rfl, show (SuccIdx.r1a k).base = 4 from rfl, mul_assoc,
    eP1_mul_left R (c0_t R).spec 4, Finset.sum_mul]

/-- The `ν`-free `SMat` base part of `rel6' k` (`k : Fin 3`, `5 ⟶ 1`, deg `-1`). -/
def rel6Base (k : Fin 3) : SMat (withPin := withPin) R :=
  sSingle R .p1 .h (xP R * ar6 R k + aiotaRX R * (aa R k - av R k) * at_ R)

lemma hs_rel6Base (k : Fin 3) :
    HasSpec (withPin := withPin) R 0 5 (-1)
      (xP R * ar6 R k + aiotaRX R * (aa R k - av R k) * at_ R) :=
  ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel6 k) rfl)).add
    (((HasSpec.ofLabel R .iotaRX rfl).mul (hasSpec_sub R (c0_aa R k).spec (c0_av' R k).spec)).mul
      (c0_t R).spec)

lemma rel6Base_mem (k : Fin 3) :
    rel6Base (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) (-1) :=
  sSingle_mem_of_spec R (hs_rel6Base R k) rfl

lemma sD_rel6Base_0 :
    sD (withPin := withPin) R (rel6Base R 0) =
      succIota1 R * succA R 0 * succT R - sPa0 R * succG R -
        sSingle R .p1 .h (rm1Iota1 R * xNu1 R 0 * at_ R) := by
  rw [rel6Base, sD_sSingle R (hs_rel6Base R 0), sum_sSingle_deltaL, sum_sSingle_deltaR]
  simp only [SuccIdx.deg, np_0', one_smul, smul_zero, zero_add, sub_zero]
  rw [succIota1_eq_rm1, rm1CompP1_mul_succA_t,
    show sPa0 (withPin := withPin) R * succG R = sSingle R .p1 .h (xP R * pa0 R * ag R) by
      unfold sPa0 succG; rw [sMulSpec R ((c0_xP R).mul (c0_pa0 R)).spec, ite_eq_left rfl],
    ← sSingle_sub, ← sSingle_sub]
  congr 1
  rw [map_add, dP1_mul_deg0 R (c0_xP R).spec (c0_xP R).closed, dP1_pA R (.rel6 0) rfl,
    dP1_mul_right_closed R ((HasSpec.ofLabel R .iotaRX rfl).mul
      (hasSpec_sub R (c0_aa R 0).spec (c0_av' R 0).spec)) (c0_t R).closed,
    dP1_mul_right_closed R (HasSpec.ofLabel R .iotaRX rfl)
      (by rw [map_sub, (c0_aa R 0).closed, (c0_av' R 0).closed, sub_self]),
    dP1_pA R .iotaRX rfl]
  simp only [p1LabelBoundary, rm1Iota1, rm1J1, xNu1, sub_mul, mul_sub, mul_assoc]; abel

lemma sD_rel6Base_1 :
    sD (withPin := withPin) R (rel6Base R 1) =
      succIota1 R * succA R 1 * succT R + succM R * succG R -
        sSingle R .p1 .h (rm1Iota1 R * xNu1 R 1 * at_ R) := by
  rw [rel6Base, sD_sSingle R (hs_rel6Base R 1), sum_sSingle_deltaL, sum_sSingle_deltaR]
  simp only [SuccIdx.deg, np_0', one_smul, smul_zero, zero_add, sub_zero]
  rw [succIota1_eq_rm1, rm1CompP1_mul_succA_t,
    show succM (withPin := withPin) R * succG R = sSingle R .p1 .h (xP R * aM R * ag R) by
      unfold succM succG; rw [sMulSpec R ((c0_xP R).mul (c0_aM R)).spec, ite_eq_left rfl],
    ← sSingle_add, ← sSingle_sub]
  congr 1
  rw [map_add, dP1_mul_deg0 R (c0_xP R).spec (c0_xP R).closed, dP1_pA R (.rel6 1) rfl,
    dP1_mul_right_closed R ((HasSpec.ofLabel R .iotaRX rfl).mul
      (hasSpec_sub R (c0_aa R 1).spec (c0_av' R 1).spec)) (c0_t R).closed,
    dP1_mul_right_closed R (HasSpec.ofLabel R .iotaRX rfl)
      (by simp [(c0_aa R 1).closed, (c0_av' R 1).closed]),
    dP1_pA R .iotaRX rfl]
  simp only [p1LabelBoundary, rm1Iota1, rm1J1, xNu1, sub_mul, mul_sub, mul_add, mul_assoc]; abel

lemma sD_rel6Base_2 :
    sD (withPin := withPin) R (rel6Base R 2) =
      succIota1 R * succA R 2 * succT R - sPa1 R * succG R -
        sSingle R .p1 .h (rm1Iota1 R * xNu1 R 2 * at_ R) := by
  rw [rel6Base, sD_sSingle R (hs_rel6Base R 2), sum_sSingle_deltaL, sum_sSingle_deltaR]
  simp only [SuccIdx.deg, np_0', one_smul, smul_zero, zero_add, sub_zero]
  rw [succIota1_eq_rm1, rm1CompP1_mul_succA_t,
    show sPa1 (withPin := withPin) R * succG R = sSingle R .p1 .h (xP R * pa1 R * ag R) by
      unfold sPa1 succG; rw [sMulSpec R ((c0_xP R).mul (c0_pa1 R)).spec, ite_eq_left rfl],
    ← sSingle_sub, ← sSingle_sub]
  congr 1
  rw [map_add, dP1_mul_deg0 R (c0_xP R).spec (c0_xP R).closed, dP1_pA R (.rel6 2) rfl,
    dP1_mul_right_closed R ((HasSpec.ofLabel R .iotaRX rfl).mul
      (hasSpec_sub R (c0_aa R 2).spec (c0_av' R 2).spec)) (c0_t R).closed,
    dP1_mul_right_closed R (HasSpec.ofLabel R .iotaRX rfl)
      (by simp [(c0_aa R 2).closed, (c0_av' R 2).closed]),
    dP1_pA R .iotaRX rfl]
  simp only [p1LabelBoundary, rm1Iota1, rm1J1, xNu1, sub_mul, mul_sub, mul_assoc]; abel

/-- The `ν`-free `SMat` base part of `rel6'S k` (`k : Fin 5`, `5 ⟶ 0`, deg `-2`). -/
def rel6SBase : Fin 5 → SMat (withPin := withPin) R
  | 0 => sSingle R .p0r .h (-ar6 R 0) + sSingle R .p0x .h (pA R (.rel6S 0) rfl)
  | 1 => sSingle R .p0r .h (-ar6 R 1) + sSingle R .p0x .h (pA R (.rel6S 1) rfl)
  | 2 => sSingle R .p0x .h (pA R (.rel6S 2) rfl)
  | 3 => sSingle R .p0x .h (pA R (.rel6S 3) rfl)
  | 4 => sSingle R .p0r .h (ar6 R 2) + sSingle R .p0x .h (pA R (.rel6S 4) rfl)

lemma rel6SBase_mem (k : Fin 5) :
    rel6SBase (withPin := withPin) R k ∈ TwistEnd.gr (p1SuccData R withPin) (-2) := by
  fin_cases k
  · exact add_mem (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel6 0) rfl).neg rfl)
      (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel6S 0) rfl) rfl)
  · exact add_mem (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel6 1) rfl).neg rfl)
      (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel6S 1) rfl) rfl)
  · exact sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel6S 2) rfl) rfl
  · exact sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel6S 3) rfl) rfl
  · exact add_mem (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel6 2) rfl) rfl)
      (sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel6S 4) rfl) rfl)

lemma sVal_p0_ext {M N : SMat (withPin := withPin) R}
    (hx : sVal R M .p0x .h = sVal R N .p0x .h)
    (hy : sVal R M .p0y .h = sVal R N .p0y .h)
    (hr : sVal R M .p0r .h = sVal R N .p0r .h)
    (h0M : ∀ j i, ¬ ((j = .p0x ∨ j = .p0y ∨ j = .p0r) ∧ i = .h) → sVal R M j i = 0)
    (h0N : ∀ j i, ¬ ((j = .p0x ∨ j = .p0y ∨ j = .p0r) ∧ i = .h) → sVal R N j i = 0) :
    M = N := by
  refine sVal_ext R fun j i ↦ ?_
  by_cases h : (j = .p0x ∨ j = .p0y ∨ j = .p0r) ∧ i = .h
  · rcases h with ⟨rfl | rfl | rfl, rfl⟩
    · exact hx
    · exact hy
    · exact hr
  · rw [h0M j i h, h0N j i h]

set_option maxHeartbeats 1600000 in
lemma sD_rel6SBase_eq (m : Fin 5) :
    sD (withPin := withPin) R (rel6SBase R m) =
      match m with
      | 0 => succYP R * rel6Base R 0 -
          (-(succIotaRY R * succA R 0 * succT R) - sSpa0 R * succG R) +
          sG0Mat R (rm1Iota00 R) (xNu0 R 0)
      | 1 => succYP R * rel6Base R 1 -
          (-(succIotaRY R * succA R 1 * succT R) + succIotaR0 R * succA R 0 * succT R +
            succMR R false * succG R) -
          sG0Mat R (rm1Iota00 R) (xNu0 R 1) + sG0Mat R (rm1Iota01 R) (xNu0 R 0)
      | 2 => succXP R * rel6Base R 1 -
          (-(succIotaRX R * succA R 1 * succT R) - succIotaR0 R * succA R 2 * succT R +
            succMR R true * succG R) +
          sG0Mat R (rm1Iota01 R) (xNu0 R 2) + sG0Mat R (rm1Iota00 R) (xNu0 R 3)
      | 3 => succXP R * rel6Base R 2 -
          (-(succIotaRX R * succA R 2 * succT R) - sSpa2 R * succG R) +
          sG0Mat R (rm1Iota01 R) (xNu0 R 3)
      | 4 => succXP R * rel6Base R 0 - succYP R * rel6Base R 2 -
          (-(succIotaRX R * succA R 0 * succT R) + succIotaRY R * succA R 2 * succT R -
            succIotaR0 R * succA R 1 * succT R - sSpa1 R * succG R) +
          sG0Mat R (rm1Iota01 R) (xNu0 R 1) + sG0Mat R (rm1Iota00 R) (xNu0 R 2) := by
  have hxp : ∀ k : Fin 3, succXP (withPin := withPin) R * rel6Base R k =
      sSingle R .p0x .h (xP R * ar6 R k + aiotaRX R * (aa R k - av R k) * at_ R) := fun k ↦ by
    unfold succXP rel6Base
    rw [sMulSpec R (hs_eP1 R 0), ite_eq_left rfl, eP1_mul_left R (hs_rel6Base R k) 0]
  have hyp : ∀ k : Fin 3, succYP (withPin := withPin) R * rel6Base R k =
      sSingle R .p0y .h (xP R * ar6 R k + aiotaRX R * (aa R k - av R k) * at_ R) := fun k ↦ by
    unfold succYP rel6Base
    rw [sMulSpec R (hs_eP1 R 0), ite_eq_left rfl, eP1_mul_left R (hs_rel6Base R k) 0]
  have hg_spa0 : sSpa0 (withPin := withPin) R * succG R =
      sSingle R .p0x .h (spa0 R * ag R) + sSingle R .p0r .h (-(pa0 R * ag R)) := by
    unfold sSpa0 succG
    rw [add_mul, sMulSpec R (hs_spa0 R), sMulSpec R (c0_pa0 R).spec.neg,
      ite_eq_left rfl, ite_eq_left rfl, neg_mul]
  have hg_spa1 : sSpa1 (withPin := withPin) R * succG R =
      sSingle R .p0x .h (spa1 R * ag R) + sSingle R .p0r .h (pa1 R * ag R) := by
    unfold sSpa1 succG
    rw [add_mul, sMulSpec R (hs_spa1 R), sMulSpec R (c0_pa1 R).spec,
      ite_eq_left rfl, ite_eq_left rfl]
  have hg_spa2 : sSpa2 (withPin := withPin) R * succG R = sSingle R .p0x .h (spa2 R * ag R) := by
    unfold sSpa2 succG; rw [sMulSpec R (hs_spa2 R), ite_eq_left rfl]
  have hg_mrf : succMR (withPin := withPin) R false * succG R =
      sSingle R .p0x .h (aMR R false * ag R) + sSingle R .p0r .h (-(aM R * ag R)) := by
    unfold succMR succG
    rw [add_mul, sMulSpec R (HasSpec.ofLabel R (.mnR 0 false) rfl),
      sMulSpec R (c0_aM R).spec.neg, ite_eq_left rfl, ite_eq_left rfl, neg_mul]
  have hg_mrt : succMR (withPin := withPin) R true * succG R =
      sSingle R .p0x .h (aMR R true * ag R) := by
    unfold succMR succG
    rw [sMulSpec R (HasSpec.ofLabel R (.mnR 0 true) rfl), ite_eq_left rfl]
  have hiRX : ∀ k : Fin 3, succIotaRX (withPin := withPin) R * succA R k * succT R =
      sG0Mat R (rm1Iota01 R) (fun a ↦ rm1JX R a (.r1a k)) := fun k ↦ by
    rw [succIotaRX_eq_rm1, rm1CompP0_mul_succA_t]
  have hiR0 : ∀ k : Fin 3, succIotaR0 (withPin := withPin) R * succA R k * succT R =
      sG0Mat R (rm1Iota00 R) (fun a ↦ rm1JX R a (.r1a k)) -
        sG0Mat R (rm1Iota01 R) (fun a ↦ rm1JY R a (.r1a k)) := fun k ↦ by
    rw [succIotaR0_eq_rm1, sub_mul, sub_mul, rm1CompP0_mul_succA_t, rm1CompP0_mul_succA_t]
  have hiRY : ∀ k : Fin 3, succIotaRY (withPin := withPin) R * succA R k * succT R =
      sG0Mat R (rm1Iota00 R) (fun a ↦ rm1JY R a (.r1a k)) := fun k ↦ by
    rw [succIotaRY_eq_rm1, rm1CompP0_mul_succA_t]
  have hd_neg_r6 : ∀ k : Fin 3, sD (withPin := withPin) R (sSingle R .p0r .h (-ar6 R k)) =
      sSingle R .p0x .h (yP R * -ar6 R k) + sSingle R .p0y .h (-xP R * -ar6 R k) +
        sSingle R .p0r .h (p1LabelBoundary R (.rel6 k)) := fun k ↦ by
    rw [sD_sSingle R (HasSpec.ofLabel R (.rel6 k) rfl).neg, sum_sSingle_deltaL, sum_sSingle_deltaR,
      map_neg, dP1_pA]
    simp only [SuccIdx.deg, np_m1', neg_one_smul_sMat, sSingle_neg, neg_neg, smul_zero, sub_zero]
  have hd_pos_r6 : ∀ k : Fin 3, sD (withPin := withPin) R (sSingle R .p0r .h (ar6 R k)) =
      sSingle R .p0x .h (yP R * ar6 R k) + sSingle R .p0y .h (-xP R * ar6 R k) -
        sSingle R .p0r .h (p1LabelBoundary R (.rel6 k)) := fun k ↦ by
    rw [sD_sSingle R (HasSpec.ofLabel R (.rel6 k) rfl), sum_sSingle_deltaL, sum_sSingle_deltaR, dP1_pA]
    simp only [SuccIdx.deg, np_m1', neg_one_smul_sMat, smul_zero, sub_eq_add_neg,
      neg_zero, add_zero]
  have hd_r6S : ∀ k : Fin 5, sD (withPin := withPin) R (sSingle R .p0x .h (pA R (.rel6S k) rfl)) =
      sSingle R .p0x .h (p1LabelBoundary R (.rel6S k)) := fun k ↦ by
    rw [sD_sSingle R (HasSpec.ofLabel R (.rel6S k) rfl), sum_sSingle_deltaL, sum_sSingle_deltaR, dP1_pA]
    simp only [SuccIdx.deg, np_0', one_smul, smul_zero, zero_add, sub_zero]
  have hval_sg0 : ∀ (M : Fin 3 → Fin 3 → pathAlgebra R (P1V withPin))
      (v : Fin 3 → pathAlgebra R (P1V withPin)),
      sG0Mat R M v =
        sSingle R .p0x .h (M 0 0 * v 0 * at_ R + M 0 1 * v 1 * at_ R + M 0 2 * v 2 * at_ R) +
        sSingle R .p0y .h (M 1 0 * v 0 * at_ R + M 1 1 * v 1 * at_ R + M 1 2 * v 2 * at_ R) +
        sSingle R .p0r .h (M 2 0 * v 0 * at_ R + M 2 1 * v 1 * at_ R + M 2 2 * v 2 * at_ R) :=
    fun M v ↦ by unfold sG0Mat; simp only [Fin.sum_univ_three, p0Idx]
  have sVal_zero' : ∀ u w, sVal (withPin := withPin) R 0 u w = 0 := fun _ _ ↦ rfl
  have hpull : ∀ (v : Fin 8) (a b : pathAlgebra R (P1V withPin)),
      a = b → eP1 R v * a * eP1 R 5 = eP1 R v * b * eP1 R 5 := by rintro _ _ _ rfl; rfl
  have hneg_pull : ∀ (v : Fin 8) (a : pathAlgebra R (P1V withPin)),
      -(eP1 R v * a * eP1 R 5) = eP1 R v * (-a) * eP1 R 5 := fun _ _ ↦ by simp only [mul_neg, neg_mul]
  have hadd_pull : ∀ (v : Fin 8) (a b : pathAlgebra R (P1V withPin)),
      eP1 R v * a * eP1 R 5 + eP1 R v * b * eP1 R 5 = eP1 R v * (a + b) * eP1 R 5 :=
    fun _ _ _ ↦ by simp only [mul_add, add_mul]
  fin_cases m <;> (
    dsimp only [rel6SBase]
    simp only [sD_add, hd_neg_r6, hd_pos_r6, hd_r6S, hxp, hyp, hg_spa0, hg_spa1, hg_spa2,
      hg_mrf, hg_mrt, hiRX, hiR0, hiRY, hval_sg0, rm1Iota00, rm1Iota01, rm1JX, rm1JY, xNu0,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
      zero_mul, mul_zero, add_zero, zero_add, sSingle_zero]
    refine sVal_ext R fun u w ↦ ?_
    change sVal R _ u w = sVal R _ u w
    by_cases hw : w = .h
    · subst hw
      by_cases hu : u = .p0x ∨ u = .p0y ∨ u = .p0r
      · rcases hu with rfl | rfl | rfl <;>
          simp only [sub_eq_add_neg, sVal_add, sVal_neg, val_sSingle, reduceCtorEq,
            and_self, false_and, ↓reduceIte, add_zero, zero_add, neg_zero, SuccIdx.base,
            hneg_pull, hadd_pull] <;> (
            apply hpull _ _ _
            simp only [p1LabelBoundary, ar6, sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul,
              neg_add, neg_neg, mul_assoc] <;>
            abel_nf)
      · have hux : u ≠ .p0x := fun h ↦ hu (Or.inl h)
        have huy : u ≠ .p0y := fun h ↦ hu (Or.inr (Or.inl h))
        have hur : u ≠ .p0r := fun h ↦ hu (Or.inr (Or.inr h))
        simp only [sub_eq_add_neg, sVal_add, sVal_neg, sVal_zero', val_sSingle, hux, huy, hur,
          false_and, ↓reduceIte, add_zero, neg_zero]
    · simp only [sub_eq_add_neg, sVal_add, sVal_neg, sVal_zero', val_sSingle, hw, and_false,
        ↓reduceIte, add_zero, neg_zero])

set_option maxHeartbeats 800000 in
/-- Construct the full `SuccNuFullData R withPin` package from `SuccNuRel3Data` and a homotopy
`SuccGammaData` witnessing `ν' ∘ j ≈ X ∘ ν`. -/
def mkSuccNuFull (withPin : Bool) (D : SuccNuRel3Data R withPin)
    (G : SuccGammaData R withPin D) : SuccNuFullData R withPin :=
  let g1M : Fin 3 → SMatU R withPin := fun k ↦
    uSingle R .p1 .h (p1U R (rm1Iota1 R) * G.g1 k * p1U R (at_ R))
  let r6 : Fin 3 → SMatU R withPin := fun k ↦ sToUMat R withPin (rel6Base R k) - g1M k
  let r6S_g : Fin 5 → SMatU R withPin
    | 0 => uG0Mat R (rm1Iota00 R) (G.g0 0)
    | 1 => -uG0Mat R (rm1Iota00 R) (G.g0 1) + uG0Mat R (rm1Iota01 R) (G.g0 0)
    | 2 => uG0Mat R (rm1Iota01 R) (G.g0 2) + uG0Mat R (rm1Iota00 R) (G.g0 3)
    | 3 => uG0Mat R (rm1Iota01 R) (G.g0 3)
    | 4 => uG0Mat R (rm1Iota01 R) (G.g0 1) + uG0Mat R (rm1Iota00 R) (G.g0 2)
  let r6S : Fin 5 → SMatU R withPin := fun m ↦ sToUMat R withPin (rel6SBase R m) + r6S_g m
  have hg1M_mem : ∀ k : Fin 3, g1M k ∈ TwistEnd.gr (p1SuccDataU R withPin) (-1) := fun k ↦
    uSingle_mem_of_deg R (q := -1) (by
      have := SetLike.mul_mem_graded
        (SetLike.mul_mem_graded (p1U_mem R (c0_iota01 R).spec.deg) (G.g1_mem k))
        (p1U_mem R (c0_t R).spec.deg)
      rwa [show (0 : ℤ) + -1 + 0 = -1 by ring] at this) rfl
  have hg1M_cut : ∀ k : Fin 3,
      sToUMat R withPin (sIdem R 1) * g1M k = g1M k ∧
        g1M k * sToUMat R withPin (sIdem R 5) = g1M k := fun k ↦
    uSingle_cut R (vL := 1) (vR := 5) (a := .p1) (b := .h) rfl rfl
      (p1U R (rm1Iota1 R) * G.g1 k * p1U R (at_ R))
  have hi00_mem : ∀ k : Fin 4, uG0Mat R (rm1Iota00 R) (G.g0 k) ∈ TwistEnd.gr (p1SuccDataU R withPin) (-2) :=
    fun k ↦ uG0Mat_mem R (rm1Iota00 R) (rm1Iota00_spec R) (G.g0_mem k)
  have hi01_mem : ∀ k : Fin 4, uG0Mat R (rm1Iota01 R) (G.g0 k) ∈ TwistEnd.gr (p1SuccDataU R withPin) (-2) :=
    fun k ↦ uG0Mat_mem R (rm1Iota01 R) (rm1Iota01_spec R) (G.g0_mem k)
  have hu_cut_s : ∀ {vL vR : Fin 8} {M : SMat (withPin := withPin) R},
      sIdem R vL * M = M → M * sIdem R vR = M →
      sToUMat R withPin (sIdem R vL) * sToUMat R withPin M = sToUMat R withPin M ∧
        sToUMat R withPin M * sToUMat R withPin (sIdem R vR) = sToUMat R withPin M :=
    fun hl hr ↦ ⟨by rw [← map_mul, hl], by rw [← map_mul, hr]⟩
  have hdg1M : ∀ k : Fin 3, TwistEnd.dLin (p1SuccDataU R withPin) (g1M k) =
      sToUMat R withPin (succIota1 R) * D.nu k * sToUMat R withPin (succT R) -
        sToUMat R withPin (sSingle R .p1 .h (rm1Iota1 R * xNu1 R k * at_ R)) := fun k ↦ by
    dsimp only [g1M]
    rw [sDU_uG1 R (G.g1 k) (G.g1_mem k), G.d_g1 k, mul_sub, sub_mul, uSingle_sub,
      succIota1_eq_rm1, sToUMat_rm1CompP1_mul_t R (rm1Iota1 R) (rm1J1 R) (c0_iota01 R).spec (D.nu_cut k).2,
      sToUMat_sSingle, p1U_mul, p1U_mul]; rfl
  have hdg0_00 : ∀ k : Fin 4, TwistEnd.dLin (p1SuccDataU R withPin) (uG0Mat R (rm1Iota00 R) (G.g0 k)) =
      uG0Mat R (rm1Iota00 R) (nuJ0Tot D k) - sToUMat R withPin (sG0Mat R (rm1Iota00 R) (xNu0 R k)) -
        uG0Mat R (rm1Iota00 R) (rm1KronDiff R G.g1 k) := fun k ↦ by
    rw [sDU_uG0Mat R (rm1Iota00 R) (rm1Iota00_spec R) (d_rm1Iota00 R) (G.g0_mem k)]
    simp_rw [G.d_g0 k]
    rw [uG0Mat_sub, uG0Mat_sub, sToUMat_sG0Mat]
  have hdg0_01 : ∀ k : Fin 4, TwistEnd.dLin (p1SuccDataU R withPin) (uG0Mat R (rm1Iota01 R) (G.g0 k)) =
      uG0Mat R (rm1Iota01 R) (nuJ0Tot D k) - sToUMat R withPin (sG0Mat R (rm1Iota01 R) (xNu0 R k)) -
        uG0Mat R (rm1Iota01 R) (rm1KronDiff R G.g1 k) := fun k ↦ by
    rw [sDU_uG0Mat R (rm1Iota01 R) (rm1Iota01_spec R) (d_rm1Iota01 R) (G.g0_mem k)]
    simp_rw [G.d_g0 k]
    rw [uG0Mat_sub, uG0Mat_sub, sToUMat_sG0Mat]
  have hk00 : ∀ k : Fin 4, uG0Mat R (rm1Iota00 R) (nuJ0Tot D k) =
      match k with
      | 0 => uG0Mat R (rm1Iota00 R) (nuJ0 D 0) - uG0Mat R (rm1Iota00 R) (nuJY D 0)
      | 1 => uG0Mat R (rm1Iota00 R) (nuJ0 D 1) - uG0Mat R (rm1Iota00 R) (nuJX D 0) +
          uG0Mat R (rm1Iota00 R) (nuJY D 1)
      | 2 => uG0Mat R (rm1Iota00 R) (nuJ0 D 2) - uG0Mat R (rm1Iota00 R) (nuJX D 1) +
          uG0Mat R (rm1Iota00 R) (nuJY D 2)
      | 3 => uG0Mat R (rm1Iota00 R) (nuJ0 D 3) - uG0Mat R (rm1Iota00 R) (nuJX D 2) := fun k ↦ by
    fin_cases k
    · exact uG0Mat_sub R (rm1Iota00 R) (nuJ0 D 0) (nuJY D 0)
    · exact (uG0Mat_add R (rm1Iota00 R) _ _).trans (congrArg (· + _) (uG0Mat_sub R (rm1Iota00 R) _ _))
    · exact (uG0Mat_add R (rm1Iota00 R) _ _).trans (congrArg (· + _) (uG0Mat_sub R (rm1Iota00 R) _ _))
    · exact uG0Mat_sub R (rm1Iota00 R) (nuJ0 D 3) (nuJX D 2)
  have hk01 : ∀ k : Fin 4, uG0Mat R (rm1Iota01 R) (nuJ0Tot D k) =
      match k with
      | 0 => uG0Mat R (rm1Iota01 R) (nuJ0 D 0) - uG0Mat R (rm1Iota01 R) (nuJY D 0)
      | 1 => uG0Mat R (rm1Iota01 R) (nuJ0 D 1) - uG0Mat R (rm1Iota01 R) (nuJX D 0) +
          uG0Mat R (rm1Iota01 R) (nuJY D 1)
      | 2 => uG0Mat R (rm1Iota01 R) (nuJ0 D 2) - uG0Mat R (rm1Iota01 R) (nuJX D 1) +
          uG0Mat R (rm1Iota01 R) (nuJY D 2)
      | 3 => uG0Mat R (rm1Iota01 R) (nuJ0 D 3) - uG0Mat R (rm1Iota01 R) (nuJX D 2) := fun k ↦ by
    fin_cases k
    · exact uG0Mat_sub R (rm1Iota01 R) (nuJ0 D 0) (nuJY D 0)
    · exact (uG0Mat_add R (rm1Iota01 R) _ _).trans (congrArg (· + _) (uG0Mat_sub R (rm1Iota01 R) _ _))
    · exact (uG0Mat_add R (rm1Iota01 R) _ _).trans (congrArg (· + _) (uG0Mat_sub R (rm1Iota01 R) _ _))
    · exact uG0Mat_sub R (rm1Iota01 R) (nuJ0 D 3) (nuJX D 2)
  have hi00_nuR : ∀ k : Fin 4,
      sToUMat R withPin (succIota00 R) * D.nuR k * sToUMat R withPin (succT R) =
        uG0Mat R (rm1Iota00 R) (nuJ0 D k) := fun k ↦ by
    rw [succIota00_eq_rm1, sToUMat_rm1CompP0_mul_t R _ (rm1Iota00_spec R) _ (D.nuR_cut k).2]; rfl
  have hi01_nuR : ∀ k : Fin 4,
      sToUMat R withPin (succIota01 R) * D.nuR k * sToUMat R withPin (succT R) =
        uG0Mat R (rm1Iota01 R) (nuJ0 D k) := fun k ↦ by
    rw [succIota01_eq_rm1, sToUMat_rm1CompP0_mul_t R _ (rm1Iota01_spec R) _ (D.nuR_cut k).2]; rfl
  have hiRX_nu : ∀ k : Fin 3,
      sToUMat R withPin (succIotaRX R) * D.nu k * sToUMat R withPin (succT R) =
        uG0Mat R (rm1Iota01 R) (nuJX D k) := fun k ↦ by
    rw [succIotaRX_eq_rm1, sToUMat_rm1CompP0_mul_t R _ (rm1Iota01_spec R) _ (D.nu_cut k).2]; rfl
  have hiRY_nu : ∀ k : Fin 3,
      sToUMat R withPin (succIotaRY R) * D.nu k * sToUMat R withPin (succT R) =
        uG0Mat R (rm1Iota00 R) (nuJY D k) := fun k ↦ by
    rw [succIotaRY_eq_rm1, sToUMat_rm1CompP0_mul_t R _ (rm1Iota00_spec R) _ (D.nu_cut k).2]; rfl
  have hiR0_nu : ∀ k : Fin 3,
      sToUMat R withPin (succIotaR0 R) * D.nu k * sToUMat R withPin (succT R) =
        uG0Mat R (rm1Iota00 R) (nuJX D k) - uG0Mat R (rm1Iota01 R) (nuJY D k) := fun k ↦ by
    rw [succIotaR0_eq_rm1, map_sub, sub_mul, sub_mul,
      sToUMat_rm1CompP0_mul_t R _ (rm1Iota00_spec R) _ (D.nu_cut k).2,
      sToUMat_rm1CompP0_mul_t R _ (rm1Iota01_spec R) _ (D.nu_cut k).2]; rfl
  have hgK00_0 : uG0Mat R (rm1Iota00 R) (rm1KronDiff R G.g1 0) =
      uSingle R .p0y .h (p1U R (aiota01 R) * G.g1 0 * p1U R (at_ R)) :=
    uG0Mat_rm1Iota00_y R (G.g1 0)
  have hgK00_1 : uG0Mat R (rm1Iota00 R) (rm1KronDiff R G.g1 1) =
      uSingle R .p0x .h (p1U R (aiota00 R) * G.g1 0 * p1U R (at_ R)) -
        uSingle R .p0y .h (p1U R (aiota01 R) * G.g1 1 * p1U R (at_ R)) :=
    (uG0Mat_sub R _ _ _).trans (congrArg₂ (· - ·) (uG0Mat_rm1Iota00_x R _) (uG0Mat_rm1Iota00_y R _))
  have hgK00_2 : uG0Mat R (rm1Iota00 R) (rm1KronDiff R G.g1 2) =
      uSingle R .p0x .h (p1U R (aiota00 R) * G.g1 1 * p1U R (at_ R)) -
        uSingle R .p0y .h (p1U R (aiota01 R) * G.g1 2 * p1U R (at_ R)) :=
    (uG0Mat_sub R _ _ _).trans (congrArg₂ (· - ·) (uG0Mat_rm1Iota00_x R _) (uG0Mat_rm1Iota00_y R _))
  have hgK00_3 : uG0Mat R (rm1Iota00 R) (rm1KronDiff R G.g1 3) =
      uSingle R .p0x .h (p1U R (aiota00 R) * G.g1 2 * p1U R (at_ R)) :=
    uG0Mat_rm1Iota00_x R (G.g1 2)
  have hgK01_0 : uG0Mat R (rm1Iota01 R) (rm1KronDiff R G.g1 0) =
      uSingle R .p0x .h (p1U R (aiota00 R) * G.g1 0 * p1U R (at_ R)) :=
    uG0Mat_rm1Iota01_y R (G.g1 0)
  have hgK01_1 : uG0Mat R (rm1Iota01 R) (rm1KronDiff R G.g1 1) =
      uSingle R .p0x .h (p1U R (aiota01 R) * G.g1 0 * p1U R (at_ R)) -
        uSingle R .p0x .h (p1U R (aiota00 R) * G.g1 1 * p1U R (at_ R)) :=
    (uG0Mat_sub R _ _ _).trans (congrArg₂ (· - ·) (uG0Mat_rm1Iota01_x R _) (uG0Mat_rm1Iota01_y R _))
  have hgK01_2 : uG0Mat R (rm1Iota01 R) (rm1KronDiff R G.g1 2) =
      uSingle R .p0x .h (p1U R (aiota01 R) * G.g1 1 * p1U R (at_ R)) -
        uSingle R .p0x .h (p1U R (aiota00 R) * G.g1 2 * p1U R (at_ R)) :=
    (uG0Mat_sub R _ _ _).trans (congrArg₂ (· - ·) (uG0Mat_rm1Iota01_x R _) (uG0Mat_rm1Iota01_y R _))
  have hgK01_3 : uG0Mat R (rm1Iota01 R) (rm1KronDiff R G.g1 3) =
      uSingle R .p0x .h (p1U R (aiota01 R) * G.g1 2 * p1U R (at_ R)) :=
    uG0Mat_rm1Iota01_x R (G.g1 2)
  have hxp_g1 : ∀ k : Fin 3, sToUMat R withPin (succXP R) * g1M k =
      uSingle R .p0x .h (p1U R (aiota01 R) * G.g1 k * p1U R (at_ R)) := fun k ↦
    sToUMat_succXP_mul_uSingle_p1 R _
  have hyp_g1 : ∀ k : Fin 3, sToUMat R withPin (succYP R) * g1M k =
      uSingle R .p0y .h (p1U R (aiota01 R) * G.g1 k * p1U R (at_ R)) := fun k ↦
    sToUMat_succYP_mul_uSingle_p1 R _
  { nu := D.nu
    nuR := D.nuR
    rel3 := D.rel3
    rel3S := D.rel3S
    rel6 := r6
    rel6S := r6S
    nu_mem := D.nu_mem
    nuR_mem := D.nuR_mem
    rel3_mem := D.rel3_mem
    rel3S_mem := D.rel3S_mem
    rel6_mem := fun k ↦ Submodule.sub_mem _ (sToUMat_mem (rel6Base_mem R k)) (hg1M_mem k)
    rel6S_mem := fun m ↦ Submodule.add_mem _ (sToUMat_mem (rel6SBase_mem R m)) (by
      fin_cases m
      · exact hi00_mem 0
      · exact Submodule.add_mem _ (Submodule.neg_mem _ (hi00_mem 1)) (hi01_mem 0)
      · exact Submodule.add_mem _ (hi01_mem 2) (hi00_mem 3)
      · exact hi01_mem 3
      · exact Submodule.add_mem _ (hi01_mem 1) (hi00_mem 2))
    nu_cut := D.nu_cut
    nuR_cut := D.nuR_cut
    rel3_cut := D.rel3_cut
    rel3S_cut := D.rel3S_cut
    rel6_cut := fun k ↦ uCut_sub R
      (hu_cut_s (sSingle_idem_l R (a := 1) (u := .p1) (v := .h) rfl _)
        (sSingle_idem_r R (b := 5) (u := .p1) (v := .h) rfl _)) (hg1M_cut k)
    rel6S_cut := fun m ↦ uCut_add R
      (by have hcut2 : ∀ (x y : pathAlgebra R (P1V withPin)),
              sToUMat R withPin (sIdem R 0) * sToUMat R withPin (sSingle R .p0r .h x + sSingle R .p0x .h y) =
                sToUMat R withPin (sSingle R .p0r .h x + sSingle R .p0x .h y) ∧
              sToUMat R withPin (sSingle R .p0r .h x + sSingle R .p0x .h y) * sToUMat R withPin (sIdem R 5) =
                sToUMat R withPin (sSingle R .p0r .h x + sSingle R .p0x .h y) := fun x y ↦
            hu_cut_s
              (sIdem_mul_add R (sSingle_idem_l R (a := 0) (u := .p0r) (v := .h) rfl x)
                (sSingle_idem_l R (a := 0) (u := .p0x) (v := .h) rfl y))
              (add_mul_sIdem R (sSingle_idem_r R (b := 5) (u := .p0r) (v := .h) rfl x)
                (sSingle_idem_r R (b := 5) (u := .p0x) (v := .h) rfl y))
          have hcut1 : ∀ (y : pathAlgebra R (P1V withPin)),
              sToUMat R withPin (sIdem R 0) * sToUMat R withPin (sSingle R .p0x .h y) =
                sToUMat R withPin (sSingle R .p0x .h y) ∧
              sToUMat R withPin (sSingle R .p0x .h y) * sToUMat R withPin (sIdem R 5) =
                sToUMat R withPin (sSingle R .p0x .h y) := fun y ↦
            hu_cut_s (sSingle_idem_l R (a := 0) (u := .p0x) (v := .h) rfl y)
              (sSingle_idem_r R (b := 5) (u := .p0x) (v := .h) rfl y)
          fin_cases m
          · exact hcut2 _ _
          · exact hcut2 _ _
          · exact hcut1 _
          · exact hcut1 _
          · exact hcut2 _ _)
      (by fin_cases m
          · exact uG0Mat_cut R _ _
          · exact ⟨by rw [mul_add, mul_neg, (uG0Mat_cut R _ _).1, (uG0Mat_cut R _ _).1],
                   by rw [add_mul, neg_mul, (uG0Mat_cut R _ _).2, (uG0Mat_cut R _ _).2]⟩
          · exact uCut_add R (uG0Mat_cut R _ _) (uG0Mat_cut R _ _)
          · exact uG0Mat_cut R _ _
          · exact uCut_add R (uG0Mat_cut R _ _) (uG0Mat_cut R _ _))
    d_nu := D.d_nu
    d_nuR0 := D.d_nuR0
    d_nuR1 := D.d_nuR1
    d_nuR2 := D.d_nuR2
    d_nuR3 := D.d_nuR3
    d_rel3_0 := D.d_rel3_0
    d_rel3_1 := D.d_rel3_1
    d_rel3S_0 := D.d_rel3S_0
    d_rel3S_1 := D.d_rel3S_1
    d_rel3S_2 := D.d_rel3S_2
    d_rel6_0 := by
      dsimp only [r6]
      rw [map_sub, sToUMat_d, sD_rel6Base_0, map_sub, map_sub, map_mul, map_mul, map_mul,
        hdg1M 0, mul_sub, sub_mul]; abel
    d_rel6_1 := by
      dsimp only [r6]
      rw [map_sub, sToUMat_d, sD_rel6Base_1, map_sub, map_add, map_mul, map_mul, map_mul,
        hdg1M 1, mul_sub, sub_mul]; abel
    d_rel6_2 := by
      dsimp only [r6]
      rw [map_sub, sToUMat_d, sD_rel6Base_2, map_sub, map_sub, map_mul, map_mul, map_mul,
        hdg1M 2, mul_sub, sub_mul]; abel
    d_rel6S_0 := by
      dsimp only [r6S, r6S_g, r6]
      rw [map_add, sToUMat_d, sD_rel6SBase_eq R 0, hdg0_00 0, hk00 0, hgK00_0]
      dsimp only
      simp only [map_add, map_sub, map_neg, map_mul, mul_sub, sub_mul, mul_neg, neg_mul,
        hyp_g1, hi00_nuR, hiRY_nu]; abel
    d_rel6S_1 := by
      dsimp only [r6S, r6S_g, r6]
      rw [map_add, map_add, map_neg, sToUMat_d, sD_rel6SBase_eq R 1, hdg0_00 1, hdg0_01 0,
        hk00 1, hk01 0, hgK00_1, hgK01_0]
      dsimp only
      simp only [map_add, map_sub, map_neg, map_mul, mul_sub, sub_mul, mul_neg, neg_mul,
        hyp_g1, hi00_nuR, hi01_nuR, hiR0_nu, hiRY_nu]; abel
    d_rel6S_2 := by
      dsimp only [r6S, r6S_g, r6]
      rw [map_add, map_add, sToUMat_d, sD_rel6SBase_eq R 2, hdg0_01 2, hdg0_00 3,
        hk01 2, hk00 3, hgK01_2, hgK00_3]
      dsimp only
      simp only [map_add, map_sub, map_neg, map_mul, mul_sub, sub_mul, mul_neg, neg_mul,
        hxp_g1, hi00_nuR, hi01_nuR, hiR0_nu, hiRX_nu]; abel
    d_rel6S_3 := by
      dsimp only [r6S, r6S_g, r6]
      rw [map_add, sToUMat_d, sD_rel6SBase_eq R 3, hdg0_01 3, hk01 3, hgK01_3]
      dsimp only
      simp only [map_add, map_sub, map_neg, map_mul, mul_sub, sub_mul, mul_neg, neg_mul,
        hxp_g1, hi01_nuR, hiRX_nu]; abel
    d_rel6S_4 := by
      dsimp only [r6S, r6S_g, r6]
      rw [map_add, map_add, sToUMat_d, sD_rel6SBase_eq R 4, hdg0_01 1, hdg0_00 2,
        hk01 1, hk00 2, hgK01_1, hgK00_2]
      dsimp only
      simp only [map_add, map_sub, map_neg, map_mul, mul_sub, sub_mul, mul_neg, neg_mul,
        hxp_g1, hyp_g1, hi00_nuR, hi01_nuR, hiR0_nu, hiRX_nu, hiRY_nu]; abel }

end MkSuccNuFull

/-! ## Section 4: Pin-forgetting on `SuccNuFullData` -/

section SuccNuFullForget

variable (R : Type) [CommRing R]

lemma p1SuccForgetAlg_sToUMat (M_f : SMat (withPin := false) R)
    (M_t : SMat (withPin := true) R)
    (h : ∀ j i, p1ForgetAlgHom R (sVal R M_f j i) = sVal R M_t j i) :
    p1SuccForgetAlg R (sToUMat R false M_f) = sToUMat R true M_t :=
  TwistEnd.ext _ fun j i ↦
    (p1LocForgetU_apply_incl R (sVal R M_f j i)).trans
      (congrArg (p1LocUHom R true).toAlgebraHom (h j i))

lemma p1Forget_sSingle (a b : SuccIdx)
    (x : pathAlgebra R (P1V false)) (y : pathAlgebra R (P1V true))
    (h : p1ForgetAlgHom R x = y) :
    ∀ j i, p1ForgetAlgHom R (sVal R (sSingle R a b x) j i) = sVal R (sSingle R a b y) j i := by
  intro j i
  rw [val_sSingle, val_sSingle]
  split_ifs
  · rw [map_mul, map_mul, p1ForgetAlgHom_eP1, p1ForgetAlgHom_eP1, h]
  · exact map_zero _

lemma fg_single (a b : SuccIdx)
    (x : pathAlgebra R (P1V false)) (y : pathAlgebra R (P1V true))
    (h : p1ForgetAlgHom R x = y) :
    p1SuccForgetAlg R (sToUMat R false (sSingle R a b x)) = sToUMat R true (sSingle R a b y) :=
  p1SuccForgetAlg_sToUMat R _ _ (p1Forget_sSingle R a b x y h)

lemma fg_add {M_f N_f : SMat (withPin := false) R} {M_t N_t : SMat (withPin := true) R}
    (hM : p1SuccForgetAlg R (sToUMat R false M_f) = sToUMat R true M_t)
    (hN : p1SuccForgetAlg R (sToUMat R false N_f) = sToUMat R true N_t) :
    p1SuccForgetAlg R (sToUMat R false (M_f + N_f)) = sToUMat R true (M_t + N_t) := by
  rw [map_add, map_add, map_add, hM, hN]

lemma fg_sub {M_f N_f : SMat (withPin := false) R} {M_t N_t : SMat (withPin := true) R}
    (hM : p1SuccForgetAlg R (sToUMat R false M_f) = sToUMat R true M_t)
    (hN : p1SuccForgetAlg R (sToUMat R false N_f) = sToUMat R true N_t) :
    p1SuccForgetAlg R (sToUMat R false (M_f - N_f)) = sToUMat R true (M_t - N_t) := by
  rw [map_sub, map_sub, map_sub, hM, hN]

lemma fg_sum {α : Type*} (s : Finset α)
    (f : α → SMat (withPin := false) R) (g : α → SMat (withPin := true) R)
    (h : ∀ a ∈ s, p1SuccForgetAlg R (sToUMat R false (f a)) = sToUMat R true (g a)) :
    p1SuccForgetAlg R (sToUMat R false (∑ a ∈ s, f a)) = sToUMat R true (∑ a ∈ s, g a) := by
  rw [map_sum, map_sum, map_sum]; exact Finset.sum_congr rfl h

lemma fg_rm1J1 (i : SuccIdx) :
    p1ForgetAlgHom R (rm1J1 (withPin := false) R i) = rm1J1 (withPin := true) R i := by
  cases i <;>
    simp [rm1J1, rm1J1_r1q, tele3, p1ForgetAlgHom_pA]

lemma fg_rm1J0 (a : Fin 3) (i : SuccIdx) :
    p1ForgetAlgHom R (rm1J0 (withPin := false) R a i) = rm1J0 (withPin := true) R a i := by
  unfold rm1J0; split <;>
    simp [rm1J0_r0q_x, p1ForgetAlgHom_pA]

lemma fg_rm1JX (a : Fin 3) (i : SuccIdx) :
    p1ForgetAlgHom R (rm1JX (withPin := false) R a i) = rm1JX (withPin := true) R a i := by
  unfold rm1JX; split <;> simp [p1ForgetAlgHom_pA]

lemma fg_rm1JY (a : Fin 3) (i : SuccIdx) :
    p1ForgetAlgHom R (rm1JY (withPin := false) R a i) = rm1JY (withPin := true) R a i := by
  unfold rm1JY; split <;> simp [iotaW, p1ForgetAlgHom_pA]

lemma fg_rm1CompP0
    (Cf : Fin 3 → Fin 3 → pathAlgebra R (P1V false))
    (Ct : Fin 3 → Fin 3 → pathAlgebra R (P1V true))
    (hC : ∀ p r, p1ForgetAlgHom R (Cf p r) = Ct p r)
    (Jf : Fin 3 → SuccIdx → pathAlgebra R (P1V false))
    (Jt : Fin 3 → SuccIdx → pathAlgebra R (P1V true))
    (hJ : ∀ r i, p1ForgetAlgHom R (Jf r i) = Jt r i) :
    p1SuccForgetAlg R (sToUMat R false (rm1CompP0 R Cf Jf)) =
      sToUMat R true (rm1CompP0 R Ct Jt) :=
  fg_sum R _ _ _ fun p _ ↦ fg_sum R _ _ _ fun i _ ↦ fg_single R _ _ _ _ (by
    rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [map_mul, hC, hJ])

/-- Push a `SuccNuFullData R false` package forward along `p1SuccForgetAlg R` to `withPin = true`. -/
def succNuFullForget (D : SuccNuFullData R false) : SuccNuFullData R true :=
  let F := p1SuccForgetAlg R
  have hmem := (p1SuccForgetHom R).map_grading
  have hd : ∀ M, TwistEnd.dLin (p1SuccDataU R true) (F M) =
      F (TwistEnd.dLin (p1SuccDataU R false) M) := fun M ↦ ((p1SuccForgetHom R).map_d M).symm
  have hIdem : ∀ v : Fin 8, F (sToUMat R false (sIdem R v)) = sToUMat R true (sIdem R v) := fun v ↦
    fg_sum R _ _ _ fun i _ ↦ by
      split_ifs
      · exact fg_single R _ _ _ _ (p1ForgetAlgHom_eP1 R i.base)
      · rw [map_zero, map_zero, map_zero]
  have hXP : F (sToUMat R false (succXP R)) = sToUMat R true (succXP R) :=
    fg_single R _ _ _ _ (p1ForgetAlgHom_eP1 R 0)
  have hYP : F (sToUMat R false (succYP R)) = sToUMat R true (succYP R) :=
    fg_single R _ _ _ _ (p1ForgetAlgHom_eP1 R 0)
  have hXR : F (sToUMat R false (succXR R)) = sToUMat R true (succXR R) := by
    unfold succXR
    refine fg_add R (fg_add R (fg_add R (fg_add R (fg_add R ?_ ?_) ?_) ?_) ?_) ?_
    · exact fg_sum R _ _ _ fun _ _ ↦ fg_single R _ _ _ _ (p1ForgetAlgHom_eP1 R 4)
    · exact fg_sum R _ _ _ fun _ _ ↦ fg_single R _ _ _ _ (p1ForgetAlgHom_eP1 R 4)
    · exact fg_sum R _ _ _ fun _ _ ↦ fg_single R _ _ _ _ (p1ForgetAlgHom_eP1 R 4)
    · exact fg_single R _ _ _ _ (p1ForgetAlgHom_pA R _ rfl)
    · exact fg_sum R _ _ _ fun _ _ ↦ fg_single R _ _ _ _ (by simp [p1ForgetAlgHom_pA])
    · exact fg_sum R _ _ _ fun _ _ ↦ fg_single R _ _ _ _ (by simp [p1ForgetAlgHom_pA])
  have hYR : F (sToUMat R false (succYR R)) = sToUMat R true (succYR R) := by
    unfold succYR
    refine fg_add R (fg_add R (fg_add R (fg_add R ?_ ?_) ?_) ?_) ?_
    · exact fg_sum R _ _ _ fun _ _ ↦ fg_single R _ _ _ _ (p1ForgetAlgHom_eP1 R 4)
    · exact fg_sum R _ _ _ fun _ _ ↦ fg_single R _ _ _ _ (p1ForgetAlgHom_eP1 R 4)
    · exact fg_sum R _ _ _ fun _ _ ↦ fg_single R _ _ _ _ (p1ForgetAlgHom_eP1 R 4)
    · exact fg_single R _ _ _ _ (p1ForgetAlgHom_pA R _ rfl)
    · exact fg_sum R _ _ _ fun _ _ ↦ fg_single R _ _ _ _ (by simp [p1ForgetAlgHom_pA])
  have hH1 : F (sToUMat R false (succH1 R)) = sToUMat R true (succH1 R) := by
    unfold succH1
    repeat apply fg_add R
    all_goals exact fg_single R _ _ _ _ (by
      simp [succH1_r0q, p1ForgetAlgHom_pa0, p1ForgetAlgHom_pa1, p1ForgetAlgHom_pb0,
        p1ForgetAlgHom_pb1, p1ForgetAlgHom_spa0, p1ForgetAlgHom_spa1, p1ForgetAlgHom_pA])
  have hH0 : F (sToUMat R false (succH0 R)) = sToUMat R true (succH0 R) := by
    unfold succH0
    repeat apply fg_add R
    all_goals exact fg_single R _ _ _ _ (by
      simp [succH0_r1q_r, succH0_r1q_y, p1ForgetAlgHom_pa0, p1ForgetAlgHom_pa1,
        p1ForgetAlgHom_pb0, p1ForgetAlgHom_pb1, p1ForgetAlgHom_spa0, p1ForgetAlgHom_spa1,
        p1ForgetAlgHom_spa2, p1ForgetAlgHom_spb0, p1ForgetAlgHom_spb1, p1ForgetAlgHom_spb2,
        p1ForgetAlgHom_pA])
  have hci01 : ∀ p r, p1ForgetAlgHom R (rm1Iota01 (withPin := false) R p r) = rm1Iota01 R p r := by
    intro p r; unfold rm1Iota01; split <;> simp [p1ForgetAlgHom_pA]
  have hci00 : ∀ p r, p1ForgetAlgHom R (rm1Iota00 (withPin := false) R p r) = rm1Iota00 R p r := by
    intro p r; unfold rm1Iota00; split <;> simp [p1ForgetAlgHom_pA]
  have hI1 : F (sToUMat R false (succIota1 R)) = sToUMat R true (succIota1 R) := by
    rw [succIota1_eq_rm1, succIota1_eq_rm1]
    exact fg_sum R _ _ _ fun i _ ↦ fg_single R _ _ _ _ (by
      rw [map_mul, fg_rm1J1]; exact congrArg (· * _) (p1ForgetAlgHom_pA R _ rfl))
  have hI01 : F (sToUMat R false (succIota01 R)) = sToUMat R true (succIota01 R) := by
    rw [succIota01_eq_rm1, succIota01_eq_rm1]; exact fg_rm1CompP0 R _ _ hci01 _ _ (fg_rm1J0 R)
  have hI00 : F (sToUMat R false (succIota00 R)) = sToUMat R true (succIota00 R) := by
    rw [succIota00_eq_rm1, succIota00_eq_rm1]; exact fg_rm1CompP0 R _ _ hci00 _ _ (fg_rm1J0 R)
  have hIRX : F (sToUMat R false (succIotaRX R)) = sToUMat R true (succIotaRX R) := by
    rw [succIotaRX_eq_rm1, succIotaRX_eq_rm1]; exact fg_rm1CompP0 R _ _ hci01 _ _ (fg_rm1JX R)
  have hIRY : F (sToUMat R false (succIotaRY R)) = sToUMat R true (succIotaRY R) := by
    rw [succIotaRY_eq_rm1, succIotaRY_eq_rm1]; exact fg_rm1CompP0 R _ _ hci00 _ _ (fg_rm1JY R)
  have hIR0 : F (sToUMat R false (succIotaR0 R)) = sToUMat R true (succIotaR0 R) := by
    rw [succIotaR0_eq_rm1, succIotaR0_eq_rm1]
    exact fg_sub R (fg_rm1CompP0 R _ _ hci00 _ _ (fg_rm1JX R))
      (fg_rm1CompP0 R _ _ hci01 _ _ (fg_rm1JY R))
  have hA : ∀ k : Fin 3, F (sToUMat R false (succA R k)) = sToUMat R true (succA R k) := fun _ ↦
    fg_single R _ _ _ _ (p1ForgetAlgHom_eP1 R 4)
  have hT : F (sToUMat R false (succT R)) = sToUMat R true (succT R) :=
    fg_single R _ _ _ _ (p1ForgetAlgHom_pA R _ rfl)
  have hG : F (sToUMat R false (succG R)) = sToUMat R true (succG R) :=
    fg_single R _ _ _ _ (p1ForgetAlgHom_pA R _ rfl)
  have hM : F (sToUMat R false (succM R)) = sToUMat R true (succM R) :=
    fg_single R _ _ _ _ (by simp [p1ForgetAlgHom_pA])
  have hMR : ∀ b : Bool, F (sToUMat R false (succMR R b)) = sToUMat R true (succMR R b) := by
    intro b; cases b
    · exact fg_add R (fg_single R _ _ _ _ (p1ForgetAlgHom_pA R _ rfl))
        (fg_single R _ _ _ _ (by simp [p1ForgetAlgHom_pA]))
    · exact fg_single R _ _ _ _ (p1ForgetAlgHom_pA R _ rfl)
  have hPa0 : F (sToUMat R false (sPa0 R)) = sToUMat R true (sPa0 R) :=
    fg_single R _ _ _ _ (by simp [p1ForgetAlgHom_pa0, p1ForgetAlgHom_pA])
  have hPa1 : F (sToUMat R false (sPa1 R)) = sToUMat R true (sPa1 R) :=
    fg_single R _ _ _ _ (by simp [p1ForgetAlgHom_pa1, p1ForgetAlgHom_pA])
  have hSpa0x : F (sToUMat R false (sSingle R .p0x .e (spa0 R))) =
      sToUMat R true (sSingle R .p0x .e (spa0 R)) :=
    fg_single R .p0x .e _ _ (p1ForgetAlgHom_spa0 R)
  have hSpa0r : F (sToUMat R false (sSingle R .p0r .e (-pa0 R))) =
      sToUMat R true (sSingle R .p0r .e (-pa0 R)) :=
    fg_single R .p0r .e _ _ (show p1ForgetAlgHom R (-pa0 R) = -pa0 R by simp [p1ForgetAlgHom_pa0])
  have hSpa1x : F (sToUMat R false (sSingle R .p0x .e (spa1 R))) =
      sToUMat R true (sSingle R .p0x .e (spa1 R)) :=
    fg_single R .p0x .e _ _ (p1ForgetAlgHom_spa1 R)
  have hSpa1r : F (sToUMat R false (sSingle R .p0r .e (pa1 R))) =
      sToUMat R true (sSingle R .p0r .e (pa1 R)) :=
    fg_single R .p0r .e _ _ (p1ForgetAlgHom_pa1 R)
  have hSpa2 : F (sToUMat R false (sSpa2 R)) = sToUMat R true (sSpa2 R) :=
    fg_single R _ _ _ _ (p1ForgetAlgHom_spa2 R)
  have hcut : ∀ {vL vR : Fin 8} {M : SMatU R false},
      sToUMat R false (sIdem R vL) * M = M ∧ M * sToUMat R false (sIdem R vR) = M →
      sToUMat R true (sIdem R vL) * F M = F M ∧ F M * sToUMat R true (sIdem R vR) = F M :=
    fun ⟨hl, hr⟩ ↦ ⟨by rw [← hIdem, ← map_mul, hl], by rw [← hIdem, ← map_mul, hr]⟩
  { nu := fun k ↦ F (D.nu k)
    nuR := fun k ↦ F (D.nuR k)
    rel3 := fun k ↦ F (D.rel3 k)
    rel3S := fun k ↦ F (D.rel3S k)
    rel6 := fun k ↦ F (D.rel6 k)
    rel6S := fun k ↦ F (D.rel6S k)
    nu_mem := fun k ↦ hmem _ _ (D.nu_mem k)
    nuR_mem := fun k ↦ hmem _ _ (D.nuR_mem k)
    rel3_mem := fun k ↦ hmem _ _ (D.rel3_mem k)
    rel3S_mem := fun k ↦ hmem _ _ (D.rel3S_mem k)
    rel6_mem := fun k ↦ hmem _ _ (D.rel6_mem k)
    rel6S_mem := fun k ↦ hmem _ _ (D.rel6S_mem k)
    nu_cut := fun k ↦ hcut (D.nu_cut k)
    nuR_cut := fun k ↦ hcut (D.nuR_cut k)
    rel3_cut := fun k ↦ hcut (D.rel3_cut k)
    rel3S_cut := fun k ↦ hcut (D.rel3S_cut k)
    rel6_cut := fun k ↦ hcut (D.rel6_cut k)
    rel6S_cut := fun k ↦ hcut (D.rel6S_cut k)
    d_nu := fun k ↦ by rw [hd, D.d_nu k, map_zero]
    d_nuR0 := by rw [hd, D.d_nuR0, map_mul, hYR]
    d_nuR1 := by rw [hd, D.d_nuR1, map_sub, map_mul, map_mul, hXR, hYR]
    d_nuR2 := by rw [hd, D.d_nuR2, map_sub, map_mul, map_mul, hXR, hYR]
    d_nuR3 := by rw [hd, D.d_nuR3, map_mul, hXR]
    d_rel3_0 := by rw [hd, D.d_rel3_0, map_sub, map_mul, map_mul, hH1, hXR, hM]
    d_rel3_1 := by rw [hd, D.d_rel3_1, map_mul, map_mul, hH1, hXR]
    d_rel3S_0 := by
      rw [hd, D.d_rel3S_0]; simp only [map_sub, map_add, map_mul, hYP, hH0, hXP, hH1, hMR]
    d_rel3S_1 := by
      rw [hd, D.d_rel3S_1]
      simp only [map_sub, map_add, map_neg, map_mul, hXP, hYP, hH0, hH1, hMR]
    d_rel3S_2 := by
      rw [hd, D.d_rel3S_2]
      simp only [map_sub, map_add, map_neg, map_mul, hXP, hYP, hH0, hH1]
    d_rel6_0 := by
      rw [hd, D.d_rel6_0]; simp only [map_sub, map_mul, hI1, hA, hT, hPa0, hG]
    d_rel6_1 := by
      rw [hd, D.d_rel6_1]; simp only [map_add, map_sub, map_mul, hI1, hA, hT, hM, hG]
    d_rel6_2 := by
      rw [hd, D.d_rel6_2]; simp only [map_sub, map_mul, hI1, hA, hT, hPa1, hG]
    d_rel6S_0 := by
      rw [hd, D.d_rel6S_0]
      simp only [map_sub, map_add, map_neg, map_mul, hYP, hIRY, hA, hT, hI00, hSpa0x, hSpa0r, hG]
    d_rel6S_1 := by
      rw [hd, D.d_rel6S_1]
      simp only [map_sub, map_add, map_neg, map_mul, hYP, hIRY, hA, hT, hI00, hIR0, hI01, hMR, hG]
    d_rel6S_2 := by
      rw [hd, D.d_rel6S_2]
      simp only [map_sub, map_add, map_neg, map_mul, hXP, hIRX, hA, hT, hI01, hIR0, hI00, hMR, hG]
    d_rel6S_3 := by
      rw [hd, D.d_rel6S_3]
      simp only [map_sub, map_add, map_neg, map_mul, hXP, hIRX, hA, hT, hI01, hSpa2, hG]
    d_rel6S_4 := by
      rw [hd, D.d_rel6S_4]
      simp only [map_sub, map_add, map_neg, map_mul, hXP, hYP, hIRX, hIRY, hA, hT,
        hI01, hIR0, hI00, hSpa1x, hSpa1r, hG] }

end SuccNuFullForget

end IntegralARC.ProjectiveLine
