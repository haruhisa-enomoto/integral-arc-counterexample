/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccIota
public import IntegralARC.ProjectiveLine.SuccTri
public import IntegralARC.Kernel.DrinfeldTwisted

/-! # Acyclicity of the 8 `ν`-free induced successor tests over `p1LocU` (Lemma 3.8)

For any `φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))` preserving vertex
idempotents (`P1DiagVertexMap`) and agreeing with the explicit `ν`-free successor matrices
(`SuccBasicAgree`), proves `TwistCol.IsAcyclic` of `p1InduceSub` (`induceTestSub` for
`p1SuccDataU R withPin`) over `p1LocU R withPin` for:

1. `p1TestTInv` (`p1TestsU 0`),
2. `p1TestP0Zero` (`p1TestsU 1`),
3. `p1TestP1Inf` (`p1TestsU 2`),
4. `p1TestQ1Zero` (`p1TestsU 3`),
5. `p1TestQ0Inf` (`p1TestsU 4`),
6. `p1TestTri2_0` (`p1TestsU 7`),
7. `p1TestTri2_1` (`p1TestsU 8`),
8. `p1TestVZero` (`p1TestsV (.inr 1)`).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

/-! ## Section 1: Base-change shorthands and partial-agreement hypothesis -/

/-- `DiagVertexMap` specialized to `p1SuccDataU R withPin` with `p1DiagQuiver withPin` explicit. -/
abbrev P1DiagVertexMap (R : Type) [CommRing R] (withPin : Bool)
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))) : Prop :=
  @DiagVertexMap R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1LocU R withPin)
    SuccIdx _ _ (p1SuccDataU R withPin) SuccIdx.vert φ

/-- `induceTestSub` specialized to `p1SuccDataU R withPin` with `p1DiagQuiver withPin` explicit. -/
abbrev p1InduceSub (R : Type) [CommRing R] (withPin : Bool)
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (hv : P1DiagVertexMap R withPin φ) (t : P1Test R withPin) :=
  @induceTestSub R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1LocU R withPin)
    SuccIdx _ _ (p1SuccDataU R withPin) SuccIdx.vert φ hv t

/-- Pushforward of an endomorphism matrix in `SMat R` along `p1LocUHom R withPin`. -/
abbrev sToU (R : Type) [CommRing R] (withPin : Bool) :
    SMat (withPin := withPin) R →ₐ[R] (TwistEnd.dga (p1SuccDataU R withPin)).A :=
  twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin)

/-- Partial agreement of `φ : p1Alg R withPin → TwistEnd (p1SuccDataU R withPin)` with the
explicit `ν`-free successor matrices on the arrows used by the 8 basic Drinfeld tests. -/
structure SuccBasicAgree (R : Type) [CommRing R] (withPin : Bool)
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))) : Prop where
  xP : φ.toAlgebraHom (xP (withPin := withPin) R) = sToU R withPin (succXP R)
  yP : φ.toAlgebraHom (yP (withPin := withPin) R) = sToU R withPin (succYP R)
  xR : φ.toAlgebraHom (xR (withPin := withPin) R) = sToU R withPin (succXR R)
  yR : φ.toAlgebraHom (yR (withPin := withPin) R) = sToU R withPin (succYR R)
  xQ : φ.toAlgebraHom (xQ (withPin := withPin) R) = sToU R withPin (succXQ R)
  yQ : φ.toAlgebraHom (yQ (withPin := withPin) R) = sToU R withPin (succYQ R)
  t : φ.toAlgebraHom (at_ (withPin := withPin) R) = sToU R withPin (succT R)
  h0 : φ.toAlgebraHom (ah0 (withPin := withPin) R) = sToU R withPin (succH0 R)
  iotaRY : φ.toAlgebraHom (aiotaRY (withPin := withPin) R) = sToU R withPin (succIotaRY R)
  a : ∀ k : Fin 3, φ.toAlgebraHom (aa (withPin := withPin) R k) = sToU R withPin (succA R k)
  b : ∀ k : Fin 3, φ.toAlgebraHom (ab (withPin := withPin) R k) = sToU R withPin (succB R k)
  c : ∀ k : Fin 4, φ.toAlgebraHom (ac (withPin := withPin) R k) = sToU R withPin (succC R k)
  aR : ∀ k : Fin 4, φ.toAlgebraHom (aaR (withPin := withPin) R k) = 0
  bR : ∀ k : Fin 4, φ.toAlgebraHom (abR (withPin := withPin) R k) = 0
  cR : ∀ k : Fin 5, φ.toAlgebraHom (acR (withPin := withPin) R k) = 0
  q0 : ∀ k : Fin 3, φ.toAlgebraHom (aq0 (withPin := withPin) R k) = sToU R withPin (succQ0 R k)
  q1 : ∀ k : Fin 3, φ.toAlgebraHom (aq1 (withPin := withPin) R k) = sToU R withPin (succQ1 R k)
  rel2 : φ.toAlgebraHom (ar2 (withPin := withPin) R) = sToU R withPin (succRel2 R)
  rel2S : φ.toAlgebraHom (pA (withPin := withPin) R .rel2S rfl) = sToU R withPin (succRel2S R)

/-! ## Section 2: General `p1InduceSub` and `SMat` entry helpers -/

section Helpers

variable {R : Type} [CommRing R] {withPin : Bool}

private lemma phi_zero (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))) :
    φ.toAlgebraHom (0 : pathAlgebra R (P1V withPin)) = 0 := map_zero φ.toAlgebraHom

private lemma phi_add (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (x y : pathAlgebra R (P1V withPin)) :
    φ.toAlgebraHom (x + y) = φ.toAlgebraHom x + φ.toAlgebraHom y := map_add φ.toAlgebraHom x y

private lemma phi_sub (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (x y : pathAlgebra R (P1V withPin)) :
    φ.toAlgebraHom (x - y) = φ.toAlgebraHom x - φ.toAlgebraHom y := map_sub φ.toAlgebraHom x y

private lemma phi_neg (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (x : pathAlgebra R (P1V withPin)) :
    φ.toAlgebraHom (-x) = -φ.toAlgebraHom x := map_neg φ.toAlgebraHom x

private lemma phi_mul (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (x y : pathAlgebra R (P1V withPin)) :
    φ.toAlgebraHom (x * y) = φ.toAlgebraHom x * φ.toAlgebraHom y := map_mul φ.toAlgebraHom x y

private abbrev tSize (t : P1Test R withPin) : ℕ :=
  @DrinfeldTest.size R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) t

private abbrev tV (t : P1Test R withPin) (i : Fin (tSize t)) : Fin 8 :=
  @DrinfeldTest.v R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) t i

private abbrev tDeg (t : P1Test R withPin) (i : Fin (tSize t)) : ℤ :=
  @DrinfeldTest.deg R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) t i

private abbrev tDel (t : P1Test R withPin) (j i : Fin (tSize t)) : pathAlgebra R (P1V withPin) :=
  @DrinfeldTest.δ R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) t j i

private lemma isAcyclic_of_reindex {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {T : Data (p1LocU R withPin) ι}
    (e : ι' ≃ ι) (h : IsAcyclic (reindex T e)) : IsAcyclic T :=
  isAcyclic_of_congr (fun i ↦ by simp [reindex]) (fun i ↦ by simp [reindex])
    (fun j i ↦ by simp [reindex]) (isAcyclic_reindex e.symm h)

private lemma sToU_val (M : SMat (withPin := withPin) R) (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) (sToU R withPin M) j i = p1U R (sVal R M j i) := rfl

private lemma sToU_mul (M N : SMat (withPin := withPin) R) :
    sToU R withPin M * sToU R withPin N = sToU R withPin (M * N) :=
  (map_mul (sToU R withPin) M N).symm

private lemma val_neg_u (M : (TwistEnd.dga (p1SuccDataU R withPin)).A) (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) (-M) j i =
      -TwistEnd.val (p1SuccDataU R withPin) M j i := rfl

private lemma val_add_u (M N : (TwistEnd.dga (p1SuccDataU R withPin)).A) (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) (M + N) j i =
      TwistEnd.val (p1SuccDataU R withPin) M j i +
        TwistEnd.val (p1SuccDataU R withPin) N j i := rfl

private lemma val_sub_u (M N : (TwistEnd.dga (p1SuccDataU R withPin)).A) (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) (M - N) j i =
      TwistEnd.val (p1SuccDataU R withPin) M j i -
        TwistEnd.val (p1SuccDataU R withPin) N j i := rfl

private lemma val_zero_u (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) (0 : (TwistEnd.dga (p1SuccDataU R withPin)).A) j i = 0 := rfl

private lemma val_phi_zero (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (0 : pathAlgebra R (P1V withPin))) j i = 0 := by
  exact congrArg (fun M ↦ TwistEnd.val (p1SuccDataU R withPin) M j i) (phi_zero φ)

private lemma val_mul_row_zero {M N : (TwistEnd.dga (p1SuccDataU R withPin)).A} {j i : SuccIdx}
    (hM : ∀ l, TwistEnd.val (p1SuccDataU R withPin) M j l = 0) :
    TwistEnd.val (p1SuccDataU R withPin) (M * N) j i = 0 := by
  change ∑ l : SuccIdx, TwistEnd.val (p1SuccDataU R withPin) M j l *
    TwistEnd.val (p1SuccDataU R withPin) N l i = 0
  exact Finset.sum_eq_zero fun l _ ↦ by rw [hM l, zero_mul]

private lemma p1U_zero : p1U (withPin := withPin) R 0 = 0 := map_zero _
private lemma p1U_neg (x : pathAlgebra R (P1V withPin)) : p1U R (-x) = -p1U R x := map_neg _ _

private lemma sVal_single_spec {a b : SuccIdx} {va vb : P1V withPin} {d : ℤ}
    {x : pathAlgebra R (P1V withPin)} (hx : HasSpec R va vb d x)
    (hva : va = P1V.of withPin a.base := by rfl)
    (hvb : vb = P1V.of withPin b.base := by rfl) (j i : SuccIdx) :
    sVal (withPin := withPin) R (sSingle R a b x) j i =
      if j = a ∧ i = b then x else 0 := by
  subst hva hvb; exact val_sSingle_spec R hx j i

private lemma sVal_sSingle_eP1 (a b j i : SuccIdx) (v : Fin 8)
    (ha : a.base = v := by rfl) (hb : b.base = v := by rfl) :
    sVal (withPin := withPin) R (sSingle R a b (eP1 R v)) j i =
      if j = a ∧ i = b then eP1 R v else 0 := by
  rw [val_sSingle, ha, hb, eP1_idem, eP1_idem]

private lemma sVal_succA (k : Fin 3) (j i : SuccIdx) :
    sVal (withPin := withPin) R (succA R k) j i =
      if j = .r1a k ∧ i = .e then eP1 R 4 else 0 :=
  sVal_sSingle_eP1 (.r1a k) .e j i 4

private lemma sVal_succB (k : Fin 3) (j i : SuccIdx) :
    sVal (withPin := withPin) R (succB R k) j i =
      if j = .r1b k ∧ i = .e then eP1 R 4 else 0 :=
  sVal_sSingle_eP1 (.r1b k) .e j i 4

private lemma sVal_succC (k : Fin 4) (j i : SuccIdx) :
    sVal (withPin := withPin) R (succC R k) j i =
      if j = .r1c k ∧ i = .e then eP1 R 4 else 0 :=
  sVal_sSingle_eP1 (.r1c k) .e j i 4

private lemma sVal_succRel2 (j i : SuccIdx) :
    sVal (withPin := withPin) R (succRel2 R) j i =
      if j = .r1q ∧ i = .q0 then eP1 R 7 else 0 :=
  sVal_sSingle_eP1 .r1q .q0 j i 7

private lemma sVal_succRel2S (j i : SuccIdx) :
    sVal (withPin := withPin) R (succRel2S R) j i =
      if j = .r0q ∧ i = .q1r then -eP1 R 6 else 0 := by
  rw [succRel2S, sVal_single_spec (hs_eP1 R 6).neg]

private lemma succIotaRY_mul_succB0 :
    succIotaRY (withPin := withPin) R * succB R 0 =
      sSingle R .p0y .e (-(aiota01 R * abR R 0)) := by
  unfold succIotaRY succB
  simp only [add_mul, sSingle_mul, reduceCtorEq, ↓reduceIte, SuccIdx.r1b.injEq, Fin.isValue,
    Fin.reduceEq,
    mul_eP1_right R ((c0_iota01 R).spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)).neg 4,
    add_zero, zero_add]

private lemma sVal_succXR_r0q (i : SuccIdx) (hi : i ≠ .r1q) :
    sVal (withPin := withPin) R (succXR R) .r0q i = 0 := by
  unfold succXR
  simp only [sVal_add, sVal_sum, val_sSingle, reduceCtorEq, false_and, ↓reduceIte,
    Finset.sum_const_zero, add_zero, hi, and_false]

private lemma sVal_succYR_r0q (i : SuccIdx) (hi : i ≠ .r1q) :
    sVal (withPin := withPin) R (succYR R) .r0q i = 0 := by
  unfold succYR
  simp only [sVal_add, sVal_sum, val_sSingle, reduceCtorEq, false_and, ↓reduceIte,
    Finset.sum_const_zero, add_zero, hi, and_false]

private lemma sVal_succYR_r0a (k : Fin 2) (i : SuccIdx) :
    sVal (withPin := withPin) R (succYR R) (.r0a k) i =
      if i = .r1a k.succ then eP1 R 4 else 0 := by
  unfold succYR
  simp only [sVal_add, sVal_sum, val_sSingle, reduceCtorEq, false_and, ↓reduceIte,
    Finset.sum_const_zero, add_zero, SuccIdx.r0a.injEq]
  rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl.symm]) (by simp)]
  simp only [true_and, SuccIdx.base, eP1_idem]

private lemma sVal_succYR_r0b (k : Fin 2) (i : SuccIdx) (hi : i ≠ .r1q) :
    sVal (withPin := withPin) R (succYR R) (.r0b k) i =
      if i = .r1b k.succ then eP1 R 4 else 0 := by
  unfold succYR
  simp only [sVal_add, sVal_sum, val_sSingle, reduceCtorEq, false_and, hi, and_false, ↓reduceIte,
    Finset.sum_const_zero, add_zero, zero_add, SuccIdx.r0b.injEq]
  rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl.symm]) (by simp)]
  simp only [true_and, SuccIdx.base, eP1_idem]

private lemma sVal_succYR_r0c (k : Fin 3) (i : SuccIdx) :
    sVal (withPin := withPin) R (succYR R) (.r0c k) i =
      if i = .r1c k.succ then eP1 R 4 else 0 := by
  unfold succYR
  simp only [sVal_add, sVal_sum, val_sSingle, reduceCtorEq, false_and, ↓reduceIte,
    Finset.sum_const_zero, add_zero, zero_add, SuccIdx.r0c.injEq]
  rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl.symm]) (by simp)]
  simp only [true_and, SuccIdx.base, eP1_idem]

private lemma p1Ind_δ_ne {φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))}
    {hv : P1DiagVertexMap R withPin φ} {t : P1Test R withPin}
    {p q : { p : Fin (tSize t) × SuccIdx // p.2.vert = tV t p.1 }}
    (hab : p.1.1 ≠ q.1.1) :
    (p1InduceSub R withPin φ hv t).δ p q =
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (tDel t p.1.1 q.1.1)) p.1.2 q.1.2 := by
  change (if p.1.1 = q.1.1 then _ else 0) + _ = _
  rw [ite_eq_right hab, zero_add]

private lemma p1Ind_δ_ne_b {φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))}
    {hv : P1DiagVertexMap R withPin φ} {t : P1Test R withPin}
    {p q : { p : Fin (tSize t) × SuccIdx // p.2.vert = tV t p.1 }}
    (hab : (p.1.1.1 == q.1.1.1) = false := by rfl) :
    (p1InduceSub R withPin φ hv t).δ p q =
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (tDel t p.1.1 q.1.1)) p.1.2 q.1.2 :=
  p1Ind_δ_ne (fun h ↦ by simp [congrArg Fin.val h] at hab)

private lemma p1Ind_δ_eq {φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))}
    {hv : P1DiagVertexMap R withPin φ} {t : P1Test R withPin}
    {p q : { p : Fin (tSize t) × SuccIdx // p.2.vert = tV t p.1 }}
    (hab : p.1.1 = q.1.1) :
    (p1InduceSub R withPin φ hv t).δ p q =
      ((tDeg t p.1.1).negOnePow : ℤ) • p1U R (p1SuccDelta R withPin p.1.2 q.1.2) := by
  change (if p.1.1 = q.1.1 then _ else 0) + TwistEnd.val _ (φ.toAlgebraHom (tDel t p.1.1 q.1.1)) p.1.2 q.1.2 = _
  have htri : tDel t p.1.1 q.1.1 = 0 :=
    @DrinfeldTest.δ_tri R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) t p.1.1 q.1.1 (by rw [hab])
  rw [ite_eq_left hab, htri, phi_zero, val_zero_u, add_zero]; rfl

private lemma p1Ind_δ_eq_zero {φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))}
    {hv : P1DiagVertexMap R withPin φ} {t : P1Test R withPin}
    {p q : { p : Fin (tSize t) × SuccIdx // p.2.vert = tV t p.1 }}
    (hab : p.1.1 = q.1.1) (h0 : p1SuccDelta R withPin p.1.2 q.1.2 = 0) :
    (p1InduceSub R withPin φ hv t).δ p q = 0 := by
  rw [p1Ind_δ_eq hab, h0, p1U_zero, smul_zero]

private lemma p1Ind_δ_gt {φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))}
    {hv : P1DiagVertexMap R withPin φ} {t : P1Test R withPin}
    {p q : { p : Fin (tSize t) × SuccIdx // p.2.vert = tV t p.1 }}
    (hba : q.1.1.1 < p.1.1.1) :
    (p1InduceSub R withPin φ hv t).δ p q = 0 := by
  have htri : tDel t p.1.1 q.1.1 = 0 :=
    @DrinfeldTest.δ_tri R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) t p.1.1 q.1.1 (by omega)
  rw [p1Ind_δ_ne (by intro h; omega), htri, phi_zero, val_zero_u]

private lemma p1Ind_δ_gt_b {φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))}
    {hv : P1DiagVertexMap R withPin φ} {t : P1Test R withPin}
    {p q : { p : Fin (tSize t) × SuccIdx // p.2.vert = tV t p.1 }}
    (hba : Nat.blt q.1.1.1 p.1.1.1 = true := by rfl) :
    (p1InduceSub R withPin φ hv t).δ p q = 0 :=
  p1Ind_δ_gt (Nat.blt_eq.mp hba)

private lemma np_one : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
private lemma np_neg_one : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
private lemma neg_one_smul_u (x : (p1LocU R withPin).A) : (-1 : ℤ) • x = -x := neg_one_zsmul x

private lemma phi_spa0_eq {φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))}
    (hφ : SuccBasicAgree R withPin φ) :
    φ.toAlgebraHom (spa0 (withPin := withPin) R) =
      sToU R withPin (sSingle R .p0x .e (spa0 R) + sSingle R .p0r .e (-pa0 R)) := by
  conv_lhs => unfold spa0
  rw [phi_add, phi_mul, phi_mul, hφ.h0, hφ.a 0, hφ.aR 0, mul_zero, add_zero, sToU_mul,
    succSpa0_eq]

private lemma phi_spb2_eq {φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))}
    (hφ : SuccBasicAgree R withPin φ) :
    φ.toAlgebraHom (spb2 (withPin := withPin) R) =
      sToU R withPin (sSingle R .p0y .e (spb2 R) + sSingle R .p0r .e (pb1 R)) := by
  conv_lhs => unfold spb2
  rw [phi_add, phi_add, phi_neg, phi_mul, phi_mul, phi_mul, phi_mul, phi_mul,
    hφ.h0, hφ.b 2, hφ.bR 2, hφ.bR 3, mul_zero, mul_zero, add_zero, add_zero, sToU_mul,
    succSpb2_eq, ← map_neg]
  congr 1
  rw [neg_add, ← sSingle_neg, ← sSingle_neg, neg_neg, neg_neg]

end Helpers

/-! ## Section 3: Tests 1–5 and 8 (`TInv`, `P0Zero`, `P1Inf`, `Q1Zero`, `Q0Inf`, `VZero`) -/

section SmallTests

variable (R : Type) [CommRing R] (withPin : Bool)
  (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
  (hv : P1DiagVertexMap R withPin φ)

private lemma tInv_v_eq (a : Fin 2) :
    tV (p1TestTInv R withPin) a = if a.1 = 0 then 4 else 5 := by
  fin_cases a <;> rfl

/-- Test 0 (`tInv`): `p1InduceSub` is directly isomorphic to `p1TestTInv`. -/
theorem succTestTInv_acyclic (hφ : SuccBasicAgree R withPin φ) :
    IsAcyclic (p1InduceSub R withPin φ hv (p1TestTInv R withPin)) := by
  let t := p1TestTInv R withPin
  let e : Fin 2 ≃ { p : Fin 2 × SuccIdx // p.2.vert = tV (p1TestTInv R withPin) p.1 } :=
    { toFun := fun
        | 0 => ⟨(0, .e), rfl⟩
        | 1 => ⟨(1, .h), rfl⟩
      invFun := fun ⟨(a, s), hs⟩ ↦
        match s with
        | .e => 0
        | .h => 1
        | _ => 0
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨(a, s), hs⟩ ↦ by
        rw [tInv_v_eq] at hs
        fin_cases a <;> cases s <;> first | rfl | (simp [SuccIdx.vert] at hs) }
  refine isAcyclic_of_reindex e ?_
  refine isAcyclic_of_congr
    (T₁ := push (p1LocUHom R withPin)
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
        (p1TestsU R withPin 0)))
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ ?_)
    (p1TestU_acyclic R withPin 0)
  fin_cases j <;> fin_cases i <;> symm <;> dsimp only [reindex, e, Equiv.coe_fn_mk]
  · refine Eq.trans ?_ p1U_zero.symm; exact p1Ind_δ_eq_zero rfl rfl
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (at_ R)) .e .h = p1U R (at_ R)
    rw [hφ.t, sToU_val, succT, sVal_single_spec (c0_t R).spec]; simp
  · exact (p1Ind_δ_gt_b rfl).trans p1U_zero.symm
  · refine Eq.trans ?_ p1U_zero.symm; exact p1Ind_δ_eq_zero rfl rfl

private lemma coneP_v_eq (f g h : pathAlgebra R (P1V withPin))
    (hf : Closed0 R 0 1 f) (hg : Closed0 R 1 4 g) (hh : HasSpec R 0 4 (-1) h)
    (hdh : dP1 R h = f * g) (a : Fin 3) :
    tV (mkCone3 R 0 1 4 f g h hf hg hh hdh) a = if a.1 = 0 then 0 else if a.1 = 1 then 1 else 4 := by
  fin_cases a <;> rfl

/-- Equivalence between `Fin 5` and the matching generators of `mkCone3 0 1 4 _ _ _`. -/
private def equivConeP (f g h : pathAlgebra R (P1V withPin))
    (hf : Closed0 R 0 1 f) (hg : Closed0 R 1 4 g) (hh : HasSpec R 0 4 (-1) h)
    (hdh : dP1 R h = f * g) :
    Fin 5 ≃ { p : Fin 3 × SuccIdx //
      p.2.vert = tV (mkCone3 R 0 1 4 f g h hf hg hh hdh) p.1 } where
  toFun
    | 0 => ⟨((0 : Fin 3), .p0x), rfl⟩
    | 1 => ⟨((0 : Fin 3), .p0y), rfl⟩
    | 2 => ⟨((0 : Fin 3), .p0r), rfl⟩
    | 3 => ⟨((1 : Fin 3), .p1), rfl⟩
    | 4 => ⟨((2 : Fin 3), .e), rfl⟩
  invFun := fun ⟨(a, s), hs⟩ ↦
    match s with
    | .p0x => 0
    | .p0y => 1
    | .p0r => 2
    | .p1 => 3
    | .e => 4
    | _ => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨(a, s), hs⟩ ↦ by
    rw [coneP_v_eq] at hs
    fin_cases a <;> cases s <;> first | rfl | (simp [SuccIdx.vert] at hs)

private def equivFin5Drop13 : Fin 3 ≃ { i : Fin 5 // i ≠ 1 ∧ i ≠ 3 } where
  toFun
    | 0 => ⟨0, by decide, by decide⟩
    | 1 => ⟨2, by decide, by decide⟩
    | 2 => ⟨4, by decide, by decide⟩
  invFun := fun ⟨i, h1, h3⟩ ↦
    match i with
    | 0 => 0
    | 2 => 1
    | 4 => 2
    | 1 => absurd rfl h1
    | 3 => absurd rfl h3
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨i, h1, h3⟩ ↦ by fin_cases i <;> first | rfl | contradiction

private def equivFin5Drop03 : Fin 3 ≃ { i : Fin 5 // i ≠ 0 ∧ i ≠ 3 } where
  toFun
    | 0 => ⟨1, by decide, by decide⟩
    | 1 => ⟨2, by decide, by decide⟩
    | 2 => ⟨4, by decide, by decide⟩
  invFun := fun ⟨i, h0, h3⟩ ↦
    match i with
    | 1 => 0
    | 2 => 1
    | 4 => 2
    | 0 => absurd rfl h0
    | 3 => absurd rfl h3
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨i, h0, h3⟩ ↦ by fin_cases i <;> first | rfl | contradiction

private def equivFin5Drop14 : Fin 3 ≃ { i : Fin 5 // i ≠ 1 ∧ i ≠ 4 } where
  toFun
    | 0 => ⟨0, by decide, by decide⟩
    | 1 => ⟨2, by decide, by decide⟩
    | 2 => ⟨3, by decide, by decide⟩
  invFun := fun ⟨i, h1, h4⟩ ↦
    match i with
    | 0 => 0
    | 2 => 1
    | 3 => 2
    | 1 => absurd rfl h1
    | 4 => absurd rfl h4
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨i, h1, h4⟩ ↦ by fin_cases i <;> first | rfl | contradiction

/-- Shared Gaussian elimination for `mkCone3 0 1 4 (yP R) g h` (covers both `p0Zero` and `vZero`). -/
private lemma isAcyclic_p0Cone (hφ : SuccBasicAgree R withPin φ)
    (g h : pathAlgebra R (P1V withPin))
    (hg : Closed0 R 1 4 g) (hh : HasSpec R 0 4 (-1) h) (hdh : dP1 R h = yP R * g)
    (hhx : TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom h) .p0x .e = p1U R (spa0 R))
    (hhr : TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom h) .p0r .e = p1U R (-pa0 R)) :
    IsAcyclic (p1InduceSub R withPin φ hv
      (mkCone3 R 0 1 4 (yP R) g h (c0_yP R) hg hh hdh)) := by
  let t := mkCone3 R 0 1 4 (yP R) g h (c0_yP R) hg hh hdh
  let e5 := equivConeP R withPin (yP R) g h (c0_yP R) hg hh hdh
  refine isAcyclic_of_reindex e5 ?_
  let T := reindex (p1InduceSub R withPin φ hv t) e5
  have h13 : T.δ 1 3 = ((1 : ℤˣ) : ℤ) • T.f 1 := by
    dsimp only [T, reindex, e5, equivConeP, Equiv.coe_fn_mk]
    refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (yP R)) .p0y .p1 = (1 : ℤ) • p1U R (eP1 R 0)
    rw [hφ.yP, sToU_val, succYP, sVal_sSingle_eP1 .p0y .p1 .p0y .p1 0]; simp
  rw [show IsAcyclic T ↔ _ from isAcyclic_of_gaussian_unit T 1 3 (by decide) (by rfl) (by rfl)
    (by dsimp only [T, reindex, e5, equivConeP, Equiv.coe_fn_mk]; exact p1Ind_δ_eq_zero rfl rfl)
    (by dsimp only [T, reindex, e5, equivConeP, Equiv.coe_fn_mk]; exact p1Ind_δ_eq_zero rfl rfl)
    (by dsimp only [T, reindex, e5, equivConeP, Equiv.coe_fn_mk]; exact p1Ind_δ_gt_b rfl) 1 h13]
  refine isAcyclic_of_reindex equivFin5Drop13 ?_
  let ε : Fin 3 → ℤˣ := ![1, -1, 1]
  refine isAcyclic_of_congr
    (T₁ := changeSign (push (p1LocUHom R withPin)
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
        (p1TestsU R withPin 1))) ε)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ ?_)
    (isAcyclic_changeSign ε (p1TestU_acyclic R withPin 1))
  have hcol3 : ∀ k : Fin 3, T.δ (equivFin5Drop13 k).1 3 = 0 := by
    intro k; fin_cases k <;> dsimp only [T, reindex, e5, equivConeP, equivFin5Drop13, Equiv.coe_fn_mk]
    · refine (p1Ind_δ_ne_b rfl).trans ?_
      change TwistEnd.val _ (φ.toAlgebraHom (yP R)) .p0x .p1 = 0
      rw [hφ.yP, sToU_val, succYP, val_sSingle]; simp [p1U_zero]
    · refine (p1Ind_δ_ne_b rfl).trans ?_
      change TwistEnd.val _ (φ.toAlgebraHom (yP R)) .p0r .p1 = 0
      rw [hφ.yP, sToU_val, succYP, val_sSingle]; simp [p1U_zero]
    · exact p1Ind_δ_gt_b rfl
  change ((ε j * ε i : ℤˣ) : ℤ) • p1U R (tDel (p1TestP0Zero R withPin) j i) =
    T.δ (equivFin5Drop13 j).1 (equivFin5Drop13 i).1 -
      T.δ (equivFin5Drop13 j).1 3 * _ * T.δ 1 (equivFin5Drop13 i).1
  rw [hcol3 j, zero_mul, zero_mul, sub_zero]
  fin_cases j <;> fin_cases i <;> symm <;>
    dsimp only [T, reindex, e5, equivConeP, equivFin5Drop13, Equiv.coe_fn_mk]
  · exact (p1Ind_δ_eq_zero rfl rfl).trans (by change 0 = (1 : ℤ) • p1U R 0; rw [p1U_zero, smul_zero])
  · exact (p1Ind_δ_eq (R := R) (withPin := withPin) (hv := hv) (t := t) rfl)
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom h) .p0x .e = (1 : ℤ) • p1U R (spa0 R)
    rw [one_smul]; exact hhx
  · refine Eq.trans ?_ (by change 0 = (-1 : ℤ) • p1U R 0; rw [p1U_zero, smul_zero]); exact p1Ind_δ_eq_zero rfl rfl
  · exact (p1Ind_δ_eq_zero rfl rfl).trans (by change 0 = (1 : ℤ) • p1U R 0; rw [p1U_zero, smul_zero])
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom h) .p0r .e = (-1 : ℤ) • p1U R (pa0 R)
    rw [neg_one_smul_u, ← p1U_neg]; exact hhr
  · exact (p1Ind_δ_gt_b rfl).trans (by change 0 = (1 : ℤ) • p1U R 0; rw [p1U_zero, smul_zero])
  · exact (p1Ind_δ_gt_b rfl).trans (by change 0 = (-1 : ℤ) • p1U R 0; rw [p1U_zero, smul_zero])
  · exact (p1Ind_δ_eq_zero rfl rfl).trans (by change 0 = (1 : ℤ) • p1U R 0; rw [p1U_zero, smul_zero])

/-- Test 1 (`p0Zero`): eliminate `(((0 : Fin 3), .p0y), ((1 : Fin 3), .p1))` via `succYP` to recover `p1TestP0Zero`. -/
theorem succTestP0Zero_acyclic (hφ : SuccBasicAgree R withPin φ) :
    IsAcyclic (p1InduceSub R withPin φ hv (p1TestP0Zero R withPin)) := by
  refine isAcyclic_p0Cone R withPin φ hv hφ (pa0 R) (spa0 R) (c0_pa0 R) (hs_spa0 R) (dP1_spa0 R) ?_ ?_
  · rw [phi_spa0_eq hφ, sToU_val, sVal_add, sVal_single_spec (hs_spa0 R),
      sVal_single_spec (c0_pa0 R).spec.neg]; simp
  · rw [phi_spa0_eq hφ, sToU_val, sVal_add, sVal_single_spec (hs_spa0 R),
      sVal_single_spec (c0_pa0 R).spec.neg]; simp

/-- Test 11 (`vZero`, `p1TestsV (.inr 1)`): eliminate `(((0 : Fin 3), .p0y), ((1 : Fin 3), .p1))` via `succYP` to
recover `p1TestP0Zero` (the `iotaRY * b 0` term sits purely at `(.p0y, .e)`). -/
theorem succTestVZero_acyclic (hφ : SuccBasicAgree R withPin φ) :
    IsAcyclic (p1InduceSub R withPin φ hv (p1TestVZero R withPin)) := by
  have hval : ∀ j : SuccIdx, j ≠ .p0y →
      TwistEnd.val (p1SuccDataU R withPin)
        (φ.toAlgebraHom (spa0 (withPin := withPin) R -
          (aiota00 R * abR R 0 - aiotaRY R * ab R 0))) j .e =
        TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (spa0 R)) j .e := by
    intro j hj
    have hm : φ.toAlgebraHom (spa0 (withPin := withPin) R -
          (aiota00 R * abR R 0 - aiotaRY R * ab R 0)) =
        φ.toAlgebraHom (spa0 R) + sToU R withPin (sSingle R .p0y .e (-(aiota01 R * abR R 0))) := by
      have h1 := phi_sub φ (spa0 (withPin := withPin) R) (aiota00 R * abR R 0 - aiotaRY R * ab R 0)
      have h2 := phi_sub φ (aiota00 (withPin := withPin) R * abR R 0) (aiotaRY R * ab R 0)
      have h3 := phi_mul φ (aiota00 (withPin := withPin) R) (abR R 0)
      have h4 := phi_mul φ (aiotaRY (withPin := withPin) R) (ab R 0)
      exact h1.trans (by
        rw [h2, h3, h4, hφ.bR 0, mul_zero, zero_sub, sub_neg_eq_add, hφ.iotaRY, hφ.b 0,
          sToU_mul, succIotaRY_mul_succB0])
    rw [hm, val_add_u, sToU_val, val_sSingle, ite_eq_right (by intro ⟨h, _⟩; exact hj h),
      p1U_zero, add_zero]
  dsimp only [p1TestVZero]
  refine isAcyclic_p0Cone R withPin φ hv hφ _ _ _ _ _ ?_ ?_
  · refine (hval .p0x (by decide)).trans ?_
    rw [phi_spa0_eq hφ, sToU_val, sVal_add, sVal_single_spec (hs_spa0 R),
      sVal_single_spec (c0_pa0 R).spec.neg]; simp
  · refine (hval .p0r (by decide)).trans ?_
    rw [phi_spa0_eq hφ, sToU_val, sVal_add, sVal_single_spec (hs_spa0 R),
      sVal_single_spec (c0_pa0 R).spec.neg]; simp

/-- Test 2 (`p1Inf`): eliminate `(((0 : Fin 3), .p0x), ((1 : Fin 3), .p1))` via `succXP` to recover `p1TestP1Inf`. -/
theorem succTestP1Inf_acyclic (hφ : SuccBasicAgree R withPin φ) :
    IsAcyclic (p1InduceSub R withPin φ hv (p1TestP1Inf R withPin)) := by
  let t := p1TestP1Inf R withPin
  let e5 := equivConeP R withPin (xP R) (pb1 R) (spb2 R) (c0_xP R) (c0_pb1 R) (hs_spb2 R) (dP1_spb2 R)
  refine isAcyclic_of_reindex e5 ?_
  let T := reindex (p1InduceSub R withPin φ hv t) e5
  have h03 : T.δ 0 3 = ((1 : ℤˣ) : ℤ) • T.f 0 := by
    dsimp only [T, reindex, e5, equivConeP, Equiv.coe_fn_mk]
    refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (xP R)) .p0x .p1 = (1 : ℤ) • p1U R (eP1 R 0)
    rw [hφ.xP, sToU_val, succXP, sVal_sSingle_eP1 .p0x .p1 .p0x .p1 0]; simp
  rw [show IsAcyclic T ↔ _ from isAcyclic_of_gaussian_unit T 0 3 (by decide) (by rfl) (by rfl)
    (by dsimp only [T, reindex, e5, equivConeP, Equiv.coe_fn_mk]; exact p1Ind_δ_eq_zero rfl rfl)
    (by dsimp only [T, reindex, e5, equivConeP, Equiv.coe_fn_mk]; exact p1Ind_δ_eq_zero rfl rfl)
    (by dsimp only [T, reindex, e5, equivConeP, Equiv.coe_fn_mk]; exact p1Ind_δ_gt_b rfl) 1 h03]
  refine isAcyclic_of_reindex equivFin5Drop03 ?_
  refine isAcyclic_of_congr
    (T₁ := push (p1LocUHom R withPin)
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
        (p1TestsU R withPin 2)))
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ ?_)
    (p1TestU_acyclic R withPin 2)
  have hcol3 : ∀ k : Fin 3, T.δ (equivFin5Drop03 k).1 3 = 0 := by
    intro k; fin_cases k <;> dsimp only [T, reindex, e5, equivConeP, equivFin5Drop03, Equiv.coe_fn_mk]
    · refine (p1Ind_δ_ne_b rfl).trans ?_
      change TwistEnd.val _ (φ.toAlgebraHom (xP R)) .p0y .p1 = 0
      rw [hφ.xP, sToU_val, succXP, val_sSingle]; simp [p1U_zero]
    · refine (p1Ind_δ_ne_b rfl).trans ?_
      change TwistEnd.val _ (φ.toAlgebraHom (xP R)) .p0r .p1 = 0
      rw [hφ.xP, sToU_val, succXP, val_sSingle]; simp [p1U_zero]
    · exact p1Ind_δ_gt_b rfl
  change p1U R (tDel t j i) =
    T.δ (equivFin5Drop03 j).1 (equivFin5Drop03 i).1 -
      T.δ (equivFin5Drop03 j).1 3 * _ * T.δ 0 (equivFin5Drop03 i).1
  rw [hcol3 j, zero_mul, zero_mul, sub_zero]
  fin_cases j <;> fin_cases i <;> symm <;>
    dsimp only [T, reindex, e5, equivConeP, equivFin5Drop03, Equiv.coe_fn_mk]
  · refine Eq.trans ?_ p1U_zero.symm; exact p1Ind_δ_eq_zero rfl rfl
  · trans ((1 : ℤ).negOnePow : ℤ) • p1U R (-xP R)
    · exact p1Ind_δ_eq (hv := hv) (t := t) rfl
    · rw [np_one, neg_one_smul_u, p1U_neg, neg_neg]; rfl
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (spb2 R)) .p0y .e = p1U R (spb2 R)
    rw [phi_spb2_eq hφ, sToU_val, sVal_add, sVal_single_spec (hs_spb2 R),
      sVal_single_spec (c0_pb1 R).spec]; simp
  · refine Eq.trans ?_ p1U_zero.symm; exact p1Ind_δ_eq_zero rfl rfl
  · refine Eq.trans ?_ p1U_zero.symm; exact p1Ind_δ_eq_zero rfl rfl
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (spb2 R)) .p0r .e = p1U R (pb1 R)
    rw [phi_spb2_eq hφ, sToU_val, sVal_add, sVal_single_spec (hs_spb2 R),
      sVal_single_spec (c0_pb1 R).spec]; simp
  · exact (p1Ind_δ_gt_b rfl).trans p1U_zero.symm
  · exact (p1Ind_δ_gt_b rfl).trans p1U_zero.symm
  · refine Eq.trans ?_ p1U_zero.symm; exact p1Ind_δ_eq_zero rfl rfl

private lemma forkQ_v_eq (f g : pathAlgebra R (P1V withPin))
    (hf : Closed0 R 5 7 f) (hg : Closed0 R 6 7 g) (a : Fin 3) :
    tV (mkFork3 R 5 6 7 f g hf hg) a = if a.1 = 0 then 5 else if a.1 = 1 then 6 else 7 := by
  fin_cases a <;> rfl

/-- Equivalence between `Fin 5` and the matching generators of `mkFork3 5 6 7 _ _`. -/
private def equivForkQ (f g : pathAlgebra R (P1V withPin))
    (hf : Closed0 R 5 7 f) (hg : Closed0 R 6 7 g) :
    Fin 5 ≃ { p : Fin 3 × SuccIdx //
      p.2.vert = tV (mkFork3 R 5 6 7 f g hf hg) p.1 } where
  toFun
    | 0 => ⟨((0 : Fin 3), .h), rfl⟩
    | 1 => ⟨((1 : Fin 3), .q0), rfl⟩
    | 2 => ⟨((2 : Fin 3), .q1r), rfl⟩
    | 3 => ⟨((2 : Fin 3), .q1x), rfl⟩
    | 4 => ⟨((2 : Fin 3), .q1y), rfl⟩
  invFun := fun ⟨(a, s), hs⟩ ↦
    match s with
    | .h => 0
    | .q0 => 1
    | .q1r => 2
    | .q1x => 3
    | .q1y => 4
    | _ => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨(a, s), hs⟩ ↦ by
    rw [forkQ_v_eq] at hs
    fin_cases a <;> cases s <;> first | rfl | (simp [SuccIdx.vert] at hs)

/-- Test 3 (`q1Zero`): eliminate `(((1 : Fin 3), .q0), ((2 : Fin 3), .q1y))` via `succYQ` to recover `p1TestQ1Zero`. -/
theorem succTestQ1Zero_acyclic (hφ : SuccBasicAgree R withPin φ) :
    IsAcyclic (p1InduceSub R withPin φ hv (p1TestQ1Zero R withPin)) := by
  let t := p1TestQ1Zero R withPin
  let e5 := equivForkQ R withPin (aq1 R 0 * xQ R) (yQ R) ((c0_aq1 R 0).mul (c0_xQ R)) (c0_yQ R)
  refine isAcyclic_of_reindex e5 ?_
  let T := reindex (p1InduceSub R withPin φ hv t) e5
  have h14 : T.δ 1 4 = ((1 : ℤˣ) : ℤ) • T.f 1 := by
    dsimp only [T, reindex, e5, equivForkQ, Equiv.coe_fn_mk]
    refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (yQ R)) .q0 .q1y = (1 : ℤ) • p1U R (eP1 R 7)
    rw [hφ.yQ, sToU_val, succYQ, sVal_sSingle_eP1 .q0 .q1y .q0 .q1y 7]; simp
  rw [show IsAcyclic T ↔ _ from isAcyclic_of_gaussian_unit T 1 4 (by decide) (by rfl) (by rfl)
    (by dsimp only [T, reindex, e5, equivForkQ, Equiv.coe_fn_mk]; exact p1Ind_δ_eq_zero rfl rfl)
    (by dsimp only [T, reindex, e5, equivForkQ, Equiv.coe_fn_mk]; exact p1Ind_δ_eq_zero rfl rfl)
    (by dsimp only [T, reindex, e5, equivForkQ, Equiv.coe_fn_mk]; exact p1Ind_δ_gt_b rfl) 1 h14]
  refine isAcyclic_of_reindex equivFin5Drop14 ?_
  let ε : Fin 3 → ℤˣ := ![1, -1, 1]
  refine isAcyclic_of_congr
    (T₁ := changeSign (push (p1LocUHom R withPin)
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
        (p1TestsU R withPin 3))) ε)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ ?_)
    (isAcyclic_changeSign ε (p1TestU_acyclic R withPin 3))
  have hrow1 : ∀ k : Fin 3, T.δ 1 (equivFin5Drop14 k).1 = 0 := by
    intro k; fin_cases k <;> dsimp only [T, reindex, e5, equivForkQ, equivFin5Drop14, Equiv.coe_fn_mk]
    · exact p1Ind_δ_gt_b rfl
    · refine (p1Ind_δ_ne_b rfl).trans ?_
      change TwistEnd.val _ (φ.toAlgebraHom (yQ R)) .q0 .q1r = 0
      rw [hφ.yQ, sToU_val, succYQ, val_sSingle]; simp [p1U_zero]
    · refine (p1Ind_δ_ne_b rfl).trans ?_
      change TwistEnd.val _ (φ.toAlgebraHom (yQ R)) .q0 .q1x = 0
      rw [hφ.yQ, sToU_val, succYQ, val_sSingle]; simp [p1U_zero]
  have hfq : φ.toAlgebraHom (aq1 (withPin := withPin) R 0 * xQ R) =
      sToU R withPin (sSingle R .h .q1x (aq1 R 0 * xQ R)) :=
    (phi_mul φ (aq1 (withPin := withPin) R 0) (xQ R)).trans (by
      rw [hφ.q1 0, hφ.xQ, sToU_mul, succQ1,
        sSingle_q0_mul_succXQ R ((c0_aq1 R 0).mul (c0_xQ R)).spec])
  change ((ε j * ε i : ℤˣ) : ℤ) • p1U R (tDel t j i) =
    T.δ (equivFin5Drop14 j).1 (equivFin5Drop14 i).1 -
      T.δ (equivFin5Drop14 j).1 4 * _ * T.δ 1 (equivFin5Drop14 i).1
  rw [hrow1 i, mul_zero, sub_zero]
  fin_cases j <;> fin_cases i <;> symm <;>
    dsimp only [T, reindex, e5, equivForkQ, equivFin5Drop14, Equiv.coe_fn_mk]
  · exact (p1Ind_δ_eq_zero rfl rfl).trans (by change 0 = (1 : ℤ) • p1U R 0; rw [p1U_zero, smul_zero])
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (aq1 R 0 * xQ R)) .h .q1r = (-1 : ℤ) • p1U R 0
    rw [hfq, sToU_val, val_sSingle]; simp [p1U_zero]
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (aq1 R 0 * xQ R)) .h .q1x = (1 : ℤ) • p1U R (aq1 R 0 * xQ R)
    rw [hfq, sToU_val, sVal_single_spec ((c0_aq1 R 0).mul (c0_xQ R)).spec]; simp
  · exact (p1Ind_δ_gt_b rfl).trans (by change 0 = (-1 : ℤ) • p1U R 0; rw [p1U_zero, smul_zero])
  · exact (p1Ind_δ_eq_zero rfl rfl).trans (by change 0 = (1 : ℤ) • p1U R 0; rw [p1U_zero, smul_zero])
  · exact (p1Ind_δ_eq (R := R) (withPin := withPin) (hv := hv) (t := t) rfl)
  · exact (p1Ind_δ_gt_b rfl).trans (by change 0 = (1 : ℤ) • p1U R 0; rw [p1U_zero, smul_zero])
  · refine Eq.trans ?_ (by change 0 = (-1 : ℤ) • p1U R 0; rw [p1U_zero, smul_zero]); exact p1Ind_δ_eq_zero rfl rfl
  · exact (p1Ind_δ_eq_zero rfl rfl).trans (by change 0 = (1 : ℤ) • p1U R 0; rw [p1U_zero, smul_zero])

/-- Test 4 (`q0Inf`): eliminate `(((1 : Fin 3), .q0), ((2 : Fin 3), .q1x))` via `succXQ` to recover `p1TestQ0Inf`. -/
theorem succTestQ0Inf_acyclic (hφ : SuccBasicAgree R withPin φ) :
    IsAcyclic (p1InduceSub R withPin φ hv (p1TestQ0Inf R withPin)) := by
  let t := p1TestQ0Inf R withPin
  let e5 := equivForkQ R withPin (aq0 R 2 * yQ R) (xQ R) ((c0_aq0 R 2).mul (c0_yQ R)) (c0_xQ R)
  refine isAcyclic_of_reindex e5 ?_
  let T := reindex (p1InduceSub R withPin φ hv t) e5
  have h13 : T.δ 1 3 = ((1 : ℤˣ) : ℤ) • T.f 1 := by
    dsimp only [T, reindex, e5, equivForkQ, Equiv.coe_fn_mk]
    refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (xQ R)) .q0 .q1x = (1 : ℤ) • p1U R (eP1 R 7)
    rw [hφ.xQ, sToU_val, succXQ, sVal_sSingle_eP1 .q0 .q1x .q0 .q1x 7]; simp
  rw [show IsAcyclic T ↔ _ from isAcyclic_of_gaussian_unit T 1 3 (by decide) (by rfl) (by rfl)
    (by dsimp only [T, reindex, e5, equivForkQ, Equiv.coe_fn_mk]; exact p1Ind_δ_eq_zero rfl rfl)
    (by dsimp only [T, reindex, e5, equivForkQ, Equiv.coe_fn_mk]; exact p1Ind_δ_eq_zero rfl rfl)
    (by dsimp only [T, reindex, e5, equivForkQ, Equiv.coe_fn_mk]; exact p1Ind_δ_gt_b rfl) 1 h13]
  refine isAcyclic_of_reindex equivFin5Drop13 ?_
  refine isAcyclic_of_congr
    (T₁ := push (p1LocUHom R withPin)
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
        (p1TestsU R withPin 4)))
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ ?_)
    (p1TestU_acyclic R withPin 4)
  have hrow1 : ∀ k : Fin 3, T.δ 1 (equivFin5Drop13 k).1 = 0 := by
    intro k; fin_cases k <;> dsimp only [T, reindex, e5, equivForkQ, equivFin5Drop13, Equiv.coe_fn_mk]
    · exact p1Ind_δ_gt_b rfl
    · refine (p1Ind_δ_ne_b rfl).trans ?_
      change TwistEnd.val _ (φ.toAlgebraHom (xQ R)) .q0 .q1r = 0
      rw [hφ.xQ, sToU_val, succXQ, val_sSingle]; simp [p1U_zero]
    · refine (p1Ind_δ_ne_b rfl).trans ?_
      change TwistEnd.val _ (φ.toAlgebraHom (xQ R)) .q0 .q1y = 0
      rw [hφ.xQ, sToU_val, succXQ, val_sSingle]; simp [p1U_zero]
  have hfq : φ.toAlgebraHom (aq0 (withPin := withPin) R 2 * yQ R) =
      sToU R withPin (sSingle R .h .q1y (aq0 R 2 * yQ R)) :=
    (phi_mul φ (aq0 (withPin := withPin) R 2) (yQ R)).trans (by
      rw [hφ.q0 2, hφ.yQ, sToU_mul, succQ0,
        sSingle_q0_mul_succYQ R ((c0_aq0 R 2).mul (c0_yQ R)).spec])
  change p1U R (tDel t j i) =
    T.δ (equivFin5Drop13 j).1 (equivFin5Drop13 i).1 -
      T.δ (equivFin5Drop13 j).1 3 * _ * T.δ 1 (equivFin5Drop13 i).1
  rw [hrow1 i, mul_zero, sub_zero]
  fin_cases j <;> fin_cases i <;> symm <;>
    dsimp only [T, reindex, e5, equivForkQ, equivFin5Drop13, Equiv.coe_fn_mk]
  · refine Eq.trans ?_ p1U_zero.symm; exact p1Ind_δ_eq_zero rfl rfl
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (aq0 R 2 * yQ R)) .h .q1r = p1U R 0
    rw [hfq, sToU_val, val_sSingle]; simp [p1U_zero]
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (aq0 R 2 * yQ R)) .h .q1y = p1U R (aq0 R 2 * yQ R)
    rw [hfq, sToU_val, sVal_single_spec ((c0_aq0 R 2).mul (c0_yQ R)).spec]; simp
  · exact (p1Ind_δ_gt_b rfl).trans p1U_zero.symm
  · refine Eq.trans ?_ p1U_zero.symm; exact p1Ind_δ_eq_zero rfl rfl
  · trans ((-1 : ℤ).negOnePow : ℤ) • p1U R (-xQ R)
    · exact p1Ind_δ_eq (hv := hv) (t := t) rfl
    · rw [np_neg_one, neg_one_smul_u, p1U_neg, neg_neg]; rfl
  · exact (p1Ind_δ_gt_b rfl).trans p1U_zero.symm
  · refine Eq.trans ?_ p1U_zero.symm; exact p1Ind_δ_eq_zero rfl rfl
  · refine Eq.trans ?_ p1U_zero.symm; exact p1Ind_δ_eq_zero rfl rfl

end SmallTests

/-! ## Section 4: Test 6 (`Tri2_0`) -/

section Tri20

private inductive Tri20Idx : Type
  | a (k : Fin 3)
  | b (k : Fin 3)
  | c (k : Fin 4)
  | q
  deriving DecidableEq

private def Tri20Idx.all : List Tri20Idx :=
  [.a 0, .a 1, .a 2, .b 0, .b 1, .b 2, .c 0, .c 1, .c 2, .c 3, .q]

private instance : Fintype Tri20Idx :=
  Fintype.ofList Tri20Idx.all fun x ↦ by
    cases x with
    | a k | b k => fin_cases k <;> decide
    | c k => fin_cases k <;> decide
    | q => decide

private def tri20ToLeft : Tri20Idx → Fin 12 × SuccIdx
  | .a k => (0, .r1a k)
  | .b k => (0, .r1b k)
  | .c k => (0, .r1c k)
  | .q => (0, .r1q)

private def tri20ToRight : Tri20Idx → Fin 12 × SuccIdx
  | .a k => (⟨1 + k.1, by omega⟩, .e)
  | .b k => (⟨4 + k.1, by omega⟩, .e)
  | .c k => (⟨7 + k.1, by omega⟩, .e)
  | .q => (11, .q0)

private lemma tri20_v_eq (R : Type) [CommRing R] (withPin : Bool) (i : Fin 12) :
    tV (p1TestTri2_0 R withPin) i = if i.1 = 0 then 3 else if i.1 = 11 then 6 else 4 := by
  change (if i.1 = 0 then (3 : P1V withPin) else if i.1 = 11 then 6 else 4).toFin = _
  split_ifs <;> rfl

private lemma tri20_v_left (R : Type) [CommRing R] (withPin : Bool) (x : Tri20Idx) :
    (tri20ToLeft x).2.vert = tV (p1TestTri2_0 R withPin) (tri20ToLeft x).1 := by
  rw [tri20_v_eq]; cases x <;> rfl

private lemma tri20_v_right (R : Type) [CommRing R] (withPin : Bool) (x : Tri20Idx) :
    (tri20ToRight x).2.vert = tV (p1TestTri2_0 R withPin) (tri20ToRight x).1 := by
  rw [tri20_v_eq]
  cases x with
  | a k => change (4 : Fin 8) = if 1 + k.1 = 0 then 3 else if 1 + k.1 = 11 then 6 else 4; split_ifs <;> first | rfl | omega
  | b k => change (4 : Fin 8) = if 4 + k.1 = 0 then 3 else if 4 + k.1 = 11 then 6 else 4; split_ifs <;> first | rfl | omega
  | c k => change (4 : Fin 8) = if 7 + k.1 = 0 then 3 else if 7 + k.1 = 11 then 6 else 4; split_ifs <;> first | rfl | omega
  | q => rfl

private lemma phi_tri20In {R : Type} [CommRing R] {withPin : Bool}
    {φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))}
    (hφ : SuccBasicAgree R withPin φ) :
    (∀ k : Fin 3, φ.toAlgebraHom (tDel (p1TestTri2_0 R withPin) (0 : Fin 12) (⟨1 + k.1, by omega⟩ : Fin 12)) =
        sToU R withPin (succA R k)) ∧
    (∀ k : Fin 3, φ.toAlgebraHom (tDel (p1TestTri2_0 R withPin) (0 : Fin 12) (⟨4 + k.1, by omega⟩ : Fin 12)) =
        sToU R withPin (succB R k)) ∧
    (∀ k : Fin 4, φ.toAlgebraHom (tDel (p1TestTri2_0 R withPin) (0 : Fin 12) (⟨7 + k.1, by omega⟩ : Fin 12)) =
        sToU R withPin (succC R k)) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · fin_cases k
    · exact hφ.a 0
    · exact hφ.a 1
    · exact hφ.a 2
  · fin_cases k
    · exact hφ.b 0
    · exact hφ.b 1
    · exact hφ.b 2
  · fin_cases k
    · exact hφ.c 0
    · exact hφ.c 1
    · exact hφ.c 2
    · exact hφ.c 3

/-- Test 7 (`tri2_0`): 11-to-11 `isAcyclic_pairMatch` pairing slot 0 (`R'₁`) against slots
`1..10` (`E`) and `11` (`Q'₀`). -/
theorem succTestTri2_0_acyclic (R : Type) [CommRing R] (withPin : Bool)
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (hv : P1DiagVertexMap R withPin φ)
    (hφ : SuccBasicAgree R withPin φ) :
    IsAcyclic (p1InduceSub R withPin φ hv (p1TestTri2_0 R withPin)) := by
  let t := p1TestTri2_0 R withPin
  let e : Tri20Idx ⊕ Tri20Idx ≃ { p : Fin 12 × SuccIdx // p.2.vert = tV (p1TestTri2_0 R withPin) p.1 } :=
    { toFun
        | .inl x => ⟨tri20ToLeft x, tri20_v_left R withPin x⟩
        | .inr x => ⟨tri20ToRight x, tri20_v_right R withPin x⟩
      invFun := fun ⟨(a, s), hs⟩ ↦
        match s with
        | .r1a k => .inl (.a k)
        | .r1b k => .inl (.b k)
        | .r1c k => .inl (.c k)
        | .r1q => .inl .q
        | .q0 => .inr .q
        | .e =>
          if h1 : 1 ≤ a.1 ∧ a.1 ≤ 3 then .inr (.a ⟨a.1 - 1, by omega⟩)
          else if h2 : 4 ≤ a.1 ∧ a.1 ≤ 6 then .inr (.b ⟨a.1 - 4, by omega⟩)
          else if h3 : 7 ≤ a.1 ∧ a.1 ≤ 10 then .inr (.c ⟨a.1 - 7, by omega⟩)
          else .inr .q
        | _ => .inr .q
      left_inv
        | .inl x => by cases x <;> rfl
        | .inr (.a k) => by fin_cases k <;> rfl
        | .inr (.b k) => by fin_cases k <;> rfl
        | .inr (.c k) => by fin_cases k <;> rfl
        | .inr .q => rfl
      right_inv := fun ⟨(a, s), hs⟩ ↦ by
        have hsv := hs
        rw [tri20_v_eq] at hsv
        cases s with
        | r1a k | r1b k | r1c k | r1q =>
          have ha0 : a.1 = 0 := by
            by_contra h; simp only [SuccIdx.vert, h, ↓reduceIte] at hsv; split_ifs at hsv <;> omega
          ext <;> simp [tri20ToLeft, ha0]
        | q0 =>
          have ha11 : a.1 = 11 := by
            simp only [SuccIdx.vert] at hsv; split_ifs at hsv <;> first | assumption | omega
          ext <;> simp [tri20ToRight, ha11]
        | e =>
          simp only [SuccIdx.vert] at hsv
          have ha : a.1 ≠ 0 ∧ a.1 ≠ 11 :=
            ⟨by intro h; simp [h] at hsv, by intro h; simp [h] at hsv⟩
          have ha12 := a.2
          by_cases h1 : 1 ≤ a.1 ∧ a.1 ≤ 3
          · ext <;> simp [tri20ToRight, h1]
          · by_cases h2 : 4 ≤ a.1 ∧ a.1 ≤ 6
            · ext <;> simp [tri20ToRight, h1, h2]
            · have h3 : 7 ≤ a.1 ∧ a.1 ≤ 10 := by omega
              ext <;> simp [tri20ToRight, h1, h2, h3]
        | _ => exfalso; simp only [SuccIdx.vert] at hsv; split_ifs at hsv <;> omega }
  refine isAcyclic_of_reindex e ?_
  refine isAcyclic_pairMatch _ (fun _ ↦ 1) ?_ ?_ ?_ ?_
  · intro x; cases x with
    | a k => change (1 : ℤ) + 0 = (if 1 + k.1 = 0 then 1 else if 1 + k.1 = 11 then -1 else 0) + 0 + 1
             fin_cases k <;> simp
    | b k => change (1 : ℤ) + 0 = (if 4 + k.1 = 0 then 1 else if 4 + k.1 = 11 then -1 else 0) + 0 + 1
             fin_cases k <;> simp
    | c k => change (1 : ℤ) + 0 = (if 7 + k.1 = 0 then 1 else if 7 + k.1 = 11 then -1 else 0) + 0 + 1
             fin_cases k <;> simp
    | q => rfl
  · rintro (_ | _ | _ | _) <;> rfl
  · intro x y
    dsimp only [reindex, e, Equiv.coe_fn_mk]
    apply p1Ind_δ_gt
    change (tri20ToLeft y).1.1 < (tri20ToRight x).1.1
    cases x <;> cases y <;> simp [tri20ToLeft, tri20ToRight]
  · have hIn := phi_tri20In hφ
    intro x y
    have hne : (tri20ToLeft x).1 ≠ (tri20ToRight y).1 := by
      intro h
      have hval := congrArg Fin.val h
      cases x <;> cases y <;> simp [tri20ToLeft, tri20ToRight] at hval <;> omega
    dsimp only [reindex, e, Equiv.coe_fn_mk]
    refine (p1Ind_δ_ne (t := t) hne).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (tDel (p1TestTri2_0 R withPin) (tri20ToLeft x).1 (tri20ToRight y).1))
      (tri20ToLeft x).2 (tri20ToRight y).2 = _
    cases x <;> cases y <;> simp only [tri20ToLeft, tri20ToRight, reduceCtorEq, ↓reduceIte,
      Tri20Idx.a.injEq, Tri20Idx.b.injEq, Tri20Idx.c.injEq]
    · rw [hIn.1, sToU_val, sVal_succA]; simp [SuccIdx.r1a.injEq]
      split_ifs <;> first | rfl | exact p1U_zero
    · rw [hIn.2.1, sToU_val, sVal_succB]; simp [p1U_zero]
    · rw [hIn.2.2, sToU_val, sVal_succC]; simp [p1U_zero]
    · change TwistEnd.val _ (φ.toAlgebraHom (ar2 R)) _ _ = 0
      rw [hφ.rel2, sToU_val, sVal_succRel2]; simp [p1U_zero]
    · rw [hIn.1, sToU_val, sVal_succA]; simp [p1U_zero]
    · rw [hIn.2.1, sToU_val, sVal_succB]; simp [SuccIdx.r1b.injEq]
      split_ifs <;> first | rfl | exact p1U_zero
    · rw [hIn.2.2, sToU_val, sVal_succC]; simp [p1U_zero]
    · change TwistEnd.val _ (φ.toAlgebraHom (ar2 R)) _ _ = 0
      rw [hφ.rel2, sToU_val, sVal_succRel2]; simp [p1U_zero]
    · rw [hIn.1, sToU_val, sVal_succA]; simp [p1U_zero]
    · rw [hIn.2.1, sToU_val, sVal_succB]; simp [p1U_zero]
    · rw [hIn.2.2, sToU_val, sVal_succC]; simp [SuccIdx.r1c.injEq]
      split_ifs <;> first | rfl | exact p1U_zero
    · change TwistEnd.val _ (φ.toAlgebraHom (ar2 R)) _ _ = 0
      rw [hφ.rel2, sToU_val, sVal_succRel2]; simp [p1U_zero]
    · rw [hIn.1, sToU_val, sVal_succA]; simp [p1U_zero]
    · rw [hIn.2.1, sToU_val, sVal_succB]; simp [p1U_zero]
    · rw [hIn.2.2, sToU_val, sVal_succC]; simp [p1U_zero]
    · change TwistEnd.val _ (φ.toAlgebraHom (ar2 R)) .r1q .q0 = ((1 : ℤˣ) : ℤ) • p1U R (eP1 R 7)
      rw [hφ.rel2, sToU_val, sVal_succRel2]; simp

end Tri20

/-! ## Section 5: Test 7 (`Tri2_1`) -/

section Tri21

private def isQIdx : SuccIdx → Bool
  | .r0q | .r1q | .q1r | .q1x | .q1y => true
  | _ => false

private def isTri21Upper : Fin 17 × SuccIdx → Bool
  | (a, .r1a k) => a.1 == 1 && k.1 != 0
  | (a, .r1b k) => a.1 == 1 && k.1 != 0
  | (a, .r1c k) => a.1 == 1 && k.1 != 0
  | (a, _) => a.1 == 0

private lemma tri21_v_eq (R : Type) [CommRing R] (withPin : Bool) (i : Fin 17) :
    tV (p1TestTri2_1 R withPin) i =
      if i.1 = 0 then 2 else if i.1 = 1 ∨ i.1 = 2 then 3 else if i.1 = 16 then 7 else 4 := by
  change (if i.1 = 0 then (2 : P1V withPin)
    else if i.1 = 1 ∨ i.1 = 2 then 3 else if i.1 = 16 then 7 else 4).toFin = _
  split_ifs <;> rfl

private lemma phi_tri21In0 {R : Type} [CommRing R] {withPin : Bool}
    {φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))}
    (hφ : SuccBasicAgree R withPin φ) (k : ℕ) :
    φ.toAlgebraHom (tri2_1In0 (withPin := withPin) R k) = 0 := by
  match k with
  | 3 => exact hφ.aR 0
  | 4 => rw [tri2_1In0, phi_neg, hφ.aR 1, neg_zero]
  | 5 => rw [tri2_1In0, phi_neg, hφ.aR 2, neg_zero]
  | 6 => rw [tri2_1In0, phi_neg, hφ.aR 3, neg_zero]
  | 7 => exact hφ.bR 0
  | 8 => rw [tri2_1In0, phi_neg, hφ.bR 1, neg_zero]
  | 9 => rw [tri2_1In0, phi_neg, hφ.bR 2, neg_zero]
  | 10 => rw [tri2_1In0, phi_neg, hφ.bR 3, neg_zero]
  | 11 => exact hφ.cR 0
  | 12 => rw [tri2_1In0, phi_neg, hφ.cR 1, neg_zero]
  | 13 => rw [tri2_1In0, phi_neg, hφ.cR 2, neg_zero]
  | 14 => rw [tri2_1In0, phi_neg, hφ.cR 3, neg_zero]
  | 15 => rw [tri2_1In0, phi_neg, hφ.cR 4, neg_zero]
  | 0 | 1 | 2 | _ + 16 => exact phi_zero φ

private lemma val_phi_tri21In1_r1q {R : Type} [CommRing R] {withPin : Bool}
    {φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))}
    (hφ : SuccBasicAgree R withPin φ) (k : ℕ) (i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin)
      (φ.toAlgebraHom (tri2_1In1 (withPin := withPin) R k)) .r1q i = 0 := by
  match k with
  | 3 => rw [tri2_1In1, hφ.a 0, sToU_val, sVal_succA]; simp [p1U_zero]
  | 4 => rw [tri2_1In1, hφ.a 1, sToU_val, sVal_succA]; simp [p1U_zero]
  | 5 => rw [tri2_1In1, hφ.a 2, sToU_val, sVal_succA]; simp [p1U_zero]
  | 7 => rw [tri2_1In1, hφ.b 0, sToU_val, sVal_succB]; simp [p1U_zero]
  | 8 => rw [tri2_1In1, hφ.b 1, sToU_val, sVal_succB]; simp [p1U_zero]
  | 9 => rw [tri2_1In1, hφ.b 2, sToU_val, sVal_succB]; simp [p1U_zero]
  | 11 => rw [tri2_1In1, hφ.c 0, sToU_val, sVal_succC]; simp [p1U_zero]
  | 12 => rw [tri2_1In1, hφ.c 1, sToU_val, sVal_succC]; simp [p1U_zero]
  | 13 => rw [tri2_1In1, hφ.c 2, sToU_val, sVal_succC]; simp [p1U_zero]
  | 14 => rw [tri2_1In1, hφ.c 3, sToU_val, sVal_succC]; simp [p1U_zero]
  | 0 | 1 | 2 | 6 | 10 | 15 | _ + 16 => exact val_phi_zero φ .r1q i

private lemma val_phi_tri21In2_r1q {R : Type} [CommRing R] {withPin : Bool}
    {φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))}
    (hφ : SuccBasicAgree R withPin φ) (k : ℕ) (i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin)
      (φ.toAlgebraHom (tri2_1In2 (withPin := withPin) R k)) .r1q i = 0 := by
  match k with
  | 4 => rw [tri2_1In2, hφ.a 0, sToU_val, sVal_succA]; simp [p1U_zero]
  | 5 => rw [tri2_1In2, hφ.a 1, sToU_val, sVal_succA]; simp [p1U_zero]
  | 6 => rw [tri2_1In2, hφ.a 2, sToU_val, sVal_succA]; simp [p1U_zero]
  | 8 => rw [tri2_1In2, hφ.b 0, sToU_val, sVal_succB]; simp [p1U_zero]
  | 9 => rw [tri2_1In2, hφ.b 1, sToU_val, sVal_succB]; simp [p1U_zero]
  | 10 => rw [tri2_1In2, hφ.b 2, sToU_val, sVal_succB]; simp [p1U_zero]
  | 12 => rw [tri2_1In2, hφ.c 0, sToU_val, sVal_succC]; simp [p1U_zero]
  | 13 => rw [tri2_1In2, hφ.c 1, sToU_val, sVal_succC]; simp [p1U_zero]
  | 14 => rw [tri2_1In2, hφ.c 2, sToU_val, sVal_succC]; simp [p1U_zero]
  | 15 => rw [tri2_1In2, hφ.c 3, sToU_val, sVal_succC]; simp [p1U_zero]
  | 0 | 1 | 2 | 3 | 7 | 11 | _ + 16 => exact val_phi_zero φ .r1q i

private lemma val_phi_tri21Corr2_r1q {R : Type} [CommRing R] {withPin : Bool}
    {φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))}
    (hφ : SuccBasicAgree R withPin φ) (i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin)
      (φ.toAlgebraHom (tri2_1Corr2 (withPin := withPin) R)) .r1q i = 0 := by
  have ha : ∀ k : Fin 3, ∀ y : pathAlgebra R (P1V withPin),
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (aa R k * y)) .r1q i = 0 := fun k y ↦
    (congrArg (fun M ↦ TwistEnd.val (p1SuccDataU R withPin) M .r1q i)
      ((phi_mul φ (aa R k) y).trans (by rw [hφ.a k]))).trans
      (val_mul_row_zero (M := sToU R withPin (succA R k)) (N := φ.toAlgebraHom y) fun l ↦ by
        rw [sToU_val, sVal_succA]; simp [p1U_zero])
  have hb : ∀ k : Fin 3, ∀ y : pathAlgebra R (P1V withPin),
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (ab R k * y)) .r1q i = 0 := fun k y ↦
    (congrArg (fun M ↦ TwistEnd.val (p1SuccDataU R withPin) M .r1q i)
      ((phi_mul φ (ab R k) y).trans (by rw [hφ.b k]))).trans
      (val_mul_row_zero (M := sToU R withPin (succB R k)) (N := φ.toAlgebraHom y) fun l ↦ by
        rw [sToU_val, sVal_succB]; simp [p1U_zero])
  have hc : ∀ k : Fin 4, ∀ y : pathAlgebra R (P1V withPin),
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (ac R k * y)) .r1q i = 0 := fun k y ↦
    (congrArg (fun M ↦ TwistEnd.val (p1SuccDataU R withPin) M .r1q i)
      ((phi_mul φ (ac R k) y).trans (by rw [hφ.c k]))).trans
      (val_mul_row_zero (M := sToU R withPin (succC R k)) (N := φ.toAlgebraHom y) fun l ↦ by
        rw [sToU_val, sVal_succC]; simp [p1U_zero])
  have hza : ∀ {x y : pathAlgebra R (P1V withPin)},
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom x) .r1q i = 0 →
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom y) .r1q i = 0 →
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (x + y)) .r1q i = 0 :=
    fun hx hy ↦ (congrArg (fun M ↦ TwistEnd.val (p1SuccDataU R withPin) M .r1q i)
      (phi_add φ _ _)).trans ((val_add_u _ _ _ _).trans
      ((congrArg₂ HAdd.hAdd hx hy).trans (add_zero 0)))
  have hzs : ∀ {x y : pathAlgebra R (P1V withPin)},
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom x) .r1q i = 0 →
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom y) .r1q i = 0 →
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (x - y)) .r1q i = 0 :=
    fun hx hy ↦ (congrArg (fun M ↦ TwistEnd.val (p1SuccDataU R withPin) M .r1q i)
      (phi_sub φ _ _)).trans ((val_sub_u _ _ _ _).trans
      ((congrArg₂ HSub.hSub hx hy).trans (sub_zero 0)))
  have hma : ∀ (k : Fin 3) (y z : pathAlgebra R (P1V withPin)),
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (aa R k * y * z)) .r1q i = 0 :=
    fun k y z ↦ (congrArg (fun x : pathAlgebra R (P1V withPin) ↦
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom x) .r1q i)
      (mul_assoc (aa R k) y z)).trans (ha k (y * z))
  have hmb : ∀ (k : Fin 3) (y z : pathAlgebra R (P1V withPin)),
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (ab R k * y * z)) .r1q i = 0 :=
    fun k y z ↦ (congrArg (fun x : pathAlgebra R (P1V withPin) ↦
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom x) .r1q i)
      (mul_assoc (ab R k) y z)).trans (hb k (y * z))
  have hmc : ∀ (k : Fin 4) (y z : pathAlgebra R (P1V withPin)),
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (ac R k * y * z)) .r1q i = 0 :=
    fun k y z ↦ (congrArg (fun x : pathAlgebra R (P1V withPin) ↦
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom x) .r1q i)
      (mul_assoc (ac R k) y z)).trans (hc k (y * z))
  unfold tri2_1Corr2
  exact hzs (hzs (hzs (hza (hza (hza (hma 0 _ _) (hma 1 _ _)) (hmb 0 _ _))
    (hmb 1 _ _)) (hmc 0 _ _)) (hmc 1 _ _)) (hmc 2 _ _)

private inductive Tri21Top : Type
  | a (k : Fin 2)
  | b (k : Fin 2)
  | c (k : Fin 3)
  deriving DecidableEq

private instance : Fintype Tri21Top :=
  Fintype.ofList [.a 0, .a 1, .b 0, .b 1, .c 0, .c 1, .c 2] fun x ↦ by
    cases x with
    | a k | b k => fin_cases k <;> decide
    | c k => fin_cases k <;> decide

private inductive Tri21Bot : Type
  | a0
  | a (k : Fin 3)
  | b0
  | b (k : Fin 3)
  | c0
  | c (k : Fin 4)
  deriving DecidableEq

private instance : Fintype Tri21Bot :=
  Fintype.ofList [.a0, .a 0, .a 1, .a 2, .b0, .b 0, .b 1, .b 2, .c0, .c 0, .c 1, .c 2, .c 3]
    fun x ↦ by
      cases x with
      | a0 | b0 | c0 => decide
      | a k | b k => fin_cases k <;> decide
      | c k => fin_cases k <;> decide

private def tri21BotL : Tri21Bot → Fin 17 × SuccIdx
  | .a0 => (1, .r1a 0)
  | .a k => (2, .r1a k)
  | .b0 => (1, .r1b 0)
  | .b k => (2, .r1b k)
  | .c0 => (1, .r1c 0)
  | .c k => (2, .r1c k)

private def tri21BotR : Tri21Bot → Fin 17 × SuccIdx
  | .a0 => (3, .e)
  | .a k => (⟨4 + k.1, by omega⟩, .e)
  | .b0 => (7, .e)
  | .b k => (⟨8 + k.1, by omega⟩, .e)
  | .c0 => (11, .e)
  | .c k => (⟨12 + k.1, by omega⟩, .e)

private lemma tri21_v_botL (R : Type) [CommRing R] (withPin : Bool) (x : Tri21Bot) :
    (tri21BotL x).2.vert = tV (p1TestTri2_1 R withPin) (tri21BotL x).1 := by
  rw [tri21_v_eq]; cases x <;> rfl

private lemma tri21_v_botR (R : Type) [CommRing R] (withPin : Bool) (x : Tri21Bot) :
    (tri21BotR x).2.vert = tV (p1TestTri2_1 R withPin) (tri21BotR x).1 := by
  rw [tri21_v_eq]
  cases x with
  | a0 | b0 | c0 => rfl
  | a k => change (4 : Fin 8) = if 4 + k.1 = 0 then 2 else if 4 + k.1 = 1 ∨ 4 + k.1 = 2 then 3 else if 4 + k.1 = 16 then 7 else 4; split_ifs <;> first | rfl | omega
  | b k => change (4 : Fin 8) = if 8 + k.1 = 0 then 2 else if 8 + k.1 = 1 ∨ 8 + k.1 = 2 then 3 else if 8 + k.1 = 16 then 7 else 4; split_ifs <;> first | rfl | omega
  | c k => change (4 : Fin 8) = if 12 + k.1 = 0 then 2 else if 12 + k.1 = 1 ∨ 12 + k.1 = 2 then 3 else if 12 + k.1 = 16 then 7 else 4; split_ifs <;> first | rfl | omega

private lemma tri21_q_acyclic (R : Type) [CommRing R] (withPin : Bool)
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (hv : P1DiagVertexMap R withPin φ)
    (hφ : SuccBasicAgree R withPin φ)
    (hp1 : ∀ j i : { p : Fin 17 × SuccIdx //
        p.2.vert = tV (p1TestTri2_1 R withPin) p.1 },
      isQIdx i.1.2 = false → ¬ isQIdx j.1.2 = false →
        (p1InduceSub R withPin φ hv (p1TestTri2_1 R withPin)).δ j i = 0) :
    IsAcyclic (quotBy (p1InduceSub R withPin φ hv (p1TestTri2_1 R withPin))
      (fun x ↦ isQIdx x.1.2 = false) hp1) := by
  let t := p1TestTri2_1 R withPin
  let toQ : Fin 3 ⊕ Fin 3 →
      { x : { p : Fin 17 × SuccIdx // p.2.vert = tV (p1TestTri2_1 R withPin) p.1 } // ¬ isQIdx x.1.2 = false }
    | .inl 0 => ⟨⟨((0 : Fin 17), .r0q), rfl⟩, by simp [isQIdx]⟩
    | .inl 1 => ⟨⟨((1 : Fin 17), .r1q), rfl⟩, by simp [isQIdx]⟩
    | .inl 2 => ⟨⟨((2 : Fin 17), .r1q), rfl⟩, by simp [isQIdx]⟩
    | .inr 0 => ⟨⟨((16 : Fin 17), .q1r), rfl⟩, by simp [isQIdx]⟩
    | .inr 1 => ⟨⟨((16 : Fin 17), .q1x), rfl⟩, by simp [isQIdx]⟩
    | .inr 2 => ⟨⟨((16 : Fin 17), .q1y), rfl⟩, by simp [isQIdx]⟩
  let e : Fin 3 ⊕ Fin 3 ≃
      { x : { p : Fin 17 × SuccIdx // p.2.vert = tV (p1TestTri2_1 R withPin) p.1 } // ¬ isQIdx x.1.2 = false } :=
    { toFun := toQ
      invFun := fun ⟨⟨(a, s), _⟩, _⟩ ↦
        match s with
        | .r0q => .inl 0
        | .r1q => if a.1 = 1 then .inl 1 else .inl 2
        | .q1r => .inr 0
        | .q1x => .inr 1
        | .q1y => .inr 2
        | _ => .inl 0
      left_inv := fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl
      right_inv := fun ⟨⟨(a, s), hs⟩, hq⟩ ↦ by
        have hsv := hs; rw [tri21_v_eq] at hsv
        cases s with
        | r0q =>
          have ha : a.1 = 0 := by
            by_contra h; simp only [SuccIdx.vert, h, ↓reduceIte] at hsv; split_ifs at hsv <;> omega
          ext <;> simp [toQ, ha]
        | r1q =>
          have ha : a.1 = 1 ∨ a.1 = 2 := by
            simp only [SuccIdx.vert] at hsv; split_ifs at hsv <;> first | assumption | omega
          rcases ha with h1 | h2
          · ext <;> simp [toQ, h1]
          · ext <;> simp [toQ, h2]
        | q1r | q1x | q1y =>
          have ha : a.1 = 16 := by
            simp only [SuccIdx.vert] at hsv; split_ifs at hsv <;> first | assumption | omega
          ext <;> simp [toQ, ha]
        | _ => exact absurd rfl hq }
  refine isAcyclic_of_reindex e ?_
  refine isAcyclic_pairMatch _ ![1, -1, -1]
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> dsimp only [reindex, quotBy, e, toQ, Equiv.coe_fn_mk] <;>
        exact p1Ind_δ_gt_b rfl)
    (fun i j ↦ ?_)
  have hr2x : φ.toAlgebraHom (-(ar2 (withPin := withPin) R * xQ R)) =
      sToU R withPin (-sSingle R .r1q .q1x (eP1 R 7)) :=
    (phi_neg φ (ar2 (withPin := withPin) R * xQ R)).trans
      ((congrArg Neg.neg (phi_mul φ (ar2 (withPin := withPin) R) (xQ R))).trans (by
        rw [hφ.rel2, hφ.xQ, sToU_mul, map_neg]
        congr 1; exact congrArg (sToU R withPin) (by
          unfold succRel2; exact sSingle_q0_mul_succXQ R (hs_eP1 R 7))))
  have hr2y : φ.toAlgebraHom (-(ar2 (withPin := withPin) R * yQ R)) =
      sToU R withPin (-sSingle R .r1q .q1y (eP1 R 7)) :=
    (phi_neg φ (ar2 (withPin := withPin) R * yQ R)).trans
      ((congrArg Neg.neg (phi_mul φ (ar2 (withPin := withPin) R) (yQ R))).trans (by
        rw [hφ.rel2, hφ.yQ, sToU_mul, map_neg]
        congr 1; exact congrArg (sToU R withPin) (by
          unfold succRel2; exact sSingle_q0_mul_succYQ R (hs_eP1 R 7))))
  have hrow2 : ∀ k : SuccIdx,
      TwistEnd.val (p1SuccDataU R withPin)
        (φ.toAlgebraHom (-(ar2 (withPin := withPin) R * yQ R) + tri2_1Corr2 R)) .r1q k =
        -p1U R (sVal R (sSingle R .r1q .q1y (eP1 R 7)) .r1q k) := fun k ↦
    (congrArg (fun M ↦ TwistEnd.val (p1SuccDataU R withPin) M .r1q k)
      (phi_add φ (-(ar2 (withPin := withPin) R * yQ R)) (tri2_1Corr2 R))).trans
      ((val_add_u _ _ _ _).trans
        ((congrArg₂ HAdd.hAdd
          (congrArg (fun M ↦ TwistEnd.val (p1SuccDataU R withPin) M .r1q k) hr2y)
          (val_phi_tri21Corr2_r1q hφ k)).trans (by rw [add_zero, sToU_val, sVal_neg, p1U_neg])))
  fin_cases i <;> fin_cases j <;> dsimp only [reindex, quotBy, e, toQ, Equiv.coe_fn_mk]
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (-pA R .rel2S rfl)) .r0q .q1r = (1 : ℤ) • p1U R (eP1 R 6)
    rw [phi_neg, hφ.rel2S, val_neg_u, sToU_val, sVal_succRel2S]; simp [p1U_neg]
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (-pA R .rel2S rfl)) .r0q .q1x = 0
    rw [phi_neg, hφ.rel2S, val_neg_u, sToU_val, sVal_succRel2S]; simp [p1U_zero]
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (-pA R .rel2S rfl)) .r0q .q1y = 0
    rw [phi_neg, hφ.rel2S, val_neg_u, sToU_val, sVal_succRel2S]; simp [p1U_zero]
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (-(ar2 R * xQ R))) .r1q .q1r = 0
    rw [hr2x, sToU_val, sVal_neg, val_sSingle]; simp [p1U_zero]
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (-(ar2 R * xQ R))) .r1q .q1x = (-1 : ℤ) • p1U R (eP1 R 7)
    rw [hr2x, sToU_val, sVal_neg, sVal_sSingle_eP1 .r1q .q1x .r1q .q1x 7]; simp [p1U_neg]
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    change TwistEnd.val _ (φ.toAlgebraHom (-(ar2 R * xQ R))) .r1q .q1y = 0
    rw [hr2x, sToU_val, sVal_neg, val_sSingle]; simp [p1U_zero]
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    exact (hrow2 .q1r).trans (by rw [val_sSingle]; simp [p1U_zero])
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    exact (hrow2 .q1x).trans (by rw [val_sSingle]; simp [p1U_zero])
  · refine (p1Ind_δ_ne_b rfl).trans ?_
    refine (hrow2 .q1y).trans ?_
    rw [sVal_sSingle_eP1 .r1q .q1y .r1q .q1y 7]
    simp only [and_self, ↓reduceIte]
    exact (neg_one_smul_u (p1U R (eP1 R 7))).symm

private lemma phi_tri21_bot {R : Type} [CommRing R] {withPin : Bool}
    {φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))}
    (hφ : SuccBasicAgree R withPin φ) (x y : Tri21Bot) :
    TwistEnd.val (p1SuccDataU R withPin)
      (φ.toAlgebraHom (tDel (p1TestTri2_1 R withPin) (tri21BotL x).1 (tri21BotR y).1))
      (tri21BotL x).2 (tri21BotR y).2 =
      if x = y then p1U R (eP1 R 4) else 0 := by
  have hIn1 : ∀ (m : ℕ) (_hm1 : 3 ≤ m) (hm2 : m ≤ 15) (j : SuccIdx),
      TwistEnd.val (p1SuccDataU R withPin)
        (φ.toAlgebraHom (tDel (p1TestTri2_1 R withPin) (1 : Fin 17) (⟨m, by omega⟩ : Fin 17))) j .e =
        if (m = 3 ∧ j = .r1a 0) ∨ (m = 4 ∧ j = .r1a 1) ∨ (m = 5 ∧ j = .r1a 2) ∨
           (m = 7 ∧ j = .r1b 0) ∨ (m = 8 ∧ j = .r1b 1) ∨ (m = 9 ∧ j = .r1b 2) ∨
           (m = 11 ∧ j = .r1c 0) ∨ (m = 12 ∧ j = .r1c 1) ∨ (m = 13 ∧ j = .r1c 2) ∨
           (m = 14 ∧ j = .r1c 3)
        then p1U R (eP1 R 4) else 0 := by
    intro m hm1 hm2 j
    match m with
    | 3 =>
      change TwistEnd.val _ (φ.toAlgebraHom (aa R 0)) j .e = _
      rw [hφ.a 0, sToU_val, sVal_succA]; split_ifs <;> simp_all [p1U_zero]
    | 4 =>
      change TwistEnd.val _ (φ.toAlgebraHom (aa R 1)) j .e = _
      rw [hφ.a 1, sToU_val, sVal_succA]; split_ifs <;> simp_all [p1U_zero]
    | 5 =>
      change TwistEnd.val _ (φ.toAlgebraHom (aa R 2)) j .e = _
      rw [hφ.a 2, sToU_val, sVal_succA]; split_ifs <;> simp_all [p1U_zero]
    | 7 =>
      change TwistEnd.val _ (φ.toAlgebraHom (ab R 0)) j .e = _
      rw [hφ.b 0, sToU_val, sVal_succB]; split_ifs <;> simp_all [p1U_zero]
    | 8 =>
      change TwistEnd.val _ (φ.toAlgebraHom (ab R 1)) j .e = _
      rw [hφ.b 1, sToU_val, sVal_succB]; split_ifs <;> simp_all [p1U_zero]
    | 9 =>
      change TwistEnd.val _ (φ.toAlgebraHom (ab R 2)) j .e = _
      rw [hφ.b 2, sToU_val, sVal_succB]; split_ifs <;> simp_all [p1U_zero]
    | 11 =>
      change TwistEnd.val _ (φ.toAlgebraHom (ac R 0)) j .e = _
      rw [hφ.c 0, sToU_val, sVal_succC]; split_ifs <;> simp_all [p1U_zero]
    | 12 =>
      change TwistEnd.val _ (φ.toAlgebraHom (ac R 1)) j .e = _
      rw [hφ.c 1, sToU_val, sVal_succC]; split_ifs <;> simp_all [p1U_zero]
    | 13 =>
      change TwistEnd.val _ (φ.toAlgebraHom (ac R 2)) j .e = _
      rw [hφ.c 2, sToU_val, sVal_succC]; split_ifs <;> simp_all [p1U_zero]
    | 14 =>
      change TwistEnd.val _ (φ.toAlgebraHom (ac R 3)) j .e = _
      rw [hφ.c 3, sToU_val, sVal_succC]; split_ifs <;> simp_all [p1U_zero]
    | 6 | 10 | 15 => exact (val_phi_zero φ j .e).trans (by simp)
  have hIn2 : ∀ (m : ℕ) (_hm1 : 3 ≤ m) (hm2 : m ≤ 15) (j : SuccIdx),
      TwistEnd.val (p1SuccDataU R withPin)
        (φ.toAlgebraHom (tDel (p1TestTri2_1 R withPin) (2 : Fin 17) (⟨m, by omega⟩ : Fin 17))) j .e =
        if (m = 4 ∧ j = .r1a 0) ∨ (m = 5 ∧ j = .r1a 1) ∨ (m = 6 ∧ j = .r1a 2) ∨
           (m = 8 ∧ j = .r1b 0) ∨ (m = 9 ∧ j = .r1b 1) ∨ (m = 10 ∧ j = .r1b 2) ∨
           (m = 12 ∧ j = .r1c 0) ∨ (m = 13 ∧ j = .r1c 1) ∨ (m = 14 ∧ j = .r1c 2) ∨
           (m = 15 ∧ j = .r1c 3)
        then p1U R (eP1 R 4) else 0 := by
    intro m hm1 hm2 j
    match m with
    | 4 =>
      change TwistEnd.val _ (φ.toAlgebraHom (aa R 0)) j .e = _
      rw [hφ.a 0, sToU_val, sVal_succA]; split_ifs <;> simp_all [p1U_zero]
    | 5 =>
      change TwistEnd.val _ (φ.toAlgebraHom (aa R 1)) j .e = _
      rw [hφ.a 1, sToU_val, sVal_succA]; split_ifs <;> simp_all [p1U_zero]
    | 6 =>
      change TwistEnd.val _ (φ.toAlgebraHom (aa R 2)) j .e = _
      rw [hφ.a 2, sToU_val, sVal_succA]; split_ifs <;> simp_all [p1U_zero]
    | 8 =>
      change TwistEnd.val _ (φ.toAlgebraHom (ab R 0)) j .e = _
      rw [hφ.b 0, sToU_val, sVal_succB]; split_ifs <;> simp_all [p1U_zero]
    | 9 =>
      change TwistEnd.val _ (φ.toAlgebraHom (ab R 1)) j .e = _
      rw [hφ.b 1, sToU_val, sVal_succB]; split_ifs <;> simp_all [p1U_zero]
    | 10 =>
      change TwistEnd.val _ (φ.toAlgebraHom (ab R 2)) j .e = _
      rw [hφ.b 2, sToU_val, sVal_succB]; split_ifs <;> simp_all [p1U_zero]
    | 12 =>
      change TwistEnd.val _ (φ.toAlgebraHom (ac R 0)) j .e = _
      rw [hφ.c 0, sToU_val, sVal_succC]; split_ifs <;> simp_all [p1U_zero]
    | 13 =>
      change TwistEnd.val _ (φ.toAlgebraHom (ac R 1)) j .e = _
      rw [hφ.c 1, sToU_val, sVal_succC]; split_ifs <;> simp_all [p1U_zero]
    | 14 =>
      change TwistEnd.val _ (φ.toAlgebraHom (ac R 2)) j .e = _
      rw [hφ.c 2, sToU_val, sVal_succC]; split_ifs <;> simp_all [p1U_zero]
    | 15 =>
      change TwistEnd.val _ (φ.toAlgebraHom (ac R 3)) j .e = _
      rw [hφ.c 3, sToU_val, sVal_succC]; split_ifs <;> simp_all [p1U_zero]
    | 3 | 7 | 11 => exact (val_phi_zero φ j .e).trans (by simp)
  cases x with
  | a0 | b0 | c0 =>
    dsimp only [tri21BotL]
    cases y with
    | a0 => exact (hIn1 3 (by decide) (by decide) _).trans (by simp)
    | b0 => exact (hIn1 7 (by decide) (by decide) _).trans (by simp)
    | c0 => exact (hIn1 11 (by decide) (by decide) _).trans (by simp)
    | a k => exact (hIn1 (4 + k.1) (by omega) (by have := k.2; omega) _).trans (by fin_cases k <;> simp)
    | b k => exact (hIn1 (8 + k.1) (by omega) (by have := k.2; omega) _).trans (by fin_cases k <;> simp)
    | c k => exact (hIn1 (12 + k.1) (by omega) (by have := k.2; omega) _).trans (by fin_cases k <;> simp)
  | a j =>
    dsimp only [tri21BotL]
    cases y with
    | a0 => exact (hIn2 3 (by decide) (by decide) _).trans (by simp)
    | b0 => exact (hIn2 7 (by decide) (by decide) _).trans (by simp)
    | c0 => exact (hIn2 11 (by decide) (by decide) _).trans (by simp)
    | a k =>
      refine (hIn2 (4 + k.1) (by omega) (by have := k.2; omega) _).trans ?_
      simp only [reduceCtorEq, false_and, and_false, or_false, false_or, SuccIdx.r1a.injEq,
        Tri21Bot.a.injEq, Fin.ext_iff]
      congr 1; exact propext (by omega)
    | b k =>
      refine (hIn2 (8 + k.1) (by omega) (by have := k.2; omega) _).trans ?_
      simp only [reduceCtorEq, false_and, and_false, or_false, false_or, SuccIdx.r1a.injEq]
      fin_cases k <;> simp
    | c k =>
      refine (hIn2 (12 + k.1) (by omega) (by have := k.2; omega) _).trans ?_
      simp only [reduceCtorEq, false_and, and_false, or_false, false_or, SuccIdx.r1a.injEq]
      fin_cases k <;> simp
  | b j =>
    dsimp only [tri21BotL]
    cases y with
    | a0 => exact (hIn2 3 (by decide) (by decide) _).trans (by simp)
    | b0 => exact (hIn2 7 (by decide) (by decide) _).trans (by simp)
    | c0 => exact (hIn2 11 (by decide) (by decide) _).trans (by simp)
    | a k =>
      refine (hIn2 (4 + k.1) (by omega) (by have := k.2; omega) _).trans ?_
      simp only [reduceCtorEq, false_and, and_false, or_false, false_or, SuccIdx.r1b.injEq]
      fin_cases k <;> simp
    | b k =>
      refine (hIn2 (8 + k.1) (by omega) (by have := k.2; omega) _).trans ?_
      simp only [reduceCtorEq, false_and, and_false, or_false, false_or, SuccIdx.r1b.injEq,
        Tri21Bot.b.injEq, Fin.ext_iff]
      congr 1; exact propext (by omega)
    | c k =>
      refine (hIn2 (12 + k.1) (by omega) (by have := k.2; omega) _).trans ?_
      simp only [reduceCtorEq, false_and, and_false, or_false, false_or, SuccIdx.r1b.injEq]
      fin_cases k <;> simp
  | c j =>
    dsimp only [tri21BotL]
    cases y with
    | a0 => exact (hIn2 3 (by decide) (by decide) _).trans (by simp)
    | b0 => exact (hIn2 7 (by decide) (by decide) _).trans (by simp)
    | c0 => exact (hIn2 11 (by decide) (by decide) _).trans (by simp)
    | a k =>
      refine (hIn2 (4 + k.1) (by omega) (by have := k.2; omega) _).trans ?_
      simp only [reduceCtorEq, false_and, and_false, or_false, false_or, SuccIdx.r1c.injEq]
      fin_cases k <;> simp
    | b k =>
      refine (hIn2 (8 + k.1) (by omega) (by have := k.2; omega) _).trans ?_
      simp only [reduceCtorEq, false_and, and_false, or_false, false_or, SuccIdx.r1c.injEq]
      fin_cases k <;> simp
    | c k =>
      refine (hIn2 (12 + k.1) (by omega) (by have := k.2; omega) _).trans ?_
      simp only [reduceCtorEq, false_and, and_false, or_false, false_or, SuccIdx.r1c.injEq,
        Tri21Bot.c.injEq, Fin.ext_iff]
      congr 1; exact propext (by omega)

/-- Test 8 (`tri2_1`): two `isAcyclic_of_split` steps yield three exact `isAcyclic_pairMatch`
blocks: the 6-term `Q`-quotient (3 pairs), the 14-term upper `R'₀ → R'₁` subcomplex (7 pairs),
and the 26-term lower `R'₁ → E¹³` quotient (13 pairs). -/
theorem succTestTri2_1_acyclic (R : Type) [CommRing R] (withPin : Bool)
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (hv : P1DiagVertexMap R withPin φ)
    (hφ : SuccBasicAgree R withPin φ) :
    IsAcyclic (p1InduceSub R withPin φ hv (p1TestTri2_1 R withPin)) := by
  let t := p1TestTri2_1 R withPin
  let T := p1InduceSub R withPin φ hv t
  have hp1 : ∀ j i : { p : Fin 17 × SuccIdx // p.2.vert = tV (p1TestTri2_1 R withPin) p.1 },
      isQIdx i.1.2 = false → ¬ isQIdx j.1.2 = false → T.δ j i = 0 := by
    rintro ⟨⟨a, s⟩, hsa⟩ ⟨⟨b, u⟩, hub⟩ hu hs
    have hneq : u ≠ .r1q := by intro h; subst h; simp [isQIdx] at hu
    have hsv := hsa; rw [tri21_v_eq] at hsv
    have huv := hub; rw [tri21_v_eq] at huv
    by_cases hgt : b.1 < a.1
    · exact p1Ind_δ_gt (hv := hv) (t := t) hgt
    by_cases heq : a = b
    · subst heq; refine p1Ind_δ_eq_zero rfl ?_
      cases s <;> simp [isQIdx] at hs
      · cases u <;> rfl
      · cases u <;> rfl
      all_goals
        exfalso
        have ha16 : a.1 = 16 := by
          simp only [SuccIdx.vert] at hsv; split_ifs at hsv <;> first | assumption | omega
        simp only [ha16, ↓reduceIte, Nat.reduceEqDiff, or_self] at huv
        cases u <;> simp [SuccIdx.vert, isQIdx] at huv hu
    refine (p1Ind_δ_ne heq).trans ?_
    cases s with
    | r0q =>
      have ha0 : a.1 = 0 := by
        by_contra h; simp only [SuccIdx.vert, h, ↓reduceIte] at hsv; split_ifs at hsv <;> omega
      by_cases hb1 : b.1 = 1
      · have hdel : tDel t a b = yR R := by
          change tri2_1Del R a b = yR R; unfold tri2_1Del; simp [ha0, hb1]
        refine (congrArg (fun M ↦ TwistEnd.val _ M .r0q u) (congrArg φ.toAlgebraHom hdel)).trans ?_
        rw [hφ.yR, sToU_val, sVal_succYR_r0q u hneq, p1U_zero]
      by_cases hb2 : b.1 = 2
      · have hdel : tDel t a b = -xR R := by
          change tri2_1Del R a b = -xR R; unfold tri2_1Del; simp [ha0, hb2]
        refine (congrArg (fun M ↦ TwistEnd.val _ M .r0q u)
          ((congrArg φ.toAlgebraHom hdel).trans (phi_neg φ (xR R)))).trans ?_
        rw [hφ.xR, val_neg_u, sToU_val, sVal_succXR_r0q u hneq, p1U_zero, neg_zero]
      by_cases hb16 : b.1 = 16
      · exfalso; simp only [hb16, ↓reduceIte, Nat.reduceEqDiff, or_self] at huv
        cases u <;> simp only [SuccIdx.vert, isQIdx] at huv hu <;> first | contradiction | omega
      have hbm : 3 ≤ b.1 ∧ b.1 ≤ 15 := by
        have : b.1 ≠ 0 := by intro h; exact heq (Fin.ext (ha0.trans h.symm))
        have := b.2; omega
      have hdel : tDel t a b = tri2_1In0 R b.1 := by
        change tri2_1Del R a b = tri2_1In0 R b.1
        unfold tri2_1Del; simp [ha0, hb1, hb2, hb16, hbm]
      exact (congrArg (fun M ↦ TwistEnd.val _ M .r0q u)
        ((congrArg φ.toAlgebraHom hdel).trans (phi_tri21In0 hφ b.1)))
    | r1q =>
      have ha12 : a.1 = 1 ∨ a.1 = 2 := by
        simp only [SuccIdx.vert] at hsv; split_ifs at hsv <;> first | assumption | omega
      by_cases hb2 : b.1 = 2
      · have hdel : tDel t a b = 0 := by
          change tri2_1Del R a b = 0
          unfold tri2_1Del; rcases ha12 with h1 | h2
          · simp [h1, hb2]
          · simp [h2, hb2]
        exact (congrArg (fun M ↦ TwistEnd.val _ M .r1q u)
          ((congrArg φ.toAlgebraHom hdel).trans (phi_zero φ)))
      by_cases hb16 : b.1 = 16
      · exfalso; simp only [hb16, ↓reduceIte, Nat.reduceEqDiff, or_self] at huv
        cases u <;> simp only [SuccIdx.vert, isQIdx] at huv hu <;> first | contradiction | omega
      have hbm : 3 ≤ b.1 ∧ b.1 ≤ 15 := by
        have := b.2
        have hne : a.1 ≠ b.1 := fun h ↦ heq (Fin.ext h)
        rcases ha12 with h1 | h2 <;> omega
      rcases ha12 with h1 | h2
      · have hdel : tDel t a b = tri2_1In1 R b.1 := by
          change tri2_1Del R a b = tri2_1In1 R b.1
          unfold tri2_1Del; simp [h1, hb16, hbm]
        rw [hdel]; exact val_phi_tri21In1_r1q hφ b.1 u
      · have hdel : tDel t a b = tri2_1In2 R b.1 := by
          change tri2_1Del R a b = tri2_1In2 R b.1
          unfold tri2_1Del; simp [h2, hb16, hbm]
        rw [hdel]; exact val_phi_tri21In2_r1q hφ b.1 u
    | q1r | q1x | q1y =>
      exfalso
      have ha16 : a.1 = 16 := by
        simp only [SuccIdx.vert] at hsv; split_ifs at hsv <;> first | assumption | omega
      have : b.1 ≠ 16 := fun h ↦ heq (Fin.ext (ha16.trans h.symm))
      have := b.2; omega
    | _ => exact absurd rfl hs
  refine isAcyclic_of_split T (fun x ↦ isQIdx x.1.2 = false) hp1 ?_
    (tri21_q_acyclic R withPin φ hv hφ hp1)
  let S := subBy T (fun x ↦ isQIdx x.1.2 = false) hp1
  have hp2 : ∀ j i : { x : { p : Fin 17 × SuccIdx // p.2.vert = tV (p1TestTri2_1 R withPin) p.1 } //
        isQIdx x.1.2 = false },
      isTri21Upper i.1.1 = true → ¬ isTri21Upper j.1.1 = true → S.δ j i = 0 := by
    rintro ⟨⟨⟨a, s⟩, hsa⟩, hs⟩ ⟨⟨⟨b, u⟩, hub⟩, hu⟩ hi hj
    have ha0 : a.1 ≠ 0 := by
      intro h0
      have hsv := hsa; rw [tri21_v_eq] at hsv; simp only [h0, ↓reduceIte] at hsv
      exact hj (by cases s <;> simp only [isTri21Upper, SuccIdx.vert, h0] at hsv ⊢ <;>
        first | rfl | omega)
    by_cases hgt : b.1 < a.1
    · exact p1Ind_δ_gt (hv := hv) (t := t) hgt
    have hb1 : b.1 = 1 := by
      have hble : b.1 ≤ 1 := by cases u <;> simp [isTri21Upper] at hi <;> omega
      omega
    have ha1 : a.1 = 1 := by omega
    have hab : a = b := Fin.ext (ha1.trans hb1.symm)
    subst hab; refine p1Ind_δ_eq_zero (hv := hv) (t := t) rfl ?_
    have hsv := hsa; rw [tri21_v_eq] at hsv; simp only [ha1, true_or, ↓reduceIte] at hsv
    have huv := hub; rw [tri21_v_eq] at huv; simp only [ha1, true_or, ↓reduceIte] at huv
    cases s <;> cases u <;> simp only [SuccIdx.vert, isQIdx] at hsv huv hs hu <;>
      first | rfl | contradiction | omega
  refine isAcyclic_of_split S (fun x ↦ isTri21Upper x.1.1 = true) hp2 ?_ ?_
  · -- Upper subcomplex (14 = 7 + 7): `(0, r0a/b/c)` paired with `(1, r1a/b/c.succ)` via `succYR`.
    let toTop : Tri21Top ⊕ Tri21Top →
        { x : { x : { p : Fin 17 × SuccIdx // p.2.vert = tV (p1TestTri2_1 R withPin) p.1 } // isQIdx x.1.2 = false } //
          isTri21Upper x.1.1 = true }
      | .inl (.a k) => ⟨⟨⟨(0, .r0a k), rfl⟩, rfl⟩, rfl⟩
      | .inl (.b k) => ⟨⟨⟨(0, .r0b k), rfl⟩, rfl⟩, rfl⟩
      | .inl (.c k) => ⟨⟨⟨(0, .r0c k), rfl⟩, rfl⟩, rfl⟩
      | .inr (.a k) => ⟨⟨⟨(1, .r1a k.succ), rfl⟩, rfl⟩, rfl⟩
      | .inr (.b k) => ⟨⟨⟨(1, .r1b k.succ), rfl⟩, rfl⟩, rfl⟩
      | .inr (.c k) => ⟨⟨⟨(1, .r1c k.succ), rfl⟩, rfl⟩, rfl⟩
    let eTop : Tri21Top ⊕ Tri21Top ≃
        { x : { x : { p : Fin 17 × SuccIdx // p.2.vert = tV (p1TestTri2_1 R withPin) p.1 } // isQIdx x.1.2 = false } //
          isTri21Upper x.1.1 = true } :=
      { toFun := toTop
        invFun := fun ⟨⟨⟨(a, s), hs⟩, hq⟩, hu⟩ ↦
          match s with
          | .r0a k => .inl (.a k)
          | .r0b k => .inl (.b k)
          | .r0c k => .inl (.c k)
          | .r1a k => .inr (.a ⟨k.1 - 1, by
              have : k.1 ≠ 0 := (by simpa [isTri21Upper] using hu : a.1 = 1 ∧ k.1 ≠ 0).2
              omega⟩)
          | .r1b k => .inr (.b ⟨k.1 - 1, by
              have : k.1 ≠ 0 := (by simpa [isTri21Upper] using hu : a.1 = 1 ∧ k.1 ≠ 0).2
              omega⟩)
          | .r1c k => .inr (.c ⟨k.1 - 1, by
              have : k.1 ≠ 0 := (by simpa [isTri21Upper] using hu : a.1 = 1 ∧ k.1 ≠ 0).2
              omega⟩)
          | _ => .inl (.a 0)
        left_inv
          | .inl (.a _) | .inl (.b _) | .inl (.c _) => rfl
          | .inr (.a k) => by fin_cases k <;> rfl
          | .inr (.b k) => by fin_cases k <;> rfl
          | .inr (.c k) => by fin_cases k <;> rfl
        right_inv := fun ⟨⟨⟨(a, s), hs⟩, hq⟩, hu⟩ ↦ by
          cases s with
          | r0a k | r0b k | r0c k =>
            have ha0 : a.1 = 0 := by simpa [isTri21Upper] using hu
            ext <;> simp [toTop, ha0]
          | r1a k | r1b k | r1c k =>
            have h1 : a.1 = 1 ∧ k.1 ≠ 0 := by simpa [isTri21Upper] using hu
            have hsucc : (⟨k.1 - 1, by omega⟩ : Fin _).succ = k := Fin.ext (by dsimp; omega)
            ext <;> simp [toTop, h1.1, hsucc]
          | _ =>
            exfalso; simp only [isTri21Upper, beq_iff_eq] at hu
            rw [tri21_v_eq] at hs; simp only [hu, ↓reduceIte] at hs
            simp [SuccIdx.vert, isQIdx] at hs hq }
    refine isAcyclic_of_reindex eTop ?_
    refine isAcyclic_pairMatch _ (fun _ ↦ 1)
      (fun x ↦ by cases x <;> rfl)
      (fun x ↦ by cases x <;> rfl)
      (fun x y ↦ by
        cases x <;> cases y <;> dsimp only [reindex, subBy, S, eTop, toTop, Equiv.coe_fn_mk] <;>
          exact p1Ind_δ_gt_b rfl)
      (fun x y ↦ ?_)
    have hyr : tDel t (0 : Fin 17) (1 : Fin 17) = yR R := rfl
    cases x <;> cases y <;>
      (dsimp only [reindex, subBy, S, eTop, toTop, Equiv.coe_fn_mk]
       refine (p1Ind_δ_ne_b rfl).trans ?_
       change TwistEnd.val _ (φ.toAlgebraHom (tDel t (0 : Fin 17) (1 : Fin 17))) _ _ = _
       rw [hyr, hφ.yR, sToU_val])
    · rename_i k₁ k₂
      change p1U R (sVal R (succYR R) (.r0a k₁) (.r1a k₂.succ)) = _
      rw [sVal_succYR_r0a]
      by_cases h : k₁ = k₂
      · subst h; simp only [↓reduceIte]; exact (one_smul ℤ (p1U R (eP1 R 4))).symm
      · simp only [SuccIdx.r1a.injEq, Fin.succ_inj, Ne.symm h, Tri21Top.a.injEq, h, ↓reduceIte, p1U_zero]
    · change p1U R (sVal R (succYR R) (.r0a _) (.r1b _)) = _
      rw [sVal_succYR_r0a]; simp [p1U_zero]
    · change p1U R (sVal R (succYR R) (.r0a _) (.r1c _)) = _
      rw [sVal_succYR_r0a]; simp [p1U_zero]
    · change p1U R (sVal R (succYR R) (.r0b _) (.r1a _)) = _
      rw [sVal_succYR_r0b (hi := by intro h; cases h)]; simp [p1U_zero]
    · rename_i k₁ k₂
      change p1U R (sVal R (succYR R) (.r0b k₁) (.r1b k₂.succ)) = _
      rw [sVal_succYR_r0b (hi := by intro h; cases h)]
      by_cases h : k₁ = k₂
      · subst h; simp only [↓reduceIte]; exact (one_smul ℤ (p1U R (eP1 R 4))).symm
      · simp only [SuccIdx.r1b.injEq, Fin.succ_inj, Ne.symm h, Tri21Top.b.injEq, h, ↓reduceIte, p1U_zero]
    · change p1U R (sVal R (succYR R) (.r0b _) (.r1c _)) = _
      rw [sVal_succYR_r0b (hi := by intro h; cases h)]; simp [p1U_zero]
    · change p1U R (sVal R (succYR R) (.r0c _) (.r1a _)) = _
      rw [sVal_succYR_r0c]; simp [p1U_zero]
    · change p1U R (sVal R (succYR R) (.r0c _) (.r1b _)) = _
      rw [sVal_succYR_r0c]; simp [p1U_zero]
    · rename_i k₁ k₂
      change p1U R (sVal R (succYR R) (.r0c k₁) (.r1c k₂.succ)) = _
      rw [sVal_succYR_r0c]
      by_cases h : k₁ = k₂
      · subst h; simp only [↓reduceIte]; exact (one_smul ℤ (p1U R (eP1 R 4))).symm
      · simp only [SuccIdx.r1c.injEq, Fin.succ_inj, Ne.symm h, Tri21Top.c.injEq, h, ↓reduceIte, p1U_zero]
  · -- Lower quotient (26 = 13 + 13): `{(1, r1x 0), (2, r1x k)}` paired with `{(3..15, e)}`.
    let eBot : Tri21Bot ⊕ Tri21Bot ≃
        { x : { x : { p : Fin 17 × SuccIdx // p.2.vert = tV (p1TestTri2_1 R withPin) p.1 } // isQIdx x.1.2 = false } //
          ¬ isTri21Upper x.1.1 = true } :=
      { toFun
          | .inl x => ⟨⟨⟨tri21BotL x, tri21_v_botL R withPin x⟩, by cases x <;> rfl⟩,
              by cases x <;> simp [tri21BotL, isTri21Upper]⟩
          | .inr x => ⟨⟨⟨tri21BotR x, tri21_v_botR R withPin x⟩, by cases x <;> rfl⟩,
              by cases x with
                 | a0 | b0 | c0 => simp [tri21BotR, isTri21Upper]
                 | a k | b k => simp [tri21BotR, isTri21Upper]
                 | c k => simp [tri21BotR, isTri21Upper]⟩
        invFun := fun ⟨⟨⟨(a, s), hs⟩, hq⟩, hu⟩ ↦
          match s with
          | .r1a k => if a.1 = 1 then .inl .a0 else .inl (.a k)
          | .r1b k => if a.1 = 1 then .inl .b0 else .inl (.b k)
          | .r1c k => if a.1 = 1 then .inl .c0 else .inl (.c k)
          | .e =>
            if a.1 = 3 then .inr .a0
            else if h1 : 4 ≤ a.1 ∧ a.1 ≤ 6 then .inr (.a ⟨a.1 - 4, by omega⟩)
            else if a.1 = 7 then .inr .b0
            else if h2 : 8 ≤ a.1 ∧ a.1 ≤ 10 then .inr (.b ⟨a.1 - 8, by omega⟩)
            else if a.1 = 11 then .inr .c0
            else if h3 : 12 ≤ a.1 ∧ a.1 ≤ 15 then .inr (.c ⟨a.1 - 12, by omega⟩)
            else .inl .a0
          | _ => .inl .a0
        left_inv
          | .inl .a0 | .inl .b0 | .inl .c0 | .inl (.a _) | .inl (.b _) | .inl (.c _) => rfl
          | .inr .a0 | .inr .b0 | .inr .c0 => rfl
          | .inr (.a k) => by fin_cases k <;> rfl
          | .inr (.b k) => by fin_cases k <;> rfl
          | .inr (.c k) => by fin_cases k <;> rfl
        right_inv := fun ⟨⟨⟨(a, s), hs⟩, hq⟩, hu⟩ ↦ by
          have hsv := hs; rw [tri21_v_eq] at hsv
          cases s with
          | r1a k | r1b k | r1c k =>
            have ha : a.1 = 1 ∨ a.1 = 2 := by
              simp only [SuccIdx.vert] at hsv; split_ifs at hsv <;> first | assumption | omega
            rcases ha with h1 | h2
            · have hk0 : k = 0 := Fin.ext (by simpa [isTri21Upper, h1] using hu)
              ext <;> simp [tri21BotL, h1, hk0]
            · ext <;> simp [tri21BotL, h2]
          | e =>
            simp only [SuccIdx.vert] at hsv
            have hm : 3 ≤ a.1 ∧ a.1 ≤ 15 := by
              have h0 : a.1 ≠ 0 := by intro h; simp [h] at hsv
              have h12 : ¬ (a.1 = 1 ∨ a.1 = 2) := by
                intro h; have ha0' : a ≠ 0 := Fin.ne_of_val_ne h0; simp [h, ha0'] at hsv
              have h16 : a.1 ≠ 16 := by intro h; simp [h] at hsv
              have := a.2; omega
            by_cases h3 : a.1 = 3
            · ext <;> simp [tri21BotR, h3]
            by_cases ha : 4 ≤ a.1 ∧ a.1 ≤ 6
            · ext <;> simp [tri21BotR, h3, ha]
            by_cases h7 : a.1 = 7
            · ext <;> simp [tri21BotR, h7]
            by_cases hb : 8 ≤ a.1 ∧ a.1 ≤ 10
            · ext <;> simp [tri21BotR, h3, ha, h7, hb]
            by_cases h11 : a.1 = 11
            · ext <;> simp [tri21BotR, h11]
            · have hc : 12 ≤ a.1 ∧ a.1 ≤ 15 := by omega
              ext <;> simp [tri21BotR, h3, ha, h7, hb, h11, hc]
          | _ =>
            exfalso
            have ha0 : a.1 ≠ 0 := by intro h; exact hu (by simp [isTri21Upper, h])
            simp only [SuccIdx.vert, isQIdx, ha0, ↓reduceIte] at hsv hq
            first | contradiction | (split_ifs at hsv <;> omega) }
    refine isAcyclic_of_reindex eBot ?_
    refine isAcyclic_pairMatch _ (fun _ ↦ 1) ?_ ?_ ?_ ?_
    · intro x
      have hl : (tri21BotL x).1.1 = 1 ∨ (tri21BotL x).1.1 = 2 := by cases x <;> simp [tri21BotL]
      have hld : (tri21BotL x).2.deg = 0 := by cases x <;> rfl
      have hr : 3 ≤ (tri21BotR x).1.1 ∧ (tri21BotR x).1.1 ≤ 15 := by
        cases x <;> simp [tri21BotR] <;> omega
      have hrd : (tri21BotR x).2.deg = 0 := by cases x <;> rfl
      change tDeg t (tri21BotL x).1 + (tri21BotL x).2.deg =
        tDeg t (tri21BotR x).1 + (tri21BotR x).2.deg + 1
      rw [hld, hrd]; dsimp only [tDeg, t, p1TestTri2_1, mkP1Test]
      split_ifs <;> omega
    · intro x
      have h1 : (tri21BotL x).2.base = 4 := by cases x <;> rfl
      have h2 : (tri21BotR x).2.base = 4 := by cases x <;> rfl
      change p1U R (eP1 R (tri21BotL x).2.base) = p1U R (eP1 R (tri21BotR x).2.base)
      rw [h1, h2]
    · intro x y
      dsimp only [reindex, quotBy, subBy, S, eBot, Equiv.coe_fn_mk]
      apply p1Ind_δ_gt
      change (tri21BotL y).1.1 < (tri21BotR x).1.1
      have hl : (tri21BotL y).1.1 ≤ 2 := by cases y <;> simp [tri21BotL]
      have hr : 3 ≤ (tri21BotR x).1.1 := by cases x <;> simp [tri21BotR] <;> omega
      omega
    · intro x y
      have hne : (tri21BotL x).1 ≠ (tri21BotR y).1 := by
        intro h; have hval := congrArg Fin.val h
        have hl : (tri21BotL x).1.1 ≤ 2 := by cases x <;> simp [tri21BotL]
        have hr : 3 ≤ (tri21BotR y).1.1 := by cases y <;> simp [tri21BotR] <;> omega
        omega
      dsimp only [reindex, quotBy, subBy, S, eBot, Equiv.coe_fn_mk]
      refine (p1Ind_δ_ne (t := t) hne).trans ?_
      change TwistEnd.val _ (φ.toAlgebraHom (tDel t (tri21BotL x).1 (tri21BotR y).1))
        (tri21BotL x).2 (tri21BotR y).2 = _
      rw [phi_tri21_bot hφ x y]
      have h1 : (tri21BotL x).2.base = 4 := by cases x <;> rfl
      change _ = if x = y then ((1 : ℤˣ) : ℤ) • p1U R (eP1 R (tri21BotL x).2.base) else 0
      rw [h1]; simp

end Tri21

end IntegralARC.ProjectiveLine
