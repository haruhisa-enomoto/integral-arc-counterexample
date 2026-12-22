/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredRel
public import IntegralARC.ProjectiveLine.SuccTri
public import IntegralARC.Kernel.DrinfeldTwisted

/-! # Acyclicity of induced predecessor Drinfeld tests over `vAlg R := p1LocV R true`

For any compatible `(D, H)` and `φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))`
preserving vertex idempotents (`P1PredDiagVertexMap`) and agreeing with the explicit `ν`-free
predecessor matrices (`PredBasicAgree`), proves `TwistCol.IsAcyclic` of `p1PredInduceSub` over
`vAlg R := p1LocV R true` for the basic tests:

1. `p1TestTInv` (`p1TestsU 0`),
2. `p1TestP0Zero` (`p1TestsU 1`),
3. `p1TestP1Inf` (`p1TestsU 2`),
4. `p1TestQ1Zero` (`p1TestsU 3`),
5. `p1TestQ0Inf` (`p1TestsU 4`).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

/-! ## Section 1: Shorthands and partial-agreement hypothesis -/

/-- `induceTestSub` specialized to `p1PredData R D` over `vAlg R := p1LocV R true`. -/
abbrev p1PredInduceSub (R : Type) [CommRing R] (D : PredData R)
    (φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D)))
    (hv : P1PredDiagVertexMap R D φ) (t : P1Test R true) :=
  @induceTestSub R _ 8 (p1DiagQuiver true) (p1QD R true) (vAlg R)
    PredIdx _ _ (p1PredData R D) PredIdx.vert φ hv t

/-- Every generating test `p1TestsV R true k` (`k : Fin 10 ⊕ Fin 2`) is acyclic over `vAlg R`. -/
private theorem predTestV_acyclic (R : Type) [CommRing R] (k : Fin 10 ⊕ Fin 2) :
    IsAcyclic (push (p1LocVHom R true)
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k))) :=
  @isAcyclic_of_drinTest R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)
    (p1TestsV R true) k

/-- Partial agreement of `φ : p1Alg R true → TwistEnd (p1PredData R D)` with the explicit `ν`-free
predecessor matrices on the arrows used by the basic Drinfeld tests. -/
structure PredBasicAgree (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)
    (φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))) : Prop where
  xP : φ.toAlgebraHom (xP (withPin := true) R) = predXP R D
  yP : φ.toAlgebraHom (yP (withPin := true) R) = predYP R D
  xR : φ.toAlgebraHom (xR (withPin := true) R) = predXR R D
  yR : φ.toAlgebraHom (yR (withPin := true) R) = predYR R D
  xQ : φ.toAlgebraHom (xQ (withPin := true) R) = predXQ R D
  yQ : φ.toAlgebraHom (yQ (withPin := true) R) = predYQ R D
  t : φ.toAlgebraHom (at_ (withPin := true) R) = predT R D
  h1 : φ.toAlgebraHom (ah1 (withPin := true) R) = predH1 R D H
  h0 : φ.toAlgebraHom (ah0 (withPin := true) R) = predH0 R D
  a : ∀ k : Fin 3, φ.toAlgebraHom (aa (withPin := true) R k) = predA R D k
  b : ∀ k : Fin 3, φ.toAlgebraHom (ab (withPin := true) R k) = predB R D k
  c : ∀ k : Fin 4, φ.toAlgebraHom (ac (withPin := true) R k) = predC R D k
  aR : ∀ k : Fin 4, φ.toAlgebraHom (aaR (withPin := true) R k) = 0
  bR : ∀ k : Fin 4, φ.toAlgebraHom (abR (withPin := true) R k) = 0
  cR : ∀ k : Fin 5, φ.toAlgebraHom (acR (withPin := true) R k) = 0
  q0 : ∀ k : Fin 3, φ.toAlgebraHom (aq0 (withPin := true) R k) = predQ0Mat R D k
  q1 : ∀ k : Fin 3, φ.toAlgebraHom (aq1 (withPin := true) R k) = predQ1Mat R D k
  v : ∀ k : Fin 4, φ.toAlgebraHom (aV (withPin := true) R k) = predVMat R D k
  z : ∀ k : Fin 4, φ.toAlgebraHom (aZ (withPin := true) R k) = predZMat R D k
  qR : ∀ w (k : Fin 2), φ.toAlgebraHom (pA (withPin := true) R (.qR w k) rfl) = 0
  vzR : ∀ w (k : Fin 3), φ.toAlgebraHom (pA (withPin := true) R (.vzR w k) rfl) = 0
  rel2 : φ.toAlgebraHom (ar2 (withPin := true) R) = predRel2 R D
  rel2S : φ.toAlgebraHom (pA (withPin := true) R .rel2S rfl) = 0

/-! ## Section 2: General `p1PredInduceSub` entry helpers -/

section Helpers

variable {R : Type} [CommRing R] {D : PredData R}

private lemma pVal_zero (j i : PredIdx) :
    TwistEnd.val (p1PredData R D) (0 : (TwistEnd.dga (p1PredData R D)).A) j i = 0 := rfl
private lemma pVal_neg' (M : (TwistEnd.dga (p1PredData R D)).A) (j i : PredIdx) :
    TwistEnd.val (p1PredData R D) (-M) j i = -TwistEnd.val (p1PredData R D) M j i := rfl

private lemma pφ_zero (φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))) :
    φ.toAlgebraHom (0 : pathAlgebra R (P1V true)) = 0 := map_zero φ.toAlgebraHom
private lemma pφ_add (φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D)))
    (x y : pathAlgebra R (P1V true)) :
    φ.toAlgebraHom (x + y) = φ.toAlgebraHom x + φ.toAlgebraHom y := map_add φ.toAlgebraHom x y
private lemma pφ_sub (φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D)))
    (x y : pathAlgebra R (P1V true)) :
    φ.toAlgebraHom (x - y) = φ.toAlgebraHom x - φ.toAlgebraHom y := map_sub φ.toAlgebraHom x y
private lemma pφ_neg (φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D)))
    (x : pathAlgebra R (P1V true)) :
    φ.toAlgebraHom (-x) = -φ.toAlgebraHom x := map_neg φ.toAlgebraHom x
private lemma pφ_mul (φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D)))
    (x y : pathAlgebra R (P1V true)) :
    φ.toAlgebraHom (x * y) = φ.toAlgebraHom x * φ.toAlgebraHom y := map_mul φ.toAlgebraHom x y

private abbrev ptSize (t : P1Test R true) : ℕ :=
  @DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) t
private abbrev ptV (t : P1Test R true) (i : Fin (ptSize t)) : Fin 8 :=
  @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) t i
private abbrev ptDeg (t : P1Test R true) (i : Fin (ptSize t)) : ℤ :=
  @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) t i
private abbrev ptDel (t : P1Test R true) (j i : Fin (ptSize t)) : pathAlgebra R (P1V true) :=
  @DrinfeldTest.δ R _ 8 (p1DiagQuiver true) (p1QD R true) t j i

private lemma isAcyclic_of_reindex' {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {T : Data (vAlg R) ι}
    (e : ι' ≃ ι) (h : IsAcyclic (reindex T e)) : IsAcyclic T :=
  isAcyclic_of_congr (fun i ↦ by simp [reindex]) (fun i ↦ by simp [reindex])
    (fun j i ↦ by simp [reindex]) (isAcyclic_reindex e.symm h)

private lemma pInd_δ_ne {φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : P1PredDiagVertexMap R D φ} {t : P1Test R true}
    {p q : { p : Fin (ptSize t) × PredIdx // p.2.vert = ptV t p.1 }}
    (hab : p.1.1 ≠ q.1.1) :
    (p1PredInduceSub R D φ hv t).δ p q =
      pVal R (D := D) (φ.toAlgebraHom (ptDel t p.1.1 q.1.1)) p.1.2 q.1.2 := by
  change (if p.1.1 = q.1.1 then _ else 0) + _ = _
  rw [ite_eq_right hab, zero_add]

private lemma pInd_δ_ne_b {φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : P1PredDiagVertexMap R D φ} {t : P1Test R true}
    {p q : { p : Fin (ptSize t) × PredIdx // p.2.vert = ptV t p.1 }}
    (hab : (p.1.1.1 == q.1.1.1) = false := by rfl) :
    (p1PredInduceSub R D φ hv t).δ p q =
      pVal R (D := D) (φ.toAlgebraHom (ptDel t p.1.1 q.1.1)) p.1.2 q.1.2 :=
  pInd_δ_ne (fun h ↦ by simp [congrArg Fin.val h] at hab)

private lemma pInd_δ_eq {φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : P1PredDiagVertexMap R D φ} {t : P1Test R true}
    {p q : { p : Fin (ptSize t) × PredIdx // p.2.vert = ptV t p.1 }}
    (hab : p.1.1 = q.1.1) :
    (p1PredInduceSub R D φ hv t).δ p q =
      ((ptDeg t p.1.1).negOnePow : ℤ) • p1PredDelta R D p.1.2 q.1.2 := by
  change (if p.1.1 = q.1.1 then _ else 0) + TwistEnd.val (p1PredData R D) (φ.toAlgebraHom (ptDel t p.1.1 q.1.1)) p.1.2 q.1.2 = _
  have htri : ptDel t p.1.1 q.1.1 = 0 :=
    @DrinfeldTest.δ_tri R _ 8 (p1DiagQuiver true) (p1QD R true) t p.1.1 q.1.1 (by rw [hab])
  rw [ite_eq_left hab, htri, pφ_zero, pVal_zero, add_zero]; rfl

private lemma pInd_δ_eq_zero {φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : P1PredDiagVertexMap R D φ} {t : P1Test R true}
    {p q : { p : Fin (ptSize t) × PredIdx // p.2.vert = ptV t p.1 }}
    (hab : p.1.1 = q.1.1) (h0 : p1PredDelta R D p.1.2 q.1.2 = 0) :
    (p1PredInduceSub R D φ hv t).δ p q = 0 := by
  rw [pInd_δ_eq hab, h0, smul_zero]

private lemma pInd_δ_gt_b {φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : P1PredDiagVertexMap R D φ} {t : P1Test R true}
    {p q : { p : Fin (ptSize t) × PredIdx // p.2.vert = ptV t p.1 }}
    (hba : Nat.blt q.1.1.1 p.1.1.1 = true := by rfl) :
    (p1PredInduceSub R D φ hv t).δ p q = 0 := by
  have hlt := Nat.blt_eq.mp hba
  have htri : ptDel t p.1.1 q.1.1 = 0 :=
    @DrinfeldTest.δ_tri R _ 8 (p1DiagQuiver true) (p1QD R true) t p.1.1 q.1.1 (by omega)
  rw [pInd_δ_ne (by intro h; omega), htri, pφ_zero]; rfl

private lemma pInd_δ_zero_b {φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : P1PredDiagVertexMap R D φ} {t : P1Test R true}
    {p q : { p : Fin (ptSize t) × PredIdx // p.2.vert = ptV t p.1 }}
    (hab : (p.1.1.1 == q.1.1.1) = false := by rfl)
    (h0 : ptDel t p.1.1 q.1.1 = 0 := by rfl) :
    (p1PredInduceSub R D φ hv t).δ p q = 0 := by
  rw [pInd_δ_ne_b hab, h0, pφ_zero]; rfl

private lemma p1V_zero' : p1V R (0 : pathAlgebra R (P1V true)) = 0 := p1V_zero R
private lemma np0''' : ((0 : ℤ).negOnePow : ℤ) = 1 := by decide
private lemma np1''' : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide

private lemma val_pSingle_eV (a b j i : PredIdx) (v : Fin 8)
    (ha : a.base = v := by rfl) (hb : b.base = v := by rfl) :
    pVal R (pSingle R (D := D) a b (eV R v)) j i = if j = a ∧ i = b then eV R v else 0 := by
  rw [val_pSingle, ha, hb, eV_idem, eV_idem]

end Helpers

/-! ## Section 3: Tests 0–4 (`TInv`, `P0Zero`, `P1Inf`, `Q1Zero`, `Q0Inf`) -/

section SmallTests

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)
  (φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D)))
  (hv : P1PredDiagVertexMap R D φ)

/-- Test 0 (`tInv`): `p1PredInduceSub` is directly isomorphic to `p1TestTInv`. -/
theorem predTestTInv_acyclic (hφ : PredBasicAgree R D H φ) :
    IsAcyclic (p1PredInduceSub R D φ hv (p1TestTInv R true)) := by
  let t := p1TestTInv R true
  have hv_eq : ∀ a : Fin 2, ptV t a = if a.1 = 0 then 4 else 5 := fun a ↦ by fin_cases a <;> rfl
  let e : Fin 2 ≃ { p : Fin 2 × PredIdx // p.2.vert = ptV t p.1 } :=
    { toFun := fun | 0 => ⟨(0, .e), rfl⟩ | 1 => ⟨(1, .h), rfl⟩
      invFun := fun ⟨(_, s), _⟩ ↦ match s with | .e => 0 | .h => 1 | _ => 0
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨(a, s), hs⟩ ↦ by
        rw [hv_eq] at hs; fin_cases a <;> cases s <;> first | rfl | (simp [PredIdx.vert] at hs) }
  refine isAcyclic_of_reindex' e ?_
  refine isAcyclic_of_congr
    (T₁ := push (p1LocVHom R true) (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true (.inl 0))))
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl) (fun j i ↦ ?_)
    (predTestV_acyclic R (.inl 0))
  fin_cases j <;> fin_cases i <;> symm <;> dsimp only [reindex, e, Equiv.coe_fn_mk]
  · exact (pInd_δ_eq_zero rfl rfl).trans p1V_zero'.symm
  · refine (pInd_δ_ne_b rfl).trans ?_
    change pVal R (φ.toAlgebraHom (at_ R)) .e .h = p1V R (at_ R)
    have ht : VSpec R 4 5 0 (p1V R (at_ R)) := VSpec.ofC0 (c0_t R)
    rw [hφ.t, predT, val_pSingle, show PredIdx.e.base = 4 from rfl, show PredIdx.h.base = 5 from rfl,
      ht.left, ht.right]; simp
  · exact (pInd_δ_gt_b rfl).trans p1V_zero'.symm
  · exact (pInd_δ_eq_zero rfl rfl).trans p1V_zero'.symm

private lemma coneP_v_eq' (f g h : pathAlgebra R (P1V true))
    (hf : Closed0 R 0 1 f) (hg : Closed0 R 1 4 g) (hh : HasSpec R 0 4 (-1) h)
    (hdh : dP1 R h = f * g) (a : Fin 3) :
    ptV (mkCone3 R 0 1 4 f g h hf hg hh hdh) a = if a.1 = 0 then 0 else if a.1 = 1 then 1 else 4 := by
  fin_cases a <;> rfl

private def equivPredConeP (f g h : pathAlgebra R (P1V true))
    (hf : Closed0 R 0 1 f) (hg : Closed0 R 1 4 g) (hh : HasSpec R 0 4 (-1) h)
    (hdh : dP1 R h = f * g) :
    Fin 5 ≃ { p : Fin 3 × PredIdx // p.2.vert = ptV (mkCone3 R 0 1 4 f g h hf hg hh hdh) p.1 } where
  toFun
    | 0 => ⟨(0, .p0), rfl⟩ | 1 => ⟨(1, .p1r), rfl⟩ | 2 => ⟨(1, .p1x), rfl⟩
    | 3 => ⟨(1, .p1y), rfl⟩ | 4 => ⟨(2, .e), rfl⟩
  invFun := fun ⟨(_, s), _⟩ ↦ match s with | .p0 => 0 | .p1r => 1 | .p1x => 2 | .p1y => 3 | .e => 4 | _ => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨(a, s), hs⟩ ↦ by
    rw [coneP_v_eq'] at hs; fin_cases a <;> cases s <;> first | rfl | (simp [PredIdx.vert] at hs)

private def drop03 : Fin 3 ≃ { i : Fin 5 // i ≠ 0 ∧ i ≠ 3 } where
  toFun | 0 => ⟨1, by decide, by decide⟩ | 1 => ⟨2, by decide, by decide⟩ | 2 => ⟨4, by decide, by decide⟩
  invFun | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨4, _⟩ => 2 | ⟨0, h⟩ => absurd rfl h.1 | ⟨3, h⟩ => absurd rfl h.2
  left_inv i := by fin_cases i <;> rfl
  right_inv | ⟨i, h1, h2⟩ => by fin_cases i <;> first | rfl | contradiction

private def drop02 : Fin 3 ≃ { i : Fin 5 // i ≠ 0 ∧ i ≠ 2 } where
  toFun | 0 => ⟨1, by decide, by decide⟩ | 1 => ⟨3, by decide, by decide⟩ | 2 => ⟨4, by decide, by decide⟩
  invFun | ⟨1, _⟩ => 0 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 2 | ⟨0, h⟩ => absurd rfl h.1 | ⟨2, h⟩ => absurd rfl h.2
  left_inv i := by fin_cases i <;> rfl
  right_inv | ⟨i, h1, h2⟩ => by fin_cases i <;> first | rfl | contradiction

private def drop24 : Fin 3 ≃ { i : Fin 5 // i ≠ 2 ∧ i ≠ 4 } where
  toFun | 0 => ⟨0, by decide, by decide⟩ | 1 => ⟨1, by decide, by decide⟩ | 2 => ⟨3, by decide, by decide⟩
  invFun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨3, _⟩ => 2 | ⟨2, h⟩ => absurd rfl h.1 | ⟨4, h⟩ => absurd rfl h.2
  left_inv i := by fin_cases i <;> rfl
  right_inv | ⟨i, h1, h2⟩ => by fin_cases i <;> first | rfl | contradiction

private def drop14 : Fin 3 ≃ { i : Fin 5 // i ≠ 1 ∧ i ≠ 4 } where
  toFun | 0 => ⟨0, by decide, by decide⟩ | 1 => ⟨2, by decide, by decide⟩ | 2 => ⟨3, by decide, by decide⟩
  invFun | ⟨0, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2 | ⟨1, h⟩ => absurd rfl h.1 | ⟨4, h⟩ => absurd rfl h.2
  left_inv i := by fin_cases i <;> rfl
  right_inv | ⟨i, h1, h2⟩ => by fin_cases i <;> first | rfl | contradiction

private lemma phi_pa0_eq {hφ : PredBasicAgree R D H φ} :
    φ.toAlgebraHom (pa0 (withPin := true) R) = predPa0 R D := by
  unfold pa0; rw [pφ_mul, pφ_mul, hφ.h1, hφ.xR, hφ.a 0]; exact (predH1_mul_predPa R D H).1

private lemma phi_pb1_eq {hφ : PredBasicAgree R D H φ} :
    φ.toAlgebraHom (pb1 (withPin := true) R) = predPb1 R D := by
  unfold pb1; rw [pφ_mul, pφ_mul, hφ.h1, hφ.xR, hφ.b 1]; exact (predH1_mul_predPa R D H).2.2.2

private lemma phi_spa0_eq' {hφ : PredBasicAgree R D H φ} :
    φ.toAlgebraHom (spa0 (withPin := true) R) = 0 := by
  unfold spa0; rw [pφ_add, pφ_mul, pφ_mul, hφ.h0, hφ.a 0, hφ.aR 0, mul_zero, add_zero]
  exact (predH0_mul_predSpa R D).1

private lemma phi_spb2_eq' {hφ : PredBasicAgree R D H φ} :
    φ.toAlgebraHom (spb2 (withPin := true) R) = 0 := by
  unfold spb2; rw [pφ_add, pφ_add, pφ_neg, pφ_mul, pφ_mul, pφ_mul, pφ_mul, pφ_mul, hφ.h0, hφ.b 2, hφ.bR 2, hφ.bR 3]
  simp only [mul_zero, add_zero]; exact (predH0_mul_predSpa R D).2.2.2.2.2

/-- Test 1 (`p0Zero`): eliminate `((0, .p0), (1, .p1y))` via `predYP` to recover `p1TestP0Zero`. -/
theorem predTestP0Zero_acyclic (hφ : PredBasicAgree R D H φ) :
    IsAcyclic (p1PredInduceSub R D φ hv (p1TestP0Zero R true)) := by
  let t := p1TestP0Zero R true
  let e5 := equivPredConeP R (yP R) (pa0 R) (spa0 R) (c0_yP R) (c0_pa0 R) (hs_spa0 R) (dP1_spa0 R)
  refine isAcyclic_of_reindex' e5 ?_
  let T := reindex (p1PredInduceSub R D φ hv t) e5
  have h03 : T.δ 0 3 = ((1 : ℤˣ) : ℤ) • T.f 0 := by
    dsimp only [T, reindex, e5, equivPredConeP, Equiv.coe_fn_mk]
    refine (pInd_δ_ne_b rfl).trans ?_
    change pVal R (φ.toAlgebraHom (yP R)) .p0 .p1y = (1 : ℤ) • eV R 1
    rw [hφ.yP, predYP, val_pSingle_eV .p0 .p1y .p0 .p1y 1]; simp
  rw [show IsAcyclic T ↔ _ from isAcyclic_of_gaussian_unit T 0 3 (by decide) (by rfl) (by rfl)
    (by dsimp only [T, reindex, e5, equivPredConeP, Equiv.coe_fn_mk]; exact pInd_δ_eq_zero rfl rfl)
    (by dsimp only [T, reindex, e5, equivPredConeP, Equiv.coe_fn_mk]; exact pInd_δ_eq_zero rfl rfl)
    (by dsimp only [T, reindex, e5, equivPredConeP, Equiv.coe_fn_mk]; exact pInd_δ_gt_b rfl) 1 h03]
  refine isAcyclic_of_reindex' drop03 ?_
  refine isAcyclic_of_congr
    (T₁ := push (p1LocVHom R true) (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true (.inl 1))))
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl) (fun j i ↦ ?_)
    (predTestV_acyclic R (.inl 1))
  have hrow0 : ∀ k : Fin 3, T.δ 0 (drop03 k).1 = 0 := fun k ↦ by
    fin_cases k <;> dsimp only [T, reindex, e5, equivPredConeP, drop03, Equiv.coe_fn_mk]
    · refine (pInd_δ_ne_b rfl).trans ?_
      change pVal R (φ.toAlgebraHom (yP R)) .p0 .p1r = 0; rw [hφ.yP, predYP, val_pSingle]; simp
    · refine (pInd_δ_ne_b rfl).trans ?_
      change pVal R (φ.toAlgebraHom (yP R)) .p0 .p1x = 0; rw [hφ.yP, predYP, val_pSingle]; simp
    · refine (pInd_δ_ne_b rfl).trans ?_
      change pVal R (φ.toAlgebraHom (spa0 R)) .p0 .e = 0
      rw [phi_spa0_eq' R D H φ (hφ := hφ)]; rfl
  change p1V R (ptDel t j i) = T.δ (drop03 j).1 (drop03 i).1 - T.δ (drop03 j).1 3 * _ * T.δ 0 (drop03 i).1
  rw [hrow0 i, mul_zero, sub_zero]
  fin_cases j <;> fin_cases i <;> symm <;> dsimp only [T, reindex, e5, equivPredConeP, drop03, Equiv.coe_fn_mk]
  · exact (pInd_δ_eq_zero rfl rfl).trans p1V_zero'.symm
  · trans ((0 : ℤ).negOnePow : ℤ) • p1V R (yP R)
    · exact pInd_δ_eq (hv := hv) (t := t) rfl
    · rw [np0''', one_zsmul]; rfl
  · refine (pInd_δ_ne_b rfl).trans ?_
    change pVal R (φ.toAlgebraHom (pa0 R)) .p1r .e = p1V R (spa0 R)
    have hs : VSpec R 0 4 (-1) (p1V R (spa0 R)) := VSpec.ofHS (hs_spa0 R)
    rw [phi_pa0_eq R D H φ (hφ := hφ), predPa0, mkP1Mat, pVal_add, pVal_add]
    simp only [val_pSingle, reduceCtorEq, false_and, ↓reduceIte, add_zero, zero_add, and_self,
      PredIdx.base, hs.left, hs.right]
  · refine Eq.trans ?_ p1V_zero'.symm; exact pInd_δ_eq_zero rfl rfl
  · refine Eq.trans ?_ p1V_zero'.symm; exact pInd_δ_eq_zero rfl rfl
  · refine (pInd_δ_ne_b rfl).trans ?_
    change pVal R (φ.toAlgebraHom (pa0 R)) .p1x .e = p1V R (pa0 R)
    have hs : VSpec R 1 4 0 (p1V R (pa0 R)) := VSpec.ofC0 (c0_pa0 R)
    rw [phi_pa0_eq R D H φ (hφ := hφ), predPa0, mkP1Mat, pVal_add, pVal_add]
    simp only [val_pSingle, reduceCtorEq, false_and, ↓reduceIte, add_zero, and_self,
      PredIdx.base, hs.left, hs.right]
  · exact (pInd_δ_gt_b rfl).trans p1V_zero'.symm
  · exact (pInd_δ_gt_b rfl).trans p1V_zero'.symm
  · exact (pInd_δ_eq_zero rfl rfl).trans p1V_zero'.symm

/-- Test 2 (`p1Inf`): eliminate `((0, .p0), (1, .p1x))` via `predXP` to recover `p1TestP1Inf`. -/
theorem predTestP1Inf_acyclic (hφ : PredBasicAgree R D H φ) :
    IsAcyclic (p1PredInduceSub R D φ hv (p1TestP1Inf R true)) := by
  let t := p1TestP1Inf R true
  let e5 := equivPredConeP R (xP R) (pb1 R) (spb2 R) (c0_xP R) (c0_pb1 R) (hs_spb2 R) (dP1_spb2 R)
  refine isAcyclic_of_reindex' e5 ?_
  let T := reindex (p1PredInduceSub R D φ hv t) e5
  have h02 : T.δ 0 2 = ((1 : ℤˣ) : ℤ) • T.f 0 := by
    dsimp only [T, reindex, e5, equivPredConeP, Equiv.coe_fn_mk]
    refine (pInd_δ_ne_b rfl).trans ?_
    change pVal R (φ.toAlgebraHom (xP R)) .p0 .p1x = (1 : ℤ) • eV R 1
    rw [hφ.xP, predXP, val_pSingle_eV .p0 .p1x .p0 .p1x 1]; simp
  rw [show IsAcyclic T ↔ _ from isAcyclic_of_gaussian_unit T 0 2 (by decide) (by rfl) (by rfl)
    (by dsimp only [T, reindex, e5, equivPredConeP, Equiv.coe_fn_mk]; exact pInd_δ_eq_zero rfl rfl)
    (by dsimp only [T, reindex, e5, equivPredConeP, Equiv.coe_fn_mk]; exact pInd_δ_eq_zero rfl rfl)
    (by dsimp only [T, reindex, e5, equivPredConeP, Equiv.coe_fn_mk]; exact pInd_δ_gt_b rfl) 1 h02]
  refine isAcyclic_of_reindex' drop02 ?_
  let ε : Fin 3 → ℤˣ := ![-1, 1, 1]
  refine isAcyclic_of_congr
    (T₁ := changeSign (push (p1LocVHom R true) (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true (.inl 2)))) ε)
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl) (fun j i ↦ ?_)
    (isAcyclic_changeSign ε (predTestV_acyclic R (.inl 2)))
  have hrow0 : ∀ k : Fin 3, T.δ 0 (drop02 k).1 = 0 := fun k ↦ by
    fin_cases k <;> dsimp only [T, reindex, e5, equivPredConeP, drop02, Equiv.coe_fn_mk]
    · refine (pInd_δ_ne_b rfl).trans ?_
      change pVal R (φ.toAlgebraHom (xP R)) .p0 .p1r = 0; rw [hφ.xP, predXP, val_pSingle]; simp
    · refine (pInd_δ_ne_b rfl).trans ?_
      change pVal R (φ.toAlgebraHom (xP R)) .p0 .p1y = 0; rw [hφ.xP, predXP, val_pSingle]; simp
    · refine (pInd_δ_ne_b rfl).trans ?_
      change pVal R (φ.toAlgebraHom (spb2 R)) .p0 .e = 0
      rw [phi_spb2_eq' R D H φ (hφ := hφ)]; rfl
  change ((ε j * ε i : ℤˣ) : ℤ) • p1V R (ptDel t j i) = T.δ (drop02 j).1 (drop02 i).1 - T.δ (drop02 j).1 2 * _ * T.δ 0 (drop02 i).1
  rw [hrow0 i, mul_zero, sub_zero]
  fin_cases j <;> fin_cases i <;> symm <;> dsimp only [T, reindex, e5, equivPredConeP, drop02, Equiv.coe_fn_mk, ε]
  · exact (pInd_δ_eq_zero rfl rfl).trans (by change 0 = _ • p1V R 0; rw [p1V_zero', smul_zero])
  · trans ((0 : ℤ).negOnePow : ℤ) • (-p1V R (xP R))
    · exact pInd_δ_eq (hv := hv) (t := t) rfl
    · change ((0 : ℤ).negOnePow : ℤ) • (-p1V R (xP R)) = (-1 : ℤ) • p1V R (xP R); rw [np0''', one_zsmul, neg_one_zsmul]
  · refine (pInd_δ_ne_b rfl).trans ?_
    change pVal R (φ.toAlgebraHom (pb1 R)) .p1r .e = (-1 : ℤ) • p1V R (spb2 R)
    have hs : VSpec R 0 4 (-1) (-p1V R (spb2 R)) := (VSpec.ofHS (hs_spb2 R)).neg
    rw [phi_pb1_eq R D H φ (hφ := hφ), predPb1, mkP1Mat, pVal_add, pVal_add]
    simp only [val_pSingle, reduceCtorEq, false_and, ↓reduceIte, zero_add, and_self,
      PredIdx.base, hs.left, hs.right, neg_one_zsmul]
  · refine Eq.trans ?_ (by change 0 = (-1 : ℤ) • p1V R 0; rw [p1V_zero', smul_zero]); exact pInd_δ_eq_zero rfl rfl
  · refine Eq.trans ?_ (by change 0 = (1 : ℤ) • p1V R 0; rw [p1V_zero', smul_zero]); exact pInd_δ_eq_zero rfl rfl
  · refine (pInd_δ_ne_b rfl).trans ?_
    change pVal R (φ.toAlgebraHom (pb1 R)) .p1y .e = (1 : ℤ) • p1V R (pb1 R)
    have hs : VSpec R 1 4 0 (p1V R (pb1 R)) := VSpec.ofC0 (c0_pb1 R)
    rw [phi_pb1_eq R D H φ (hφ := hφ), predPb1, mkP1Mat, pVal_add, pVal_add]
    simp only [val_pSingle, reduceCtorEq, false_and, ↓reduceIte, add_zero, zero_add, and_self,
      PredIdx.base, hs.left, hs.right, one_zsmul]
  · exact (pInd_δ_gt_b rfl).trans (by change 0 = _ • p1V R 0; rw [p1V_zero', smul_zero])
  · exact (pInd_δ_gt_b rfl).trans (by change 0 = _ • p1V R 0; rw [p1V_zero', smul_zero])
  · exact (pInd_δ_eq_zero rfl rfl).trans (by change 0 = _ • p1V R 0; rw [p1V_zero', smul_zero])

private lemma forkQ_v_eq' (f g : pathAlgebra R (P1V true))
    (hf : Closed0 R 5 7 f) (hg : Closed0 R 6 7 g) (a : Fin 3) :
    ptV (mkFork3 R 5 6 7 f g hf hg) a = if a.1 = 0 then 5 else if a.1 = 1 then 6 else 7 := by
  fin_cases a <;> rfl

private def equivPredForkQ (f g : pathAlgebra R (P1V true))
    (hf : Closed0 R 5 7 f) (hg : Closed0 R 6 7 g) :
    Fin 5 ≃ { p : Fin 3 × PredIdx // p.2.vert = ptV (mkFork3 R 5 6 7 f g hf hg) p.1 } where
  toFun
    | 0 => ⟨(0, .h), rfl⟩ | 1 => ⟨(1, .q0x), rfl⟩ | 2 => ⟨(1, .q0y), rfl⟩
    | 3 => ⟨(1, .q0r), rfl⟩ | 4 => ⟨(2, .q1), rfl⟩
  invFun := fun ⟨(_, s), _⟩ ↦ match s with | .h => 0 | .q0x => 1 | .q0y => 2 | .q0r => 3 | .q1 => 4 | _ => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨(a, s), hs⟩ ↦ by
    rw [forkQ_v_eq'] at hs; fin_cases a <;> cases s <;> first | rfl | (simp [PredIdx.vert] at hs)

/-- Test 3 (`q1Zero`): eliminate `((1, .q0y), (2, .q1))` via `predYQ` to recover `p1TestQ1Zero`. -/
theorem predTestQ1Zero_acyclic (hφ : PredBasicAgree R D H φ) :
    IsAcyclic (p1PredInduceSub R D φ hv (p1TestQ1Zero R true)) := by
  let t := p1TestQ1Zero R true
  let e5 := equivPredForkQ R (aq1 R 0 * xQ R) (yQ R) ((c0_aq1 R 0).mul (c0_xQ R)) (c0_yQ R)
  refine isAcyclic_of_reindex' e5 ?_
  let T := reindex (p1PredInduceSub R D φ hv t) e5
  have h24 : T.δ 2 4 = ((1 : ℤˣ) : ℤ) • T.f 2 := by
    dsimp only [T, reindex, e5, equivPredForkQ, Equiv.coe_fn_mk]
    refine (pInd_δ_ne_b rfl).trans ?_
    change pVal R (φ.toAlgebraHom (yQ R)) .q0y .q1 = (1 : ℤ) • eV R 6
    rw [hφ.yQ, predYQ, val_pSingle_eV .q0y .q1 .q0y .q1 6]; simp
  rw [show IsAcyclic T ↔ _ from isAcyclic_of_gaussian_unit T 2 4 (by decide) (by rfl) (by rfl)
    (by dsimp only [T, reindex, e5, equivPredForkQ, Equiv.coe_fn_mk]; exact pInd_δ_eq_zero rfl rfl)
    (by dsimp only [T, reindex, e5, equivPredForkQ, Equiv.coe_fn_mk]; exact pInd_δ_eq_zero rfl rfl)
    (by dsimp only [T, reindex, e5, equivPredForkQ, Equiv.coe_fn_mk]; exact pInd_δ_gt_b rfl) 1 h24]
  refine isAcyclic_of_reindex' drop24 ?_
  refine isAcyclic_of_congr
    (T₁ := push (p1LocVHom R true) (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true (.inl 3))))
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl) (fun j i ↦ ?_)
    (predTestV_acyclic R (.inl 3))
  have hcol4 : ∀ k : Fin 3, T.δ (drop24 k).1 4 = if k = 0 then p1V R (aq1 R 0) else 0 := fun k ↦ by
    fin_cases k <;> dsimp only [T, reindex, e5, equivPredForkQ, drop24, Equiv.coe_fn_mk]
    · refine (pInd_δ_ne_b rfl).trans ?_
      change TwistEnd.val (p1PredData R D) (φ.toAlgebraHom (aq1 R 0 * xQ R)) .h .q1 = p1V R (aq1 R 0)
      rw [show φ.toAlgebraHom (aq1 R 0 * xQ R) = φ.toAlgebraHom (aq1 R 0) * φ.toAlgebraHom (xQ R) from map_mul _ _ _,
        hφ.q1 0, hφ.xQ]; change pVal R (predQ1Mat R D 0 * predXQ R D) .h .q1 = _
      rw [predQ1Mat, mkQMat, predXQ]
      simp only [add_mul, pSingle_mul, reduceCtorEq, ↓reduceIte, pVal_add, val_pSingle,
        PredIdx.base, and_self, add_zero, zero_add]
      change eV R 5 * (p1V R (aq1 R 0) * eV R 6 * eV R 6) * eV R 6 = _
      have hq : VSpec R 5 6 0 (p1V R (aq1 R 0)) := VSpec.ofC0 (c0_aq1 R 0)
      rw [hq.right, hq.right, hq.left, hq.right]
    · refine (pInd_δ_ne_b rfl).trans ?_
      change pVal R (φ.toAlgebraHom (yQ R)) .q0x .q1 = 0; rw [hφ.yQ, predYQ, val_pSingle]; simp
    · refine (pInd_δ_ne_b rfl).trans ?_
      change pVal R (φ.toAlgebraHom (yQ R)) .q0r .q1 = 0; rw [hφ.yQ, predYQ, val_pSingle]; simp
  have hrow2 : ∀ k : Fin 3, T.δ 2 (drop24 k).1 = if k = 2 then -p1V R (xQ R) else 0 := fun k ↦ by
    fin_cases k <;> dsimp only [T, reindex, e5, equivPredForkQ, drop24, Equiv.coe_fn_mk]
    · exact pInd_δ_gt_b rfl
    · exact pInd_δ_eq_zero rfl rfl
    · trans ((0 : ℤ).negOnePow : ℤ) • (-p1V R (xQ R))
      · exact pInd_δ_eq (hv := hv) (t := t) rfl
      · rw [np0''', one_zsmul]; rfl
  change p1V R (ptDel t j i) = T.δ (drop24 j).1 (drop24 i).1 - T.δ (drop24 j).1 4 * ((1 : ℤ) • eV R 6) * T.δ 2 (drop24 i).1
  rw [hcol4 j, hrow2 i, one_zsmul]
  have hq : VSpec R 5 6 0 (p1V R (aq1 R 0)) := VSpec.ofC0 (c0_aq1 R 0)
  change Fin 3 at j i
  match j, i with
  | 0, 0 => simp only [↓reduceIte, Fin.reduceEq, mul_zero, sub_zero]; symm; refine Eq.trans ?_ p1V_zero'.symm; dsimp only [T, reindex, e5, equivPredForkQ, drop24, Equiv.coe_fn_mk]; exact pInd_δ_eq_zero rfl rfl
  | 0, 1 => simp only [↓reduceIte, Fin.reduceEq, mul_zero, sub_zero]; symm; refine Eq.trans ?_ p1V_zero'.symm; dsimp only [T, reindex, e5, equivPredForkQ, drop24, Equiv.coe_fn_mk]; exact pInd_δ_zero_b rfl rfl
  | 0, 2 =>
    rw [ite_eq_left rfl, ite_eq_left rfl]; symm
    dsimp only [T, reindex, e5, equivPredForkQ, drop24, Equiv.coe_fn_mk]
    rw [pInd_δ_zero_b rfl rfl, zero_sub, hq.right, mul_neg, neg_neg]; exact (p1V_mul R _ _).symm
  | 1, 0 => simp only [Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero]; symm; refine Eq.trans ?_ p1V_zero'.symm; dsimp only [T, reindex, e5, equivPredForkQ, drop24, Equiv.coe_fn_mk]; exact pInd_δ_gt_b rfl
  | 1, 1 => simp only [Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero]; dsimp only [T, reindex, e5, equivPredForkQ, drop24, Equiv.coe_fn_mk]; refine Eq.trans ?_ (pInd_δ_eq_zero rfl rfl).symm; exact p1V_zero'
  | 1, 2 =>
    simp only [Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero]; symm
    dsimp only [T, reindex, e5, equivPredForkQ, drop24, Equiv.coe_fn_mk]
    trans ((0 : ℤ).negOnePow : ℤ) • p1V R (yQ R)
    · exact pInd_δ_eq (hv := hv) (t := t) rfl
    · rw [np0''', one_zsmul]; rfl
  | 2, 0 => simp only [Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero]; symm; refine Eq.trans ?_ p1V_zero'.symm; dsimp only [T, reindex, e5, equivPredForkQ, drop24, Equiv.coe_fn_mk]; exact pInd_δ_gt_b rfl
  | 2, 1 => simp only [Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero]; symm; refine Eq.trans ?_ p1V_zero'.symm; dsimp only [T, reindex, e5, equivPredForkQ, drop24, Equiv.coe_fn_mk]; exact pInd_δ_eq_zero rfl rfl
  | 2, 2 => simp only [Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero]; symm; refine Eq.trans ?_ p1V_zero'.symm; dsimp only [T, reindex, e5, equivPredForkQ, drop24, Equiv.coe_fn_mk]; exact pInd_δ_eq_zero rfl rfl

/-- Test 4 (`q0Inf`): eliminate `((1, .q0x), (2, .q1))` via `predXQ` to recover `p1TestQ0Inf`. -/
theorem predTestQ0Inf_acyclic (hφ : PredBasicAgree R D H φ) :
    IsAcyclic (p1PredInduceSub R D φ hv (p1TestQ0Inf R true)) := by
  let t := p1TestQ0Inf R true
  let e5 := equivPredForkQ R (aq0 R 2 * yQ R) (xQ R) ((c0_aq0 R 2).mul (c0_yQ R)) (c0_xQ R)
  refine isAcyclic_of_reindex' e5 ?_
  let T := reindex (p1PredInduceSub R D φ hv t) e5
  have h14 : T.δ 1 4 = ((1 : ℤˣ) : ℤ) • T.f 1 := by
    dsimp only [T, reindex, e5, equivPredForkQ, Equiv.coe_fn_mk]
    refine (pInd_δ_ne_b rfl).trans ?_
    change pVal R (φ.toAlgebraHom (xQ R)) .q0x .q1 = (1 : ℤ) • eV R 6
    rw [hφ.xQ, predXQ, val_pSingle_eV .q0x .q1 .q0x .q1 6]; simp
  rw [show IsAcyclic T ↔ _ from isAcyclic_of_gaussian_unit T 1 4 (by decide) (by rfl) (by rfl)
    (by dsimp only [T, reindex, e5, equivPredForkQ, Equiv.coe_fn_mk]; exact pInd_δ_eq_zero rfl rfl)
    (by dsimp only [T, reindex, e5, equivPredForkQ, Equiv.coe_fn_mk]; exact pInd_δ_eq_zero rfl rfl)
    (by dsimp only [T, reindex, e5, equivPredForkQ, Equiv.coe_fn_mk]; exact pInd_δ_gt_b rfl) 1 h14]
  refine isAcyclic_of_reindex' drop14 ?_
  let ε : Fin 3 → ℤˣ := ![1, 1, -1]
  refine isAcyclic_of_congr
    (T₁ := changeSign (push (p1LocVHom R true) (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true (.inl 4)))) ε)
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl) (fun j i ↦ ?_)
    (isAcyclic_changeSign ε (predTestV_acyclic R (.inl 4)))
  have hcol4 : ∀ k : Fin 3, T.δ (drop14 k).1 4 = if k = 0 then p1V R (aq0 R 2) else 0 := fun k ↦ by
    fin_cases k <;> dsimp only [T, reindex, e5, equivPredForkQ, drop14, Equiv.coe_fn_mk]
    · refine (pInd_δ_ne_b rfl).trans ?_
      change TwistEnd.val (p1PredData R D) (φ.toAlgebraHom (aq0 R 2 * yQ R)) .h .q1 = p1V R (aq0 R 2)
      rw [show φ.toAlgebraHom (aq0 R 2 * yQ R) = φ.toAlgebraHom (aq0 R 2) * φ.toAlgebraHom (yQ R) from map_mul _ _ _,
        hφ.q0 2, hφ.yQ]; change pVal R (predQ0Mat R D 2 * predYQ R D) .h .q1 = _
      rw [predQ0Mat, mkQMat, predYQ]
      simp only [add_mul, pSingle_mul, reduceCtorEq, ↓reduceIte, pVal_add, val_pSingle,
        PredIdx.base, and_self, add_zero, zero_add]
      change eV R 5 * (p1V R (aq0 R 2) * eV R 6 * eV R 6) * eV R 6 = _
      have hq : VSpec R 5 6 0 (p1V R (aq0 R 2)) := VSpec.ofC0 (c0_aq0 R 2)
      rw [hq.right, hq.right, hq.left, hq.right]
    · refine (pInd_δ_ne_b rfl).trans ?_
      change pVal R (φ.toAlgebraHom (xQ R)) .q0y .q1 = 0; rw [hφ.xQ, predXQ, val_pSingle]; simp
    · refine (pInd_δ_ne_b rfl).trans ?_
      change pVal R (φ.toAlgebraHom (xQ R)) .q0r .q1 = 0; rw [hφ.xQ, predXQ, val_pSingle]; simp
  have hrow1 : ∀ k : Fin 3, T.δ 1 (drop14 k).1 = if k = 2 then p1V R (yQ R) else 0 := fun k ↦ by
    fin_cases k <;> dsimp only [T, reindex, e5, equivPredForkQ, drop14, Equiv.coe_fn_mk]
    · exact pInd_δ_gt_b rfl
    · exact pInd_δ_eq_zero rfl rfl
    · trans ((0 : ℤ).negOnePow : ℤ) • p1V R (yQ R)
      · exact pInd_δ_eq (hv := hv) (t := t) rfl
      · rw [np0''', one_zsmul]; rfl
  change ((ε j * ε i : ℤˣ) : ℤ) • p1V R (ptDel t j i) = T.δ (drop14 j).1 (drop14 i).1 - T.δ (drop14 j).1 4 * ((1 : ℤ) • eV R 6) * T.δ 1 (drop14 i).1
  rw [hcol4 j, hrow1 i, one_zsmul]
  have hq : VSpec R 5 6 0 (p1V R (aq0 R 2)) := VSpec.ofC0 (c0_aq0 R 2)
  change Fin 3 at j i
  match j, i with
  | 0, 0 => simp only [↓reduceIte, Fin.reduceEq, mul_zero, sub_zero]; symm; dsimp only [T, reindex, e5, equivPredForkQ, drop14, Equiv.coe_fn_mk]; refine Eq.trans ?_ (by change 0 = (1 : ℤ) • p1V R 0; rw [p1V_zero', smul_zero]); exact pInd_δ_eq_zero rfl rfl
  | 0, 1 => simp only [↓reduceIte, Fin.reduceEq, mul_zero, sub_zero]; symm; refine Eq.trans ?_ (by change 0 = (1 : ℤ) • p1V R 0; rw [p1V_zero', smul_zero]); dsimp only [T, reindex, e5, equivPredForkQ, drop14, Equiv.coe_fn_mk]; exact pInd_δ_zero_b rfl rfl
  | 0, 2 =>
    rw [ite_eq_left rfl, ite_eq_left rfl]; symm
    dsimp only [T, reindex, e5, equivPredForkQ, drop14, Equiv.coe_fn_mk, ε]
    rw [pInd_δ_zero_b rfl rfl, zero_sub, hq.right]
    change -(p1V R (aq0 R 2) * p1V R (yQ R)) = (-1 : ℤ) • p1V R (aq0 R 2 * yQ R)
    rw [neg_one_zsmul, p1V_mul]
  | 1, 0 => simp only [Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero]; symm; refine Eq.trans ?_ (by change 0 = (1 : ℤ) • p1V R 0; rw [p1V_zero', smul_zero]); dsimp only [T, reindex, e5, equivPredForkQ, drop14, Equiv.coe_fn_mk]; exact pInd_δ_gt_b rfl
  | 1, 1 => simp only [Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero]; symm; refine Eq.trans ?_ (by change 0 = (1 : ℤ) • p1V R 0; rw [p1V_zero', smul_zero]); dsimp only [T, reindex, e5, equivPredForkQ, drop14, Equiv.coe_fn_mk]; exact pInd_δ_eq_zero (hv := hv) (t := t) rfl rfl
  | 1, 2 =>
    simp only [Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero]; symm
    dsimp only [T, reindex, e5, equivPredForkQ, drop14, Equiv.coe_fn_mk, ε]
    trans ((0 : ℤ).negOnePow : ℤ) • (-p1V R (xQ R))
    · exact pInd_δ_eq (hv := hv) (t := t) rfl
    · change ((0 : ℤ).negOnePow : ℤ) • (-p1V R (xQ R)) = (-1 : ℤ) • p1V R (xQ R); rw [np0''', one_zsmul, neg_one_zsmul]
  | 2, 0 => simp only [Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero]; symm; refine Eq.trans ?_ (by change 0 = (-1 : ℤ) • p1V R 0; rw [p1V_zero', smul_zero]); dsimp only [T, reindex, e5, equivPredForkQ, drop14, Equiv.coe_fn_mk]; exact pInd_δ_gt_b (hv := hv) (t := t) rfl
  | 2, 1 => simp only [Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero]; symm; refine Eq.trans ?_ (by change 0 = (-1 : ℤ) • p1V R 0; rw [p1V_zero', smul_zero]); dsimp only [T, reindex, e5, equivPredForkQ, drop14, Equiv.coe_fn_mk]; exact pInd_δ_eq_zero (hv := hv) (t := t) rfl rfl
  | 2, 2 => simp only [Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero]; symm; refine Eq.trans ?_ (by change 0 = (1 : ℤ) • p1V R 0; rw [p1V_zero', smul_zero]); dsimp only [T, reindex, e5, equivPredForkQ, drop14, Equiv.coe_fn_mk]; exact pInd_δ_eq_zero (hv := hv) (t := t) rfl rfl

end SmallTests

/-! ## Section 4: Test 7 (`Tri2_0`) via 13-to-13 `isAcyclic_pairMatch` -/

section Tri20

private inductive PredTri20Idx : Type
  | a (k : Fin 3) | b (k : Fin 3) | c (k : Fin 4) | qx | qy | qr
  deriving DecidableEq

private def ptri20L : PredTri20Idx → Fin 12 × PredIdx
  | .a k => (0, .r1a k) | .b k => (0, .r1b k) | .c k => (0, .r1c k)
  | .qx => (0, .r1qx) | .qy => (0, .r1qy) | .qr => (0, .r1qr)

private def ptri20R : PredTri20Idx → Fin 12 × PredIdx
  | .a k => (⟨1 + k.1, by omega⟩, .e)
  | .b k => (⟨4 + k.1, by omega⟩, .e)
  | .c k => (⟨7 + k.1, by omega⟩, .e)
  | .qx => (11, .q0x) | .qy => (11, .q0y) | .qr => (11, .q0r)

private def ptri20_fintype : Fintype PredTri20Idx :=
  Fintype.ofEquiv (Fin 3 ⊕ Fin 3 ⊕ Fin 4 ⊕ Fin 3)
    { toFun := fun
        | .inl k => .a k | .inr (.inl k) => .b k | .inr (.inr (.inl k)) => .c k
        | .inr (.inr (.inr 0)) => .qx | .inr (.inr (.inr 1)) => .qy | .inr (.inr (.inr 2)) => .qr
      invFun := fun
        | .a k => .inl k | .b k => .inr (.inl k) | .c k => .inr (.inr (.inl k))
        | .qx => .inr (.inr (.inr 0)) | .qy => .inr (.inr (.inr 1)) | .qr => .inr (.inr (.inr 2))
      left_inv := fun
        | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) => rfl
        | .inr (.inr (.inr k)) => by fin_cases k <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

set_option maxHeartbeats 800000 in
/-- Test 7 (`tri2_0`): 13-to-13 `isAcyclic_pairMatch` pairing slot 0 (`R̃₁`) against slots
`1..10` (`E`) and `11` (`Q(-1)₀`). -/
theorem predTestTri2_0_acyclic (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)
    (φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D)))
    (hv : P1PredDiagVertexMap R D φ) (hφ : PredBasicAgree R D H φ) :
    IsAcyclic (p1PredInduceSub R D φ hv (p1TestTri2_0 R true)) := by
  letI : Fintype PredTri20Idx := ptri20_fintype
  let t := p1TestTri2_0 R true
  have hv_eq : ∀ a : Fin 12, ptV t a = if a.1 = 0 then 3 else if a.1 = 11 then 6 else 4 :=
    fun a ↦ by rfl
  let e : PredTri20Idx ⊕ PredTri20Idx ≃ { p : Fin 12 × PredIdx // p.2.vert = ptV t p.1 } :=
    { toFun := fun
        | .inl x => ⟨ptri20L x, by cases x <;> rfl⟩
        | .inr x => ⟨ptri20R x, by cases x with | a k | b k | c k => fin_cases k <;> rfl | _ => rfl⟩
      invFun := fun ⟨(a, s), _⟩ ↦ match s with
        | .r1a k => .inl (.a k) | .r1b k => .inl (.b k) | .r1c k => .inl (.c k)
        | .r1qx => .inl .qx | .r1qy => .inl .qy | .r1qr => .inl .qr
        | .q0x => .inr .qx | .q0y => .inr .qy | .q0r => .inr .qr
        | .e =>
          if h1 : 1 ≤ a.1 ∧ a.1 ≤ 3 then .inr (.a ⟨a.1 - 1, by omega⟩)
          else if h2 : 4 ≤ a.1 ∧ a.1 ≤ 6 then .inr (.b ⟨a.1 - 4, by omega⟩)
          else if h3 : 7 ≤ a.1 ∧ a.1 ≤ 10 then .inr (.c ⟨a.1 - 7, by omega⟩)
          else .inr .qx
        | _ => .inr .qx
      left_inv := fun
        | .inl x => by cases x <;> rfl
        | .inr (.a k) => by fin_cases k <;> rfl
        | .inr (.b k) => by fin_cases k <;> rfl
        | .inr (.c k) => by fin_cases k <;> rfl
        | .inr .qx | .inr .qy | .inr .qr => rfl
      right_inv := fun ⟨(a, s), hs⟩ ↦ by
        rw [hv_eq] at hs; cases s with
        | r1a k | r1b k | r1c k | r1qx | r1qy | r1qr =>
          have ha0 : a.1 = 0 := by
            by_contra h; simp only [PredIdx.vert, h, ↓reduceIte] at hs; split_ifs at hs <;> omega
          ext <;> simp [ptri20L, ha0]
        | q0x | q0y | q0r =>
          have ha11 : a.1 = 11 := by
            simp only [PredIdx.vert] at hs; split_ifs at hs <;> first | assumption | omega
          ext <;> simp [ptri20R, ha11]
        | e =>
          simp only [PredIdx.vert] at hs
          have ha12 := a.2
          have ha0 : a.1 ≠ 0 := by intro h; simp [h] at hs
          have ha11 : a.1 ≠ 11 := by intro h; simp [h] at hs
          by_cases h1 : 1 ≤ a.1 ∧ a.1 ≤ 3
          · ext <;> simp [ptri20R, h1]
          · by_cases h2 : 4 ≤ a.1 ∧ a.1 ≤ 6
            · ext <;> simp [ptri20R, h1, h2]
            · have h3 : 7 ≤ a.1 ∧ a.1 ≤ 10 := by omega
              ext <;> simp [ptri20R, h1, h2, h3]
        | _ => exfalso; simp only [PredIdx.vert] at hs; split_ifs at hs <;> omega }
  refine isAcyclic_of_reindex' e ?_
  refine isAcyclic_pairMatch _ (fun _ ↦ 1) ?_ ?_ ?_ ?_
  · intro x; cases x with | a k | b k | c k => fin_cases k <;> rfl | _ => rfl
  · intro x; cases x <;> rfl
  · intro x y; dsimp only [reindex, e, Equiv.coe_fn_mk]
    refine pInd_δ_gt_b (Nat.blt_eq.mpr ?_)
    have hy0 : (ptri20L y).1.1 = 0 := by cases y <;> rfl
    have hx0 : 0 < (ptri20R x).1.1 := by cases x <;> dsimp [ptri20R] <;> omega
    exact by change (ptri20L y).1.1 < (ptri20R x).1.1; omega
  · intro x y; dsimp only [reindex, e, Equiv.coe_fn_mk]
    refine (pInd_δ_ne (by
      intro h; have h' : (ptri20L x).1.1 = (ptri20R y).1.1 := congrArg Fin.val h
      have hy0 : (ptri20L x).1.1 = 0 := by cases x <;> rfl
      have hx0 : 0 < (ptri20R y).1.1 := by cases y <;> dsimp [ptri20R] <;> omega
      omega)).trans ?_
    have hrel2 : ∀ a b, pVal R (predRel2 R D) a b =
        if (a = .r1qx ∧ b = .q0x) ∨ (a = .r1qy ∧ b = .q0y) then eV R 6
        else if a = .r1qr ∧ b = .q0r then eV R 7 else 0 := fun a b ↦ by
      unfold predRel2; rw [pVal_add, pVal_add, val_pSingle, val_pSingle, val_pSingle]
      by_cases h1 : a = .r1qx ∧ b = .q0x
      · rcases h1 with ⟨rfl, rfl⟩; simp [eV_idem]
      by_cases h2 : a = .r1qy ∧ b = .q0y
      · rcases h2 with ⟨rfl, rfl⟩; simp [eV_idem]
      by_cases h3 : a = .r1qr ∧ b = .q0r
      · rcases h3 with ⟨rfl, rfl⟩; simp [eV_idem]
      simp [h1, h2, h3]
    cases y with
    | a m =>
      have hdel : ptDel t (ptri20L x).1 (ptri20R (.a m)).1 = aa R m := by
        have h0 : (ptri20L x).1.1 = 0 := by cases x <;> rfl
        change (if (ptri20L x).1.1 = 0 ∧ (1 + m.1) = 11 then _ else if (ptri20L x).1.1 = 0 then tri2_0In R (1 + m.1) else _) = _
        rw [h0]; fin_cases m <;> rfl
      change pVal R (φ.toAlgebraHom (ptDel t (ptri20L x).1 (ptri20R (.a m)).1)) (ptri20L x).2 (ptri20R (.a m)).2 = _
      rw [hdel, hφ.a m, predA, ptri20R, val_pSingle_eV (.r1a m) .e _ _ 4]
      cases x with
      | a k =>
        dsimp only [ptri20L]
        by_cases h : k = m
        · subst h; simp only [and_self, ↓reduceIte]; exact (one_zsmul _).symm
        · simp only [PredTri20Idx.a.injEq, PredIdx.r1a.injEq, h, false_and, ↓reduceIte]
      | _ => dsimp only [ptri20L]; simp only [reduceCtorEq, false_and, ↓reduceIte]
    | b m =>
      have hdel : ptDel t (ptri20L x).1 (ptri20R (.b m)).1 = ab R m := by
        have h0 : (ptri20L x).1.1 = 0 := by cases x <;> rfl
        change (if (ptri20L x).1.1 = 0 ∧ (4 + m.1) = 11 then _ else if (ptri20L x).1.1 = 0 then tri2_0In R (4 + m.1) else _) = _
        rw [h0]; fin_cases m <;> rfl
      change pVal R (φ.toAlgebraHom (ptDel t (ptri20L x).1 (ptri20R (.b m)).1)) (ptri20L x).2 (ptri20R (.b m)).2 = _
      rw [hdel, hφ.b m, predB, ptri20R, val_pSingle_eV (.r1b m) .e _ _ 4]
      cases x with
      | b k =>
        dsimp only [ptri20L]
        by_cases h : k = m
        · subst h; simp only [and_self, ↓reduceIte]; exact (one_zsmul _).symm
        · simp only [PredTri20Idx.b.injEq, PredIdx.r1b.injEq, h, false_and, ↓reduceIte]
      | _ => dsimp only [ptri20L]; simp only [reduceCtorEq, false_and, ↓reduceIte]
    | c m =>
      have hdel : ptDel t (ptri20L x).1 (ptri20R (.c m)).1 = ac R m := by
        have h0 : (ptri20L x).1.1 = 0 := by cases x <;> rfl
        change (if (ptri20L x).1.1 = 0 ∧ (7 + m.1) = 11 then _ else if (ptri20L x).1.1 = 0 then tri2_0In R (7 + m.1) else _) = _
        rw [h0]; fin_cases m <;> rfl
      change pVal R (φ.toAlgebraHom (ptDel t (ptri20L x).1 (ptri20R (.c m)).1)) (ptri20L x).2 (ptri20R (.c m)).2 = _
      rw [hdel, hφ.c m, predC, ptri20R, val_pSingle_eV (.r1c m) .e _ _ 4]
      cases x with
      | c k =>
        dsimp only [ptri20L]
        by_cases h : k = m
        · subst h; simp only [and_self, ↓reduceIte]; exact (one_zsmul _).symm
        · simp only [PredTri20Idx.c.injEq, PredIdx.r1c.injEq, h, false_and, ↓reduceIte]
      | _ => dsimp only [ptri20L]; simp only [reduceCtorEq, false_and, ↓reduceIte]
    | qx =>
      have hdel : ptDel t (ptri20L x).1 (11 : Fin 12) = ar2 R := by cases x <;> rfl
      change pVal R (φ.toAlgebraHom (ptDel t (ptri20L x).1 (11 : Fin 12))) (ptri20L x).2 .q0x = _
      rw [hdel, hφ.rel2, hrel2]; cases x <;> simp only [ptri20L, reduceCtorEq, false_and, and_false, or_self, or_false, ↓reduceIte, and_self]
      exact (one_zsmul _).symm
    | qy =>
      have hdel : ptDel t (ptri20L x).1 (11 : Fin 12) = ar2 R := by cases x <;> rfl
      change pVal R (φ.toAlgebraHom (ptDel t (ptri20L x).1 (11 : Fin 12))) (ptri20L x).2 .q0y = _
      rw [hdel, hφ.rel2, hrel2]; cases x <;> simp only [ptri20L, reduceCtorEq, false_and, and_false, or_self, false_or, ↓reduceIte, and_self]
      exact (one_zsmul _).symm
    | qr =>
      have hdel : ptDel t (ptri20L x).1 (11 : Fin 12) = ar2 R := by cases x <;> rfl
      change pVal R (φ.toAlgebraHom (ptDel t (ptri20L x).1 (11 : Fin 12))) (ptri20L x).2 .q0r = _
      rw [hdel, hφ.rel2, hrel2]; cases x <;> simp only [ptri20L, reduceCtorEq, false_and, and_false, or_self, ↓reduceIte, and_self]
      exact (one_zsmul _).symm

end Tri20

/-! ## Section 5: Test 8 (`Tri2_1`) via three `isAcyclic_of_split` + `isAcyclic_pairMatch` steps -/

section Tri21

private def isPredQ : PredIdx → Bool
  | .r0q _ | .r0qr _ | .r1qx | .r1qy | .r1qr | .q1 => true
  | _ => false

private def isPredQr : PredIdx → Bool
  | .r0qr _ | .r1qr => true
  | _ => false

private def isPredEUp (p : Fin 17 × PredIdx) : Bool :=
  match p.1.1, p.2 with
  | 0, .r0a _ | 0, .r0b _ | 0, .r0c _ => true
  | 1, .r1a 1 | 1, .r1a 2 | 1, .r1b 1 | 1, .r1b 2
  | 1, .r1c 1 | 1, .r1c 2 | 1, .r1c 3 => true
  | _, _ => false

private def pt21V : Fin 17 → Fin 8 :=
  fun i ↦ if i.1 = 0 then 2 else if i.1 = 1 ∨ i.1 = 2 then 3 else if i.1 = 16 then 7 else 4

private lemma pt21_in0_zero {R : Type} [CommRing R] {D : PredData R} {H : PredHData R D}
    {φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))} (hφ : PredBasicAgree R D H φ)
    (n : ℕ) : φ.toAlgebraHom (tri2_1In0 (withPin := true) R n) = 0 := by
  match n with
  | 3 => exact hφ.aR 0 | 4 => exact (pφ_neg φ _).trans (by rw [hφ.aR 1, neg_zero])
  | 5 => exact (pφ_neg φ _).trans (by rw [hφ.aR 2, neg_zero])
  | 6 => exact (pφ_neg φ _).trans (by rw [hφ.aR 3, neg_zero])
  | 7 => exact hφ.bR 0 | 8 => exact (pφ_neg φ _).trans (by rw [hφ.bR 1, neg_zero])
  | 9 => exact (pφ_neg φ _).trans (by rw [hφ.bR 2, neg_zero])
  | 10 => exact (pφ_neg φ _).trans (by rw [hφ.bR 3, neg_zero])
  | 11 => exact hφ.cR 0 | 12 => exact (pφ_neg φ _).trans (by rw [hφ.cR 1, neg_zero])
  | 13 => exact (pφ_neg φ _).trans (by rw [hφ.cR 2, neg_zero])
  | 14 => exact (pφ_neg φ _).trans (by rw [hφ.cR 3, neg_zero])
  | 15 => exact (pφ_neg φ _).trans (by rw [hφ.cR 4, neg_zero])
  | 0 | 1 | 2 | _ + 16 => exact pφ_zero φ

private lemma pt21_corr2_zero {R : Type} [CommRing R] {D : PredData R} {H : PredHData R D}
    {φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))} (hφ : PredBasicAgree R D H φ) :
    φ.toAlgebraHom (tri2_1Corr2 (withPin := true) R) = 0 := by
  have hm0 : ∀ (x y : (p1Alg R true).A), φ.toAlgebraHom y = 0 → φ.toAlgebraHom (x * y) = 0 :=
    fun x y hy ↦ (map_mul φ.toAlgebraHom x y).trans (by rw [hy, mul_zero])
  have ha0 : ∀ (x y : (p1Alg R true).A), φ.toAlgebraHom x = 0 → φ.toAlgebraHom y = 0 → φ.toAlgebraHom (x + y) = 0 :=
    fun x y hx hy ↦ (map_add φ.toAlgebraHom x y).trans (by rw [hx, hy, add_zero])
  have hs0 : ∀ (x y : (p1Alg R true).A), φ.toAlgebraHom x = 0 → φ.toAlgebraHom y = 0 → φ.toAlgebraHom (x - y) = 0 :=
    fun x y hx hy ↦ (map_sub φ.toAlgebraHom x y).trans (by rw [hx, hy, sub_zero])
  unfold tri2_1Corr2 aq0R aq1R aVR
  exact hs0 _ _ (hs0 _ _ (hs0 _ _ (ha0 _ _ (ha0 _ _ (ha0 _ _
    (hm0 _ _ (hφ.qR 0 0)) (hm0 _ _ (hφ.qR 0 1))) (hm0 _ _ (hφ.qR 1 0))) (hm0 _ _ (hφ.qR 1 1)))
    (hm0 _ _ (hφ.vzR 0 0))) (hm0 _ _ (hφ.vzR 0 1))) (hm0 _ _ (hφ.vzR 0 2))

private lemma val_predXR_eq {R : Type} [CommRing R] (D : PredData R) (s u : PredIdx)
    (hs : isPredQ s = true) :
    pVal R (predXR R D) s u = match s, u with
      | .r0q 0, .r1qx | .r0q 1, .r1qy => eV R 6
      | .r0qr 0, .r1qr => eV R 7
      | _, _ => 0 := by
  unfold predXR
  simp only [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem]
  cases s with
  | r0q k => fin_cases k <;> (cases u <;> simp)
  | r0qr k => fin_cases k <;> (cases u <;> simp)
  | r1qx | r1qy | r1qr | q1 => simp
  | _ => simp [isPredQ] at hs

private lemma val_predYR_eq {R : Type} [CommRing R] (D : PredData R) (s u : PredIdx)
    (hs : isPredQ s = true) :
    pVal R (predYR R D) s u = match s, u with
      | .r0q 1, .r1qx | .r0q 2, .r1qy => eV R 6
      | .r0qr 1, .r1qr => eV R 7
      | _, _ => 0 := by
  unfold predYR
  simp only [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem]
  cases s with
  | r0q k => fin_cases k <;> (cases u <;> simp)
  | r0qr k => fin_cases k <;> (cases u <;> simp)
  | r1qx | r1qy | r1qr | q1 => simp
  | _ => simp [isPredQ] at hs

private lemma val_predYR_E {R : Type} [CommRing R] (D : PredData R) (s u : PredIdx)
    (hs : s.vert = 2) (hq : isPredQ s = false) :
    pVal R (predYR R D) s u = match s, u with
      | .r0a k, .r1a m => if m = k.succ then eV R 4 else 0
      | .r0b k, .r1b m => if m = k.succ then eV R 4 else 0
      | .r0c k, .r1c m => if m = k.succ then eV R 4 else 0
      | _, _ => 0 := by
  unfold predYR
  simp only [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem]
  cases s with
  | r0a k => fin_cases k <;> (cases u with | r1a m => fin_cases m <;> simp | _ => simp)
  | r0b k => fin_cases k <;> (cases u with | r1b m => fin_cases m <;> simp | _ => simp)
  | r0c k => fin_cases k <;> (cases u with | r1c m => fin_cases m <;> simp | _ => simp)
  | r0q _ | r0qr _ => simp [isPredQ] at hq
  | _ => simp [PredIdx.vert] at hs

private lemma pt21_in1_val {R : Type} [CommRing R] {D : PredData R} {H : PredHData R D}
    {φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))} (hφ : PredBasicAgree R D H φ)
    (n : ℕ) (s u : PredIdx) :
    pVal R (φ.toAlgebraHom (tri2_1In1 (withPin := true) R n)) s u =
      if u = .e then match n with
        | 3 => if s = .r1a 0 then eV R 4 else 0 | 4 => if s = .r1a 1 then eV R 4 else 0
        | 5 => if s = .r1a 2 then eV R 4 else 0 | 7 => if s = .r1b 0 then eV R 4 else 0
        | 8 => if s = .r1b 1 then eV R 4 else 0 | 9 => if s = .r1b 2 then eV R 4 else 0
        | 11 => if s = .r1c 0 then eV R 4 else 0 | 12 => if s = .r1c 1 then eV R 4 else 0
        | 13 => if s = .r1c 2 then eV R 4 else 0 | 14 => if s = .r1c 3 then eV R 4 else 0
        | _ => 0
      else 0 := by
  have ha : ∀ k : Fin 3, pVal R (φ.toAlgebraHom (aa (withPin := true) R k)) s u =
      if u = .e then if s = .r1a k then eV R 4 else 0 else 0 := fun k ↦ by
    rw [hφ.a k, predA, val_pSingle_eV (.r1a k) .e s u 4]; split_ifs <;> simp_all
  have hb : ∀ k : Fin 3, pVal R (φ.toAlgebraHom (ab (withPin := true) R k)) s u =
      if u = .e then if s = .r1b k then eV R 4 else 0 else 0 := fun k ↦ by
    rw [hφ.b k, predB, val_pSingle_eV (.r1b k) .e s u 4]; split_ifs <;> simp_all
  have hc : ∀ k : Fin 4, pVal R (φ.toAlgebraHom (ac (withPin := true) R k)) s u =
      if u = .e then if s = .r1c k then eV R 4 else 0 else 0 := fun k ↦ by
    rw [hφ.c k, predC, val_pSingle_eV (.r1c k) .e s u 4]; split_ifs <;> simp_all
  match n with
  | 3 => exact ha 0 | 4 => exact ha 1 | 5 => exact ha 2
  | 7 => exact hb 0 | 8 => exact hb 1 | 9 => exact hb 2
  | 11 => exact hc 0 | 12 => exact hc 1 | 13 => exact hc 2 | 14 => exact hc 3
  | 0 | 1 | 2 | 6 | 10 | 15 | _ + 16 =>
    change TwistEnd.val (p1PredData R D) (φ.toAlgebraHom (0 : pathAlgebra R (P1V true))) s u = if u = .e then 0 else 0
    rw [pφ_zero, pVal_zero, ite_self]

private lemma pt21_in2_val {R : Type} [CommRing R] {D : PredData R} {H : PredHData R D}
    {φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))} (hφ : PredBasicAgree R D H φ)
    (n : ℕ) (s u : PredIdx) :
    pVal R (φ.toAlgebraHom (tri2_1In2 (withPin := true) R n)) s u =
      if u = .e then match n with
        | 4 => if s = .r1a 0 then eV R 4 else 0 | 5 => if s = .r1a 1 then eV R 4 else 0
        | 6 => if s = .r1a 2 then eV R 4 else 0 | 8 => if s = .r1b 0 then eV R 4 else 0
        | 9 => if s = .r1b 1 then eV R 4 else 0 | 10 => if s = .r1b 2 then eV R 4 else 0
        | 12 => if s = .r1c 0 then eV R 4 else 0 | 13 => if s = .r1c 1 then eV R 4 else 0
        | 14 => if s = .r1c 2 then eV R 4 else 0 | 15 => if s = .r1c 3 then eV R 4 else 0
        | _ => 0
      else 0 := by
  have ha : ∀ k : Fin 3, pVal R (φ.toAlgebraHom (aa (withPin := true) R k)) s u =
      if u = .e then if s = .r1a k then eV R 4 else 0 else 0 := fun k ↦ by
    rw [hφ.a k, predA, val_pSingle_eV (.r1a k) .e s u 4]; split_ifs <;> simp_all
  have hb : ∀ k : Fin 3, pVal R (φ.toAlgebraHom (ab (withPin := true) R k)) s u =
      if u = .e then if s = .r1b k then eV R 4 else 0 else 0 := fun k ↦ by
    rw [hφ.b k, predB, val_pSingle_eV (.r1b k) .e s u 4]; split_ifs <;> simp_all
  have hc : ∀ k : Fin 4, pVal R (φ.toAlgebraHom (ac (withPin := true) R k)) s u =
      if u = .e then if s = .r1c k then eV R 4 else 0 else 0 := fun k ↦ by
    rw [hφ.c k, predC, val_pSingle_eV (.r1c k) .e s u 4]; split_ifs <;> simp_all
  match n with
  | 4 => exact ha 0 | 5 => exact ha 1 | 6 => exact ha 2
  | 8 => exact hb 0 | 9 => exact hb 1 | 10 => exact hb 2
  | 12 => exact hc 0 | 13 => exact hc 1 | 14 => exact hc 2 | 15 => exact hc 3
  | 0 | 1 | 2 | 3 | 7 | 11 | _ + 16 =>
    change TwistEnd.val (p1PredData R D) (φ.toAlgebraHom (0 : pathAlgebra R (P1V true))) s u = if u = .e then 0 else 0
    rw [pφ_zero, pVal_zero, ite_self]

private lemma pt21_in_r1q_zero {R : Type} [CommRing R] {D : PredData R} {H : PredHData R D}
    {φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))} (hφ : PredBasicAgree R D H φ)
    (n : ℕ) (s u : PredIdx) (hs : s = .r1qx ∨ s = .r1qy ∨ s = .r1qr) :
    pVal R (φ.toAlgebraHom (tri2_1In1 (withPin := true) R n)) s u = 0 ∧
    pVal R (φ.toAlgebraHom (tri2_1In2 (withPin := true) R n)) s u = 0 := by
  rw [pt21_in1_val hφ, pt21_in2_val hφ]
  by_cases hu : u = .e
  · rw [ite_eq_left hu, ite_eq_left hu]
    rcases hs with rfl | rfl | rfl <;> constructor <;>
      match n with | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 0 | 1 | 2 | _ + 16 => simp
  · rw [ite_eq_right hu, ite_eq_right hu]; exact ⟨rfl, rfl⟩

private def q2L : Fin 2 → Fin 17 × PredIdx | 0 => (0, .r0qr 0) | 1 => (0, .r0qr 1)
private def q2R : Fin 2 → Fin 17 × PredIdx | 0 => (2, .r1qr) | 1 => (1, .r1qr)
private def q4L : Fin 4 → Fin 17 × PredIdx
  | 0 => (0, .r0q 0) | 1 => (0, .r0q 1) | 2 => (0, .r0q 2) | 3 => (2, .r1qy)
private def q4R : Fin 4 → Fin 17 × PredIdx
  | 0 => (2, .r1qx) | 1 => (1, .r1qx) | 2 => (1, .r1qy) | 3 => (16, .q1)
private def e7L : Fin 7 → Fin 17 × PredIdx
  | 0 => (0, .r0a 0) | 1 => (0, .r0a 1) | 2 => (0, .r0b 0) | 3 => (0, .r0b 1)
  | 4 => (0, .r0c 0) | 5 => (0, .r0c 1) | 6 => (0, .r0c 2)
private def e7R : Fin 7 → Fin 17 × PredIdx
  | 0 => (1, .r1a 1) | 1 => (1, .r1a 2) | 2 => (1, .r1b 1) | 3 => (1, .r1b 2)
  | 4 => (1, .r1c 1) | 5 => (1, .r1c 2) | 6 => (1, .r1c 3)
private def e13L : Fin 13 → Fin 17 × PredIdx
  | 0 => (1, .r1a 0) | 1 => (2, .r1a 0) | 2 => (2, .r1a 1) | 3 => (2, .r1a 2)
  | 4 => (1, .r1b 0) | 5 => (2, .r1b 0) | 6 => (2, .r1b 1) | 7 => (2, .r1b 2)
  | 8 => (1, .r1c 0) | 9 => (2, .r1c 0) | 10 => (2, .r1c 1) | 11 => (2, .r1c 2) | 12 => (2, .r1c 3)
private def e13R (k : Fin 13) : Fin 17 × PredIdx := (⟨3 + k.1, by omega⟩, .e)

private abbrev S21' := { p : Fin 17 × PredIdx // p.2.vert = pt21V p.1 }

private def inv21U : PredIdx → Fin 7 ⊕ Fin 7
  | .r0a k => .inl ⟨k.1, by omega⟩
  | .r0b k => .inl ⟨2 + k.1, by omega⟩
  | .r0c k => .inl ⟨4 + k.1, by omega⟩
  | .r1a k => .inr ⟨k.1 - 1, by omega⟩
  | .r1b k => .inr ⟨2 + (k.1 - 1), by omega⟩
  | .r1c k => .inr ⟨4 + (k.1 - 1), by omega⟩
  | _ => .inl 0

private def equiv21U :
    Fin 7 ⊕ Fin 7 ≃ { p : { q : S21' // isPredQ q.1.2 = false } // isPredEUp p.1.1 = true } where
  toFun
    | .inl k => ⟨⟨⟨e7L k, by fin_cases k <;> rfl⟩, by fin_cases k <;> rfl⟩, by fin_cases k <;> rfl⟩
    | .inr k => ⟨⟨⟨e7R k, by fin_cases k <;> rfl⟩, by fin_cases k <;> rfl⟩, by fin_cases k <;> rfl⟩
  invFun p := inv21U p.1.1.1.2
  left_inv | .inl k | .inr k => by fin_cases k <;> rfl
  right_inv := fun ⟨⟨⟨⟨a, s⟩, _⟩, _⟩, hsu⟩ ↦ by
    have ha : a = ⟨0, by decide⟩ ∨ a = ⟨1, by decide⟩ := by
      cases h : a.1 with
      | zero => exact Or.inl (Fin.ext h)
      | succ n => cases n with
        | zero => exact Or.inr (Fin.ext h)
        | succ _ => simp [isPredEUp, h] at hsu
    rcases ha with rfl | rfl
    · cases s with
      | r0a k => fin_cases k <;> rfl
      | r0b k => fin_cases k <;> rfl
      | r0c k => fin_cases k <;> rfl
      | _ => simp [isPredEUp] at hsu
    · cases s with
      | r1a k => fin_cases k; (simp [isPredEUp] at hsu); rfl; rfl
      | r1b k => fin_cases k; (simp [isPredEUp] at hsu); rfl; rfl
      | r1c k => fin_cases k; (simp [isPredEUp] at hsu); rfl; rfl; rfl
      | _ => simp [isPredEUp] at hsu

private lemma pt21V_eq2 (a : Fin 17) (h : (2 : Fin 8) = pt21V a) : a = ⟨0, by decide⟩ := by
  fin_cases a <;> first | rfl | exact absurd h (by decide)
private lemma pt21V_eq3 (a : Fin 17) (h : (3 : Fin 8) = pt21V a) :
    a = ⟨1, by decide⟩ ∨ a = ⟨2, by decide⟩ := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h (by decide)
private lemma pt21V_eq4 (a : Fin 17) (h : (4 : Fin 8) = pt21V a) : 3 ≤ a.1 ∧ a.1 ≤ 15 := by
  fin_cases a <;> first | decide | exact absurd h (by decide)
private lemma pt21V_eq7 (a : Fin 17) (h : (7 : Fin 8) = pt21V a) : a = ⟨16, by decide⟩ := by
  fin_cases a <;> first | rfl | exact absurd h (by decide)

private def inv21B (a : Fin 17) : PredIdx → Fin 13 ⊕ Fin 13
  | .r1a k => if a.1 = 1 then .inl 0 else .inl ⟨1 + k.1, by omega⟩
  | .r1b k => if a.1 = 1 then .inl 4 else .inl ⟨5 + k.1, by omega⟩
  | .r1c k => if a.1 = 1 then .inl 8 else .inl ⟨9 + k.1, by omega⟩
  | .e => if h : 3 ≤ a.1 ∧ a.1 ≤ 15 then .inr ⟨a.1 - 3, by omega⟩ else .inl 0
  | _ => .inl 0

private lemma e13L_li (k : Fin 13) : inv21B (e13L k).1 (e13L k).2 = .inl k := by
  fin_cases k <;> rfl

private lemma e13R_li (k : Fin 13) : inv21B (e13R k).1 (e13R k).2 = .inr k := by
  have hk : 3 ≤ 3 + k.1 ∧ 3 + k.1 ≤ 15 := by omega
  simp [inv21B, e13R, hk]

private lemma e13L_v (k : Fin 13) : (e13L k).2.vert = pt21V (e13L k).1 := by fin_cases k <;> rfl
private lemma e13L_q (k : Fin 13) : isPredQ (e13L k).2 = false := by fin_cases k <;> rfl
private lemma e13L_u (k : Fin 13) : ¬ isPredEUp (e13L k) = true := by fin_cases k <;> decide

private lemma e13R_v (k : Fin 13) : (e13R k).2.vert = pt21V (e13R k).1 := by
  dsimp [e13R, PredIdx.vert, pt21V]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma e13R_u (k : Fin 13) : ¬ isPredEUp (e13R k) = true := by simp [e13R, isPredEUp]

private def equiv21B :
    Fin 13 ⊕ Fin 13 ≃ { p : { q : S21' // isPredQ q.1.2 = false } // ¬ isPredEUp p.1.1 = true } where
  toFun
    | .inl k => ⟨⟨⟨e13L k, e13L_v k⟩, e13L_q k⟩, e13L_u k⟩
    | .inr k => ⟨⟨⟨e13R k, e13R_v k⟩, rfl⟩, e13R_u k⟩
  invFun p := inv21B p.1.1.1.1 p.1.1.1.2
  left_inv
    | .inl k => e13L_li k
    | .inr k => e13R_li k
  right_inv := fun ⟨⟨⟨⟨a, s⟩, hsa⟩, hsq⟩, hsu⟩ ↦ by
    have hv := hsa; dsimp only at hv
    cases s with
    | r1a k =>
      rcases pt21V_eq3 a hv with rfl | rfl
      · fin_cases k; rfl; (simp [isPredEUp] at hsu); (simp [isPredEUp] at hsu)
      · fin_cases k <;> rfl
    | r1b k =>
      rcases pt21V_eq3 a hv with rfl | rfl
      · fin_cases k; rfl; (simp [isPredEUp] at hsu); (simp [isPredEUp] at hsu)
      · fin_cases k <;> rfl
    | r1c k =>
      rcases pt21V_eq3 a hv with rfl | rfl
      · fin_cases k; rfl; (simp [isPredEUp] at hsu); (simp [isPredEUp] at hsu); (simp [isPredEUp] at hsu)
      · fin_cases k <;> rfl
    | e =>
      have hm := pt21V_eq4 a hv
      exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext (Fin.ext (by simp [inv21B, e13R, hm])) (by simp [inv21B, e13R, hm]))))
    | r0a _ | r0b _ | r0c _ =>
      have := pt21V_eq2 a hv; subst this; simp [isPredEUp] at hsu
    | r0q _ | r0qr _ | r1qx | r1qy | r1qr | q1 => simp [isPredQ] at hsq
    | _ => exfalso; fin_cases a <;> simp [PredIdx.vert, pt21V] at hv

private def inv21Q4 (a : Fin 17) : PredIdx → Fin 4 ⊕ Fin 4
  | .r0q k => .inl ⟨k.1, by omega⟩
  | .r1qx => if a.1 = 2 then .inr 0 else .inr 1
  | .r1qy => if a.1 = 2 then .inl 3 else .inr 2
  | .q1 => .inr 3
  | _ => .inl 0

private def equiv21Q4 :
    Fin 4 ⊕ Fin 4 ≃ { p : { q : S21' // ¬ isPredQ q.1.2 = false } // isPredQr p.1.1.2 = false } where
  toFun
    | .inl k => ⟨⟨⟨q4L k, by fin_cases k <;> rfl⟩, by fin_cases k <;> decide⟩, by fin_cases k <;> rfl⟩
    | .inr k => ⟨⟨⟨q4R k, by fin_cases k <;> rfl⟩, by fin_cases k <;> decide⟩, by fin_cases k <;> rfl⟩
  invFun p := inv21Q4 p.1.1.1.1 p.1.1.1.2
  left_inv | .inl k | .inr k => by fin_cases k <;> rfl
  right_inv := fun ⟨⟨⟨⟨a, s⟩, hsa⟩, hsq⟩, hqr⟩ ↦ by
    have hv := hsa; dsimp only at hv
    cases s with
    | r0q k => have := pt21V_eq2 a hv; subst this; fin_cases k <;> rfl
    | r1qx => rcases pt21V_eq3 a hv with rfl | rfl <;> rfl
    | r1qy => rcases pt21V_eq3 a hv with rfl | rfl <;> rfl
    | q1 => have := pt21V_eq7 a hv; subst this; rfl
    | r0qr _ | r1qr => simp [isPredQr] at hqr
    | _ => simp [isPredQ] at hsq

private def inv21Q2 (a : Fin 17) : PredIdx → Fin 2 ⊕ Fin 2
  | .r0qr k => .inl k
  | .r1qr => if a.1 = 2 then .inr 0 else .inr 1
  | _ => .inl 0

private def equiv21Q2 :
    Fin 2 ⊕ Fin 2 ≃ { p : { q : S21' // ¬ isPredQ q.1.2 = false } // ¬ isPredQr p.1.1.2 = false } where
  toFun
    | .inl k => ⟨⟨⟨q2L k, by fin_cases k <;> rfl⟩, by fin_cases k <;> decide⟩, by fin_cases k <;> decide⟩
    | .inr k => ⟨⟨⟨q2R k, by fin_cases k <;> rfl⟩, by fin_cases k <;> decide⟩, by fin_cases k <;> decide⟩
  invFun p := inv21Q2 p.1.1.1.1 p.1.1.1.2
  left_inv | .inl k | .inr k => by fin_cases k <;> rfl
  right_inv := fun ⟨⟨⟨⟨a, s⟩, hsa⟩, _⟩, hqr⟩ ↦ by
    have hv := hsa; dsimp only at hv
    cases s with
    | r0qr k => have := pt21V_eq2 a hv; subst this; fin_cases k <;> rfl
    | r1qr => rcases pt21V_eq3 a hv with rfl | rfl <;> rfl
    | _ => simp [isPredQr] at hqr

private abbrev S21 (R : Type) [CommRing R] :=
  { p : Fin 17 × PredIdx // p.2.vert = ptV (p1TestTri2_1 R true) p.1 }

set_option maxHeartbeats 400000 in
/-- Test 8 (`tri2_1`): splits into `qr` (2 pairs), `q + q1` (4 pairs), `E`-upper (7 pairs),
and `E`-lower (13 pairs), each closed by `isAcyclic_pairMatch`. -/
theorem predTestTri2_1_acyclic (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)
    (φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D)))
    (hv : P1PredDiagVertexMap R D φ) (hφ : PredBasicAgree R D H φ) :
    IsAcyclic (p1PredInduceSub R D φ hv (p1TestTri2_1 R true)) := by
  let t := p1TestTri2_1 R true
  let T := p1PredInduceSub R D φ hv t
  have hv_eq : ∀ a : Fin 17, ptV t a = pt21V a := fun _ ↦ rfl
  have hrel2_x : predRel2 R D * predXQ R D = pSingle R .r1qx .q1 (eV R 6) := by
    unfold predRel2 predXQ; simp [add_mul, pSingle_mul, eV_idem]
  have hrel2_y : predRel2 R D * predYQ R D = pSingle R .r1qy .q1 (eV R 6) := by
    unfold predRel2 predYQ; simp [add_mul, pSingle_mul, eV_idem]
  have hQ_to_E : ∀ j i : S21 R, isPredQ i.1.2 = false → ¬ isPredQ j.1.2 = false → T.δ j i = 0 := by
    rintro ⟨⟨a, s⟩, hsa⟩ ⟨⟨b, u⟩, hub⟩ hu hs
    have hsq : isPredQ s = true := by cases h : isPredQ s <;> simp_all
    rw [hv_eq] at hsa hub
    by_cases hgt : b.1 < a.1
    · exact pInd_δ_gt_b (Nat.blt_eq.mpr hgt)
    by_cases heq : a = b
    · subst heq; refine pInd_δ_eq_zero rfl ?_
      cases s with
      | r0q _ | r1qx | r1qy =>
        by_cases huv : u.wt = 0
        · exact p1PredDelta_in_wt0 R D u huv _
        · rw [← hsa] at hub; cases u <;> simp [PredIdx.wt, isPredQ, PredIdx.vert] at huv hu hub
      | r0qr _ | r1qr =>
        by_contra hne; have := p1PredDelta_wt R D _ u hne; cases u <;> simp [PredIdx.wt] at this
      | q1 => exact p1PredDelta_out_zero R D _ (by simp) _
      | _ => simp [isPredQ] at hsq
    refine (pInd_δ_ne heq).trans ?_
    change TwistEnd.val (p1PredData R D) (φ.toAlgebraHom (tri2_1Del R a b)) s u = 0
    cases s with
    | q1 =>
      have ha16 : a.1 = 16 := by simp [PredIdx.vert, pt21V] at hsa; split_ifs at hsa <;> omega
      have := b.2; exfalso; omega
    | r0q k | r0qr k =>
      have ha0 : a.1 = 0 := by simp [PredIdx.vert, pt21V] at hsa; split_ifs at hsa <;> omega
      by_cases hb1 : b.1 = 1
      · rw [show tri2_1Del R a b = yR R by unfold tri2_1Del; simp [ha0, hb1], hφ.yR]
        change pVal R (predYR R D) _ u = 0; rw [val_predYR_eq D _ u hsq]
        cases u <;> simp [isPredQ] at hu ⊢
      by_cases hb2 : b.1 = 2
      · rw [show tri2_1Del R a b = -xR R by unfold tri2_1Del; simp [ha0, hb2], pφ_neg, pVal_neg', hφ.xR]
        change -pVal R (predXR R D) _ u = 0; rw [val_predXR_eq D _ u hsq]
        cases u <;> simp [isPredQ] at hu ⊢
      by_cases hb16 : b.1 = 16
      · rw [show tri2_1Del R a b = -pA R .rel2S rfl by unfold tri2_1Del; simp [ha0, hb16],
          pφ_neg, hφ.rel2S, neg_zero, pVal_zero]
      · have hbm : 3 ≤ b.1 ∧ b.1 ≤ 15 := by
          have := b.2; have : b.1 ≠ 0 := fun h ↦ heq (Fin.ext (ha0.trans h.symm)); omega
        rw [show tri2_1Del R a b = tri2_1In0 R b.1 by unfold tri2_1Del; simp [ha0, hbm.1, hbm.2, hb1, hb2, hb16],
          pt21_in0_zero hφ, pVal_zero]
    | r1qx | r1qy | r1qr =>
      have ha12 : a.1 = 1 ∨ a.1 = 2 := by simp [PredIdx.vert, pt21V] at hsa; split_ifs at hsa <;> omega
      have hb16 : b.1 ≠ 16 := by intro h; simp [pt21V, h] at hub; cases u <;> simp [PredIdx.vert, isPredQ] at hub hu
      rcases ha12 with ha1 | ha2
      · by_cases hb2 : b.1 = 2
        · rw [show tri2_1Del R a b = 0 by unfold tri2_1Del; simp [ha1, hb2], pφ_zero, pVal_zero]
        · have hbm : 3 ≤ b.1 ∧ b.1 ≤ 15 := by
            have := b.2; have : b.1 ≠ 1 := fun h ↦ heq (Fin.ext (ha1.trans h.symm)); omega
          rw [show tri2_1Del R a b = tri2_1In1 R b.1 by unfold tri2_1Del; simp [ha1, hbm.1, hbm.2, hb16]]
          exact (pt21_in_r1q_zero hφ b.1 _ u (by simp)).1
      · have hbm : 3 ≤ b.1 ∧ b.1 ≤ 15 := by
          have := b.2; have : b.1 ≠ 2 := fun h ↦ heq (Fin.ext (ha2.trans h.symm)); omega
        rw [show tri2_1Del R a b = tri2_1In2 R b.1 by unfold tri2_1Del; simp [ha2, hbm.1, hbm.2, hb16]]
        exact (pt21_in_r1q_zero hφ b.1 _ u (by simp)).2
    | _ => simp [isPredQ] at hsq
  refine isAcyclic_of_split T (fun p ↦ isPredQ p.1.2 = false) hQ_to_E ?_ ?_
  · -- Subcomplex `E` (40 gens): split into `U` (7 pairs) and `B` (13 pairs)
    let TE := subBy T (fun p ↦ isPredQ p.1.2 = false) hQ_to_E
    have hB_to_U : ∀ j i : { p : S21 R // isPredQ p.1.2 = false },
        isPredEUp i.1.1 = true → ¬ isPredEUp j.1.1 = true → TE.δ j i = 0 := by
      rintro ⟨⟨⟨a, s⟩, hsa⟩, hsq⟩ ⟨⟨⟨b, u⟩, hub⟩, huq⟩ hui hju
      change T.δ ⟨(a, s), hsa⟩ ⟨(b, u), hub⟩ = 0
      rw [hv_eq] at hsa hub
      by_cases hgt : b.1 < a.1
      · exact pInd_δ_gt_b (Nat.blt_eq.mpr hgt)
      by_cases heq : a = b
      · subst heq; refine pInd_δ_eq_zero rfl ?_
        cases s with
        | r0a _ | r0b _ | r0c _ =>
          have : a.1 = 0 := by simp [PredIdx.vert, pt21V] at hsa; split_ifs at hsa <;> omega
          simp [isPredEUp, this] at hju
        | r1a _ | r1b _ | r1c _ | e =>
          by_cases huv : u.wt = 0
          · exact p1PredDelta_in_wt0 R D u huv _
          · cases u <;> simp [PredIdx.wt, isPredEUp] at huv hui
        | _ => simp [isPredQ] at hsq <;> (simp [PredIdx.vert, pt21V] at hsa; split_ifs at hsa <;> omega)
      · have ha0 : a.1 ≠ 0 := by
          intro h; simp [pt21V, h] at hsa; cases s <;> simp [PredIdx.vert, isPredQ, isPredEUp, h] at hsa hsq hju
        have hb01 : b.1 = 0 ∨ b.1 = 1 := by
          cases hb : b.1 with | zero => exact Or.inl rfl | succ n => cases n with | zero => exact Or.inr rfl | succ m => simp [isPredEUp, hb] at hui
        omega
    refine isAcyclic_of_split TE (fun p ↦ isPredEUp p.1.1 = true) hB_to_U ?_ ?_
    · -- `U` (7 pairs via `predYR`)
      let eU : Fin 7 ⊕ Fin 7 ≃ { p : { q : S21 R // isPredQ q.1.2 = false } // isPredEUp p.1.1 = true } := equiv21U
      refine isAcyclic_of_reindex' eU (isAcyclic_pairMatch _ (fun _ ↦ 1) ?_ ?_ ?_ ?_)
      · intro k; fin_cases k <;> rfl
      · intro k; fin_cases k <;> rfl
      · intro k m; exact pInd_δ_gt_b (hv := hv) (t := t) (Nat.blt_eq.mpr (by
          have hk : (e7R k).1.1 = 1 := by fin_cases k <;> rfl
          have hm : (e7L m).1.1 = 0 := by fin_cases m <;> rfl
          change (e7L m).1.1 < (e7R k).1.1; omega))
      · intro k m; dsimp only [reindex, subBy, quotBy, eU, equiv21U, Equiv.coe_fn_mk, TE, T]
        refine (pInd_δ_ne (by
          intro h; have h' : (e7L k).1.1 = (e7R m).1.1 := congrArg Fin.val h
          have hk : (e7L k).1.1 = 0 := by fin_cases k <;> rfl
          have hm : (e7R m).1.1 = 1 := by fin_cases m <;> rfl
          omega)).trans ?_
        have hdel : ptDel t (e7L k).1 (e7R m).1 = yR R := by
          have hk : (e7L k).1.1 = 0 := by fin_cases k <;> rfl
          have hm : (e7R m).1.1 = 1 := by fin_cases m <;> rfl
          change tri2_1Del R _ _ = yR R; unfold tri2_1Del; simp [hk, hm]
        change pVal R (φ.toAlgebraHom (ptDel t (e7L k).1 (e7R m).1)) (e7L k).2 (e7R m).2 = _
        rw [hdel, hφ.yR, val_predYR_E D _ _ (by fin_cases k <;> rfl) (by fin_cases k <;> rfl)]
        fin_cases k <;> fin_cases m <;> dsimp only [e7L, e7R] <;>
          first | (rw [ite_eq_left (by decide), ite_eq_left (by decide)]; exact (one_zsmul _).symm)
                | (rw [ite_eq_right (by decide), ite_eq_right (by decide)])
                | (rw [ite_eq_right (by decide)])
    · -- `B` (13 pairs via `predA/B/C`)
      let eB : Fin 13 ⊕ Fin 13 ≃ { p : { q : S21 R // isPredQ q.1.2 = false } // ¬ isPredEUp p.1.1 = true } := equiv21B
      refine isAcyclic_of_reindex' eB (isAcyclic_pairMatch _ (fun _ ↦ 1) ?_ ?_ ?_ ?_)
      · intro k; fin_cases k <;> rfl
      · intro k; fin_cases k <;> rfl
      · intro k m; exact pInd_δ_gt_b (hv := hv) (t := t) (Nat.blt_eq.mpr (by
          have hk : 3 ≤ (e13R k).1.1 := by dsimp [e13R]; omega
          have hm : (e13L m).1.1 ≤ 2 := by fin_cases m <;> decide
          change (e13L m).1.1 < (e13R k).1.1; omega))
      · intro k m; dsimp only [reindex, subBy, quotBy, eB, equiv21B, Equiv.coe_fn_mk, TE, T]
        refine (pInd_δ_ne (by
          intro h; have h' : (e13L k).1.1 = (e13R m).1.1 := congrArg Fin.val h
          have hk : (e13L k).1.1 ≤ 2 := by fin_cases k <;> decide
          have hm : 3 ≤ (e13R m).1.1 := by dsimp [e13R]; omega
          omega)).trans ?_
        have hm3 : 3 ≤ 3 + m.1 ∧ 3 + m.1 ≤ 15 := by omega
        have hd1 : tri2_1Del (withPin := true) R 1 (e13R m).1 = tri2_1In1 R (3 + m.1) := by
          unfold tri2_1Del; dsimp [e13R]; simp [hm3.1, hm3.2, show 3 + m.1 ≠ 16 by omega]
        have hd2 : tri2_1Del (withPin := true) R 2 (e13R m).1 = tri2_1In2 R (3 + m.1) := by
          unfold tri2_1Del; dsimp [e13R]; simp [hm3.1, hm3.2, show 3 + m.1 ≠ 16 by omega]
        fin_cases k
        · change pVal R (φ.toAlgebraHom (tri2_1Del R 1 (e13R m).1)) (.r1a 0) .e = _; rw [hd1, pt21_in1_val hφ]; fin_cases m <;> (simp; try rfl)
        · change pVal R (φ.toAlgebraHom (tri2_1Del R 2 (e13R m).1)) (.r1a 0) .e = _; rw [hd2, pt21_in2_val hφ]; fin_cases m <;> (simp; try rfl)
        · change pVal R (φ.toAlgebraHom (tri2_1Del R 2 (e13R m).1)) (.r1a 1) .e = _; rw [hd2, pt21_in2_val hφ]; fin_cases m <;> (simp; try rfl)
        · change pVal R (φ.toAlgebraHom (tri2_1Del R 2 (e13R m).1)) (.r1a 2) .e = _; rw [hd2, pt21_in2_val hφ]; fin_cases m <;> (simp; try rfl)
        · change pVal R (φ.toAlgebraHom (tri2_1Del R 1 (e13R m).1)) (.r1b 0) .e = _; rw [hd1, pt21_in1_val hφ]; fin_cases m <;> (simp; try rfl)
        · change pVal R (φ.toAlgebraHom (tri2_1Del R 2 (e13R m).1)) (.r1b 0) .e = _; rw [hd2, pt21_in2_val hφ]; fin_cases m <;> (simp; try rfl)
        · change pVal R (φ.toAlgebraHom (tri2_1Del R 2 (e13R m).1)) (.r1b 1) .e = _; rw [hd2, pt21_in2_val hφ]; fin_cases m <;> (simp; try rfl)
        · change pVal R (φ.toAlgebraHom (tri2_1Del R 2 (e13R m).1)) (.r1b 2) .e = _; rw [hd2, pt21_in2_val hφ]; fin_cases m <;> (simp; try rfl)
        · change pVal R (φ.toAlgebraHom (tri2_1Del R 1 (e13R m).1)) (.r1c 0) .e = _; rw [hd1, pt21_in1_val hφ]; fin_cases m <;> (simp; try rfl)
        · change pVal R (φ.toAlgebraHom (tri2_1Del R 2 (e13R m).1)) (.r1c 0) .e = _; rw [hd2, pt21_in2_val hφ]; fin_cases m <;> (simp; try rfl)
        · change pVal R (φ.toAlgebraHom (tri2_1Del R 2 (e13R m).1)) (.r1c 1) .e = _; rw [hd2, pt21_in2_val hφ]; fin_cases m <;> (simp; try rfl)
        · change pVal R (φ.toAlgebraHom (tri2_1Del R 2 (e13R m).1)) (.r1c 2) .e = _; rw [hd2, pt21_in2_val hφ]; fin_cases m <;> (simp; try rfl)
        · change pVal R (φ.toAlgebraHom (tri2_1Del R 2 (e13R m).1)) (.r1c 3) .e = _; rw [hd2, pt21_in2_val hφ]; fin_cases m <;> (simp; try rfl)
  · -- Quotient `Q` (12 gens): split into `q + q1` (4 pairs) and `qr` (2 pairs)
    let TQ := quotBy T (fun p ↦ isPredQ p.1.2 = false) hQ_to_E
    have hQr_to_Q : ∀ j i : { p : S21 R // ¬ isPredQ p.1.2 = false },
        isPredQr i.1.1.2 = false → ¬ isPredQr j.1.1.2 = false → TQ.δ j i = 0 := by
      rintro ⟨⟨⟨a, s⟩, hsa⟩, hsq⟩ ⟨⟨⟨b, u⟩, hub⟩, huq⟩ hui hju
      change T.δ ⟨(a, s), hsa⟩ ⟨(b, u), hub⟩ = 0
      rw [hv_eq] at hsa hub
      by_cases hgt : b.1 < a.1
      · exact pInd_δ_gt_b (Nat.blt_eq.mpr hgt)
      by_cases heq : a = b
      · subst heq; refine pInd_δ_eq_zero rfl ?_
        cases s with
        | r0qr _ | r1qr =>
          by_contra hne; have := p1PredDelta_wt R D _ u hne; cases u <;> simp [PredIdx.wt] at this
        | _ => simp [isPredQr] at hju
      refine (pInd_δ_ne heq).trans ?_
      change TwistEnd.val (p1PredData R D) (φ.toAlgebraHom (tri2_1Del R a b)) s u = 0
      have hsq' : isPredQ s = true := by cases h : isPredQ s <;> simp_all
      cases s with
      | r0qr _ =>
        have ha0 : a.1 = 0 := by simp [PredIdx.vert, pt21V] at hsa; split_ifs at hsa <;> omega
        by_cases hb1 : b.1 = 1
        · rw [show tri2_1Del R a b = yR R by unfold tri2_1Del; simp [ha0, hb1], hφ.yR]
          change pVal R (predYR R D) _ u = 0; rw [val_predYR_eq D _ u hsq']
          cases u <;> simp [isPredQr] at hui ⊢
        by_cases hb2 : b.1 = 2
        · rw [show tri2_1Del R a b = -xR R by unfold tri2_1Del; simp [ha0, hb2], pφ_neg, pVal_neg', hφ.xR]
          change -pVal R (predXR R D) _ u = 0; rw [val_predXR_eq D _ u hsq']
          cases u <;> simp [isPredQr] at hui ⊢
        by_cases hb16 : b.1 = 16
        · rw [show tri2_1Del R a b = -pA R .rel2S rfl by unfold tri2_1Del; simp [ha0, hb16], pφ_neg, hφ.rel2S, neg_zero, pVal_zero]
        · have hbm : 3 ≤ b.1 ∧ b.1 ≤ 15 := by have := b.2; have : b.1 ≠ 0 := fun h ↦ heq (Fin.ext (ha0.trans h.symm)); omega
          rw [show tri2_1Del R a b = tri2_1In0 R b.1 by unfold tri2_1Del; simp [ha0, hbm.1, hbm.2, hb1, hb2, hb16], pt21_in0_zero hφ, pVal_zero]
      | r1qr =>
        have ha12 : a.1 = 1 ∨ a.1 = 2 := by simp [PredIdx.vert, pt21V] at hsa; split_ifs at hsa <;> omega
        rcases ha12 with ha1 | ha2
        · by_cases hb2 : b.1 = 2
          · rw [show tri2_1Del R a b = 0 by unfold tri2_1Del; simp [ha1, hb2], pφ_zero, pVal_zero]
          by_cases hb16 : b.1 = 16
          · rw [show tri2_1Del R a b = -(ar2 R * xQ R) by unfold tri2_1Del; simp [ha1, hb16], pφ_neg, pφ_mul, hφ.rel2, hφ.xQ]
            change pVal R (-(predRel2 R D * predXQ R D)) .r1qr u = 0; rw [hrel2_x]
            change -pVal R (pSingle R .r1qx .q1 (eV R 6)) .r1qr u = 0; rw [val_pSingle]; simp
          · have hbm : 3 ≤ b.1 ∧ b.1 ≤ 15 := by have := b.2; have : b.1 ≠ 1 := fun h ↦ heq (Fin.ext (ha1.trans h.symm)); omega
            rw [show tri2_1Del R a b = tri2_1In1 R b.1 by unfold tri2_1Del; simp [ha1, hbm.1, hbm.2, hb16]]
            exact (pt21_in_r1q_zero hφ b.1 .r1qr u (by simp)).1
        · by_cases hb16 : b.1 = 16
          · rw [show tri2_1Del R a b = -(ar2 R * yQ R) + tri2_1Corr2 R by unfold tri2_1Del; simp [ha2, hb16],
              pφ_add, pφ_neg, pφ_mul, hφ.rel2, hφ.yQ, pt21_corr2_zero hφ, add_zero]
            change pVal R (-(predRel2 R D * predYQ R D)) .r1qr u = 0; rw [hrel2_y]
            change -pVal R (pSingle R .r1qy .q1 (eV R 6)) .r1qr u = 0; rw [val_pSingle]; simp
          · have hbm : 3 ≤ b.1 ∧ b.1 ≤ 15 := by have := b.2; have : b.1 ≠ 2 := fun h ↦ heq (Fin.ext (ha2.trans h.symm)); omega
            rw [show tri2_1Del R a b = tri2_1In2 R b.1 by unfold tri2_1Del; simp [ha2, hbm.1, hbm.2, hb16]]
            exact (pt21_in_r1q_zero hφ b.1 .r1qr u (by simp)).2
      | _ => simp [isPredQr] at hju
    refine isAcyclic_of_split TQ (fun p ↦ isPredQr p.1.1.2 = false) hQr_to_Q ?_ ?_
    · -- `q + q1` (4 pairs, signs `![-1, 1, 1, -1]`)
      let eQ4 : Fin 4 ⊕ Fin 4 ≃ { p : { q : S21 R // ¬ isPredQ q.1.2 = false } // isPredQr p.1.1.2 = false } := equiv21Q4
      refine isAcyclic_of_reindex' eQ4 (isAcyclic_pairMatch _ ![-1, 1, 1, -1] ?_ ?_ ?_ ?_)
      · intro k; fin_cases k <;> rfl
      · intro k; fin_cases k <;> rfl
      · intro k m; dsimp only [reindex, subBy, quotBy, TQ, T]
        fin_cases k <;> fin_cases m
        all_goals first | exact pInd_δ_gt_b (hv := hv) (t := t) rfl | exact pInd_δ_eq_zero (hv := hv) (t := t) rfl rfl | exact pInd_δ_zero_b (hv := hv) (t := t) rfl rfl
      · intro k m; dsimp only [reindex, subBy, quotBy, TQ, T]
        by_cases hkm : k = 3 ∧ m = 0
        · rcases hkm with ⟨rfl, rfl⟩
          refine (pInd_δ_eq_zero (hv := hv) (t := t) (p := (eQ4 (.inl 3)).1.1) (q := (eQ4 (.inr 0)).1.1) rfl rfl).trans ?_; simp
        · refine (pInd_δ_ne_b (hv := hv) (t := t) (by fin_cases k <;> fin_cases m <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hkm)).trans ?_
          change pVal R (φ.toAlgebraHom (tri2_1Del (withPin := true) R (q4L k).1 (q4R m).1)) (q4L k).2 (q4R m).2 = _
          fin_cases k <;> fin_cases m <;> try exact absurd ⟨rfl, rfl⟩ hkm
          all_goals dsimp only [q4L, q4R]
          · rw [show tri2_1Del (withPin := true) R 0 2 = -xR R from rfl, pφ_neg, hφ.xR]; change -pVal R (predXR R D) _ _ = _; rw [val_predXR_eq D _ _ rfl]; simp; rfl
          · rw [show tri2_1Del (withPin := true) R 0 1 = yR R from rfl, hφ.yR, val_predYR_eq D _ _ rfl]; simp; rfl
          · rw [show tri2_1Del (withPin := true) R 0 1 = yR R from rfl, hφ.yR, val_predYR_eq D _ _ rfl]; simp; rfl
          · rw [show tri2_1Del (withPin := true) R 0 16 = -pA R .rel2S rfl from rfl, pφ_neg, hφ.rel2S, neg_zero]; change 0 = _; simp
          · rw [show tri2_1Del (withPin := true) R 0 2 = -xR R from rfl, pφ_neg, hφ.xR]; change -pVal R (predXR R D) _ _ = _; rw [val_predXR_eq D _ _ rfl]; simp; rfl
          · rw [show tri2_1Del (withPin := true) R 0 1 = yR R from rfl, hφ.yR, val_predYR_eq D _ _ rfl]; simp; rfl
          · rw [show tri2_1Del (withPin := true) R 0 1 = yR R from rfl, hφ.yR, val_predYR_eq D _ _ rfl]; simp; rfl
          · rw [show tri2_1Del (withPin := true) R 0 16 = -pA R .rel2S rfl from rfl, pφ_neg, hφ.rel2S, neg_zero]; change 0 = _; simp
          · rw [show tri2_1Del (withPin := true) R 0 2 = -xR R from rfl, pφ_neg, hφ.xR]; change -pVal R (predXR R D) _ _ = _; rw [val_predXR_eq D _ _ rfl]; simp; rfl
          · rw [show tri2_1Del (withPin := true) R 0 1 = yR R from rfl, hφ.yR, val_predYR_eq D _ _ rfl]; simp; rfl
          · rw [show tri2_1Del (withPin := true) R 0 1 = yR R from rfl, hφ.yR, val_predYR_eq D _ _ rfl]; simp; rfl
          · rw [show tri2_1Del (withPin := true) R 0 16 = -pA R .rel2S rfl from rfl, pφ_neg, hφ.rel2S, neg_zero]; change 0 = _; simp
          · rw [show tri2_1Del (withPin := true) R 2 1 = 0 from rfl, pφ_zero]; change 0 = _; simp
          · rw [show tri2_1Del (withPin := true) R 2 1 = 0 from rfl, pφ_zero]; change 0 = _; simp
          · rw [show tri2_1Del (withPin := true) R 2 16 = -(ar2 R * yQ R) + tri2_1Corr2 R from rfl,
              pφ_add, pφ_neg, pφ_mul, hφ.rel2, hφ.yQ, pt21_corr2_zero hφ, add_zero]
            change pVal R (-(predRel2 R D * predYQ R D)) .r1qy .q1 = _; rw [hrel2_y]
            change -pVal R (pSingle R .r1qy .q1 (eV R 6)) .r1qy .q1 = _
            rw [val_pSingle_eV .r1qy .q1 .r1qy .q1 6]; simp; rfl
    · -- `qr` (2 pairs, signs `![-1, 1]`)
      let eQ2 : Fin 2 ⊕ Fin 2 ≃ { p : { q : S21 R // ¬ isPredQ q.1.2 = false } // ¬ isPredQr p.1.1.2 = false } := equiv21Q2
      refine isAcyclic_of_reindex' eQ2 (isAcyclic_pairMatch _ ![-1, 1] ?_ ?_ ?_ ?_)
      · intro k; fin_cases k <;> rfl
      · intro k; fin_cases k <;> rfl
      · intro k m; fin_cases k <;> fin_cases m <;> exact pInd_δ_gt_b (hv := hv) (t := t) rfl
      · intro k m; dsimp only [reindex, subBy, quotBy, TQ, T]
        refine (pInd_δ_ne_b (hv := hv) (t := t) (by fin_cases k <;> fin_cases m <;> rfl)).trans ?_
        change pVal R (φ.toAlgebraHom (tri2_1Del (withPin := true) R (q2L k).1 (q2R m).1)) (q2L k).2 (q2R m).2 = _
        fin_cases k <;> fin_cases m <;> dsimp only [q2L, q2R]
        · rw [show tri2_1Del (withPin := true) R 0 2 = -xR R from rfl, pφ_neg, hφ.xR]; change -pVal R (predXR R D) _ _ = _; rw [val_predXR_eq D _ _ rfl]; simp; rfl
        · rw [show tri2_1Del (withPin := true) R 0 1 = yR R from rfl, hφ.yR, val_predYR_eq D _ _ rfl]; simp; rfl
        · rw [show tri2_1Del (withPin := true) R 0 2 = -xR R from rfl, pφ_neg, hφ.xR]; change -pVal R (predXR R D) _ _ = _; rw [val_predXR_eq D _ _ rfl]; simp; rfl
        · rw [show tri2_1Del (withPin := true) R 0 1 = yR R from rfl, hφ.yR, val_predYR_eq D _ _ rfl]; simp; rfl

end Tri21

end IntegralARC.ProjectiveLine
