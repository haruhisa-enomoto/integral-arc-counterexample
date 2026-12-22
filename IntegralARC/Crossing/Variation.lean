/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.DerivedHom

/-! # The variation triangle for the crossing

Project the crossing algebra onto the square-zero extension. The triangle
resolves the inflated graph module by two induced modules.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TauCeti TauCeti.PathAlgebra MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Kernel hiding GradedComplex
open IntegralARC.Lift IntegralARC.Line IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.Env IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
open IntegralARC.BaseChange
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

attribute [local instance 10000] altAlgModHigh altModModHigh

/-! ## Section 2: The DGA projection `crossingProjTheta : B → C⟨θ⟩` -/

section ProjTheta

variable (k : Type) [Field k]

lemma psOmega_eq_omegaEmb_etaEta :
    psOmega k = omegaEmb k ⟨p1EtaEta k, p1EtaEta_mem k⟩ := by
  have h12 : (aaOf k (p1Eta k ⊗ₜ[k] (1 : (p1PinFD k).toDGA.A))) *
      (aaOf k ((1 : (p1PinFD k).toDGA.A) ⊗ₜ[k] p1Eta k)) = p1EtaEta k := by
    have h := gradedTensor_tmul_mul_tmul k (p1Eta k)
      ⟨1, SetLike.GradedOne.one_mem⟩ ⟨1, SetLike.GradedOne.one_mem⟩ (p1Eta k)
    refine h.trans ?_
    rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, mul_one, one_mul]; rfl
  have h21 : (aaOf k ((1 : (p1PinFD k).toDGA.A) ⊗ₜ[k] p1Eta k)) *
      (aaOf k (p1Eta k ⊗ₜ[k] (1 : (p1PinFD k).toDGA.A))) = -p1EtaEta k := by
    have h := gradedTensor_tmul_mul_tmul k (1 : (p1PinFD k).toDGA.A)
      ⟨p1Eta k, p1Eta_mem_grading k⟩ ⟨p1Eta k, p1Eta_mem_grading k⟩ (1 : (p1PinFD k).toDGA.A)
    refine h.trans ?_
    simp only [mul_neg, mul_one, one_mul, neg_neg, Int.negOnePow_one, Units.val_neg, Units.val_one,
      neg_one_zsmul]; rfl
  change psEta2Aux k * psEta1Aux k + psEta1Aux k * psEta2Aux k =
    omegaEmb k ⟨p1EtaEta k, p1EtaEta_mem k⟩
  apply PSAlg.ext_val
  · simp [omegaEmb, psEta1Aux, psEta2Aux]
  · simp [omegaEmb, psEta1Aux, psEta2Aux]
  · simp [omegaEmb, psEta1Aux, psEta2Aux]
  · simp only [PSAlg.add_u12, PSAlg.mul_u12_val, psEta1Aux, psEta2Aux, omegaEmb,
      Submodule.coe_add, ZeroMemClass.coe_zero, mul_zero, add_zero, zero_add]
    exact h12
  · simp only [PSAlg.add_u21, PSAlg.mul_u21_val, psEta1Aux, psEta2Aux, omegaEmb,
      Submodule.coe_add, Submodule.coe_neg, ZeroMemClass.coe_zero, mul_zero, add_zero, zero_add]
    exact h21

abbrev psVal (c : (puncturedSquareFD k).toDGA.A) : PSAlg k := c

lemma psVal_add_d0 (a b : (puncturedSquareFD k).toDGA.A) :
    (psVal k (a + b)).d0.1 = (psVal k a).d0.1 + (psVal k b).d0.1 := rfl

lemma psVal_smul_d0 (r : k) (a : (puncturedSquareFD k).toDGA.A) :
    (psVal k (r • a)).d0.1 = r • (psVal k a).d0.1 := rfl

lemma psVal_mul_d0 (a b : (puncturedSquareFD k).toDGA.A) :
    (psVal k (a * b)).d0.1 = (psVal k a).d0.1 * (psVal k b).d0.1 := rfl

/-- Sandwich map `Env.E C →ₗ[k] aaSub k true true` sending `pt c₁ c₂ ↦ c₁.d0 * (η ⊗ η) * c₂.d0`. -/
def envThetaSandwich : (E (puncturedSquareFD k).toDGA).A →ₗ[k] aaSub k true true :=
  let C := (puncturedSquareFD k).toDGA
  liftE C
    { toFun := fun c₁ ↦
        { toFun := fun c₂ ↦
            ⟨(psVal k c₁).d0.1 * p1EtaEta k * (psVal k c₂).d0.1,
             aaSub_mul_tt_ff k (aaSub_mul_ff_tt k (psVal k c₁).d0.2 (p1EtaEta_mem k))
               (psVal k c₂).d0.2⟩
          map_add' := fun a b ↦ Subtype.ext (by
            change (psVal k c₁).d0.1 * p1EtaEta k * (psVal k (a + b)).d0.1 = _
            rw [psVal_add_d0, mul_add]; rfl)
          map_smul' := fun r a ↦ Subtype.ext (by
            change (psVal k c₁).d0.1 * p1EtaEta k * (psVal k (r • a)).d0.1 = _
            rw [psVal_smul_d0, mul_smul_comm]; rfl) }
      map_add' := fun a b ↦ LinearMap.ext fun c₂ ↦ Subtype.ext (by
        change (psVal k (a + b)).d0.1 * p1EtaEta k * (psVal k c₂).d0.1 = _
        rw [psVal_add_d0, add_mul, add_mul]; rfl)
      map_smul' := fun r a ↦ LinearMap.ext fun c₂ ↦ Subtype.ext (by
        change (psVal k (r • a)).d0.1 * p1EtaEta k * (psVal k c₂).d0.1 = _
        rw [psVal_smul_d0, smul_mul_assoc, smul_mul_assoc]; rfl) }

lemma envThetaSandwich_pt (c₁ c₂ : (puncturedSquareFD k).toDGA.A) :
    (envThetaSandwich k (pt (puncturedSquareFD k).toDGA c₁ c₂)).1 =
      (psVal k c₁).d0.1 * p1EtaEta k * (psVal k c₂).d0.1 :=
  congrArg Subtype.val (liftE_pt _ _ c₁ c₂)

/-- Map `K →ₗ[k] aaSub k true true` extracting the `xy` coordinate and sandwiching `η ⊗ η`. -/
def crossingThetaMap : (crossingKBim k).rightModule.M →ₗ[k] aaSub k true true :=
  (envThetaSandwich k).comp (TwistCol.coord (crossingKData k) .xy)

lemma omegaEmb_crossingThetaMap (m : (crossingKBim k).rightModule.M) :
    omegaEmb k (crossingThetaMap k m) = crossingOmegaMap k m := by
  let C := (puncturedSquareFD k).toDGA
  change omegaEmb k (envThetaSandwich k (ent (crossingKData k) m .xy)) =
    envSandwich k C (psOmega k) (ent (crossingKData k) m .xy)
  generalize ent (crossingKData k) m .xy = u
  induction u using induction_pt C with
  | h0 =>
    apply PSAlg.ext_val <;> simp [omegaEmb]
  | hadd u₁ u₂ h₁ h₂ =>
    rw [map_add, map_add, show omegaEmb k (envThetaSandwich k u₁ + envThetaSandwich k u₂) =
        omegaEmb k (envThetaSandwich k u₁) + omegaEmb k (envThetaSandwich k u₂) from
      PSAlg.ext_val (add_zero (0 : (p1AA k).A)).symm (add_zero (0 : (p1AA k).A)).symm
        (add_zero (0 : (p1AA k).A)).symm rfl (neg_add _ _),
      h₁, h₂]
  | hpt _ _ c₁ c₂ _ _ =>
    rw [envSandwich_pt, psOmega_eq_omegaEmb_etaEta]
    let c₁' : PSAlg k := c₁
    let c₂' : PSAlg k := c₂
    change omegaEmb k (envThetaSandwich k (pt C c₁ c₂)) =
      c₁' * omegaEmb k ⟨p1EtaEta k, p1EtaEta_mem k⟩ * c₂'
    rw [mul_omegaEmb, omegaEmb_mul]
    apply PSAlg.ext_val
    · simp only [omegaEmb]
    · simp only [omegaEmb]
    · simp only [omegaEmb]
    · exact envThetaSandwich_pt k c₁ c₂
    · exact congrArg Neg.neg (envThetaSandwich_pt k c₁ c₂)

lemma crossingThetaMap_mem (n : ℤ) (m : (crossingKBim k).rightModule.M)
    (hm : m ∈ (crossingKBim k).rightModule.grading n) :
    (crossingThetaMap k m).1 ∈ (p1AA k).grading (n + 1) := by
  let C := (puncturedSquareFD k).toDGA
  have hu : ent (crossingKData k) m .xy ∈
      DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra C) C (n - (-3)) := hm .xy
  change (envThetaSandwich k (ent (crossingKData k) m .xy)).1 ∈ (p1AA k).grading (n + 1)
  refine Submodule.span_induction
    (p := fun z _ ↦ (envThetaSandwich k z).1 ∈ (p1AA k).grading (n + 1))
    ?_ (by simp)
    (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun c z _ hz ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hz) hu
  rintro _ ⟨p, q, r', s, hr', hs, hpq, rfl⟩
  obtain ⟨r, rfl⟩ := (lo C).surjective r'
  have hr : r ∈ C.grading p := by
    have := ((opposite k C).mem_grading_iff p (lo C r)).mp hr'
    rwa [equiv_lo] at this
  change (envThetaSandwich k (pt C r s)).1 ∈ (p1AA k).grading (n + 1)
  rw [envThetaSandwich_pt]
  have hmul := SetLike.mul_mem_graded (SetLike.mul_mem_graded hr.1 (p1EtaEta_mem_grading k)) hs.1
  convert hmul using 2; omega

lemma crossingThetaMap_d (m : (crossingKBim k).rightModule.M) :
    (crossingThetaMap k ((crossingKBim k).rightModule.d m)).1 =
      -(aaProj k true true ((p1AA k).d (crossingThetaMap k m).1)) := by
  let C := (puncturedSquareFD k).toDGA
  have hkd : ent (crossingKData k) ((crossingKMod k).d m) .xy =
      -((E C).d (ent (crossingKData k) m .xy)) := by
    rw [ent_d, show (∑ i, (crossingKData k).δ .xy i * ent (crossingKData k) m i) = 0 from
      Finset.sum_eq_zero fun i _ ↦ by rw [crossingKData_delta_xy_zero, zero_mul], zero_add,
      show TwistCol.sgn (crossingKData k) .xy = -1 from by
        change ((-3 : ℤ).negOnePow : ℤ) = -1; rfl, neg_one_smul]
  change (envThetaSandwich k (ent (crossingKData k) ((crossingKMod k).d m) .xy)).1 =
    -(aaProj k true true ((p1AA k).d (envThetaSandwich k (ent (crossingKData k) m .xy)).1))
  rw [hkd, map_neg, Submodule.coe_neg, neg_inj]
  generalize ent (crossingKData k) m .xy = u
  induction u using induction_pt C with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, Submodule.coe_add, h₁, h₂]
  | hpt p q r s hr hs =>
    let T := PSTheta.toDGA k
    let incl := (psThetaIncl k).toAlgebraHom
    let rp : PSTheta k := incl r
    let sp : PSTheta k := incl s
    let θp : PSTheta k := psThetaArrow k
    have hmul_aux : ∀ {a : ℤ} (c₁ c₂ : C.A), c₁ ∈ C.grading a →
        (incl c₁ * θp * incl c₂).t.1 =
          (a.negOnePow : ℤ) • ((psVal k c₁).d0.1 * p1EtaEta k * (psVal k c₂).d0.1) := by
      intro a c₁ c₂ hc₁
      change aaKoszul k (psVal k c₁ * (0 : PSAlg k)).d0.1 * (0 : (p1AA k).A) +
          (aaKoszul k (psVal k c₁).d0.1 * p1EtaEta k + (0 : (p1AA k).A) * (0 : PSAlg k).d0.1) *
            (psVal k c₂).d0.1 = _
      rw [aaKoszul_of_mem k hc₁.1, mul_zero, zero_mul, zero_add, add_zero, smul_mul_assoc,
        smul_mul_assoc]
    have hleib1 := T.leibniz (p + -3) q (rp * θp) sp
      (SetLike.mul_mem_graded ((psThetaIncl k).map_grading p r hr) (psThetaArrow_mem_grading k))
      ((psThetaIncl k).map_grading q s hs)
    have hleib2 := T.leibniz p (-3) rp θp
      ((psThetaIncl k).map_grading p r hr) (psThetaArrow_mem_grading k)
    have ht := congrArg (fun x : PSTheta k ↦ x.t.1) hleib1
    rw [hleib2] at ht
    have hd_r : T.d rp = incl (C.d r) := ((psThetaIncl k).map_d r).symm
    have hd_s : T.d sp = incl (C.d s) := ((psThetaIncl k).map_d s).symm
    have hmid_t : (rp * T.d θp * sp).t.1 = 0 := by
      have hθd : (T.d θp).t.1 = 0 := congrArg (fun x : PSTheta k ↦ x.t.1) (psThetaArrow_d k)
      rw [PSTheta.mul_t_val, PSTheta.mul_t_val, hθd]
      change aaKoszul k _ * (0 : (p1AA k).A) +
          (aaKoszul k (psVal k r).d0.1 * (0 : (p1AA k).A) + (0 : (p1AA k).A) * _) *
            (psVal k s).d0.1 = 0
      rw [mul_zero, mul_zero, zero_mul, add_zero, zero_mul, add_zero]
    have hlhs_t : (T.d (rp * θp * sp)).t.1 =
        -(p.negOnePow : ℤ) • aaProj k true true
          ((p1AA k).d ((psVal k r).d0.1 * p1EtaEta k * (psVal k s).d0.1)) := by
      change -(aaProj k true true ((p1AA k).d (incl r * θp * incl s).t.1)) = _
      rw [hmul_aux r s hr, map_zsmul, map_zsmul, neg_smul]
    rw [hd_r, hd_s, add_mul, smul_mul_assoc] at ht
    change _ = ((incl (C.d r) * θp * sp).t.1 + (p.negOnePow : ℤ) • (rp * T.d θp * sp).t.1) +
        ((p + -3).negOnePow : ℤ) • (rp * θp * incl (C.d s)).t.1 at ht
    rw [hmid_t, smul_zero, add_zero, hlhs_t, hmul_aux (C.d r) s (C.d_mem p r hr),
      hmul_aux r (C.d s) hr] at ht
    rw [pt_d C hr s, map_add, map_zsmul, Submodule.coe_add, AddSubgroupClass.coe_zsmul,
      envThetaSandwich_pt, envThetaSandwich_pt, envThetaSandwich_pt]
    have hht := congrArg (fun z : (p1AA k).A ↦ -((p.negOnePow : ℤ) • z)) ht
    simp only [neg_smul, smul_neg, neg_neg, smul_add, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul, Int.negOnePow_succ, Units.val_neg,
      neg_add] at hht
    rw [hht]
    congr 1
    rw [← neg_smul, ← Units.val_neg, ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 1
    have h1 := negOnePow_val_eq_of_even_sub (a := p + ((p + -3) + p)) (b := p + 1) ⟨p - 2, by ring⟩
    rw [Units.val_neg, h1, Int.negOnePow_succ, Units.val_neg, neg_neg]

lemma crossingThetaMap_right (m : (crossingKBim k).rightModule.M)
    (c : (puncturedSquareFD k).toDGA.A) :
    let _ := (crossingKBim k).rightModule.rmodule
    (crossingThetaMap k (op c • m)).1 = (crossingThetaMap k m).1 * c.d0.1 := by
  let C := (puncturedSquareFD k).toDGA
  dsimp only
  change (envThetaSandwich k
      (ent (crossingKData k) (rightMulLin (bimOf (crossingKMod k)).rightModule c m) .xy)).1 = _
  rw [bimOf_rightMul (crossingKMod k) c m]
  change (envThetaSandwich k (ent (crossingKData k) m .xy * pt C 1 c)).1 =
    (envThetaSandwich k (ent (crossingKData k) m .xy)).1 * c.d0.1
  generalize ent (crossingKData k) m .xy = u
  induction u using induction_pt C with
  | h0 => simp [zero_mul, map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, Submodule.coe_add, h₁, h₂]
  | hpt _ _ r s _ _ =>
    rw [pt_mul_pt_one, envThetaSandwich_pt, envThetaSandwich_pt, psVal_mul_d0]
    simp only [mul_assoc]

lemma crossingThetaMap_left {n : ℤ} {c : (puncturedSquareFD k).toDGA.A}
    (hc : c ∈ (puncturedSquareFD k).toDGA.grading n) (m : (crossingKBim k).rightModule.M) :
    (crossingThetaMap k (SquareZeroExtCarrier.leftAct (J := crossingKBim k) c m)).1 =
      (n.negOnePow : ℤ) • (c.d0.1 * (crossingThetaMap k m).1) := by
  let C := (puncturedSquareFD k).toDGA
  have hs_left : ∀ (d : ℤ) (u : (E C).A), u ∈ (E C).grading d →
      (envThetaSandwich k (u * pt C c 1)).1 =
        ((d * n).negOnePow : ℤ) • ((psVal k c).d0.1 * (envThetaSandwich k u).1) := by
    intro d u hu
    change u ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra C) C d at hu
    refine Submodule.span_induction
      (p := fun z _ ↦ (envThetaSandwich k (z * pt C c 1)).1 =
        ((d * n).negOnePow : ℤ) • ((psVal k c).d0.1 * (envThetaSandwich k z).1))
      ?_ (by simp)
      (fun z₁ z₂ _ _ h₁ h₂ ↦ by
        simp only [add_mul, map_add, Submodule.coe_add, mul_add, smul_add, h₁, h₂])
      (fun a z _ hz ↦ by
        simp only [smul_mul_assoc, map_smul, Submodule.coe_smul_of_tower, mul_smul_comm,
          smul_comm a, hz]) hu
    rintro _ ⟨q₁, q₂, r', s, hr', hs, hq, rfl⟩
    obtain ⟨r, rfl⟩ := (lo C).surjective r'
    have hr : r ∈ C.grading q₁ := by
      have := ((opposite k C).mem_grading_iff q₁ (lo C r)).mp hr'
      rwa [equiv_lo] at this
    change (envThetaSandwich k (pt C r s * pt C c 1)).1 =
      ((d * n).negOnePow : ℤ) • ((psVal k c).d0.1 * (envThetaSandwich k (pt C r s)).1)
    rw [pt_mul C hr hs hc SetLike.GradedOne.one_mem, Units.smul_def, map_zsmul,
      AddSubgroupClass.coe_zsmul, envThetaSandwich_pt, envThetaSandwich_pt, mul_one, psVal_mul_d0]
    simp only [mul_assoc]
    congr 1
    exact negOnePow_val_eq_of_even_sub ⟨0, by rw [← hq]; ring⟩
  induction m using DirectSum.Decomposition.inductionOn (crossingKBim k).rightModule.grading with
  | zero => simp [SquareZeroExtCarrier.leftAct_zero_right, map_zero, mul_zero, smul_zero]
  | add m₁ m₂ h₁ h₂ =>
    rw [SquareZeroExtCarrier.leftAct_add_right, map_add, Submodule.coe_add, h₁, h₂,
      map_add, Submodule.coe_add, mul_add, smul_add]
  | @homogeneous p m =>
    rw [show SquareZeroExtCarrier.leftAct (J := crossingKBim k) c m.1 =
        leftActionTotal C C (bimOf (crossingKMod k)).rightModule
          (bimOf (crossingKMod k)).leftAction.val c m.1 from rfl,
      bimOf_leftAction (crossingKMod k) ⟨c, hc⟩ m.2, map_zsmul, AddSubgroupClass.coe_zsmul]
    have hxm : ent (crossingKData k) m.1 .xy ∈ (E C).grading (p - (-3)) := m.2 .xy
    change ((n * p).negOnePow : ℤ) •
        (envThetaSandwich k (ent (crossingKData k) m.1 .xy * pt C c 1)).1 =
      (n.negOnePow : ℤ) • ((psVal k c).d0.1 * (envThetaSandwich k (ent (crossingKData k) m.1 .xy)).1)
    rw [hs_left (p - (-3)) (ent (crossingKData k) m.1 .xy) hxm, smul_smul]
    congr 1
    rw [← Units.val_mul, ← Int.negOnePow_add]
    exact negOnePow_val_eq_of_even_sub ⟨n * p + n, by ring⟩

lemma crossingThetaMap_mul_aux (k : Type) [Field k]
    (x y : (crossingFD k).toDGA.A) :
    (crossingThetaMap k (x * y).snd).1 =
      aaKoszul k x.fst.d0.1 * (crossingThetaMap k y.snd).1 +
        (crossingThetaMap k x.snd).1 * y.fst.d0.1 := by
  let C := (puncturedSquareFD k).toDGA
  let _ := (crossingKBim k).rightModule.rmodule
  change (crossingThetaMap k
      (SquareZeroExtCarrier.leftAct (J := crossingKBim k) x.fst y.snd +
        op y.fst • x.snd)).1 =
    aaKoszul k x.fst.d0.1 * (crossingThetaMap k y.snd).1 +
      (crossingThetaMap k x.snd).1 * y.fst.d0.1
  rw [map_add, Submodule.coe_add, crossingThetaMap_right]
  congr 1
  generalize x.fst = c
  induction c using DirectSum.Decomposition.inductionOn C.grading with
  | zero =>
    simp [SquareZeroExtCarrier.leftAct_zero_left, map_zero, zero_mul]
  | add c₁ c₂ h₁ h₂ =>
    rw [SquareZeroExtCarrier.leftAct_add_left, map_add, Submodule.coe_add, h₁, h₂,
      psVal_add_d0, map_add, add_mul]
  | @homogeneous n c =>
    rw [crossingThetaMap_left k c.2, aaKoszul_of_mem k c.2.1, smul_mul_assoc]

/-- Canonical DG algebra projection `B → C⟨θ⟩` sending `(c, m) ↦ (c, crossingThetaMap k m)`. -/
def crossingProjTheta : (crossingFD k).toDGA.Hom (PSTheta.toDGA k) where
  toAlgebraHom :=
    { toFun := fun x ↦ ⟨x.fst, crossingThetaMap k x.snd⟩
      map_one' := PSTheta.ext_val rfl (congrArg Subtype.val (map_zero (crossingThetaMap k)))
      map_mul' := fun x y ↦ PSTheta.ext_val rfl (crossingThetaMap_mul_aux k x y)
      map_zero' := PSTheta.ext_val rfl (congrArg Subtype.val (map_zero (crossingThetaMap k)))
      map_add' := fun x y ↦ PSTheta.ext_val rfl (congrArg Subtype.val (map_add (crossingThetaMap k) x.snd y.snd))
      commutes' := fun _ ↦ PSTheta.ext_val rfl (congrArg Subtype.val (map_zero (crossingThetaMap k))) }
  map_grading n x hx := ⟨hx.1, crossingThetaMap_mem k n x.snd hx.2⟩
  map_d x := PSTheta.ext_val
    (congrArg (PSAlg.diff k x.fst + ·) (omegaEmb_crossingThetaMap k x.snd).symm)
    (crossingThetaMap_d k x.snd)

lemma crossingProjTheta_comp_inclC :
    (crossingProjTheta k).comp (crossingInclC k) = psThetaIncl k := by
  apply IntegralARC.Lift.dgaHom_ext; intro c
  exact PSTheta.ext_val rfl (by change (crossingThetaMap k 0).1 = 0; simp)

lemma psThetaProj_comp_crossingProjTheta :
    (psThetaProj k).comp (crossingProjTheta k) = crossingProjAA k := by
  apply IntegralARC.Lift.dgaHom_ext; intro _; rfl

lemma crossingProjTheta_gen_xy :
    (crossingProjTheta k).toAlgebraHom
        ⟨0, TwistCol.gen (crossingKData k) .xy⟩ = psThetaArrow k := by
  refine PSTheta.ext_val ?_ ?_
  · rfl
  change (envThetaSandwich k (ent (crossingKData k) (gen (crossingKData k) .xy) .xy)).1 =
    p1EtaEta k
  rw [ent_gen, Pi.single_eq_same,
    show (crossingKData k).f .xy = pt (puncturedSquareFD k).toDGA
      ((puncturedSquareFD k).idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64))
      ((puncturedSquareFD k).idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64)) from
        p1SliceEnv_pt_idem k 4 5,
    envThetaSandwich_pt]
  have hL : (psIdem k (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)))).d0.1 =
      aaOf k ((p1PinFD k).idem ((4 : Fin 8) : Fin (p1PinFD k).numVertices) ⊗ₜ[k]
        (p1PinFD k).idem ((4 : Fin 8) : Fin (p1PinFD k).numVertices)) := by
    dsimp only [psIdem]; rw [Equiv.symm_apply_apply]; rfl
  have hR : (psIdem k (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)))).d0.1 =
      aaOf k ((p1PinFD k).idem ((5 : Fin 8) : Fin (p1PinFD k).numVertices) ⊗ₜ[k]
        (p1PinFD k).idem ((5 : Fin 8) : Fin (p1PinFD k).numVertices)) := by
    dsimp only [psIdem]; rw [Equiv.symm_apply_apply]; rfl
  change (psIdem k (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)))).d0.1 * p1EtaEta k *
      (psIdem k (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)))).d0.1 = p1EtaEta k
  rw [hL, hR, p1EtaEta_idem_left, p1EtaEta_idem_right]

end ProjTheta

/-! ## Section 3: Variation triangle, left K-flatness, and homotopic projectivity -/

section VariationTriangle

variable (k : Type) [Field k]

lemma psGraphMod_act_crossingOmegaMap (i : ℕ) (m : (crossingKBim k).rightModule.M)
    (y : (psGraphMod k i).M) :
    let _ := (psGraphMod k i).rmodule
    op (crossingOmegaMap k m) • y = 0 := by
  let E := dgExtModule (graphModPin k i) (graphModPin k i)
  let := E.rmodule
  let yE : E.M := y
  change op ((psProjAA k).toAlgebraHom (crossingOmegaMap k m)) • yE = 0
  rw [psProjAA_crossingOmegaMap, MulOpposite.op_zero, zero_smul]

lemma tensorObj_induction {R : Type} [CommRing R]
    {A B : DifferentialGradedAlgebra.{0, 0} R} (N : Bimodule A B)
    (M : DifferentialGradedModule.{0, 0, 0} A) {P : (tensorObj N M).M → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) x, P x → P (r • x))
    (hpure : ∀ (x : M.M) (y : N.rightModule.M), P ((tensorPure N M).toLinearMap x y))
    (z : (tensorObj N M).M) : P z := by
  have hz : z ∈ pureSpan N M := by rw [pureSpan_eq_top]; exact Submodule.mem_top
  refine Submodule.span_induction (p := fun w _ ↦ P w) ?_ h0 (fun _ _ _ _ ↦ hadd _ _)
    (fun r _ _ ↦ hsmul r _) hz
  rintro _ ⟨_, _, x, y, rfl⟩
  exact hpure x.1 y.1

lemma crossingKTensor_act_crossingOmegaMap (i : ℕ) (m : (crossingKBim k).rightModule.M)
    (z : (tensorObj (crossingKBim k) (psGraphMod k i)).M) :
    let _ := (tensorObj (crossingKBim k) (psGraphMod k i)).rmodule
    op (crossingOmegaMap k m) • z = 0 := by
  let T := tensorObj (crossingKBim k) (psGraphMod k i)
  let := T.rmodule
  refine tensorObj_induction (crossingKBim k) (psGraphMod k i)
    (P := fun w ↦ op (crossingOmegaMap k m) • w = 0) (smul_zero _)
    (fun w₁ w₂ h₁ h₂ ↦ by rw [smul_add, h₁, h₂, add_zero])
    (fun r w hw ↦ by rw [smul_comm, hw, smul_zero]) (fun y x ↦ ?_) z
  rw [← (tensorPure (crossingKBim k) (psGraphMod k i)).map_right y x (crossingOmegaMap k m),
    crossingOmegaMap_rightAct_zero, map_zero]

/-- The right DG `B`-module `inflate(Y_i ⊗_C K)` obtained by letting `K` act as `0` on
`Y_i ⊗_C K` (valid because `K · crossingOmegaMap(K) = 0`). -/
def crossingInflateK (i : ℕ) : DifferentialGradedModule.{0, 0, 0} (crossingFD k).toDGA :=
  let C := (puncturedSquareFD k).toDGA
  let B := (crossingFD k).toDGA
  let M := tensorObj (crossingKBim k) (psGraphMod k i)
  let _ := M.rmodule
  let _ := M.isScalarTower
  letI rmod : Module B.Aᵐᵒᵖ M.M :=
    { smul := fun b x ↦ op b.unop.fst • x
      one_smul := fun x ↦ one_smul C.Aᵐᵒᵖ x
      mul_smul := fun b₁ b₂ x ↦ by
        change op (b₂.unop.fst * b₁.unop.fst) • x = op b₁.unop.fst • (op b₂.unop.fst • x)
        rw [MulOpposite.op_mul, mul_smul]
      smul_zero := fun b ↦ smul_zero _
      smul_add := fun b x y ↦ smul_add _ x y
      add_smul := fun b₁ b₂ x ↦ by
        change op (b₁.unop.fst + b₂.unop.fst) • x = op b₁.unop.fst • x + op b₂.unop.fst • x
        rw [MulOpposite.op_add, add_smul]
      zero_smul := fun x ↦ zero_smul C.Aᵐᵒᵖ x }
  { M := M.M
    addCommGroup := M.addCommGroup
    module := M.module
    rmodule := rmod
    isScalarTower := ⟨fun r b x ↦ by
      change op (r • b.unop.fst) • x = r • (op b.unop.fst • x)
      rw [MulOpposite.op_smul, smul_assoc]⟩
    grading := M.grading
    decomposition := M.decomposition
    d := M.d
    d_comp_d := M.d_comp_d
    d_mem := M.d_mem
    smul_mem := fun p q x b hx hb ↦ M.smul_mem p q x b.fst hx hb.1
    leibniz := fun p q x b hx hb ↦ by
      change M.d (op b.fst • x) = op b.fst • M.d x +
        p.negOnePow • (op (C.d b.fst + crossingOmegaMap k b.snd) • x)
      rw [MulOpposite.op_add, add_smul, crossingKTensor_act_crossingOmegaMap, add_zero]
      exact M.leibniz p q x b.fst hx hb.1 }

lemma crossingInflateK_smul (i : ℕ) (b : (crossingFD k).toDGA.A)
    (x : (crossingInflateK k i).M) :
    let _ := (crossingInflateK k i).rmodule
    let _ := (tensorObj (crossingKBim k) (psGraphMod k i)).rmodule
    let xM : (tensorObj (crossingKBim k) (psGraphMod k i)).M := x
    op b • x = op b.fst • xM := rfl

lemma dgMod_leibniz_all {R : Type} [CommRing R] {B : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} B) {p : ℤ} (x : M.grading p) (b : B.A) :
    let _ := M.rmodule
    M.d (op b • x.1) = op b • M.d x.1 + (p.negOnePow : ℤ) • (op (B.d b) • x.1) := by
  let := M.rmodule
  dsimp only
  induction b using DirectSum.Decomposition.inductionOn B.grading with
  | zero =>
    rw [MulOpposite.op_zero, zero_smul, zero_smul, map_zero M.d, map_zero B.d,
      MulOpposite.op_zero, zero_smul, smul_zero, add_zero]
  | add b₁ b₂ h₁ h₂ =>
    rw [MulOpposite.op_add, add_smul, map_add M.d, h₁, h₂, add_smul, map_add B.d,
      MulOpposite.op_add, add_smul, smul_add]; abel
  | @homogeneous q b =>
    exact M.leibniz p q x.1 b.1 x.2 b.2

/-- General multiplication balanced bilinear map `M × B → N` induced by a DG `A`-map `f : M → N|_A`. -/
def regularLiftBil {R : Type} [CommRing R] {A B : DifferentialGradedAlgebra.{0, 0} R}
    (φ : A.Hom B) {M : DifferentialGradedModule.{0, 0, 0} A}
    {N : DifferentialGradedModule.{0, 0, 0} B} (f : M ⟶ restrictScalars φ N) :
    BalancedBilinearMap M (Bimodule.regular φ) N where
  toLinearMap :=
    { toFun := fun x ↦
        let fx : N.M := f.toFun x
        { toFun := fun (b : B.A) ↦ letI := N.rmodule; op b • fx
          map_add' := fun (b₁ b₂ : B.A) ↦ by
            let := N.rmodule
            change op (b₁ + b₂) • fx = op b₁ • fx + op b₂ • fx
            rw [MulOpposite.op_add, add_smul]
          map_smul' := fun r (b : B.A) ↦ by
            let := N.rmodule; let := N.isScalarTower
            change op (r • b) • fx = r • (op b • fx)
            rw [MulOpposite.op_smul, smul_assoc] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun (b : B.A) ↦ by
        let := N.rmodule
        let f₁₂ : N.M := f.toFun (x₁ + x₂)
        let f₁ : N.M := f.toFun x₁
        let f₂ : N.M := f.toFun x₂
        change op b • f₁₂ = op b • f₁ + op b • f₂
        have : f₁₂ = f₁ + f₂ := map_add f.toFun x₁ x₂
        rw [this, smul_add]
      map_smul' := fun r x ↦ LinearMap.ext fun (b : B.A) ↦ by
        let := N.rmodule; let := N.isScalarTower
        let frx : N.M := f.toFun (r • x)
        let fx : N.M := f.toFun x
        change op b • frx = r • (op b • fx)
        have : frx = r • fx := map_smul f.toFun r x
        rw [this, smul_comm] }
  map_right x (b₁ b₂ : B.A) := by
    let := N.rmodule
    let fx : N.M := f.toFun x
    change op (b₁ * b₂) • fx = op b₂ • (op b₁ • fx)
    rw [MulOpposite.op_mul, mul_smul]
  balance _ q m x b a := by
    let := N.rmodule
    let b' : B.A := b.1
    let fx : N.M := f.toFun x.1
    have hact := regularBimoduleStructure_action φ m q a b
    refine Eq.trans ?_ (congrArg (fun u : B.A ↦ op u • fx) hact.symm)
    let fax : N.M := f.toFun (letI := M.rmodule; op a.1 • x.1)
    change op b' • fax = op (φ.toAlgebraHom a.1 * b') • fx
    have hsm : fax = op (φ.toAlgebraHom a.1) • fx := f.map_smul x.1 a.1
    rw [hsm, ← mul_smul, ← MulOpposite.op_mul]
  map_grading p q x b := N.smul_mem p q (f.toFun x.1) b.1 (f.map_grading p x.1 x.2) b.2
  map_d p x (b : B.A) := by
    let := N.rmodule
    let fx : N.M := f.toFun x.1
    let fdx : N.M := f.toFun (M.d x.1)
    have hd : fdx = N.d fx := LinearMap.congr_fun f.map_d x.1
    change N.d (op b • fx) = op b • fdx + (p.negOnePow : ℤ) • (op (B.d b) • fx)
    rw [hd]
    exact dgMod_leibniz_all N ⟨fx, f.map_grading p x.1 x.2⟩ b

/-- Adjunction lift `M ⊗_A B ⟶ N` of a DG `A`-morphism `f : M ⟶ N|_A`. -/
def regularLift {R : Type} [CommRing R] {A B : DifferentialGradedAlgebra.{0, 0} R}
    (φ : A.Hom B) {M : DifferentialGradedModule.{0, 0, 0} A}
    {N : DifferentialGradedModule.{0, 0, 0} B} (f : M ⟶ restrictScalars φ N) :
    tensorObj (Bimodule.regular φ) M ⟶ N :=
  Classical.choose ((tensorDGFunctor (Bimodule.regular φ)).universal M N (regularLiftBil φ f))

lemma regularLift_pure {R : Type} [CommRing R] {A B : DifferentialGradedAlgebra.{0, 0} R}
    (φ : A.Hom B) {M : DifferentialGradedModule.{0, 0, 0} A}
    {N : DifferentialGradedModule.{0, 0, 0} B} (f : M ⟶ restrictScalars φ N)
    (x : M.M) (b : B.A) :
    (regularLift φ f).toFun ((tensorPure (Bimodule.regular φ) M).toLinearMap x b) =
      (let _ := N.rmodule; let fx : N.M := f.toFun x; op b • fx) :=
  (Classical.choose_spec
    ((tensorDGFunctor (Bimodule.regular φ)).universal M N (regularLiftBil φ f))).1 x b

/-- Sum of vertex idempotents of `C` with second coordinate `≥ 5`. -/
def psIdemSndGe5 : (puncturedSquareFD k).toDGA.A :=
  ∑ p : Fin 64, if (5 : Fin 8) ≤ ((finProdFinEquiv (m := 8) (n := 8)).symm p).2
    then (puncturedSquareFD k).idem p else 0

lemma psIdemSndGe5_mem : psIdemSndGe5 k ∈ (puncturedSquareFD k).toDGA.grading 0 :=
  Submodule.sum_mem _ fun p _ ↦ by
    split_ifs
    · exact (puncturedSquareFD k).idem_deg0 p
    · exact Submodule.zero_mem _

lemma psIdemSndGe5_act_right_K (x : (crossingKBim k).rightModule.M) :
    let _ := (crossingKBim k).rightModule.rmodule
    op (psIdemSndGe5 k) • x = x := by
  let C := puncturedSquareFD k
  let _ := (crossingKBim k).rightModule.rmodule
  have hlt : ∀ p : Fin 64, ¬ (5 : Fin 8) ≤ ((finProdFinEquiv (m := 8) (n := 8)).symm p).2 →
      op (C.idem p) • x = 0 := fun p hp ↦ by
    let ab := (finProdFinEquiv (m := 8) (n := 8)).symm p
    have hp_eq : p = finProdFinEquiv (ab.1, ab.2) := by
      have := (finProdFinEquiv (m := 8) (n := 8)).apply_symm_apply p
      exact this.symm
    have h5 : ab.2 < (5 : Fin 8) := not_le.mp hp
    apply ent_ext (crossingKData k); funext γ
    change ent (crossingKData k) (rightMulLin (bimOf (crossingKMod k)).rightModule (C.idem p) x) γ = 0
    rw [bimOf_rightMul (crossingKMod k) (C.idem p) x]
    change ent (crossingKData k) x γ * pt C.toDGA 1 (C.idem p) = 0
    rw [← f_ent (crossingKData k) x γ,
      show (crossingKData k).f γ = pt C.toDGA
        (C.idem (finProdFinEquiv (crossingKLeft1 γ, (4 : Fin 8)) : Fin 64))
        (C.idem (finProdFinEquiv (crossingKRight1 γ, (5 : Fin 8)) : Fin 64)) from
          p1SliceEnv_pt_idem k (crossingKLeft1 γ) (crossingKRight1 γ)]
    generalize ent (crossingKData k) x γ = u
    induction u using induction_pt C.toDGA with
    | h0 => simp [mul_zero, zero_mul]
    | hadd u₁ u₂ h₁ h₂ => simp only [mul_add, add_mul, h₁, h₂, add_zero]
    | hpt _ _ c₁ c₂ _ _ =>
      rw [pt_mul_of_zero C.toDGA (C.idem_deg0 _) (C.idem_deg0 _), pt_mul_pt_one, hp_eq,
        ps_directed_coord k (crossingKRight1 γ) 5 ab.1 ab.2 (Or.inr h5) c₂, pt_zero_right]
  dsimp only
  have hsum : ∑ p : Fin 64, C.idem p = 1 := C.sum_idem
  conv_rhs => rw [← one_smul C.toDGA.Aᵐᵒᵖ x, ← MulOpposite.op_one, ← hsum]
  let opAdd : C.toDGA.A →+ C.toDGA.Aᵐᵒᵖ := MulOpposite.opAddEquiv.toAddMonoidHom
  change opAdd (psIdemSndGe5 k) • x = opAdd (∑ p : Fin 64, C.idem p) • x
  rw [psIdemSndGe5, map_sum, map_sum, Finset.sum_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · rfl
  · exact (zero_smul C.toDGA.Aᵐᵒᵖ x).trans (hlt p hp).symm

lemma psIdemSndGe5_act_left_K (x : (crossingKBim k).rightModule.M) :
    SquareZeroExtCarrier.leftAct (J := crossingKBim k) (psIdemSndGe5 k) x = 0 := by
  let C := puncturedSquareFD k
  let _ := (crossingKBim k).rightModule.rmodule
  have hge : ∀ p : Fin 64, (5 : Fin 8) ≤ ((finProdFinEquiv (m := 8) (n := 8)).symm p).2 →
      SquareZeroExtCarrier.leftAct (J := crossingKBim k) (C.idem p) x = 0 := fun p hp ↦ by
    let ab := (finProdFinEquiv (m := 8) (n := 8)).symm p
    have hp_eq : p = finProdFinEquiv (ab.1, ab.2) := by
      have := (finProdFinEquiv (m := 8) (n := 8)).apply_symm_apply p
      exact this.symm
    have h4 : (4 : Fin 8) < ab.2 := lt_of_lt_of_le (by decide) hp
    apply ent_ext (crossingKData k); funext γ
    have h1 : op (1 : C.toDGA.A) • x = x := by rw [MulOpposite.op_one, one_smul]
    rw [show ent (crossingKData k) (0 : (crossingKMod k).M) γ = 0 from rfl, ← h1,
      crossingK_idem_mul_eq k _ _ (C.idem_deg0 _), ← f_ent (crossingKData k) x γ,
      show (crossingKData k).f γ = pt C.toDGA
        (C.idem (finProdFinEquiv (crossingKLeft1 γ, (4 : Fin 8)) : Fin 64))
        (C.idem (finProdFinEquiv (crossingKRight1 γ, (5 : Fin 8)) : Fin 64)) from
          p1SliceEnv_pt_idem k (crossingKLeft1 γ) (crossingKRight1 γ)]
    generalize ent (crossingKData k) x γ = u
    induction u using induction_pt C.toDGA with
    | h0 => simp [mul_zero, zero_mul]
    | hadd u₁ u₂ h₁ h₂ => simp only [mul_add, add_mul, h₁, h₂, add_zero]
    | hpt _ _ c₁ c₂ _ _ =>
      rw [pt_mul_of_zero C.toDGA (C.idem_deg0 _) (C.idem_deg0 _),
        pt_mul_pt_zero C.toDGA _ _ (C.idem_deg0 _) SetLike.GradedOne.one_mem, hp_eq,
        ← mul_assoc, ps_directed_coord k ab.1 ab.2 (crossingKLeft1 γ) 4 (Or.inr h4) c₁, pt_zero_left]
  let L : C.toDGA.A →ₗ[k] (crossingKBim k).rightModule.M :=
    { toFun := fun c ↦ SquareZeroExtCarrier.leftAct (J := crossingKBim k) c x
      map_add' := fun a b ↦ SquareZeroExtCarrier.leftAct_add_left a b x
      map_smul' := fun r a ↦ SquareZeroExtCarrier.leftAct_smul_left r a x }
  change L (psIdemSndGe5 k) = 0
  rw [psIdemSndGe5, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  split_ifs with hp
  · exact hge p hp
  · exact map_zero L

lemma tensorObj_K_act_psIdemSndGe5 (i : ℕ)
    (z : (tensorObj (crossingKBim k) (psGraphMod k i)).M) :
    let _ := (tensorObj (crossingKBim k) (psGraphMod k i)).rmodule
    op (psIdemSndGe5 k) • z = z := by
  let := (tensorObj (crossingKBim k) (psGraphMod k i)).rmodule
  refine tensorObj_induction (crossingKBim k) (psGraphMod k i)
    (P := fun w ↦ op (psIdemSndGe5 k) • w = w) (smul_zero _)
    (fun w₁ w₂ h₁ h₂ ↦ by rw [smul_add, h₁, h₂])
    (fun r w hw ↦ by rw [smul_comm, hw]) (fun y x ↦ ?_) z
  rw [← (tensorPure (crossingKBim k) (psGraphMod k i)).map_right y x (psIdemSndGe5 k),
    psIdemSndGe5_act_right_K]

lemma tensorPure_bal_regular {R : Type} [CommRing R]
    {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (M : DifferentialGradedModule.{0, 0, 0} A) (x : M.M) (a : A.A) (b : B.A) :
    let _ := M.rmodule
    (tensorPure (Bimodule.regular φ) M).toLinearMap (op a • x) b =
      (tensorPure (Bimodule.regular φ) M).toLinearMap x (φ.toAlgebraHom a * b) := by
  let := M.decomposition; let := M.rmodule
  dsimp only
  let N := Bimodule.regular φ
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero =>
    rw [smul_zero, map_zero (tensorPure N M).toLinearMap, LinearMap.zero_apply, LinearMap.zero_apply]
  | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add, LinearMap.add_apply, h₁, h₂]
  | @homogeneous p x =>
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero =>
    rw [MulOpposite.op_zero, zero_smul, map_zero (tensorPure N M).toLinearMap, LinearMap.zero_apply,
      map_zero, zero_mul, map_zero]
  | add a₁ a₂ h₁ h₂ =>
    simp only [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, add_mul, h₁, h₂]
  | @homogeneous m a =>
  induction b using DirectSum.Decomposition.inductionOn B.grading with
  | zero => rw [map_zero, mul_zero, map_zero]
  | add b₁ b₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
  | @homogeneous q b =>
    let b' : N.rightModule.M := b.1
    exact ((tensorPure N M).balance p q m x b a).trans
      (congrArg ((tensorPure N M).toLinearMap x.1) (regularBimoduleStructure_action φ m q a b))

lemma tensorPure_d_one {R : Type} [CommRing R]
    {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (M : DifferentialGradedModule.{0, 0, 0} A) (x : M.M) :
    (tensorPure (Bimodule.regular φ) M).toLinearMap (M.d x) (1 : B.A) =
      (tensorObj (Bimodule.regular φ) M).d
        ((tensorPure (Bimodule.regular φ) M).toLinearMap x (1 : B.A)) := by
  let := M.decomposition
  let N := Bimodule.regular φ
  let oneB : N.rightModule.M := (1 : B.A)
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp [map_zero]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | @homogeneous p x =>
    rw [(tensorPure N M).map_d p x oneB]
    have hd1 : N.rightModule.d oneB = 0 := DifferentialGradedAlgebra.d_one B
    rw [hd1, map_zero, smul_zero, add_zero]

/-- Auxiliary inclusion `inflate(Y_i ⊗_C K) ⟶ (Y_i ⊗_C K) ⊗_C B` sending `x ↦ x ⊗ 1`. -/
def crossingInflateKExtInv (i : ℕ) :
    crossingInflateK k i ⟶
      tensorObj (Bimodule.regular (crossingInclC k))
        (tensorObj (crossingKBim k) (psGraphMod k i)) where
  toFun := (tensorPure (Bimodule.regular (crossingInclC k))
      (tensorObj (crossingKBim k) (psGraphMod k i))).toLinearMap.flip
    ((1 : (crossingFD k).toDGA.A) : (Bimodule.regular (crossingInclC k)).rightModule.M)
  map_smul x b := by
    let B := (crossingFD k).toDGA
    let M := tensorObj (crossingKBim k) (psGraphMod k i)
    let N := Bimodule.regular (crossingInclC k)
    let := M.rmodule
    let b' : B.A := b
    let x' : M.M := x
    change (tensorPure N M).toLinearMap (op b'.fst • x') (1 : B.A) =
      (letI := (tensorObj N M).rmodule; op b' • (tensorPure N M).toLinearMap x' (1 : B.A))
    rw [tensorPure_bal_regular, mul_one, ← (tensorPure N M).map_right x' (1 : B.A) b']
    change (tensorPure N M).toLinearMap x' (⟨b'.fst, 0⟩ : B.A) =
      (tensorPure N M).toLinearMap x' ((1 : B.A) * b')
    let b1 : B.A := ⟨b'.fst, 0⟩
    let b2 : B.A := ⟨0, b'.snd⟩
    have hsplit : b' = b1 + b2 := SquareZeroExtCarrier.ext (add_zero b'.fst).symm (zero_add b'.snd).symm
    have hkill : (tensorPure N M).toLinearMap x' b2 = 0 := by
      conv_lhs => rw [← tensorObj_K_act_psIdemSndGe5 k i x']
      rw [tensorPure_bal_regular]
      have h0 : (crossingInclC k).toAlgebraHom (psIdemSndGe5 k) * b2 = 0 :=
        SquareZeroExtCarrier.ext (mul_zero _) (by
          change SquareZeroExtCarrier.leftAct (J := crossingKBim k) (psIdemSndGe5 k) b'.snd +
            (letI := (crossingKBim k).rightModule.rmodule;
              op (0 : (puncturedSquareFD k).toDGA.A) • (0 : (crossingKBim k).rightModule.M)) = 0
          rw [psIdemSndGe5_act_left_K, smul_zero, add_zero])
      rw [h0, map_zero]
    rw [one_mul]
    calc (tensorPure N M).toLinearMap x' b1 =
          (tensorPure N M).toLinearMap x' b1 + (tensorPure N M).toLinearMap x' b2 := by
            rw [hkill, add_zero]
      _ = (tensorPure N M).toLinearMap x' (b1 + b2) := (map_add _ _ _).symm
      _ = (tensorPure N M).toLinearMap x' b' := congrArg _ hsplit.symm
  map_grading n x hx := by
    have hone : (1 : (crossingFD k).toDGA.A) ∈ (crossingFD k).toDGA.grading 0 :=
      SetLike.GradedOne.one_mem
    have h := (tensorPure (Bimodule.regular (crossingInclC k))
        (tensorObj (crossingKBim k) (psGraphMod k i))).map_grading n 0 ⟨x, hx⟩
      ⟨((1 : (crossingFD k).toDGA.A) : (Bimodule.regular (crossingInclC k)).rightModule.M), hone⟩
    rwa [add_zero] at h
  map_d := LinearMap.ext (tensorPure_d_one (crossingInclC k) _)

/-- Extension of scalars along `crossingInclC` sends `Y_i ⊗_C K` isomorphically onto
`inflate(Y_i ⊗_C K)`, because `K ⊗_C K = 0`. -/
def crossingInflateKExtIso (i : ℕ) :
    tensorObj (Bimodule.regular (crossingInclC k))
        (tensorObj (crossingKBim k) (psGraphMod k i)) ≅
      crossingInflateK k i where
  hom := regularLift (crossingInclC k)
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }
  inv := crossingInflateKExtInv k i
  hom_inv_id := by
    let B := (crossingFD k).toDGA
    let M := tensorObj (crossingKBim k) (psGraphMod k i)
    let N := Bimodule.regular (crossingInclC k)
    let I := crossingInflateK k i
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro z
    refine tensorObj_induction N M
      (P := fun w ↦ (crossingInflateKExtInv k i).toFun
        ((regularLift (crossingInclC k) (N := I)
          ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ _ hx ↦ hx, rfl⟩).toFun w) = w)
      (by rw [map_zero, map_zero])
      (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
      (fun r w hw ↦ by rw [map_smul, map_smul, hw]) (fun x b ↦ ?_) z
    let b' : B.A := b
    let fId : M ⟶ restrictScalars (crossingInclC k) I :=
      ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ _ hx ↦ hx, rfl⟩
    have hp := regularLift_pure (crossingInclC k) fId x b'
    change (crossingInflateKExtInv k i).toFun
        ((regularLift (crossingInclC k) fId).toFun ((tensorPure N M).toLinearMap x b')) =
      (tensorPure N M).toLinearMap x b'
    rw [hp]
    let xI : I.M := x
    change (crossingInflateKExtInv k i).toFun (let _ := I.rmodule; op b' • xI) =
      (tensorPure N M).toLinearMap x b'
    rw [(crossingInflateKExtInv k i).map_smul x b']
    change (letI := (tensorObj N M).rmodule; op b' • (tensorPure N M).toLinearMap x (1 : B.A)) = _
    rw [← (tensorPure N M).map_right x (1 : B.A) b']
    change (tensorPure N M).toLinearMap x ((1 : B.A) * b') = _
    rw [one_mul]
  inv_hom_id := by
    let B := (crossingFD k).toDGA
    let M := tensorObj (crossingKBim k) (psGraphMod k i)
    let N := Bimodule.regular (crossingInclC k)
    let I := crossingInflateK k i
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
    let fId : M ⟶ restrictScalars (crossingInclC k) I :=
      ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ _ hx ↦ hx, rfl⟩
    let x' : M.M := x
    change (regularLift (crossingInclC k) fId).toFun ((tensorPure N M).toLinearMap x' (1 : B.A)) = x'
    rw [regularLift_pure (crossingInclC k) fId x' (1 : B.A)]
    exact one_smul B.Aᵐᵒᵖ x

/-- Linear inclusion `K →ₗ[k] B` sending `m ↦ ⟨0, m⟩`. -/
def crossingInK : (crossingKBim k).rightModule.M →ₗ[k] (crossingFD k).toDGA.A where
  toFun m := ⟨0, m⟩
  map_add' _ _ := SquareZeroExtCarrier.ext (add_zero (0 : (puncturedSquareFD k).toDGA.A)).symm rfl
  map_smul' r _ := by
    let z : (puncturedSquareFD k).toDGA.A := 0
    have hz : z = r • z := (smul_zero r).symm
    exact SquareZeroExtCarrier.ext hz rfl

/-- Balanced bilinear map `Y_i × K → (Y_i ⊗_C B)|_C` for `crossingTriIncl`. -/
def crossingTriInclBil (i : ℕ) :
    BalancedBilinearMap (psGraphMod k i) (crossingKBim k)
      (restrictScalars (crossingInclC k)
        (tensorObj (Bimodule.regular (crossingInclC k)) (psGraphMod k i))) where
  toLinearMap :=
    { toFun := fun y ↦ (tensorPure (Bimodule.regular (crossingInclC k)) (psGraphMod k i)).toLinearMap y |>.comp
        (crossingInK k)
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun m ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      map_smul' := fun r y ↦ LinearMap.ext fun m ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply] }
  map_right y m c := by
    let B := (crossingFD k).toDGA
    let Y := psGraphMod k i
    let K := crossingKBim k
    let NB := Bimodule.regular (crossingInclC k)
    let T := tensorObj NB Y
    change (tensorPure NB Y).toLinearMap y (⟨0, letI := K.rightModule.rmodule; op c • m⟩ : B.A) =
      (letI := T.rmodule; op ((crossingInclC k).toAlgebraHom c) •
        (tensorPure NB Y).toLinearMap y (⟨0, m⟩ : B.A))
    rw [← (tensorPure NB Y).map_right y (⟨0, m⟩ : B.A) ((crossingInclC k).toAlgebraHom c)]
    congr 1; apply SquareZeroExtCarrier.ext
    · exact (zero_mul c).symm
    · change (letI := K.rightModule.rmodule; op c • m) =
        SquareZeroExtCarrier.leftAct (J := K) 0 0 + (letI := K.rightModule.rmodule; op c • m)
      rw [SquareZeroExtCarrier.leftAct_zero_right, zero_add]
  balance p q r y m c := by
    let C := (puncturedSquareFD k).toDGA
    let B := (crossingFD k).toDGA
    let Y := psGraphMod k i
    let K := crossingKBim k
    let NB := Bimodule.regular (crossingInclC k)
    let mB : B.A := ⟨0, m.1⟩
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    change (tensorPure NB Y).toLinearMap (let _ := Y.rmodule; op c.1 • y.1) mB =
      (tensorPure NB Y).toLinearMap y.1 (crossingInK k _)
    have hact : ∀ (u : K.rightModule.M),
        u = leftActionTotal C C K.rightModule K.leftAction.val c.1 m.1 →
        (tensorPure NB Y).toLinearMap (let _ := Y.rmodule; op c.1 • y.1) mB =
          (tensorPure NB Y).toLinearMap y.1 (crossingInK k u) := by
      rintro _ rfl
      rw [tensorPure_bal_regular]
      congr 1; apply SquareZeroExtCarrier.ext
      · exact mul_zero c.1
      · change SquareZeroExtCarrier.leftAct (J := K) c.1 m.1 +
            (let _ := K.rightModule.rmodule; op (0 : C.A) • (0 : K.rightModule.M)) =
          SquareZeroExtCarrier.leftAct (J := K) c.1 m.1
        rw [smul_zero, add_zero]
    refine hact _ ?_
    rw [leftActionTotal_apply C C K.rightModule K.leftAction.val r c,
      totalizeCochain_apply_of_eq C K.rightModule r q (q + r) rfl (K.leftAction.val.action r c) m]
    rfl
  map_grading p q y m :=
    (tensorPure (Bimodule.regular (crossingInclC k)) (psGraphMod k i)).map_grading p q y
      ⟨(⟨0, m.1⟩ : (crossingFD k).toDGA.A), ⟨zero_mem _, m.2⟩⟩
  map_d p y m := by
    let C := (puncturedSquareFD k).toDGA
    let B := (crossingFD k).toDGA
    let Y := psGraphMod k i
    let K := crossingKBim k
    let NB := Bimodule.regular (crossingInclC k)
    let T := tensorObj NB Y
    let mB : B.A := ⟨0, m⟩
    let wB : B.A := ⟨crossingOmegaMap k m, 0⟩
    let dmB : B.A := ⟨0, K.rightModule.d m⟩
    change T.d ((tensorPure NB Y).toLinearMap y.1 mB) =
      (tensorPure NB Y).toLinearMap (Y.d y.1) mB +
        (p.negOnePow : ℤ) • (tensorPure NB Y).toLinearMap y.1 dmB
    rw [(tensorPure NB Y).map_d p y mB]
    congr 1; congr 1
    have hd : B.d mB = wB + dmB :=
      SquareZeroExtCarrier.ext
        (by change C.d 0 + crossingOmegaMap k m = crossingOmegaMap k m + 0
            rw [map_zero, zero_add, add_zero])
        (by change K.rightModule.d m = 0 + K.rightModule.d m; rw [zero_add])
    change (tensorPure NB Y).toLinearMap y.1 (B.d mB) = _
    rw [hd, map_add, show wB = (crossingInclC k).toAlgebraHom (crossingOmegaMap k m) * (1 : B.A) from by
      rw [mul_one]; rfl, ← tensorPure_bal_regular, psGraphMod_act_crossingOmegaMap,
      map_zero (tensorPure NB Y).toLinearMap, LinearMap.zero_apply, zero_add]

/-- The underlying `C`-linear DG map of `crossingTriIncl`. -/
def crossingTriInclC (i : ℕ) :
    tensorObj (crossingKBim k) (psGraphMod k i) ⟶
      restrictScalars (crossingInclC k)
        (tensorObj (Bimodule.regular (crossingInclC k)) (psGraphMod k i)) :=
  Classical.choose ((tensorDGFunctor (crossingKBim k)).universal (psGraphMod k i) _
    (crossingTriInclBil k i))

lemma crossingTriInclC_pure (i : ℕ) (y : (psGraphMod k i).M) (m : (crossingKBim k).rightModule.M) :
    (crossingTriInclC k i).toFun ((tensorPure (crossingKBim k) (psGraphMod k i)).toLinearMap y m) =
      (tensorPure (Bimodule.regular (crossingInclC k)) (psGraphMod k i)).toLinearMap y
        (⟨0, m⟩ : (crossingFD k).toDGA.A) :=
  (Classical.choose_spec ((tensorDGFunctor (crossingKBim k)).universal (psGraphMod k i) _
    (crossingTriInclBil k i))).1 y m

/-- The inclusion `inflate(Y_i ⊗_C K) ⟶ Y_i ⊗_C B` sending `y ⊗ m ↦ y ⊗ ⟨0, m⟩`. -/
def crossingTriIncl (i : ℕ) :
    crossingInflateK k i ⟶
      tensorObj (Bimodule.regular (crossingInclC k)) (psGraphMod k i) where
  toFun := (crossingTriInclC k i).toFun
  map_smul z b := by
    let B := (crossingFD k).toDGA
    let Y := psGraphMod k i
    let K := crossingKBim k
    let NB := Bimodule.regular (crossingInclC k)
    let T := tensorObj NB Y
    let := (crossingInflateK k i).rmodule; let := T.rmodule
    refine tensorObj_induction K Y
      (P := fun w ↦
        let wI : (crossingInflateK k i).M := w
        let fw : T.M := (crossingTriInclC k i).toFun w
        let fbw : T.M := (crossingTriInclC k i).toFun (op b • wI)
        fbw = op b • fw)
      (by
        dsimp only
        let zI : (crossingInflateK k i).M := 0
        rw [show op b • zI = 0 from smul_zero _, map_zero, smul_zero])
      (fun w₁ w₂ h₁ h₂ ↦ by
        dsimp only at h₁ h₂ ⊢
        let w₁I : (crossingInflateK k i).M := w₁
        let w₂I : (crossingInflateK k i).M := w₂
        rw [show op b • (w₁I + w₂I) = op b • w₁I + op b • w₂I from smul_add _ _ _,
          map_add, map_add, smul_add, h₁, h₂])
      (fun r w hw ↦ by
        dsimp only at hw ⊢
        let wI : (crossingInflateK k i).M := w
        let fw : T.M := (crossingTriInclC k i).toFun w
        have h1 : (crossingTriInclC k i).toFun (r • wI) = r • fw :=
          (crossingTriInclC k i).toFun.map_smul r w
        rw [show op b • (r • wI) = r • (op b • wI) from smul_comm (op b) r wI,
          show (crossingTriInclC k i).toFun (r • (op b • wI)) = r • (crossingTriInclC k i).toFun (op b • wI) from
            (crossingTriInclC k i).toFun.map_smul r _,
          h1]
        change r • ((crossingTriInclC k i).toFun (op b • wI) : T.M) = op b • (r • fw)
        rw [smul_comm (op b) r fw, hw]) (fun y m ↦ ?_) z
    dsimp only
    let pI : (crossingInflateK k i).M := (tensorPure K Y).toLinearMap y m
    let fp : T.M := (crossingTriInclC k i).toFun ((tensorPure K Y).toLinearMap y m)
    change ((crossingTriInclC k i).toFun (op b • pI) : T.M) = op b • fp
    have hsm : op b • pI = (tensorPure K Y).toLinearMap y (let _ := K.rightModule.rmodule; op b.fst • m) :=
      (crossingInflateK_smul k i b pI).trans ((tensorPure K Y).map_right y m b.fst).symm
    have hfp : fp = (tensorPure NB Y).toLinearMap y (⟨0, m⟩ : B.A) := crossingTriInclC_pure k i y m
    rw [hsm, hfp, crossingTriInclC_pure, ← (tensorPure NB Y).map_right y (⟨0, m⟩ : B.A) b]
    congr 1; apply SquareZeroExtCarrier.ext
    · exact (zero_mul b.fst).symm
    · change (letI := K.rightModule.rmodule; op b.fst • m) =
        SquareZeroExtCarrier.leftAct (J := K) 0 b.snd +
          (letI := K.rightModule.rmodule; op b.fst • m)
      rw [SquareZeroExtCarrier.leftAct_zero_left, zero_add]
  map_grading := (crossingTriInclC k i).map_grading
  map_d := (crossingTriInclC k i).map_d

lemma crossingTriIncl_pure (i : ℕ) (y : (psGraphMod k i).M) (m : (crossingKBim k).rightModule.M) :
    (crossingTriIncl k i).toFun ((tensorPure (crossingKBim k) (psGraphMod k i)).toLinearMap y m) =
      (tensorPure (Bimodule.regular (crossingInclC k)) (psGraphMod k i)).toLinearMap y
        (⟨0, m⟩ : (crossingFD k).toDGA.A) :=
  crossingTriInclC_pure k i y m

/-- The multiplication surjection `Y_i ⊗_C B ⟶ U_i` sending `y ⊗ b ↦ op b • y`. -/
def crossingTriProj (i : ℕ) :
    tensorObj (Bimodule.regular (crossingInclC k)) (psGraphMod k i) ⟶ crossingGraphMod k i :=
  regularLift (crossingInclC k)
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }

lemma crossingTriProj_pure (i : ℕ) (y : (psGraphMod k i).M) (b : (crossingFD k).toDGA.A) :
    (crossingTriProj k i).toFun
        ((tensorPure (Bimodule.regular (crossingInclC k)) (psGraphMod k i)).toLinearMap y b) =
      (let _ := (crossingGraphMod k i).rmodule; let yU : (crossingGraphMod k i).M := y; op b • yU) :=
  regularLift_pure (crossingInclC k) _ y b

/-- The variation short exact sequence `0 → inflate(Y_i ⊗_C K) → Y_i ⊗_C B → U_i → 0` is
graded-split exact, giving a distinguished triangle in `D(B)`. -/
theorem exists_crossing_distTriang (i : ℕ) :
    ∃ δ : (toD k (crossingFD k).toDGA).obj (crossingGraphMod k i) ⟶
        ((toD k (crossingFD k).toDGA).obj (crossingInflateK k i))⟦(1 : ℤ)⟧,
      Triangle.mk ((toD k (crossingFD k).toDGA).map (crossingTriIncl k i))
        ((toD k (crossingFD k).toDGA).map (crossingTriProj k i)) δ ∈
        distTriang (derivedCategory' (crossingFD k).toDGA) := by
  let C := (puncturedSquareFD k).toDGA
  let B := (crossingFD k).toDGA
  let Y := psGraphMod k i
  let K := crossingKBim k
  let NB := Bimodule.regular (crossingInclC k)
  let I := crossingInflateK k i
  let U := crossingGraphMod k i
  let ι := crossingTriIncl k i
  let π := crossingTriProj k i
  have hπι : ι ≫ π = 0 := by
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro z
    refine tensorObj_induction K Y (P := fun w ↦ π.toFun (ι.toFun w) = 0)
      (by rw [map_zero, map_zero])
      (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂, add_zero])
      (fun r w hw ↦ by rw [map_smul, map_smul, hw, smul_zero]) (fun y m ↦ ?_) z
    rw [crossingTriIncl_pure, crossingTriProj_pure]
    let E := dgExtModule (graphModPin k i) (graphModPin k i)
    let _ := E.rmodule
    let yE : E.M := y
    change op ((crossingProjAA k).toAlgebraHom ⟨0, m⟩) • yE = 0
    simp [crossingProjAA]
  let oneB : NB.rightModule.M := (1 : B.A)
  let σ : U.M →ₗ[k] (tensorObj NB Y).M := (tensorPure NB Y).toLinearMap.flip oneB
  have hσ_gr : ∀ (n : ℤ) (y : U.M), y ∈ U.grading n → σ y ∈ (tensorObj NB Y).grading n :=
    fun n y hy ↦ by
      have hone : (1 : B.A) ∈ B.grading 0 := SetLike.GradedOne.one_mem
      have h := (tensorPure NB Y).map_grading n 0 ⟨y, hy⟩ ⟨oneB, hone⟩
      rwa [add_zero] at h
  have hπσ : ∀ y : U.M, π.toFun (σ y) = y := fun y ↦ by
    change (crossingTriProj k i).toFun ((tensorPure NB Y).toLinearMap y (1 : B.A)) = y
    rw [crossingTriProj_pure]; exact one_smul B.Aᵐᵒᵖ y
  let prK : B.A →ₗ[k] K.rightModule.M :=
    { toFun := fun b ↦ b.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let P : DifferentialGradedModule.{0, 0, 0} (degreeZero k k) :=
    restrictScalars C.baseHom (tensorObj K Y)
  obtain ⟨ρ, hρ_gr, hρ_pure⟩ := exists_liftTensorGradedBil k (crossingInclC k) Y P
    { toFun := fun y ↦ (tensorPure K Y).toLinearMap y |>.comp prK
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun b ↦ by simp [map_add]
      map_smul' := fun r y ↦ LinearMap.ext fun b ↦ by simp [map_smul] }
    (fun p q y b hy hb ↦ (tensorPure K Y).map_grading p q ⟨y, hy⟩ ⟨b.snd, hb.2⟩)
    (fun c y b ↦ by
      have := Y.decomposition; let _ := Y.rmodule
      change (tensorPure K Y).toLinearMap (op c • y) b.snd =
        (tensorPure K Y).toLinearMap y
          (SquareZeroExtCarrier.leftAct (J := K) c b.snd +
            (let _ := K.rightModule.rmodule; op b.fst • (0 : K.rightModule.M)))
      rw [smul_zero, add_zero]
      induction y using DirectSum.Decomposition.inductionOn Y.grading with
      | zero => simp [smul_zero, map_zero]
      | add y₁ y₂ h₁ h₂ => simp only [smul_add, map_add, LinearMap.add_apply, h₁, h₂]
      | @homogeneous p y =>
      induction c using DirectSum.Decomposition.inductionOn C.grading with
      | zero => simp [SquareZeroExtCarrier.leftAct_zero_left, map_zero]
      | add c₁ c₂ h₁ h₂ =>
        simp only [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply,
          SquareZeroExtCarrier.leftAct_add_left, h₁, h₂]
      | @homogeneous r c =>
      induction b using DirectSum.Decomposition.inductionOn B.grading with
      | zero => simp [SquareZeroExtCarrier.leftAct_zero_right, map_zero]
      | add b₁ b₂ h₁ h₂ =>
        change (tensorPure K Y).toLinearMap (op c.1 • y.1) (b₁.snd + b₂.snd) =
          (tensorPure K Y).toLinearMap y.1 (SquareZeroExtCarrier.leftAct (J := K) c.1 (b₁.snd + b₂.snd))
        rw [SquareZeroExtCarrier.leftAct_add_right, map_add, map_add, h₁, h₂]
      | @homogeneous q b =>
        exact ((tensorPure K Y).balance p q r y ⟨b.1.snd, b.2.2⟩ c).trans (by
          congr 1
          change _ = leftActionTotal C C K.rightModule K.leftAction.val c.1 b.1.snd
          rw [leftActionTotal_apply C C K.rightModule K.leftAction.val r c,
            totalizeCochain_apply_of_eq C K.rightModule r q (q + r) rfl
              (K.leftAction.val.action r c) ⟨b.1.snd, b.2.2⟩]; rfl)
    )
  have hρ_ι : ∀ z : I.M, ρ (ι.toFun z) = z := fun z ↦ by
    refine tensorObj_induction K Y (P := fun w ↦ ρ (ι.toFun w) = w)
      (by rw [map_zero, map_zero])
      (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
      (fun r w hw ↦ by rw [map_smul, map_smul, hw]) (fun y m ↦ ?_) z
    rw [crossingTriIncl_pure, hρ_pure]; rfl
  have hsum : ∀ z : (tensorObj NB Y).M, σ (π.toFun z) + ι.toFun (ρ z) = z := fun z ↦ by
    refine tensorObj_induction NB Y (P := fun w ↦ σ (π.toFun w) + ι.toFun (ρ w) = w)
      (by rw [map_zero, map_zero, map_zero, map_zero, add_zero])
      (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, add_add_add_comm, h₁, h₂])
      (fun r w hw ↦ by rw [map_smul, map_smul, map_smul, map_smul, ← smul_add, hw]) (fun y b ↦ ?_) z
    let b' : B.A := b
    change σ (π.toFun ((tensorPure NB Y).toLinearMap y b')) +
        ι.toFun (ρ ((tensorPure NB Y).toLinearMap y b')) = (tensorPure NB Y).toLinearMap y b'
    rw [crossingTriProj_pure, hρ_pure]
    change (tensorPure NB Y).toLinearMap (let _ := Y.rmodule; op b'.fst • y) (1 : B.A) +
        (crossingTriIncl k i).toFun ((tensorPure K Y).toLinearMap y b'.snd) =
      (tensorPure NB Y).toLinearMap y b'
    rw [crossingTriIncl_pure, tensorPure_bal_regular, mul_one, ← map_add]
    congr 1; exact SquareZeroExtCarrier.ext (add_zero b'.fst) (zero_add b'.snd)
  exact exists_distTriang_of_shortExact ι π hπι
    (fun z₁ z₂ h ↦ by rw [← hρ_ι z₁, ← hρ_ι z₂, h])
    (fun n y hy ↦ ⟨σ y, hσ_gr n y hy, hπσ y⟩)
    (fun n z hz hπz ↦ ⟨ρ z, hρ_gr n z hz, by have := hsum z; rw [hπz, map_zero, zero_add] at this; exact this⟩)

/-- `crossingInclC k : C ⟶ B` is left K-flat over any field `k`. -/
theorem tensorPreservesQuasiIso_crossingInclC :
    TensorPreservesQuasiIso (Bimodule.regular (crossingInclC k)) := by
  apply tensorPreservesQuasiIso_regular_of_isLeftKFlat
  let C := (puncturedSquareFD k).toDGA
  let B := (crossingFD k).toDGA
  let LC : Bimodule C (degreeZero k k) := regularRight C.baseHom
  let LB : Bimodule C (degreeZero k k) :=
    Bimodule.restrictRight B.baseHom (Bimodule.regular (crossingInclC k))
  let LK : Bimodule C (degreeZero k k) :=
    Bimodule.restrictRight C.baseHom (crossingKBim k)
  have hK_flat : IsLeftKFlat k LK := by
    intro Z hZ
    have hreg_bdd : ∀ q : ℤ, q < -(42 : ℤ) ∨ 0 < q → (regΔ C).grading q = ⊥ := by
      intro q hq
      ext x; simp only [Submodule.mem_bot]
      refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ zero_mem _⟩
      have hm := (regToTensorEquiv_mem C).mp hx
      rcases hq with hq | hq
      · have hbot := (puncturedSquareFD_isSupportedIn k).grading_eq_bot q (Or.inl hq)
        rw [hbot] at hm; exact (regToTensorEquiv C).injective (hm.trans (map_zero _).symm)
      · have hbot := (puncturedSquareFD_isSupportedIn k).grading_eq_bot q (Or.inr hq)
        rw [hbot] at hm; exact (regToTensorEquiv C).injective (hm.trans (map_zero _).symm)
    have hev_ac : (evalBimodule Z).rightModule.toCochainComplex.Acyclic :=
      acyclic_dgExtModule_left Z (regΔ C) hZ (-42) 0 hreg_bdd
    have ht_ac : (tensorObj (evalBimodule Z) (crossingKMod k)).toCochainComplex.Acyclic :=
      acyclic_tensorObj_of_cell (puncturedSquareFD k).envelopingFD (evalBimodule Z) hev_ac
        (crossingKMod_hasFiniteVertexCell k)
    have htK_ac : (tensorObj (crossingKBim k) Z).toCochainComplex.Acyclic :=
      (isZero_dQ_iff _).mp (((isZero_dQ_iff _).mpr ht_ac).of_iso
        ((toDerivedCategory' C).mapIso (evalTensorIso Z (crossingKMod k)).symm))
    have htK_res : (restrictScalars C.baseHom (tensorObj (crossingKBim k) Z)).toCochainComplex.Acyclic :=
      htK_ac
    let eR := (jhTensorCompFunctorRestrictRightIso k C.baseHom (crossingKBim k)).app Z
    exact (isZero_dQ_iff _).mp (((isZero_dQ_iff _).mpr htK_res).of_iso
      ((toDerivedCategory' (degreeZero k k)).mapIso eR))
  let inC : C.A →ₗ[k] B.A :=
    { toFun := fun c ↦ ⟨c, 0⟩
      map_add' := fun _ _ ↦ SquareZeroExtCarrier.ext rfl (add_zero 0).symm
      map_smul' := fun r _ ↦ SquareZeroExtCarrier.ext rfl (smul_zero r).symm }
  let prK : B.A →ₗ[k] (crossingKBim k).rightModule.M :=
    { toFun := fun b ↦ b.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let prC : B.A →ₗ[k] C.A :=
    { toFun := fun b ↦ b.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let inK : (crossingKBim k).rightModule.M →ₗ[k] B.A :=
    { toFun := fun m ↦ ⟨0, m⟩
      map_add' := fun _ _ ↦ SquareZeroExtCarrier.ext (add_zero 0).symm rfl
      map_smul' := fun r _ ↦ SquareZeroExtCarrier.ext (smul_zero r).symm rfl }
  have hleftC := leftActionTotal_restrictRight_regular k C.idHom
  have hleftB := leftActionTotal_restrictRight_regular k (crossingInclC k)
  have hleftK : ∀ (a : C.A) (m : LK.rightModule.M),
      leftActionTotal C (degreeZero k k) LK.rightModule LK.leftAction.val a m =
        SquareZeroExtCarrier.leftAct (J := crossingKBim k) a m := fun _ _ ↦ rfl
  let fB : LC ⟶ LB := mkLeftBimHom k (inC : LC.rightModule.M →ₗ[k] LB.rightModule.M)
    (fun _ _ hc ↦ ⟨hc, zero_mem _⟩)
    (fun c ↦ SquareZeroExtCarrier.ext
      (by change C.d c = C.d c + crossingOmegaMap k 0; rw [map_zero, add_zero])
      (by change (0 : (crossingKBim k).rightModule.M) = (crossingKBim k).rightModule.d 0; rw [map_zero]))
    (fun a c ↦
      let c' : C.A := c
      (congrArg inC (hleftC a c')).trans
        ((show inC (a * c') = (crossingInclC k).toAlgebraHom a * inC c' from
          SquareZeroExtCarrier.ext rfl (by
            change (0 : (crossingKBim k).rightModule.M) =
              SquareZeroExtCarrier.leftAct (J := crossingKBim k) a 0 +
                (let _ := (crossingKBim k).rightModule.rmodule; op c' • (0 : (crossingKBim k).rightModule.M))
            rw [SquareZeroExtCarrier.leftAct_zero_right, smul_zero, add_zero])).trans
          (hleftB a (inC c')).symm))
  let gB : LB ⟶ LK := mkLeftBimHom k (prK : LB.rightModule.M →ₗ[k] LK.rightModule.M)
    (fun _ _ hb ↦ hb.2)
    (fun _ ↦ rfl)
    (fun a b ↦
      let b' : B.A := b
      (congrArg prK (hleftB a b')).trans
        ((show prK ((crossingInclC k).toAlgebraHom a * b') =
            SquareZeroExtCarrier.leftAct (J := crossingKBim k) a b'.snd from by
          change SquareZeroExtCarrier.leftAct (J := crossingKBim k) a b'.snd +
            (let _ := (crossingKBim k).rightModule.rmodule; op b'.fst • (0 : (crossingKBim k).rightModule.M)) = _
          rw [smul_zero, add_zero]).trans (hleftK a (prK b')).symm))
  exact @isLeftKFlat_of_splitSES k _ C LC LB LK fB gB
    (prC : LB.rightModule.M →ₗ[k] LC.rightModule.M)
    (inK : LK.rightModule.M →ₗ[k] LB.rightModule.M)
    (fun _ _ hb ↦ hb.1)
    (fun a b ↦
      let b' : B.A := b
      (congrArg prC (hleftB a b')).trans (hleftC a (prC b')).symm)
    (fun _ _ hm ↦ ⟨zero_mem _, hm⟩)
    (fun a m ↦ (congrArg inK (hleftK a m)).trans (by
      let lhs : B.A := inK (SquareZeroExtCarrier.leftAct (J := crossingKBim k) a m)
      let rhs : B.A := (crossingInclC k).toAlgebraHom a * inK m
      have h : lhs = rhs :=
        SquareZeroExtCarrier.ext (mul_zero a).symm (by
          change SquareZeroExtCarrier.leftAct (J := crossingKBim k) a m =
            SquareZeroExtCarrier.leftAct (J := crossingKBim k) a m +
              (let _ := (crossingKBim k).rightModule.rmodule; op (0 : C.A) • (0 : (crossingKBim k).rightModule.M))
          rw [smul_zero, add_zero])
      exact h.trans (hleftB a (inK m)).symm))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun b ↦ SquareZeroExtCarrier.ext (add_zero _) (zero_add _))
    (isLeftKFlat_regularRight k C) hK_flat

lemma evalBimodule_leftOrthogonal_of_d_zero {C : DifferentialGradedAlgebra.{0, 0} k}
    (Y : DifferentialGradedModule.{0, 0, 0} C) (hYd : ∀ y : Y.M, Y.d y = 0) :
    (acyclic' C).leftOrthogonal
      ((toHomotopyCategory C).obj (evalBimodule Y).rightModule) := by
  let EU := evalBimodule Y
  refine (General.leftOrthogonal_acyclic_iff EU.rightModule).2 fun N hN g ↦ ?_
  let _ := N.module; let _ := N.rmodule; let _ := N.isScalarTower
  have hNac := (FiniteDirectedDGA.acyclic_iff_exists_d_eq N).mp hN
  let oneΔ : (regΔ C).M := (regToTensorEquiv C).symm 1
  have honeΔ_mem : oneΔ ∈ (regΔ C).grading 0 :=
    regToTensorEquiv_symm_mem C SetLike.GradedOne.one_mem
  have hd_oneΔ : (regΔ C).d oneΔ = 0 := by
    apply (regToTensorEquiv C).injective
    rw [regToTensorEquiv_d, LinearEquiv.apply_symm_apply, map_zero]
    exact DifferentialGradedAlgebra.d_one C
  have hpick : ∀ (p : ℤ) (y : Y.grading p), ∃ z ∈ N.grading (p - 1),
      N.d z = g.toFun (y.1 ⊗ₜ[k] oneΔ) := fun p y ↦ by
    apply hNac (p - 1)
    · rw [sub_add_cancel]
      exact g.map_grading p _ (by
        have h := dgExtTmul_mem Y (regΔ C) y.2 honeΔ_mem; rwa [add_zero] at h)
    · have hd := LinearMap.congr_fun g.map_d (y.1 ⊗ₜ[k] oneΔ)
      simp only [LinearMap.comp_apply] at hd
      rw [← hd]
      change g.toFun (dgExtDifferential Y (regΔ C) (y.1 ⊗ₜ[k] oneΔ)) = 0
      rw [dgExtDifferential_tmul Y (regΔ C) p y oneΔ, hYd, hd_oneΔ,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, add_zero, map_zero]
  let hdeg (p : ℤ) : Y.grading p →ₗ[k] N.grading (p - 1) :=
    let b := Module.Free.chooseBasis k (Y.grading p)
    b.constr k fun idx ↦ ⟨(hpick p (b idx)).choose, (hpick p (b idx)).choose_spec.1⟩
  have hhdeg_d : ∀ (p : ℤ) (y : Y.grading p), N.d (hdeg p y).1 = g.toFun (y.1 ⊗ₜ[k] oneΔ) := by
    intro p y
    let b := Module.Free.chooseBasis k (Y.grading p)
    have hy : y = (b.repr y).sum fun idx r ↦ r • b idx := (b.linearCombination_repr y).symm
    conv_lhs => rw [hy]
    conv_rhs => rw [hy]
    simp only [Finsupp.sum, map_sum, map_smul, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have htm : ((b.repr y idx • (b idx).1) ⊗ₜ[k] oneΔ : EU.rightModule.M) =
        b.repr y idx • ((b idx).1 ⊗ₜ[k] oneΔ : EU.rightModule.M) :=
      TensorProduct.smul_tmul' (b.repr y idx) (b idx).1 oneΔ
    rw [htm, map_smul g.toFun]
    refine congrArg (b.repr y idx • ·) ?_
    have hcb : hdeg p (b idx) = ⟨(hpick p (b idx)).choose, (hpick p (b idx)).choose_spec.1⟩ :=
      b.constr_basis k _ idx
    rw [hcb]
    exact (hpick p (b idx)).choose_spec.2
  have := Y.decomposition
  let h0 : Y.M →ₗ[k] N.M :=
    (DirectSum.toModule k ℤ N.M fun p ↦ (N.grading (p - 1)).subtype.comp (hdeg p)).comp
      (DirectSum.decomposeLinearEquiv Y.grading).toLinearMap
  have hh0_mem : ∀ (p : ℤ) (y : Y.M), y ∈ Y.grading p → h0 y ∈ N.grading (p - 1) := by
    intro p y hy
    simp only [h0, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem Y.grading hy,
      ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, Submodule.coe_subtype]
    exact (hdeg p ⟨y, hy⟩).2
  have hh0_d : ∀ y : Y.M, N.d (h0 y) = g.toFun (y ⊗ₜ[k] oneΔ) := by
    intro y
    induction y using DirectSum.Decomposition.inductionOn Y.grading with
    | zero => simp [map_zero, TensorProduct.zero_tmul]
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | @homogeneous p y =>
      simp only [h0, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe,
        ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, Submodule.coe_subtype]
      exact hhdeg_d p y
  let hBil : Y.M →ₗ[k] (regΔ C).M →ₗ[k] N.M :=
    { toFun := fun y ↦
        { toFun := fun x ↦ op (regToTensorEquiv C x) • h0 y
          map_add' := fun x₁ x₂ ↦ by rw [map_add, MulOpposite.op_add, add_smul]
          map_smul' := fun r x ↦ by rw [map_smul, MulOpposite.op_smul, smul_assoc]; rfl }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun x ↦ by
        change op (regToTensorEquiv C x) • h0 (y₁ + y₂) =
          op (regToTensorEquiv C x) • h0 y₁ + op (regToTensorEquiv C x) • h0 y₂
        rw [map_add, smul_add]
      map_smul' := fun r y ↦ LinearMap.ext fun x ↦ by
        change op (regToTensorEquiv C x) • h0 (r • y) = r • (op (regToTensorEquiv C x) • h0 y)
        rw [map_smul, smul_comm] }
  let hTot := TensorProduct.lift hBil
  refine ⟨{
    toLinearMap :=
      { toFun := hTot
        map_add' := hTot.map_add'
        map_smul' := fun c z ↦ by
          induction z using extInduction Y (regΔ C) with
          | h0 => simp [map_zero, smul_zero]
          | hadd z₁ z₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
          | htmul p q y x hy hx =>
            rcases c with ⟨c⟩
            have hact := evalBimodule_rightAct Y c y ⟨x, hx⟩
            change hTot (rightE Y c (y ⊗ₜ[k] x)) = _
            rw [hact]
            change op (regToTensorEquiv C ((regToTensorEquiv C).symm (regToTensorEquiv C x * c))) • h0 y =
              op c • (op (regToTensorEquiv C x) • h0 y)
            rw [LinearEquiv.apply_symm_apply, MulOpposite.op_mul, mul_smul] }
    map_grading := fun n z hz ↦ by
      refine Submodule.span_induction (p := fun w _ ↦ hTot w ∈ N.grading (n - 1))
        ?_ (by simp [map_zero])
        (fun w₁ w₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
        (fun r w _ hw ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hw) hz
      rintro _ ⟨p, q, y, x, hy, hx, rfl, rfl⟩
      change op (regToTensorEquiv C x) • h0 y ∈ N.grading (p + q - 1)
      have hm := N.smul_mem (p - 1) q _ _ (hh0_mem p y hy) ((regToTensorEquiv_mem C).mp hx)
      convert hm using 2; omega
    homotopy_eq := fun z ↦ by
      induction z using extInduction Y (regΔ C) with
      | h0 => simp [map_zero]
      | hadd z₁ z₂ h₁ h₂ =>
        change g.toFun (z₁ + z₂) - 0 = N.d (hTot (z₁ + z₂)) + hTot (EU.rightModule.d (z₁ + z₂))
        change g.toFun z₁ - 0 = N.d (hTot z₁) + hTot (EU.rightModule.d z₁) at h₁
        change g.toFun z₂ - 0 = N.d (hTot z₂) + hTot (EU.rightModule.d z₂) at h₂
        simp only [map_add]
        calc g.toFun z₁ + g.toFun z₂ - 0 = (g.toFun z₁ - 0) + (g.toFun z₂ - 0) := by abel
          _ = _ := by rw [h₁, h₂]; abel
      | htmul p q y x hy hx =>
        change g.toFun (y ⊗ₜ[k] x) - 0 =
          N.d (op (regToTensorEquiv C x) • h0 y) +
            hTot (dgExtDifferential Y (regΔ C) (y ⊗ₜ[k] x))
        rw [sub_zero, dgExtDifferential_tmul Y (regΔ C) p ⟨y, hy⟩ x, hYd,
          TensorProduct.zero_tmul, zero_add, map_zsmul]
        change g.toFun (y ⊗ₜ[k] x) =
          N.d (op (regToTensorEquiv C x) • h0 y) +
            (p.negOnePow : ℤ) • (op (regToTensorEquiv C ((regΔ C).d x)) • h0 y)
        rw [N.leibniz (p - 1) q _ _ (hh0_mem p y hy) ((regToTensorEquiv_mem C).mp hx), hh0_d,
          regToTensorEquiv_d]
        have hg_eq : op (regToTensorEquiv C x) • g.toFun (y ⊗ₜ[k] oneΔ) = g.toFun (y ⊗ₜ[k] x) := by
          rw [← g.map_smul (y ⊗ₜ[k] oneΔ) (regToTensorEquiv C x)]
          congr 1
          change rightE Y (regToTensorEquiv C x) (y ⊗ₜ[k] oneΔ) = y ⊗ₜ[k] x
          rw [evalBimodule_rightAct Y (regToTensorEquiv C x) y ⟨oneΔ, honeΔ_mem⟩]
          congr 1
          rw [(regToTensorEquiv C).apply_symm_apply (1 : C.A), one_mul,
            (regToTensorEquiv C).symm_apply_apply x]
        rw [hg_eq, add_assoc]
        have hsgn : ((p - 1).negOnePow : ℤ) + (p.negOnePow : ℤ) = 0 := by
          have : p = (p - 1) + 1 := by omega
          conv_rhs => rw [← add_neg_cancel ((p - 1).negOnePow : ℤ)]
          conv_lhs => rhs; rw [this, Int.negOnePow_succ, Units.val_neg]
        rw [← add_smul, hsgn, zero_smul, add_zero] }⟩

lemma evalBimodule_psGraphMod_leftOrthogonal (i : ℕ) :
    (acyclic' (puncturedSquareFD k).toDGA).leftOrthogonal
      ((toHomotopyCategory (puncturedSquareFD k).toDGA).obj
        (evalBimodule (psGraphMod k i)).rightModule) :=
  evalBimodule_leftOrthogonal_of_d_zero k (psGraphMod k i) (psGraphMod_d_eq_zero k i)

lemma crossingKTensor_leftOrthogonal (i : ℕ) :
    (acyclic' (puncturedSquareFD k).toDGA).leftOrthogonal
      ((toHomotopyCategory (puncturedSquareFD k).toDGA).obj
        (tensorObj (crossingKBim k) (psGraphMod k i))) :=
  ObjectProperty.prop_of_iso _
    ((toHomotopyCategory _).mapIso (evalTensorIso (psGraphMod k i) (crossingKMod k)))
    (leftOrthogonal_tensorObj_of_cell (puncturedSquareFD k).envelopingFD
      (evalBimodule (psGraphMod k i)) (evalBimodule_psGraphMod_leftOrthogonal k i)
      (crossingKMod_hasFiniteVertexCell k))

lemma crossingXYTensor_leftOrthogonal (i : ℕ) :
    (acyclic' (puncturedSquareFD k).toDGA).leftOrthogonal
      ((toHomotopyCategory (puncturedSquareFD k).toDGA).obj
        (tensorObj (bimOf (TwistCol.module (crossingXYData k))) (psGraphMod k i))) := by
  have hXYcell : (puncturedSquareFD k).envelopingFD.HasFiniteVertexCell
      (TwistCol.module (crossingXYData k)) :=
    hasFiniteVertexCell_of_rank (puncturedSquareFD k).envelopingFD 1 (crossingXYData k)
      (fun _ ↦ crossingKEnvVert k .xy)
      (fun _ ↦ by
        exact (p1SliceEnv_pt_idem k 4 5).symm.trans (crossingKData_f k .xy))
      (fun _ ↦ 0) (fun _ _ h ↦ absurd rfl h) rfl
  exact ObjectProperty.prop_of_iso _
    ((toHomotopyCategory _).mapIso (evalTensorIso (psGraphMod k i) (TwistCol.module (crossingXYData k))))
    (leftOrthogonal_tensorObj_of_cell (puncturedSquareFD k).envelopingFD
      (evalBimodule (psGraphMod k i)) (evalBimodule_psGraphMod_leftOrthogonal k i) hXYcell)

end VariationTriangle

end IntegralARC.Crossing
