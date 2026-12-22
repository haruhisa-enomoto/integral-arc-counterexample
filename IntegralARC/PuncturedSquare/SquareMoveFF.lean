/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.PuncturedSquare.SquareMoveStep1
public import IntegralARC.Kernel.HomologicalEpiRestriction
public import IntegralARC.Kernel.LocalizeMatrix

/-! # Full faithfulness of the first-coordinate shuffle successor functor (Lemma 4.3)

Builds the variation-kernel comparison map `psiKGen` / `psiK` (and `psiA` from `psiAGen`),
verifies strict compatibility with `varAlpha` and `varMu`, proves bijectivity of the induced maps
on `varA` and `varK` via `tensorLeftBim_equiv` and `hFF0`, and deduces full faithfulness
`IsIso (adjD (shuffleSuccBim1 ...)).counit` from the five lemma on the variation distinguished
triangles.
-/

@[expose] public noncomputable section

namespace IntegralARC.PuncturedSquare

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MulOpposite TauCeti TauCeti.PathAlgebra
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.Kernel IntegralARC.ProjectiveLine
open scoped TensorProduct GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

local instance (priority := high) smFFAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) smFFModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

private lemma sgn_add_ff (a b : ℤ) : ((a + b).negOnePow : ℤ) = (a.negOnePow : ℤ) * (b.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Units.val_mul]

section PsiAndFF

variable {R : Type} [CommRing R]
  {n₂ : ℕ} (Q₂₀ : Quiver.{0} (Fin n₂)) (D₂₀ : @QuiverDGData R _ n₂ Q₂₀)
  [Q₂ : Quiver.{0} (Fin n₂)] (D₂ : QuiverDGData R (n := n₂))
  (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
  (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
  (P₁U : @PinFreeSub R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R))
  (P₁V : @PinFreeSub R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
    (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R))
  (P₂ : SinglePinExt R (qAlg R Q₂₀ D₂₀) D₂ isPin₂)

lemma shuffleSuccHom1_mul_shufIdemR_left (v : Fin n₂) (s : _) (j i : SuccIdx) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    let eU := @shufIdemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ v
    let eV := @shufIdemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ v
    TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂)
      ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom (eV * s)) j i =
      eU * TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂)
        ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom s) j i := by
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  intro eU eV
  let T₁ := shuffleSuccData1 R D₂ isPin₂ hpf₂
  let ρ₁ := shuffleSuccHom1 R D₂ isPin₂ hpf₂
  rw [map_mul]
  change ∑ k, TwistEnd.val T₁ (ρ₁.toAlgebraHom eV) j k * TwistEnd.val T₁ (ρ₁.toAlgebraHom s) k i = _
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by
      rw [shuffleSuccHom1_val_inclR_idem R D₂ isPin₂ hpf₂ v j k, if_neg hk.symm, zero_mul]) (by simp),
    shuffleSuccHom1_val_inclR_idem R D₂ isPin₂ hpf₂ v j j, if_pos rfl]
  have hc := @shufInclL_comm_idemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ v
    ((p1SuccDataU R true).f j)
  change ((@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom
      ((p1SuccDataU R true).f j) * eU) * _ = _
  rw [hc, mul_assoc]
  exact congrArg (eU * ·) ((ρ₁.toAlgebraHom s).cut j i).1

lemma shuffleSuccHom1_mul_shufEta_left (s : _) (j i : SuccIdx) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    let ηU := @shufEta R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
    let ηV := @shufEta R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
    TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂)
      ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom (ηV * s)) j i =
      (((p1SuccDataU R true).deg j).negOnePow : ℤ) •
        (ηU * TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂)
          ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom s) j i) := by
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  intro ηU ηV
  let T₁ := shuffleSuccData1 R D₂ isPin₂ hpf₂
  let ρ₁ := shuffleSuccHom1 R D₂ isPin₂ hpf₂
  have hηm : (ofArrow (k := R) P₂.η : pathAlgebra R (Fin n₂)) ∈ D₂.algebra.grading (-1) := by
    rw [← P₂.η_deg]; exact ofArrow_mem_gradeBy D₂.degree P₂.η
  rw [map_mul]
  change ∑ k, TwistEnd.val T₁ (ρ₁.toAlgebraHom ηV) j k * TwistEnd.val T₁ (ρ₁.toAlgebraHom s) k i = _
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by
      rw [show TwistEnd.val T₁ (ρ₁.toAlgebraHom ηV) j k = _ from
        shuffleSuccHom1_val_inclR_homog R D₂ isPin₂ hpf₂ hηm j k, if_neg hk.symm, zero_mul]) (by simp),
    show TwistEnd.val T₁ (ρ₁.toAlgebraHom ηV) j j = _ from
      shuffleSuccHom1_val_inclR_homog R D₂ isPin₂ hpf₂ hηm j j, if_pos rfl,
    mul_neg_one, Int.negOnePow_neg, smul_mul_assoc]
  congr 1
  have hc := @shuffleInclL2_comm_R2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
    0 (-1) ((p1SuccDataU R true).f j) (ofArrow (k := R) P₂.η) ((p1SuccDataU R true).f_mem j) hηm
    (Or.inl ((p1SuccDataU_pinFree R).1 j))
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at hc
  change ((@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom
      ((p1SuccDataU R true).f j) *
      (@shuffleInclR2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom
        (ofArrow (k := R) P₂.η)) * _ = _
  rw [← hc, mul_assoc]
  exact congrArg (ηU * ·) ((ρ₁.toAlgebraHom s).cut j i).1

lemma cornerLeftBim_pure_balance
    {W : DifferentialGradedModule.{0, 0, 0} (p1LocU R false)} (w : W.M)
    (a : (p1LocU R false).A)
    (hP₁U : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) P₁U = p1LocForgetU R)
    (s : _) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    let SU := @shuffleDGA2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
    let e₅U := @shufIdemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅
    let T₅U := idemLeftData e₅U
      (@shufIdemR_mem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
      (@shufIdemR_idem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
      (@shufIdemR_d R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
    let NKU := @cornerLeftBim R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
      (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂
    let aL : SU.A := (@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂).toAlgebraHom ((p1LocForgetU R).toAlgebraHom a)
    (tensorPure NKU W).toLinearMap (W.rmodule.smul (op a) w) s =
      (tensorPure NKU W).toLinearMap w
        ⟨fun _ ↦ aL * TwistCol.ent T₅U s (), fun _ ↦ by
          change e₅U * (aL * TwistCol.ent T₅U s ()) = aL * TwistCol.ent T₅U s ()
          rw [← mul_assoc, ← @shufInclL_comm_idemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
            (p1DrinU_pinFree R) hpf₂ P₂.v₅, mul_assoc]
          exact congrArg (aL * ·) ((show TwistCol.sub T₅U from s).2 ())⟩ := by
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  intro SU e₅U T₅U NKU aL
  letI := W.rmodule
  change (tensorPure NKU W).toLinearMap (op a • w) s = _
  induction w using DirectSum.Decomposition.inductionOn W.grading with
  | zero =>
    rw [smul_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  | add w₁ w₂ h₁ h₂ =>
    rw [smul_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, h₁, h₂]
  | @homogeneous p w =>
    revert aL
    induction a using DirectSum.Decomposition.inductionOn (p1LocU R false).grading with
    | zero =>
      intro aL
      rw [MulOpposite.op_zero, zero_smul, map_zero, LinearMap.zero_apply]
      have hz : (⟨fun _ ↦ aL * TwistCol.ent T₅U s (), fun _ ↦ by
          change e₅U * (aL * TwistCol.ent T₅U s ()) = aL * TwistCol.ent T₅U s ()
          rw [← mul_assoc, ← @shufInclL_comm_idemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
            (p1DrinU_pinFree R) hpf₂ P₂.v₅, mul_assoc]
          exact congrArg (aL * ·) ((show TwistCol.sub T₅U from s).2 ())⟩ : NKU.rightModule.M) = 0 := by
        apply TwistCol.ent_ext T₅U; funext _
        change (@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
          (p1DrinU_pinFree R) hpf₂).toAlgebraHom ((p1LocForgetU R).toAlgebraHom 0) * _ = 0
        rw [map_zero, map_zero, zero_mul]
      rw [hz, map_zero]
    | add a₁ a₂ h₁ h₂ =>
      intro aL
      rw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, h₁, h₂, ← map_add]
      congr 1; apply TwistCol.ent_ext T₅U; funext _
      change _ = aL * TwistCol.ent T₅U s ()
      exact ((congrArg (· * TwistCol.ent T₅U s ()) (by
        dsimp only [aL]; rw [map_add, map_add])).trans (add_mul _ _ _)).symm
    | @homogeneous m a =>
      intro aL
      have ha_eq : aL = (@shufInclL₀ R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) D₂
          (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U).toAlgebraHom a.1 :=
        congrArg (fun g : (p1LocU R false).Hom (p1LocU R true) ↦
          (@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
            (p1DrinU_pinFree R) hpf₂).toAlgebraHom (g.toAlgebraHom a.1)) hP₁U.symm
      induction s using DirectSum.Decomposition.inductionOn NKU.rightModule.grading with
      | zero =>
        rw [map_zero]
        have hz : (⟨fun _ ↦ aL * TwistCol.ent T₅U (0 : NKU.rightModule.M) (), fun _ ↦ by
            change e₅U * (aL * TwistCol.ent T₅U (0 : NKU.rightModule.M) ()) = _
            rw [show TwistCol.ent T₅U (0 : NKU.rightModule.M) () = 0 from rfl, mul_zero, mul_zero]⟩ : NKU.rightModule.M) = 0 :=
          TwistCol.ent_ext T₅U (funext fun _ ↦ mul_zero _)
        rw [hz, map_zero]
      | add s₁ s₂ h₁ h₂ =>
        rw [map_add, h₁, h₂, ← map_add]
        congr 1; apply TwistCol.ent_ext T₅U; funext _
        exact (mul_add aL (TwistCol.ent T₅U s₁ ()) (TwistCol.ent T₅U s₂ ())).symm
      | @homogeneous q s =>
        have hbal := (tensorPure NKU W).balance p q m w s a
        refine hbal.trans (congrArg ((tensorPure NKU W).toLinearMap w.1) (TwistCol.ent_ext T₅U (funext fun () ↦ ?_)))
        exact (@idemLeftBim_leftAct R _ SU (p1LocU R false)
          (@shufInclL₀ R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
            (p1DrinU_pinFree R) hpf₂ P₁U) e₅U
            (@shufIdemR_mem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
            (@shufIdemR_idem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
            (@shufIdemR_d R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
            (fun b ↦ @shufInclL_comm_idemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
              (p1DrinU_pinFree R) hpf₂ P₂.v₅ _) m q a s).trans (by rw [← ha_eq]; rfl)

/-- Helper: general comparison map for `cornerLeftBim` tensoring,
`psiKGen W : W_V ⊗_{V₀} (e₅ · S_V) ⟶ G (W ⊗_{U₀} (e₅ · S_U))` where `W_V = twistRowMod T₀ W ρ₀`. -/
def psiKGen
    (hP₁U : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) P₁U = p1LocForgetU R) (hP₁V : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) P₁V = p1LocForgetV R)
    (W : DifferentialGradedModule.{0, 0, 0} (p1LocU R false)) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    let NKU := @cornerLeftBim R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
      (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂
    let NKV := @cornerLeftBim R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
      (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂
    tensorObj NKV (twistRowMod (p1SuccDataU R false) W (p1SuccHom R false)) ⟶
      twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂) (tensorObj NKU W)
        (shuffleSuccHom1 R D₂ isPin₂ hpf₂) := by
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  intro NKU NKV
  let SU := @shuffleDGA2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
  let SV := @shuffleDGA2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂
  let e₅U := @shufIdemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅
  let e₅V := @shufIdemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅
  let T₅U := idemLeftData e₅U
    (@shufIdemR_mem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
    (@shufIdemR_idem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
    (@shufIdemR_d R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
  let T₅V := idemLeftData e₅V
    (@shufIdemR_mem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
    (@shufIdemR_idem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
    (@shufIdemR_d R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
  let T₁ := shuffleSuccData1 R D₂ isPin₂ hpf₂
  let ρ₁ := shuffleSuccHom1 R D₂ isPin₂ hpf₂
  let T₀ := p1SuccDataU R false
  let ρ₀ := p1SuccHom R false
  let WV := twistRowMod T₀ W ρ₀
  let WU := tensorObj NKU W
  let pU := (tensorPure NKU W).toLinearMap
  let mkK (u : SU.A) (hu : e₅U * u = u) : NKU.rightModule.M := ⟨fun _ ↦ u, fun _ ↦ hu⟩
  let entV (s : NKV.rightModule.M) : SV.A := TwistCol.ent T₅V s ()
  have hcut : ∀ (s : NKV.rightModule.M) (j i : SuccIdx),
      e₅U * TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s)) j i =
        TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s)) j i := fun s j i ↦ by
    rw [← shuffleSuccHom1_mul_shufIdemR_left D₂ isPin₂ hpf₂ P₂.v₅ (entV s) j i]
    exact congrArg (fun x ↦ TwistEnd.val T₁ (ρ₁.toAlgebraHom x) j i) ((show TwistCol.sub T₅V from s).2 ())
  have hdsV : ∀ s : NKV.rightModule.M, entV (NKV.rightModule.d s) = SV.d (entV s) := fun s ↦ by
    change TwistCol.ent T₅V ((TwistCol.module T₅V).d s) () = SV.d (entV s)
    rw [TwistCol.ent_d]; simp only [T₅V, idemLeftData, TwistCol.sgn, zero_mul, Int.negOnePow_zero,
      Units.val_one, one_zsmul, Finset.sum_const_zero, zero_add]; rfl
  have hdsU : ∀ (u : SU.A) (hu : e₅U * u = u) (hdu : e₅U * SU.d u = SU.d u),
      NKU.rightModule.d (mkK u hu) = mkK (SU.d u) hdu := fun u hu hdu ↦ by
    apply TwistCol.ent_ext T₅U; funext ()
    change TwistCol.ent T₅U ((TwistCol.module T₅U).d (mkK u hu)) () = SU.d u
    rw [TwistCol.ent_d]; simp only [T₅U, idemLeftData, TwistCol.sgn, zero_mul, Int.negOnePow_zero,
      Units.val_one, one_zsmul, Finset.sum_const_zero, zero_add]; rfl
  letI := WU.rmodule
  refine bimTensorLift NKV WV (twistRowMod T₁ WU ρ₁)
    { toLinearMap :=
        { toFun := fun y ↦
            { toFun := fun s ↦
                (⟨fun i ↦ ∑ j, pU (twistRowEnt y j)
                    (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s)) j i) (hcut s j i)),
                  fun i ↦ by
                    change op (T₁.f i) • ∑ j, pU (twistRowEnt y j)
                      (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s)) j i) (hcut s j i)) = _
                    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                    exact ((tensorPure NKU W).map_right _ _ _).symm.trans
                      (congrArg (pU (twistRowEnt y j)) (TwistCol.ent_ext T₅U (funext fun () ↦
                        ((ρ₁.toAlgebraHom (entV s)).cut j i).2)))⟩ : TwistRow.sub T₁ WU)
              map_add' := fun s₁ s₂ ↦ twistRowExt fun i ↦ by
                have hadd : ∀ j, mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV (s₁ + s₂))) j i) (hcut (s₁ + s₂) j i) =
                    mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s₁)) j i) (hcut s₁ j i) +
                    mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s₂)) j i) (hcut s₂ j i) := fun j ↦
                  TwistCol.ent_ext T₅U (funext fun () ↦ by
                    change TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s₁ + entV s₂)) j i = _
                    rw [map_add]; rfl)
                change (∑ j, pU (twistRowEnt y j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV (s₁ + s₂))) j i) (hcut (s₁ + s₂) j i))) =
                  (∑ j, pU (twistRowEnt y j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s₁)) j i) (hcut s₁ j i))) +
                    ∑ j, pU (twistRowEnt y j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s₂)) j i) (hcut s₂ j i))
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ ↦ by rw [hadd j, map_add]
              map_smul' := fun r s ↦ twistRowExt fun i ↦ by
                have hsm : ∀ j, mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV (r • s))) j i) (hcut (r • s) j i) =
                    r • mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s)) j i) (hcut s j i) := fun j ↦
                  TwistCol.ent_ext T₅U (funext fun () ↦ by
                    change TwistEnd.val T₁ (ρ₁.toAlgebraHom (r • entV s)) j i = _
                    rw [map_smul]; rfl)
                change (∑ j, pU (twistRowEnt y j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV (r • s))) j i) (hcut (r • s) j i))) =
                  r • ∑ j, pU (twistRowEnt y j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s)) j i) (hcut s j i))
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by rw [hsm j, map_smul] }
          map_add' := fun y₁ y₂ ↦ LinearMap.ext fun s ↦ twistRowExt fun i ↦ by
            change (∑ j, pU (twistRowEnt y₁ j + twistRowEnt y₂ j)
                (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s)) j i) (hcut s j i))) =
              (∑ j, pU (twistRowEnt y₁ j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s)) j i) (hcut s j i))) +
                ∑ j, pU (twistRowEnt y₂ j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s)) j i) (hcut s j i))
            simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]
          map_smul' := fun r y ↦ LinearMap.ext fun s ↦ twistRowExt fun i ↦ by
            change (∑ j, pU (r • twistRowEnt y j)
                (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s)) j i) (hcut s j i))) =
              r • ∑ j, pU (twistRowEnt y j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s)) j i) (hcut s j i))
            simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum] }
      map_grading := fun p q y s i ↦ by
        change (∑ j, pU (twistRowEnt y.1 j)
            (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i))) ∈ WU.grading (p + q + T₁.deg i)
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        have hs' : entV s.1 ∈ SV.grading q := by
          have := s.2 (); rwa [show T₅V.deg () = 0 from rfl, sub_zero] at this
        have hkm : mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i) ∈
            NKU.rightModule.grading (q + T₁.deg i - T₁.deg j) := fun () ↦ by
          change TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i ∈ SU.grading (_ - 0)
          rw [sub_zero]; exact ρ₁.map_grading q (entV s.1) hs' j i
        have hm := (tensorPure NKU W).map_grading (p + T₀.deg j) (q + T₁.deg i - T₁.deg j)
          ⟨twistRowEnt y.1 j, y.2 j⟩ ⟨_, hkm⟩
        exact (show p + T₀.deg j + (q + T₁.deg i - T₁.deg j) = p + q + T₁.deg i by
          change p + T₁.deg j + (q + T₁.deg i - T₁.deg j) = p + q + T₁.deg i; ring) ▸ hm
      map_d := fun p y s ↦ by
        induction s using DirectSum.Decomposition.inductionOn NKV.rightModule.grading with
        | zero =>
          apply twistRowExt; intro i
          have h0 : ∀ j k, mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV (0 : NKV.rightModule.M))) j k) (hcut 0 j k) = 0 :=
            fun j k ↦ TwistCol.ent_ext T₅U (funext fun () ↦ by
              change TwistEnd.val T₁ (ρ₁.toAlgebraHom 0) j k = 0; rw [map_zero]; rfl)
          have hd0 : NKV.rightModule.d 0 = 0 := map_zero _
          change twistRowEnt ((twistRowMod T₁ WU ρ₁).d (twistRowMk _ _)) i =
            (∑ j, pU _ (mkK _ (hcut 0 j i))) + (p.negOnePow : ℤ) • ∑ j, pU _ (mkK _ (hcut (NKV.rightModule.d 0) j i))
          simp only [hd0, h0, map_zero, Finset.sum_const_zero, smul_zero, add_zero]
          exact congrArg (fun z ↦ twistRowEnt z i) (map_zero (twistRowMod T₁ WU ρ₁).d)
        | add a b ha hb =>
          let mk (u : NKV.rightModule.M) : (twistRowMod T₁ WU ρ₁).M :=
            twistRowMk (fun i ↦ ∑ j, pU (twistRowEnt y.1 j)
                (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV u)) j i) (hcut u j i)))
              (fun i ↦ by
                change op (T₁.f i) • ∑ j, pU (twistRowEnt y.1 j)
                  (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV u)) j i) (hcut u j i)) = _
                rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                exact ((tensorPure NKU W).map_right _ _ _).symm.trans
                  (congrArg (pU _) (TwistCol.ent_ext T₅U (funext fun () ↦ ((ρ₁.toAlgebraHom (entV u)).cut j i).2))))
          have hadd_mk : ∀ (z : SuccIdx → W.M) (u v : NKV.rightModule.M) (i : SuccIdx),
              (∑ j, pU (z j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV (u + v))) j i) (hcut (u + v) j i))) =
                (∑ j, pU (z j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV u)) j i) (hcut u j i))) +
                  ∑ j, pU (z j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV v)) j i) (hcut v j i)) := fun z u v i ↦ by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← map_add]; congr 1; apply TwistCol.ent_ext T₅U; funext ()
            change TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV u + entV v)) j i = _
            rw [map_add]; rfl
          have hmk_add : mk (a + b) = mk a + mk b := twistRowExt fun i ↦ hadd_mk (twistRowEnt y.1) a b i
          apply twistRowExt; intro i
          have ha' := congrArg (fun z ↦ twistRowEnt z i) ha
          have hb' := congrArg (fun z ↦ twistRowEnt z i) hb
          change twistRowEnt ((twistRowMod T₁ WU ρ₁).d (mk (a + b))) i =
            (∑ j, pU (twistRowEnt (WV.d y.1) j)
                (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV (a + b))) j i) (hcut (a + b) j i))) +
              (p.negOnePow : ℤ) • ∑ j, pU (twistRowEnt y.1 j)
                (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV (NKV.rightModule.d (a + b)))) j i) (hcut (NKV.rightModule.d (a + b)) j i))
          rw [hmk_add, map_add (twistRowMod T₁ WU ρ₁).d]
          change twistRowEnt ((twistRowMod T₁ WU ρ₁).d (mk a)) i + twistRowEnt ((twistRowMod T₁ WU ρ₁).d (mk b)) i = _
          have ha'' : twistRowEnt ((twistRowMod T₁ WU ρ₁).d (mk a)) i =
              (∑ j, pU (twistRowEnt (WV.d y.1) j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV a)) j i) (hcut a j i))) +
                (p.negOnePow : ℤ) • ∑ j, pU (twistRowEnt y.1 j)
                  (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV (NKV.rightModule.d a))) j i) (hcut (NKV.rightModule.d a) j i)) := ha'
          have hb'' : twistRowEnt ((twistRowMod T₁ WU ρ₁).d (mk b)) i =
              (∑ j, pU (twistRowEnt (WV.d y.1) j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV b)) j i) (hcut b j i))) +
                (p.negOnePow : ℤ) • ∑ j, pU (twistRowEnt y.1 j)
                  (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV (NKV.rightModule.d b))) j i) (hcut (NKV.rightModule.d b) j i)) := hb'
          rw [ha'', hb'', map_add NKV.rightModule.d, hadd_mk, hadd_mk, smul_add]; abel
        | @homogeneous q s =>
          have hs' : entV s.1 ∈ SV.grading q := by
            have := s.2 (); rwa [show T₅V.deg () = 0 from rfl, sub_zero] at this
          have hys_m : (⟨fun i ↦ ∑ j, pU (twistRowEnt y.1 j)
                (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i)),
              fun i ↦ by
                change op (T₁.f i) • ∑ j, pU (twistRowEnt y.1 j)
                  (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i)) = _
                rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                exact ((tensorPure NKU W).map_right _ _ _).symm.trans
                  (congrArg (pU _) (TwistCol.ent_ext T₅U (funext fun () ↦ ((ρ₁.toAlgebraHom (entV s.1)).cut j i).2)))⟩ :
                TwistRow.sub T₁ WU) ∈ TwistRow.gr T₁ WU (p + q) := fun i ↦ by
            change (∑ j, pU (twistRowEnt y.1 j)
              (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i))) ∈ WU.grading (p + q + T₁.deg i)
            refine Submodule.sum_mem _ fun j _ ↦ ?_
            have hkm : mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i) ∈
                NKU.rightModule.grading (q + T₁.deg i - T₁.deg j) := fun () ↦ by
              change TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i ∈ SU.grading (_ - 0)
              rw [sub_zero]; exact ρ₁.map_grading q (entV s.1) hs' j i
            have hm := (tensorPure NKU W).map_grading (p + T₀.deg j) (q + T₁.deg i - T₁.deg j)
              ⟨twistRowEnt y.1 j, y.2 j⟩ ⟨_, hkm⟩
            have heq : p + T₀.deg j + (q + T₁.deg i - T₁.deg j) = p + q + T₁.deg i := by
              change p + T₁.deg j + (q + T₁.deg i - T₁.deg j) = p + q + T₁.deg i; ring
            rwa [show p + T₀.deg j + (q + T₁.deg i - T₁.deg j) = p + q + T₁.deg i from heq] at hm
          apply twistRowExt; intro i
          change (twistRowDLin T₁ WU _).1 i = _
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [twistRowDLin_of_mem T₁ WU hys_m i]
          have hds_k : ∀ j, mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV (NKV.rightModule.d s.1))) j i)
              (hcut (NKV.rightModule.d s.1) j i) =
              (∑ k, mkK (T₁.δ j k * TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) k i) (by
                have hδc := (@shufInclL_comm_idemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
                  (p1DrinU_pinFree R) hpf₂ P₂.v₅ ((p1SuccDataU R true).δ j k)).symm
                change e₅U * T₁.δ j k = T₁.δ j k * e₅U at hδc
                rw [← mul_assoc, hδc, mul_assoc, hcut s.1 k i])) +
              TwistCol.sgn T₁ j • NKU.rightModule.d
                (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i)) -
              (q.negOnePow : ℤ) • ∑ k, mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j k * T₁.δ k i) (by
                rw [← mul_assoc, hcut s.1 j k]) := fun j ↦ by
            apply TwistCol.ent_ext T₅U; funext ()
            have hmd := TwistEnd.val_dLin_homog T₁ (ρ₁.map_grading q (entV s.1) hs') j i
            rw [← show ρ₁.toAlgebraHom (SV.d (entV s.1)) = TwistEnd.dLin T₁ (ρ₁.toAlgebraHom (entV s.1)) from ρ₁.map_d (entV s.1)] at hmd
            change TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV (NKV.rightModule.d s.1))) j i =
              (TwistCol.ent T₅U (∑ k, mkK _ _) () +
                TwistCol.sgn T₁ j • TwistCol.ent T₅U (NKU.rightModule.d (mkK _ (hcut s.1 j i))) ()) -
              (q.negOnePow : ℤ) • TwistCol.ent T₅U (∑ k, mkK _ _) ()
            rw [hdsV s.1, TwistCol.ent_sum, Finset.sum_apply, TwistCol.ent_sum, Finset.sum_apply,
              show TwistCol.ent T₅U (NKU.rightModule.d (mkK _ (hcut s.1 j i))) () =
                SU.d (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) from by
                  change TwistCol.ent T₅U ((TwistCol.module T₅U).d _) () = _
                  rw [TwistCol.ent_d]; simp only [T₅U, idemLeftData, TwistCol.sgn, zero_mul,
                    Int.negOnePow_zero, Units.val_one, one_zsmul, Finset.sum_const_zero, zero_add]; rfl]
            exact hmd
          change WU.d (∑ j, pU (twistRowEnt y.1 j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i))) -
              ((p + q).negOnePow : ℤ) • ∑ k, op (T₁.δ k i) •
                ∑ j, pU (twistRowEnt y.1 j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j k) (hcut s.1 j k)) =
            (∑ j, pU ((twistRowDLin T₀ W y.1).1 j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i))) +
              (p.negOnePow : ℤ) • ∑ j, pU (twistRowEnt y.1 j)
                (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV (NKV.rightModule.d s.1))) j i) (hcut (NKV.rightModule.d s.1) j i))
          have hpd : ∀ j, WU.d (pU (twistRowEnt y.1 j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i))) =
              pU (W.d (twistRowEnt y.1 j)) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i)) +
                ((p + T₀.deg j).negOnePow : ℤ) •
                  pU (twistRowEnt y.1 j) (NKU.rightModule.d (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i))) :=
            fun j ↦ (tensorPure NKU W).map_d (p + T₀.deg j) ⟨twistRowEnt y.1 j, y.2 j⟩ _
          simp only [map_sum, hpd, twistRowDLin_of_mem T₀ W y.2, hds_k, map_sub, LinearMap.sub_apply,
            map_zsmul, map_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.smul_sum, smul_add, smul_sub, smul_smul, LinearMap.sum_apply, LinearMap.smul_apply]
          have h1 : (∑ j, ((p + T₀.deg j).negOnePow : ℤ) •
                pU (twistRowEnt y.1 j) (NKU.rightModule.d (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i)))) =
              ∑ j, ((p.negOnePow : ℤ) * TwistCol.sgn T₁ j) •
                pU (twistRowEnt y.1 j) (NKU.rightModule.d (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i))) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [show T₀.deg j = T₁.deg j from rfl, sgn_add_ff]
          have h2 : (∑ k, ∑ j, ((p + q).negOnePow : ℤ) • op (T₁.δ k i) •
                pU (twistRowEnt y.1 j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j k) (hcut s.1 j k))) =
              ∑ j, ∑ k, ((p.negOnePow : ℤ) * (q.negOnePow : ℤ)) •
                pU (twistRowEnt y.1 j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j k * T₁.δ k i) (by
                  rw [← mul_assoc, hcut s.1 j k])) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [sgn_add_ff]
            exact congrArg (((p.negOnePow : ℤ) * (q.negOnePow : ℤ)) • ·)
              (((tensorPure NKU W).map_right (twistRowEnt y.1 j) _ (T₁.δ k i)).symm.trans
                (congrArg (pU (twistRowEnt y.1 j)) (TwistCol.ent_ext T₅U (funext fun () ↦ rfl))))
          have h3 : (∑ j, ∑ k, (p.negOnePow : ℤ) •
                pU (W.rmodule.smul (op (T₀.δ k j)) (twistRowEnt y.1 k))
                  (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i))) =
              ∑ j, ∑ k, (p.negOnePow : ℤ) •
                pU (twistRowEnt y.1 j) (mkK (T₁.δ j k * TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) k i) (by
                  have hδc := (@shufInclL_comm_idemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
                    (p1DrinU_pinFree R) hpf₂ P₂.v₅ ((p1SuccDataU R true).δ j k)).symm
                  change e₅U * T₁.δ j k = T₁.δ j k * e₅U at hδc
                  rw [← mul_assoc, hδc, mul_assoc, hcut s.1 k i])) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            congr 1
            refine (cornerLeftBim_pure_balance Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₂ (twistRowEnt y.1 j) (T₀.δ j k) hP₁U _).trans ?_
            exact congrArg (pU (twistRowEnt y.1 j)) (TwistCol.ent_ext T₅U (funext fun () ↦ by
              change (@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
                (p1DrinU_pinFree R) hpf₂).toAlgebraHom ((p1LocForgetU R).toAlgebraHom (T₀.δ j k)) * _ = _
              rw [p1LocForgetU_succDelta R j k]; rfl))
          have h0y : (∑ j, pU (W.d ((show TwistRow.sub T₀ W from y.1).1 j))
                (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i))) =
              ∑ j, pU (W.d (twistRowEnt y.1 j))
                (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i)) := rfl
          have h3' : (∑ j, ∑ k, (p.negOnePow : ℤ) •
                pU (W.rmodule.smul (op (T₀.δ k j)) ((show TwistRow.sub T₀ W from y.1).1 k))
                  (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i))) =
              ∑ j, ∑ k, (p.negOnePow : ℤ) •
                pU (W.rmodule.smul (op (T₀.δ k j)) (twistRowEnt y.1 k))
                  (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i)) := rfl
          rw [h0y, h3', h1, h2, h3]; abel
      balance := fun _ q m y s a ↦ twistRowExt fun i ↦ by
        have hact : entV ((show NKV.rightModule.grading (q + m) from
            (NKV.leftAction.val.action m a).v q (q + m) rfl s).1) =
            (@shuffleInclL2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
              (p1DrinV_pinFree R) hpf₂).toAlgebraHom ((p1LocForgetV R).toAlgebraHom a.1) * entV s.1 := by
          have h := @idemLeftBim_leftAct R _ SV (p1LocV R false)
            (@shufInclL₀ R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
              (p1DrinV_pinFree R) hpf₂ P₁V) e₅V _ _ _ _ m q a s
          exact h.trans (by
            change (@shuffleInclL2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
              (p1DrinV_pinFree R) hpf₂).toAlgebraHom (P₁V.forget.toAlgebraHom a.1) * _ = _
            rw [hP₁V]; rfl)
        have hsum_k : ∀ k, mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV
              ((show NKV.rightModule.grading (q + m) from (NKV.leftAction.val.action m a).v q (q + m) rfl s).1))) k i)
              (hcut _ k i) =
            ∑ j, mkK ((@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
                (p1DrinU_pinFree R) hpf₂).toAlgebraHom ((p1LocForgetU R).toAlgebraHom
                  (TwistEnd.val T₀ (ρ₀.toAlgebraHom a.1) k j)) *
                TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (by
              rw [← mul_assoc, ← @shufInclL_comm_idemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
                (p1DrinU_pinFree R) hpf₂ P₂.v₅, mul_assoc, hcut s.1 j i]) := fun k ↦ by
          apply TwistCol.ent_ext T₅U; funext ()
          rw [TwistCol.ent_sum, Finset.sum_apply]
          change TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV
              ((show NKV.rightModule.grading (q + m) from (NKV.leftAction.val.action m a).v q (q + m) rfl s).1))) k i =
            ∑ j, (@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
                (p1DrinU_pinFree R) hpf₂).toAlgebraHom ((p1LocForgetU R).toAlgebraHom
                  (TwistEnd.val T₀ (ρ₀.toAlgebraHom a.1) k j)) *
                TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i
          rw [hact, map_mul]
          change ∑ j, TwistEnd.val T₁ (ρ₁.toAlgebraHom ((@shuffleInclL2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂
              (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂).toAlgebraHom ((p1LocForgetV R).toAlgebraHom a.1))) k j *
              TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i = _
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [shuffleSuccHom1_val_inclL_forget D₂ isPin₂ hpf₂ a.1 k j]
        dsimp only [twistRowEnt]
        change (∑ j, pU (∑ k, W.rmodule.smul (op (TwistEnd.val T₀ (ρ₀.toAlgebraHom a.1) k j)) (twistRowEnt y.1 k))
              (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s.1)) j i) (hcut s.1 j i))) =
          ∑ k, pU (twistRowEnt y.1 k)
            (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV
              ((show NKV.rightModule.grading (q + m) from (NKV.leftAction.val.action m a).v q (q + m) rfl s).1))) k i)
              (hcut _ k i))
        simp only [hsum_k, map_sum, LinearMap.sum_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
          cornerLeftBim_pure_balance Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₂ (twistRowEnt y.1 k)
            (TwistEnd.val T₀ (ρ₀.toAlgebraHom a.1) k j) hP₁U _
      map_right := fun y s b ↦ twistRowExt fun i ↦ by
        have hsum_j : ∀ j, mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV (NKV.rightModule.rmodule.smul (op b) s))) j i)
              (hcut _ j i) =
            ∑ k, NKU.rightModule.rmodule.smul (op (TwistEnd.val T₁ (ρ₁.toAlgebraHom b) k i))
              (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s)) j k) (hcut s j k)) := fun j ↦ by
          apply TwistCol.ent_ext T₅U; funext ()
          rw [TwistCol.ent_sum, Finset.sum_apply]
          change TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s * b)) j i =
            ∑ k, TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s)) j k * TwistEnd.val T₁ (ρ₁.toAlgebraHom b) k i
          rw [map_mul]; rfl
        change (∑ j, pU (twistRowEnt y j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV (NKV.rightModule.rmodule.smul (op b) s))) j i) (hcut (NKV.rightModule.rmodule.smul (op b) s) j i))) =
          ∑ k, (WU.rmodule.smul (op (TwistEnd.val T₁ (ρ₁.toAlgebraHom b) k i))
            (∑ j, pU (twistRowEnt y j) (mkK (TwistEnd.val T₁ (ρ₁.toAlgebraHom (entV s)) j k) (hcut s j k))))
        simp only [hsum_j, map_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by
          change ∑ j, pU (twistRowEnt y j) _ = op (TwistEnd.val T₁ (ρ₁.toAlgebraHom b) k i) • ∑ j, pU (twistRowEnt y j) _
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦
            (tensorPure NKU W).map_right (twistRowEnt y j) _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom b) k i) }

lemma psiKGen_pure (hP₁U : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) P₁U = p1LocForgetU R) (hP₁V : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) P₁V = p1LocForgetV R)
    (W : DifferentialGradedModule.{0, 0, 0} (p1LocU R false)) (y s) (i : SuccIdx) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    let NKU := @cornerLeftBim R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
      (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂
    let NKV := @cornerLeftBim R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
      (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂
    let e₅U := @shufIdemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅
    let e₅V := @shufIdemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅
    let T₅U := idemLeftData e₅U
      (@shufIdemR_mem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
      (@shufIdemR_idem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
      (@shufIdemR_d R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
    let T₅V := idemLeftData e₅V
      (@shufIdemR_mem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
      (@shufIdemR_idem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
      (@shufIdemR_d R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
    twistRowEnt ((psiKGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V W).toFun
        ((tensorPure NKV (twistRowMod (p1SuccDataU R false) W (p1SuccHom R false))).toLinearMap y s)) i =
      ∑ j, (tensorPure NKU W).toLinearMap (twistRowEnt y j)
        ⟨fun _ ↦ TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂)
            ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom (TwistCol.ent T₅V s ())) j i,
          fun _ ↦ by
            change e₅U * _ = _
            rw [← shuffleSuccHom1_mul_shufIdemR_left D₂ isPin₂ hpf₂ P₂.v₅ _ j i]
            exact congrArg (fun x ↦ TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂)
              ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom x) j i) ((show TwistCol.sub T₅V from s).2 ())⟩ := by
  dsimp only [psiKGen]
  exact congrArg (fun z ↦ twistRowEnt z i) (bimTensorLift_pure _ _ _ _ y s)

/-- Strict comparison map `psiA M : varA_V (G M) ⟶ G (varA_U M)`. -/
def psiA (M : DifferentialGradedModule.{0, 0, 0}
      (@shuffleDGA2 R _ 8 n₂
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) Q₂
        (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂)) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    @varA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
        (twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂) M (shuffleSuccHom1 R D₂ isPin₂ hpf₂)) ⟶
      twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂)
        (@varA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂ M)
        (shuffleSuccHom1 R D₂ isPin₂ hpf₂) :=
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  let φU := @shufInclA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
  let φV := @shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
  (tensorCompFunctor (regular φV)).map (shuffleSuccRow_restrictA_iso Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M).hom ≫
    psiAGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ (restrictScalars φU M)

lemma psiA_pure (M : DifferentialGradedModule.{0, 0, 0}
      (@shuffleDGA2 R _ 8 n₂
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) Q₂
        (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂))
    (y : (twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂) M (shuffleSuccHom1 R D₂ isPin₂ hpf₂)).M)
    (s) (i : SuccIdx) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    let φU := @shufInclA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
    let φV := @shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
    twistRowEnt ((psiA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M).toFun
        ((tensorPure (regular φV) (restrictScalars φV (twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂) M (shuffleSuccHom1 R D₂ isPin₂ hpf₂)))).toLinearMap y s)) i =
      ∑ j, (tensorPure (regular φU) (restrictScalars φU M)).toLinearMap (twistRowEnt y j : M.M)
        (TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂)
          ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom (show _ from s)) j i) := by
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  let φU := @shufInclA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
  let φV := @shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
  let e := (shuffleSuccRow_restrictA_iso Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M).hom
  dsimp only [psiA]
  have hp : ((tensorCompFunctor (regular φV)).map e).toFun
      ((tensorPure (regular φV) _).toLinearMap y s) =
      (tensorPure (regular φV) _).toLinearMap (e.toFun y) s := by
    exact tensorCompFunctor_map_pure (regular φV) e y s
  change twistRowEnt ((psiAGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ (restrictScalars φU M)).toFun
    (((tensorCompFunctor (regular φV)).map e).toFun ((tensorPure (regular φV) _).toLinearMap y s))) i = _
  rw [hp]
  exact psiAGen_pure Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ (restrictScalars φU M) (e.toFun y) s i

lemma psiA_comp_varMu (M : DifferentialGradedModule.{0, 0, 0}
      (@shuffleDGA2 R _ 8 n₂
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) Q₂
        (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂)) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    psiA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M ≫
      twistRowMap (shuffleSuccData1 R D₂ isPin₂ hpf₂) (shuffleSuccHom1 R D₂ isPin₂ hpf₂)
        (@varMu R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂ M) =
      @varMu R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
        (twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂) M (shuffleSuccHom1 R D₂ isPin₂ hpf₂)) := by
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  let μU := @varMu R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂ M
  let μV := @varMu R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
    (twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂) M (shuffleSuccHom1 R D₂ isPin₂ hpf₂))
  refine bimTensor_hom_ext fun y s ↦ twistRowExt fun i ↦ ?_
  change μU.toFun (twistRowEnt ((psiA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M).toFun
      ((tensorPure (regular (@shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂))
        _).toLinearMap y s)) i) =
    twistRowEnt (μV.toFun ((tensorPure (regular (@shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂))
      _).toLinearMap y s)) i
  have hpA := psiA_pure Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M y s i
  refine (congrArg μU.toFun hpA).trans ((map_sum μU.toFun _ Finset.univ).trans ?_)
  rw [@varMu_pure R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
      (twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂) M (shuffleSuccHom1 R D₂ isPin₂ hpf₂)) y s,
    twistRow_smul_ent]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact @varMu_pure R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂ M _ _

/-- Identity strict isomorphism `restrictScalars g (idemRightMod M f e ...) ≅ idemRightMod M (f.comp g) e ...`. -/
def restrictIdemRightIso {S B B₀ : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} S) (f : B.Hom S) (g : B₀.Hom B)
    (e : S.A) (he : e ∈ S.grading 0) (hid : e * e = e) (hd : S.d e = 0)
    (hc : ∀ b : B.A, f.toAlgebraHom b * e = e * f.toAlgebraHom b) :
    restrictScalars g (idemRightMod M f e he hid hd hc) ≅
      idemRightMod M (f.comp g) e he hid hd (fun a ↦ hc (g.toAlgebraHom a)) where
  hom := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
  inv := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Generic isomorphism changing the base DGA homomorphism in `idemRightMod` when equal. -/
def idemRight_changeHom_iso {S B : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} S) {ψ₁ ψ₂ : B.Hom S} (hψ : ψ₁ = ψ₂)
    (e : S.A) (he : e ∈ S.grading 0) (hid : e * e = e) (hd : S.d e = 0)
    (hc₁ : ∀ b : B.A, ψ₁.toAlgebraHom b * e = e * ψ₁.toAlgebraHom b)
    (hc₂ : ∀ b : B.A, ψ₂.toAlgebraHom b * e = e * ψ₂.toAlgebraHom b) :
    idemRightMod M ψ₁ e he hid hd hc₁ ≅ idemRightMod M ψ₂ e he hid hd hc₂ where
  hom := { toFun := LinearMap.id
           map_smul := fun x a ↦ Subtype.ext (by subst hψ; rfl)
           map_grading := fun _ _ h ↦ h, map_d := rfl }
  inv := { toFun := LinearMap.id
           map_smul := fun x a ↦ Subtype.ext (by subst hψ; rfl)
           map_grading := fun _ _ h ↦ h, map_d := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Helper: `shift (cornerRightMod₀ (G M)) 1 ≅ twistRowMod T₀ (shift (cornerRightMod₀ M) 1) ρ₀`. -/
def shiftCorner4Iso (hP₁U : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) P₁U = p1LocForgetU R) (hP₁V : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) P₁V = p1LocForgetV R)
    (M : DifferentialGradedModule.{0, 0, 0}
      (@shuffleDGA2 R _ 8 n₂
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) Q₂
        (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂)) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    DifferentialGradedModule.shift
        (@cornerRightMod₀ R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
          (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂
          (twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂) M (shuffleSuccHom1 R D₂ isPin₂ hpf₂))) 1 ≅
      twistRowMod (p1SuccDataU R false)
        (DifferentialGradedModule.shift
          (@cornerRightMod₀ R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
            (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ M) 1)
        (p1SuccHom R false) := by
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  let Y := twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂) M (shuffleSuccHom1 R D₂ isPin₂ hpf₂)
  let eV0 : @cornerRightMod₀ R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
      (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Y ≅
      idemRightMod Y ((@shuffleInclL2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂).comp
        (p1LocForgetV R))
        (@shufIdemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₄)
        (@shufIdemR_mem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₄)
        (@shufIdemR_idem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₄)
        (@shufIdemR_d R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₄)
        (fun a ↦ @shufInclL_comm_idemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₄ _) :=
    restrictIdemRightIso Y
      (@shuffleInclL2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂)
      (@PinFreeSub.forget R _ 8 QV (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) P₁V)
      (@shufIdemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₄)
      (@shufIdemR_mem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₄)
      (@shufIdemR_idem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₄)
      (@shufIdemR_d R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₄)
      (fun a ↦ @shufInclL_comm_idemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₄ a) ≪≫
    idemRight_changeHom_iso Y
      (congrArg ((@shuffleInclL2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂).comp ·) hP₁V)
      (@shufIdemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₄)
      (@shufIdemR_mem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₄)
      (@shufIdemR_idem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₄)
      (@shufIdemR_d R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₄)
      (fun a ↦ @shufInclL_comm_idemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₄ _)
      (fun a ↦ @shufInclL_comm_idemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₄ _)
  let eU0 : idemRightMod M ((@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).comp
        (p1LocForgetU R))
        (@shufIdemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₄)
        (@shufIdemR_mem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₄)
        (@shufIdemR_idem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₄)
        (@shufIdemR_d R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₄)
        (fun a ↦ @shufInclL_comm_idemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₄ _) ≅
      @cornerRightMod₀ R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
        (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ M :=
    idemRight_changeHom_iso M
      (congrArg ((@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).comp ·) hP₁U.symm)
      (@shufIdemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₄)
      (@shufIdemR_mem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₄)
      (@shufIdemR_idem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₄)
      (@shufIdemR_d R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₄)
      (fun a ↦ @shufInclL_comm_idemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₄ _)
      (fun a ↦ @shufInclL_comm_idemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₄ _) ≪≫
    (restrictIdemRightIso M
      (@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂)
      (@PinFreeSub.forget R _ 8 QU (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) P₁U)
      (@shufIdemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₄)
      (@shufIdemR_mem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₄)
      (@shufIdemR_idem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₄)
      (@shufIdemR_d R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₄)
      (fun a ↦ @shufInclL_comm_idemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₄ a)).symm
  let eBase := eV0 ≪≫ shuffleSuccRow_idemR_iso D₂ isPin₂ hpf₂ P₂.v₄ M
  let eShift : DifferentialGradedModule.shift _ 1 ≅ DifferentialGradedModule.shift _ 1 :=
    { hom := shiftMap eBase.hom 1, inv := shiftMap eBase.inv 1
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
        congrArg (fun f ↦ f.toFun z) eBase.hom_inv_id)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
        congrArg (fun f ↦ f.toFun z) eBase.inv_hom_id) }
  exact eShift ≪≫ (twistRowShiftIso (p1SuccDataU R false) _ (p1SuccHom R false) 1).symm ≪≫
    { hom := twistRowMap (p1SuccDataU R false) (p1SuccHom R false) (shiftMap eU0.hom 1)
      inv := twistRowMap (p1SuccDataU R false) (p1SuccHom R false) (shiftMap eU0.inv 1)
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ twistRowExt fun _ ↦ Subtype.ext rfl)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ twistRowExt fun _ ↦ Subtype.ext rfl) }

/-- Strict comparison map `psiK M : varK (G M) ⟶ G (varK M)`. -/
def psiK (hP₁U : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) P₁U = p1LocForgetU R) (hP₁V : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) P₁V = p1LocForgetV R)
    (M : DifferentialGradedModule.{0, 0, 0}
      (@shuffleDGA2 R _ 8 n₂
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) Q₂
        (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂)) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    @varK R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
        (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂
        (twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂) M (shuffleSuccHom1 R D₂ isPin₂ hpf₂)) ⟶
      twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂)
        (@varK R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
          (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ M)
        (shuffleSuccHom1 R D₂ isPin₂ hpf₂) :=
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  let NKV := @cornerLeftBim R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂
  (tensorCompFunctor NKV).map (shiftCorner4Iso Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V M).hom ≫
    psiKGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V
      (DifferentialGradedModule.shift
        (@cornerRightMod₀ R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
          (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ M) 1)

lemma psiK_pure (hP₁U : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) P₁U = p1LocForgetU R) (hP₁V : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) P₁V = p1LocForgetV R)
    (M : DifferentialGradedModule.{0, 0, 0}
      (@shuffleDGA2 R _ 8 n₂
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) Q₂
        (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂))
    (x s) (i : SuccIdx) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    let NKU := @cornerLeftBim R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
      (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂
    let NKV := @cornerLeftBim R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
      (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂
    let M₄U := @cornerRightMod₀ R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
      (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ M
    let M₄V := @cornerRightMod₀ R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
      (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂
        (twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂) M (shuffleSuccHom1 R D₂ isPin₂ hpf₂))
    let e₅U := @shufIdemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅
    let e₅V := @shufIdemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅
    let T₅U := idemLeftData e₅U
      (@shufIdemR_mem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
      (@shufIdemR_idem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
      (@shufIdemR_d R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
    let T₅V := idemLeftData e₅V
      (@shufIdemR_mem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
      (@shufIdemR_idem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
      (@shufIdemR_d R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
    let e := (shiftCorner4Iso Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V M).hom
    twistRowEnt ((psiK Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V M).toFun
        ((tensorPure NKV (DifferentialGradedModule.shift M₄V 1)).toLinearMap x s)) i =
      ∑ j, (tensorPure NKU (DifferentialGradedModule.shift M₄U 1)).toLinearMap (twistRowEnt (e.toFun x) j)
        ⟨fun _ ↦ TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂)
            ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom (TwistCol.ent T₅V s ())) j i,
          fun _ ↦ by
            change e₅U * TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂)
              ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom (TwistCol.ent T₅V s ())) j i = _
            rw [← shuffleSuccHom1_mul_shufIdemR_left D₂ isPin₂ hpf₂ P₂.v₅ (TwistCol.ent T₅V s ()) j i]
            exact congrArg (fun z ↦ TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂)
              ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom z) j i)
              ((show TwistCol.sub T₅V from s).2 ())⟩ := by
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  intro NKU NKV M₄U M₄V e₅U e₅V T₅U T₅V e
  dsimp only [psiK]
  have hp : ((tensorCompFunctor NKV).map e).toFun
      ((tensorPure NKV (DifferentialGradedModule.shift M₄V 1)).toLinearMap x s) =
      (tensorPure NKV _).toLinearMap (e.toFun x) s := tensorCompFunctor_map_pure NKV e x s
  change twistRowEnt ((psiKGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V
      (DifferentialGradedModule.shift M₄U 1)).toFun (((tensorCompFunctor NKV).map e).toFun _)) i = _
  rw [hp]
  have h := psiKGen_pure Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V
    (DifferentialGradedModule.shift M₄U 1) (e.toFun x) s i
  exact h

/-- Evaluation of `varAlpha` on a pure tensor with homogeneous first factor. -/
lemma varAlpha_pure_homog
    {n₁ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    (D₁ : QuiverDGData R (n := n₁))
    (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool)
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂' : SinglePinExt R B₂ D₂ isPin₂)
    (X : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    {p : ℤ} (x : (DifferentialGradedModule.shift (cornerRightMod₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂' X) 1).grading p)
    (s : (cornerLeftBim B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂').rightModule.M) :
    let φ := shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂'
    let η := shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂'
    let T₅ := idemLeftData (shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂'.v₅)
      (shufIdemR_mem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂'.v₅)
      (shufIdemR_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂'.v₅)
      (shufIdemR_d D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂'.v₅)
    let xv : X.M := @cornerRightVal R _ n₁ n₂ Q₁ Q₂ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂' X x.1
    (varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂' X).toFun
        ((tensorPure (cornerLeftBim B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂')
          (DifferentialGradedModule.shift (cornerRightMod₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂' X) 1)).toLinearMap x.1 s) =
      ((p + 1).negOnePow : ℤ) •
        ((tensorPure (regular φ) (restrictScalars φ X)).toLinearMap (X.rmodule.smul (op η) xv) (TwistCol.ent T₅ s ()) -
          (tensorPure (regular φ) (restrictScalars φ X)).toLinearMap xv (η * TwistCol.ent T₅ s ())) := by
  intro φ η T₅ xv
  dsimp only [varAlpha]
  rw [bimTensorLift_pure]
  dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have hkp : koszulParity (cornerRightMod₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂' X) x.1 =
      ((p + 1).negOnePow : ℤ) • (x.1 : (cornerRightMod₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂' X).M) :=
    koszulParity_of_mem (cornerRightMod₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂' X) x.2
  change (tensorPure (regular φ) (restrictScalars φ X)).toLinearMap
      (X.rmodule.smul (op η) (@cornerRightVal R _ n₁ n₂ Q₁ Q₂ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂' X
        (koszulParity (cornerRightMod₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂' X) x.1))) (TwistCol.ent T₅ s ()) -
    (tensorPure (regular φ) (restrictScalars φ X)).toLinearMap
      (@cornerRightVal R _ n₁ n₂ Q₁ Q₂ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂' X
        (koszulParity (cornerRightMod₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂' X) x.1)) (η * TwistCol.ent T₅ s ()) = _
  rw [hkp]
  have hsc : @cornerRightVal R _ n₁ n₂ Q₁ Q₂ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂' X
      (((p + 1).negOnePow : ℤ) • (x.1 : (cornerRightMod₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂' X).M)) =
      ((p + 1).negOnePow : ℤ) • xv := rfl
  have hsm : X.rmodule.smul (op η) (((p + 1).negOnePow : ℤ) • xv) =
      ((p + 1).negOnePow : ℤ) • X.rmodule.smul (op η) xv := by
    rw [show ((p + 1).negOnePow : ℤ) • xv = (((p + 1).negOnePow : ℤ) : R) • xv from (Int.cast_smul_eq_zsmul R _ _).symm,
      show ((p + 1).negOnePow : ℤ) • X.rmodule.smul (op η) xv = (((p + 1).negOnePow : ℤ) : R) • X.rmodule.smul (op η) xv from
        (Int.cast_smul_eq_zsmul R _ _).symm]
    exact rmod_smul_comm_R X η _ xv
  rw [hsc, hsm, map_zsmul, map_zsmul, LinearMap.smul_apply, LinearMap.smul_apply, ← smul_sub]

lemma psiK_comp_varAlpha (hP₁U : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) P₁U = p1LocForgetU R) (hP₁V : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) P₁V = p1LocForgetV R)
    (M : DifferentialGradedModule.{0, 0, 0}
      (@shuffleDGA2 R _ 8 n₂
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) Q₂
        (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂)) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    @varAlpha R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
        (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂
        (twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂) M (shuffleSuccHom1 R D₂ isPin₂ hpf₂)) ≫
      psiA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M =
      psiK Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V M ≫
        twistRowMap (shuffleSuccData1 R D₂ isPin₂ hpf₂) (shuffleSuccHom1 R D₂ isPin₂ hpf₂)
          (@varAlpha R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
            (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ M) := by
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  let T₁ := shuffleSuccData1 R D₂ isPin₂ hpf₂
  let ρ₁ := shuffleSuccHom1 R D₂ isPin₂ hpf₂
  let Y := twistRowMod T₁ M ρ₁
  let φU := @shufInclA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
  let φV := @shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
  let NKU := @cornerLeftBim R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂
  let NKV := @cornerLeftBim R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂
  let M₄U := @cornerRightMod₀ R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ M
  let M₄V := @cornerRightMod₀ R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Y
  let ηU := @shufEta R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
  let ηV := @shufEta R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
  let e₅V := @shufIdemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅
  let T₅V := idemLeftData e₅V
    (@shufIdemR_mem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
    (@shufIdemR_idem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
    (@shufIdemR_d R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
  let pAU := (tensorPure (regular φU) (restrictScalars φU M)).toLinearMap
  have hηm : (ofArrow (k := R) P₂.η : pathAlgebra R (Fin n₂)) ∈ D₂.algebra.grading (-1) := by
    rw [← P₂.η_deg]; exact ofArrow_mem_gradeBy D₂.degree P₂.η
  have hη_act : ∀ (y : Y.M) (j : SuccIdx),
      twistRowEnt (Y.rmodule.smul (op ηV) y) j =
        (((p1SuccDataU R true).deg j).negOnePow : ℤ) • M.rmodule.smul (op ηU) (twistRowEnt y j) := fun y j ↦ by
    change ∑ k, M.rmodule.smul (op (TwistEnd.val T₁ (ρ₁.toAlgebraHom ηV) k j)) (twistRowEnt y k) = _
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by
        rw [show TwistEnd.val T₁ (ρ₁.toAlgebraHom ηV) k j = _ from
          shuffleSuccHom1_val_inclR_homog R D₂ isPin₂ hpf₂ hηm k j, if_neg hk, MulOpposite.op_zero]
        exact M.rmodule.zero_smul (twistRowEnt y k)) (by simp),
      show TwistEnd.val T₁ (ρ₁.toAlgebraHom ηV) j j = _ from
        shuffleSuccHom1_val_inclR_homog R D₂ isPin₂ hpf₂ hηm j j, if_pos rfl,
      mul_neg_one, Int.negOnePow_neg, MulOpposite.op_smul]
    letI := M.rmodule
    change ((((p1SuccDataU R true).deg j).negOnePow : ℤ) • op (T₁.f j * ηU)) • twistRowEnt y j =
      (((p1SuccDataU R true).deg j).negOnePow : ℤ) • (op ηU • twistRowEnt y j)
    rw [smul_assoc, op_mul, mul_smul]
    exact congrArg (fun z ↦ (((p1SuccDataU R true).deg j).negOnePow : ℤ) • (op ηU • z))
      ((show TwistRow.sub T₁ M from y).2 j)
  refine bimTensor_hom_ext fun x s ↦ ?_
  induction x using DirectSum.Decomposition.inductionOn (DifferentialGradedModule.shift M₄V 1).grading with
  | zero => simp [map_zero]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply]
    exact congrArg₂ (· + ·) ha hb
  | @homogeneous p x =>
    apply twistRowExt; intro i
    have hαV := varAlpha_pure_homog (D₂ := D₂) (isPin₂ := isPin₂) (hpf₂ := hpf₂)
      (Q₁ := QV) (B₁ := p1LocV R false) (B₂ := qAlg R Q₂₀ D₂₀)
      (D₁ := p1DrinVData R) (isPin₁ := p1DrinVIsPin R) (hpf₁ := p1DrinV_pinFree R) P₁V P₂ Y x s
    dsimp only at hαV
    change twistRowEnt ((psiA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M).toFun
        ((@varAlpha R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
          (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Y).toFun _)) i =
      (@varAlpha R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
        (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ M).toFun
        (twistRowEnt ((psiK Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V M).toFun _) i)
    rw [hαV, map_zsmul, map_sub]
    let xV : Y.M := @cornerRightVal R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
      (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Y x.1
    change ((p + 1).negOnePow : ℤ) •
        (twistRowEnt ((psiA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M).toFun
            ((tensorPure (regular φV) (restrictScalars φV Y)).toLinearMap (Y.rmodule.smul (op ηV) xV) (TwistCol.ent T₅V s ()))) i -
          twistRowEnt ((psiA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M).toFun
            ((tensorPure (regular φV) (restrictScalars φV Y)).toLinearMap xV (ηV * TwistCol.ent T₅V s ()))) i) = _
    rw [psiA_pure, psiA_pure, psiK_pure, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hη_act, shuffleSuccHom1_mul_shufEta_left Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ (TwistCol.ent T₅V s ()) j i,
      map_zsmul, LinearMap.smul_apply, map_zsmul, ← smul_sub, smul_smul, ← sgn_add_ff]
    have hxjm : twistRowEnt ((shiftCorner4Iso Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V M).hom.toFun x.1) j ∈
        (DifferentialGradedModule.shift M₄U 1).grading (p + (p1SuccDataU R true).deg j) := by
      change twistRowEnt ((shiftCorner4Iso Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V M).hom.toFun x.1) j ∈
        M₄U.grading (p + (p1SuccDataU R true).deg j + 1)
      have := (shiftCorner4Iso Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V M).hom.map_grading p x.1 x.2 j
      exact M₄U.mem_grading_congr (by change p + (p1SuccDataU R true).deg j + 1 = _; ring) this
    let sU : NKU.rightModule.M :=
      ⟨fun _ ↦ TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₅V s ())) j i, fun _ ↦ by
        change (@shufIdemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅) * _ = _
        rw [← shuffleSuccHom1_mul_shufIdemR_left D₂ isPin₂ hpf₂ P₂.v₅ (TwistCol.ent T₅V s ()) j i]
        exact congrArg (fun z ↦ TwistEnd.val T₁ (ρ₁.toAlgebraHom z) j i) ((show TwistCol.sub T₅V from s).2 ())⟩
    have hαU := varAlpha_pure_homog (D₂ := D₂) (isPin₂ := isPin₂) (hpf₂ := hpf₂)
      (Q₁ := QU) (B₁ := p1LocU R false) (B₂ := qAlg R Q₂₀ D₂₀)
      (D₁ := p1DrinUData R) (isPin₁ := p1DrinUIsPin R) (hpf₁ := p1DrinU_pinFree R) P₁U P₂ M
      ⟨twistRowEnt ((shiftCorner4Iso Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V M).hom.toFun x.1) j, hxjm⟩ sU
    dsimp only at hαU
    rw [show p + (p1SuccDataU R true).deg j + 1 = p + 1 + (p1SuccDataU R true).deg j by ring] at hαU
    exact hαU.symm

/-- Helper: bijectivity of a functor on morphisms is invariant under source isomorphism. -/
lemma bijective_map_of_iso_src {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {X X' : C} (i : X ≅ X') (Y : C)
    (h : Function.Bijective (G.map : (X ⟶ Y) → (G.obj X ⟶ G.obj Y))) :
    Function.Bijective (G.map : (X' ⟶ Y) → (G.obj X' ⟶ G.obj Y)) := by
  have heq : (G.map : (X' ⟶ Y) → (G.obj X' ⟶ G.obj Y)) =
      (fun g ↦ G.map i.inv ≫ g) ∘ G.map ∘ (fun f ↦ i.hom ≫ f) := by
    funext f; simp only [Function.comp_apply, Functor.map_comp, ← Category.assoc,
      ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id, Category.id_comp]
  rw [heq]
  exact ((Function.bijective_iff_has_inverse.mpr ⟨fun g ↦ G.map i.hom ≫ g,
      fun g ↦ by simp [← Category.assoc, ← Functor.map_comp],
      fun g ↦ by simp [← Category.assoc, ← Functor.map_comp]⟩).comp h).comp
    (Function.bijective_iff_has_inverse.mpr ⟨fun f ↦ i.inv ≫ f,
      fun f ↦ by simp, fun f ↦ by simp⟩)

/-- Functoriality of `restrictScalars` on strict DG-module morphisms. -/
def restrictMap {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    {M N : DifferentialGradedModule.{0, 0, 0} B} (f : M ⟶ N) :
    restrictScalars φ M ⟶ restrictScalars φ N where
  toFun := f.toFun
  map_smul x a := f.map_smul x (φ.toAlgebraHom a)
  map_grading := f.map_grading
  map_d := f.map_d

/-- Functoriality of `idemRightMod` on strict DG-module morphisms. -/
def idemRightMap {S B : DifferentialGradedAlgebra.{0, 0} R} (ψ : B.Hom S)
    (e : S.A) (he : e ∈ S.grading 0) (hid : e * e = e) (hd : S.d e = 0)
    (hc : ∀ b : B.A, ψ.toAlgebraHom b * e = e * ψ.toAlgebraHom b)
    {M N : DifferentialGradedModule.{0, 0, 0} S} (f : M ⟶ N) :
    idemRightMod M ψ e he hid hd hc ⟶ idemRightMod N ψ e he hid hd hc where
  toFun :=
    { toFun := fun x ↦ ⟨f.toFun (idemRightVal x), by
        have h := f.map_smul (idemRightVal x) e
        exact h.symm.trans (congrArg f.toFun (show idemRightSub M e from x).2)⟩
      map_add' := fun x y ↦ Subtype.ext (map_add f.toFun _ _)
      map_smul' := fun r x ↦ Subtype.ext (map_smul f.toFun r _) }
  map_smul x b := Subtype.ext (f.map_smul (idemRightVal x) (ψ.toAlgebraHom b))
  map_grading p x hx := f.map_grading p (idemRightVal x) hx
  map_d := LinearMap.ext fun x ↦ Subtype.ext (congrArg (fun g ↦ g (idemRightVal x)) f.map_d)

/-- Strict isomorphism `shift (tensorObj P X) 1 ≅ tensorObj P (shift X 1)`. -/
def shiftTensorIso {A B : DifferentialGradedAlgebra.{0, 0} R} (P : Bimodule A B)
    (X : DifferentialGradedModule.{0, 0, 0} A) :
    DifferentialGradedModule.shift (tensorObj P X) 1 ≅
      tensorObj P (DifferentialGradedModule.shift X 1) := by
  let pX := (tensorPure P X).toLinearMap
  let psX := (tensorPure P (DifferentialGradedModule.shift X 1)).toLinearMap
  let fwd : tensorObj P X ⟶ DifferentialGradedModule.shift (tensorObj P (DifferentialGradedModule.shift X 1)) (-1) :=
    bimTensorLift P X _
      { toLinearMap := psX
        map_grading := fun p q x s ↦ by
          have hx' : x.1 ∈ (DifferentialGradedModule.shift X 1).grading (p - 1) := by
            change x.1 ∈ X.grading (p - 1 + 1); rw [sub_add_cancel]; exact x.2
          have hm := (tensorPure P (DifferentialGradedModule.shift X 1)).map_grading (p - 1) q ⟨x.1, hx'⟩ s
          change psX x.1 s.1 ∈ (tensorObj P (DifferentialGradedModule.shift X 1)).grading (p + q + (-1))
          exact (show p - 1 + q = p + q + (-1) by ring) ▸ hm
        map_d := fun p x s ↦ by
          have hx' : x.1 ∈ (DifferentialGradedModule.shift X 1).grading (p - 1) := by
            change x.1 ∈ X.grading (p - 1 + 1); rw [sub_add_cancel]; exact x.2
          have hm := (tensorPure P (DifferentialGradedModule.shift X 1)).map_d (p - 1) ⟨x.1, hx'⟩ s
          change (((-1 : ℤ).negOnePow : ℤ) • (tensorObj P (DifferentialGradedModule.shift X 1)).d (psX x.1 s)) = _
          rw [hm, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul]
          have hdx : (DifferentialGradedModule.shift X 1).d x.1 = -X.d x.1 := by
            change (((1 : ℤ).negOnePow : ℤ) • X.d x.1) = _
            rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul]
          have hsgn : -((p - 1).negOnePow : ℤ) = (p.negOnePow : ℤ) := by
            rw [sub_eq_add_neg, sgn_add_ff, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg,
              Units.val_one, mul_neg_one, neg_neg]
          rw [hdx, map_neg, LinearMap.neg_apply, neg_add, neg_neg, ← neg_smul, hsgn]; rfl
        balance := fun p q m x s a ↦
          (tensorPure P (DifferentialGradedModule.shift X 1)).balance (p - 1) q m
            ⟨x.1, by change x.1 ∈ X.grading (p - 1 + 1); rw [sub_add_cancel]; exact x.2⟩ s a
        map_right := (tensorPure P (DifferentialGradedModule.shift X 1)).map_right }
  let bwd : tensorObj P (DifferentialGradedModule.shift X 1) ⟶ DifferentialGradedModule.shift (tensorObj P X) 1 :=
    bimTensorLift P (DifferentialGradedModule.shift X 1) _
      { toLinearMap := pX
        map_grading := fun p q x s ↦ by
          have hm := (tensorPure P X).map_grading (p + 1) q ⟨x.1, x.2⟩ s
          change pX x.1 s.1 ∈ (tensorObj P X).grading (p + q + 1)
          exact (show p + 1 + q = p + q + 1 by ring) ▸ hm
        map_d := fun p x s ↦ by
          have hm := (tensorPure P X).map_d (p + 1) ⟨x.1, x.2⟩ s
          change (((1 : ℤ).negOnePow : ℤ) • (tensorObj P X).d (pX x.1 s)) = _
          have hdx : (DifferentialGradedModule.shift X 1).d x.1 = -X.d x.1 := by
            change (((1 : ℤ).negOnePow : ℤ) • X.d x.1) = _
            rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul]
          rw [hm, hdx, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul,
            map_neg, LinearMap.neg_apply, neg_add, sgn_add_ff, Int.negOnePow_one,
            Units.val_neg, Units.val_one, mul_neg_one, neg_smul, neg_neg]; rfl
        balance := fun p q m x s a ↦
          (tensorPure P X).balance (p + 1) q m ⟨x.1, x.2⟩ s a
        map_right := (tensorPure P X).map_right }
  exact
    { hom :=
        { toFun := fwd.toFun
          map_smul := fwd.map_smul
          map_grading := fun p x hx ↦ by
            have h := fwd.map_grading (p + 1) x hx
            change fwd.toFun x ∈ (tensorObj P (DifferentialGradedModule.shift X 1)).grading p
            exact (show p + 1 + (-1) = p by ring) ▸ h
          map_d := LinearMap.ext fun x ↦ by
            have h := congrArg (fun g ↦ g x) fwd.map_d
            change fwd.toFun (((1 : ℤ).negOnePow : ℤ) • (tensorObj P X).d x) =
              (tensorObj P (DifferentialGradedModule.shift X 1)).d (fwd.toFun x)
            have h' : fwd.toFun ((tensorObj P X).d x) =
                (((-1 : ℤ).negOnePow : ℤ) • (tensorObj P (DifferentialGradedModule.shift X 1)).d (fwd.toFun x)) := h
            rw [map_zsmul, h', smul_smul, ← sgn_add_ff, add_neg_cancel, Int.negOnePow_zero, Units.val_one, one_zsmul] }
      inv := bwd
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
        bimTensor_induction P X (P := fun z ↦ bwd.toFun (fwd.toFun z) = z)
          (by simp [map_zero])
          (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
          (fun r a ha ↦ by rw [map_smul, map_smul, ha])
          (fun x s ↦ by
            change bwd.toFun (fwd.toFun (pX x s)) = pX x s
            rw [show fwd.toFun (pX x s) = psX x s from bimTensorLift_pure P X _ _ x s]
            exact bimTensorLift_pure P (DifferentialGradedModule.shift X 1) _ _ x s) z)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
        bimTensor_induction P (DifferentialGradedModule.shift X 1)
          (P := fun z ↦ fwd.toFun (bwd.toFun z) = z)
          (by simp [map_zero])
          (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
          (fun r a ha ↦ by rw [map_smul, map_smul, ha])
          (fun x s ↦ by
            change fwd.toFun (bwd.toFun (psX x s)) = psX x s
            rw [show bwd.toFun (psX x s) = pX x s from bimTensorLift_pure P (DifferentialGradedModule.shift X 1) _ _ x s]
            exact bimTensorLift_pure P X _ _ x s) z) }

lemma shiftTensorIso_hom_pure {A B : DifferentialGradedAlgebra.{0, 0} R} (P : Bimodule A B)
    (X : DifferentialGradedModule.{0, 0, 0} A) (x : X.M) (s : P.rightModule.M) :
    (shiftTensorIso P X).hom.toFun ((tensorPure P X).toLinearMap x s) =
      (tensorPure P (DifferentialGradedModule.shift X 1)).toLinearMap x s := by
  dsimp only [shiftTensorIso]
  exact bimTensorLift_pure P X _ _ x s

/-- Helper: `rHomD (shuffleSuccBim1 ...)` is bijective on morphisms out of `varA M`. -/
theorem rHomD_varA_bijective
    {wt₂₀ : ∀ {a b : Fin n₂}, Q₂₀.Hom a b → ℕ} (hw₂₀ : @IsWeighted R _ n₂ Q₂₀ wt₂₀ D₂₀)
    {wtU : ∀ {a b : Fin 8}, (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)).Hom a b → ℕ}
    (hwU : @IsWeighted R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) wtU (p1DrinUData R))
    {wtV : ∀ {a b : Fin 8}, (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)).Hom a b → ℕ}
    (hwV : @IsWeighted R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) wtV (p1DrinVData R))
    {wt₂ : ∀ {a b : Fin n₂}, Q₂.Hom a b → ℕ} (hw₂ : IsWeighted R wt₂ D₂)
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (M N : DifferentialGradedModule.{0, 0, 0}
      (@shuffleDGA2 R _ 8 n₂
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) Q₂
        (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂)) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    let SU := @shuffleDGA2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
    let SV := @shuffleDGA2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂
    let T₁ := shuffleSuccData1 R D₂ isPin₂ hpf₂
    let ρ₁ := shuffleSuccHom1 R D₂ isPin₂ hpf₂
    Function.Bijective (fun f : (toD' SU).obj (@varA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
          (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂ M) ⟶ (toD' SU).obj N ↦
        (toD' SV).map (psiA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M) ≫
          (twistRowDerivedIso T₁ _ SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).hom ≫
          (rHomD (shuffleSuccBim1 R D₂ isPin₂ hpf₂)).map f ≫
          (twistRowDerivedIso T₁ N SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).inv) := by
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  let SU := @shuffleDGA2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
  let SV := @shuffleDGA2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂
  let AU := (p1LocU R true).tensorProduct (qAlg R Q₂₀ D₂₀)
  let AV := (p1LocV R true).tensorProduct (qAlg R Q₂₀ D₂₀)
  let φU := @shufInclA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
  let φV := @shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
  let T₁ := shuffleSuccData1 R D₂ isPin₂ hpf₂
  let ρ₁ := shuffleSuccHom1 R D₂ isPin₂ hpf₂
  let TA := qTensorLeftData R Q₂₀ D₂₀
  let ρA := qTensorLeftHom R Q₂₀ D₂₀
  let PA := qTensorLeftBim R Q₂₀ D₂₀
  let P₁ := shuffleSuccBim1 R D₂ isPin₂ hpf₂
  have htpU : TensorPreservesQuasiIso (regular φU) :=
    @tensorPreservesQuasiIso_shufInclA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
      (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ wtU wt₂ hwU hw₂ P₂
  have htpV : TensorPreservesQuasiIso (regular φV) :=
    @tensorPreservesQuasiIso_shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
      (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ wtV wt₂ hwV hw₂ P₂
  have hTA_wt : ∀ j i, TA.δ j i ≠ 0 → SuccIdx.wt j < SuccIdx.wt i :=
    @tensorLeftData_wt R _ n₂ Q₂₀ D₂₀
  obtain ⟨W, p, hp_qi, hW⟩ := exists_quasiIso_leftOrthogonal_acyclic AU (restrictScalars φU M)
  have hWU : kProj SU (tensorObj (regular φU) W) :=
    kProj_tensor (regular φU) (leftOrthogonal_acyclic_toHomotopyCategory_regularModule SU) hW
  have hpU_iso : IsIso ((toD' SU).map ((tensorCompFunctor (regular φU)).map p)) :=
    (isIso_q_map_toHomotopyCategory_map_iff SU _).2 (htpU p hp_qi)
  have hpV_raw_qi : QuasiIso ((forgetToCochainComplex AV).map (twistRowMap TA ρA p)) := by
    haveI hq : IsIso ((toD' AU).map p) := (isIso_q_map_toHomotopyCategory_map_iff AU p).2 hp_qi
    have hnat := twistRowDerivedIso_natural TA SuccIdx.wt hTA_wt ρA p
    haveI : IsIso ((rHomD PA).map ((toD' AU).map p)) := Functor.map_isIso _ _
    have hcomp_iso : IsIso ((toD' AV).map (twistRowMap TA ρA p) ≫
        (twistRowDerivedIso TA (restrictScalars φU M) SuccIdx.wt hTA_wt ρA).hom) := by
      rw [hnat]; infer_instance
    exact (isIso_q_map_toHomotopyCategory_map_iff AV _).1
      (@IsIso.of_isIso_comp_right _ _ _ _ _ ((toD' AV).map (twistRowMap TA ρA p))
        (twistRowDerivedIso TA (restrictScalars φU M) SuccIdx.wt hTA_wt ρA).hom inferInstance hcomp_iso)
  have hpV_iso : IsIso ((toD' SV).map ((tensorCompFunctor (regular φV)).map (twistRowMap TA ρA p))) :=
    (isIso_q_map_toHomotopyCategory_map_iff SV _).2 (htpV _ hpV_raw_qi)
  haveI : IsIso ((toD' SU).map ((tensorCompFunctor (regular φU)).map p)) := hpU_iso
  haveI : IsIso ((toD' SV).map ((tensorCompFunctor (regular φV)).map (twistRowMap TA ρA p))) := hpV_iso
  let eM := shuffleSuccRow_restrictA_iso Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M
  have hnat_psiG : (tensorCompFunctor (regular φV)).map (twistRowMap TA ρA p) ≫
        psiAGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ (restrictScalars φU M) =
      psiAGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ W ≫
        twistRowMap T₁ ρ₁ ((tensorCompFunctor (regular φU)).map p) := by
    refine bimTensor_hom_ext fun y s ↦ twistRowExt fun i ↦ ?_
    have hp := tensorCompFunctor_map_pure (regular φV) (twistRowMap TA ρA p) y s
    have hpA := psiAGen_pure Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ (restrictScalars φU M) ((twistRowMap TA ρA p).toFun y) s i
    have hpG := psiAGen_pure Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ W y s i
    refine (congrArg (fun z ↦ twistRowEnt ((psiAGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ (restrictScalars φU M)).toFun z) i) hp).trans (hpA.trans ?_)
    exact (Finset.sum_congr rfl fun j _ ↦
      (tensorCompFunctor_map_pure (regular φU) p (twistRowEnt y j) _).symm).trans
      ((map_sum ((tensorCompFunctor (regular φU)).map p).toFun _ Finset.univ).symm.trans
        (congrArg ((tensorCompFunctor (regular φU)).map p).toFun hpG.symm))
  have hnat_psi : (tensorCompFunctor (regular φV)).map (twistRowMap TA ρA p ≫ eM.inv) ≫
        psiA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M =
      psiAGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ W ≫
        twistRowMap T₁ ρ₁ ((tensorCompFunctor (regular φU)).map p) := by
    dsimp only [psiA]
    rw [← Category.assoc, ← Functor.map_comp, Category.assoc, eM.inv_hom_id, Category.comp_id]
    exact hnat_psiG
  let pV_map : tensorObj (regular φV) (twistRowMod TA W ρA) ⟶
      @varA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
        (twistRowMod T₁ M ρ₁) :=
    (tensorCompFunctor (regular φV)).map (twistRowMap TA ρA p ≫ eM.inv)
  haveI : IsIso ((toD' SV).map pV_map) := by
    dsimp only [pV_map]; rw [Functor.map_comp, Functor.map_comp]; infer_instance
  let adjU := homDataAdjEquiv (regular φU) htpU (leftOrthogonal_acyclic_toHomotopyCategory_regularModule SU) W
    (regularHomData φU (tensorObj (regular φU) W)) (regularStrictUnit φU W)
    (regularStrictUnit_spec φU W) ((toD' SU).obj N)
  let adjV := homDataAdjEquiv (regular φV) htpV (leftOrthogonal_acyclic_toHomotopyCategory_regularModule SV) (twistRowMod TA W ρA)
    (regularHomData φV (tensorObj (regular φV) (twistRowMod TA W ρA)))
    (regularStrictUnit φV (twistRowMod TA W ρA)) (regularStrictUnit_spec φV (twistRowMod TA W ρA))
    ((toD' SV).obj (twistRowMod T₁ N ρ₁))
  let eNU := homDataDerivedIso (regular φU) (leftOrthogonal_acyclic_toHomotopyCategory_regularModule SU) N (regularHomData φU N)
  let eNV := homDataDerivedIso (regular φV) (leftOrthogonal_acyclic_toHomotopyCategory_regularModule SV) (twistRowMod T₁ N ρ₁)
    (regularHomData φV (twistRowMod T₁ N ρ₁))
  let eN := shuffleSuccRow_restrictA_iso Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ N
  let ePA_W := twistRowDerivedIso TA W SuccIdx.wt hTA_wt ρA
  let ePA_N := twistRowDerivedIso TA (restrictScalars φU N) SuccIdx.wt hTA_wt ρA
  have hPA_ff : Function.Bijective ((rHomD PA).map :
      ((toD' AU).obj W ⟶ (toD' AU).obj (restrictScalars φU N)) → _) := by
    haveI : IsIso (adjD PA).counit := (@tensorLeftBim_equiv R _ n₂ Q₂₀ D₂₀ wt₂₀ hw₂₀ hEquiv1).1
    exact ((adjD PA).fullyFaithfulROfIsIsoCounit.homEquiv (X := (toD' AU).obj W)
      (Y := (toD' AU).obj (restrictScalars φU N))).bijective
  have hW_bij : Function.Bijective (fun f : (toD' SU).obj (tensorObj (regular φU) W) ⟶ (toD' SU).obj N ↦
      (toD' SV).map (psiAGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ W) ≫
        (twistRowDerivedIso T₁ _ SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).hom ≫
        (rHomD P₁).map f ≫
        (twistRowDerivedIso T₁ N SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).inv) := by
    let Φ := fun f : (toD' SU).obj (tensorObj (regular φU) W) ⟶ (toD' SU).obj N ↦
      (toD' SV).map (psiAGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ W) ≫
        (twistRowDerivedIso T₁ _ SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).hom ≫
        (rHomD P₁).map f ≫
        (twistRowDerivedIso T₁ N SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).inv
    have hcomm : ∀ f : (toD' SU).obj (tensorObj (regular φU) W) ⟶ (toD' SU).obj N,
        adjV (Φ f) ≫ eNV.inv ≫ (toD' AV).map eN.hom =
          ePA_W.hom ≫ (rHomD PA).map (adjU f ≫ eNU.inv) ≫ ePA_N.inv := by
      intro f
      obtain ⟨f₀, rfl⟩ := exists_map_eq hWU f
      let g₀ : W ⟶ restrictScalars φU N := regularStrictUnit φU W ≫ restrictMap φU f₀
      have hgU : adjU ((toD' SU).map f₀) ≫ eNU.inv = (toD' AU).map g₀ := by
        rw [homDataAdjEquiv_apply, Category.assoc,
          ← homDataDerivedIso_natural (regular φU) (leftOrthogonal_acyclic_toHomotopyCategory_regularModule SU)
            (regularHomData φU (tensorObj (regular φU) W)) (regularHomData φU N) f₀ (restrictMap φU f₀)
            (fun _ v _ x ↦ (f₀.map_smul v.1 x.1).symm)]
        dsimp only [eNU]
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Functor.map_comp]; rfl
      have hΦ_eq : Φ ((toD' SU).map f₀) = (toD' SV).map
          (psiAGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ W ≫ twistRowMap T₁ ρ₁ f₀) := by
        dsimp only [Φ, P₁, SU]
        have hnat := twistRowDerivedIso_natural T₁ SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁ f₀
        rw [Functor.map_comp]
        congr 1
        exact (Category.assoc
            (twistRowDerivedIso T₁ (tensorObj (regular φU) W) SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).hom
            ((rHomD (TwistEnd.bimodule T₁ ρ₁)).map ((toD' SU).map f₀))
            (twistRowDerivedIso T₁ N SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).inv).symm.trans
          ((congrArg (· ≫ _) hnat.symm).trans
            ((Category.assoc _ _ _).trans
              ((congrArg _ (twistRowDerivedIso T₁ N SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).hom_inv_id).trans
                (Category.comp_id _))))
      have hstrict : regularStrictUnit φV (twistRowMod TA W ρA) ≫
            restrictMap φV (psiAGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ W ≫ twistRowMap T₁ ρ₁ f₀) ≫ eN.hom =
          twistRowMap TA ρA g₀ := by
        refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ twistRowExt fun i ↦ ?_)
        change f₀.toFun (twistRowEnt ((psiAGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ W).toFun
            ((tensorPure (regular φV) (twistRowMod TA W ρA)).toLinearMap y (1 : SV.A))) i) =
          f₀.toFun ((tensorPure (regular φU) W).toLinearMap (twistRowEnt y i) (1 : SU.A))
        rw [psiAGen_pure Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ W y (1 : SV.A) i]
        have h1 : ∀ j, TwistEnd.val T₁ (ρ₁.toAlgebraHom (1 : SV.A)) j i = if j = i then T₁.f i else 0 := fun j ↦ by
          rw [map_one]
          change Matrix.diagonal T₁.f j i = _
          rw [Matrix.diagonal_apply]
          split_ifs with h
          · subst h; rfl
          · rfl
        congr 1
        refine (Finset.sum_congr rfl fun j _ ↦ congrArg _ (h1 j)).trans ?_
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [if_neg hj, map_zero]) (fun h ↦ absurd (Finset.mem_univ i) h),
          if_pos rfl]
        have htf : φU.toAlgebraHom (TA.f i) = T₁.f i := by
          change φU.toAlgebraHom (GradedTensorProduct.of R (p1LocU R true).grading (qAlg R Q₂₀ D₂₀).grading
            ((p1SuccDataU R true).f i ⊗ₜ[R] 1)) = _
          have htm := @shufInclA_tmul R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
            (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂ ((p1SuccDataU R true).f i) 1
          exact htm.trans (by rw [map_one, map_one, mul_one]; rfl)
        have hbal := tensorPure_balance_regular φU W (twistRowEnt y i) (TA.f i) (1 : SU.A)
        have hyi : W.rmodule.smul (op (TA.f i)) (twistRowEnt y i) = twistRowEnt y i := (show TwistRow.sub TA W from y).2 i
        rw [htf, mul_one, hyi] at hbal
        exact hbal.symm
      rw [hΦ_eq, hgU, homDataAdjEquiv_apply, Category.assoc,
        ← homDataDerivedIso_natural (regular φV) (leftOrthogonal_acyclic_toHomotopyCategory_regularModule SV)
          (regularHomData φV _) (regularHomData φV (twistRowMod T₁ N ρ₁)) _
          (restrictMap φV (psiAGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ W ≫ twistRowMap T₁ ρ₁ f₀))
          (fun _ v _ x ↦ ((psiAGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ W ≫ twistRowMap T₁ ρ₁ f₀).map_smul v.1 x.1).symm)]
      dsimp only [eNV, ePA_W, ePA_N]
      rw [Category.assoc, Iso.hom_inv_id_assoc]
      have hstr : (toD' AV).map (regularStrictUnit φV (twistRowMod TA W ρA)) ≫
            (toD' AV).map (restrictMap φV (psiAGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ W ≫ twistRowMap T₁ ρ₁ f₀)) ≫
            (toD' AV).map eN.hom =
          (toD' AV).map (twistRowMap TA ρA g₀) := by
        rw [← Functor.map_comp, ← Functor.map_comp, hstrict]
      have hnatA := twistRowDerivedIso_natural TA SuccIdx.wt hTA_wt ρA g₀
      refine hstr.trans ?_
      exact ((Category.comp_id _).symm.trans (congrArg _ (twistRowDerivedIso TA (restrictScalars φU N) SuccIdx.wt hTA_wt ρA).hom_inv_id.symm)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnatA).trans (Category.assoc _ _ _)))
    have hcomp_bij : Function.Bijective (fun f ↦ adjV (Φ f) ≫ eNV.inv ≫ (toD' AV).map eN.hom) := by
      have heq : (fun f ↦ adjV (Φ f) ≫ eNV.inv ≫ (toD' AV).map eN.hom) =
          (fun h ↦ ePA_W.hom ≫ h ≫ ePA_N.inv) ∘ (rHomD PA).map ∘ (fun f ↦ adjU f ≫ eNU.inv) := by
        funext f; exact hcomm f
      rw [heq]
      refine ((Function.bijective_iff_has_inverse.mpr ⟨fun h ↦ ePA_W.inv ≫ h ≫ ePA_N.hom,
          fun h ↦ by
            dsimp only
            rw [← Category.assoc, ePA_W.inv_hom_id_assoc, Category.assoc, ePA_N.inv_hom_id]; exact Category.comp_id h,
          fun h ↦ by
            dsimp only
            rw [← Category.assoc, ePA_W.hom_inv_id_assoc, Category.assoc, ePA_N.hom_inv_id]; exact Category.comp_id h⟩).comp hPA_ff).comp ?_
      exact (Function.bijective_iff_has_inverse.mpr ⟨fun g ↦ adjU.symm (g ≫ eNU.hom),
        fun f ↦ by dsimp only; rw [Category.assoc, eNU.inv_hom_id, Category.comp_id]; exact adjU.symm_apply_apply f,
        fun g ↦ by dsimp only; rw [adjU.apply_symm_apply, Category.assoc, eNU.hom_inv_id]; exact Category.comp_id g⟩)
    let post := fun k ↦ adjV k ≫ eNV.inv ≫ (toD' AV).map eN.hom
    have hpost_bij : Function.Bijective post :=
      Function.bijective_iff_has_inverse.mpr
        ⟨fun h ↦ adjV.symm (h ≫ (toD' AV).map eN.inv ≫ eNV.hom),
          fun k ↦ by
            dsimp only [post]
            rw [Category.assoc (adjV k), Category.assoc eNV.inv, ← Category.assoc ((toD' AV).map eN.hom),
              ← (toD' AV).map_comp, eN.hom_inv_id, (toD' AV).map_id, Category.id_comp,
              eNV.inv_hom_id, Category.comp_id]
            exact adjV.symm_apply_apply k,
          fun h ↦ by
            dsimp only [post]
            rw [adjV.apply_symm_apply, Category.assoc h, Category.assoc ((toD' AV).map eN.inv),
              ← Category.assoc eNV.hom, eNV.hom_inv_id, Category.id_comp,
              ← (toD' AV).map_comp, eN.inv_hom_id, (toD' AV).map_id]
            exact Category.comp_id h⟩
    exact ⟨fun a b hab ↦ hcomp_bij.1 (congrArg post hab), fun y ↦ by
      obtain ⟨x, hx⟩ := hcomp_bij.2 (post y)
      exact ⟨x, hpost_bij.1 hx⟩⟩
  -- Transport `hW_bij` along the isos `(toD' SV).map pV_map` and `(toD' SU).map (tensorModuleHom (regular φU) p)`!
  let Ψ := fun f : (toD' SU).obj (@varA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
        (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂ M) ⟶ (toD' SU).obj N ↦
      (toD' SV).map (psiA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M) ≫
        (twistRowDerivedIso T₁ _ SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).hom ≫
        (rHomD P₁).map f ≫
        (twistRowDerivedIso T₁ N SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).inv
  have hsq : ∀ f, (toD' SV).map pV_map ≫ Ψ f =
      (toD' SV).map (psiAGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ W) ≫
        (twistRowDerivedIso T₁ _ SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).hom ≫
        (rHomD P₁).map ((toD' SU).map ((tensorCompFunctor (regular φU)).map p) ≫ f) ≫
        (twistRowDerivedIso T₁ N SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).inv := fun f ↦ by
    have hnat := twistRowDerivedIso_natural T₁ SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁
      ((tensorCompFunctor (regular φU)).map p)
    dsimp only [Ψ, SV, varA]
    rw [← Category.assoc ((toD' _).map pV_map), ← (toD' _).map_comp, hnat_psi, (toD' _).map_comp,
      Category.assoc]
    congr 1
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat).trans
      ((Category.assoc _ _ _).trans (by rw [(rHomD P₁).map_comp, Category.assoc]; rfl))))
  let pre : ((toD' SU).obj (@varA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
        (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂ M) ⟶ (toD' SU).obj N) → _ :=
    fun f ↦ (toD' SU).map ((tensorCompFunctor (regular φU)).map p) ≫ f
  let post : ((toD' SV).obj (@varA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
        (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂ (twistRowMod T₁ M ρ₁)) ⟶
        (toD' SV).obj (twistRowMod T₁ N ρ₁)) → _ :=
    fun g ↦ (toD' SV).map pV_map ≫ g
  have hpre_bij : Function.Bijective pre :=
    Function.bijective_iff_has_inverse.mpr ⟨fun f ↦ inv ((toD' SU).map ((tensorCompFunctor (regular φU)).map p)) ≫ f,
      fun f ↦ by dsimp only [pre]; simp, fun f ↦ by dsimp only [pre]; simp⟩
  have hpost_bij : Function.Bijective post :=
    Function.bijective_iff_has_inverse.mpr ⟨fun g ↦ inv ((toD' SV).map pV_map) ≫ g,
      fun g ↦ by dsimp only [post]; simp, fun g ↦ by dsimp only [post]; simp⟩
  exact ⟨fun a b hab ↦ hpre_bij.1 (hW_bij.1 ((hsq a).symm.trans ((congrArg ((toD' SV).map pV_map ≫ ·) hab).trans (hsq b)))),
    fun y ↦ by
      obtain ⟨f', hf'⟩ := hW_bij.2 (post y)
      obtain ⟨f, rfl⟩ := hpre_bij.2 f'
      exact ⟨f, hpost_bij.1 ((hsq f).trans hf')⟩⟩

/-- Strict isomorphism `shift (restrictScalars φ M) 1 ≅ restrictScalars φ (shift M 1)`. -/
def shiftRestrictIso {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (M : DifferentialGradedModule.{0, 0, 0} B) :
    DifferentialGradedModule.shift (restrictScalars φ M) 1 ≅
      restrictScalars φ (DifferentialGradedModule.shift M 1) where
  hom := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
  inv := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

set_option maxHeartbeats 800000 in
/-- Helper: `rHomD (shuffleSuccBim1 ...)` is bijective on morphisms out of `varK M`. -/
theorem rHomD_varK_bijective
    {wtU : ∀ {a b : Fin 8}, (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)).Hom a b → ℕ}
    (hwU : @IsWeighted R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) wtU (p1DrinUData R))
    {wtV : ∀ {a b : Fin 8}, (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)).Hom a b → ℕ}
    (hwV : @IsWeighted R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) wtV (p1DrinVData R))
    {wt₂ : ∀ {a b : Fin n₂}, Q₂.Hom a b → ℕ} (hw₂ : IsWeighted R wt₂ D₂)
    (hP₁U : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
      (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) P₁U = p1LocForgetU R)
    (hP₁V : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
      (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) P₁V = p1LocForgetV R)
    (hFF0 : ∀ (X Z : derivedCategory' (p1LocU R true)),
      Function.Bijective (fun f : (derivedRestriction (p1LocForgetU R)).obj X ⟶
          (derivedRestriction (p1LocForgetU R)).obj Z ↦ (rHomD (p1SuccBim R false)).map f))
    (M N : DifferentialGradedModule.{0, 0, 0}
      (@shuffleDGA2 R _ 8 n₂
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) Q₂
        (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂)) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    let SU := @shuffleDGA2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
    let SV := @shuffleDGA2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂
    let T₁ := shuffleSuccData1 R D₂ isPin₂ hpf₂
    let ρ₁ := shuffleSuccHom1 R D₂ isPin₂ hpf₂
    Function.Bijective (fun f : (toD' SU).obj (@varK R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R)
          (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ M) ⟶ (toD' SU).obj N ↦
        (toD' SV).map (psiK Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V M) ≫
          (twistRowDerivedIso T₁ _ SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).hom ≫
          (rHomD (shuffleSuccBim1 R D₂ isPin₂ hpf₂)).map f ≫
          (twistRowDerivedIso T₁ N SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).inv) := by
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  let SU := @shuffleDGA2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
  let SV := @shuffleDGA2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂
  let U₀ := p1LocU R false
  let V₀ := p1LocV R false
  let e₅U := @shufIdemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅
  let e₅V := @shufIdemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅
  let T₅U := idemLeftData e₅U
    (@shufIdemR_mem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
    (@shufIdemR_idem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
    (@shufIdemR_d R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
  let T₅V := idemLeftData e₅V
    (@shufIdemR_mem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
    (@shufIdemR_idem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
    (@shufIdemR_d R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
  let iL₀U := @shufInclL₀ R _ 8 n₂ QU Q₂ U₀ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U
  let iL₀V := @shufInclL₀ R _ 8 n₂ QV Q₂ V₀ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V
  let hc₅U : ∀ b : U₀.A, iL₀U.toAlgebraHom b * e₅U = e₅U * iL₀U.toAlgebraHom b := fun b ↦
    @shufInclL_comm_idemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅ _
  let hc₅V : ∀ b : V₀.A, iL₀V.toAlgebraHom b * e₅V = e₅V * iL₀V.toAlgebraHom b := fun b ↦
    @shufInclL_comm_idemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅ _
  let ρ₅U : U₀.Hom (TwistEnd.dga T₅U) := twistEndDiagHom T₅U iL₀U (fun b _ ↦ hc₅U b)
    (fun _ _ _ _ _ ↦ by change _ * 0 = _ • (0 * _); rw [mul_zero, zero_mul, smul_zero])
  let ρ₅V : V₀.Hom (TwistEnd.dga T₅V) := twistEndDiagHom T₅V iL₀V (fun b _ ↦ hc₅V b)
    (fun _ _ _ _ _ ↦ by change _ * 0 = _ • (0 * _); rw [mul_zero, zero_mul, smul_zero])
  let NKU := @cornerLeftBim R _ 8 n₂ QU Q₂ U₀ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂
  let NKV := @cornerLeftBim R _ 8 n₂ QV Q₂ V₀ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂
  let T₁ := shuffleSuccData1 R D₂ isPin₂ hpf₂
  let ρ₁ := shuffleSuccHom1 R D₂ isPin₂ hpf₂
  let T₀ := p1SuccDataU R false
  let ρ₀ := p1SuccHom R false
  let P₀ := p1SuccBim R false
  let P₁ := shuffleSuccBim1 R D₂ isPin₂ hpf₂
  have hT₅U_wt : ∀ j i : PUnit, T₅U.δ j i ≠ 0 → (0 : ℕ) < 0 := fun _ _ h ↦ absurd rfl h
  have hT₅V_wt : ∀ j i : PUnit, T₅V.δ j i ≠ 0 → (0 : ℕ) < 0 := fun _ _ h ↦ absurd rfl h
  have hkU : kProj SU NKU.rightModule := TwistCol.leftOrthogonal T₅U (fun _ ↦ 0) hT₅U_wt
  have hkV : kProj SV NKV.rightModule := TwistCol.leftOrthogonal T₅V (fun _ ↦ 0) hT₅V_wt
  have htpU : TensorPreservesQuasiIso NKU :=
    @tensorPreservesQuasiIso_cornerLeftBim R _ 8 n₂ QU Q₂ U₀ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
      (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ wtU wt₂ hwU hw₂ P₁U P₂
  have htpV : TensorPreservesQuasiIso NKV :=
    @tensorPreservesQuasiIso_cornerLeftBim R _ 8 n₂ QV Q₂ V₀ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
      (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ wtV wt₂ hwV hw₂ P₁V P₂
  let sM₄ := DifferentialGradedModule.shift
    (@cornerRightMod₀ R _ 8 n₂ QU Q₂ U₀ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
      (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ M) 1
  obtain ⟨W, p, hp_qi, hW⟩ := exists_quasiIso_leftOrthogonal_acyclic U₀ sM₄
  have hWU : kProj SU (tensorObj NKU W) := kProj_tensor NKU hkU hW
  haveI hp_iso : IsIso ((toD' U₀).map p) := (isIso_q_map_toHomotopyCategory_map_iff U₀ p).2 hp_qi
  haveI hpU_iso : IsIso ((toD' SU).map ((tensorCompFunctor NKU).map p)) :=
    (isIso_q_map_toHomotopyCategory_map_iff SU _).2 (htpU p hp_qi)
  have hpV_raw_qi : QuasiIso ((forgetToCochainComplex V₀).map (twistRowMap T₀ ρ₀ p)) := by
    have hnat := twistRowDerivedIso_natural T₀ SuccIdx.wt (p1SuccDataU_wt R false) ρ₀ p
    have hcomp_iso : IsIso ((toD' V₀).map (twistRowMap T₀ ρ₀ p) ≫
        (twistRowDerivedIso T₀ sM₄ SuccIdx.wt (p1SuccDataU_wt R false) ρ₀).hom) := by
      rw [hnat]; infer_instance
    exact (isIso_q_map_toHomotopyCategory_map_iff V₀ _).1
      (@IsIso.of_isIso_comp_right _ _ _ _ _ ((toD' V₀).map (twistRowMap T₀ ρ₀ p))
        (twistRowDerivedIso T₀ sM₄ SuccIdx.wt (p1SuccDataU_wt R false) ρ₀).hom inferInstance hcomp_iso)
  haveI hpV_iso : IsIso ((toD' SV).map ((tensorCompFunctor NKV).map (twistRowMap T₀ ρ₀ p))) :=
    (isIso_q_map_toHomotopyCategory_map_iff SV _).2 (htpV _ hpV_raw_qi)
  let eM := shiftCorner4Iso Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V M
  have hnat_psiG : (tensorCompFunctor NKV).map (twistRowMap T₀ ρ₀ p) ≫
        psiKGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V sM₄ =
      psiKGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V W ≫
        twistRowMap T₁ ρ₁ ((tensorCompFunctor NKU).map p) := by
    refine bimTensor_hom_ext fun y s ↦ twistRowExt fun i ↦ ?_
    have hp := tensorCompFunctor_map_pure NKV (twistRowMap T₀ ρ₀ p) y s
    have hpA := psiKGen_pure Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V sM₄ ((twistRowMap T₀ ρ₀ p).toFun y) s i
    have hpG := psiKGen_pure Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V W y s i
    refine (congrArg (fun z ↦ twistRowEnt ((psiKGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V sM₄).toFun z) i) hp).trans
      (hpA.trans ?_)
    exact (Finset.sum_congr rfl fun j _ ↦
      (tensorCompFunctor_map_pure NKU p (twistRowEnt y j) _).symm).trans
      ((map_sum ((tensorCompFunctor NKU).map p).toFun _ Finset.univ).symm.trans
        (congrArg ((tensorCompFunctor NKU).map p).toFun hpG.symm))
  have hnat_psi : (tensorCompFunctor NKV).map (twistRowMap T₀ ρ₀ p ≫ eM.inv) ≫
        psiK Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V M =
      psiKGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V W ≫
        twistRowMap T₁ ρ₁ ((tensorCompFunctor NKU).map p) := by
    dsimp only [psiK]
    rw [← Category.assoc, ← Functor.map_comp, Category.assoc, eM.inv_hom_id, Category.comp_id]
    exact hnat_psiG
  let pV_map := (tensorCompFunctor NKV).map (twistRowMap T₀ ρ₀ p ≫ eM.inv)
  haveI : IsIso ((toD' SV).map pV_map) := by
    dsimp only [pV_map]; rw [Functor.map_comp, Functor.map_comp]; infer_instance
  -- Lift `W` and `twistRowMod T₅U N ρ₅U` to `p1LocU R true` to apply `hFF0`!
  let iLU := @shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
  let iLV := @shuffleInclL2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂
  let M₄1 := @cornerRightMod R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂ M
  let N₅1 := idemRightMod N iLU e₅U
    (@shufIdemR_mem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
    (@shufIdemR_idem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
    (@shufIdemR_d R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
    (fun a ↦ @shufInclL_comm_idemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅ a)
  let N₅0 := idemRightMod N (iLU.comp (p1LocForgetU R)) e₅U
    (@shufIdemR_mem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
    (@shufIdemR_idem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
    (@shufIdemR_d R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅)
    (fun a ↦ @shufInclL_comm_idemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂.v₅ _)
  let Y := twistRowMod T₁ N ρ₁
  let Y₅0 := idemRightMod Y (iLV.comp (p1LocForgetV R)) e₅V
    (@shufIdemR_mem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
    (@shufIdemR_idem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
    (@shufIdemR_d R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅)
    (fun a ↦ @shufInclL_comm_idemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂.v₅ _)
  let eM4_sh : DifferentialGradedModule.shift (restrictScalars (p1LocForgetU R) M₄1) 1 ≅ sM₄ :=
    { hom :=
        { toFun := LinearMap.id
          map_smul := fun x a ↦ Subtype.ext (congrArg (fun a' : _ ↦ M.rmodule.smul (op a') x.1)
            (congrArg (fun g : (p1LocU R false).Hom (p1LocU R true) ↦ iLU.toAlgebraHom (g.toAlgebraHom a)) hP₁U.symm))
          map_grading := fun _ _ h ↦ h, map_d := rfl }
      inv :=
        { toFun := LinearMap.id
          map_smul := fun x a ↦ Subtype.ext (congrArg (fun a' : _ ↦ M.rmodule.smul (op a') x.1)
            (congrArg (fun g : (p1LocU R false).Hom (p1LocU R true) ↦ iLU.toAlgebraHom (g.toAlgebraHom a)) hP₁U))
          map_grading := fun _ _ h ↦ h, map_d := rfl }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl) }
  let eW_src : (derivedRestriction (p1LocForgetU R)).obj ((toDerivedCategory' (p1LocU R true)).obj
      (DifferentialGradedModule.shift M₄1 1)) ≅ (toD' U₀).obj W :=
    derivedRestrictionObjIso (p1LocForgetU R) (DifferentialGradedModule.shift M₄1 1) ≪≫
    (toD' U₀).mapIso (shiftRestrictIso (p1LocForgetU R) M₄1).symm ≪≫
    (toD' U₀).mapIso eM4_sh ≪≫
    (asIso ((toD' U₀).map p)).symm
  let eN₅_tgt : (derivedRestriction (p1LocForgetU R)).obj ((toDerivedCategory' (p1LocU R true)).obj N₅1) ≅
      (toD' U₀).obj N₅0 :=
    derivedRestrictionObjIso (p1LocForgetU R) N₅1 ≪≫
    (toD' U₀).mapIso (restrictIdemRightIso N iLU (p1LocForgetU R) e₅U _ _ _ _)
  have hP₀_ff : Function.Bijective ((rHomD P₀).map : ((toD' U₀).obj W ⟶ (toD' U₀).obj N₅0) → _) :=
    bijective_map_of_iso_src (rHomD P₀) eW_src ((toD' U₀).obj N₅0)
      (bijective_map_of_iso _ eN₅_tgt (hFF0 _ _))
  -- Strict compatibility via `twistRowStrictUnit`!
  let adjU := homDataAdjEquiv NKU htpU hkU W
    (twistRowHomData T₅U (tensorObj NKU W) ρ₅U) (twistRowStrictUnit T₅U ρ₅U W)
    (twistRowStrictUnit_spec T₅U ρ₅U W) ((toD' SU).obj N)
  let adjV := homDataAdjEquiv NKV htpV hkV (twistRowMod T₀ W ρ₀)
    (twistRowHomData T₅V (tensorObj NKV (twistRowMod T₀ W ρ₀)) ρ₅V)
    (twistRowStrictUnit T₅V ρ₅V (twistRowMod T₀ W ρ₀))
    (twistRowStrictUnit_spec T₅V ρ₅V (twistRowMod T₀ W ρ₀))
    ((toD' SV).obj Y)
  let eNU_row := twistRowDerivedIso T₅U N (fun _ ↦ 0) hT₅U_wt ρ₅U
  let eNV_row := twistRowDerivedIso T₅V Y (fun _ ↦ 0) hT₅V_wt ρ₅V
  let eIdU : twistRowMod T₅U N ρ₅U ≅ N₅0 :=
    twistRowIdemIso N iL₀U _ _ _ _ hc₅U ≪≫
    idemRight_changeHom_iso N (congrArg (iLU.comp ·) hP₁U) _ _ _ _ _ _
  let eIdV : twistRowMod T₅V Y ρ₅V ≅ Y₅0 :=
    twistRowIdemIso Y iL₀V _ _ _ _ hc₅V ≪≫
    idemRight_changeHom_iso Y (congrArg (iLV.comp ·) hP₁V) _ _ _ _ _ _
  let eN : Y₅0 ≅ twistRowMod T₀ N₅0 ρ₀ := shuffleSuccRow_idemR_iso D₂ isPin₂ hpf₂ P₂.v₅ N
  let eP₀_W := twistRowDerivedIso T₀ W SuccIdx.wt (p1SuccDataU_wt R false) ρ₀
  let eP₀_N := twistRowDerivedIso T₀ N₅0 SuccIdx.wt (p1SuccDataU_wt R false) ρ₀
  have hW_bij : Function.Bijective (fun f : (toD' SU).obj (tensorObj NKU W) ⟶ (toD' SU).obj N ↦
      (toD' SV).map (psiKGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V W) ≫
        (twistRowDerivedIso T₁ _ SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).hom ≫
        (rHomD P₁).map f ≫
        (twistRowDerivedIso T₁ N SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).inv) := by
    let Φ := fun f : (toD' SU).obj (tensorObj NKU W) ⟶ (toD' SU).obj N ↦
      (toD' SV).map (psiKGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V W) ≫
        (twistRowDerivedIso T₁ _ SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).hom ≫
        (rHomD P₁).map f ≫
        (twistRowDerivedIso T₁ N SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).inv
    have hcomm : ∀ f : (toD' SU).obj (tensorObj NKU W) ⟶ (toD' SU).obj N,
        adjV (Φ f) ≫ eNV_row.inv ≫ (toD' V₀).map (eIdV.hom ≫ eN.hom) =
          eP₀_W.hom ≫ (rHomD P₀).map (adjU f ≫ eNU_row.inv ≫ (toD' U₀).map eIdU.hom) ≫ eP₀_N.inv := by
      intro f
      obtain ⟨f₀, rfl⟩ := exists_map_eq hWU f
      let g₀ : W ⟶ N₅0 := twistRowStrictUnit T₅U ρ₅U W ≫ twistRowMap T₅U ρ₅U f₀ ≫ eIdU.hom
      have hgU : adjU ((toD' SU).map f₀) ≫ eNU_row.inv ≫ (toD' U₀).map eIdU.hom = (toD' U₀).map g₀ := by
        have hnat := twistRowDerivedIso_natural T₅U (fun _ ↦ 0) hT₅U_wt ρ₅U f₀
        change ((toD' U₀).map (twistRowStrictUnit T₅U ρ₅U W) ≫
            (twistRowDerivedIso T₅U (tensorObj NKU W) (fun _ ↦ 0) hT₅U_wt ρ₅U).hom ≫
            (rHomD (TwistEnd.bimodule T₅U ρ₅U)).map ((toD' SU).map f₀)) ≫
            (twistRowDerivedIso T₅U N (fun _ ↦ 0) hT₅U_wt ρ₅U).inv ≫ (toD' U₀).map eIdU.hom =
          (toD' U₀).map (twistRowStrictUnit T₅U ρ₅U W ≫ twistRowMap T₅U ρ₅U f₀ ≫ eIdU.hom)
        rw [Category.assoc ((toD' U₀).map (twistRowStrictUnit T₅U ρ₅U W)),
          ← hnat, Category.assoc, Iso.hom_inv_id_assoc, ← (toD' U₀).map_comp, ← (toD' U₀).map_comp]
      have hΦ_eq : Φ ((toD' SU).map f₀) = (toD' SV).map
          (psiKGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V W ≫ twistRowMap T₁ ρ₁ f₀) := by
        dsimp only [Φ, P₁, SU]
        have hnat := twistRowDerivedIso_natural T₁ SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁ f₀
        rw [(toD' SV).map_comp]
        congr 1
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat.symm).trans
          ((Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id _)).trans (Category.comp_id _))))
      have hstrict : twistRowStrictUnit T₅V ρ₅V (twistRowMod T₀ W ρ₀) ≫
            twistRowMap T₅V ρ₅V (psiKGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V W ≫ twistRowMap T₁ ρ₁ f₀) ≫
            (eIdV.hom ≫ eN.hom) =
          twistRowMap T₀ ρ₀ g₀ := by
        refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ twistRowExt fun i ↦ Subtype.ext ?_)
        change f₀.toFun (twistRowEnt ((psiKGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V W).toFun
            ((tensorPure NKV (twistRowMod T₀ W ρ₀)).toLinearMap y (TwistCol.gen T₅V ()))) i) =
          f₀.toFun ((tensorPure NKU W).toLinearMap (twistRowEnt y i) (TwistCol.gen T₅U ()))
        congr 1
        refine (psiKGen_pure Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V W y (TwistCol.gen T₅V ()) i).trans ?_
        have hgenV : TwistCol.ent T₅V (TwistCol.gen T₅V ()) () = e₅V :=
          (congrFun (TwistCol.ent_gen T₅V ()) ()).trans (Pi.single_eq_same () _)
        have h1 : ∀ j, TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₅V (TwistCol.gen T₅V ()) ())) j i =
            if j = i then T₁.f i * e₅U else 0 := fun j ↦ by
          rw [hgenV, show TwistEnd.val T₁ (ρ₁.toAlgebraHom e₅V) j i = if j = i then T₁.f i * e₅U else 0 from
            shuffleSuccHom1_val_inclR_idem R D₂ isPin₂ hpf₂ P₂.v₅ j i]
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by
            have hz : (⟨fun _ ↦ TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₅V (TwistCol.gen T₅V ()) ())) j i, fun _ ↦ by
                change e₅U * _ = _
                rw [← shuffleSuccHom1_mul_shufIdemR_left D₂ isPin₂ hpf₂ P₂.v₅ _ j i]
                exact congrArg (fun z ↦ TwistEnd.val T₁ (ρ₁.toAlgebraHom z) j i)
                  ((show TwistCol.sub T₅V from TwistCol.gen T₅V ()).2 ())⟩ : NKU.rightModule.M) = 0 :=
              TwistCol.ent_ext T₅U (funext fun () ↦ (h1 j).trans (if_neg hj))
            rw [hz, map_zero]) (fun h ↦ absurd (Finset.mem_univ i) h)]
        have hbal := cornerLeftBim_pure_balance Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₂ (twistRowEnt y i) (T₀.f i) hP₁U
          (TwistCol.gen T₅U ())
        dsimp only at hbal
        have hyi : W.rmodule.smul (op (T₀.f i)) (twistRowEnt y i) = twistRowEnt y i :=
          (show TwistRow.sub T₀ W from y).2 i
        rw [hyi] at hbal
        refine (congrArg ((tensorPure NKU W).toLinearMap (twistRowEnt y i))
          (TwistCol.ent_ext T₅U (funext fun () ↦ ?_))).trans hbal.symm
        change TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₅V (TwistCol.gen T₅V ()) ())) i i =
          iLU.toAlgebraHom ((p1LocForgetU R).toAlgebraHom (T₀.f i)) * TwistCol.ent T₅U (TwistCol.gen T₅U ()) ()
        rw [(h1 i).trans (if_pos rfl),
          (congrFun (TwistCol.ent_gen T₅U ()) ()).trans (Pi.single_eq_same () _), p1LocForgetU_succF R i]; rfl
      rw [hΦ_eq, hgU]
      have hnatV := twistRowDerivedIso_natural T₅V (fun _ ↦ 0) hT₅V_wt ρ₅V
        (psiKGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V W ≫ twistRowMap T₁ ρ₁ f₀)
      have hstr : (toD' V₀).map (twistRowStrictUnit T₅V ρ₅V (twistRowMod T₀ W ρ₀)) ≫
            (toD' V₀).map (twistRowMap T₅V ρ₅V (psiKGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V W ≫ twistRowMap T₁ ρ₁ f₀)) ≫
            (toD' V₀).map (eIdV.hom ≫ eN.hom) =
          (toD' V₀).map (twistRowMap T₀ ρ₀ g₀) := by
        rw [← (toD' V₀).map_comp, ← (toD' V₀).map_comp, hstrict]
      have hnat0 := twistRowDerivedIso_natural T₀ SuccIdx.wt (p1SuccDataU_wt R false) ρ₀ g₀
      have hV_eq : adjV ((toD' SV).map (psiKGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V W ≫ twistRowMap T₁ ρ₁ f₀)) ≫
            eNV_row.inv ≫ (toD' V₀).map (eIdV.hom ≫ eN.hom) = (toD' V₀).map (twistRowMap T₀ ρ₀ g₀) := by
        change ((toD' V₀).map (twistRowStrictUnit T₅V ρ₅V (twistRowMod T₀ W ρ₀)) ≫
            (twistRowDerivedIso T₅V (tensorObj NKV (twistRowMod T₀ W ρ₀)) (fun _ ↦ 0) hT₅V_wt ρ₅V).hom ≫
            (rHomD (TwistEnd.bimodule T₅V ρ₅V)).map ((toD' SV).map _)) ≫
            (twistRowDerivedIso T₅V Y (fun _ ↦ 0) hT₅V_wt ρ₅V).inv ≫ (toD' V₀).map (eIdV.hom ≫ eN.hom) = _
        rw [Category.assoc ((toD' V₀).map (twistRowStrictUnit T₅V ρ₅V (twistRowMod T₀ W ρ₀))),
          ← hnatV, Category.assoc, Iso.hom_inv_id_assoc]
        exact hstr
      refine hV_eq.trans ?_
      exact ((Category.comp_id _).symm.trans (congrArg _ (Iso.hom_inv_id eP₀_N).symm)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat0).trans (Category.assoc _ _ _)))
    let postU := fun f : (toD' SU).obj (tensorObj NKU W) ⟶ (toD' SU).obj N ↦
      adjU f ≫ eNU_row.inv ≫ (toD' U₀).map eIdU.hom
    let postV := fun k : (toD' SV).obj (tensorObj NKV (twistRowMod T₀ W ρ₀)) ⟶ (toD' SV).obj Y ↦
      adjV k ≫ eNV_row.inv ≫ (toD' V₀).map (eIdV.hom ≫ eN.hom)
    let conj := fun h : (rHomD P₀).obj ((toD' U₀).obj W) ⟶ (rHomD P₀).obj ((toD' U₀).obj N₅0) ↦
      eP₀_W.hom ≫ h ≫ eP₀_N.inv
    have hpostU : Function.Bijective postU :=
      Function.bijective_iff_has_inverse.mpr ⟨fun g ↦ adjU.symm (g ≫ (toD' U₀).map eIdU.inv ≫ eNU_row.hom),
        fun f ↦ by
          dsimp only [postU]
          rw [Category.assoc (adjU f), Category.assoc eNU_row.inv, ← Category.assoc ((toD' U₀).map eIdU.hom),
            ← (toD' U₀).map_comp, eIdU.hom_inv_id, (toD' U₀).map_id, Category.id_comp,
            eNU_row.inv_hom_id]
          exact (congrArg adjU.symm (Category.comp_id (adjU f))).trans (adjU.symm_apply_apply f),
        fun g ↦ by
          dsimp only [postU]
          rw [adjU.apply_symm_apply, Category.assoc g, Category.assoc ((toD' U₀).map eIdU.inv),
            ← Category.assoc eNU_row.hom, eNU_row.hom_inv_id, Category.id_comp,
            ← (toD' U₀).map_comp, eIdU.inv_hom_id, (toD' U₀).map_id]; exact Category.comp_id g⟩
    have hpostV : Function.Bijective postV :=
      Function.bijective_iff_has_inverse.mpr ⟨fun g ↦ adjV.symm (g ≫ (toD' V₀).map (eN.inv ≫ eIdV.inv) ≫ eNV_row.hom),
        fun k ↦ by
          dsimp only [postV]
          rw [Category.assoc (adjV k), Category.assoc eNV_row.inv, ← Category.assoc ((toD' V₀).map _),
            ← (toD' V₀).map_comp, Category.assoc eIdV.hom, eN.hom_inv_id_assoc, eIdV.hom_inv_id,
            (toD' V₀).map_id, Category.id_comp, eNV_row.inv_hom_id]
          exact (congrArg adjV.symm (Category.comp_id (adjV k))).trans (adjV.symm_apply_apply k),
        fun g ↦ by
          dsimp only [postV]
          rw [adjV.apply_symm_apply, Category.assoc g, Category.assoc ((toD' V₀).map _),
            ← Category.assoc eNV_row.hom, eNV_row.hom_inv_id, Category.id_comp,
            ← (toD' V₀).map_comp, Category.assoc eN.inv, eIdV.inv_hom_id_assoc, eN.inv_hom_id,
            (toD' V₀).map_id]; exact Category.comp_id g⟩
    have hconj : Function.Bijective conj :=
      Function.bijective_iff_has_inverse.mpr ⟨fun h ↦ eP₀_W.inv ≫ h ≫ eP₀_N.hom,
        fun h ↦ by dsimp only [conj]; rw [← Category.assoc, eP₀_W.inv_hom_id_assoc, Category.assoc, eP₀_N.inv_hom_id]; exact Category.comp_id h,
        fun h ↦ by dsimp only [conj]; rw [← Category.assoc, eP₀_W.hom_inv_id_assoc, Category.assoc, eP₀_N.hom_inv_id]; exact Category.comp_id h⟩
    have hcomp_bij : Function.Bijective (postV ∘ Φ) := by
      rw [show postV ∘ Φ = conj ∘ (rHomD P₀).map ∘ postU from funext hcomm]
      exact (hconj.comp hP₀_ff).comp hpostU
    exact ⟨fun a b hab ↦ hcomp_bij.1 (congrArg postV hab), fun y ↦ by
      obtain ⟨x, hx⟩ := hcomp_bij.2 (postV y); exact ⟨x, hpostV.1 hx⟩⟩
  let Ψ := fun f : (toD' SU).obj (@varK R _ 8 n₂ QU Q₂ U₀ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
        (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ M) ⟶ (toD' SU).obj N ↦
      (toD' SV).map (psiK Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V M) ≫
        (twistRowDerivedIso T₁ _ SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).hom ≫
        (rHomD P₁).map f ≫
        (twistRowDerivedIso T₁ N SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).inv
  have hsq : ∀ f, (toD' SV).map pV_map ≫ Ψ f =
      (toD' SV).map (psiKGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V W) ≫
        (twistRowDerivedIso T₁ _ SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).hom ≫
        (rHomD P₁).map ((toD' SU).map ((tensorCompFunctor NKU).map p) ≫ f) ≫
        (twistRowDerivedIso T₁ N SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁).inv := fun f ↦ by
    have hnat := twistRowDerivedIso_natural T₁ SuccIdx.wt (shuffleSuccData1_wt R D₂ isPin₂ hpf₂) ρ₁
      ((tensorCompFunctor NKU).map p)
    dsimp only [Ψ, SV, varK]
    rw [← Category.assoc ((toD' _).map pV_map), ← (toD' _).map_comp, hnat_psi, (toD' _).map_comp, Category.assoc]
    congr 1
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat).trans
      ((Category.assoc _ _ _).trans (by rw [(rHomD P₁).map_comp, Category.assoc]; rfl)))
  let pre : ((toD' SU).obj (@varK R _ 8 n₂ QU Q₂ U₀ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
        (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ M) ⟶ (toD' SU).obj N) → _ :=
    fun f ↦ (toD' SU).map ((tensorCompFunctor NKU).map p) ≫ f
  let post : ((toD' SV).obj (@varK R _ 8 n₂ QV Q₂ V₀ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
        (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ (twistRowMod T₁ M ρ₁)) ⟶
        (toD' SV).obj Y) → _ :=
    fun g ↦ (toD' SV).map pV_map ≫ g
  have hpre_bij : Function.Bijective pre :=
    Function.bijective_iff_has_inverse.mpr ⟨fun f ↦ inv ((toD' SU).map ((tensorCompFunctor NKU).map p)) ≫ f,
      fun f ↦ by dsimp only [pre]; simp, fun f ↦ by dsimp only [pre]; simp⟩
  have hpost_bij : Function.Bijective post :=
    Function.bijective_iff_has_inverse.mpr ⟨fun g ↦ inv ((toD' SV).map pV_map) ≫ g,
      fun g ↦ by dsimp only [post]; simp, fun g ↦ by dsimp only [post]; simp⟩
  exact ⟨fun a b hab ↦ hpre_bij.1 (hW_bij.1 ((hsq a).symm.trans ((congrArg ((toD' SV).map pV_map ≫ ·) hab).trans (hsq b)))),
    fun y ↦ by
      obtain ⟨f', hf'⟩ := hW_bij.2 (post y)
      obtain ⟨f, rfl⟩ := hpre_bij.2 f'
      exact ⟨f, hpost_bij.1 ((hsq f).trans hf')⟩⟩

/-- Canonical isomorphism `(toD' A).obj (shift X 1) ≅ ((toD' A).obj X)⟦1⟧`. -/
def toDShiftIso (A : DifferentialGradedAlgebra.{0, 0} R) (X : DifferentialGradedModule.{0, 0, 0} A) :
    (toD' A).obj (DifferentialGradedModule.shift X 1) ≅ ((toD' A).obj X)⟦(1 : ℤ)⟧ :=
  ((quasiIsomorphisms' A).Q).mapIso
    (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ X 1).symm) ≪≫
  (((quasiIsomorphisms' A).Q).commShiftIso (1 : ℤ)).app ((toHomotopyCategory A).obj X)

lemma toDShiftIso_natural {A : DifferentialGradedAlgebra.{0, 0} R}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (u : X ⟶ Y) :
    (toD' A).map (shiftMap u 1) ≫ (toDShiftIso A Y).hom =
      (toDShiftIso A X).hom ≫ (CategoryTheory.shiftFunctor (derivedCategory' A) 1).map ((toD' A).map u) := by
  have hnat_comm := (((quasiIsomorphisms' A).Q).commShiftIso (1 : ℤ)).hom.naturality ((toHomotopyCategory A).map u)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_comm
  have hnat_eq : (toHomotopyCategory A).map (shiftMap u 1) ≫
      eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ Y 1).symm =
      eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ X 1).symm ≫
        (CategoryTheory.shiftFunctor (HomotopyCategory A) 1).map ((toHomotopyCategory A).map u) := by
    rw [← toHomotopyCategory_commShiftIso_hom_app_eq_eqToHom A Y 1,
      ← toHomotopyCategory_commShiftIso_hom_app_eq_eqToHom A X 1]
    exact ((toHomotopyCategory A).commShiftIso 1).hom.naturality u
  dsimp only [toDShiftIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  rw [← Category.assoc]
  have h1 : (toD' A).map (shiftMap u 1) ≫
      ((quasiIsomorphisms' A).Q).map (eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ Y 1).symm) =
      ((quasiIsomorphisms' A).Q).map ((toHomotopyCategory A).map (shiftMap u 1) ≫
        eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ Y 1).symm) :=
    (((quasiIsomorphisms' A).Q).map_comp _ _).symm
  rw [h1, hnat_eq, ((quasiIsomorphisms' A).Q).map_comp, Category.assoc]
  exact (congrArg (((quasiIsomorphisms' A).Q).map
    (eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ X 1).symm) ≫ ·) hnat_comm).trans
    (Category.assoc _ _ _).symm

/-- Strict isomorphism `coneModule (twistRowMap T φ f) ≅ twistRowMod T (coneModule f) φ`. -/
def twistRowConeIso {S B : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data S ι) (φ : B.Hom (TwistEnd.dga T))
    {K L : DifferentialGradedModule.{0, 0, 0} S} (f : K ⟶ L) :
    coneModule (twistRowMap T φ f) ≅ twistRowMod T (coneModule f) φ := by
  let cf := cone f
  let cTf := cone (twistRowMap T φ f)
  let fwd (x : (coneModule (twistRowMap T φ f)).M) : (twistRowMod T (coneModule f) φ).M :=
    (⟨fun i ↦ cf.coordinates.symm (twistRowEnt (cTf.coordinates x).1 i, twistRowEnt (cTf.coordinates x).2 i),
      fun i ↦ by
        apply cf.coordinates.injective
        rw [cf.coordinates.apply_symm_apply]
        change (L.rmodule.smul (op (T.f i)) (cf.coordinates (cf.coordinates.symm _)).1,
            K.rmodule.smul (op (T.f i)) (cf.coordinates (cf.coordinates.symm _)).2) = _
        rw [cf.coordinates.apply_symm_apply]
        exact Prod.ext ((show TwistRow.sub T L from (cTf.coordinates x).1).2 i)
          ((show TwistRow.sub T K from (cTf.coordinates x).2).2 i)⟩ : TwistRow.sub T (coneModule f))
  let bwd (y : (twistRowMod T (coneModule f) φ).M) : (coneModule (twistRowMap T φ f)).M :=
    cTf.coordinates.symm
      (twistRowMk (fun i ↦ (cf.coordinates (twistRowEnt y i)).1) (fun i ↦
          congrArg Prod.fst (congrArg cf.coordinates ((show TwistRow.sub T (coneModule f) from y).2 i))),
       twistRowMk (fun i ↦ (cf.coordinates (twistRowEnt y i)).2) (fun i ↦
          congrArg Prod.snd (congrArg cf.coordinates ((show TwistRow.sub T (coneModule f) from y).2 i))))
  refine dgModIsoOfBijective
    ({ toFun :=
        { toFun := fwd
          map_add' := fun x y ↦ twistRowExt fun i ↦ by
            change cf.coordinates.symm (twistRowEnt (cTf.coordinates (x + y)).1 i, twistRowEnt (cTf.coordinates (x + y)).2 i) =
              cf.coordinates.symm _ + cf.coordinates.symm _
            rw [map_add, ← map_add]; rfl
          map_smul' := fun r x ↦ twistRowExt fun i ↦ by
            change cf.coordinates.symm (twistRowEnt (cTf.coordinates (r • x)).1 i, twistRowEnt (cTf.coordinates (r • x)).2 i) =
              r • cf.coordinates.symm _
            rw [map_smul, ← map_smul]; rfl }
       map_smul := fun x b ↦ twistRowExt fun i ↦ by
         apply cf.coordinates.injective
         change (twistRowEnt ((twistRowMod T L φ).rmodule.smul (op b) (cTf.coordinates x).1) i,
             twistRowEnt ((twistRowMod T K φ).rmodule.smul (op b) (cTf.coordinates x).2) i) =
           cf.coordinates (∑ j, (coneModule f).rmodule.smul (op (TwistEnd.val T (φ.toAlgebraHom b) j i))
             (cf.coordinates.symm _))
         rw [map_sum, Prod.ext_iff]
         constructor
         · rw [twistRow_smul_ent, Prod.fst_sum]
           exact Finset.sum_congr rfl fun j _ ↦ by
             change _ = L.rmodule.smul _ (cf.coordinates (cf.coordinates.symm _)).1
             rw [cf.coordinates.apply_symm_apply]
         · rw [twistRow_smul_ent, Prod.snd_sum]
           exact Finset.sum_congr rfl fun j _ ↦ by
             change K.rmodule.smul (op (TwistEnd.val T (φ.toAlgebraHom b) j i)) (twistRowEnt (cTf.coordinates x).2 j) =
               K.rmodule.smul (op (TwistEnd.val T (φ.toAlgebraHom b) j i))
                 (cf.coordinates (cf.coordinates.symm (twistRowEnt (cTf.coordinates x).1 j, twistRowEnt (cTf.coordinates x).2 j))).2
             rw [cf.coordinates.apply_symm_apply]
       map_grading := fun p x hx i ↦ by
         rw [cf.grading_iff]
         dsimp only [LinearMap.coe_mk, AddHom.coe_mk, fwd]
         rw [cf.coordinates.apply_symm_apply]
         have h1 := ((cTf.grading_iff p x).mp hx).1 i
         have h2 := ((cTf.grading_iff p x).mp hx).2 i
         exact ⟨h1, by change twistRowEnt (cTf.coordinates x).2 i ∈ K.grading (p + T.deg i + 1)
                       exact K.mem_grading_congr (by ring) h2⟩
       map_d := LinearMap.ext fun x ↦ by
         induction x using DirectSum.Decomposition.inductionOn (coneModule (twistRowMap T φ f)).grading with
         | zero => simp [map_zero]
         | add a b ha hb =>
           have ha' : fwd ((coneModule (twistRowMap T φ f)).d a) = (twistRowMod T (coneModule f) φ).d (fwd a) := ha
           have hb' : fwd ((coneModule (twistRowMap T φ f)).d b) = (twistRowMod T (coneModule f) φ).d (fwd b) := hb
           apply twistRowExt; intro i
           change twistRowEnt (fwd ((coneModule (twistRowMap T φ f)).d (a + b))) i =
             twistRowEnt ((twistRowMod T (coneModule f) φ).d (fwd (a + b))) i
           rw [map_add, show fwd (a + b) = fwd a + fwd b from rfl,
             map_add (twistRowMod T (coneModule f) φ).d]
           exact congrArg₂ (· + ·) (congrArg (fun z ↦ twistRowEnt z i) ha')
             (congrArg (fun z ↦ twistRowEnt z i) hb')
         | @homogeneous p x =>
           have h1 : (cTf.coordinates x.1).1 ∈ TwistRow.gr T L p := ((cTf.grading_iff p x.1).mp x.2).1
           have h2 : (cTf.coordinates x.1).2 ∈ TwistRow.gr T K (p + 1) := ((cTf.grading_iff p x.1).mp x.2).2
           have hfx : (fwd x.1 : TwistRow.sub T (coneModule f)) ∈ TwistRow.gr T (coneModule f) p := fun i ↦ by
             rw [cf.grading_iff, cf.coordinates.apply_symm_apply]
             exact ⟨h1 i, K.mem_grading_congr (by ring) (h2 i)⟩
           apply twistRowExt; intro i
           apply cf.coordinates.injective
           change (twistRowEnt (cTf.coordinates ((coneModule (twistRowMap T φ f)).d x.1)).1 i,
               twistRowEnt (cTf.coordinates ((coneModule (twistRowMap T φ f)).d x.1)).2 i) =
             cf.coordinates ((twistRowDLin T (coneModule f) (fwd x.1)).1 i)
           rw [cTf.differential, twistRowDLin_of_mem T (coneModule f) hfx i, map_sub, map_zsmul, map_sum,
             cf.differential, cf.coordinates.apply_symm_apply]
           have hdL : twistRowEnt ((twistRowMod T L φ).d (cTf.coordinates x.1).1) i =
               L.d (twistRowEnt (cTf.coordinates x.1).1 i) -
                 (p.negOnePow : ℤ) • ∑ j, L.rmodule.smul (op (T.δ j i)) (twistRowEnt (cTf.coordinates x.1).1 j) :=
             twistRowDLin_of_mem T L h1 i
           have hdK : twistRowEnt ((twistRowMod T K φ).d (cTf.coordinates x.1).2) i =
               K.d (twistRowEnt (cTf.coordinates x.1).2 i) -
                 ((p + 1).negOnePow : ℤ) • ∑ j, K.rmodule.smul (op (T.δ j i)) (twistRowEnt (cTf.coordinates x.1).2 j) :=
             twistRowDLin_of_mem T K h2 i
           rw [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
             Prod.fst_sum, Prod.snd_sum]
           simp only [cf.coordinates.apply_symm_apply]
           constructor
           · change (twistRowEnt ((twistRowMod T L φ).d (cTf.coordinates x.1).1) i +
                 f.toFun (twistRowEnt (cTf.coordinates x.1).2 i)) =
               (L.d (twistRowEnt (cTf.coordinates x.1).1 i) + f.toFun (twistRowEnt (cTf.coordinates x.1).2 i)) -
                 (p.negOnePow : ℤ) • ∑ j, L.rmodule.smul (op (T.δ j i)) (twistRowEnt (cTf.coordinates x.1).1 j)
             rw [hdL]; abel
           · change -(twistRowEnt ((twistRowMod T K φ).d (cTf.coordinates x.1).2) i) =
               -K.d (twistRowEnt (cTf.coordinates x.1).2 i) -
                 (p.negOnePow : ℤ) • ∑ j, K.rmodule.smul (op (T.δ j i)) (twistRowEnt (cTf.coordinates x.1).2 j)
             rw [hdK, sgn_add_ff, Int.negOnePow_one, Units.val_neg, Units.val_one, mul_neg_one, neg_smul]; abel } :
      coneModule (twistRowMap T φ f) ⟶ twistRowMod T (coneModule f) φ)
    (Function.bijective_iff_has_inverse.mpr ⟨bwd,
      fun x ↦ cTf.coordinates.injective (by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, fwd, bwd]
        rw [cTf.coordinates.apply_symm_apply]
        exact Prod.ext (twistRowExt fun i ↦ congrArg Prod.fst (cf.coordinates.apply_symm_apply _))
          (twistRowExt fun i ↦ congrArg Prod.snd (cf.coordinates.apply_symm_apply _))),
      fun y ↦ twistRowExt fun i ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, fwd, bwd]
        change cf.coordinates.symm (twistRowEnt (cTf.coordinates (cTf.coordinates.symm _)).1 i,
          twistRowEnt (cTf.coordinates (cTf.coordinates.symm _)).2 i) = twistRowEnt y i
        rw [cTf.coordinates.apply_symm_apply]
        exact cf.coordinates.symm_apply_apply (twistRowEnt y i)⟩)

/-- `twistRowDerivedIso` commutes with the connecting morphism `shortExactDelta`. -/
theorem shortExactDelta_twistRow {S B : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data S ι) (w : ι → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i)
    (φ : B.Hom (TwistEnd.dga T))
    {K L M : DifferentialGradedModule.{0, 0, 0} S}
    (f : K ⟶ L) (g : L ⟶ M) (hfg : f ≫ g = 0)
    (hf_inj : Function.Injective f.toFun)
    (hg_surj : ∀ (n : ℤ) (m : M.M), m ∈ M.grading n → ∃ l ∈ L.grading n, g.toFun l = m)
    (hexact : ∀ (n : ℤ) (l : L.M), l ∈ L.grading n → g.toFun l = 0 →
      ∃ k ∈ K.grading n, f.toFun k = l)
    (hfgT : twistRowMap T φ f ≫ twistRowMap T φ g = 0)
    (hfT_inj : Function.Injective (twistRowMap T φ f).toFun)
    (hgT_surj : ∀ (n : ℤ) (m : (twistRowMod T M φ).M), m ∈ (twistRowMod T M φ).grading n →
      ∃ l ∈ (twistRowMod T L φ).grading n, (twistRowMap T φ g).toFun l = m)
    (hexactT : ∀ (n : ℤ) (l : (twistRowMod T L φ).M), l ∈ (twistRowMod T L φ).grading n →
      (twistRowMap T φ g).toFun l = 0 →
      ∃ k ∈ (twistRowMod T K φ).grading n, (twistRowMap T φ f).toFun k = l) :
    (twistRowDerivedIso T M w hw φ).hom ≫
        (rHomD (TwistEnd.bimodule T φ)).map (shortExactDelta f g hfg hf_inj hg_surj hexact ≫ (toDShiftIso S K).inv) =
      shortExactDelta (twistRowMap T φ f) (twistRowMap T φ g) hfgT hfT_inj hgT_surj hexactT ≫
        (toDShiftIso B (twistRowMod T K φ)).inv ≫ (toD' B).map (twistRowShiftIso T K φ 1).inv ≫
        (twistRowDerivedIso T (DifferentialGradedModule.shift K 1) w hw φ).hom := by
  let q := coneQuotientHom f g hfg
  let qT := coneQuotientHom (twistRowMap T φ f) (twistRowMap T φ g) hfgT
  have hq_iso : IsIso ((toD' S).map q) :=
    (isIso_q_map_toHomotopyCategory_map_iff S q).2
      (quasiIso_of_isQuasiIsomorphism q (isQuasiIsomorphism_coneQuotientHom f g hfg hf_inj hg_surj hexact))
  have hqT_iso : IsIso ((toD' B).map qT) :=
    (isIso_q_map_toHomotopyCategory_map_iff B qT).2
      (quasiIso_of_isQuasiIsomorphism qT (isQuasiIsomorphism_coneQuotientHom _ _ hfgT hfT_inj hgT_surj hexactT))
  let c := (twistRowConeIso T φ f).hom
  have hcq : c ≫ twistRowMap T φ q = qT :=
    DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ twistRowExt fun i ↦ by
      change g.toFun ((cone f).coordinates ((cone f).coordinates.symm
          (twistRowEnt ((cone (twistRowMap T φ f)).coordinates x).1 i,
           twistRowEnt ((cone (twistRowMap T φ f)).coordinates x).2 i))).1 =
        g.toFun (twistRowEnt ((cone (twistRowMap T φ f)).coordinates x).1 i)
      rw [(cone f).coordinates.apply_symm_apply])
  have hcp : c ≫ twistRowMap T φ (-coneProjection f) =
      (-coneProjection (twistRowMap T φ f)) ≫ (twistRowShiftIso T K φ 1).inv :=
    DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ twistRowExt fun i ↦ by
      change -((cone f).coordinates ((cone f).coordinates.symm
          (twistRowEnt ((cone (twistRowMap T φ f)).coordinates x).1 i,
           twistRowEnt ((cone (twistRowMap T φ f)).coordinates x).2 i))).2 =
        -(twistRowEnt ((cone (twistRowMap T φ f)).coordinates x).2 i)
      rw [(cone f).coordinates.apply_symm_apply])
  have hδS : shortExactDelta f g hfg hf_inj hg_surj hexact ≫ (toDShiftIso S K).inv =
      (@asIso _ _ _ _ ((toD' S).map q) hq_iso).inv ≫ (toD' S).map (-coneProjection f) := by
    let eQ := (quasiIsomorphisms' S).Q.commShiftIso (1 : ℤ)
    let eEq := eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel S) ℤ K 1).symm
    change ((@asIso _ _ _ _ ((toD' S).map q) hq_iso).inv ≫
      ((quasiIsomorphisms' S).Q.map ((toHomotopyCategory S).map (-coneProjection f) ≫ eEq) ≫
        eQ.hom.app ((toHomotopyCategory S).obj K))) ≫
      (eQ.inv.app ((toHomotopyCategory S).obj K) ≫ (quasiIsomorphisms' S).Q.map
        (eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel S) ℤ K 1))) = _
    rw [(quasiIsomorphisms' S).Q.map_comp]; simp only [Category.assoc]
    congr 1
    have hc1 : eQ.hom.app ((toHomotopyCategory S).obj K) ≫ eQ.inv.app ((toHomotopyCategory S).obj K) = 𝟙 _ :=
      (eQ.app ((toHomotopyCategory S).obj K)).hom_inv_id
    have hc2 : (quasiIsomorphisms' S).Q.map eEq ≫ (quasiIsomorphisms' S).Q.map
        (eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel S) ℤ K 1)) = 𝟙 _ := by
      rw [← (quasiIsomorphisms' S).Q.map_comp, eqToHom_trans, eqToHom_refl, (quasiIsomorphisms' S).Q.map_id]
    rw [← Category.assoc (eQ.hom.app _), hc1, Category.id_comp]
    exact (congrArg ((quasiIsomorphisms' S).Q.map ((toHomotopyCategory S).map (-coneProjection f)) ≫ ·) hc2).trans
      (Category.comp_id _)
  have hδB : shortExactDelta (twistRowMap T φ f) (twistRowMap T φ g) hfgT hfT_inj hgT_surj hexactT ≫
        (toDShiftIso B (twistRowMod T K φ)).inv =
      (@asIso _ _ _ _ ((toD' B).map qT) hqT_iso).inv ≫ (toD' B).map (-coneProjection (twistRowMap T φ f)) := by
    let eQ := (quasiIsomorphisms' B).Q.commShiftIso (1 : ℤ)
    let eEq := eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel B) ℤ (twistRowMod T K φ) 1).symm
    change ((@asIso _ _ _ _ ((toD' B).map qT) hqT_iso).inv ≫
      ((quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map (-coneProjection (twistRowMap T φ f)) ≫ eEq) ≫
        eQ.hom.app ((toHomotopyCategory B).obj (twistRowMod T K φ)))) ≫
      (eQ.inv.app ((toHomotopyCategory B).obj (twistRowMod T K φ)) ≫ (quasiIsomorphisms' B).Q.map
        (eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel B) ℤ (twistRowMod T K φ) 1))) = _
    rw [(quasiIsomorphisms' B).Q.map_comp]; simp only [Category.assoc]
    congr 1
    have hc1 : eQ.hom.app ((toHomotopyCategory B).obj (twistRowMod T K φ)) ≫
        eQ.inv.app ((toHomotopyCategory B).obj (twistRowMod T K φ)) = 𝟙 _ :=
      (eQ.app ((toHomotopyCategory B).obj (twistRowMod T K φ))).hom_inv_id
    have hc2 : (quasiIsomorphisms' B).Q.map eEq ≫ (quasiIsomorphisms' B).Q.map
        (eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel B) ℤ (twistRowMod T K φ) 1)) = 𝟙 _ := by
      rw [← (quasiIsomorphisms' B).Q.map_comp, eqToHom_trans, eqToHom_refl, (quasiIsomorphisms' B).Q.map_id]
    rw [← Category.assoc (eQ.hom.app _), hc1, Category.id_comp]
    exact (congrArg ((quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map (-coneProjection (twistRowMap T φ f))) ≫ ·) hc2).trans
      (Category.comp_id _)
  rw [hδS, ← Category.assoc (shortExactDelta _ _ _ _ _ _), hδB,
    (rHomD (TwistEnd.bimodule T φ)).map_comp]
  haveI : IsIso ((toD' B).map qT) := hqT_iso
  rw [← cancel_epi ((toD' B).map qT)]
  have hnat_q := twistRowDerivedIso_natural T w hw φ q
  have hnat_p := twistRowDerivedIso_natural T w hw φ (-coneProjection f)
  calc (toD' B).map qT ≫ (twistRowDerivedIso T M w hw φ).hom ≫
          (rHomD (TwistEnd.bimodule T φ)).map (@asIso _ _ _ _ ((toD' S).map q) hq_iso).inv ≫
          (rHomD (TwistEnd.bimodule T φ)).map ((toD' S).map (-coneProjection f))
      = (toD' B).map c ≫ ((toD' B).map (twistRowMap T φ q) ≫ (twistRowDerivedIso T M w hw φ).hom) ≫
          (rHomD (TwistEnd.bimodule T φ)).map (@asIso _ _ _ _ ((toD' S).map q) hq_iso).inv ≫
          (rHomD (TwistEnd.bimodule T φ)).map ((toD' S).map (-coneProjection f)) := by
          rw [← hcq, (toD' B).map_comp, Category.assoc, Category.assoc]
    _ = (toD' B).map c ≫ (twistRowDerivedIso T (coneModule f) w hw φ).hom ≫
          (rHomD (TwistEnd.bimodule T φ)).map ((toD' S).map (-coneProjection f)) := by
          rw [hnat_q, Category.assoc, ← Category.assoc ((rHomD _).map ((toD' S).map q)),
            ← (rHomD _).map_comp,
            show (toD' S).map q ≫ (@asIso _ _ _ _ ((toD' S).map q) hq_iso).inv = 𝟙 _ from
              (@asIso _ _ _ _ ((toD' S).map q) hq_iso).hom_inv_id,
            (rHomD _).map_id, Category.id_comp]
    _ = (toD' B).map (c ≫ twistRowMap T φ (-coneProjection f)) ≫
          (twistRowDerivedIso T (DifferentialGradedModule.shift K 1) w hw φ).hom := by
          rw [← hnat_p, ← Category.assoc ((toD' B).map c), ← (toD' B).map_comp]
    _ = _ := by
          rw [hcp, (toD' B).map_comp, Category.assoc]
          symm
          rw [← Category.assoc ((toD' B).map qT), ← Category.assoc ((toD' B).map qT),
            show (toD' B).map qT ≫ (@asIso _ _ _ _ ((toD' B).map qT) hqT_iso).inv = 𝟙 _ from
              (@asIso _ _ _ _ ((toD' B).map qT) hqT_iso).hom_inv_id,
            Category.id_comp]

/-- Exactness of `Hom(-, Z)` along a distinguished triangle `K → L → M → K⟦1⟧` (5-term sequence). -/
lemma five_lemma_triangle_ff
    {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D]
    {K L M Z : C} (f : K ⟶ L) (g : L ⟶ M) (δ : M ⟶ K⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g δ ∈ distTriang C)
    {K' L' M' Z' : D} (f' : K' ⟶ L') (g' : L' ⟶ M') (δ' : M' ⟶ K'⟦(1 : ℤ)⟧)
    (hT' : Triangle.mk f' g' δ' ∈ distTriang D)
    (v₁ : (L⟦(1 : ℤ)⟧ ⟶ Z) →+ (L'⟦(1 : ℤ)⟧ ⟶ Z'))
    (v₂ : (K⟦(1 : ℤ)⟧ ⟶ Z) →+ (K'⟦(1 : ℤ)⟧ ⟶ Z'))
    (v₃ : (M ⟶ Z) →+ (M' ⟶ Z'))
    (v₄ : (L ⟶ Z) →+ (L' ⟶ Z'))
    (v₅ : (K ⟶ Z) →+ (K' ⟶ Z'))
    (hc₁ : ∀ x, v₂ (f⟦(1 : ℤ)⟧' ≫ x) = f'⟦(1 : ℤ)⟧' ≫ v₁ x)
    (hc₂ : ∀ x, v₃ (δ ≫ x) = δ' ≫ v₂ x)
    (hc₃ : ∀ x, v₄ (g ≫ x) = g' ≫ v₃ x)
    (hc₄ : ∀ x, v₅ (f ≫ x) = f' ≫ v₄ x)
    (hv₁ : Function.Bijective v₁) (hv₂ : Function.Bijective v₂)
    (hv₄ : Function.Bijective v₄) (hv₅ : Function.Bijective v₅) :
    Function.Bijective v₃ := by
  let a₁ : (L⟦(1 : ℤ)⟧ ⟶ Z) →+ (K⟦(1 : ℤ)⟧ ⟶ Z) := AddMonoidHom.mk' (fun x ↦ f⟦(1 : ℤ)⟧' ≫ x) (fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
  let a₂ : (K⟦(1 : ℤ)⟧ ⟶ Z) →+ (M ⟶ Z) := AddMonoidHom.mk' (fun x ↦ δ ≫ x) (fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
  let a₃ : (M ⟶ Z) →+ (L ⟶ Z) := AddMonoidHom.mk' (fun x ↦ g ≫ x) (fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
  let a₄ : (L ⟶ Z) →+ (K ⟶ Z) := AddMonoidHom.mk' (fun x ↦ f ≫ x) (fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
  let b₁ : (L'⟦(1 : ℤ)⟧ ⟶ Z') →+ (K'⟦(1 : ℤ)⟧ ⟶ Z') := AddMonoidHom.mk' (fun x ↦ f'⟦(1 : ℤ)⟧' ≫ x) (fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
  let b₂ : (K'⟦(1 : ℤ)⟧ ⟶ Z') →+ (M' ⟶ Z') := AddMonoidHom.mk' (fun x ↦ δ' ≫ x) (fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
  let b₃ : (M' ⟶ Z') →+ (L' ⟶ Z') := AddMonoidHom.mk' (fun x ↦ g' ≫ x) (fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
  let b₄ : (L' ⟶ Z') →+ (K' ⟶ Z') := AddMonoidHom.mk' (fun x ↦ f' ≫ x) (fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
  have hT_r := rot_of_distTriang _ hT
  have hT_rr := rot_of_distTriang _ hT_r
  have hT'_r := rot_of_distTriang _ hT'
  have hT'_rr := rot_of_distTriang _ hT'_r
  refine five_lemma_add a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ v₁ v₂ v₃ v₄ v₅ ?_ ?_ ?_ ?_ ?_ ?_
    hc₁ hc₂ hc₃ hc₄ hv₁.2 hv₂ hv₄ hv₅.1
  · intro x; change δ ≫ f⟦(1 : ℤ)⟧' ≫ x = 0
    have h0 := comp_distTriang_mor_zero₂₃ _ hT_rr
    dsimp only [Triangle.rotate, Triangle.mk_mor₂, Triangle.mk_mor₃] at h0
    rw [← Category.assoc]
    have : δ ≫ f⟦(1 : ℤ)⟧' = 0 := by
      have h12 : δ ≫ (-(f⟦(1 : ℤ)⟧')) = 0 := comp_distTriang_mor_zero₁₂ _ hT_rr
      rw [Preadditive.comp_neg, neg_eq_zero] at h12; exact h12
    rw [this, Limits.zero_comp]
  · intro x hx
    obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ _ hT_r x hx
    exact ⟨y, hy.symm⟩
  · intro x hx
    obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ _ hT x hx
    exact ⟨y, hy.symm⟩
  · intro x hx
    obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ _ hT'_rr x hx
    exact ⟨-y, by
      change f'⟦(1 : ℤ)⟧' ≫ (-y) = x
      have hy' : (-(f'⟦(1 : ℤ)⟧')) ≫ y = x := hy.symm
      rw [Preadditive.comp_neg, ← Preadditive.neg_comp, hy']⟩
  · intro x hx
    obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ _ hT'_r x hx
    exact ⟨y, hy.symm⟩
  · intro x; change f' ≫ g' ≫ x = 0
    have h12 : f' ≫ g' = 0 := comp_distTriang_mor_zero₁₂ _ hT'
    rw [← Category.assoc, h12, Limits.zero_comp]

set_option maxHeartbeats 800000 in
include Q₂₀ D₂₀ P₁U P₁V P₂ in
/-- **Full faithfulness of `shuffleSuccBim1`:** `IsIso (adjD (shuffleSuccBim1 ...)).counit`. -/
theorem shuffleSuccBim1_isIso_counit
    {wt₂₀ : ∀ {a b : Fin n₂}, Q₂₀.Hom a b → ℕ} (hw₂₀ : @IsWeighted R _ n₂ Q₂₀ wt₂₀ D₂₀)
    {wtU : ∀ {a b : Fin 8}, (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)).Hom a b → ℕ}
    (hwU : @IsWeighted R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) wtU (p1DrinUData R))
    {wtV : ∀ {a b : Fin 8}, (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)).Hom a b → ℕ}
    (hwV : @IsWeighted R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) wtV (p1DrinVData R))
    {wt₂ : ∀ {a b : Fin n₂}, Q₂.Hom a b → ℕ} (hw₂ : IsWeighted R wt₂ D₂)
    (hP₁U : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
      (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) P₁U = p1LocForgetU R)
    (hP₁V : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
      (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) P₁V = p1LocForgetV R)
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (hFF0 : ∀ (X Z : derivedCategory' (p1LocU R true)),
      Function.Bijective (fun f : (derivedRestriction (p1LocForgetU R)).obj X ⟶
          (derivedRestriction (p1LocForgetU R)).obj Z ↦ (rHomD (p1SuccBim R false)).map f)) :
    IsIso (adjD (shuffleSuccBim1 R D₂ isPin₂ hpf₂)).counit := by
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  let SU := @shuffleDGA2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
  let SV := @shuffleDGA2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂
  let T₁ := shuffleSuccData1 R D₂ isPin₂ hpf₂
  let ρ₁ := shuffleSuccHom1 R D₂ isPin₂ hpf₂
  let P₁ := shuffleSuccBim1 R D₂ isPin₂ hpf₂
  have hT₁_wt : ∀ j i, T₁.δ j i ≠ 0 → SuccIdx.wt j < SuccIdx.wt i := shuffleSuccData1_wt R D₂ isPin₂ hpf₂
  haveI : IsCompactObject.{0} ((derivedTensorFunctor P₁).obj
      ((toHomotopyCategory SV ⋙ (quasiIsomorphisms' SV).Q).obj (regularModule SV))) :=
    isCompactObject_of_iso (derivedTensorRegularIso P₁) (TwistCol.isCompact T₁ SuccIdx.wt hT₁_wt)
  haveI : (rHomD P₁).Additive := (adjD P₁).right_adjoint_additive
  refine isIso_counit_of_regular P₁ ?_
  refine isIso_counit_app_of_bijective (adjD P₁) ((toD' SU).obj (regularModule SU)) fun Z ↦ ?_
  let Z₀ : DifferentialGradedModule.{0, 0, 0} SU := (((quasiIsomorphisms' SU).Q).objPreimage Z).as
  have eZ : (toD' SU).obj Z₀ ≅ Z := ((quasiIsomorphisms' SU).Q).objObjPreimageIso Z
  refine bijective_map_of_iso ((toD' SU).obj (regularModule SU)) eZ ?_
  -- Apply `five_lemma_triangle_ff` to `M = regularModule SU` and `N = Z₀`!
  let M : DifferentialGradedModule.{0, 0, 0} SU := regularModule SU
  let N : DifferentialGradedModule.{0, 0, 0} SU := Z₀
  let KU := @varK R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ M
  let AU_m := @varA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂ M
  let αU := @varAlpha R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ M
  let μU := @varMu R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂ M
  let GM := twistRowMod T₁ M ρ₁
  let GN := twistRowMod T₁ N ρ₁
  let KV := @varK R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ GM
  let AV_m := @varA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂ GM
  let αV := @varAlpha R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ GM
  let μV := @varMu R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂ GM
  have hexU := @varSES_exact R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ wtU wt₂ hwU hw₂ P₁U P₂ M
  have hexV := @varSES_exact R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ wtV wt₂ hwV hw₂ P₁V P₂ GM
  have hαμU : αU ≫ μU = 0 := @varAlpha_comp_varMu R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R)
    (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ M
  have hαμV : αV ≫ μV = 0 := @varAlpha_comp_varMu R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R)
    (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ GM
  let δU := shortExactDelta αU μU hαμU hexU.1 hexU.2.1 hexU.2.2
  let δV := shortExactDelta αV μV hαμV hexV.1 hexV.2.1 hexV.2.2
  have hαμG : twistRowMap T₁ ρ₁ αU ≫ twistRowMap T₁ ρ₁ μU = 0 := by
    rw [← twistRowMap_comp, hαμU]
    exact DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ twistRowExt fun _ ↦ rfl)
  have hexG := twistRowMap_exact T₁ ρ₁ hexU.1 hexU.2.1 hexU.2.2
  let δG := shortExactDelta (twistRowMap T₁ ρ₁ αU) (twistRowMap T₁ ρ₁ μU) hαμG hexG.1 hexG.2.1 hexG.2.2
  let pK := psiK Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V M
  let pA := psiA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M
  have hsqK : αV ≫ pA = pK ≫ twistRowMap T₁ ρ₁ αU := psiK_comp_varAlpha Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V M
  have hsqA : μV ≫ 𝟙 GM = pA ≫ twistRowMap T₁ ρ₁ μU := by
    rw [Category.comp_id]; exact (psiA_comp_varMu Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M).symm
  let eK := twistRowDerivedIso T₁ KU SuccIdx.wt hT₁_wt ρ₁
  let eA := twistRowDerivedIso T₁ AU_m SuccIdx.wt hT₁_wt ρ₁
  let eM := twistRowDerivedIso T₁ M SuccIdx.wt hT₁_wt ρ₁
  let eN := twistRowDerivedIso T₁ N SuccIdx.wt hT₁_wt ρ₁
  let esK := twistRowDerivedIso T₁ (DifferentialGradedModule.shift KU 1) SuccIdx.wt hT₁_wt ρ₁
  let esA := twistRowDerivedIso T₁ (DifferentialGradedModule.shift AU_m 1) SuccIdx.wt hT₁_wt ρ₁
  let shA_U := (toDShiftIso SU AU_m).symm
  let shK_U := (toDShiftIso SU KU).symm
  let shA_V := (toDShiftIso SV AV_m).symm
  let shK_V := (toDShiftIso SV KV).symm
  let v₁ : ((toD' SU).obj AU_m⟦(1 : ℤ)⟧ ⟶ (toD' SU).obj N) →+ ((toD' SV).obj AV_m⟦(1 : ℤ)⟧ ⟶ (toD' SV).obj GN) :=
    AddMonoidHom.mk' (fun x ↦ shA_V.hom ≫ (toD' SV).map (shiftMap pA 1 ≫ (twistRowShiftIso T₁ AU_m ρ₁ 1).inv) ≫
        esA.hom ≫ (rHomD P₁).map (shA_U.inv ≫ x) ≫ eN.inv)
      (fun x y ↦ by simp only [Preadditive.comp_add, Functor.map_add, Preadditive.add_comp])
  let v₂ : ((toD' SU).obj KU⟦(1 : ℤ)⟧ ⟶ (toD' SU).obj N) →+ ((toD' SV).obj KV⟦(1 : ℤ)⟧ ⟶ (toD' SV).obj GN) :=
    AddMonoidHom.mk' (fun x ↦ shK_V.hom ≫ (toD' SV).map (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫
        esK.hom ≫ (rHomD P₁).map (shK_U.inv ≫ x) ≫ eN.inv)
      (fun x y ↦ by simp only [Preadditive.comp_add, Functor.map_add, Preadditive.add_comp])
  let v₃ : ((toD' SU).obj M ⟶ (toD' SU).obj N) →+ ((toD' SV).obj GM ⟶ (toD' SV).obj GN) :=
    AddMonoidHom.mk' (fun x ↦ eM.hom ≫ (rHomD P₁).map x ≫ eN.inv)
      (fun x y ↦ by simp only [Functor.map_add, Preadditive.comp_add, Preadditive.add_comp])
  let v₄ : ((toD' SU).obj AU_m ⟶ (toD' SU).obj N) →+ ((toD' SV).obj AV_m ⟶ (toD' SV).obj GN) :=
    AddMonoidHom.mk' (fun x ↦ (toD' SV).map pA ≫ eA.hom ≫ (rHomD P₁).map x ≫ eN.inv)
      (fun x y ↦ by simp only [Functor.map_add, Preadditive.comp_add, Preadditive.add_comp])
  let v₅ : ((toD' SU).obj KU ⟶ (toD' SU).obj N) →+ ((toD' SV).obj KV ⟶ (toD' SV).obj GN) :=
    AddMonoidHom.mk' (fun x ↦ (toD' SV).map pK ≫ eK.hom ≫ (rHomD P₁).map x ≫ eN.inv)
      (fun x y ↦ by simp only [Functor.map_add, Preadditive.comp_add, Preadditive.add_comp])
  -- Bijectivity of `v₄, v₅`
  have hv₄ : Function.Bijective v₄ := rHomD_varA_bijective Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ hw₂₀ hwU hwV hw₂ hEquiv1 M N
  have hv₅ : Function.Bijective v₅ := rHomD_varK_bijective Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hwU hwV hw₂ hP₁U hP₁V hFF0 M N
  -- Bijectivity of `v₁, v₂` via `shiftTensorIso` + `rHomD_varA_bijective (shift M 1)` / `rHomD_varK_bijective (shift M 1)`
  let φU := @shufInclA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
  let φV := @shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
  let sA_U : DifferentialGradedModule.shift AU_m 1 ≅
      @varA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
        (DifferentialGradedModule.shift M 1) :=
    shiftTensorIso (regular φU) (restrictScalars φU M) ≪≫
    (tensorCompFunctor (regular φU)).mapIso (shiftRestrictIso φU M)
  let sA_V : DifferentialGradedModule.shift AV_m 1 ≅
      @varA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
        (twistRowMod T₁ (DifferentialGradedModule.shift M 1) ρ₁) :=
    shiftTensorIso (regular φV) (restrictScalars φV GM) ≪≫
    (tensorCompFunctor (regular φV)).mapIso
      (shiftRestrictIso φV GM ≪≫
        { hom := restrictMap φV (twistRowShiftIso T₁ M ρ₁ 1).inv
          inv := restrictMap φV (twistRowShiftIso T₁ M ρ₁ 1).hom
          hom_inv_id := rfl, inv_hom_id := rfl })
  have hv₁ : Function.Bijective v₁ := by
    have hbase := rHomD_varA_bijective Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ hw₂₀ hwU hwV hw₂ hEquiv1
      (DifferentialGradedModule.shift M 1) N
    have hcommA : shiftMap pA 1 ≫ (twistRowShiftIso T₁ AU_m ρ₁ 1).inv ≫ twistRowMap T₁ ρ₁ sA_U.hom =
        sA_V.hom ≫ psiA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ (DifferentialGradedModule.shift M 1) := by
      refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
        bimTensor_induction (regular φV) (restrictScalars φV GM) (P := fun z ↦
          (shiftMap pA 1 ≫ (twistRowShiftIso T₁ AU_m ρ₁ 1).inv ≫ twistRowMap T₁ ρ₁ sA_U.hom).toFun z =
          (sA_V.hom ≫ psiA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ (DifferentialGradedModule.shift M 1)).toFun z)
          (by simp [map_zero])
          (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
          (fun r a ha ↦ by rw [map_smul, map_smul, ha]) (fun y s ↦ twistRowExt fun i ↦ by
            have hsV : sA_V.hom.toFun ((tensorPure (regular φV) (restrictScalars φV GM)).toLinearMap y s) =
                (tensorPure (regular φV) (restrictScalars φV (twistRowMod T₁ (DifferentialGradedModule.shift M 1) ρ₁))).toLinearMap y s := by
              change ((tensorCompFunctor (regular φV)).map _).toFun
                ((shiftTensorIso (regular φV) (restrictScalars φV GM)).hom.toFun
                  ((tensorPure (regular φV) (restrictScalars φV GM)).toLinearMap y s)) = _
              exact (congrArg _ (shiftTensorIso_hom_pure _ _ _ _)).trans (tensorCompFunctor_map_pure _ _ _ _)
            have hsU : ∀ (m : M.M) (u : SU.A),
                sA_U.hom.toFun ((tensorPure (regular φU) (restrictScalars φU M)).toLinearMap m u) =
                (tensorPure (regular φU) (restrictScalars φU (DifferentialGradedModule.shift M 1))).toLinearMap m u := fun m u ↦ by
              change ((tensorCompFunctor (regular φU)).map _).toFun
                ((shiftTensorIso (regular φU) (restrictScalars φU M)).hom.toFun
                  ((tensorPure (regular φU) (restrictScalars φU M)).toLinearMap m u)) = _
              exact (congrArg _ (shiftTensorIso_hom_pure _ _ _ _)).trans (tensorCompFunctor_map_pure _ _ _ _)
            change sA_U.hom.toFun (twistRowEnt (pA.toFun ((tensorPure (regular φV) _).toLinearMap y s)) i) =
              twistRowEnt ((psiA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ (DifferentialGradedModule.shift M 1)).toFun
                (sA_V.hom.toFun ((tensorPure (regular φV) _).toLinearMap y s))) i
            rw [hsV]
            refine (congrArg sA_U.hom.toFun (psiA_pure Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ M y s i)).trans
              ((map_sum sA_U.hom.toFun _ Finset.univ).trans ?_)
            exact (Finset.sum_congr rfl fun j _ ↦ hsU _ _).trans
              (psiA_pure Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ (DifferentialGradedModule.shift M 1) y s i).symm) z)
    have hfac : ∀ x, v₁ x = shA_V.hom ≫ (toD' SV).map sA_V.hom ≫
        ((toD' SV).map (psiA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ (DifferentialGradedModule.shift M 1)) ≫
          (twistRowDerivedIso T₁ _ SuccIdx.wt hT₁_wt ρ₁).hom ≫
          (rHomD P₁).map ((toD' SU).map sA_U.inv ≫ shA_U.inv ≫ x) ≫ eN.inv) := fun x ↦ by
      dsimp only [v₁, AddMonoidHom.mk'_apply]
      have hnat := twistRowDerivedIso_natural T₁ SuccIdx.wt hT₁_wt ρ₁ sA_U.inv
      have hnat' : esA.hom ≫ (rHomD P₁).map (shA_U.inv ≫ x) =
          (toD' SV).map (twistRowMap T₁ ρ₁ sA_U.hom) ≫
            (twistRowDerivedIso T₁ _ SuccIdx.wt hT₁_wt ρ₁).hom ≫
            (rHomD P₁).map ((toD' SU).map sA_U.inv ≫ shA_U.inv ≫ x) := by
        symm
        calc (toD' SV).map (twistRowMap T₁ ρ₁ sA_U.hom) ≫
              (twistRowDerivedIso T₁ _ SuccIdx.wt hT₁_wt ρ₁).hom ≫
              (rHomD P₁).map ((toD' SU).map sA_U.inv ≫ shA_U.inv ≫ x)
            = (toD' SV).map (twistRowMap T₁ ρ₁ sA_U.hom) ≫
                ((twistRowDerivedIso T₁ _ SuccIdx.wt hT₁_wt ρ₁).hom ≫
                  (rHomD (TwistEnd.bimodule T₁ ρ₁)).map ((toD' SU).map sA_U.inv)) ≫
                (rHomD P₁).map (shA_U.inv ≫ x) := by
                rw [(rHomD P₁).map_comp, Category.assoc]; rfl
          _ = ((toD' SV).map (twistRowMap T₁ ρ₁ sA_U.hom) ≫
                (toD' SV).map (twistRowMap T₁ ρ₁ sA_U.inv)) ≫
                esA.hom ≫ (rHomD P₁).map (shA_U.inv ≫ x) := by
                rw [← hnat, Category.assoc, Category.assoc]
          _ = _ := by
                rw [← (toD' SV).map_comp, ← twistRowMap_comp, sA_U.hom_inv_id,
                  twistRowMap_id, (toD' SV).map_id, Category.id_comp]
      change shA_V.hom ≫ (toD' SV).map (shiftMap pA 1 ≫ (twistRowShiftIso T₁ AU_m ρ₁ 1).inv) ≫
          esA.hom ≫ (rHomD P₁).map (shA_U.inv ≫ x) ≫ eN.inv = _
      rw [← Category.assoc esA.hom, hnat', Category.assoc,
        ← Category.assoc ((toD' SV).map (shiftMap pA 1 ≫ _)),
        ← (toD' SV).map_comp, show (shiftMap pA 1 ≫ (twistRowShiftIso T₁ AU_m ρ₁ 1).inv) ≫ twistRowMap T₁ ρ₁ sA_U.hom =
          shiftMap pA 1 ≫ (twistRowShiftIso T₁ AU_m ρ₁ 1).inv ≫ twistRowMap T₁ ρ₁ sA_U.hom from Category.assoc _ _ _,
        hcommA, (toD' SV).map_comp]; simp only [Category.assoc]
    have hpre : Function.Bijective (fun x : (toD' SU).obj AU_m⟦(1 : ℤ)⟧ ⟶ (toD' SU).obj N ↦
        (toD' SU).map sA_U.inv ≫ shA_U.inv ≫ x) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun y ↦ shA_U.hom ≫ (toD' SU).map sA_U.hom ≫ y,
        fun x ↦ by simp only [Category.assoc, ← (toD' SU).map_comp_assoc, sA_U.hom_inv_id,
          (toD' SU).map_id, Category.id_comp, Iso.hom_inv_id_assoc],
        fun y ↦ by simp only [Category.assoc, Iso.inv_hom_id_assoc, ← (toD' SU).map_comp_assoc,
          sA_U.inv_hom_id, (toD' SU).map_id, Category.id_comp]⟩
    have hpost : Function.Bijective (fun g : _ ⟶ (toD' SV).obj GN ↦
        shA_V.hom ≫ (toD' SV).map sA_V.hom ≫ g) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun k ↦ (toD' SV).map sA_V.inv ≫ shA_V.inv ≫ k,
        fun g ↦ by simp only [Category.assoc, Iso.inv_hom_id_assoc, ← (toD' SV).map_comp_assoc,
          sA_V.inv_hom_id, (toD' SV).map_id, Category.id_comp],
        fun k ↦ by simp only [Category.assoc, ← (toD' SV).map_comp_assoc, sA_V.hom_inv_id,
          (toD' SV).map_id, Category.id_comp, Iso.hom_inv_id_assoc]⟩
    exact (show ⇑v₁ = _ from funext hfac) ▸ (hpost.comp hbase).comp hpre
  let NKU := @cornerLeftBim R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂
  let NKV := @cornerLeftBim R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂
  let M₄U := @cornerRightMod₀ R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ M
  let M₄V := @cornerRightMod₀ R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
    (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ GM
  let sK_U : DifferentialGradedModule.shift KU 1 ≅
      @varK R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
        (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ (DifferentialGradedModule.shift M 1) :=
    shiftTensorIso NKU (DifferentialGradedModule.shift M₄U 1) ≪≫
    (tensorCompFunctor NKU).mapIso
      { hom := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl
                 map_grading := fun p x hx ↦ M.mem_grading_congr (by ring) hx, map_d := rfl }
        inv := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl
                 map_grading := fun p x hx ↦ M.mem_grading_congr (by ring) hx, map_d := rfl }
        hom_inv_id := rfl, inv_hom_id := rfl }
  let sK_V : DifferentialGradedModule.shift KV 1 ≅
      @varK R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
        (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂
        (twistRowMod T₁ (DifferentialGradedModule.shift M 1) ρ₁) :=
    shiftTensorIso NKV (DifferentialGradedModule.shift M₄V 1) ≪≫
    (tensorCompFunctor NKV).mapIso
      { hom := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl
                 map_grading := fun p x hx i ↦ M.mem_grading_congr (by ring) (hx i)
                 map_d := LinearMap.ext fun z ↦ Subtype.ext (by
                   have hd := LinearMap.congr_fun (twistRowShiftIso T₁ M ρ₁ 1).inv.map_d z.1
                   exact congrArg (((1 : ℤ).negOnePow : ℤ) • ·) hd) }
        inv := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl
                 map_grading := fun p x hx i ↦ M.mem_grading_congr (by ring) (hx i)
                 map_d := LinearMap.ext fun z ↦ Subtype.ext (by
                   have hd := LinearMap.congr_fun (twistRowShiftIso T₁ M ρ₁ 1).hom.map_d z.1
                   exact congrArg (((1 : ℤ).negOnePow : ℤ) • ·) hd) }
        hom_inv_id := rfl, inv_hom_id := rfl }
  have hv₂ : Function.Bijective v₂ := by
    have hbase := rHomD_varK_bijective Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hwU hwV hw₂ hP₁U hP₁V hFF0
      (DifferentialGradedModule.shift M 1) N
    have hcommK : shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv ≫ twistRowMap T₁ ρ₁ sK_U.hom =
        sK_V.hom ≫ psiK Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V (DifferentialGradedModule.shift M 1) := by
      refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
        bimTensor_induction NKV (DifferentialGradedModule.shift M₄V 1) (P := fun z ↦
          (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv ≫ twistRowMap T₁ ρ₁ sK_U.hom).toFun z =
          (sK_V.hom ≫ psiK Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V (DifferentialGradedModule.shift M 1)).toFun z)
          (by simp [map_zero])
          (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
          (fun r a ha ↦ by rw [map_smul, map_smul, ha]) (fun y s ↦ twistRowExt fun i ↦ by
            have hsV : sK_V.hom.toFun ((tensorPure NKV (DifferentialGradedModule.shift M₄V 1)).toLinearMap y s) =
                (tensorPure NKV (DifferentialGradedModule.shift
                  (@cornerRightMod₀ R _ 8 n₂ QV Q₂ (p1LocV R false) (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂
                    (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂
                    (twistRowMod T₁ (DifferentialGradedModule.shift M 1) ρ₁)) 1)).toLinearMap y s := by
              change ((tensorCompFunctor NKV).map _).toFun
                ((shiftTensorIso NKV (DifferentialGradedModule.shift M₄V 1)).hom.toFun
                  ((tensorPure NKV (DifferentialGradedModule.shift M₄V 1)).toLinearMap y s)) = _
              exact (congrArg _ (shiftTensorIso_hom_pure _ _ _ _)).trans (tensorCompFunctor_map_pure _ _ _ _)
            have hsU : ∀ (m : M₄U.M) (u : NKU.rightModule.M),
                sK_U.hom.toFun ((tensorPure NKU (DifferentialGradedModule.shift M₄U 1)).toLinearMap m u) =
                (tensorPure NKU (DifferentialGradedModule.shift
                  (@cornerRightMod₀ R _ 8 n₂ QU Q₂ (p1LocU R false) (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂
                    (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂
                    (DifferentialGradedModule.shift M 1)) 1)).toLinearMap m u := fun m u ↦ by
              change ((tensorCompFunctor NKU).map _).toFun
                ((shiftTensorIso NKU (DifferentialGradedModule.shift M₄U 1)).hom.toFun
                  ((tensorPure NKU (DifferentialGradedModule.shift M₄U 1)).toLinearMap m u)) = _
              exact (congrArg _ (shiftTensorIso_hom_pure _ _ _ _)).trans (tensorCompFunctor_map_pure _ _ _ _)
            change sK_U.hom.toFun (twistRowEnt (pK.toFun ((tensorPure NKV _).toLinearMap y s)) i) =
              twistRowEnt ((psiK Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V (DifferentialGradedModule.shift M 1)).toFun
                (sK_V.hom.toFun ((tensorPure NKV _).toLinearMap y s))) i
            rw [hsV]
            refine (congrArg sK_U.hom.toFun (psiK_pure Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V M y s i)).trans
              ((map_sum sK_U.hom.toFun _ Finset.univ).trans ?_)
            exact (Finset.sum_congr rfl fun j _ ↦ hsU _ _).trans
              (psiK_pure Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V (DifferentialGradedModule.shift M 1) y s i).symm) z)
    have hfac : ∀ x, v₂ x = shK_V.hom ≫ (toD' SV).map sK_V.hom ≫
        ((toD' SV).map (psiK Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hP₁U hP₁V (DifferentialGradedModule.shift M 1)) ≫
          (twistRowDerivedIso T₁ _ SuccIdx.wt hT₁_wt ρ₁).hom ≫
          (rHomD P₁).map ((toD' SU).map sK_U.inv ≫ shK_U.inv ≫ x) ≫ eN.inv) := fun x ↦ by
      dsimp only [v₂, AddMonoidHom.mk'_apply]
      have hnat := twistRowDerivedIso_natural T₁ SuccIdx.wt hT₁_wt ρ₁ sK_U.inv
      have hnat' : esK.hom ≫ (rHomD P₁).map (shK_U.inv ≫ x) =
          (toD' SV).map (twistRowMap T₁ ρ₁ sK_U.hom) ≫
            (twistRowDerivedIso T₁ _ SuccIdx.wt hT₁_wt ρ₁).hom ≫
            (rHomD P₁).map ((toD' SU).map sK_U.inv ≫ shK_U.inv ≫ x) := by
        symm
        calc (toD' SV).map (twistRowMap T₁ ρ₁ sK_U.hom) ≫
              (twistRowDerivedIso T₁ _ SuccIdx.wt hT₁_wt ρ₁).hom ≫
              (rHomD P₁).map ((toD' SU).map sK_U.inv ≫ shK_U.inv ≫ x)
            = (toD' SV).map (twistRowMap T₁ ρ₁ sK_U.hom) ≫
                ((twistRowDerivedIso T₁ _ SuccIdx.wt hT₁_wt ρ₁).hom ≫
                  (rHomD (TwistEnd.bimodule T₁ ρ₁)).map ((toD' SU).map sK_U.inv)) ≫
                (rHomD P₁).map (shK_U.inv ≫ x) := by
                rw [(rHomD P₁).map_comp, Category.assoc]; rfl
          _ = ((toD' SV).map (twistRowMap T₁ ρ₁ sK_U.hom) ≫
                (toD' SV).map (twistRowMap T₁ ρ₁ sK_U.inv)) ≫
                esK.hom ≫ (rHomD P₁).map (shK_U.inv ≫ x) := by
                rw [← hnat, Category.assoc, Category.assoc]
          _ = _ := by
                rw [← (toD' SV).map_comp, ← twistRowMap_comp, sK_U.hom_inv_id,
                  twistRowMap_id, (toD' SV).map_id, Category.id_comp]
      change shK_V.hom ≫ (toD' SV).map (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫
          esK.hom ≫ (rHomD P₁).map (shK_U.inv ≫ x) ≫ eN.inv = _
      rw [← Category.assoc esK.hom, hnat', Category.assoc,
        ← Category.assoc ((toD' SV).map (shiftMap pK 1 ≫ _)),
        ← (toD' SV).map_comp, show (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫ twistRowMap T₁ ρ₁ sK_U.hom =
          shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv ≫ twistRowMap T₁ ρ₁ sK_U.hom from Category.assoc _ _ _,
        hcommK, (toD' SV).map_comp]; simp only [Category.assoc]
    have hpre : Function.Bijective (fun x : (toD' SU).obj KU⟦(1 : ℤ)⟧ ⟶ (toD' SU).obj N ↦
        (toD' SU).map sK_U.inv ≫ shK_U.inv ≫ x) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun y ↦ shK_U.hom ≫ (toD' SU).map sK_U.hom ≫ y,
        fun x ↦ by simp only [Category.assoc, ← (toD' SU).map_comp_assoc, sK_U.hom_inv_id,
          (toD' SU).map_id, Category.id_comp, Iso.hom_inv_id_assoc],
        fun y ↦ by simp only [Category.assoc, Iso.inv_hom_id_assoc, ← (toD' SU).map_comp_assoc,
          sK_U.inv_hom_id, (toD' SU).map_id, Category.id_comp]⟩
    have hpost : Function.Bijective (fun g : _ ⟶ (toD' SV).obj GN ↦
        shK_V.hom ≫ (toD' SV).map sK_V.hom ≫ g) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun k ↦ (toD' SV).map sK_V.inv ≫ shK_V.inv ≫ k,
        fun g ↦ by simp only [Category.assoc, Iso.inv_hom_id_assoc, ← (toD' SV).map_comp_assoc,
          sK_V.inv_hom_id, (toD' SV).map_id, Category.id_comp],
        fun k ↦ by simp only [Category.assoc, ← (toD' SV).map_comp_assoc, sK_V.hom_inv_id,
          (toD' SV).map_id, Category.id_comp, Iso.hom_inv_id_assoc]⟩
    exact (show ⇑v₂ = _ from funext hfac) ▸ (hpost.comp hbase).comp hpre
  have hv₃ : Function.Bijective v₃ := by
    refine five_lemma_triangle_ff ((toD' SU).map αU) ((toD' SU).map μU) δU
      (shortExactDelta_mem_distTriang αU μU hαμU hexU.1 hexU.2.1 hexU.2.2)
      ((toD' SV).map αV) ((toD' SV).map μV) δV
      (shortExactDelta_mem_distTriang αV μV hαμV hexV.1 hexV.2.1 hexV.2.2)
      v₁ v₂ v₃ v₄ v₅ ?_ ?_ ?_ ?_ hv₁ hv₂ hv₄ hv₅
    · intro x; dsimp only [v₁, v₂, AddMonoidHom.mk'_apply]
      have hshV := toDShiftIso_natural αV
      have hshU := toDShiftIso_natural αU
      have hts : (twistRowShiftIso T₁ KU ρ₁ 1).inv ≫ twistRowMap T₁ ρ₁ (shiftMap αU 1) =
          shiftMap (twistRowMap T₁ ρ₁ αU) 1 ≫ (twistRowShiftIso T₁ AU_m ρ₁ 1).inv := rfl
      have hnat := twistRowDerivedIso_natural T₁ SuccIdx.wt hT₁_wt ρ₁ (shiftMap αU 1)
      have h1 : shK_V.hom ≫ (toD' SV).map (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫
            esK.hom ≫ (rHomD P₁).map (shK_U.inv ≫ ((toD' SU).map αU)⟦(1 : ℤ)⟧' ≫ x) =
          ((toD' SV).map αV)⟦(1 : ℤ)⟧' ≫ shA_V.hom ≫
            (toD' SV).map (shiftMap pA 1 ≫ (twistRowShiftIso T₁ AU_m ρ₁ 1).inv) ≫
            esA.hom ≫ (rHomD P₁).map (shA_U.inv ≫ x) := by
        have hU : shK_U.inv ≫ ((toD' SU).map αU)⟦(1 : ℤ)⟧' = (toD' SU).map (shiftMap αU 1) ≫ shA_U.inv := hshU.symm
        have hV : ((toD' SV).map αV)⟦(1 : ℤ)⟧' ≫ shA_V.hom = shK_V.hom ≫ (toD' SV).map (shiftMap αV 1) := by
          dsimp only [shK_V, shA_V, Iso.symm_hom]
          rw [Iso.comp_inv_eq, Category.assoc, hshV, Iso.inv_hom_id_assoc]
        have hnat' : esK.hom ≫ (rHomD P₁).map ((toD' SU).map (shiftMap αU 1)) =
            (toD' SV).map (twistRowMap T₁ ρ₁ (shiftMap αU 1)) ≫ esA.hom := hnat.symm
        have h1_rhs : ((toD' SV).map αV)⟦(1 : ℤ)⟧' ≫ shA_V.hom ≫
              (toD' SV).map (shiftMap pA 1 ≫ (twistRowShiftIso T₁ AU_m ρ₁ 1).inv) ≫
              esA.hom ≫ (rHomD P₁).map (shA_U.inv ≫ x) =
            shK_V.hom ≫ (toD' SV).map (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫
              esK.hom ≫ (rHomD P₁).map ((toD' SU).map (shiftMap αU 1)) ≫ (rHomD P₁).map (shA_U.inv ≫ x) := by
          have hst : shiftMap αV 1 ≫ shiftMap pA 1 ≫ (twistRowShiftIso T₁ AU_m ρ₁ 1).inv =
              (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫ twistRowMap T₁ ρ₁ (shiftMap αU 1) :=
            DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
              congrArg (fun f ↦ f.toFun z) hsqK)
          rw [← Category.assoc (((toD' SV).map αV)⟦(1 : ℤ)⟧'), hV, Category.assoc,
            ← Category.assoc ((toD' SV).map (shiftMap αV 1)), ← (toD' SV).map_comp, hst,
            (toD' SV).map_comp, Category.assoc]
          exact congrArg (shK_V.hom ≫ (toD' SV).map (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫ ·)
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ (rHomD P₁).map (shA_U.inv ≫ x)) hnat').symm.trans (Category.assoc _ _ _)))
        rw [← Category.assoc shK_U.inv, hU, Category.assoc ((toD' SU).map (shiftMap αU 1)),
          (rHomD P₁).map_comp]
        exact h1_rhs.symm
      change shK_V.hom ≫ (toD' SV).map (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫
          esK.hom ≫ (rHomD P₁).map (shK_U.inv ≫ (toD' SU).map αU⟦(1 : ℤ)⟧' ≫ x) ≫ eN.inv =
        (toD' SV).map αV⟦(1 : ℤ)⟧' ≫ shA_V.hom ≫ (toD' SV).map (shiftMap pA 1 ≫ (twistRowShiftIso T₁ AU_m ρ₁ 1).inv) ≫
          esA.hom ≫ (rHomD P₁).map (shA_U.inv ≫ x) ≫ eN.inv
      calc shK_V.hom ≫ (toD' SV).map (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫
            esK.hom ≫ (rHomD P₁).map (shK_U.inv ≫ (toD' SU).map αU⟦(1 : ℤ)⟧' ≫ x) ≫ eN.inv
          = (shK_V.hom ≫ (toD' SV).map (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫
              esK.hom ≫ (rHomD P₁).map (shK_U.inv ≫ (toD' SU).map αU⟦(1 : ℤ)⟧' ≫ x)) ≫ eN.inv := by
              simp only [Category.assoc]
        _ = _ := by rw [h1]; simp only [Category.assoc]
    · intro x; dsimp only [v₂, v₃, AddMonoidHom.mk'_apply]
      have hnatδ := shortExactDelta_natural hαμV hexV.1 hexV.2.1 hexV.2.2
        hαμG hexG.1 hexG.2.1 hexG.2.2 pK pA (𝟙 GM) hsqK hsqA
      rw [(toD' SV).map_id, Category.id_comp] at hnatδ
      have hshP := toDShiftIso_natural pK
      have hδT := shortExactDelta_twistRow T₁ SuccIdx.wt hT₁_wt ρ₁ αU μU hαμU hexU.1 hexU.2.1 hexU.2.2
        hαμG hexG.1 hexG.2.1 hexG.2.2
      have hkey : eM.hom ≫ (rHomD P₁).map (δU ≫ shK_U.hom) =
          δV ≫ shK_V.hom ≫ (toD' SV).map (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫ esK.hom := by
        refine hδT.trans ?_
        rw [hnatδ, (toD' SV).map_comp, Category.assoc, Category.assoc]
        congr 1
        dsimp only [shK_V, Iso.symm_hom]
        have hshP' : ((toD' SV).map pK⟦(1 : ℤ)⟧') ≫ (toDShiftIso SV (twistRowMod T₁ KU ρ₁)).inv =
            (toDShiftIso SV KV).inv ≫ (toD' SV).map (shiftMap pK 1) := by
          rw [Iso.comp_inv_eq, Category.assoc, hshP, Iso.inv_hom_id_assoc]
        rw [← Category.assoc ((toD' SV).map pK⟦(1 : ℤ)⟧'), hshP']
        exact Category.assoc _ _ _
      change eM.hom ≫ (rHomD P₁).map (δU ≫ x) ≫ eN.inv =
        δV ≫ shK_V.hom ≫ (toD' SV).map (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫
          esK.hom ≫ (rHomD P₁).map (shK_U.inv ≫ x) ≫ eN.inv
      calc eM.hom ≫ (rHomD P₁).map (δU ≫ x) ≫ eN.inv
          = eM.hom ≫ (rHomD P₁).map ((δU ≫ shK_U.hom) ≫ shK_U.inv ≫ x) ≫ eN.inv := by
              simp only [Category.assoc, Iso.hom_inv_id_assoc]
        _ = (eM.hom ≫ (rHomD P₁).map (δU ≫ shK_U.hom)) ≫ (rHomD P₁).map (shK_U.inv ≫ x) ≫ eN.inv := by
              rw [(rHomD P₁).map_comp, Category.assoc, Category.assoc]
        _ = _ := by rw [hkey]; simp only [Category.assoc]
    · intro x
      change (toD' SV).map pA ≫ eA.hom ≫ (rHomD P₁).map ((toD' SU).map μU ≫ x) ≫ eN.inv =
        (toD' SV).map μV ≫ eM.hom ≫ (rHomD P₁).map x ≫ eN.inv
      have hnat := twistRowDerivedIso_natural T₁ SuccIdx.wt hT₁_wt ρ₁ μU
      have hnat' : eA.hom ≫ (rHomD P₁).map ((toD' SU).map μU) = (toD' SV).map (twistRowMap T₁ ρ₁ μU) ≫ eM.hom := hnat.symm
      rw [(rHomD P₁).map_comp, Category.assoc, ← Category.assoc eA.hom, hnat',
        ← Category.assoc ((toD' SV).map pA), ← Category.assoc ((toD' SV).map pA),
        ← (toD' SV).map_comp, ← hsqA, Category.comp_id]
      simp only [Category.assoc]
    · intro x
      change (toD' SV).map pK ≫ eK.hom ≫ (rHomD P₁).map ((toD' SU).map αU ≫ x) ≫ eN.inv =
        (toD' SV).map αV ≫ (toD' SV).map pA ≫ eA.hom ≫ (rHomD P₁).map x ≫ eN.inv
      have hnat := twistRowDerivedIso_natural T₁ SuccIdx.wt hT₁_wt ρ₁ αU
      have hnat' : eK.hom ≫ (rHomD P₁).map ((toD' SU).map αU) = (toD' SV).map (twistRowMap T₁ ρ₁ αU) ≫ eA.hom := hnat.symm
      rw [(rHomD P₁).map_comp, Category.assoc, ← Category.assoc eK.hom, hnat',
        ← Category.assoc ((toD' SV).map pK), ← Category.assoc ((toD' SV).map pK),
        ← (toD' SV).map_comp, ← hsqK, (toD' SV).map_comp]
      simp only [Category.assoc]
  have hconj : Function.Bijective (fun h : (rHomD P₁).obj ((toD' SU).obj M) ⟶ (rHomD P₁).obj ((toD' SU).obj N) ↦
      eM.hom ≫ h ≫ eN.inv) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun k ↦ eM.inv ≫ k ≫ eN.hom,
      fun h ↦ by dsimp only; rw [← Category.assoc, eM.inv_hom_id_assoc, Category.assoc, eN.inv_hom_id]; exact Category.comp_id h,
      fun k ↦ by dsimp only; rw [← Category.assoc, eM.hom_inv_id_assoc, Category.assoc, eN.hom_inv_id]; exact Category.comp_id k⟩
  exact ⟨fun a b hab ↦ hv₃.1 (show eM.hom ≫ (rHomD P₁).map a ≫ eN.inv = eM.hom ≫ (rHomD P₁).map b ≫ eN.inv by rw [hab]),
    fun y ↦ by obtain ⟨x, hx⟩ := hv₃.2 (eM.hom ≫ y ≫ eN.inv); exact ⟨x, hconj.1 hx⟩⟩

end PsiAndFF

end IntegralARC.PuncturedSquare
