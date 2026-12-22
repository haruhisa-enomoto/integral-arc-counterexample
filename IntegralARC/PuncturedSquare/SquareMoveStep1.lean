/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.PuncturedSquare.SquareMoveRow
public import IntegralARC.Kernel.BaseChangeAdj
public import IntegralARC.Kernel.ProjectiveComposition

/-! # First-coordinate shuffle successor bimodule and full faithfulness (Lemma 4.3)

Constructs the first-coordinate successor bimodule `shuffleSuccBim1` from `shuffleDGA2 DV D₂` to
`shuffleDGA2 DU D₂` (for any single-pin extension `D₂` of a weighted quiver DGA `D₂₀`), builds the
strict comparison maps `psiA` and `psiK` intertwining the variation short exact sequences along
`twistRowMod`, and proves full faithfulness `IsIso (adjD shuffleSuccBim1).counit` from `hEquiv1`
and `hFF0` via the five lemma.

## Main definitions
* `shuffleSuccData1`, `shuffleSuccData1_wt`, `shuffleSuccHom1`, `shuffleSuccBim1`: the
  first-coordinate successor twisted complex, DGA map, and `(S_V, S_U)`-bimodule.
* `shuffleSuccRow_restrictA_iso`, `shuffleSuccRow_corner4_iso`, `shuffleSuccRow_corner5_iso`:
  strict identifications of `twistRowMod` restricted to `A_V` and cut at `e₄, e₅`.
* `psiAGen`, `psiA`, `psiKGen`, `psiK`: strict comparison maps for the variation short exact
  sequence, commuting with `varAlpha`, `varMu`, and the strict adjunction units.
* `shuffleSuccBim1_isIso_counit`: `rHomD shuffleSuccBim1` is fully faithful (`IsIso counit`).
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

local instance (priority := high) smS1AlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) smS1ModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

private lemma sgn_sq_1 (n : ℤ) : (n.negOnePow : ℤ) * (n.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

private lemma sgn_add_1 (a b : ℤ) : ((a + b).negOnePow : ℤ) = (a.negOnePow : ℤ) * (b.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Units.val_mul]

/-! ## Section 1: First-coordinate shuffle successor bimodule `shuffleSuccBim1` -/

section ShuffleSucc1

variable (R : Type) [CommRing R]
  {n₂ : ℕ} [Q₂ : Quiver.{0} (Fin n₂)] (D₂ : QuiverDGData R (n := n₂))
  (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
  (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))

/-- First-coordinate successor twisted complex over `shuffleDGA2 (p1DrinUData R) D₂`. -/
abbrev shuffleSuccData1 :
    TwistCol.Data
      (@shuffleDGA2 R _ 8 n₂
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) Q₂
        (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂)
      SuccIdx :=
  letI := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  TwistCol.push
    (shuffleInclL2 (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂)
    (p1SuccDataU R true)

lemma shuffleSuccData1_wt (j i : SuccIdx)
    (h : (shuffleSuccData1 R D₂ isPin₂ hpf₂).δ j i ≠ 0) : j.wt < i.wt := by
  letI := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  exact p1SuccDataU_wt R true j i fun h0 ↦ h (by
    change (shuffleInclL2 (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom
      ((p1SuccDataU R true).δ j i) = 0
    rw [h0, map_zero])

lemma shuffleSucc1_hcf (b : D₂.algebra.A) (i : SuccIdx) :
    letI := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    (shuffleInclR2 (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom b *
      (shuffleSuccData1 R D₂ isPin₂ hpf₂).f i =
      (shuffleSuccData1 R D₂ isPin₂ hpf₂).f i *
      (shuffleInclR2 (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom b := by
  letI := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  induction b using DirectSum.Decomposition.inductionOn D₂.algebra.grading with
  | zero => rw [map_zero, zero_mul, mul_zero]
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  | @homogeneous m b =>
    have h := shuffleInclL2_comm_R2 (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
      ((p1SuccDataU R true).f_mem i) b.2 (Or.inl ((p1SuccDataU_pinFree R).1 i))
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
    exact h

lemma shuffleSucc1_hcd (m : ℤ) (b : D₂.algebra.A) (hb : b ∈ D₂.algebra.grading m) (j i : SuccIdx) :
    letI := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    (shuffleInclR2 (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom b *
      (shuffleSuccData1 R D₂ isPin₂ hpf₂).δ j i =
      (((shuffleSuccData1 R D₂ isPin₂ hpf₂).deg i -
          (shuffleSuccData1 R D₂ isPin₂ hpf₂).deg j + 1) * m).negOnePow •
        ((shuffleSuccData1 R D₂ isPin₂ hpf₂).δ j i *
          (shuffleInclR2 (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom b) := by
  letI := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  exact shuffleInclL2_comm_R2 (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
    ((p1SuccDataU R true).δ_mem j i) hb (Or.inl ((p1SuccDataU_pinFree R).2 j i))

lemma shuffleSucc1_hcomm :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    let T₁ := shuffleSuccData1 R D₂ isPin₂ hpf₂
    let iLU := @shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
    let iRU := @shuffleInclR2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
    let fL : (p1LocV R true).Hom (TwistEnd.dga T₁) :=
      (TwistEnd.pushHom iLU (p1SuccDataU R true)).comp (p1SuccHom R true)
    let fR : D₂.algebra.Hom (TwistEnd.dga T₁) :=
      twistEndDiagHom T₁ iRU (shuffleSucc1_hcf R D₂ isPin₂ hpf₂)
        (fun m b hb j i ↦ shuffleSucc1_hcd R D₂ isPin₂ hpf₂ m b hb j i)
    ∀ (p : @TauCeti.Quiver.TotalPath (Fin 8) QV) (q : TauCeti.Quiver.TotalPath (Fin n₂)),
      @pinCount 8 QV (p1DrinVIsPin R) _ _ p.2.2 = 0 ∨ pinCount isPin₂ q.2.2 = 0 →
      fR.toAlgebraHom (ofPath q) * fL.toAlgebraHom (@ofPath R (Fin 8) _ QV p) =
        ((@Quiver.Path.addWeight (Fin 8) QV ℤ _ (p1DrinVData R).degree _ _ p.2.2 *
            q.2.2.addWeight D₂.degree).negOnePow : ℤ) •
          (fL.toAlgebraHom (@ofPath R (Fin 8) _ QV p) * fR.toAlgebraHom (ofPath q)) := by
  letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  intro T₁ iLU iRU fL fR p q hpq
  let dp := @Quiver.Path.addWeight (Fin 8) QV ℤ _ (p1DrinVData R).degree _ _ p.2.2
  let dq := q.2.2.addWeight D₂.degree
  have hp_mem : @ofPath R (Fin 8) _ QV p ∈ (p1LocV R true).grading dp :=
    ofPath_mem_gradeBy (p1DrinVData R).degree p
  have hq_mem : (ofPath q : pathAlgebra R (Fin n₂)) ∈ D₂.algebra.grading dq :=
    ofPath_mem_gradeBy D₂.degree q
  have hanti : ∀ (r c : SuccIdx),
      iRU.toAlgebraHom (ofPath q) *
        iLU.toAlgebraHom (TwistEnd.val (p1SuccDataU R true)
          ((p1SuccHom R true).toAlgebraHom (@ofPath R (Fin 8) _ QV p)) r c) =
      (((dp + (p1SuccDataU R true).deg c - (p1SuccDataU R true).deg r) * dq).negOnePow : ℤ) •
        (iLU.toAlgebraHom (TwistEnd.val (p1SuccDataU R true)
          ((p1SuccHom R true).toAlgebraHom (@ofPath R (Fin 8) _ QV p)) r c) *
        iRU.toAlgebraHom (ofPath q)) := fun r c ↦ by
    refine @shuffleInclL2_comm_R2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂ _ _ _ _ ((p1SuccHom R true).map_grading dp _ hp_mem r c) hq_mem ?_
    rcases hpq with hp0 | hq0
    · exact Or.inl (@shuffleCommProd_ofPath_isPinFree R _ 8 8 QU QV (p1DrinUData R) (p1DrinUIsPin R)
        SuccIdx _ _ (p1SuccDataU R true) (p1DrinVData R) (p1DrinVIsPin R) (p1SuccHom R true)
        (p1SuccHom_idem_isPinFree R) (p1SuccHom_arrow_isPinFree R) p.1 p.2.1 p.2.2 hp0 r c)
    · exact Or.inr (HasPinCount.ofPath (R := R) (isPin := isPin₂) q hq0)
  have hvalR : ∀ r c : SuccIdx, TwistEnd.val T₁ (fR.toAlgebraHom (ofPath q)) r c =
      if r = c then ((T₁.deg c * dq).negOnePow : ℤ) • (T₁.f c * iRU.toAlgebraHom (ofPath q)) else 0 :=
    twistEndDiagHom_apply_homog T₁ iRU (shuffleSucc1_hcf R D₂ isPin₂ hpf₂)
      (fun m b hb j i ↦ shuffleSucc1_hcd R D₂ isPin₂ hpf₂ m b hb j i) hq_mem
  refine TwistEnd.ext T₁ fun r c ↦ ?_
  rw [show TwistEnd.val T₁ (fR.toAlgebraHom (ofPath q) * fL.toAlgebraHom (@ofPath R (Fin 8) _ QV p)) r c =
      ∑ k, TwistEnd.val T₁ (fR.toAlgebraHom (ofPath q)) r k *
        TwistEnd.val T₁ (fL.toAlgebraHom (@ofPath R (Fin 8) _ QV p)) k c from rfl,
    show TwistEnd.val T₁ (((dp * dq).negOnePow : ℤ) •
        (fL.toAlgebraHom (@ofPath R (Fin 8) _ QV p) * fR.toAlgebraHom (ofPath q))) r c =
      ((dp * dq).negOnePow : ℤ) • ∑ k, TwistEnd.val T₁ (fL.toAlgebraHom (@ofPath R (Fin 8) _ QV p)) r k *
        TwistEnd.val T₁ (fR.toAlgebraHom (ofPath q)) k c from rfl]
  have hL : (∑ k, TwistEnd.val T₁ (fR.toAlgebraHom (ofPath q)) r k *
        TwistEnd.val T₁ (fL.toAlgebraHom (@ofPath R (Fin 8) _ QV p)) k c) =
      ((T₁.deg r * dq).negOnePow : ℤ) •
        (iRU.toAlgebraHom (ofPath q) * TwistEnd.val T₁ (fL.toAlgebraHom (@ofPath R (Fin 8) _ QV p)) r c) := by
    rw [Finset.sum_eq_single r
      (fun k _ hk ↦ by rw [hvalR r k, if_neg hk.symm, zero_mul]) (by simp), hvalR r r, if_pos rfl,
      smul_mul_assoc, ← shuffleSucc1_hcf R D₂ isPin₂ hpf₂ (ofPath q) r, mul_assoc,
      ((fL.toAlgebraHom (@ofPath R (Fin 8) _ QV p)).cut r c).1]
  have hR : (∑ k, TwistEnd.val T₁ (fL.toAlgebraHom (@ofPath R (Fin 8) _ QV p)) r k *
        TwistEnd.val T₁ (fR.toAlgebraHom (ofPath q)) k c) =
      ((T₁.deg c * dq).negOnePow : ℤ) •
        (TwistEnd.val T₁ (fL.toAlgebraHom (@ofPath R (Fin 8) _ QV p)) r c * iRU.toAlgebraHom (ofPath q)) := by
    rw [Finset.sum_eq_single c
      (fun k _ hk ↦ by rw [hvalR k c, if_neg hk, mul_zero]) (by simp), hvalR c c, if_pos rfl,
      mul_smul_comm, ← mul_assoc, ((fL.toAlgebraHom (@ofPath R (Fin 8) _ QV p)).cut r c).2]
  rw [hL, hR]
  change ((T₁.deg r * dq).negOnePow : ℤ) •
      (iRU.toAlgebraHom (ofPath q) * iLU.toAlgebraHom (TwistEnd.val (p1SuccDataU R true)
        ((p1SuccHom R true).toAlgebraHom (@ofPath R (Fin 8) _ QV p)) r c)) =
    ((dp * dq).negOnePow : ℤ) • ((T₁.deg c * dq).negOnePow : ℤ) • _
  rw [hanti r c, smul_smul, smul_smul]
  congr 1
  rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 2; change T₁.deg r * dq + (dp + T₁.deg c - T₁.deg r) * dq = dp * dq + T₁.deg c * dq; ring

/-- First-coordinate successor DG algebra homomorphism
`shuffleDGA2 (p1DrinVData R) D₂ → TwistEnd.dga (shuffleSuccData1 R D₂ ...)`. -/
def shuffleSuccHom1 :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    (shuffleDGA2 (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂).Hom
      (TwistEnd.dga (shuffleSuccData1 R D₂ isPin₂ hpf₂)) :=
  @shuffleLiftPair2 R _ 8 n₂
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) Q₂
    (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂
    (TwistEnd.dga (shuffleSuccData1 R D₂ isPin₂ hpf₂))
    ((TwistEnd.pushHom
      (@shuffleInclL2 R _ 8 n₂
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) Q₂
        (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂)
      (p1SuccDataU R true)).comp (p1SuccHom R true))
    (twistEndDiagHom (shuffleSuccData1 R D₂ isPin₂ hpf₂)
      (@shuffleInclR2 R _ 8 n₂
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) Q₂
        (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂)
      (shuffleSucc1_hcf R D₂ isPin₂ hpf₂)
      (fun m b hb j i ↦ shuffleSucc1_hcd R D₂ isPin₂ hpf₂ m b hb j i))
    (shuffleSucc1_hcomm R D₂ isPin₂ hpf₂)

/-- First-coordinate successor bimodule from `shuffleDGA2 (p1DrinVData R) D₂` to
`shuffleDGA2 (p1DrinUData R) D₂`. -/
def shuffleSuccBim1 :=
  TwistEnd.bimodule (shuffleSuccData1 R D₂ isPin₂ hpf₂) (shuffleSuccHom1 R D₂ isPin₂ hpf₂)

lemma shuffleSuccHom1_comp_inclL :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    (shuffleSuccHom1 R D₂ isPin₂ hpf₂).comp
      (@shuffleInclL2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂) =
      (TwistEnd.pushHom
        (@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂)
        (p1SuccDataU R true)).comp (p1SuccHom R true) :=
  @shuffleLiftPair2_comp_inclL2 R _ 8 n₂
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) Q₂
    (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ _ _ _ (shuffleSucc1_hcomm R D₂ isPin₂ hpf₂)

lemma shuffleSuccHom1_comp_inclR :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    (shuffleSuccHom1 R D₂ isPin₂ hpf₂).comp
      (@shuffleInclR2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂) =
      twistEndDiagHom (shuffleSuccData1 R D₂ isPin₂ hpf₂)
        (@shuffleInclR2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂)
        (shuffleSucc1_hcf R D₂ isPin₂ hpf₂)
        (fun m b hb j i ↦ shuffleSucc1_hcd R D₂ isPin₂ hpf₂ m b hb j i) :=
  @shuffleLiftPair2_comp_inclR2 R _ 8 n₂
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) Q₂
    (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ _ _ _ (shuffleSucc1_hcomm R D₂ isPin₂ hpf₂)

lemma shuffleSuccHom1_val_inclL (v : (p1LocV R true).A) (r c : SuccIdx) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂)
      ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom
        ((@shuffleInclL2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂).toAlgebraHom v)) r c =
      (@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom
        (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom v) r c) :=
  congrArg (fun g ↦ TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂) (g.toAlgebraHom v) r c)
    (shuffleSuccHom1_comp_inclL R D₂ isPin₂ hpf₂)

lemma shuffleSuccHom1_val_inclR_homog {m : ℤ} {b : D₂.algebra.A} (hb : b ∈ D₂.algebra.grading m)
    (r c : SuccIdx) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂)
      ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom
        ((@shuffleInclR2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂).toAlgebraHom b)) r c =
      if r = c then
        (((p1SuccDataU R true).deg c * m).negOnePow : ℤ) •
          ((shuffleSuccData1 R D₂ isPin₂ hpf₂).f c *
            (@shuffleInclR2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom b)
      else 0 := by
  have h1 := congrArg (fun g ↦ TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂) (g.toAlgebraHom b) r c)
    (shuffleSuccHom1_comp_inclR R D₂ isPin₂ hpf₂)
  exact h1.trans (twistEndDiagHom_apply_homog (shuffleSuccData1 R D₂ isPin₂ hpf₂) _
    (shuffleSucc1_hcf R D₂ isPin₂ hpf₂)
    (fun m' b' hb' j i ↦ shuffleSucc1_hcd R D₂ isPin₂ hpf₂ m' b' hb' j i) hb r c)

lemma shuffleSuccHom1_val_inclR_idem (j : Fin n₂) (r c : SuccIdx) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂)
      ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom
        (@shufIdemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ j)) r c =
      if r = c then
        (shuffleSuccData1 R D₂ isPin₂ hpf₂).f c *
          @shufIdemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ j
      else 0 := by
  have h := shuffleSuccHom1_val_inclR_homog R D₂ isPin₂ hpf₂
    (vertexIdempotent_mem_gradeBy_zero D₂.degree j) r c
  simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
  exact h

end ShuffleSucc1

/-! ## Section 2: Strict restriction/corner identifications and variation maps `psiA`, `psiK` -/

section VarMaps

/-- Underlying DG algebra of a `QuiverDGData` with an explicit quiver argument (avoids instance clashes). -/
abbrev qAlg (R : Type) [CommRing R] {n : ℕ} (Q : Quiver.{0} (Fin n))
    (D : @QuiverDGData R _ n Q) : DifferentialGradedAlgebra.{0, 0} R :=
  @QuiverDGData.algebra R _ n Q D

/-- `tensorLeftData` with an explicit quiver argument. -/
abbrev qTensorLeftData (R : Type) [CommRing R] {n₂ : ℕ} (Q₂₀ : Quiver.{0} (Fin n₂))
    (D₂₀ : @QuiverDGData R _ n₂ Q₂₀) :=
  @tensorLeftData R _ n₂ Q₂₀ D₂₀

/-- `tensorLeftHom` with an explicit quiver argument. -/
abbrev qTensorLeftHom (R : Type) [CommRing R] {n₂ : ℕ} (Q₂₀ : Quiver.{0} (Fin n₂))
    (D₂₀ : @QuiverDGData R _ n₂ Q₂₀) :=
  @tensorLeftHom R _ n₂ Q₂₀ D₂₀

/-- `tensorLeftBim` with an explicit quiver argument. -/
abbrev qTensorLeftBim (R : Type) [CommRing R] {n₂ : ℕ} (Q₂₀ : Quiver.{0} (Fin n₂))
    (D₂₀ : @QuiverDGData R _ n₂ Q₂₀) :=
  @tensorLeftBim R _ n₂ Q₂₀ D₂₀

variable {R : Type} [CommRing R]
  {n₂ : ℕ} (Q₂₀ : Quiver.{0} (Fin n₂)) (D₂₀ : @QuiverDGData R _ n₂ Q₂₀)
  [Q₂ : Quiver.{0} (Fin n₂)] (D₂ : QuiverDGData R (n := n₂))
  (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
  (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
  (P₂ : SinglePinExt R (qAlg R Q₂₀ D₂₀) D₂ isPin₂)

lemma shuffleSuccHom1_val_shufInclA (a : ((p1LocV R true).tensorProduct (qAlg R Q₂₀ D₂₀)).A) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    let φU := @shufInclA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
    let φV := @shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
      ∀ r c : SuccIdx,
      TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂)
        ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom (φV.toAlgebraHom a)) r c =
        φU.toAlgebraHom (TwistEnd.val (qTensorLeftData R Q₂₀ D₂₀) ((qTensorLeftHom R Q₂₀ D₂₀).toAlgebraHom a) r c) := by
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  let φU := @shufInclA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
  let φV := @shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
  let T₁ := shuffleSuccData1 R D₂ isPin₂ hpf₂
  let TA := qTensorLeftData R Q₂₀ D₂₀
  let iLU := @shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
  let iRU := @shuffleInclR2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
  have htmulU : ∀ (u : (p1LocU R true).A) (b : (qAlg R Q₂₀ D₂₀).A),
      φU.toAlgebraHom (GradedTensorProduct.of R (p1LocU R true).grading (qAlg R Q₂₀ D₂₀).grading (u ⊗ₜ[R] b)) =
        iLU.toAlgebraHom u * iRU.toAlgebraHom (P₂.forget.toAlgebraHom b) :=
    @shufInclA_tmul R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
  have hf_eq : ∀ k : SuccIdx, φU.toAlgebraHom (TA.f k) = T₁.f k := fun k ↦ by
    change φU.toAlgebraHom (GradedTensorProduct.of R (p1LocU R true).grading (qAlg R Q₂₀ D₂₀).grading
      ((p1SuccDataU R true).f k ⊗ₜ[R] 1)) = iLU.toAlgebraHom ((p1SuccDataU R true).f k)
    rw [htmulU, map_one, map_one, mul_one]
  refine tensorProduct_induction (p1LocV R true) (qAlg R Q₂₀ D₂₀)
    (P := fun x ↦ ∀ r c : SuccIdx,
      TwistEnd.val T₁ ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom (φV.toAlgebraHom x)) r c =
        φU.toAlgebraHom (TwistEnd.val TA ((qTensorLeftHom R Q₂₀ D₂₀).toAlgebraHom x) r c))
    (fun r c ↦ by simp only [map_zero]; rfl)
    (fun x y hx hy r c ↦ by
      simp only [map_add]
      exact (congrArg₂ (· + ·) (hx r c) (hy r c)).trans (map_add φU.toAlgebraHom _ _).symm)
    (fun _ m v b r c ↦ ?_) a
  have htl : (qTensorLeftHom R Q₂₀ D₂₀).toAlgebraHom
      (GradedTensorProduct.of R (p1LocV R true).grading (qAlg R Q₂₀ D₂₀).grading (v.1 ⊗ₜ[R] b.1)) =
      (TwistEnd.pushHom (tensorInclLeft (p1LocU R true) (qAlg R Q₂₀ D₂₀)) (p1SuccDataU R true)).toAlgebraHom
        ((p1SuccHom R true).toAlgebraHom v.1) *
      (twistEndDiagHom TA (tensorInclRight (p1LocU R true) (qAlg R Q₂₀ D₂₀))
        (@tensorLeft_hcf R _ n₂ Q₂₀ D₂₀) (@tensorLeft_hcd R _ n₂ Q₂₀ D₂₀)).toAlgebraHom b.1 := by
    rw [qTensorLeftHom, tensorLeftHom, tensorLift_toAlgebraHom]
    exact tensorLiftAlgebraHom_tmul _ v.1 b.1
  rw [show φV.toAlgebraHom (GradedTensorProduct.of R (p1LocV R true).grading (qAlg R Q₂₀ D₂₀).grading (v.1 ⊗ₜ[R] b.1)) =
      (@shuffleInclL2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂).toAlgebraHom v.1 *
      (@shuffleInclR2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂).toAlgebraHom (P₂.forget.toAlgebraHom b.1) from
      @shufInclA_tmul R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂ v.1 b.1,
    map_mul, htl]
  change ∑ k, TwistEnd.val T₁ _ r k * TwistEnd.val T₁ _ k c =
    φU.toAlgebraHom (∑ k, TwistEnd.val TA _ r k * TwistEnd.val TA _ k c)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, shuffleSuccHom1_val_inclL R D₂ isPin₂ hpf₂ v.1 r k,
    shuffleSuccHom1_val_inclR_homog R D₂ isPin₂ hpf₂ (P₂.forget.map_grading m b.1 b.2) k c]
  have hL : iLU.toAlgebraHom (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom v.1) r k) =
      φU.toAlgebraHom (TwistEnd.val TA ((TwistEnd.pushHom (tensorInclLeft (p1LocU R true) (qAlg R Q₂₀ D₂₀))
        (p1SuccDataU R true)).toAlgebraHom ((p1SuccHom R true).toAlgebraHom v.1)) r k) := by
    change _ = φU.toAlgebraHom (GradedTensorProduct.includeLeft (p1LocU R true).grading (qAlg R Q₂₀ D₂₀).grading _)
    rw [GradedTensorProduct.includeLeft_apply, htmulU, map_one, map_one, mul_one]
  have hR : (if k = c then (((p1SuccDataU R true).deg c * m).negOnePow : ℤ) •
        (T₁.f c * iRU.toAlgebraHom (P₂.forget.toAlgebraHom b.1)) else 0) =
      φU.toAlgebraHom (TwistEnd.val TA ((twistEndDiagHom TA (tensorInclRight (p1LocU R true) (qAlg R Q₂₀ D₂₀))
        (@tensorLeft_hcf R _ n₂ Q₂₀ D₂₀) (@tensorLeft_hcd R _ n₂ Q₂₀ D₂₀)).toAlgebraHom b.1) k c) := by
    rw [twistEndDiagHom_apply_homog TA (tensorInclRight (p1LocU R true) (qAlg R Q₂₀ D₂₀))
      (@tensorLeft_hcf R _ n₂ Q₂₀ D₂₀) (@tensorLeft_hcd R _ n₂ Q₂₀ D₂₀) b.2]
    change (if k = c then _ else 0) = φU.toAlgebraHom (if k = c then _ else 0)
    by_cases hkc : k = c
    · subst hkc; rw [if_pos rfl, if_pos rfl, map_zsmul, map_mul, hf_eq]
      congr 2
      change _ = φU.toAlgebraHom (GradedTensorProduct.includeRight (p1LocU R true).grading (qAlg R Q₂₀ D₂₀).grading b.1)
      rw [GradedTensorProduct.includeRight_apply, htmulU, map_one, one_mul]
    · rw [if_neg hkc, if_neg hkc, map_zero]
  rw [hL, hR]

lemma shuffleSuccHom1_val_inclL_forget (v : (p1LocV R false).A) (r c : SuccIdx) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂)
      ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom
        ((@shuffleInclL2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂).toAlgebraHom
          ((p1LocForgetV R).toAlgebraHom v))) r c =
      (@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom
        ((p1LocForgetU R).toAlgebraHom
          (TwistEnd.val (p1SuccDataU R false) ((p1SuccHom R false).toAlgebraHom v) r c)) := by
  rw [shuffleSuccHom1_val_inclL R D₂ isPin₂ hpf₂]
  have hf := congrArg (fun g ↦ TwistEnd.val (p1SuccDataU R true) (g.toAlgebraHom v) r c)
    (p1SuccHom_forget R)
  exact congrArg _ hf

/-- Generic strict isomorphism restricting `twistRowMod T₁ M ρ₁` along a commutative square of DGAs. -/
def twistRow_pullback_iso {SU SV AU AV : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T₁ : TwistCol.Data SU ι) (TA : TwistCol.Data AU ι)
    (ρ₁ : SV.Hom (TwistEnd.dga T₁)) (ρA : AV.Hom (TwistEnd.dga TA))
    (φU : AU.Hom SU) (φV : AV.Hom SV)
    (hdeg : ∀ i, TA.deg i = T₁.deg i)
    (hf : ∀ i, φU.toAlgebraHom (TA.f i) = T₁.f i)
    (hδ : ∀ j i, φU.toAlgebraHom (TA.δ j i) = T₁.δ j i)
    (hval : ∀ a j i, TwistEnd.val T₁ (ρ₁.toAlgebraHom (φV.toAlgebraHom a)) j i =
      φU.toAlgebraHom (TwistEnd.val TA (ρA.toAlgebraHom a) j i))
    (M : DifferentialGradedModule.{0, 0, 0} SU) :
    restrictScalars φV (twistRowMod T₁ M ρ₁) ≅ twistRowMod TA (restrictScalars φU M) ρA := by
  let fwd (x : (restrictScalars φV (twistRowMod T₁ M ρ₁)).M) : (twistRowMod TA (restrictScalars φU M) ρA).M :=
    (⟨fun i ↦ (show TwistRow.sub T₁ M from x).1 i, fun i ↦ by
      change M.rmodule.smul (op (φU.toAlgebraHom (TA.f i))) ((show TwistRow.sub T₁ M from x).1 i) =
        (show TwistRow.sub T₁ M from x).1 i
      rw [hf i]; exact (show TwistRow.sub T₁ M from x).2 i⟩ : TwistRow.sub TA (restrictScalars φU M))
  let bwd (x : (twistRowMod TA (restrictScalars φU M) ρA).M) : (restrictScalars φV (twistRowMod T₁ M ρ₁)).M :=
    (⟨fun i ↦ (show TwistRow.sub TA (restrictScalars φU M) from x).1 i, fun i ↦ by
      have h : M.rmodule.smul (op (φU.toAlgebraHom (TA.f i))) ((show TwistRow.sub TA (restrictScalars φU M) from x).1 i) =
          (show TwistRow.sub TA (restrictScalars φU M) from x).1 i :=
        (show TwistRow.sub TA (restrictScalars φU M) from x).2 i
      rwa [hf i] at h⟩ : TwistRow.sub T₁ M)
  refine dgModIsoOfBijective
    ({ toFun := { toFun := fwd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
       map_smul := fun x a ↦ twistRowExt fun i ↦ by
         change ∑ j, M.rmodule.smul (op (TwistEnd.val T₁ (ρ₁.toAlgebraHom (φV.toAlgebraHom a)) j i))
             ((show TwistRow.sub T₁ M from x).1 j) =
           ∑ j, M.rmodule.smul (op (φU.toAlgebraHom (TwistEnd.val TA (ρA.toAlgebraHom a) j i)))
             ((show TwistRow.sub T₁ M from x).1 j)
         exact Finset.sum_congr rfl fun j _ ↦ by rw [hval a j i]
       map_grading := fun p x hx i ↦ by
         have h := hx i; change (show TwistRow.sub T₁ M from x).1 i ∈ M.grading (p + TA.deg i)
         rwa [hdeg i]
       map_d := LinearMap.ext fun x ↦ by
         induction x using DirectSum.Decomposition.inductionOn (twistRowMod T₁ M ρ₁).grading with
         | zero => simp [map_zero]
         | add a b ha hb =>
           have ha' : fwd ((twistRowMod T₁ M ρ₁).d a) = (twistRowMod TA (restrictScalars φU M) ρA).d (fwd a) := ha
           have hb' : fwd ((twistRowMod T₁ M ρ₁).d b) = (twistRowMod TA (restrictScalars φU M) ρA).d (fwd b) := hb
           apply twistRowExt; intro i
           change twistRowEnt ((twistRowMod T₁ M ρ₁).d (a + b)) i =
             twistRowEnt ((twistRowMod TA (restrictScalars φU M) ρA).d (fwd (a + b))) i
           rw [show fwd (a + b) = fwd a + fwd b from rfl, map_add, map_add]
           exact congrArg₂ (· + ·) (congrArg (fun z ↦ twistRowEnt z i) ha')
             (congrArg (fun z ↦ twistRowEnt z i) hb')
         | @homogeneous p x =>
           have hfx : (fwd x.1 : TwistRow.sub TA (restrictScalars φU M)) ∈ TwistRow.gr TA (restrictScalars φU M) p := fun i ↦ by
             have h := x.2 i; change (show TwistRow.sub T₁ M from x.1).1 i ∈ M.grading (p + TA.deg i)
             rwa [hdeg i]
           apply twistRowExt; intro i
           change (twistRowDLin T₁ M x.1).1 i = (twistRowDLin TA (restrictScalars φU M) (fwd x.1)).1 i
           rw [twistRowDLin_of_mem T₁ M x.2 i, twistRowDLin_of_mem TA (restrictScalars φU M) hfx i]
           congr 2; exact Finset.sum_congr rfl fun j _ ↦ by
             change M.rmodule.smul (op (T₁.δ j i)) _ = M.rmodule.smul (op (φU.toAlgebraHom (TA.δ j i))) _
             rw [hδ j i] } : restrictScalars φV (twistRowMod T₁ M ρ₁) ⟶ twistRowMod TA (restrictScalars φU M) ρA)
    (Function.bijective_iff_has_inverse.mpr ⟨bwd,
      fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- Strict isomorphism restricting `twistRowMod` of `shuffleSuccBim1` to `V₁ ⊗ D₂₀`. -/
def shuffleSuccRow_restrictA_iso
    (M : DifferentialGradedModule.{0, 0, 0}
      (@shuffleDGA2 R _ 8 n₂
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) Q₂
        (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂)) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    let φU := @shufInclA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
    let φV := @shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
    restrictScalars φV (twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂) M (shuffleSuccHom1 R D₂ isPin₂ hpf₂)) ≅
      twistRowMod (qTensorLeftData R Q₂₀ D₂₀) (restrictScalars φU M) (qTensorLeftHom R Q₂₀ D₂₀) := by
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  let φU := @shufInclA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
  let φV := @shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
  have hcomp_iL : ∀ u : (p1LocU R true).A,
      φU.toAlgebraHom ((tensorInclLeft (p1LocU R true) (qAlg R Q₂₀ D₂₀)).toAlgebraHom u) =
        (@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom u := fun u ↦ by
    change φU.toAlgebraHom (GradedTensorProduct.of R (p1LocU R true).grading (qAlg R Q₂₀ D₂₀).grading (u ⊗ₜ[R] 1)) = _
    have htm := @shufInclA_tmul R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂ u 1
    exact htm.trans (by rw [map_one, map_one, mul_one])
  exact twistRow_pullback_iso (shuffleSuccData1 R D₂ isPin₂ hpf₂) (qTensorLeftData R Q₂₀ D₂₀)
    (shuffleSuccHom1 R D₂ isPin₂ hpf₂) (qTensorLeftHom R Q₂₀ D₂₀) φU φV
    (fun _ ↦ rfl) (fun k ↦ hcomp_iL ((p1SuccDataU R true).f k))
    (fun j i ↦ hcomp_iL ((p1SuccDataU R true).δ j i))
    (fun a j i ↦ shuffleSuccHom1_val_shufInclA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ a j i) M

/-- General strict isomorphism cutting `twistRowMod T₁ M ρ₁` by an idempotent `eV` corresponding
to `eU` and restricting along `iV : B₀ → B` matching `iU : S₀ → S`. -/
def twistRow_idemRight_iso
    {S B S₀ B₀ : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T₁ : TwistCol.Data S ι) (T₀ : TwistCol.Data S₀ ι)
    (ρ₁ : B.Hom (TwistEnd.dga T₁)) (ρ₀ : B₀.Hom (TwistEnd.dga T₀))
    (iU : S₀.Hom S) (iV : B₀.Hom B)
    (eU : S.A) (heU : eU ∈ S.grading 0) (hidU : eU * eU = eU) (hdU : S.d eU = 0)
    (hcU : ∀ u : S₀.A, iU.toAlgebraHom u * eU = eU * iU.toAlgebraHom u)
    (eV : B.A) (heV : eV ∈ B.grading 0) (hidV : eV * eV = eV) (hdV : B.d eV = 0)
    (hcV : ∀ v : B₀.A, iV.toAlgebraHom v * eV = eV * iV.toAlgebraHom v)
    (hdeg : ∀ j, T₀.deg j = T₁.deg j)
    (hf : ∀ j, iU.toAlgebraHom (T₀.f j) = T₁.f j)
    (hδ : ∀ j i, iU.toAlgebraHom (T₀.δ j i) = T₁.δ j i)
    (hval_eV : ∀ j i, TwistEnd.val T₁ (ρ₁.toAlgebraHom eV) j i = if j = i then T₁.f i * eU else 0)
    (hval_iV : ∀ a j i, TwistEnd.val T₁ (ρ₁.toAlgebraHom (iV.toAlgebraHom a)) j i =
      iU.toAlgebraHom (TwistEnd.val T₀ (ρ₀.toAlgebraHom a) j i))
    (M : DifferentialGradedModule.{0, 0, 0} S) :
    idemRightMod (twistRowMod T₁ M ρ₁) iV eV heV hidV hdV hcV ≅
      twistRowMod T₀ (idemRightMod M iU eU heU hidU hdU hcU) ρ₀ := by
  let Y := twistRowMod T₁ M ρ₁
  let Mv := idemRightMod M iU eU heU hidU hdU hcU
  let Yv := idemRightMod Y iV eV heV hidV hdV hcV
  have heV_act : ∀ (y : Y.M) (i : ι),
      twistRowEnt (Y.rmodule.smul (op eV) y) i = M.rmodule.smul (op eU) (twistRowEnt y i) := fun y i ↦ by
    rw [twistRow_smul_ent]
    have hsum : ∑ j, M.rmodule.smul (op (TwistEnd.val T₁ (ρ₁.toAlgebraHom eV) j i)) (twistRowEnt y j) =
        M.rmodule.smul (op (TwistEnd.val T₁ (ρ₁.toAlgebraHom eV) i i)) (twistRowEnt y i) :=
      Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [hval_eV j i, if_neg hj, MulOpposite.op_zero]; exact M.rmodule.zero_smul _) (by simp)
    rw [hsum, hval_eV i i, if_pos rfl]
    letI := M.rmodule; change op (T₁.f i * eU) • twistRowEnt y i = op eU • twistRowEnt y i
    rw [op_mul, mul_smul]
    exact congrArg (op eU • ·) ((show TwistRow.sub T₁ M from y).2 i)
  let fwd (y : Yv.M) : (twistRowMod T₀ Mv ρ₀).M :=
    twistRowMk (fun i ↦ (⟨twistRowEnt (idemRightVal y) i, by
        change M.rmodule.smul (op eU) (twistRowEnt (idemRightVal y) i) = twistRowEnt (idemRightVal y) i
        rw [← heV_act (idemRightVal y) i]
        exact congrArg (fun z ↦ twistRowEnt z i) (show idemRightSub Y eV from y).2⟩ : idemRightSub M eU))
      fun i ↦ Subtype.ext (by
        change M.rmodule.smul (op (iU.toAlgebraHom (T₀.f i))) (twistRowEnt (idemRightVal y) i) = _
        rw [hf i]; exact (show TwistRow.sub T₁ M from idemRightVal y).2 i)
  let bwd (x : (twistRowMod T₀ Mv ρ₀).M) : Yv.M :=
    (⟨twistRowMk (fun i ↦ idemRightVal (twistRowEnt x i)) (fun i ↦ by
        have h := congrArg (fun z : Mv.M ↦ idemRightVal z) ((show TwistRow.sub T₀ Mv from x).2 i)
        change M.rmodule.smul (op (iU.toAlgebraHom (T₀.f i))) _ = _ at h
        rwa [hf i] at h),
      twistRowExt fun i ↦ by rw [heV_act]; exact (show idemRightSub M eU from twistRowEnt x i).2⟩ : idemRightSub Y eV)
  refine dgModIsoOfBijective
    ({ toFun := { toFun := fwd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
       map_smul := fun y a ↦ twistRowExt fun i ↦ Subtype.ext (by
         change twistRowEnt (Y.rmodule.smul (op (iV.toAlgebraHom a)) (idemRightVal y)) i =
           idemRightVal (∑ j, Mv.rmodule.smul (op (TwistEnd.val T₀ (ρ₀.toAlgebraHom a) j i)) (twistRowEnt (fwd y) j))
         rw [twistRow_smul_ent, show idemRightVal (∑ j, Mv.rmodule.smul (op (TwistEnd.val T₀ (ρ₀.toAlgebraHom a) j i))
             (twistRowEnt (fwd y) j)) = ∑ j, idemRightVal (Mv.rmodule.smul (op (TwistEnd.val T₀ (ρ₀.toAlgebraHom a) j i))
             (twistRowEnt (fwd y) j)) from Submodule.coe_sum _ _ _]
         exact Finset.sum_congr rfl fun j _ ↦ by
           change M.rmodule.smul (op (TwistEnd.val T₁ (ρ₁.toAlgebraHom (iV.toAlgebraHom a)) j i)) _ =
             M.rmodule.smul (op (iU.toAlgebraHom (TwistEnd.val T₀ (ρ₀.toAlgebraHom a) j i))) _
           rw [hval_iV a j i])
       map_grading := fun p y hy i ↦ by
         have h := hy i; change twistRowEnt (idemRightVal y) i ∈ M.grading (p + T₀.deg i)
         rwa [hdeg i]
       map_d := LinearMap.ext fun y ↦ by
         induction y using DirectSum.Decomposition.inductionOn Yv.grading with
         | zero =>
           apply twistRowExt; intro i; apply Subtype.ext
           have h0 : fwd 0 = 0 := twistRowExt fun _ ↦ Subtype.ext rfl
           change twistRowEnt (idemRightVal (Yv.d 0)) i = idemRightVal (twistRowEnt ((twistRowMod T₀ Mv ρ₀).d (fwd 0)) i)
           rw [map_zero Yv.d, h0, map_zero (twistRowMod T₀ Mv ρ₀).d]; rfl
         | add a b ha hb =>
           have ha' : fwd (Yv.d a) = (twistRowMod T₀ Mv ρ₀).d (fwd a) := ha
           have hb' : fwd (Yv.d b) = (twistRowMod T₀ Mv ρ₀).d (fwd b) := hb
           apply twistRowExt; intro i; apply Subtype.ext
           change twistRowEnt (idemRightVal (Yv.d (a + b))) i =
             idemRightVal (twistRowEnt ((twistRowMod T₀ Mv ρ₀).d (fwd (a + b))) i)
           rw [show fwd (a + b) = fwd a + fwd b from rfl, map_add Yv.d, map_add (twistRowMod T₀ Mv ρ₀).d]
           exact congrArg₂ (· + ·) (congrArg (fun z ↦ idemRightVal (twistRowEnt z i)) ha')
             (congrArg (fun z ↦ idemRightVal (twistRowEnt z i)) hb')
         | @homogeneous p y =>
           have hfy : (fwd y.1 : TwistRow.sub T₀ Mv) ∈ TwistRow.gr T₀ Mv p := fun i ↦ by
             have h := y.2 i; change twistRowEnt (idemRightVal y.1) i ∈ M.grading (p + T₀.deg i)
             rwa [hdeg i]
           apply twistRowExt; intro i; apply Subtype.ext
           change (twistRowDLin T₁ M (idemRightVal y.1)).1 i = idemRightVal ((twistRowDLin T₀ Mv (fwd y.1)).1 i)
           have hy₁ : (idemRightVal y.1 : TwistRow.sub T₁ M) ∈ TwistRow.gr T₁ M p := y.2
           rw [twistRowDLin_of_mem T₁ M hy₁ i, twistRowDLin_of_mem T₀ Mv hfy i]
           change M.d _ - (p.negOnePow : ℤ) • ∑ j, M.rmodule.smul (op (T₁.δ j i)) _ =
             M.d _ - (p.negOnePow : ℤ) • idemRightVal (∑ j, Mv.rmodule.smul (op (T₀.δ j i)) _)
           rw [show idemRightVal (∑ j, Mv.rmodule.smul (op (T₀.δ j i)) (twistRowEnt (fwd y.1) j)) =
             ∑ j, idemRightVal (Mv.rmodule.smul (op (T₀.δ j i)) (twistRowEnt (fwd y.1) j)) from
             Submodule.coe_sum _ _ _]
           congr 2; exact Finset.sum_congr rfl fun j _ ↦ by
             change M.rmodule.smul (op (T₁.δ j i)) _ = M.rmodule.smul (op (iU.toAlgebraHom (T₀.δ j i))) _
             rw [hδ j i] } : Yv ⟶ twistRowMod T₀ Mv ρ₀)
    (Function.bijective_iff_has_inverse.mpr ⟨bwd,
      fun y ↦ Subtype.ext (twistRowExt fun _ ↦ rfl),
      fun x ↦ twistRowExt fun _ ↦ Subtype.ext rfl⟩)

/-- Strict isomorphism cutting `twistRowMod` of `shuffleSuccBim1` by a right vertex idempotent `e_v`
and restricting to `p1LocV R false`. -/
def shuffleSuccRow_idemR_iso
    (v : Fin n₂)
    (M : DifferentialGradedModule.{0, 0, 0}
      (@shuffleDGA2 R _ 8 n₂
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) Q₂
        (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂)) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    let eU := @shufIdemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ v
    let eV := @shufIdemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ v
    idemRightMod (twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂) M (shuffleSuccHom1 R D₂ isPin₂ hpf₂))
      ((@shuffleInclL2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂).comp
        (p1LocForgetV R)) eV
      (@shufIdemR_mem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ v)
      (@shufIdemR_idem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ v)
      (@shufIdemR_d R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ v)
      (fun a ↦ @shufInclL_comm_idemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ v _) ≅
      twistRowMod (p1SuccDataU R false)
        (idemRightMod M
          ((@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).comp
            (p1LocForgetU R)) eU
          (@shufIdemR_mem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ v)
          (@shufIdemR_idem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ v)
          (@shufIdemR_d R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ v)
          (fun a ↦ @shufInclL_comm_idemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ v _))
        (p1SuccHom R false) :=
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  twistRow_idemRight_iso
    (shuffleSuccData1 R D₂ isPin₂ hpf₂) (p1SuccDataU R false)
    (shuffleSuccHom1 R D₂ isPin₂ hpf₂) (p1SuccHom R false)
    ((@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).comp
      (p1LocForgetU R))
    ((@shuffleInclL2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂).comp
      (p1LocForgetV R))
    (@shufIdemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ v)
    (@shufIdemR_mem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ v)
    (@shufIdemR_idem R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ v)
    (@shufIdemR_d R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ v)
    (fun a ↦ @shufInclL_comm_idemR R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ v _)
    (@shufIdemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ v)
    (@shufIdemR_mem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ v)
    (@shufIdemR_idem R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ v)
    (@shufIdemR_d R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ v)
    (fun a ↦ @shufInclL_comm_idemR R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ v _)
    (fun _ ↦ rfl)
    (fun j ↦ congrArg _ (p1LocForgetU_succF R j))
    (fun j i ↦ congrArg _ (p1LocForgetU_succDelta R j i))
    (shuffleSuccHom1_val_inclR_idem R D₂ isPin₂ hpf₂ v)
    (fun a r c ↦ by exact shuffleSuccHom1_val_inclL_forget D₂ isPin₂ hpf₂ a r c) M

/-- Helper: general comparison map for `regular φ_A` tensoring,
`psiAGen W : W_V ⊗_{A_V} S_V ⟶ G (W ⊗_{A_U} S_U)` where `W_V = twistRowMod TA W ρA`. -/
def psiAGen
    (W : @DifferentialGradedModule R _ ((p1LocU R true).tensorProduct (qAlg R Q₂₀ D₂₀))) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    let φU := @shufInclA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
    let φV := @shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
    tensorObj (regular φV) (twistRowMod (qTensorLeftData R Q₂₀ D₂₀) W (qTensorLeftHom R Q₂₀ D₂₀)) ⟶
      twistRowMod (shuffleSuccData1 R D₂ isPin₂ hpf₂) (tensorObj (regular φU) W)
        (shuffleSuccHom1 R D₂ isPin₂ hpf₂) := by
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  let SU := @shuffleDGA2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
  let SV := @shuffleDGA2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂
  let φU := @shufInclA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
  let φV := @shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
  let T₁ := shuffleSuccData1 R D₂ isPin₂ hpf₂
  let ρ₁ := shuffleSuccHom1 R D₂ isPin₂ hpf₂
  let TA := qTensorLeftData R Q₂₀ D₂₀
  let ρA := qTensorLeftHom R Q₂₀ D₂₀
  let WV := twistRowMod TA W ρA
  let WU := tensorObj (regular φU) W
  let pU := (tensorPure (regular φU) W).toLinearMap
  let toSV : (regular φV).rightModule.M → SV.A := fun s ↦ s
  letI := WU.rmodule
  have hcomp_iL : ∀ u : (p1LocU R true).A,
      φU.toAlgebraHom ((tensorInclLeft (p1LocU R true) (qAlg R Q₂₀ D₂₀)).toAlgebraHom u) =
        (@shuffleInclL2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂).toAlgebraHom u := fun u ↦ by
    change φU.toAlgebraHom (GradedTensorProduct.of R (p1LocU R true).grading (qAlg R Q₂₀ D₂₀).grading (u ⊗ₜ[R] 1)) = _
    have htm := @shufInclA_tmul R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂ u 1
    exact htm.trans (by rw [map_one, map_one, mul_one])
  have hδ : ∀ j i, φU.toAlgebraHom (TA.δ j i) = T₁.δ j i := fun j i ↦ hcomp_iL ((p1SuccDataU R true).δ j i)
  refine bimTensorLift (regular φV) WV (twistRowMod T₁ WU ρ₁)
    { toLinearMap :=
        { toFun := fun y ↦
            { toFun := fun s ↦
                twistRowMk (fun i ↦ ∑ j, pU (twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s)) j i))
                  fun i ↦ by
                    change op (T₁.f i) • ∑ j, pU (twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s)) j i) = _
                    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                    have h := (tensorPure (regular φU) W).map_right (twistRowEnt y j)
                      (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s)) j i) (T₁.f i)
                    exact h.symm.trans (congrArg (pU (twistRowEnt y j)) ((ρ₁.toAlgebraHom (toSV s)).cut j i).2)
              map_add' := fun s₁ s₂ ↦ twistRowExt fun i ↦ by
                change ∑ j, pU (twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s₁ + toSV s₂)) j i) =
                  (∑ j, pU (twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s₁)) j i)) +
                    ∑ j, pU (twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s₂)) j i)
                rw [map_add, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ ↦ map_add _ _ _
              map_smul' := fun r s ↦ twistRowExt fun i ↦ by
                change ∑ j, pU (twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (r • toSV s)) j i) =
                  r • ∑ j, pU (twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s)) j i)
                rw [map_smul, Finset.smul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ map_smul _ r _ }
          map_add' := fun y₁ y₂ ↦ LinearMap.ext fun s ↦ twistRowExt fun i ↦ by
            change ∑ j, pU (twistRowEnt y₁ j + twistRowEnt y₂ j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s)) j i) =
              (∑ j, pU (twistRowEnt y₁ j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s)) j i)) +
                ∑ j, pU (twistRowEnt y₂ j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s)) j i)
            simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]
          map_smul' := fun r y ↦ LinearMap.ext fun s ↦ twistRowExt fun i ↦ by
            change ∑ j, pU (r • twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s)) j i) =
              r • ∑ j, pU (twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s)) j i)
            simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum] }
      map_grading := fun p q y s i ↦ by
        change ∑ j, pU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s.1)) j i) ∈
          WU.grading (p + q + T₁.deg i)
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        have hm := (tensorPure (regular φU) W).map_grading (p + TA.deg j) (q + T₁.deg i - T₁.deg j)
          ⟨twistRowEnt y.1 j, y.2 j⟩
          ⟨TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s.1)) j i, ρ₁.map_grading q (toSV s.1) s.2 j i⟩
        exact (show p + TA.deg j + (q + T₁.deg i - T₁.deg j) = p + q + T₁.deg i by
          change p + T₁.deg j + (q + T₁.deg i - T₁.deg j) = p + q + T₁.deg i; ring) ▸ hm
      map_d := fun p y s ↦ by
        let mk (u : SV.A) : (twistRowMod T₁ WU ρ₁).M :=
          twistRowMk (fun i ↦ ∑ j, pU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom u) j i))
            (fun i ↦ by
              change op (T₁.f i) • ∑ j, pU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom u) j i) = _
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              exact ((tensorPure (regular φU) W).map_right _ _ _).symm.trans
                (congrArg (pU _) ((ρ₁.toAlgebraHom u).cut j i).2))
        let mkd (u : SV.A) : (twistRowMod T₁ WU ρ₁).M :=
          twistRowMk (fun i ↦ ∑ j, pU (twistRowEnt (WV.d y.1) j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom u) j i))
            (fun i ↦ by
              change op (T₁.f i) • ∑ j, pU (twistRowEnt (WV.d y.1) j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom u) j i) = _
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              exact ((tensorPure (regular φU) W).map_right _ _ _).symm.trans
                (congrArg (pU _) ((ρ₁.toAlgebraHom u).cut j i).2))
        suffices ∀ s' : SV.A, (twistRowMod T₁ WU ρ₁).d (mk s') = mkd s' + (p.negOnePow : ℤ) • mk (SV.d s') from
          this (toSV s)
        intro s'
        have hmk0 : mk 0 = 0 := twistRowExt fun i ↦ by
          change ∑ j, pU _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom 0) j i) = 0
          rw [map_zero]; exact Finset.sum_eq_zero fun j _ ↦ map_zero (pU _)
        have hmkd0 : mkd 0 = 0 := twistRowExt fun i ↦ by
          change ∑ j, pU _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom 0) j i) = 0
          rw [map_zero]; exact Finset.sum_eq_zero fun j _ ↦ map_zero (pU _)
        have hmk_add : ∀ a b, mk (a + b) = mk a + mk b := fun a b ↦ twistRowExt fun i ↦ by
          change ∑ j, pU _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom (a + b)) j i) =
            (∑ j, pU _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom a) j i)) + ∑ j, pU _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom b) j i)
          rw [map_add, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ map_add (pU _) _ _
        have hmkd_add : ∀ a b, mkd (a + b) = mkd a + mkd b := fun a b ↦ twistRowExt fun i ↦ by
          change ∑ j, pU _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom (a + b)) j i) =
            (∑ j, pU _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom a) j i)) + ∑ j, pU _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom b) j i)
          rw [map_add, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ map_add (pU _) _ _
        induction s' using DirectSum.Decomposition.inductionOn SV.grading with
        | zero => rw [hmk0, hmkd0, map_zero, map_zero, hmk0, smul_zero, add_zero]
        | add a b ha hb => rw [hmk_add, map_add, ha, hb, hmkd_add, map_add, hmk_add, smul_add]; abel
        | @homogeneous q s =>
          have hys_m : (mk s.1 : TwistRow.sub T₁ WU) ∈ TwistRow.gr T₁ WU (p + q) := fun i ↦ by
            change ∑ j, pU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j i) ∈
              WU.grading (p + q + T₁.deg i)
            refine Submodule.sum_mem _ fun j _ ↦ ?_
            have hm := (tensorPure (regular φU) W).map_grading (p + TA.deg j) (q + T₁.deg i - T₁.deg j)
              ⟨twistRowEnt y.1 j, y.2 j⟩
              ⟨TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j i, ρ₁.map_grading q s.1 s.2 j i⟩
            exact (show p + TA.deg j + (q + T₁.deg i - T₁.deg j) = p + q + T₁.deg i by
              change p + T₁.deg j + (q + T₁.deg i - T₁.deg j) = p + q + T₁.deg i; ring) ▸ hm
          apply twistRowExt; intro i
          change (twistRowDLin T₁ WU (mk s.1)).1 i = _
          rw [twistRowDLin_of_mem T₁ WU hys_m i]
          change WU.d (∑ j, pU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j i)) -
              ((p + q).negOnePow : ℤ) • ∑ k, op (T₁.δ k i) •
                ∑ j, pU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j k) =
            (∑ j, pU ((twistRowDLin TA W y.1).1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j i)) +
              (p.negOnePow : ℤ) • ∑ j, pU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (SV.d s.1)) j i)
          have hds : ∀ j l, TwistEnd.val T₁ (ρ₁.toAlgebraHom (SV.d s.1)) j l =
              ∑ k, T₁.δ j k * TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) k l +
                TwistCol.sgn T₁ j • SU.d (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j l) -
                (q.negOnePow : ℤ) • ∑ k, TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j k * T₁.δ k l := fun j l ↦ by
            rw [show ρ₁.toAlgebraHom (SV.d s.1) = TwistEnd.dLin T₁ (ρ₁.toAlgebraHom s.1) from ρ₁.map_d s.1]
            exact TwistEnd.val_dLin_homog T₁ (ρ₁.map_grading q s.1 s.2) j l
          have hpd : ∀ j, WU.d (pU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j i)) =
              pU (W.d (twistRowEnt y.1 j)) (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j i) +
                ((p + TA.deg j).negOnePow : ℤ) •
                  pU (twistRowEnt y.1 j) (SU.d (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j i)) := fun j ↦
            (tensorPure (regular φU) W).map_d (p + TA.deg j) ⟨twistRowEnt y.1 j, y.2 j⟩
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j i)
          simp only [map_sum, hpd, twistRowDLin_of_mem TA W y.2, hds, map_sub, LinearMap.sub_apply,
            map_zsmul, map_add, LinearMap.add_apply,
            Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_apply,
            Finset.smul_sum, smul_add, smul_sub, smul_smul, LinearMap.sum_apply, LinearMap.smul_apply]
          have h1 : (∑ j, ((p + TA.deg j).negOnePow : ℤ) •
                pU (twistRowEnt y.1 j) (SU.d (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j i))) =
              ∑ j, ((p.negOnePow : ℤ) * TwistCol.sgn T₁ j) •
                pU (twistRowEnt y.1 j) (SU.d (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j i)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [show TA.deg j = T₁.deg j from rfl, sgn_add_1]
          have h2 : (∑ k, ∑ j, ((p + q).negOnePow : ℤ) • op (T₁.δ k i) •
                pU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j k)) =
              ∑ j, ∑ k, ((p.negOnePow : ℤ) * (q.negOnePow : ℤ)) •
                pU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j k * T₁.δ k i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [sgn_add_1]
            exact congrArg (((p.negOnePow : ℤ) * (q.negOnePow : ℤ)) • ·)
              ((tensorPure (regular φU) W).map_right (twistRowEnt y.1 j)
                (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j k) (T₁.δ k i)).symm
          have h3 : (∑ j, ∑ k, (p.negOnePow : ℤ) •
                pU (W.rmodule.smul (op (TA.δ k j)) (twistRowEnt y.1 k))
                  (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j i)) =
              ∑ j, ∑ k, (p.negOnePow : ℤ) •
                pU (twistRowEnt y.1 j) (T₁.δ j k * TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) k i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [tensorPure_balance_regular φU W (twistRowEnt y.1 j) (TA.δ j k)
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) k i), hδ j k]
          have h0y : (∑ j, pU (W.d ((show TwistRow.sub TA W from y.1).1 j))
                (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j i)) =
              ∑ j, pU (W.d (twistRowEnt y.1 j)) (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j i) := rfl
          have h3' : (∑ j, ∑ k, (p.negOnePow : ℤ) •
                pU (W.rmodule.smul (op (TA.δ k j)) ((show TwistRow.sub TA W from y.1).1 k))
                  (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j i)) =
              ∑ j, ∑ k, (p.negOnePow : ℤ) •
                pU (W.rmodule.smul (op (TA.δ k j)) (twistRowEnt y.1 k))
                  (TwistEnd.val T₁ (ρ₁.toAlgebraHom s.1) j i) := rfl
          rw [h0y, h3', h1, h2, h3]; abel
      balance := fun _ q m y s a ↦ twistRowExt fun i ↦ by
        have hact : ((show SV.grading (q + m) from ((regular φV).leftAction.val.action m a).v q (q + m) rfl s) : SV.A) =
            φV.toAlgebraHom a.1 * toSV s.1 := regularBimoduleStructure_action φV m q a s
        change ∑ j, pU (∑ k, W.rmodule.smul (op (TwistEnd.val TA (ρA.toAlgebraHom a.1) k j)) (twistRowEnt y.1 k))
            (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s.1)) j i) =
          ∑ k, pU (twistRowEnt y.1 k) (TwistEnd.val T₁ (ρ₁.toAlgebraHom
            ((show SV.grading (q + m) from ((regular φV).leftAction.val.action m a).v q (q + m) rfl s).1)) k i)
        rw [hact, map_mul]
        change _ = ∑ k, pU (twistRowEnt y.1 k) (∑ j, TwistEnd.val T₁ (ρ₁.toAlgebraHom (φV.toAlgebraHom a.1)) k j *
          TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s.1)) j i)
        simp only [map_sum, LinearMap.sum_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [tensorPure_balance_regular φU W (twistRowEnt y.1 k) (TwistEnd.val TA (ρA.toAlgebraHom a.1) k j)
          (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s.1)) j i),
          shuffleSuccHom1_val_shufInclA Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ a.1 k j]
      map_right := fun y s b ↦ twistRowExt fun i ↦ by
        change ∑ j, pU (twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s * b)) j i) =
          ∑ k, op (TwistEnd.val T₁ (ρ₁.toAlgebraHom b) k i) •
            ∑ j, pU (twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s)) j k)
        rw [map_mul]
        change ∑ j, pU (twistRowEnt y j) (∑ k, TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s)) j k *
          TwistEnd.val T₁ (ρ₁.toAlgebraHom b) k i) = _
        simp only [map_sum, Finset.smul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
          (tensorPure (regular φU) W).map_right (twistRowEnt y j)
            (TwistEnd.val T₁ (ρ₁.toAlgebraHom (toSV s)) j k) (TwistEnd.val T₁ (ρ₁.toAlgebraHom b) k i) }

lemma psiAGen_pure (W : @DifferentialGradedModule R _ ((p1LocU R true).tensorProduct (qAlg R Q₂₀ D₂₀)))
    (y s) (i : SuccIdx) :
    letI QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    let φU := @shufInclA R _ 8 n₂ QU Q₂ (p1DrinUData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
    let φV := @shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) (qAlg R Q₂₀ D₂₀) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
    twistRowEnt ((psiAGen Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₂ W).toFun
        ((tensorPure (regular φV) (twistRowMod (qTensorLeftData R Q₂₀ D₂₀) W (qTensorLeftHom R Q₂₀ D₂₀))).toLinearMap y s)) i =
      ∑ j, (tensorPure (regular φU) W).toLinearMap (twistRowEnt y j)
        (TwistEnd.val (shuffleSuccData1 R D₂ isPin₂ hpf₂)
          ((shuffleSuccHom1 R D₂ isPin₂ hpf₂).toAlgebraHom (show _ from s)) j i) := by
  dsimp only [psiAGen]
  exact congrArg (fun z ↦ twistRowEnt z i) (bimTensorLift_pure _ _ _ _ y s)

end VarMaps

end IntegralARC.PuncturedSquare
