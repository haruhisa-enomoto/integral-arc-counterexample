/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.CutRetract

/-! # Left-corner vertex-cell hull transfer for `psSuccBim`

Proves `psSucc_leftIdemCut_inHull_of_p1` over an arbitrary commutative ring `R`,
lifting `InVertexCellHull` of vertex left corners from `p1SuccBim R true`
to `psSuccBim R` when `p1SuccBim R true` is a derived Morita bimodule.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Kernel IntegralARC.Kernel.Env
  IntegralARC.Lift IntegralARC.Line IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
  IntegralARC.WindowLift
open TauCeti TauCeti.PathAlgebra
open scoped BigOperators TensorProduct DirectSum GradedTensorProduct

set_option backward.isDefEq.respectTransparency false

section OppBimHullSec

variable {R : Type} [CommRing R]

lemma dgaHom_ext {A B : DifferentialGradedAlgebra.{0, 0} R} {f g : A.Hom B}
    (h : f.toAlgebraHom = g.toAlgebraHom) : f = g := by
  cases f; cases g; congr

lemma rev_mul_mem (A : DifferentialGradedAlgebra.{0, 0} R) (p q : ℤ) (a b : A.A)
    (ha : a ∈ A.grading p) (hb : b ∈ A.grading q) :
    rev A (a * b) = ((p * q).negOnePow : ℤ) • (rev A b * rev A a) := by
  have h := (opposite R A).map_mul_of_mem q p (rev A b) (rev A a)
    ((rev_mem A q b).mpr hb) ((rev_mem A p a).mpr ha)
  change (rev A).symm (rev A b * rev A a) =
    ((q * p).negOnePow : ℤ) • ((rev A).symm (rev A a) * (rev A).symm (rev A b)) at h
  rw [(rev A).symm_apply_apply, (rev A).symm_apply_apply, mul_comm q p] at h
  have h2 := congrArg (fun z ↦ ((p * q).negOnePow : ℤ) • rev A z) h
  rw [(rev A).apply_symm_apply, map_zsmul, smul_smul, twistBim_negOnePow_sq, one_zsmul] at h2
  exact h2.symm

lemma shuffleLeftHom_comp_inclL {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (a : (p1LocV R true).A) (j l : SuccIdx) :
    TwistEnd.val (shuffleLeftData D₂ isPin₂ hpf₂)
        ((shuffleLeftHom D₂ isPin₂ hpf₂).toAlgebraHom
          ((@shuffleInclL2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
            (p1DrinV_pinFree R) hpf₂).toAlgebraHom a)) j l =
      (@shuffleInclL2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
        (p1DrinU_pinFree R) hpf₂).toAlgebraHom
        (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom a) j l) := by
  have h : (shuffleLeftHom D₂ isPin₂ hpf₂).comp
      (@shuffleInclL2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
        (p1DrinV_pinFree R) hpf₂) =
      (TwistEnd.pushHom (@shuffleInclL2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
        (p1DrinU_pinFree R) hpf₂) (p1SuccDataU R true)).comp (p1SuccHom R true) := by
    dsimp only [shuffleLeftHom]
    exact @shuffleLiftPair2_comp_inclL2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
      (p1DrinV_pinFree R) hpf₂ (TwistEnd.dga (shuffleLeftData D₂ isPin₂ hpf₂)) _ _ _
  exact congrArg (fun g : (p1LocV R true).Hom (TwistEnd.dga (shuffleLeftData D₂ isPin₂ hpf₂)) ↦
    TwistEnd.val (shuffleLeftData D₂ isPin₂ hpf₂) (g.toAlgebraHom a) j l) h

lemma shuffleLeftHom_comp_inclR {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    {m : ℤ} {b : D₂.algebra.A} (hb : b ∈ D₂.algebra.grading m) (j l : SuccIdx) :
    TwistEnd.val (shuffleLeftData D₂ isPin₂ hpf₂)
        ((shuffleLeftHom D₂ isPin₂ hpf₂).toAlgebraHom
          ((@shuffleInclR2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
            (p1DrinV_pinFree R) hpf₂).toAlgebraHom b)) j l =
      if j = l then ((j.deg * m).negOnePow : ℤ) •
        ((shuffleLeftData D₂ isPin₂ hpf₂).f j *
          (@shuffleInclR2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
            (p1DrinU_pinFree R) hpf₂).toAlgebraHom b) else 0 := by
  have h1 : ∀ (f₁ : (p1LocV R true).Hom (TwistEnd.dga (shuffleLeftData D₂ isPin₂ hpf₂)))
      (f₂ : D₂.algebra.Hom (TwistEnd.dga (shuffleLeftData D₂ isPin₂ hpf₂))) hc,
      (@shuffleLiftPair2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
        (p1DrinV_pinFree R) hpf₂ (TwistEnd.dga (shuffleLeftData D₂ isPin₂ hpf₂)) f₁ f₂ hc).toAlgebraHom
        ((@shuffleInclR2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
          (p1DrinV_pinFree R) hpf₂).toAlgebraHom b) = f₂.toAlgebraHom b := fun f₁ f₂ hc ↦
    congrArg (fun g : D₂.algebra.Hom (TwistEnd.dga (shuffleLeftData D₂ isPin₂ hpf₂)) ↦ g.toAlgebraHom b)
      (@shuffleLiftPair2_comp_inclR2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
        (p1DrinV_pinFree R) hpf₂ (TwistEnd.dga (shuffleLeftData D₂ isPin₂ hpf₂)) f₁ f₂ hc)
  dsimp only [shuffleLeftHom]
  rw [h1]
  exact twistEndDiagHom_val (shuffleLeftData D₂ isPin₂ hpf₂)
    (@shuffleInclR2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂) _ _ hb j l

/-- The structure map of the left-coordinate successor bimodule is a quasi-isomorphism. -/
abbrev ShuffleLeftHomQI {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e)) : Prop :=
  QuasiIso ((forgetToCochainComplex _).map (dgaHomToModHom (shuffleLeftHom D₂ isPin₂ hpf₂)))

/-- `shuffleLeftCutHom` is a quasi-isomorphism when `D₂` is weighted, the one-coordinate successor
bimodule is a derived Morita bimodule and the structure map `shuffleLeftHom D₂` is a
quasi-isomorphism. -/
lemma shuffleLeftCutHom_isQI {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    {wt₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → ℕ} (hw₂ : IsWeighted R wt₂ D₂)
    (v₁ v₂ : Fin 8) (eU1 : (p1LocU R true).A) (he10 he1i he1d)
    (eU2 he20 he2i he2d he2_eq)
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (hqL : ShuffleLeftHomQI D₂ isPin₂ hpf₂) :
    QuasiIso ((forgetToCochainComplex _).map
      (shuffleLeftCutHom D₂ isPin₂ hpf₂ v₁ v₂ eU1 he10 he1i he1d eU2 he20 he2i he2d he2_eq)) := by
  let ιV := @shuffleInclL2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
    (p1DrinV_pinFree R) hpf₂
  let ιVR := @shuffleInclR2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
    (p1DrinV_pinFree R) hpf₂
  let ιU := @shuffleInclL2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
    (p1DrinU_pinFree R) hpf₂
  let ιUR := @shuffleInclR2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
    (p1DrinU_pinFree R) hpf₂
  let Y := leftIdemCut (p1SuccBim R true) eU1 he10 he1i he1d
  let Φ := shuffleLeftCutFlippedHom D₂ isPin₂ hpf₂ v₁ v₂ eU1 he10 he1i he1d eU2 he20 he2i he2d he2_eq
  have hd₂ : D₂.algebra.d (vertexIdempotent R v₂) = 0 :=
    (dKeep_eq_d_of_isPinFree D₂ isPin₂ (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂)).symm.trans
      (dKeep_vertexIdempotent (R := R) D₂ isPin₂ v₂)
  have hVcomm : ∀ a : (p1LocV R true).A, ιV.toAlgebraHom a * ιVR.toAlgebraHom (vertexIdempotent R v₂) =
      ιVR.toAlgebraHom (vertexIdempotent R v₂) * ιV.toAlgebraHom a := fun a ↦ by
    induction a using DirectSum.Decomposition.inductionOn (p1LocV R true).grading with
    | zero => rw [map_zero, zero_mul, mul_zero]
    | add u v hu hv => rw [map_add, add_mul, mul_add, hu, hv]
    | @homogeneous m a =>
      have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
        (p1DrinV_pinFree R) hpf₂ _ _ _ _ a.2 (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂)
        (Or.inr (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂))
      rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h.symm
  have hUcomm : ∀ a : (p1LocU R true).A, ιU.toAlgebraHom a * ιUR.toAlgebraHom (vertexIdempotent R v₂) =
      ιUR.toAlgebraHom (vertexIdempotent R v₂) * ιU.toAlgebraHom a := fun a ↦ by
    induction a using DirectSum.Decomposition.inductionOn (p1LocU R true).grading with
    | zero => rw [map_zero, zero_mul, mul_zero]
    | add u v hu hv => rw [map_add, add_mul, mul_add, hu, hv]
    | @homogeneous m a =>
      have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
        (p1DrinU_pinFree R) hpf₂ _ _ _ _ a.2 (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂)
        (Or.inr (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂))
      rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h.symm
  let Xbim := rightCutRegBim ιV (ιVR.toAlgebraHom (vertexIdempotent R v₂))
    (ιVR.map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂))
    (by rw [← map_mul, vertexIdempotent_mul_self]) (by rw [← ιVR.map_d, hd₂, map_zero]) hVcomm
  obtain ⟨_, hwV⟩ := p1Drin_exists_weighted (R := R) true (p1TestsV R true)
  have hΦ_qi : GrCpx.IsQI Φ :=
    cutEval_isQI (p1SuccDataU R true) (p1SuccHom R true) ιV ιU (shuffleLeftHom D₂ isPin₂ hpf₂)
      (shuffleLeftHom_comp_inclL D₂ isPin₂ hpf₂) SuccIdx.wt (p1SuccDataU_wt R true)
      hEquiv1.1 hEquiv1.2
      (@shuffleInclL2_leftOrthogonal R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
        (p1DrinV_pinFree R) hpf₂ _ _ hwV hw₂) hqL
      eU1 he10 he1i he1d (ιVR.toAlgebraHom (vertexIdempotent R v₂)) _ _ _ hVcomm
      eU2 he20 he2i he2d (ιUR.toAlgebraHom (vertexIdempotent R v₂)) he2_eq hUcomm
      (fun j i ↦ by
        have h := shuffleLeftHom_comp_inclR D₂ isPin₂ hpf₂
          (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂) j i
        simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
        refine h.trans ?_
        by_cases hji : j = i
        · subst hji; rw [if_pos rfl, if_pos rfl]; rfl
        · rw [if_neg hji, if_neg hji])
      Φ (shuffleLeftCutFlippedHom_pure D₂ isPin₂ hpf₂ v₁ v₂ eU1 he10 he1i he1d eU2 he20 he2i he2d he2_eq)
  let eUF := oppBim_tensorUnflipIso Xbim Y
  exact GrCpx.quasiIso_of_dgmQuasiIso _ ((GrCpx.isQI_of_dgmHom _).mp
    (GrCpx.isQI_of_comp_left (f := dgmHomToGrCpx eUF.inv) hΦ_qi (GrCpx.isQI_of_iso (dgmIsoToGrCpx eUF.symm))))

/-- Helper: `rev A e` is idempotent whenever `e` is a degree-0 idempotent. -/
lemma rev_idem_deg0 {A : DifferentialGradedAlgebra.{0, 0} R} (e : A.A)
    (he0 : e ∈ A.grading 0) (hei : e * e = e) : rev A e * rev A e = rev A e := by
  have h := rev_mul_mem A 0 0 e e he0 he0
  rw [hei, mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
  exact h.symm

/-- Degree-0, idempotence, and closedness of a product `eL * eR` of commuting degree-0 cocycle idempotents. -/
lemma prod_idem_props {A : DifferentialGradedAlgebra.{0, 0} R} (eL eR : A.A)
    (hL0 : eL ∈ A.grading 0) (hLi : eL * eL = eL) (hLd : A.d eL = 0)
    (hR0 : eR ∈ A.grading 0) (hRi : eR * eR = eR) (hRd : A.d eR = 0)
    (hc : eR * eL = eL * eR) :
    eL * eR ∈ A.grading 0 ∧ (eL * eR) * (eL * eR) = eL * eR ∧ A.d (eL * eR) = 0 :=
  ⟨by simpa [add_zero] using SetLike.mul_mem_graded hL0 hR0,
   by calc (eL * eR) * (eL * eR) = eL * (eR * eL) * eR := by simp only [mul_assoc]
        _ = eL * (eL * eR) * eR := by rw [hc]
        _ = (eL * eL) * (eR * eR) := by simp only [mul_assoc]
        _ = eL * eR := by rw [hLi, hRi],
   by rw [A.leibniz 0 0 _ _ hL0 hR0, hLd, hRd, zero_mul, mul_zero, smul_zero, add_zero]⟩

lemma p1Ue_props (v : Fin 8) :
    let e : (p1LocU R true).A := @vertexIdempotent R (Fin 8) _ (p1QU R) v
    e ∈ (p1LocU R true).grading 0 ∧ e * e = e ∧ (p1LocU R true).d e = 0 :=
  ⟨@vertexIdempotent_mem_gradeBy_zero R _ (Fin 8) (p1QU R) ℤ _ (p1UDeg R) v,
   @vertexIdempotent_mul_self R (Fin 8) _ (p1QU R) v,
   (@dKeep_eq_d_of_isPinFree R _ 8 (p1QU R) (p1DrinUData R) (p1DrinUIsPin R) _
     (HasPinCount.vertexIdempotent (R := R) (Q := p1QU R) (p1DrinUIsPin R) v)).symm.trans
       (@dKeep_vertexIdempotent R _ 8 (p1QU R) (p1DrinUData R) (p1DrinUIsPin R) v)⟩

lemma rev_mul_right_deg0 {B : DifferentialGradedAlgebra.{0, 0} R} (x e : B.A)
    (he0 : e ∈ B.grading 0) : rev B (x * e) = rev B e * rev B x := by
  letI : DirectSum.Decomposition B.grading := B.gradedAlg.toDecomposition
  induction x using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp [zero_mul, map_zero, mul_zero]
  | add a b ha hb => simp only [add_mul, map_add, mul_add, ha, hb]
  | @homogeneous q a =>
    have h := rev_mul_mem B q 0 a.1 e a.2 he0
    simpa [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] using h

/-- Helper: `leftIdemCut` on `rightCutRegBim ι eR` by `e` is isomorphic to `idemProj Bᵒᵖ (rev B (ι e * eR))`. -/
private lemma leftIdemCut_rightCutRegBim_iso {A B : DifferentialGradedAlgebra.{0, 0} R} (ι : A.Hom B)
    (eR : B.A) (hR0 : eR ∈ B.grading 0) (hRi : eR * eR = eR) (hRd : B.d eR = 0)
    (hcomm : ∀ a : A.A, ι.toAlgebraHom a * eR = eR * ι.toAlgebraHom a)
    (e : A.A) (he0 : e ∈ A.grading 0) (hei : e * e = e) (hed : A.d e = 0) :
    let eL : B.A := ι.toAlgebraHom e
    let hp := prod_idem_props eL eR (ι.map_grading 0 _ he0)
      ((map_mul _ _ _).symm.trans (congrArg _ hei))
      ((ι.map_d _).symm.trans ((congrArg _ hed).trans (map_zero _)))
      hR0 hRi hRd (hcomm e).symm
    Nonempty (leftIdemCut (rightCutRegBim ι eR hR0 hRi hRd hcomm) e he0 hei hed ≅
      idemProj (oppAlgebra B) (rev B (eL * eR)) ((rev_mem B 0 _).mpr hp.1)
        (rev_idem_deg0 _ hp.1 hp.2.1) (by rw [← rev_d B, hp.2.2, map_zero])) := by
  intro eL hp
  let M := rightCutRegBim ι eR hR0 hRi hRd hcomm
  let eLR := eL * eR
  have hre_0 : rev B eLR ∈ (oppAlgebra B).grading 0 := (rev_mem B 0 _).mpr hp.1
  let I := idemProj (oppAlgebra B) (rev B eLR) hre_0 (rev_idem_deg0 _ hp.1 hp.2.1)
    (by rw [← rev_d B, hp.2.2, map_zero])
  have hrev_smul : ∀ (s : (leftIdemCut M e he0 hei hed).M) (b : (oppAlgebra B).A),
      rev B (op b • s).1.1 = rev B s.1.1 * b := fun s b ↦ by
    induction b using DirectSum.Decomposition.inductionOn (oppAlgebra B).grading with
    | zero => simp [MulOpposite.op_zero, zero_smul, map_zero, mul_zero]
    | add b₁ b₂ h₁ h₂ =>
        rw [MulOpposite.op_add, add_smul, show (op b₁ • s + op b₂ • s).1.1 = (op b₁ • s).1.1 + (op b₂ • s).1.1 from rfl,
          map_add, mul_add, h₁, h₂]
    | @homogeneous p b =>
      induction s using DirectSum.Decomposition.inductionOn (leftIdemCut M e he0 hei hed).grading with
      | zero => simp [smul_zero, map_zero, zero_mul]
      | add s₁ s₂ h₁ h₂ =>
        rw [smul_add, show (op b.1 • s₁ + op b.1 • s₂).1.1 = (op b.1 • s₁).1.1 + (op b.1 • s₂).1.1 from rfl,
          show (s₁ + s₂).1.1 = s₁.1.1 + s₂.1.1 from rfl, map_add, map_add, add_mul, h₁, h₂]
      | @homogeneous q s =>
        have hb' : (rev B).symm b.1 ∈ B.grading p := ((opposite R B).mem_grading_iff p b.1).1 b.2
        have hact : (op b.1 • s.1).1 =
            ((p * q).negOnePow : ℤ) • leftActionTotal B A M.rightModule M.leftAction.val ((rev B).symm b.1) s.1.1 := by
          have h := tensorActionApply_includeLeft B A M b ⟨s.1.1, s.2⟩
          change tensorActionApply B A M
            (GradedTensorProduct.includeLeft (oppAlgebra B).grading A.grading b.1) s.1.1 = _
          rw [h, Units.smul_def]; rfl
        have hla : (leftActionTotal B A M.rightModule M.leftAction.val ((rev B).symm b.1) s.1.1).1 =
            (rev B).symm b.1 * s.1.1.1 := by
          have h1 := (LinearMap.congr_fun (leftActionTotal_apply B A M.rightModule M.leftAction.val p ⟨_, hb'⟩) s.1.1).trans
            (totalizeCochain_apply_of_eq A M.rightModule p q (q + p) rfl (M.leftAction.val.action p ⟨_, hb'⟩) ⟨s.1.1, s.2⟩)
          exact congrArg Subtype.val h1
        rw [congrArg Subtype.val hact, show (((p * q).negOnePow : ℤ) • _ : M.rightModule.M).1 =
            ((p * q).negOnePow : ℤ) • _ from rfl, hla, map_zsmul, rev_mul_mem B p q ((rev B).symm b.1) s.1.1.1 hb' s.2,
          LinearEquiv.apply_symm_apply, smul_smul, twistBim_negOnePow_sq, one_zsmul]
  let hom : leftIdemCut M e he0 hei hed ⟶ I :=
    { toFun :=
        { toFun := fun s ↦ ⟨fun _ ↦ rev B s.1.1, fun _ ↦ by
            have hs_both : s.1.1 * eLR = s.1.1 := by
              change s.1.1 * (eL * eR) = s.1.1
              rw [← mul_assoc, show s.1.1 * eL = s.1.1 from congrArg Subtype.val s.2, s.1.2]
            rw [← rev_mul_right_deg0 s.1.1 eLR hp.1, hs_both]⟩
          map_add' := fun a b ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _)
          map_smul' := fun r a ↦ Subtype.ext (funext fun _ ↦ map_smul _ _ _) }
      map_smul := fun s b ↦ Subtype.ext (funext fun _ ↦ hrev_smul s b)
      map_grading := fun m s hs _ ↦ (rev_mem B m s.1.1).mpr hs
      map_d := LinearMap.ext fun s ↦ Subtype.ext (funext fun _ ↦ rev_d B s.1.1) }
  let invLin : I.M →ₗ[R] (leftIdemCut M e he0 hei hed).M :=
    { toFun := fun x ↦
        have hx_both : (rev B).symm (x.1 PUnit.unit) * eLR = (rev B).symm (x.1 PUnit.unit) := by
          apply (rev B).injective
          rw [rev_mul_right_deg0 _ _ hp.1, LinearEquiv.apply_symm_apply]
          exact x.2 PUnit.unit
        ⟨⟨(rev B).symm (x.1 PUnit.unit), by
            change (rev B).symm (x.1 PUnit.unit) * eR = (rev B).symm (x.1 PUnit.unit)
            conv_lhs => rw [← hx_both, mul_assoc, show eLR * eR = eLR from by dsimp only [eLR]; rw [mul_assoc, hRi]]
            exact hx_both⟩,
         Subtype.ext (by
            change (rev B).symm (x.1 PUnit.unit) * eL = (rev B).symm (x.1 PUnit.unit)
            conv_lhs => rw [← hx_both, mul_assoc, show eLR * eL = eLR from by
              dsimp only [eLR]; rw [mul_assoc, (hcomm e).symm, ← mul_assoc,
                show eL * eL = eL from (map_mul _ _ _).symm.trans (congrArg _ hei)]]
            exact hx_both)⟩
      map_add' := fun a b ↦ Subtype.ext (Subtype.ext (map_add (rev B).symm _ _))
      map_smul' := fun r a ↦ Subtype.ext (Subtype.ext (map_smul (rev B).symm _ _)) }
  exact ⟨dgmIsoOfInv hom invLin
    (fun s ↦ Subtype.ext (Subtype.ext ((rev B).symm_apply_apply s.1.1)))
    (fun x ↦ Subtype.ext (funext fun u ↦ by cases u; exact (rev B).apply_symm_apply (x.1 PUnit.unit)))
    (fun m x hx ↦ ((opposite R B).mem_grading_iff m _).1 (hx PUnit.unit))⟩

/-- Step 1 of `psSucc_leftIdemCut_inHull_of_p1`: `leftIdemCut (shuffleLeftBim D₂) (e_{v₁} ⊗ e_{v₂})`
lies in the vertex-cell hull generated by `{e_a ⊗ e_{v₂} | a : Fin 8}`. -/
lemma shuffleLeftCut_inHull {Q₂ : Quiver.{0} (Fin 8)} (D₂ : QuiverDGData R (n := 8))
    (isPin₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin 8} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    {wt₂ : ∀ {i j : Fin 8}, Q₂.Hom i j → ℕ} (hw₂ : IsWeighted R wt₂ D₂)
    (v₁ v₂ : Fin 8)
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (hqL : ShuffleLeftHomQI D₂ isPin₂ hpf₂)
    (hY : InVertexCellHull
      (fun a : Fin 8 ↦ rev (p1LocV R true) (p1Ve R a))
      (fun a ↦ (rev_mem (p1LocV R true) 0 _).mpr (p1Ve_mem R a))
      (fun a ↦ rev_idem_deg0 _ (p1Ve_mem R a) (p1Ve_idem R a))
      (fun a ↦ by rw [← rev_d (p1LocV R true), p1Ve_d_V a, map_zero])
      ((toDerivedCategory' (oppAlgebra (p1LocV R true))).obj
        (leftIdemCut (p1SuccBim R true) (@vertexIdempotent R (Fin 8) _ (p1QU R) v₁)
          (p1Ue_props v₁).1 (p1Ue_props v₁).2.1 (p1Ue_props v₁).2.2))) :
    let S_V := @shuffleDGA2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
      (p1DrinV_pinFree R) hpf₂
    let S_U := @shuffleDGA2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂
    let ιV := @shuffleInclL2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
      (p1DrinV_pinFree R) hpf₂
    let ιVR := @shuffleInclR2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
      (p1DrinV_pinFree R) hpf₂
    let ιU := @shuffleInclL2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂
    let ιUR := @shuffleInclR2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
      (p1DrinU_pinFree R) hpf₂
    let heR_V := And.intro (ιVR.map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂))
      (And.intro ((map_mul _ _ _).symm.trans (congrArg _ (vertexIdempotent_mul_self v₂)))
      ((ιVR.map_d _).symm.trans ((congrArg _ ((dKeep_eq_d_of_isPinFree D₂ isPin₂
        (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂)).symm.trans
        (dKeep_vertexIdempotent (R := R) D₂ isPin₂ v₂))).trans (map_zero _))))
    let hpV (a : Fin 8) := prod_idem_props (ιV.toAlgebraHom (p1Ve R a)) (ιVR.toAlgebraHom (vertexIdempotent R v₂))
      (ιV.map_grading 0 _ (p1Ve_mem R a)) ((map_mul _ _ _).symm.trans (congrArg _ (p1Ve_idem R a)))
      ((ιV.map_d _).symm.trans ((congrArg _ (p1Ve_d_V a)).trans (map_zero _)))
      heR_V.1 heR_V.2.1 heR_V.2.2 (by
        have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
          (p1DrinV_pinFree R) hpf₂ 0 0 _ _ (p1Ve_mem R a) (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂)
          (Or.inr (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂))
        simpa using h)
    let hpU := prod_idem_props (ιU.toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1QU R) v₁))
      (ιUR.toAlgebraHom (vertexIdempotent R v₂))
      (ιU.map_grading 0 _ (p1Ue_props v₁).1) ((map_mul _ _ _).symm.trans (congrArg _ (p1Ue_props v₁).2.1))
      ((ιU.map_d _).symm.trans ((congrArg _ (p1Ue_props v₁).2.2).trans (map_zero _)))
      (ιUR.map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂))
      ((map_mul _ _ _).symm.trans (congrArg _ (vertexIdempotent_mul_self v₂)))
      ((ιUR.map_d _).symm.trans ((congrArg _ ((dKeep_eq_d_of_isPinFree D₂ isPin₂
        (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂)).symm.trans
        (dKeep_vertexIdempotent (R := R) D₂ isPin₂ v₂))).trans (map_zero _)))
      (by
        have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QU R) Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂
          (p1DrinU_pinFree R) hpf₂ 0 0 _ _ (p1Ue_props v₁).1 (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂)
          (Or.inr (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂))
        simpa using h)
    InVertexCellHull
      (fun a : Fin 8 ↦ rev S_V (ιV.toAlgebraHom (p1Ve R a) * ιVR.toAlgebraHom (vertexIdempotent R v₂)))
      (fun a ↦ (rev_mem S_V 0 _).mpr (hpV a).1)
      (fun a ↦ rev_idem_deg0 _ (hpV a).1 (hpV a).2.1)
      (fun a ↦ by rw [← rev_d S_V, (hpV a).2.2, map_zero])
      ((toDerivedCategory' (oppAlgebra S_V)).obj
        (leftIdemCut (shuffleLeftBim D₂ isPin₂ hpf₂)
          (ιU.toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1QU R) v₁) * ιUR.toAlgebraHom (vertexIdempotent R v₂))
          hpU.1 hpU.2.1 hpU.2.2)) := by
  intro S_V S_U ιV ιVR ιU ιUR heR_V hpV hpU
  let C := cutRegBim D₂ isPin₂ hpf₂ v₂
  have hC : ∀ {X X'}, ∀ f : X ⟶ X', QuasiIso ((forgetToCochainComplex _).map f) →
      QuasiIso ((forgetToCochainComplex _).map ((tensorCompFunctor C).map f)) :=
    fun f hf ↦ cutRegBim_tensorPreservesQI D₂ isPin₂ hpf₂ hw₂ v₂ f hf
  have h1 := InVertexCellHull.map_triangulated (derivedTensorFunctor C) (fun a ↦ by
    obtain ⟨eCut⟩ := leftIdemCut_rightCutRegBim_iso ιV (ιVR.toAlgebraHom (vertexIdempotent R v₂))
      heR_V.1 heR_V.2.1 heR_V.2.2 (fun x ↦ by
        induction x using DirectSum.Decomposition.inductionOn (p1LocV R true).grading with
        | zero => simp [map_zero, mul_zero, zero_mul]
        | add u v hu hv => simp only [map_add, mul_add, add_mul, hu, hv]
        | @homogeneous m x =>
          have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QV R) Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂
            (p1DrinV_pinFree R) hpf₂ m 0 x.1 (vertexIdempotent R v₂) x.2 (vertexIdempotent_mem_gradeBy_zero D₂.degree v₂)
            (Or.inr (HasPinCount.vertexIdempotent (R := R) isPin₂ v₂))
          simpa using h.symm)
      (p1Ve R a) (p1Ve_mem R a) (p1Ve_idem R a) (p1Ve_d_V a)
    exact InVertexCellHull.of_iso
      (((toDerivedCategory' _).mapIso (eCut.symm ≪≫ (oppBim_tensor_idemProj_iso
          (rightCutRegBim ιV (ιVR.toAlgebraHom (vertexIdempotent R v₂)) heR_V.1 heR_V.2.1 heR_V.2.2 _)
          (p1Ve R a) (p1Ve_mem R a) (p1Ve_idem R a) (p1Ve_d_V a)
          (rev_idem_deg0 _ (p1Ve_mem R a) (p1Ve_idem R a))).symm)) ≪≫
        (derivedTensorIsoOfPreservesQI C hC _).symm)
      (InVertexCellHull.gen a)) hY
  let f := shuffleLeftCutHom D₂ isPin₂ hpf₂ v₁ v₂ (@vertexIdempotent R (Fin 8) _ (p1QU R) v₁)
    (p1Ue_props v₁).1 (p1Ue_props v₁).2.1 (p1Ue_props v₁).2.2
    (ιU.toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1QU R) v₁) * ιUR.toAlgebraHom (vertexIdempotent R v₂))
    hpU.1 hpU.2.1 hpU.2.2 rfl
  haveI : IsIso ((toDerivedCategory' (oppAlgebra S_V)).map f) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr
      (shuffleLeftCutHom_isQI D₂ isPin₂ hpf₂ hw₂ v₁ v₂ _ _ _ _ _ _ _ _ rfl hEquiv1 hqL)
  exact InVertexCellHull.of_iso (derivedTensorIsoOfPreservesQI C hC _ ≪≫ asIso ((toDerivedCategory' _).map f)) h1

/-- Transport `InVertexCellHull` along a strict DGA isomorphism `f : A → B` with inverse `g : B → A`. -/
lemma dgaIso_inVertexCellHull {A B : DifferentialGradedAlgebra.{0, 0} R}
    (f : A.Hom B) (g : B.Hom A) (hgf : g.comp f = A.idHom) (hfg : f.comp g = B.idHom)
    {n m : ℕ} {eA : Fin n → A.A} {hA0 hAi hAd} {eB : Fin m → B.A} {hB0 hBi hBd}
    (hgen : ∀ i : Fin n, ∃ j : Fin m, f.toAlgebraHom (eA i) = eB j)
    {X : DifferentialGradedModule.{0, 0, 0} A} {Y : DifferentialGradedModule.{0, 0, 0} B}
    (hXY : Nonempty (restrictScalars f Y ≅ X))
    (hX : InVertexCellHull eA hA0 hAi hAd ((toDerivedCategory' A).obj X)) :
    InVertexCellHull eB hB0 hBi hBd ((toDerivedCategory' B).obj Y) := by
  have h1 := InVertexCellHull.map_triangulated (derivedRestriction g) (fun i ↦ by
    obtain ⟨j, hj⟩ := hgen i
    let eI : restrictScalars g (idemProj A (eA i) (hA0 i) (hAi i) (hAd i)) ≅
        idemProj B (eB j) (hB0 j) (hBi j) (hBd j) :=
      dgmIsoOfInv
        { toFun :=
            { toFun := fun x ↦ ⟨fun _ ↦ f.toAlgebraHom (x.1 PUnit.unit), fun _ ↦ by
                dsimp only; rw [← hj, ← map_mul, x.2 PUnit.unit]⟩
              map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _)
              map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_smul _ _ _) }
          map_smul := fun x b ↦ Subtype.ext (funext fun _ ↦ by
            change f.toAlgebraHom (x.1 PUnit.unit * g.toAlgebraHom b) = f.toAlgebraHom (x.1 PUnit.unit) * b
            rw [map_mul, show f.toAlgebraHom (g.toAlgebraHom b) = b from
              congrArg (fun h : B.Hom B ↦ h.toAlgebraHom b) hfg])
          map_grading := fun d x hx _ ↦ f.map_grading _ _ (hx PUnit.unit)
          map_d := LinearMap.ext fun x ↦ Subtype.ext (funext fun _ ↦ f.map_d (x.1 PUnit.unit)) }
        { toFun := fun y ↦ ⟨fun _ ↦ g.toAlgebraHom (y.1 PUnit.unit), fun _ ↦ by
            dsimp only
            have hge : eA i = g.toAlgebraHom (eB j) := by
              rw [← hj]; exact (congrArg (fun h : A.Hom A ↦ h.toAlgebraHom (eA i)) hgf).symm
            rw [hge, ← map_mul, y.2 PUnit.unit]⟩
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_smul _ _ _) }
        (fun x ↦ Subtype.ext (funext fun u ↦ by
          cases u; exact congrArg (fun h : A.Hom A ↦ h.toAlgebraHom (x.1 PUnit.unit)) hgf))
        (fun y ↦ Subtype.ext (funext fun u ↦ by
          cases u; exact congrArg (fun h : B.Hom B ↦ h.toAlgebraHom (y.1 PUnit.unit)) hfg))
        (fun d y hy _ ↦ g.map_grading _ _ (hy PUnit.unit))
    exact InVertexCellHull.of_iso (((toDerivedCategory' B).mapIso eI).symm ≪≫
      (derivedRestrictionObjIso g _).symm) (InVertexCellHull.gen j)) hX
  obtain ⟨eXY⟩ := hXY
  have eY : restrictScalars g (restrictScalars f Y) ≅ Y :=
    dgmIsoOfInv
      { toFun := { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        map_smul := fun y b ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, id_eq]
          have hfg_b : f.toAlgebraHom (g.toAlgebraHom b) = b :=
            congrArg (fun h : B.Hom B ↦ h.toAlgebraHom b) hfg
          exact congrArg (fun x : B.A ↦ Y.rmodule.smul (op x) y) hfg_b
        map_grading := fun _ _ h ↦ h
        map_d := rfl }
      { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ h ↦ h)
  exact InVertexCellHull.of_iso (derivedRestrictionObjIso g _ ≪≫
    (toDerivedCategory' B).mapIso (((restrictScalarsFunctor g).mapIso eXY).symm ≪≫ eY)) h1

/-- Right-coordinate successor `TwistCol.Data` over `S_VU = shuffleDGA2 V₁ U₁`. -/
def shuffleRightData : TwistCol.Data
    (@shuffleDGA2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
      (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R)) SuccIdx :=
  TwistCol.push
    (@shuffleInclR2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
      (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R))
    (p1SuccDataU R true)

lemma shuffleRightData_push_eq :
    TwistCol.push
      (@shuffleSwap2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
        (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R))
      (@shuffleLeftData R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)) =
      shuffleRightData (R := R) :=
  congrArg (fun g ↦ TwistCol.push g (p1SuccDataU R true))
    (@shuffleSwap2_comp_inclL2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
      (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R))

/-- Right-coordinate successor DG algebra hom `S_VV → TwistEnd.dga shuffleRightData`, defined via `shuffleSwap2`. -/
def shuffleRightHom :
    (@shuffleDGA2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
      (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)).Hom
      (TwistEnd.dga (shuffleRightData (R := R))) :=
  let swVU := @shuffleSwap2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
    (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)
  let swVV := @shuffleSwap2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)
  let f0 := (TwistEnd.pushHom swVU (@shuffleLeftData R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R))).comp
    ((@shuffleLeftHom R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)).comp swVV)
  (shuffleRightData_push_eq (R := R)) ▸ f0

lemma shuffleRightHom_val
    (x : (@shuffleDGA2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
      (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)).A)
    (j l : SuccIdx) :
    TwistEnd.val (shuffleRightData (R := R)) ((shuffleRightHom (R := R)).toAlgebraHom x) j l =
      (@shuffleSwap2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
        (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom
        (TwistEnd.val (@shuffleLeftData R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R))
          ((@shuffleLeftHom R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)).toAlgebraHom
            ((@shuffleSwap2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
              (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom x)) j l) := by
  have heq_rec : ∀ {A S : DifferentialGradedAlgebra.{0, 0} R} {T₁ T₂ : TwistCol.Data S SuccIdx}
      (h : T₁ = T₂) (f : A.Hom (TwistEnd.dga T₁)) (x : A.A),
      TwistEnd.val T₂ ((h ▸ f : A.Hom (TwistEnd.dga T₂)).toAlgebraHom x) j l = TwistEnd.val T₁ (f.toAlgebraHom x) j l := by
    rintro A S T _ rfl f x; rfl
  dsimp only [shuffleRightHom]
  exact heq_rec (shuffleRightData_push_eq (R := R)) _ x

abbrev shuffleRightBim := TwistEnd.bimodule (shuffleRightData (R := R)) (shuffleRightHom (R := R))

lemma oppHom_comp {A B C : DifferentialGradedAlgebra.{0, 0} R} (g : B.Hom C) (f : A.Hom B) :
    oppHom (g.comp f) = (oppHom g).comp (oppHom f) := by
  apply dgaHom_ext; apply AlgHom.ext; intro x
  change rev C (g.toAlgebraHom (f.toAlgebraHom ((rev A).symm x))) =
    rev C (g.toAlgebraHom ((rev B).symm (rev B (f.toAlgebraHom ((rev A).symm x)))))
  rw [(rev B).symm_apply_apply]

lemma oppHom_id (A : DifferentialGradedAlgebra.{0, 0} R) :
    oppHom A.idHom = (oppAlgebra A).idHom := by
  apply dgaHom_ext; apply AlgHom.ext; intro x
  exact (rev A).apply_symm_apply x

lemma shuffleRightHom_comp_inclL :
    (shuffleRightHom (R := R)).comp
      (@shuffleInclL2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
        (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)) =
      twistEndDiagHom (shuffleRightData (R := R))
        (@shuffleInclL2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
          (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R))
        (fun a j ↦ by
          dsimp only [shuffleRightData, TwistCol.push]
          induction a using DirectSum.Decomposition.inductionOn (p1LocV R true).grading with
          | zero => simp [map_zero, mul_zero, zero_mul]
          | add u v hu hv => simp only [map_add, add_mul, mul_add, hu, hv]
          | @homogeneous m a =>
            have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
              (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R) _ _ _ _
              a.2 ((p1SuccDataU R true).f_mem j) (Or.inr ((p1SuccDataU_pinFree R).1 j))
            rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h)
        (fun m a ha j i ↦ by
          dsimp only [shuffleRightData, TwistCol.push]
          have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
            (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R) _ _ _ _
            ha ((p1SuccDataU R true).δ_mem j i) (Or.inr ((p1SuccDataU_pinFree R).2 j i))
          rw [mul_comm] at h; exact h) := by
  have hswL := @shuffleSwap2_comp_inclL2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)
  have hswR := @shuffleSwap2_comp_inclR2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
    (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)
  apply dgaHom_ext; apply AlgHom.ext; intro a
  refine TwistEnd.ext (shuffleRightData (R := R)) fun j l ↦ ?_
  have hdata_eq : TwistCol.push
      (@shuffleSwap2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
        (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R))
      (@shuffleLeftData R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)) =
      shuffleRightData (R := R) := by
    exact congrArg (fun g ↦ TwistCol.push g (p1SuccDataU R true))
      (@shuffleSwap2_comp_inclL2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
        (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R))
  have heq_rec : ∀ {A S : DifferentialGradedAlgebra.{0, 0} R} {T₁ T₂ : TwistCol.Data S SuccIdx}
      (h : T₁ = T₂) (f : A.Hom (TwistEnd.dga T₁)) (x : A.A),
      TwistEnd.val T₂ ((h ▸ f : A.Hom (TwistEnd.dga T₂)).toAlgebraHom x) j l = TwistEnd.val T₁ (f.toAlgebraHom x) j l := by
    rintro A S T _ rfl f x; rfl
  -- Direct check on `shuffleLeftHom` composed with `inclR2`!
  induction a using DirectSum.Decomposition.inductionOn (p1LocV R true).grading with
  | zero => simp [map_zero, TwistEnd.val]
  | add u v hu hv =>
    change TwistEnd.val (shuffleRightData (R := R)) _ j l = TwistEnd.val (shuffleRightData (R := R)) _ j l
    rw [map_add, map_add, TwistEnd.val_add, TwistEnd.val_add, hu, hv]
  | @homogeneous m a =>
    change TwistEnd.val (shuffleRightData (R := R)) ((shuffleRightHom (R := R)).toAlgebraHom _) j l =
      TwistEnd.val (shuffleRightData (R := R)) ((twistEndDiagHom _ _ _ _).toAlgebraHom a.1) j l
    rw [twistEndDiagHom_val _ _ _ _ a.2, shuffleRightHom_val]
    have hsw_a : (@shuffleSwap2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
        (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom
        ((@shuffleInclL2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
          (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom a.1) =
        (@shuffleInclR2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
          (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom a.1 :=
      congrArg (fun g : (p1LocV R true).Hom _ ↦ g.toAlgebraHom a.1) hswL
    change (@shuffleSwap2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
        (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom
        (TwistEnd.val _ ((@shuffleLeftHom R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)).toAlgebraHom
          ((@shuffleSwap2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
            (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom
            ((@shuffleInclL2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
              (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom a.1))) j l) = _
    rw [hsw_a, @shuffleLeftHom_comp_inclR R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R) m a.1 a.2 j l]
    split_ifs with hjl
    · subst hjl
      rw [map_zsmul, map_mul]
      have h1 := congrArg (fun g : (p1LocV R true).Hom _ ↦ g.toAlgebraHom a.1) hswR
      have h2 := congrArg (fun g : (p1LocU R true).Hom _ ↦ g.toAlgebraHom ((p1SuccDataU R true).f j))
        (@shuffleSwap2_comp_inclL2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
          (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R))
      change _ • ((@shuffleSwap2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
          (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom
          ((@shuffleInclL2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
            (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom ((p1SuccDataU R true).f j)) *
        (@shuffleSwap2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
          (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom
          ((@shuffleInclR2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
            (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom a.1)) = _
      exact congrArg (((j.deg * m).negOnePow : ℤ) • ·) (congrArg₂ (· * ·) h2 h1)
    · simp [map_zero]

lemma shuffleRightHom_comp_inclR :
    (shuffleRightHom (R := R)).comp
      (@shuffleInclR2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
        (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)) =
      (TwistEnd.pushHom
        (@shuffleInclR2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
          (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R))
        (p1SuccDataU R true)).comp (p1SuccHom R true) := by
  apply dgaHom_ext; apply AlgHom.ext; intro a
  refine TwistEnd.ext (shuffleRightData (R := R)) fun j l ↦ ?_
  change TwistEnd.val (shuffleRightData (R := R)) ((shuffleRightHom (R := R)).toAlgebraHom _) j l = _
  rw [shuffleRightHom_val]
  have hsw_a : (@shuffleSwap2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
      (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom
      ((@shuffleInclR2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
        (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom a) =
      (@shuffleInclL2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
        (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom a :=
    congrArg (fun g : (p1LocV R true).Hom _ ↦ g.toAlgebraHom a)
      (@shuffleSwap2_comp_inclR2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
        (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R))
  change (@shuffleSwap2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
      (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom
      (TwistEnd.val _ ((@shuffleLeftHom R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)).toAlgebraHom
        ((@shuffleSwap2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
          (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom
          ((@shuffleInclR2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
            (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom a))) j l) = _
  rw [hsw_a, @shuffleLeftHom_comp_inclL R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R) a j l]
  exact congrArg (fun g : (p1LocU R true).Hom _ ↦ g.toAlgebraHom (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom a) j l))
    (@shuffleSwap2_comp_inclL2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
      (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R))

/-- Step 2 of `psSucc_leftIdemCut_inHull_of_p1`: `leftIdemCut shuffleRightBim (e_a ⊗ e_{v₂})`
lies in the vertex-cell hull of `S_VVᵒᵖ` generated by `{e_a ⊗ e_b | b : Fin 8}`. -/
lemma shuffleRightCut_inHull (a v₂ : Fin 8)
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (hqL : @ShuffleLeftHomQI R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R))
    (hY : InVertexCellHull
      (fun b : Fin 8 ↦ rev (p1LocV R true) (p1Ve R b))
      (fun b ↦ (rev_mem (p1LocV R true) 0 _).mpr (p1Ve_mem R b))
      (fun b ↦ rev_idem_deg0 _ (p1Ve_mem R b) (p1Ve_idem R b))
      (fun b ↦ by rw [← rev_d (p1LocV R true), p1Ve_d_V b, map_zero])
      ((toDerivedCategory' (oppAlgebra (p1LocV R true))).obj
        (leftIdemCut (p1SuccBim R true) (@vertexIdempotent R (Fin 8) _ (p1QU R) v₂)
          (p1Ue_props v₂).1 (p1Ue_props v₂).2.1 (p1Ue_props v₂).2.2))) :
    let S_VV := @shuffleDGA2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
      (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)
    let S_VU := @shuffleDGA2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
      (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R)
    let ιLVV := @shuffleInclL2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
      (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)
    let ιRVV := @shuffleInclR2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
      (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)
    let ιLVU := @shuffleInclL2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
      (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R)
    let ιRVU := @shuffleInclR2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
      (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R)
    let hpVV (b : Fin 8) := prod_idem_props (ιLVV.toAlgebraHom (p1Ve R a)) (ιRVV.toAlgebraHom (p1Ve R b))
      (ιLVV.map_grading 0 _ (p1Ve_mem R a)) ((map_mul _ _ _).symm.trans (congrArg _ (p1Ve_idem R a)))
      ((ιLVV.map_d _).symm.trans ((congrArg _ (p1Ve_d_V a)).trans (map_zero _)))
      (ιRVV.map_grading 0 _ (p1Ve_mem R b)) ((map_mul _ _ _).symm.trans (congrArg _ (p1Ve_idem R b)))
      ((ιRVV.map_d _).symm.trans ((congrArg _ (p1Ve_d_V b)).trans (map_zero _)))
      (by
        have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
          (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R) _ _ _ _
          (p1Ve_mem R a) (p1Ve_mem R b) (Or.inr (HasPinCount.vertexIdempotent (R := R) (Q := p1QV R) (p1DrinVIsPin R) b))
        simpa using h)
    let hpVU := prod_idem_props (ιLVU.toAlgebraHom (p1Ve R a)) (ιRVU.toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1QU R) v₂))
      (ιLVU.map_grading 0 _ (p1Ve_mem R a)) ((map_mul _ _ _).symm.trans (congrArg _ (p1Ve_idem R a)))
      ((ιLVU.map_d _).symm.trans ((congrArg _ (p1Ve_d_V a)).trans (map_zero _)))
      (ιRVU.map_grading 0 _ (p1Ue_props v₂).1) ((map_mul _ _ _).symm.trans (congrArg _ (p1Ue_props v₂).2.1))
      ((ιRVU.map_d _).symm.trans ((congrArg _ (p1Ue_props v₂).2.2).trans (map_zero _)))
      (by
        have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
          (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R) _ _ _ _
          (p1Ve_mem R a) (p1Ue_props v₂).1 (Or.inr (HasPinCount.vertexIdempotent (R := R) (Q := p1QU R) (p1DrinUIsPin R) v₂))
        simpa using h)
    InVertexCellHull
      (fun b : Fin 8 ↦ rev S_VV (ιLVV.toAlgebraHom (p1Ve R a) * ιRVV.toAlgebraHom (p1Ve R b)))
      (fun b ↦ (rev_mem S_VV 0 _).mpr (hpVV b).1)
      (fun b ↦ rev_idem_deg0 _ (hpVV b).1 (hpVV b).2.1)
      (fun b ↦ by rw [← rev_d S_VV, (hpVV b).2.2, map_zero])
      ((toDerivedCategory' (oppAlgebra S_VV)).obj
        (leftIdemCut (shuffleRightBim (R := R))
          (ιLVU.toAlgebraHom (p1Ve R a) * ιRVU.toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1QU R) v₂))
          hpVU.1 hpVU.2.1 hpVU.2.2)) := by
  intro S_VV S_VU ιLVV ιRVV ιLVU ιRVU hpVV hpVU
  obtain ⟨wtV, hwV⟩ := p1Drin_exists_weighted (R := R) true (p1TestsV R true)
  have hL := @shuffleLeftCut_inHull R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
    wtV hwV v₂ a hEquiv1 hqL hY
  let swVV := @shuffleSwap2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)
  let swUV := @shuffleSwap2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
    (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)
  let swVU := @shuffleSwap2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
    (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R)
  have hswVV_sq : (oppHom swVV).comp (oppHom swVV) = (oppAlgebra S_VV).idHom := by
    rw [← oppHom_comp, @shuffleSwap2_comp_swap2, oppHom_id]
  have hswUV_VU : ∀ x, swUV.toAlgebraHom (swVU.toAlgebraHom x) = x := fun x ↦
    congrArg (fun g ↦ g.toAlgebraHom x) (@shuffleSwap2_comp_swap2 R _ 8 8 (p1QV R) (p1QU R)
      (p1DrinVData R) (p1DrinUData R) (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R))
  have hswVU_UV : ∀ x, swVU.toAlgebraHom (swUV.toAlgebraHom x) = x := fun x ↦
    congrArg (fun g ↦ g.toAlgebraHom x) (@shuffleSwap2_comp_swap2 R _ 8 8 (p1QU R) (p1QV R)
      (p1DrinUData R) (p1DrinVData R) (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R))
  have hdata_eq : TwistCol.push swUV (@shuffleLeftData R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)) =
      shuffleRightData (R := R) :=
    congrArg (fun g ↦ TwistCol.push g (p1SuccDataU R true))
      (@shuffleSwap2_comp_inclL2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
        (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R))
  have hsw_f : ∀ j, swUV.toAlgebraHom ((@shuffleLeftData R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)).f j) =
      (shuffleRightData (R := R)).f j := fun j ↦
    congrArg (fun g ↦ g.toAlgebraHom ((p1SuccDataU R true).f j))
      (@shuffleSwap2_comp_inclL2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
        (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R))
  have hsw_δ : ∀ j i, swUV.toAlgebraHom ((@shuffleLeftData R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)).δ j i) =
      (shuffleRightData (R := R)).δ j i := fun j i ↦
    congrArg (fun g ↦ g.toAlgebraHom ((p1SuccDataU R true).δ j i))
      (@shuffleSwap2_comp_inclL2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
        (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R))
  have hsw_e : swUV.toAlgebraHom
      ((@shuffleInclL2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
          (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom
          (@vertexIdempotent R (Fin 8) _ (p1QU R) v₂) *
        (@shuffleInclR2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
          (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom (p1Ve R a)) =
      ιLVU.toAlgebraHom (p1Ve R a) * ιRVU.toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1QU R) v₂) := by
    have h1 : swUV.toAlgebraHom ((@shuffleInclL2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
          (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom
          (@vertexIdempotent R (Fin 8) _ (p1QU R) v₂)) =
        ιRVU.toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1QU R) v₂) :=
      congrArg (fun g ↦ g.toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1QU R) v₂))
        (@shuffleSwap2_comp_inclL2 R _ 8 8 (p1QU R) (p1QV R)
          (p1DrinUData R) (p1DrinVData R) (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R))
    have h2 : swUV.toAlgebraHom ((@shuffleInclR2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
          (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom (p1Ve R a)) =
        ιLVU.toAlgebraHom (p1Ve R a) :=
      congrArg (fun g ↦ g.toAlgebraHom (p1Ve R a))
        (@shuffleSwap2_comp_inclR2 R _ 8 8 (p1QU R) (p1QV R)
          (p1DrinUData R) (p1DrinVData R) (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R))
    rw [map_mul, h1, h2]
    have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QV R) (p1QU R) (p1DrinVData R) (p1DrinUData R)
      (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R) _ _ _ _
      (p1Ve_mem R a) (p1Ue_props v₂).1 (Or.inr (HasPinCount.vertexIdempotent (R := R) (Q := p1QU R) (p1DrinUIsPin R) v₂))
    simpa using h
  refine dgaIso_inVertexCellHull (oppHom swVV) (oppHom swVV) hswVV_sq hswVV_sq (fun b ↦ ⟨b, by
    change rev S_VV (swVV.toAlgebraHom ((rev S_VV).symm (rev S_VV _))) = _
    have h1 : swVV.toAlgebraHom (ιLVV.toAlgebraHom (p1Ve R b)) = ιRVV.toAlgebraHom (p1Ve R b) :=
      congrArg (fun g ↦ g.toAlgebraHom (p1Ve R b))
        (@shuffleSwap2_comp_inclL2 R _ 8 8 (p1QV R) (p1QV R)
          (p1DrinVData R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R))
    have h2 : swVV.toAlgebraHom (ιRVV.toAlgebraHom (p1Ve R a)) = ιLVV.toAlgebraHom (p1Ve R a) :=
      congrArg (fun g ↦ g.toAlgebraHom (p1Ve R a))
        (@shuffleSwap2_comp_inclR2 R _ 8 8 (p1QV R) (p1QV R)
          (p1DrinVData R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R))
    rw [(rev S_VV).symm_apply_apply, map_mul, h1, h2]
    have h := @shuffleInclL2_comm_R2 R _ 8 8 (p1QV R) (p1QV R) (p1DrinVData R) (p1DrinVData R)
      (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R) _ _ _ _
      (p1Ve_mem R a) (p1Ve_mem R b) (Or.inr (HasPinCount.vertexIdempotent (R := R) (Q := p1QV R) (p1DrinVIsPin R) b))
    exact congrArg (rev S_VV) (by simpa using h)⟩) ⟨?_⟩ hL
  refine dgmIsoOfInv
    { toFun :=
        { toFun := fun y ↦ ⟨⟨fun j ↦ swVU.toAlgebraHom (TwistCol.ent (shuffleRightData (R := R)) y.1 j), fun j ↦ by
            dsimp only; rw [← hswVU_UV ((@shuffleLeftData R _ (p1QV R) _ _ _).f j), hsw_f, ← map_mul, TwistCol.f_ent]⟩,
          TwistCol.ent_ext _ (funext fun j ↦ by
            change swVU.toAlgebraHom (TwistCol.ent (shuffleRightData (R := R)) y.1 j) *
              ((@shuffleInclL2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
                (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom
                (@vertexIdempotent R (Fin 8) _ (p1QU R) v₂) *
              (@shuffleInclR2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
                (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom (p1Ve R a)) = _
            rw [← hswVU_UV ((@shuffleInclL2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
                (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom
                (@vertexIdempotent R (Fin 8) _ (p1QU R) v₂) *
              (@shuffleInclR2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
                (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)).toAlgebraHom (p1Ve R a)),
              hsw_e, ← map_mul]
            exact congrArg swVU.toAlgebraHom (congrArg (fun w ↦ TwistCol.ent _ w j) y.2))⟩
          map_add' := fun _ _ ↦ Subtype.ext (TwistCol.ent_ext _ (funext fun j ↦ map_add _ _ _))
          map_smul' := fun r y ↦ Subtype.ext (TwistCol.ent_ext _ (funext fun j ↦ by
            change swVU.toAlgebraHom (r • TwistCol.ent (shuffleRightData (R := R)) y.1 j) =
              r • swVU.toAlgebraHom (TwistCol.ent (shuffleRightData (R := R)) y.1 j)
            exact map_smul swVU.toAlgebraHom r _)) }
      map_smul := fun y s ↦ by
        induction s using DirectSum.Decomposition.inductionOn (oppAlgebra S_VV).grading with
        | zero => simp [MulOpposite.op_zero, zero_smul, map_zero]
        | add s₁ s₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
        | @homogeneous p s =>
          let YR := leftIdemCut (shuffleRightBim (R := R)) (ιLVU.toAlgebraHom (p1Ve R a) *
              ιRVU.toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1QU R) v₂)) hpVU.1 hpVU.2.1 hpVU.2.2
          change _ = _
          induction y using DirectSum.Decomposition.inductionOn YR.grading with
          | zero => simp [smul_zero, map_zero]
          | add y₁ y₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
          | @homogeneous q y =>
            have hs' : (rev S_VV).symm s.1 ∈ S_VV.grading p := ((opposite R S_VV).mem_grading_iff p s.1).1 s.2
            have hactR : (op ((oppHom swVV).toAlgebraHom s.1) • y.1).1 =
                ((p * q).negOnePow : ℤ) • leftActionTotal S_VV S_VU (shuffleRightBim (R := R)).rightModule
                  (shuffleRightBim (R := R)).leftAction.val (swVV.toAlgebraHom ((rev S_VV).symm s.1)) y.1.1 := by
              have h := tensorActionApply_includeLeft S_VV S_VU (shuffleRightBim (R := R))
                ⟨(oppHom swVV).toAlgebraHom s.1, (oppHom swVV).map_grading p _ s.2⟩ ⟨y.1.1, y.2⟩
              change tensorActionApply S_VV S_VU (shuffleRightBim (R := R))
                (GradedTensorProduct.includeLeft (oppAlgebra S_VV).grading S_VU.grading ((oppHom swVV).toAlgebraHom s.1)) y.1.1 = _
              rw [h, Units.smul_def]
              congr 1
              exact congrArg (fun x ↦ leftActionTotal S_VV S_VU _ _ x y.1.1) ((rev S_VV).symm_apply_apply _)
            apply Subtype.ext; apply TwistCol.ent_ext; funext j
            have hvalR : ∀ a l, swVU.toAlgebraHom (TwistEnd.val (shuffleRightData (R := R))
                ((shuffleRightHom (R := R)).toAlgebraHom (swVV.toAlgebraHom a)) j l) =
                TwistEnd.val (@shuffleLeftData R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R))
                  ((@shuffleLeftHom R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)).toAlgebraHom a) j l := by
              intro a l
              dsimp only [shuffleRightHom]
              have heq_rec : ∀ {A S : DifferentialGradedAlgebra.{0, 0} R} {T₁ T₂ : TwistCol.Data S SuccIdx}
                  (h : T₁ = T₂) (f : A.Hom (TwistEnd.dga T₁)) (x : A.A),
                  TwistEnd.val T₂ ((h ▸ f : A.Hom (TwistEnd.dga T₂)).toAlgebraHom x) j l = TwistEnd.val T₁ (f.toAlgebraHom x) j l := by
                rintro A S T _ rfl f x; rfl
              rw [heq_rec hdata_eq _ _]
              change swVU.toAlgebraHom (swUV.toAlgebraHom (TwistEnd.val _
                ((@shuffleLeftHom R _ (p1QV R) _ _ _).toAlgebraHom (swVV.toAlgebraHom (swVV.toAlgebraHom a))) j l)) = _
              rw [hswVU_UV, show swVV.toAlgebraHom (swVV.toAlgebraHom a) = a from
                congrArg (fun g ↦ g.toAlgebraHom a) (@shuffleSwap2_comp_swap2 R _ 8 8 (p1QV R) (p1QV R)
                  (p1DrinVData R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R))]
            have hLA := (LinearMap.congr_fun (leftActionTotal_apply S_VV S_VU (shuffleRightBim (R := R)).rightModule
                (shuffleRightBim (R := R)).leftAction.val p
                ⟨swVV.toAlgebraHom ((rev S_VV).symm s.1), swVV.map_grading p _ hs'⟩) y.1.1).trans
              (totalizeCochain_apply_of_eq S_VU (shuffleRightBim (R := R)).rightModule p q (q + p) rfl _ ⟨y.1.1, y.2⟩)
            let yL : (@shuffleLeftBim R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)).rightModule.M :=
              ⟨fun l ↦ swVU.toAlgebraHom (TwistCol.ent (shuffleRightData (R := R)) y.1.1 l), fun l ↦ by
                dsimp only; rw [← hswVU_UV ((@shuffleLeftData R _ (p1QV R) _ _ _).f l), hsw_f, ← map_mul, TwistCol.f_ent]⟩
            have hyL_mem : yL ∈ (@shuffleLeftBim R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)).rightModule.grading q :=
              fun l ↦ swVU.map_grading (q - l.deg) _ (y.2 l)
            have hLA_L := (LinearMap.congr_fun (leftActionTotal_apply S_VV _
                (@shuffleLeftBim R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)).rightModule
                (@shuffleLeftBim R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)).leftAction.val
                p ⟨(rev S_VV).symm s.1, hs'⟩) yL).trans
              (totalizeCochain_apply_of_eq _ _ p q (q + p) rfl _ ⟨yL, hyL_mem⟩)
            have hactL := tensorActionApply_includeLeft S_VV _
              (@shuffleLeftBim R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)) s
              ⟨yL, hyL_mem⟩
            let S_UV := @shuffleDGA2 R _ 8 8 (p1QU R) (p1QV R) (p1DrinUData R) (p1DrinVData R)
              (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)
            let BL := @shuffleLeftBim R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
            change swVU.toAlgebraHom (TwistCol.ent _ (op ((oppHom swVV).toAlgebraHom s.1) • y.1).1 j) =
              TwistCol.ent (@shuffleLeftData R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R))
                (tensorActionApply S_VV S_UV BL
                  (GradedTensorProduct.includeLeft (oppAlgebra S_VV).grading S_UV.grading s.1) yL) j
            rw [hactR, hactL, Units.smul_def]
            change swVU.toAlgebraHom (((p * q).negOnePow : ℤ) • TwistCol.ent (shuffleRightData (R := R))
                (leftActionTotal S_VV S_VU (shuffleRightBim (R := R)).rightModule (shuffleRightBim (R := R)).leftAction.val
                  (swVV.toAlgebraHom ((rev S_VV).symm s.1)) y.1.1) j) =
              ((p * q).negOnePow : ℤ) • TwistCol.ent (@shuffleLeftData R _ (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R))
                (leftActionTotal S_VV S_UV BL.rightModule BL.leftAction.val ((rev S_VV).symm s.1) yL) j
            rw [map_zsmul]
            congr 1
            rw [congrArg (fun w ↦ TwistCol.ent _ w j) hLA]
            have h1 := congrArg (fun w ↦ TwistCol.ent _ w j) hLA_L
            change swVU.toAlgebraHom (∑ l, TwistEnd.val _ _ j l * TwistCol.ent _ y.1.1 l) =
              TwistCol.ent _ _ j
            rw [h1, map_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, hvalR]; rfl
      map_grading := fun m y hy j ↦ swVU.map_grading _ _ (hy j)
      map_d := LinearMap.ext fun y ↦ Subtype.ext (TwistCol.ent_ext _ (funext fun j ↦ by
        change swVU.toAlgebraHom (∑ i, (shuffleRightData (R := R)).δ j i * TwistCol.ent _ y.1 i +
            TwistCol.sgn _ j • S_VU.d (TwistCol.ent _ y.1 j)) =
          ∑ i, (@shuffleLeftData R _ (p1QV R) _ _ _).δ j i * swVU.toAlgebraHom (TwistCol.ent _ y.1 i) +
            TwistCol.sgn _ j • _
        rw [map_add, map_sum, map_zsmul, swVU.map_d]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by
          rw [map_mul, ← hsw_δ, hswVU_UV]) rfl)) }
    { toFun := fun x ↦ ⟨⟨fun j ↦ swUV.toAlgebraHom (TwistCol.ent _ x.1 j), fun j ↦ by
        dsimp only; rw [← hsw_f, ← map_mul, TwistCol.f_ent]⟩,
      TwistCol.ent_ext _ (funext fun j ↦ by
        change swUV.toAlgebraHom (TwistCol.ent _ x.1 j) *
          (ιLVU.toAlgebraHom (p1Ve R a) * ιRVU.toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1QU R) v₂)) = _
        rw [← hsw_e, ← map_mul]
        exact congrArg swUV.toAlgebraHom (congrArg (fun w ↦ TwistCol.ent _ w j) x.2))⟩
      map_add' := fun _ _ ↦ Subtype.ext (TwistCol.ent_ext _ (funext fun j ↦ map_add _ _ _))
      map_smul' := fun r x ↦ Subtype.ext (TwistCol.ent_ext _ (funext fun j ↦ by
        change swUV.toAlgebraHom (r • TwistCol.ent _ x.1 j) = r • swUV.toAlgebraHom (TwistCol.ent _ x.1 j)
        exact map_smul swUV.toAlgebraHom r _)) }
    (fun y ↦ Subtype.ext (TwistCol.ent_ext _ (funext fun j ↦ hswUV_VU _)))
    (fun x ↦ Subtype.ext (TwistCol.ent_ext _ (funext fun j ↦ hswVU_UV _)))
    (fun m x hx j ↦ swUV.map_grading _ _ (hx j))

lemma oppBim_leftAction_eq' {T S : DifferentialGradedAlgebra.{0, 0} R} (M : Bimodule T S)
    {m p : ℤ} (a : (oppAlgebra S).grading m) (x : (oppBim M).rightModule.grading p) :
    leftActionTotal (oppAlgebra S) (oppAlgebra T) (oppBim M).rightModule (oppBim M).leftAction.val a.1 x.1 =
      oppLeftActionRingHom M.rightModule a.1 x.1 := by
  rw [leftActionTotal_apply (oppAlgebra S) (oppAlgebra T) (oppBim M).rightModule (oppBim M).leftAction.val m a,
    totalizeCochain_apply_of_eq (oppAlgebra T) (oppBim M).rightModule m p (p + m) (by omega) _ x]
  letI lmod : Module (oppAlgebra S).A (restrictScalars (tensorInclLeft (oppAlgebra T) S) (toTensorModule T S M)).M :=
    Module.compHom M.rightModule.M (oppLeftActionRingHom M.rightModule)
  haveI htower : IsScalarTower R (oppAlgebra S).A
      (restrictScalars (tensorInclLeft (oppAlgebra T) S) (toTensorModule T S M)).M := ⟨fun r a y ↦ by
    change oppLeftActionRingHom M.rightModule (r • a) y = r • oppLeftActionRingHom M.rightModule a y
    induction a using DirectSum.Decomposition.inductionOn (oppAlgebra S).grading with
    | zero => simp
    | add u v hu hv => simp only [smul_add, map_add, LinearMap.add_apply, hu, hv]
    | @homogeneous q a =>
      induction y using DirectSum.Decomposition.inductionOn M.rightModule.grading with
      | zero => simp
      | add u v hu hv => simp only [map_add, smul_add, hu, hv]
      | @homogeneous n y =>
        rw [oppLeftActionRingHom_apply_mem M.rightModule (Submodule.smul_mem _ r a.2) y.2,
          oppLeftActionRingHom_apply_mem M.rightModule a.2 y.2, map_smul, MulOpposite.op_smul,
          smul_assoc, smul_comm (((q * n).negOnePow : ℤ) : R) r]⟩
  exact congrArg Subtype.val (LeftModule.leftAction_apply (oppAlgebra S)
    (leftModuleOfAction (restrictScalars (tensorInclLeft (oppAlgebra T) S) (toTensorModule T S M)) _ _)
    (oppBim M).rightModule.toCochainComplex (Iso.refl _) m p a x)


end OppBimHullSec

end IntegralARC.Crossing
