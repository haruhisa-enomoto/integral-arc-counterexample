/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.Gr1Morita

/-! # Two-sided conservativity over the enveloping algebra

For a Morita context `c : MCtx data Λ` this file constructs the opposite context
`c.opp : MCtx (twistColDataOpp data) (oppAlgebra Λ)` and deduces that a right DG `Env.E Λ`-module
which is acyclic on the two-sided `TwistEnd.dga data`-corner is acyclic, provided the two corner
idempotents of `Λ` add up to `1` (`MCtx.acyclic_of_corner`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.Kernel
  IntegralARC.Lift.FiniteDirectedDGA IntegralARC.Kernel.Env TauCeti
open scoped TensorProduct DirectSum BigOperators

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {R : Type} [CommRing R]

/-- Acyclicity of a right DG module on the corner cut out by `u`. -/
def AcyOn {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A)
    (u : A.A) : Prop :=
  ∀ (m : ℤ) (x : M.M), x ∈ M.grading (m + 1) → M.d x = 0 → op u • x = x →
    ∃ y ∈ M.grading m, M.d y = x

section Opp

variable {A B : DifferentialGradedAlgebra.{0, 0} R}

/-- The opposite of a non-unital map. -/
def NUHom.opp (φ : NUHom A B) : NUHom (oppAlgebra A) (oppAlgebra B) where
  toLin := (lo B).toLinearMap.comp (φ.toLin.comp (lo A).symm.toLinearMap)
  map_mul x y := by
    obtain ⟨x, rfl⟩ := (lo A).surjective x
    obtain ⟨y, rfl⟩ := (lo A).surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    induction x using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp only [map_zero, zero_mul]
    | add a b ha hb => simp only [map_add, add_mul, ha, hb]
    | @homogeneous p x =>
    induction y using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp only [map_zero, mul_zero]
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
    | @homogeneous q y =>
      rw [lo_mul A x.2 y.2, lo_mul B (φ.map_grading _ _ x.2) (φ.map_grading _ _ y.2),
        Units.smul_def, Units.smul_def, map_zsmul, map_zsmul, map_zsmul, LinearEquiv.symm_apply_apply,
        φ.map_mul]
  map_grading n x hx := by
    obtain ⟨x, rfl⟩ := (lo A).surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    refine lo_mem B (φ.map_grading _ _ ?_)
    have := ((opposite R A).mem_grading_iff n (lo A x)).mp hx
    rwa [equiv_lo] at this
  map_d x := by
    obtain ⟨x, rfl⟩ := (lo A).surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      lo_d, φ.map_d]

@[simp] lemma NUHom.opp_lo (φ : NUHom A B) (x : A.A) : φ.opp.toLin (lo A x) = lo B (φ.toLin x) := by
  change lo B (φ.toLin ((lo A).symm (lo A x))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- `b ↦ pt a b` for a closed idempotent `a` of degree zero. -/
def ptRightNU (a : A.A) (ha : a ∈ A.grading 0) (haa : a * a = a) (had : A.d a = 0) :
    NUHom A (E A) where
  toLin := Env.ptL A a
  map_mul x y := by
    change pt A a (x * y) = pt A a x * pt A a y
    induction x using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp only [zero_mul, pt_zero_right]
    | add a b ha hb => simp only [pt_add_right, add_mul, ha, hb]
    | @homogeneous p x =>
    induction y using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp only [mul_zero, pt_zero_right]
    | add a b ha hb => simp only [pt_add_right, mul_add, ha, hb]
    | @homogeneous q y =>
      rw [pt_mul A ha x.2 ha y.2, haa]
      simp
  map_grading n x hx := by
    have h := pt_mem A ha hx
    rwa [zero_add] at h
  map_d x := by
    change pt A a (A.d x) = (E A).d (pt A a x)
    rw [pt_d A ha, had, pt_zero_left, Int.negOnePow_zero, Units.val_one, one_smul, zero_add]

lemma ptRightNU_toLin (a : A.A) (ha : a ∈ A.grading 0) (haa : a * a = a) (had : A.d a = 0)
    (x : A.A) : (ptRightNU a ha haa had).toLin x = pt A a x := rfl

/-- `lo a ↦ pt a b` for a closed idempotent `b` of degree zero. -/
def ptLeftNU (b : A.A) (hb : b ∈ A.grading 0) (hbb : b * b = b) (hbd : A.d b = 0) :
    NUHom (oppAlgebra A) (E A) where
  toLin := ((Env.ptL A).flip b).comp (lo A).symm.toLinearMap
  map_mul x y := by
    obtain ⟨x, rfl⟩ := (lo A).surjective x
    obtain ⟨y, rfl⟩ := (lo A).surjective y
    have h : ∀ z, (((Env.ptL A).flip b).comp (lo A).symm.toLinearMap) (lo A z) = pt A z b := fun z ↦ by
      change pt A ((lo A).symm (lo A z)) b = _
      rw [LinearEquiv.symm_apply_apply]
    rw [h, h]
    induction x using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp only [map_zero, zero_mul, pt_zero_left]
    | add a b ha hb => simp only [map_add, pt_add_left, add_mul, ha, hb]
    | @homogeneous p x =>
    induction y using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp only [map_zero, mul_zero, pt_zero_left]
    | add a b ha hb => simp only [map_add, pt_add_left, mul_add, ha, hb]
    | @homogeneous q y =>
      rw [lo_mul A x.2 y.2, pt_mul A x.2 hb y.2 hb, hbb, Units.smul_def, Units.smul_def, map_zsmul, h,
        zero_mul, zero_add]
  map_grading n x hx := by
    obtain ⟨x, rfl⟩ := (lo A).surjective x
    change pt A ((lo A).symm (lo A x)) b ∈ _
    rw [LinearEquiv.symm_apply_apply]
    have hx' := ((opposite R A).mem_grading_iff n (lo A x)).mp hx
    rw [equiv_lo] at hx'
    have h := pt_mem A hx' hb
    rwa [add_zero] at h
  map_d x := by
    obtain ⟨x, rfl⟩ := (lo A).surjective x
    rw [lo_d]
    change pt A ((lo A).symm (lo A (A.d x))) b = (E A).d (pt A ((lo A).symm (lo A x)) b)
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, pt_d_of_closed A x hbd]

lemma ptLeftNU_lo (b : A.A) (hb : b ∈ A.grading 0) (hbb : b * b = b) (hbd : A.d b = 0)
    (x : A.A) : (ptLeftNU b hb hbb hbd).toLin (lo A x) = pt A x b := by
  change pt A ((lo A).symm (lo A x)) b = _
  rw [LinearEquiv.symm_apply_apply]

end Opp

namespace MCtx

variable {U Λ : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
  {data : TwistCol.Data U α} (c : MCtx data Λ)

lemma sgn_sq (n : ℤ) : (n.negOnePow : ℤ) * (n.negOnePow : ℤ) = 1 := by
  rw [gm_sign_mul, gm_sign (b := 0) ⟨n, by ring⟩]; simp

/-- The opposite Morita context. -/
def opp : MCtx (twistColDataOpp data) (oppAlgebra Λ) where
  φ := c.φ.opp
  q j := lo Λ (c.p j)
  p j := ((data.deg j).negOnePow : ℤ) • lo Λ (c.q j)
  q_mem j := lo_mem Λ (c.p_mem j)
  p_mem j := zsmul_mem (by
    change _ ∈ (oppAlgebra Λ).grading (- -data.deg j)
    rw [neg_neg]; exact lo_mem Λ (c.q_mem j)) _
  q_f j := by
    change lo Λ (c.p j) * c.φ.opp.toLin (lo U (data.f j)) = _
    rw [NUHom.opp_lo, lo_mul Λ (c.p_mem j) (c.φ.map_grading _ _ (data.f_mem j)), c.f_p, mul_zero,
      Int.negOnePow_zero, one_smul]
  f_p j := by
    change c.φ.opp.toLin (lo U (data.f j)) * _ = _
    rw [NUHom.opp_lo, mul_smul_comm, lo_mul Λ (c.φ.map_grading _ _ (data.f_mem j)) (c.q_mem j),
      c.q_f, zero_mul, Int.negOnePow_zero, one_smul]
  pq l j := by
    change _ = if l = j then c.φ.opp.toLin (lo U (data.f j)) else 0
    rw [smul_mul_assoc, lo_mul Λ (c.q_mem l) (c.p_mem j), c.pq, NUHom.opp_lo]
    by_cases h : l = j
    · subst h
      rw [if_pos rfl, if_pos rfl, Units.smul_def, smul_smul, gm_sign_mul, gm_sign (b := 0), Int.negOnePow_zero,
        Units.val_one, one_smul]
      obtain ⟨t, ht⟩ := Int.even_mul_succ_self (data.deg l)
      exact ⟨data.deg l - t, by linear_combination -ht⟩
    · rw [if_neg h, if_neg (Ne.symm h), map_zero, smul_zero, smul_zero]
  d_q j := by
    rw [lo_d, c.d_p, map_neg, map_zsmul, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change _ = lo Λ (c.p k) * c.φ.opp.toLin
      ((((data.deg j + data.deg k * data.deg j + 1) : ℤ).negOnePow : ℤ) • lo U (data.δ j k))
    rw [map_zsmul, NUHom.opp_lo, mul_smul_comm, lo_mul Λ (c.p_mem k) (c.φ.map_grading _ _ (data.δ_mem j k)),
      Units.smul_def, smul_smul, gm_sign_mul, ← neg_smul, ← Units.val_neg, ← Int.negOnePow_succ]
    congr 1
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self (data.deg k)
    exact gm_sign ⟨t - data.deg k * data.deg j, by linear_combination ht⟩
  d_p l := by
    change _ = -((((-data.deg l) : ℤ).negOnePow : ℤ) • ∑ k, c.φ.opp.toLin
      ((((data.deg k + data.deg l * data.deg k + 1) : ℤ).negOnePow : ℤ) • lo U (data.δ k l)) *
        (((data.deg k).negOnePow : ℤ) • lo Λ (c.q k)))
    rw [map_zsmul, lo_d, c.d_q, map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_zsmul, NUHom.opp_lo, smul_mul_assoc, mul_smul_comm,
      lo_mul Λ (c.φ.map_grading _ _ (data.δ_mem k l)) (c.q_mem k),
      Units.smul_def, smul_smul, smul_smul, smul_smul, gm_sign_mul, gm_sign_mul, gm_sign_mul, ← neg_smul, ← Units.val_neg,
      ← Int.negOnePow_succ]
    congr 1
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self (data.deg k)
    exact gm_sign ⟨data.deg l - data.deg l * data.deg k - 1 - 2 * data.deg k + t, by linear_combination ht⟩

lemma opp_hom_one : c.opp.hom.toLin 1 = lo Λ (c.hom.toLin 1) := by
  rw [hom_one, hom_one, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change lo Λ (c.p j) * (((data.deg j).negOnePow : ℤ) • lo Λ (c.q j)) = _
  rw [mul_smul_comm, lo_mul Λ (c.p_mem j) (c.q_mem j), Units.smul_def, smul_smul, gm_sign_mul,
    gm_sign (b := 0), Int.negOnePow_zero, Units.val_one, one_smul]
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self (data.deg j)
  exact ⟨data.deg j - t, by linear_combination -ht⟩

lemma acyOn_right (w : α → ℕ) (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i)
    (hgen : ∀ X : derivedCategory' U,
      (∀ (n : ℤ) (f : (toDerivedCategory' U).obj (TwistCol.module data) ⟶ X⟦n⟧), f = 0) → Limits.IsZero X)
    (M : DifferentialGradedModule.{0, 0, 0} (E Λ))
    (a : Λ.A) (ha : a ∈ Λ.grading 0) (haa : a * a = a) (had : Λ.d a = 0)
    (hM : AcyOn M (pt Λ a (c.hom.toLin 1))) : AcyOn M (pt Λ a (c.φ.toLin 1)) := by
  intro m x hx hdx hxe
  let ψ := ptRightNU a ha haa had
  have hψ1 : ψ.toLin 1 = pt Λ a 1 := rfl
  have hx1 : op (ψ.toLin 1) • x = x := by
    conv_lhs => rw [← hxe]
    rw [← mul_smul, ← op_mul, hψ1, pt_mul_of_zero Λ ha c.φ.one_mem, haa, mul_one, hxe]
  obtain ⟨y, hy, hdy⟩ := c.conserv w hw hgen (ψ.res M) (fun k z hz hdz hze ↦ by
    obtain ⟨y, hy, hdy⟩ := hM k (show ψ.resSub M from z).1 hz
      (congrArg (fun u : ψ.resSub M ↦ u.1) hdz) (congrArg (fun u : ψ.resSub M ↦ u.1) hze)
    have hone : op (ψ.toLin 1) • op (ψ.toLin 1) • y = op (ψ.toLin 1) • y := by
      rw [← mul_smul, ← op_mul, ψ.one_idem]
    refine ⟨(⟨op (ψ.toLin 1) • y, hone⟩ : ψ.resSub M),
      M.mem_grading_congr (add_zero k) (M.smul_mem k 0 y _ hy ψ.one_mem), Subtype.ext ?_⟩
    change M.d (op (ψ.toLin 1) • y) = _
    rw [d_op_closed_smul M ψ.one_mem ψ.one_d, hdy]
    exact (show ψ.resSub M from z).2) m (⟨x, hx1⟩ : ψ.resSub M) hx (Subtype.ext hdx) (Subtype.ext hxe)
  exact ⟨(show ψ.resSub M from y).1, hy, congrArg (fun u : ψ.resSub M ↦ u.1) hdy⟩

lemma acyOn_left (w : α → ℕ) (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i)
    (hgen : ∀ X : derivedCategory' U,
      (∀ (n : ℤ) (f : (toDerivedCategory' U).obj (TwistCol.module data) ⟶ X⟦n⟧), f = 0) → Limits.IsZero X)
    (M : DifferentialGradedModule.{0, 0, 0} (E Λ))
    (b : Λ.A) (hb : b ∈ Λ.grading 0) (hbb : b * b = b) (hbd : Λ.d b = 0)
    (hM : AcyOn M (pt Λ (c.hom.toLin 1) b)) : AcyOn M (pt Λ (c.φ.toLin 1) b) := by
  intro m x hx hdx hxe
  let ψ := ptLeftNU b hb hbb hbd
  have hψ : ∀ a, ψ.toLin (lo Λ a) = pt Λ a b := ptLeftNU_lo b hb hbb hbd
  have hψ1 : ψ.toLin 1 = pt Λ 1 b := by rw [← hψ, lo_one]
  have hx1 : op (ψ.toLin 1) • x = x := by
    conv_lhs => rw [← hxe]
    rw [← mul_smul, ← op_mul, hψ1, pt_mul_of_zero Λ c.φ.one_mem hb, hbb, one_mul, hxe]
  have hφ1 : c.opp.φ.toLin 1 = lo Λ (c.φ.toLin 1) := by
    rw [← lo_one U]; exact c.φ.opp_lo 1
  obtain ⟨y, hy, hdy⟩ := c.opp.conserv (fun i ↦ Finset.univ.sup w - w i)
      (twistColDataOpp_weight data w hw) (morita_opp_of_morita data w hw hgen) (ψ.res M)
      (fun k z hz hdz hze ↦ by
    rw [opp_hom_one] at hze
    have hze' := congrArg (fun u : ψ.resSub M ↦ u.1) hze
    change op (ψ.toLin (lo Λ (c.hom.toLin 1))) • _ = _ at hze'
    rw [hψ] at hze'
    obtain ⟨y, hy, hdy⟩ := hM k (show ψ.resSub M from z).1 hz
      (congrArg (fun u : ψ.resSub M ↦ u.1) hdz) hze'
    have hone : op (ψ.toLin 1) • op (ψ.toLin 1) • y = op (ψ.toLin 1) • y := by
      rw [← mul_smul, ← op_mul, ψ.one_idem]
    refine ⟨(⟨op (ψ.toLin 1) • y, hone⟩ : ψ.resSub M),
      M.mem_grading_congr (add_zero k) (M.smul_mem k 0 y _ hy ψ.one_mem), Subtype.ext ?_⟩
    change M.d (op (ψ.toLin 1) • y) = _
    rw [d_op_closed_smul M ψ.one_mem ψ.one_d, hdy]
    exact (show ψ.resSub M from z).2) m (⟨x, hx1⟩ : ψ.resSub M) hx (Subtype.ext hdx)
      (Subtype.ext (by
        change op (ψ.toLin (c.opp.φ.toLin 1)) • x = x
        rw [hφ1, hψ, hxe]))
  exact ⟨(show ψ.resSub M from y).1, hy, congrArg (fun u : ψ.resSub M ↦ u.1) hdy⟩

/-- **Two-sided conservativity.** -/
theorem acyclic_of_corner (w : α → ℕ) (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i)
    (hgen : ∀ X : derivedCategory' U,
      (∀ (n : ℤ) (f : (toDerivedCategory' U).obj (TwistCol.module data) ⟶ X⟦n⟧), f = 0) → Limits.IsZero X)
    (hone : c.hom.toLin 1 + c.φ.toLin 1 = 1)
    (M : DifferentialGradedModule.{0, 0, 0} (E Λ))
    (hM : AcyOn M (pt Λ (c.hom.toLin 1) (c.hom.toLin 1))) : M.toCochainComplex.Acyclic := by
  let e := c.hom.toLin 1
  let f := c.φ.toLin 1
  have he := c.hom.one_mem; have hee := c.hom.one_idem; have hed := c.hom.one_d
  have hf := c.φ.one_mem; have hff := c.φ.one_idem; have hfd := c.φ.one_d
  have h1 : AcyOn M (pt Λ e f) := c.acyOn_right w hw hgen M e he hee hed hM
  have h2 : AcyOn M (pt Λ f e) := c.acyOn_left w hw hgen M e he hee hed hM
  have h3 : AcyOn M (pt Λ f f) := c.acyOn_left w hw hgen M f hf hff hfd h1
  have hpart : ∀ (a b : Λ.A), a ∈ Λ.grading 0 → b ∈ Λ.grading 0 → a * a = a → b * b = b →
      Λ.d a = 0 → Λ.d b = 0 → AcyOn M (pt Λ a b) →
      ∀ (m : ℤ) (x : M.M), x ∈ M.grading (m + 1) → M.d x = 0 →
        ∃ y ∈ M.grading m, M.d y = op (pt Λ a b) • x := by
    intro a b ha hb haa hbb had hbd hab m x hx hdx
    have hp0 : pt Λ a b ∈ (E Λ).grading 0 := by simpa using pt_mem Λ ha hb
    have hpd : (E Λ).d (pt Λ a b) = 0 := by rw [pt_d_of_closed Λ a hbd, had, pt_zero_left]
    refine hab m _ (M.mem_grading_congr (add_zero _) (M.smul_mem _ 0 x _ hx hp0)) ?_ ?_
    · rw [d_op_closed_smul M hp0 hpd, hdx, smul_zero]
    · rw [← mul_smul, ← op_mul, pt_mul_of_zero Λ ha hb, haa, hbb]
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  obtain ⟨y1, hy1, hd1⟩ := hpart e e he he hee hee hed hed hM m x hx hdx
  obtain ⟨y2, hy2, hd2⟩ := hpart e f he hf hee hff hed hfd h1 m x hx hdx
  obtain ⟨y3, hy3, hd3⟩ := hpart f e hf he hff hee hfd hed h2 m x hx hdx
  obtain ⟨y4, hy4, hd4⟩ := hpart f f hf hf hff hff hfd hfd h3 m x hx hdx
  refine ⟨y1 + y2 + (y3 + y4), add_mem (add_mem hy1 hy2) (add_mem hy3 hy4), ?_⟩
  rw [map_add, map_add, map_add, hd1, hd2, hd3, hd4, ← add_smul, ← add_smul, ← add_smul,
    ← MulOpposite.op_add, ← MulOpposite.op_add, ← MulOpposite.op_add, ← pt_add_right, ← pt_add_right,
    ← pt_add_left]
  change op (pt Λ (c.hom.toLin 1 + c.φ.toLin 1) (c.hom.toLin 1 + c.φ.toLin 1)) • x = x
  rw [hone, pt_one_one, op_one, one_smul]

end MCtx

end IntegralARC.Crossing
