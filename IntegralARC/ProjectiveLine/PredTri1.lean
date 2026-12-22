/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredTests
public import IntegralARC.ProjectiveLine.SuccTri1

/-! # Acyclicity of induced predecessor Triangle-1 tests (`Tri1_0`, `Tri1_1`)

Proves `TwistCol.IsAcyclic` of `p1PredInduceSub R D φ hv` over `vAlg R := p1LocV R true` for:
- Test 5: `p1TestTri1_0 R true` (`predTestTri1_0_acyclic`),
- Test 6: `p1TestTri1_1 R true` (`predTestTri1_1_acyclic`).

## Proof outline

1. `isAcyclic_push_of_weighted` transfers `succC1_acyclic R true` along `p1LocUVHom R true` to
   `vAlg R`. Via the 8-entry map `mapFC1V : succC1Data ⟶ shift predG0Data (-1)` (analogous to
   `SuccTri1`), the 8-generator graph complex `predG0Data` (`P₁ → E⁴ → fib(Q₀² → Q₁)`) is acyclic.
2. `predS9Data` (9 generators) maps to `predG0Data` via `mapPhi0` (using `D.inf.p0.h₁`); its cone
   reduces to the 3-generator fork `Q0Inf` (after `t : E ≃ H`), proving `predS9_acyclic`.
3. `predS9Data` maps to `predS8Data` (8 generators) via the strict 7-identity map `mapPsi`
   (zero homotopies); its cone reduces to the 3-generator fork `Q1Zero` (after `t`), proving
   `predS8_acyclic`.
4. `p1TestTri1_0` (18 generators): batch-eliminate the 3 identity pairs `((1, .r0c k), (2+k, .e))`
   and split off `subBy = p1TestP0Zero` (`3` generators) leaving `quotBy = predS9Data`.
5. `p1TestTri1_1` (24 generators): batch-eliminate the 4 identity pairs `((3, .r1c k), (4+k, .e))`,
   split off `quotBy = shift predS8Data (-1)`, eliminate `((0, .p0), (1, .p1y))` inside the
   8-generator subcomplex, and split the remaining 6 generators into two copies of `p1TestP0Zero`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open DifferentialGradedModule hiding shift cone
open MulOpposite
open scoped BigOperators

/-! ## Section 1: General `vAlg` twisted-complex helpers and `predG0_acyclic` -/

section Helpers

variable {k : Type} [CommRing k] {A B : DifferentialGradedAlgebra.{0, 0} k}

private lemma zsmul_units_m1 {M : Type*} [AddCommGroup M] (u v : ℤˣ) (x : M)
    (h : (u : ℤ) * (v : ℤ) = -1) : ((u : ℤ) * (v : ℤ)) • (-1 : ℤ) • x = x := by
  rw [h, neg_one_zsmul, neg_one_zsmul, neg_neg]

private lemma zsmul_units_1 {M : Type*} [AddCommGroup M] (u v : ℤˣ) (x : M)
    (h : (u : ℤ) * (v : ℤ) = 1) : ((u : ℤ) * (v : ℤ)) • (-1 : ℤ) • x = -x := by
  rw [h, one_zsmul, neg_one_zsmul]

private lemma zsmul_eval_eq {M : Type*} [AddCommGroup M] (a b : ℤ) (x : M) (h : a * b = 1) :
    a • b • x = x := by rw [smul_smul, h, one_zsmul]

private lemma zsmul_eval_neg {M : Type*} [AddCommGroup M] (a b : ℤ) (x : M) (h : a * b = -1) :
    a • b • x = -x := by rw [smul_smul, h, neg_one_zsmul]

private lemma zsmul_1_eq {M : Type*} [AddCommGroup M] (a b : ℤ) (x : M) (h : a = b) :
    a • x = b • x := h ▸ rfl

private lemma cone_inl_inl {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {T : Data A ι} {T' : Data A ι'} (f : MapData T T') (j i : ι') :
    (cone f).δ (.inl j) (.inl i) = T'.δ j i := rfl

private lemma cone_inl_inr {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {T : Data A ι} {T' : Data A ι'} (f : MapData T T') (j : ι') (i : ι) :
    (cone f).δ (.inl j) (.inr i) = f.φ j i := rfl

private lemma cone_inr_inr {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {T : Data A ι} {T' : Data A ι'} (f : MapData T T') (j i : ι) :
    (cone f).δ (.inr j) (.inr i) = -T.δ j i := rfl

private lemma isAcyclic_of_reindex_t {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {T : Data A ι} (e : ι' ≃ ι)
    (h : IsAcyclic (reindex T e)) : IsAcyclic T :=
  isAcyclic_of_congr (fun i ↦ by simp [reindex]) (fun i ↦ by simp [reindex])
    (fun j i ↦ by simp [reindex]) (isAcyclic_reindex e.symm h)

private lemma isAcyclic_of_shift_t {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data A ι} (c : ℤ) (h : IsAcyclic (TwistCol.shift T c)) : IsAcyclic T :=
  isAcyclic_of_congr (T₁ := TwistCol.shift (TwistCol.shift T c) (-c))
    (fun i ↦ by dsimp only [TwistCol.shift]; omega) (fun _ ↦ rfl)
    (fun j i ↦ by
      dsimp only [TwistCol.shift]
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, neg_add_cancel,
        Int.negOnePow_zero, Units.val_one, one_smul])
    (isAcyclic_shift (-c) h)

private lemma isAcyclic_pairMatch_equiv {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (T : Data A ι) (e : α ⊕ α ≃ ι) (s : α → ℤˣ)
    (hdeg : ∀ a, T.deg (e (.inl a)) = T.deg (e (.inr a)) + 1)
    (hf : ∀ a, T.f (e (.inl a)) = T.f (e (.inr a)))
    (hzero : ∀ a b, T.δ (e (.inr a)) (e (.inl b)) = 0)
    (hdiag : ∀ a b, T.δ (e (.inl a)) (e (.inr b)) =
      if a = b then (s a : ℤ) • T.f (e (.inl a)) else 0) : IsAcyclic T :=
  isAcyclic_of_reindex_t e (isAcyclic_pairMatch (reindex T e) s hdeg hf hzero hdiag)

/-- Push acyclicity of a strictly weighted twisted complex along any DG algebra homomorphism. -/
private theorem isAcyclic_push_of_weighted {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : A.Hom B) (T : Data A ι) (w : ι → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i)
    (hT : IsAcyclic T) : IsAcyclic (push f T) := by
  let M := TwistCol.module T
  have hkp := TwistCol.leftOrthogonal T w hw
  have hhom0 : Homotopic (CategoryTheory.CategoryStruct.id M) 0 :=
    (General.leftOrthogonal_acyclic_iff M).mp hkp M hT (CategoryTheory.CategoryStruct.id M)
  obtain ⟨h, hdeg, hrel⟩ :=
    (General.isNullHomotopic_iff_homotopic_zero (CategoryTheory.CategoryStruct.id M)).mpr hhom0
  let H : ι → ι → A.A := fun a b ↦ ent T (h (gen T b)) a
  have hH_mem : ∀ a b, H a b ∈ A.grading (T.deg b - 1 - T.deg a) := fun a b ↦
    hdeg _ _ ((basis T).gen_mem b) a
  have hH_l : ∀ a b, T.f a * H a b = H a b := fun a b ↦ f_ent T _ a
  have hH_rel : ∀ a b, (∑ c, T.δ a c * H c b) + sgn T a • A.d (H a b) +
      ∑ c, H a c * T.δ c b = if b = a then T.f a else 0 := by
    intro a b
    have hr := congrArg (fun z ↦ ent T z a) (hrel (gen T b))
    change ent T (gen T b) a = ent T (M.d (h (gen T b))) a + ent T (h (M.d (gen T b))) a at hr
    rw [ent_gen, ent_d, TwistCol.d_gen, map_sum, ent_sum, Finset.sum_apply] at hr
    have hr2 : ∀ c, ent T (h (MulOpposite.op (T.δ c b) • gen T c)) a = H a c * T.δ c b := fun c ↦ by
      rw [h.map_smul]; rfl
    simp_rw [hr2] at hr
    exact hr.symm.trans (by split_ifs with hba <;> simp [hba])
  let P := push f T
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let y : (TwistCol.module P).M := (⟨fun a ↦ ∑ b, f.toAlgebraHom (H a b) * ent P x b, fun a ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    change f.toAlgebraHom (T.f a) * _ = _; rw [← mul_assoc, ← map_mul, hH_l]⟩ : sub P)
  refine ⟨y, fun a ↦ Submodule.sum_mem _ fun b _ ↦ ?_, ent_ext P (funext fun a ↦ ?_)⟩
  · have hm := SetLike.mul_mem_graded (f.map_grading _ _ (hH_mem a b)) ((mem_grading_iff P).mp hx b)
    have hd : T.deg b - 1 - T.deg a + (m + 1 - T.deg b) = m - T.deg a := by ring
    exact hd ▸ hm
  · rw [ent_d]
    have hx_d : ∀ b, B.d (ent P x b) = -(sgn T b • ∑ d, f.toAlgebraHom (T.δ b d) * ent P x d) := by
      intro b
      have hb := congrArg (fun z ↦ ent P z b) hdx
      rw [ent_d] at hb
      have hsq : sgn T b * sgn T b = 1 := by
        change ((T.deg b).negOnePow : ℤ) * _ = 1
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      have h0 : sgn T b • B.d (ent P x b) = -(∑ d, f.toAlgebraHom (T.δ b d) * ent P x d) :=
        eq_neg_of_add_eq_zero_right hb
      have h1 := congrArg (fun z ↦ sgn T b • z) h0
      rwa [smul_smul, hsq, one_smul, smul_neg] at h1
    change ∑ c, f.toAlgebraHom (T.δ a c) * (∑ b, f.toAlgebraHom (H c b) * ent P x b) +
        sgn T a • B.d (∑ b, f.toAlgebraHom (H a b) * ent P x b) = ent P x a
    rw [map_sum, Finset.smul_sum]
    have hleib : ∀ b, sgn T a • B.d (f.toAlgebraHom (H a b) * ent P x b) =
        f.toAlgebraHom (sgn T a • A.d (H a b)) * ent P x b +
        ∑ d, f.toAlgebraHom (H a b * T.δ b d) * ent P x d := by
      intro b
      rw [DGA.leibniz_left B (f.map_grading _ _ (hH_mem a b)), ← f.map_d, smul_add,
        ← smul_mul_assoc, map_zsmul, smul_smul, hx_d b, mul_neg, mul_smul_comm, smul_neg,
        smul_smul]
      have hs : (sgn T a * ((T.deg b - 1 - T.deg a).negOnePow : ℤ)) * sgn T b = -1 := by
        change (((T.deg a).negOnePow : ℤ) * ((T.deg b - 1 - T.deg a).negOnePow : ℤ)) *
          ((T.deg b).negOnePow : ℤ) = -1
        rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add,
          show T.deg a + (T.deg b - 1 - T.deg a) + T.deg b = 2 * T.deg b - 1 by ring,
          Int.negOnePow_sub, Int.negOnePow_two_mul, Int.negOnePow_one]; norm_num
      rw [hs, neg_one_zsmul, neg_neg, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun d _ ↦ by rw [map_mul, mul_assoc]
    simp_rw [hleib, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun c b ↦ f.toAlgebraHom (T.δ a c * H c b) * ent P x b),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b d ↦ f.toAlgebraHom (H a b * T.δ b d) * ent P x d)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    trans ∑ b, (if b = a then f.toAlgebraHom (T.f a) else 0) * ent P x b
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← add_mul,
        ← add_assoc, ← map_sum, ← map_sum, ← map_add, ← map_add, hH_rel a b]
      split_ifs <;> simp
    · rw [Finset.sum_eq_single a (fun b _ hb ↦ by rw [ite_eq_right hb, zero_mul]) (by simp),
        ite_eq_left rfl]
      exact f_ent P x a

set_option maxHeartbeats 400000 in
private lemma isAcyclic_of_elemRowZeroCol' {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Data A ι) (a b : ι) (hab : a ≠ b) (hdeg : T.deg a = T.deg b)
    (hcol : ∀ j, T.δ j a = 0)
    (u : A.A) (hu_mem : u ∈ A.grading 0) (hdu : A.d u = 0)
    (hu_l : T.f a * u = u)
    (hE : IsAcyclic (elemRowZeroCol T a b hdeg hcol u hu_mem hdu hu_l)) :
    IsAcyclic T := by
  let E := elemRowZeroCol T a b hdeg hcol u hu_mem hdu hu_l
  have hsgn : sgn T a = sgn T b := by change ((T.deg a).negOnePow : ℤ) = _; rw [hdeg]
  have hdu' : ∀ w : A.A, A.d (u * w) = u * A.d w := fun w ↦ by
    rw [DGA.leibniz_left A hu_mem, hdu, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul]
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let x' : (TwistCol.module E).M := (⟨fun j ↦ ent T x j + if j = a then u * ent T x b else 0, fun j ↦ by
    dsimp only [E, elemRowZeroCol]; rw [mul_add, f_ent]; congr 1
    split_ifs with hj
    · subst hj; rw [← mul_assoc, hu_l]
    · exact mul_zero _⟩ : sub E)
  have hx' : x' ∈ (TwistCol.module E).grading (m + 1) := fun j ↦ by
    change ent T x j + (if j = a then u * ent T x b else 0) ∈ A.grading (m + 1 - T.deg j)
    refine Submodule.add_mem _ ((mem_grading_iff T).mp hx j) ?_
    split_ifs with hj
    · subst hj
      have hm := SetLike.mul_mem_graded hu_mem ((mem_grading_iff T).mp hx b)
      rwa [zero_add, ← hdeg] at hm
    · exact Submodule.zero_mem _
  have hdx' : (TwistCol.module E).d x' = 0 := ent_ext E (funext fun j ↦ by
    rw [ent_d]
    have hmul : ∀ i : ι, E.δ j i * ent E x' i =
        (T.δ j i + if j = a then u * T.δ b i else 0) * ent T x i := fun i ↦ by
      change (T.δ j i + if j = a then u * T.δ b i else 0) *
        (ent T x i + if i = a then u * ent T x b else 0) = _
      by_cases hi : i = a
      · subst hi; simp [hcol]
      · simp [hi]
    simp_rw [hmul]
    have hja := congrArg (fun z ↦ ent T z j) hdx
    rw [ent_d] at hja; change _ = 0 at hja
    have hba := congrArg (fun z ↦ ent T z b) hdx
    rw [ent_d] at hba; change _ = 0 at hba
    change ∑ i, _ + sgn T j • A.d (ent T x j + if j = a then u * ent T x b else 0) = 0
    by_cases hj : j = a
    · subst hj
      simp only [↓reduceIte, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
        map_add, hdu', smul_add, hsgn, ← mul_smul_comm]
      calc ∑ i, T.δ j i * ent T x i + u * ∑ i, T.δ b i * ent T x i +
            (sgn T b • A.d (ent T x j) + u * (sgn T b • A.d (ent T x b)))
          = (∑ i, T.δ j i * ent T x i + sgn T j • A.d (ent T x j)) +
            u * (∑ i, T.δ b i * ent T x i + sgn T b • A.d (ent T x b)) := by rw [hsgn, mul_add]; abel
        _ = 0 := by rw [hja, hba, mul_zero, add_zero]
    · simp only [hj, ↓reduceIte, add_zero]; exact hja)
  obtain ⟨y', hy', hdy'⟩ := DifferentialGradedModule.exists_d_eq_of_acyclic hE m x' hx' hdx'
  let y : (TwistCol.module T).M := (⟨fun j ↦ ent E y' j - if j = a then u * ent E y' b else 0, fun j ↦ by
    rw [mul_sub, show T.f j * ent E y' j = ent E y' j from f_ent E y' j]; congr 1
    split_ifs with hj
    · subst hj; rw [← mul_assoc, hu_l]
    · exact mul_zero _⟩ : sub T)
  refine ⟨y, fun j ↦ ?_, ent_ext T (funext fun j ↦ ?_)⟩
  · change ent E y' j - (if j = a then u * ent E y' b else 0) ∈ A.grading (m - T.deg j)
    refine Submodule.sub_mem _ ((mem_grading_iff E).mp hy' j) ?_
    split_ifs with hj
    · subst hj
      have hm : u * ent E y' b ∈ A.grading (0 + (m - T.deg b)) :=
        SetLike.mul_mem_graded hu_mem ((mem_grading_iff E).mp hy' b)
      rwa [zero_add, ← hdeg] at hm
    · exact Submodule.zero_mem _
  · rw [ent_d]
    have hmul : ∀ i : ι, T.δ j i * ent T y i = T.δ j i * ent E y' i := fun i ↦ by
      change T.δ j i * (ent E y' i - if i = a then u * ent E y' b else 0) = _
      by_cases hi : i = a
      · subst hi; simp [hcol]
      · simp [hi]
    simp_rw [hmul]
    have hj' := congrArg (fun z ↦ ent E z j) hdy'
    rw [ent_d] at hj'
    change ∑ i, (T.δ j i + if j = a then u * T.δ b i else 0) * ent E y' i +
      sgn T j • A.d (ent E y' j) = ent T x j + if j = a then u * ent T x b else 0 at hj'
    have hb' := congrArg (fun z ↦ ent E z b) hdy'
    rw [ent_d] at hb'
    change ∑ i, (T.δ b i + if b = a then u * T.δ b i else 0) * ent E y' i +
      sgn T b • A.d (ent E y' b) = ent T x b + if b = a then u * ent T x b else 0 at hb'
    simp only [hab.symm, ↓reduceIte, add_zero] at hb'
    change ∑ i, T.δ j i * ent E y' i +
      sgn T j • A.d (ent E y' j - if j = a then u * ent E y' b else 0) = ent T x j
    by_cases hj : j = a
    · subst hj
      simp only [↓reduceIte, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hj'
      simp only [↓reduceIte, map_sub, hdu', smul_sub]
      have h1 : ∑ i, T.δ j i * ent E y' i + sgn T j • A.d (ent E y' j) =
          ent T x j + u * ent T x b - u * ∑ i, T.δ b i * ent E y' i :=
        eq_sub_of_add_eq (by rw [← hj']; abel)
      have h2 : u * ∑ i, T.δ b i * ent E y' i + sgn T j • (u * A.d (ent E y' b)) =
          u * ent T x b := by
        rw [hsgn, ← mul_smul_comm, ← mul_add, hb']
      rw [← add_sub_assoc, h1]
      calc ent T x j + u * ent T x b - u * ∑ i, T.δ b i * ent E y' i -
            sgn T j • (u * A.d (ent E y' b))
          = ent T x j + u * ent T x b -
            (u * ∑ i, T.δ b i * ent E y' i + sgn T j • (u * A.d (ent E y' b))) := by abel
        _ = ent T x j + u * ent T x b - u * ent T x b := by rw [h2]
        _ = ent T x j := by abel
    · simp only [hj, ↓reduceIte, add_zero] at hj'
      simp only [hj, ↓reduceIte, sub_zero]; exact hj'

/-- Build a `TwistCol.Data (vAlg R) (Fin n)` from vertices, degrees, and a `VSpec`-verified matrix. -/
def mkVCol (R : Type) [CommRing R] (n : ℕ) (v : Fin n → Fin 8) (d : Fin n → ℤ)
    (δ : Fin n → Fin n → (vAlg R).A)
    (hspec : ∀ j i, VSpec R (v j) (v i) (d i - d j + 1) (δ j i))
    (hmc : ∀ j l, ∑ i, δ j i * δ i l + ((d j).negOnePow : ℤ) • (vAlg R).d (δ j l) = 0) :
    Data (vAlg R) (Fin n) where
  deg := d
  f i := eV R (v i)
  f_mem i := eV_mem R (v i)
  f_idem i := eV_idem R (v i)
  f_d i := eV_d R (v i)
  δ := δ
  δ_mem j i := (hspec j i).mem
  δ_left j i := (hspec j i).left
  δ_right j i := (hspec j i).right
  mc j l := hmc j l

private def mkVMap (R : Type) [CommRing R] {m n : ℕ}
    (T : Data (vAlg R) (Fin m)) (T' : Data (vAlg R) (Fin n))
    (v : Fin m → Fin 8) (v' : Fin n → Fin 8)
    (hv : ∀ i, T.f i = eV R (v i)) (hv' : ∀ j, T'.f j = eV R (v' j))
    (φ : Fin n → Fin m → (vAlg R).A)
    (hspec : ∀ j i, VSpec R (v' j) (v i) (T.deg i - T'.deg j) (φ j i))
    (hch : ∀ j l, ∑ i, T'.δ j i * φ i l + ((T'.deg j).negOnePow : ℤ) • (vAlg R).d (φ j l) =
      ∑ i, φ j i * T.δ i l) : MapData T T' where
  φ := φ
  mem j i := (hspec j i).mem
  left j i := by rw [hv']; exact (hspec j i).left
  right j i := by rw [hv]; exact (hspec j i).right
  chain := hch

private lemma testV_acyclic (R : Type) [CommRing R] (k : Fin 10 ⊕ Fin 2) :
    IsAcyclic (push (p1LocVHom R true)
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k))) :=
  @isAcyclic_of_drinTest R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)
    (p1TestsV R true) k

private lemma p1V_d_c0' {R : Type} [CommRing R] {a b : P1V true} {x : PA R} (hx : Closed0 R a b x) :
    (vAlg R).d (p1V R x) = 0 := by rw [p1V_d, hx.closed, p1V_zero]

private lemma p1V_eq_p1LocVHom {R : Type} [CommRing R] (x : PA R) :
    (p1LocVHom R true).toAlgebraHom x = p1V R x := rfl

private lemma vSpec_eV (R : Type) [CommRing R] (a : Fin 8) : VSpec R a a 0 (eV R a) :=
  ⟨eV_idem R a, eV_idem R a, eV_mem R a⟩

private lemma p1V_vertexIdem {R : Type} [CommRing R] (a : Fin 8) :
    p1V R (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) a) = eV R a := rfl

private lemma np_0 : ((0 : ℤ).negOnePow : ℤ) = 1 := rfl
private lemma np_1 : ((1 : ℤ).negOnePow : ℤ) = -1 := rfl
private lemma np_2 : ((2 : ℤ).negOnePow : ℤ) = 1 := rfl
private lemma np_m1 : (((-1 : ℤ)).negOnePow : ℤ) = -1 := rfl
private lemma np_m2 : (((-2 : ℤ)).negOnePow : ℤ) = 1 := rfl
private lemma np_m3 : (((-3 : ℤ)).negOnePow : ℤ) = -1 := rfl

/-- `eV` left/right absorption helpers for `p1V`. -/
private lemma eV_mul_spec {R : Type} [CommRing R] {a b : Fin 8} {d : ℤ} {x : (vAlg R).A}
    (hx : VSpec R a b d x) : eV R a * x = x := hx.left
private lemma spec_mul_eV {R : Type} [CommRing R] {a b : Fin 8} {d : ℤ} {x : (vAlg R).A}
    (hx : VSpec R a b d x) : x * eV R b = x := hx.right

/-- 3-vertex fork `4, 6 --(t * f, g)--> 7` in `vAlg R` (degrees `0, 0, -1`). -/
private def mkForkTV (R : Type) [CommRing R] (f g : PA R)
    (hf : Closed0 R 5 7 f) (hg : Closed0 R 6 7 g) : Data (vAlg R) (Fin 3) :=
  mkVCol R 3 ![4, 6, 7] ![0, 0, -1]
    (fun j i ↦ match j.1, i.1 with
      | 0, 2 => p1V R (at_ R * f)
      | 1, 2 => p1V R g
      | _, _ => 0)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;>
        first | exact VSpec.zero | exact VSpec.ofC0 ((c0_t R).mul hf) | exact VSpec.ofC0 hg)
    (fun j l ↦ by
      fin_cases j <;> fin_cases l <;>
        simp [Fin.sum_univ_three, p1V_d_c0' ((c0_t R).mul hf), p1V_d_c0' hg, vd_zero])

private lemma sum_fin8 {M : Type*} [AddCommMonoid M] (f : Fin 8 → M) :
    ∑ i : Fin 8, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
      f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ +
      f ⟨6, by decide⟩ + f ⟨7, by decide⟩ := by
  rw [Fin.sum_univ_eight]; rfl

private lemma sum_fin9 {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i : Fin 9, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
      f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ +
      f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + f ⟨8, by decide⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl

set_option maxHeartbeats 600000 in
/-- Acyclicity of `mkForkTV` from the corresponding `H`-fork (`mkFork3 5 6 7 f g`) and `TInv`. -/
private lemma mkForkTV_acyclic (R : Type) [CommRing R] (f g : PA R)
    (hf : Closed0 R 5 7 f) (hg : Closed0 R 6 7 g)
    (hH : IsAcyclic (push (p1LocVHom R true)
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver true) (p1QD R true)
        (mkFork3 R 5 6 7 f g hf hg)))) :
    IsAcyclic (mkForkTV R f g hf hg) := by
  let TH := mkVCol R 3 ![5, 6, 7] ![0, 0, -1]
    (fun j i ↦ match j.1, i.1 with | 0, 2 => p1V R f | 1, 2 => p1V R g | _, _ => 0)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;>
        first | exact VSpec.zero | exact VSpec.ofC0 hf | exact VSpec.ofC0 hg)
    (fun j l ↦ by fin_cases j <;> fin_cases l <;> simp [Fin.sum_univ_three, p1V_d_c0' hf, p1V_d_c0' hg, vd_zero])
  have hTH : IsAcyclic TH := isAcyclic_of_congr (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R) hH
  let F : MapData TH (mkForkTV R f g hf hg) := mkVMap R TH (mkForkTV R f g hf hg)
    ![5, 6, 7] ![4, 6, 7] (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun j i ↦ match j.1, i.1 with | 0, 0 => p1V R (at_ R) | 1, 1 => eV R 6 | 2, 2 => eV R 7 | _, _ => 0)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;>
        first | exact VSpec.zero | exact VSpec.ofC0 (c0_t R) | exact vSpec_eV R _)
    (fun j l ↦ by
      have h1 : p1V R f * eV R 7 = p1V R f := (VSpec.ofC0 hf).right
      have h2 : p1V R g * eV R 7 = p1V R g := (VSpec.ofC0 hg).right
      have h3 : eV R 6 * p1V R g = p1V R g := (VSpec.ofC0 hg).left
      fin_cases j <;> fin_cases l <;>
        simp [Fin.sum_univ_three, TH, mkForkTV, mkVCol, p1V_d_c0' (c0_t R), eV_d, vd_zero,
          mul_assoc, h1, h2, h3, p1V_mul])
  let p : Fin 3 ⊕ Fin 3 → Bool | .inl 0 | .inr 0 => true | _ => false
  have hp : ∀ j i, p i = true → ¬ p j = true → (cone F).δ j i = 0 := by
    intro j i hi hj
    have h0 : i = .inl 0 ∨ i = .inr 0 := by
      rcases i with ⟨i, h⟩ | ⟨i, h⟩ <;> match i with
        | 0 => simp [Fin.mk_zero] | 1 => cases hi | 2 => cases hi
    have h1 : j = .inl 1 ∨ j = .inl 2 ∨ j = .inr 1 ∨ j = .inr 2 := by
      rcases j with ⟨j, h⟩ | ⟨j, h⟩ <;> match j with
        | 0 => exact absurd rfl hj | 1 => simp | 2 => simp
    rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl | rfl | rfl <;>
      first | rfl | exact neg_zero
  refine isAcyclic_target_of_cone F hTH (isAcyclic_of_split (cone F) (fun x ↦ p x = true) hp ?_ ?_)
  · let eT : Fin 2 ≃ { x : Fin 3 ⊕ Fin 3 // p x = true } :=
      { toFun := fun k ↦ if k = 0 then ⟨.inl 0, rfl⟩ else ⟨.inr 0, rfl⟩
        invFun := fun ⟨x, _⟩ ↦ match x with | .inl 0 => 0 | _ => 1
        left_inv := fun k ↦ by fin_cases k <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by rcases x with a | a <;> fin_cases a <;> first | (simp [p] at hx; done) | rfl }
    refine isAcyclic_of_reindex_t eT (isAcyclic_of_congr
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i ↦ by fin_cases i <;> rfl)
      (fun j i ↦ by fin_cases j <;> fin_cases i <;>
        first | rfl | exact p1V_zero R | exact (p1V_zero R).trans neg_zero.symm)
      (testV_acyclic R (.inl 0)))
  · let eQ : Fin 2 ⊕ Fin 2 ≃ { x : Fin 3 ⊕ Fin 3 // ¬ p x = true } :=
      { toFun := fun | .inl 0 => ⟨.inl 1, by decide⟩ | .inl 1 => ⟨.inl 2, by decide⟩
                     | .inr 0 => ⟨.inr 1, by decide⟩ | .inr 1 => ⟨.inr 2, by decide⟩
        invFun := fun ⟨x, _⟩ ↦ match x with
          | .inl 1 => .inl 0 | .inl 2 => .inl 1 | .inr 1 => .inr 0 | _ => .inr 1
        left_inv := fun x ↦ by rcases x with a | a <;> fin_cases a <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by rcases x with a | a <;> fin_cases a <;> first | (simp [p] at hx; done) | rfl }
    exact isAcyclic_pairMatch_equiv (quotBy (cone F) _ hp) eQ (fun _ ↦ 1)
      (fun a ↦ by fin_cases a <;> rfl) (fun a ↦ by fin_cases a <;> rfl)
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
      (fun a b ↦ by
        fin_cases a <;> fin_cases b <;>
          first | exact (one_zsmul _).symm | rfl)

private lemma q1ZeroE_acyclic (R : Type) [CommRing R] :
    IsAcyclic (mkForkTV R (aq1 R 0 * xQ R) (yQ R) ((c0_aq1 R 0).mul (c0_xQ R)) (c0_yQ R)) :=
  mkForkTV_acyclic R _ _ _ _ (testV_acyclic R (.inl 3))

private lemma q0InfE_acyclic (R : Type) [CommRing R] :
    IsAcyclic (mkForkTV R (aq0 R 2 * yQ R) (xQ R) ((c0_aq0 R 2).mul (c0_yQ R)) (c0_xQ R)) :=
  mkForkTV_acyclic R _ _ _ _ (testV_acyclic R (.inl 4))

private lemma p0ZeroV_acyclic (R : Type) [CommRing R] :
    IsAcyclic (mkVCol R 3 ![0, 1, 4] ![1, 0, -1]
      (fun j i ↦ match j.1, i.1 with
        | 0, 1 => p1V R (yP R) | 1, 2 => p1V R (pa0 R) | 0, 2 => p1V R (spa0 R) | _, _ => 0)
      (fun j i ↦ by
        fin_cases j <;> fin_cases i <;>
          first | exact VSpec.zero | exact VSpec.ofC0 (c0_yP R) | exact VSpec.ofC0 (c0_pa0 R)
                | exact VSpec.ofHS (hs_spa0 R))
      (fun j l ↦ by
        fin_cases j <;> fin_cases l <;>
          simp [Fin.sum_univ_three, p1V_d_c0' (c0_yP R), p1V_d_c0' (c0_pa0 R), p1V_d, dP1_spa0,
            p1V_mul, vd_zero])) :=
  isAcyclic_of_congr (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R)
    (testV_acyclic R (.inl 1))

private lemma d_t_qR {R : Type} [CommRing R] (w : Fin 2) (k : Fin 2) :
    (vAlg R).d (p1V R (at_ R * pA (withPin := true) R (.qR w k) rfl)) =
      p1V R (at_ R) * p1V R (pA (withPin := true) R (.q w k.castSucc) rfl) * p1V R (yQ R) -
      p1V R (at_ R) * p1V R (pA (withPin := true) R (.q w k.succ) rfl) * p1V R (xQ R) := by
  rw [p1V_d, dp_c0_m R (c0_t R), dp_pA]
  fin_cases k <;> simp only [p1LabelBoundary, p1V_sub, p1V_mul, mul_sub, mul_assoc] <;> rfl

private lemma d_t_aq0R {R : Type} [CommRing R] (k : Fin 2) :
    (vAlg R).d (p1V R (at_ R * aq0R R k)) =
      p1V R (at_ R) * p1V R (aq0 R k.castSucc) * p1V R (yQ R) -
      p1V R (at_ R) * p1V R (aq0 R k.succ) * p1V R (xQ R) := d_t_qR 0 k

private lemma d_t_aq1R {R : Type} [CommRing R] (k : Fin 2) :
    (vAlg R).d (p1V R (at_ R * aq1R R k)) =
      p1V R (at_ R) * p1V R (aq1 R k.castSucc) * p1V R (yQ R) -
      p1V R (at_ R) * p1V R (aq1 R k.succ) * p1V R (xQ R) := d_t_qR 1 k

/-- Transfer `succC1_acyclic R true` from `p1LocU R true` to `vAlg R := p1LocV R true`. -/
private lemma succC1_acyclic_V (R : Type) [CommRing R] :
    IsAcyclic (push (p1LocVHom R true) (succC1Data R true)) := by
  have hU := succC1_acyclic R true
  have hw : ∀ j i : Fin 8, (push (p1LocUHom R true) (succC1Data R true)).δ j i ≠ 0 → j.1 < i.1 := by
    intro j i hne
    by_contra hge
    apply hne
    change (p1LocUHom R true).toAlgebraHom _ = 0
    have h0 : (succC1Data R true).δ j i = 0 := by
      fin_cases j <;> fin_cases i <;> first | (simp at hge; done) | rfl
    rw [h0, map_zero]
  have hcomp : ∀ x : (p1Alg R true).A,
      (p1LocUVHom R true).toAlgebraHom ((p1LocUHom R true).toAlgebraHom x) =
        (p1LocVHom R true).toAlgebraHom x := fun x ↦ by
    unfold p1LocUVHom p1LocUHom
    exact @DrinSolution.incl R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10)
      (p1TestsU R true) (p1LocV R true) (p1LocVHom R true) _ x
  exact isAcyclic_of_congr (fun i ↦ by rfl) (fun i ↦ hcomp _) (fun j i ↦ hcomp _)
    (isAcyclic_push_of_weighted (p1LocUVHom R true) (push (p1LocUHom R true) (succC1Data R true))
      Fin.val hw hU)

/-- Degree map for `predG0Data` and `predS8Data`. -/
def predG0Deg (i : Fin 8) : ℤ :=
  match i.1 with | 0 => 1 | 1 | 2 | 3 | 4 => 0 | 5 | 6 => -1 | _ => -2

/-- Degree map for `predS9Data`. -/
def predS9Deg (i : Fin 9) : ℤ :=
  match i.1 with | 0 => 1 | 1 | 2 | 3 => 0 | 4 | 5 | 6 => -1 | _ => -2

set_option maxHeartbeats 600000 in
/-- 8-vertex graph complex `predG0Data` (`P₁ → E⁴ → fib(Q₀² → Q₁)`) over `vAlg R`. -/
private def predG0Data (R : Type) [CommRing R] : Data (vAlg R) (Fin 8) :=
  mkVCol R 8 ![1, 4, 4, 4, 4, 6, 6, 7] predG0Deg
    (fun j i ↦ match j.1, i.1 with
      | 0, 1 => -p1V R (pa0 R) | 0, 2 => -p1V R (pa1 R)
      | 0, 3 => -p1V R (pb0 R) | 0, 4 => -p1V R (pb1 R)
      | 1, 5 => p1V R (at_ R * aq0 R 1) | 2, 5 => p1V R (at_ R * aq0 R 2)
      | 3, 5 => p1V R (at_ R * aq1 R 1) | 4, 5 => p1V R (at_ R * aq1 R 2)
      | 1, 6 => -p1V R (at_ R * aq0 R 0) | 2, 6 => -p1V R (at_ R * aq0 R 1)
      | 3, 6 => -p1V R (at_ R * aq1 R 0) | 4, 6 => -p1V R (at_ R * aq1 R 1)
      | 1, 7 => p1V R (at_ R * aq0R R 0) | 2, 7 => p1V R (at_ R * aq0R R 1)
      | 3, 7 => p1V R (at_ R * aq1R R 0) | 4, 7 => p1V R (at_ R * aq1R R 1)
      | 5, 7 => p1V R (xQ R) | 6, 7 => p1V R (yQ R)
      | 0, 5 => -p1V R (qpK2 R) | 0, 6 => p1V R (qpK1 R) | 0, 7 => -p1V R (qp12 R)
      | _, _ => 0)
    (fun j i ↦ by
      have ht := c0_t (withPin := true) R
      rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
      · exact (VSpec.ofC0 (c0_pa0 R)).neg
      · exact (VSpec.ofC0 (c0_pa1 R)).neg
      · exact (VSpec.ofC0 (c0_pb0 R)).neg
      · exact (VSpec.ofC0 (c0_pb1 R)).neg
      · exact VSpec.ofC0 (ht.mul (c0_aq0 R 1))
      · exact VSpec.ofC0 (ht.mul (c0_aq0 R 2))
      · exact VSpec.ofC0 (ht.mul (c0_aq1 R 1))
      · exact VSpec.ofC0 (ht.mul (c0_aq1 R 2))
      · exact (VSpec.ofC0 (ht.mul (c0_aq0 R 0))).neg
      · exact (VSpec.ofC0 (ht.mul (c0_aq0 R 1))).neg
      · exact (VSpec.ofC0 (ht.mul (c0_aq1 R 0))).neg
      · exact (VSpec.ofC0 (ht.mul (c0_aq1 R 1))).neg
      · exact VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl))
      · exact VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl))
      · exact VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl))
      · exact VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl))
      · exact VSpec.ofC0 (c0_xQ R)
      · exact VSpec.ofC0 (c0_yQ R)
      · exact (VSpec.ofHS (hs_qpK2 R)).neg
      · exact VSpec.ofHS (hs_qpK1 R)
      · exact (VSpec.ofHS (hs_qp12 R)).neg
      · exact VSpec.zero)
    (fun j l ↦ by
      have ht := c0_t (withPin := true) R
      fin_cases j <;> fin_cases l <;>
        (simp only [sum_fin8, predG0Deg, zero_mul, mul_zero, add_zero, zero_add, vd_zero, vd_neg,
          smul_zero, neg_zero, np_0, np_1, np_m1, np_m2, one_zsmul, neg_one_zsmul, neg_neg,
          p1V_d_c0' (c0_pa0 R), p1V_d_c0' (c0_pa1 R), p1V_d_c0' (c0_pb0 R), p1V_d_c0' (c0_pb1 R),
          p1V_d_c0' (ht.mul (c0_aq0 R _)), p1V_d_c0' (ht.mul (c0_aq1 R _)),
          p1V_d_c0' (c0_xQ R), p1V_d_c0' (c0_yQ R), neg_mul, mul_neg] <;>
         first
          | rfl
          | (rw [p1V_d, d_qpK2]; simp only [p1V_add, p1V_mul, mul_assoc]; abel)
          | (rw [p1V_d, d_qpK1]; simp only [p1V_add, p1V_mul, mul_assoc]; abel)
          | (rw [p1V_d, d_qp12]; simp only [p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel)
          | (rw [d_t_aq0R]; simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one,
              Fin.succ_one_eq_two, p1V_mul, mul_assoc]; abel)
          | (rw [d_t_aq1R]; simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one,
              Fin.succ_one_eq_two, p1V_mul, mul_assoc]; abel)))

private lemma predG0_delta (R : Type) [CommRing R] (j i : Fin 8) :
    (predG0Data R).δ j i = match j.1, i.1 with
      | 0, 1 => -p1V R (pa0 R) | 0, 2 => -p1V R (pa1 R)
      | 0, 3 => -p1V R (pb0 R) | 0, 4 => -p1V R (pb1 R)
      | 1, 5 => p1V R (at_ R * aq0 R 1) | 2, 5 => p1V R (at_ R * aq0 R 2)
      | 3, 5 => p1V R (at_ R * aq1 R 1) | 4, 5 => p1V R (at_ R * aq1 R 2)
      | 1, 6 => -p1V R (at_ R * aq0 R 0) | 2, 6 => -p1V R (at_ R * aq0 R 1)
      | 3, 6 => -p1V R (at_ R * aq1 R 0) | 4, 6 => -p1V R (at_ R * aq1 R 1)
      | 1, 7 => p1V R (at_ R * aq0R R 0) | 2, 7 => p1V R (at_ R * aq0R R 1)
      | 3, 7 => p1V R (at_ R * aq1R R 0) | 4, 7 => p1V R (at_ R * aq1R R 1)
      | 5, 7 => p1V R (xQ R) | 6, 7 => p1V R (yQ R)
      | 0, 5 => -p1V R (qpK2 R) | 0, 6 => p1V R (qpK1 R) | 0, 7 => -p1V R (qp12 R)
      | _, _ => 0 := rfl

private lemma predG0_deg (R : Type) [CommRing R] (i : Fin 8) :
    (predG0Data R).deg i = predG0Deg i := rfl

private lemma succC1_delta (R : Type) [CommRing R] (j i : Fin 8) :
    (succC1Data R true).δ j i = match j.1, i.1 with
      | 0, 1 => -(pa0 R) | 0, 2 => -(pa1 R) | 0, 5 => -(pb0 R) | 0, 6 => -(pb1 R)
      | 0, 7 => succH0_r1q_r R
      | 1, 7 => -(at_ R * aq0 R 0 * yQ R) | 2, 7 => -(at_ R * aq0 R 1 * yQ R)
      | 3, 7 => -(at_ R * aq0 R 2 * yQ R) | 4, 7 => -(at_ R * aq1 R 0 * xQ R)
      | 5, 7 => -(at_ R * aq1 R 1 * xQ R) | 6, 7 => -(at_ R * aq1 R 2 * xQ R)
      | _, _ => 0 := rfl

private lemma p1V_succC1_delta (R : Type) [CommRing R] (j i : Fin 8) :
    (p1LocVHom R true).toAlgebraHom ((succC1Data R true).δ j i) = match j.1, i.1 with
      | 0, 1 => -p1V R (pa0 R) | 0, 2 => -p1V R (pa1 R) | 0, 5 => -p1V R (pb0 R) | 0, 6 => -p1V R (pb1 R)
      | 0, 7 => p1V R (succH0_r1q_r R)
      | 1, 7 => -p1V R (at_ R * aq0 R 0 * yQ R) | 2, 7 => -p1V R (at_ R * aq0 R 1 * yQ R)
      | 3, 7 => -p1V R (at_ R * aq0 R 2 * yQ R) | 4, 7 => -p1V R (at_ R * aq1 R 0 * xQ R)
      | 5, 7 => -p1V R (at_ R * aq1 R 1 * xQ R) | 6, 7 => -p1V R (at_ R * aq1 R 2 * xQ R)
      | _, _ => 0 := by
  fin_cases j <;> fin_cases i <;>
    (rw [succC1_delta]; first | exact map_neg _ _ | exact map_zero _ | rfl)

private def c1VData (R : Type) [CommRing R] : Data (vAlg R) (Fin 8) :=
  mkVCol R 8 ![1, 4, 4, 4, 4, 4, 4, 7] ![0, -1, -1, -1, -1, -1, -1, -2]
    (fun j i ↦ match j.1, i.1 with
      | 0, 1 => -p1V R (pa0 R) | 0, 2 => -p1V R (pa1 R) | 0, 5 => -p1V R (pb0 R) | 0, 6 => -p1V R (pb1 R)
      | 0, 7 => p1V R (succH0_r1q_r R)
      | 1, 7 => -p1V R (at_ R * aq0 R 0 * yQ R) | 2, 7 => -p1V R (at_ R * aq0 R 1 * yQ R)
      | 3, 7 => -p1V R (at_ R * aq0 R 2 * yQ R) | 4, 7 => -p1V R (at_ R * aq1 R 0 * xQ R)
      | 5, 7 => -p1V R (at_ R * aq1 R 1 * xQ R) | 6, 7 => -p1V R (at_ R * aq1 R 2 * xQ R)
      | _, _ => 0)
    (fun j i ↦ ⟨
      by rw [← p1V_succC1_delta, ← p1V_vertexIdem]; exact (push (p1LocVHom R true) (succC1Data R true)).δ_left j i,
      by rw [← p1V_succC1_delta, ← p1V_vertexIdem]; exact (push (p1LocVHom R true) (succC1Data R true)).δ_right j i,
      by rw [← p1V_succC1_delta]; exact (push (p1LocVHom R true) (succC1Data R true)).δ_mem j i⟩)
    (fun j l ↦ by simp_rw [← p1V_succC1_delta]; exact (push (p1LocVHom R true) (succC1Data R true)).mc j l)

private lemma c1V_delta (R : Type) [CommRing R] (j i : Fin 8) :
    (c1VData R).δ j i = match j.1, i.1 with
      | 0, 1 => -p1V R (pa0 R) | 0, 2 => -p1V R (pa1 R) | 0, 5 => -p1V R (pb0 R) | 0, 6 => -p1V R (pb1 R)
      | 0, 7 => p1V R (succH0_r1q_r R)
      | 1, 7 => -p1V R (at_ R * aq0 R 0 * yQ R) | 2, 7 => -p1V R (at_ R * aq0 R 1 * yQ R)
      | 3, 7 => -p1V R (at_ R * aq0 R 2 * yQ R) | 4, 7 => -p1V R (at_ R * aq1 R 0 * xQ R)
      | 5, 7 => -p1V R (at_ R * aq1 R 1 * xQ R) | 6, 7 => -p1V R (at_ R * aq1 R 2 * xQ R)
      | _, _ => 0 := rfl

set_option maxHeartbeats 1200000 in
private def mapFC1V (R : Type) [CommRing R] : MapData (c1VData R) (shift (predG0Data R) (-1)) :=
  let ht := c0_t (withPin := true) R
  mkVMap R (c1VData R) (shift (predG0Data R) (-1)) ![1, 4, 4, 4, 4, 4, 4, 7] ![1, 4, 4, 4, 4, 6, 6, 7]
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun j i ↦ match j.1, i.1 with
      | 0, 0 => eV R 1
      | 1, 1 | 2, 2 | 3, 5 | 4, 6 => -eV R 4
      | 6, 7 => p1V R (yQ R)
      | 3, 7 => p1V R (at_ R * aq1R R 0) | 4, 7 => p1V R (at_ R * aq1R R 1)
      | _, _ => 0)
    (fun j i ↦ by
      rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
      · exact vSpec_eV R 1
      · exact (vSpec_eV R 4).neg
      · exact (vSpec_eV R 4).neg
      · exact (vSpec_eV R 4).neg
      · exact (vSpec_eV R 4).neg
      · exact VSpec.ofC0 (c0_yQ R)
      · exact VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl))
      · exact VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl))
      · exact VSpec.zero)
    (fun j l ↦ by
      have h_id_pa0 : eV R 1 * p1V R (pa0 R) = p1V R (pa0 R) := (VSpec.ofC0 (c0_pa0 R)).left
      have h_id_pa1 : eV R 1 * p1V R (pa1 R) = p1V R (pa1 R) := (VSpec.ofC0 (c0_pa1 R)).left
      have h_id_pb0 : eV R 1 * p1V R (pb0 R) = p1V R (pb0 R) := (VSpec.ofC0 (c0_pb0 R)).left
      have h_id_pb1 : eV R 1 * p1V R (pb1 R) = p1V R (pb1 R) := (VSpec.ofC0 (c0_pb1 R)).left
      have h_pa0_e : p1V R (pa0 R) * eV R 4 = p1V R (pa0 R) := (VSpec.ofC0 (c0_pa0 R)).right
      have h_pa1_e : p1V R (pa1 R) * eV R 4 = p1V R (pa1 R) := (VSpec.ofC0 (c0_pa1 R)).right
      have h_pb0_e : p1V R (pb0 R) * eV R 4 = p1V R (pb0 R) := (VSpec.ofC0 (c0_pb0 R)).right
      have h_pb1_e : p1V R (pb1 R) * eV R 4 = p1V R (pb1 R) := (VSpec.ofC0 (c0_pb1 R)).right
      have h_e4_q0 : ∀ k : Fin 3, eV R 4 * p1V R (at_ R * aq0 R k * yQ R) = p1V R (at_ R * aq0 R k * yQ R) :=
        fun k ↦ (VSpec.ofC0 ((ht.mul (c0_aq0 R k)).mul (c0_yQ R))).left
      have h_e4_q1 : ∀ k : Fin 3, eV R 4 * p1V R (at_ R * aq1 R k * xQ R) = p1V R (at_ R * aq1 R k * xQ R) :=
        fun k ↦ (VSpec.ofC0 ((ht.mul (c0_aq1 R k)).mul (c0_xQ R))).left
      have h_e1_r1q : eV R 1 * p1V R (succH0_r1q_r R) = p1V R (succH0_r1q_r R) :=
        (VSpec.ofHS (hs_succH0_r1q_r R)).left
      fin_cases j <;> fin_cases l <;>
        (simp only [sum_fin8, shift, predG0_delta, predG0_deg, predG0Deg, c1V_delta,
          np_0, np_1, np_m1, np_m2, np_m3,
          Int.reduceAdd, Int.reduceSub, Int.reduceNeg, one_zsmul, neg_one_zsmul,
          zero_mul, mul_zero, add_zero, zero_add, neg_zero, smul_zero, vd_zero, vd_neg, eV_d,
          p1V_d_c0' (c0_yQ R), neg_mul, mul_neg, neg_neg] <;>
         (try simp only [h_id_pa0, h_id_pa1, h_id_pb0, h_id_pb1, h_pa0_e, h_pa1_e, h_pb0_e, h_pb1_e,
            h_e4_q0, h_e4_q1, h_e1_r1q]) <;>
         first
          | rfl
          | (simp only [p1V_mul, mul_assoc]; done)
          | (rw [d_t_aq1R]; simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one,
              Fin.succ_one_eq_two, p1V_mul, mul_assoc]; abel)
          | (simp only [succH0_r1q_r, qpK1, p1V_add, p1V_sub, p1V_neg, p1V_mul,
              add_mul, sub_mul, neg_mul, mul_assoc]; abel)))

private lemma mapFC1V_phi (R : Type) [CommRing R] (j i : Fin 8) :
    (mapFC1V R).φ j i = match j.1, i.1 with
      | 0, 0 => eV R 1
      | 1, 1 | 2, 2 | 3, 5 | 4, 6 => -eV R 4
      | 6, 7 => p1V R (yQ R)
      | 3, 7 => p1V R (at_ R * aq1R R 0) | 4, 7 => p1V R (at_ R * aq1R R 1)
      | _, _ => 0 := rfl

set_option maxHeartbeats 1200000 in
/-- `predG0Data` is acyclic over `vAlg R`, deduced from `succC1_acyclic_V` via `mapFC1V`. -/
private theorem predG0_acyclic (R : Type) [CommRing R] : IsAcyclic (predG0Data R) := by
  let C1V := c1VData R
  let G0s := shift (predG0Data R) (-1)
  let F := mapFC1V R
  have ht := c0_t (withPin := true) R
  have hC1 : IsAcyclic C1V := isAcyclic_of_congr (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> exact p1V_vertexIdem _)
    (fun j i ↦ p1V_succC1_delta R j i) (succC1_acyclic_V R)
  refine isAcyclic_of_shift_t (-1) (isAcyclic_target_of_cone F hC1 ?_)
  let isSub : Fin 8 ⊕ Fin 8 → Bool
    | .inl j => j.1 ≤ 4
    | .inr i => i.1 ≤ 2 ∨ i.1 = 5 ∨ i.1 = 6
  have hp : ∀ j i, isSub i = true → ¬ isSub j = true → (cone F).δ j i = 0 := by
    rintro (j | j) (i | i) hi hj
    · rw [cone_inl_inl]; change ((-1 : ℤ).negOnePow : ℤ) • (predG0Data R).δ j i = 0
      fin_cases j <;> first | exact absurd rfl hj |
        (fin_cases i <;> first | exact absurd hi (by decide) | (rw [predG0_delta]; exact smul_zero _))
    · rw [cone_inl_inr]; dsimp only [F]; rw [mapFC1V_phi]
      fin_cases j <;> first | exact absurd rfl hj |
        (fin_cases i <;> first | exact absurd hi (by decide) | rfl)
    · rfl
    · rw [cone_inr_inr, c1V_delta]
      fin_cases j <;> first | exact absurd rfl hj |
        (fin_cases i <;> first | exact absurd hi (by decide) | exact neg_zero)
  refine isAcyclic_of_split (cone F) (fun x ↦ isSub x = true) hp ?_ ?_
  · let eS : Fin 5 ⊕ Fin 5 ≃ { x : Fin 8 ⊕ Fin 8 // isSub x = true } :=
      { toFun := fun | .inl 0 => ⟨.inl 0, rfl⟩ | .inl 1 => ⟨.inl 1, rfl⟩ | .inl 2 => ⟨.inl 2, rfl⟩
                     | .inl 3 => ⟨.inl 3, rfl⟩ | .inl 4 => ⟨.inl 4, rfl⟩
                     | .inr 0 => ⟨.inr 0, rfl⟩ | .inr 1 => ⟨.inr 1, rfl⟩ | .inr 2 => ⟨.inr 2, rfl⟩
                     | .inr 3 => ⟨.inr 5, rfl⟩ | .inr 4 => ⟨.inr 6, rfl⟩
        invFun := fun ⟨x, _⟩ ↦ match x with
          | .inl 0 => .inl 0 | .inl 1 => .inl 1 | .inl 2 => .inl 2 | .inl 3 => .inl 3 | .inl 4 => .inl 4
          | .inr 0 => .inr 0 | .inr 1 => .inr 1 | .inr 2 => .inr 2 | .inr 5 => .inr 3 | _ => .inr 4
        left_inv := fun x ↦ by rcases x with a | a <;> fin_cases a <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by rcases x with a | a <;> fin_cases a <;> first | (simp [isSub] at hx; done) | rfl }
    exact isAcyclic_pairMatch_equiv (subBy (cone F) _ hp) eS (fun a ↦ if a.1 = 0 then 1 else -1)
      (fun a ↦ by fin_cases a <;> rfl) (fun a ↦ by fin_cases a <;> rfl)
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> first | rfl | exact (one_zsmul _).symm | exact (neg_one_zsmul _).symm)
  · let e6 : Fin 6 ≃ { x : Fin 8 ⊕ Fin 8 // ¬ isSub x = true } :=
      { toFun := fun k ↦ match k.1 with
          | 0 => ⟨.inl ⟨5, by decide⟩, by decide⟩ | 1 => ⟨.inl ⟨6, by decide⟩, by decide⟩ | 2 => ⟨.inl ⟨7, by decide⟩, by decide⟩
          | 3 => ⟨.inr ⟨3, by decide⟩, by decide⟩ | 4 => ⟨.inr ⟨4, by decide⟩, by decide⟩ | _ => ⟨.inr ⟨7, by decide⟩, by decide⟩
        invFun := fun ⟨x, _⟩ ↦ match x with
          | .inl 5 => 0 | .inl 6 => 1 | .inl 7 => 2 | .inr 3 => 3 | .inr 4 => 4 | _ => 5
        left_inv := fun k ↦ by fin_cases k <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by rcases x with a | a <;> fin_cases a <;> first | (simp [isSub] at hx; done) | rfl }
    let Q6 := reindex (quotBy (cone F) _ hp) e6
    have hu : VSpec R 4 6 0 (-p1V R (at_ R * aq0 R 2)) := (VSpec.ofC0 (ht.mul (c0_aq0 R 2))).neg
    have hdu : (vAlg R).d (-p1V R (at_ R * aq0 R 2)) = 0 := by rw [vd_neg, p1V_d_c0' (ht.mul (c0_aq0 R 2)), neg_zero]
    have hcol : ∀ j : Fin 6, Q6.δ j ⟨3, by decide⟩ = 0 := fun j ↦ by
      fin_cases j <;> first | rfl | (change -(c1VData R).δ _ _ = 0; rw [c1V_delta]; exact neg_zero)
    have hdegQ : Q6.deg ⟨3, by decide⟩ = Q6.deg ⟨1, by decide⟩ := rfl
    have hfu : Q6.f ⟨3, by decide⟩ * (-p1V R (at_ R * aq0 R 2)) = -p1V R (at_ R * aq0 R 2) := by
      rw [show Q6.f ⟨3, by decide⟩ = eV R 4 from rfl]; exact hu.left
    let E6 := elemRowZeroCol Q6 ⟨3, by decide⟩ ⟨1, by decide⟩ hdegQ hcol (-p1V R (at_ R * aq0 R 2)) hu.mem hdu hfu
    refine isAcyclic_of_reindex_t e6
      (isAcyclic_of_elemRowZeroCol' Q6 ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide) hdegQ hcol _ hu.mem hdu hfu ?_)
    let p6 : Fin 6 → Bool | 1 | 4 | 5 => true | _ => false
    have hp6 : ∀ j i, p6 i = true → ¬ p6 j = true → E6.δ j i = 0 := by
      intro j i hi hj
      fin_cases j <;> first | exact absurd rfl hj |
        (fin_cases i <;> first | exact Bool.noConfusion hi |
          (simp only [E6, elemRowZeroCol, Q6, reindex, quotBy, cone, e6, F, mapFC1V_phi, G0s, shift,
            predG0_delta, C1V, c1V_delta, mkVCol, np_m1, neg_one_zsmul, ↓reduceIte,
            Fin.isValue, Equiv.coe_fn_mk, neg_zero, add_zero, zero_add, mul_zero, neg_mul, mul_neg, neg_neg,
            p1V_mul, mul_assoc, neg_add_cancel, add_neg_cancel] <;>
           first | rfl | (rw [ite_eq_right (by decide), add_zero]) | abel))
    refine isAcyclic_of_split E6 (fun x ↦ p6 x = true) hp6 ?_ ?_
    · let eA : { x : Fin 6 // p6 x = true } ≃ Fin 3 :=
        { toFun := fun ⟨x, _⟩ ↦ match x.1 with
            | 4 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
          invFun := fun k ↦ match k.1 with | 0 => ⟨4, rfl⟩ | 1 => ⟨1, rfl⟩ | _ => ⟨5, rfl⟩
          left_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl
          right_inv := fun k ↦ by fin_cases k <;> rfl }
      exact isAcyclic_of_congr (T₁ := reindex (shift (mkForkTV R (aq1 R 0 * xQ R) (yQ R) _ _) (-2)) eA)
        (fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl)
        (fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl)
        (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
          fin_cases j <;> fin_cases i <;> first | (simp [p6] at hj; done) | (simp [p6] at hi; done) |
            (simp only [eA, E6, elemRowZeroCol, Q6, reindex, subBy, quotBy, cone, e6, F, mapFC1V_phi, G0s,
              shift, predG0_delta, C1V, c1V_delta, mkVCol, mkForkTV, np_m1, np_m2,
              one_zsmul, neg_one_zsmul, ↓reduceIte, Fin.isValue, neg_zero, add_zero, zero_add,
              mul_zero, zero_mul, neg_mul, mul_neg, neg_neg, Equiv.coe_fn_mk, p1V_mul, mul_assoc] <;>
             first | rfl | (rw [ite_eq_right (by decide), add_zero]) | abel))
        (isAcyclic_reindex eA (isAcyclic_shift (-2) (q1ZeroE_acyclic R)))
    · let eB : { x : Fin 6 // ¬ p6 x = true } ≃ Fin 3 :=
        { toFun := fun ⟨x, _⟩ ↦ match x.1 with
            | 3 => ⟨0, by decide⟩ | 0 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
          invFun := fun k ↦ match k.1 with | 0 => ⟨3, by decide⟩ | 1 => ⟨0, by decide⟩ | _ => ⟨2, by decide⟩
          left_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl
          right_inv := fun k ↦ by fin_cases k <;> rfl }
      let εB : Fin 3 → ℤˣ := fun k ↦ if k.1 = 1 then -1 else 1
      exact isAcyclic_of_congr
        (T₁ := reindex (changeSign (shift (mkForkTV R (aq0 R 2 * yQ R) (xQ R) _ _) (-2)) εB) eB)
        (fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl)
        (fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl)
        (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
          fin_cases j <;> fin_cases i <;> first | (simp [p6] at hj; done) | (simp [p6] at hi; done) |
            simp only [eB, εB, E6, elemRowZeroCol, Q6, reindex, changeSign, quotBy, cone, e6, F, mapFC1V_phi,
              G0s, shift, predG0_delta, C1V, c1V_delta, mkVCol, mkForkTV, np_m1, np_m2,
              one_zsmul, neg_one_zsmul, Units.val_one, Units.val_neg, Units.val_mul, mul_one, one_mul,
              Nat.reduceEqDiff, ↓reduceIte, Fin.isValue, neg_zero, add_zero, zero_add, mul_zero, zero_mul,
              neg_mul, mul_neg, neg_neg, Equiv.coe_fn_mk, p1V_mul, mul_assoc] <;>
            first
              | rfl
              | exact (add_zero _).symm
              | exact one_zsmul _
              | exact neg_one_zsmul _
              | (apply zsmul_1_eq; decide)
              | (apply zsmul_eval_eq; decide)
              | (apply zsmul_eval_neg; decide)
              | (rw [ite_eq_right (by decide)]; first | rfl | exact (add_zero _).symm)
              | (rw [ite_eq_left rfl]; simp only [neg_mul, mul_neg, neg_neg, p1V_mul, mul_assoc,
                   neg_add_cancel, add_neg_cancel, add_zero, zero_add]; rfl)
              | abel)
        (isAcyclic_reindex eB (isAcyclic_changeSign εB (isAcyclic_shift (-2) (q0InfE_acyclic R))))

end Helpers

/-! ## Section 2: `predS9Data` and `predS8Data` -/

section ReducedComplexes

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)

set_option maxHeartbeats 600000 in
/-- Reduced 9-vertex subquotient of `Tri1_0`: `p1y, r0a 1, r0b 0, r0b 1, r0q 0..2, r0qr 0..1`. -/
def predS9Data : Data (vAlg R) (Fin 9) :=
  mkVCol R 9 ![1, 4, 4, 4, 6, 6, 6, 7, 7] predS9Deg
    (fun j i ↦ match j.1, i.1 with
      | 0, 1 => p1V R (pa0 R) | 0, 2 => p1V R (pb0 R) | 0, 3 => p1V R (pb1 R)
      | 0, 4 => predH1Qy R D H 0 | 0, 5 => predH1Qy R D H 1 | 0, 6 => predH1Qy R D H 2
      | 0, 7 => predH1RRy R D H 0 | 0, 8 => predH1RRy R D H 1
      | 1, 4 => p1V R (at_ R * aq0 R 0) | 1, 5 => p1V R (at_ R * aq0 R 1) | 1, 6 => p1V R (at_ R * aq0 R 2)
      | 1, 7 => p1V R (at_ R * aq0R R 0) | 1, 8 => p1V R (at_ R * aq0R R 1)
      | 2, 4 => p1V R (at_ R * aq1 R 0) | 2, 5 => p1V R (at_ R * aq1 R 1) | 2, 6 => p1V R (at_ R * aq1 R 2)
      | 2, 7 => p1V R (at_ R * aq1R R 0) | 2, 8 => p1V R (at_ R * aq1R R 1)
      | 3, 4 => p1V R (at_ R * aq1 R 1) | 3, 5 => p1V R (at_ R * aq1 R 2)
      | 3, 6 => p1V R (at_ R) * D.inf.q1.h₆
      | 3, 7 => p1V R (at_ R * aq1R R 1)
      | 3, 8 => p1V R (at_ R) * D.inf.q1.h₇
      | 4, 7 => -p1V R (yQ R) | 5, 7 => p1V R (xQ R)
      | 5, 8 => -p1V R (yQ R) | 6, 8 => p1V R (xQ R)
      | _, _ => 0)
    (fun j i ↦ by
      have ht := c0_t (withPin := true) R
      rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
      · exact VSpec.ofC0 (c0_pa0 R)
      · exact VSpec.ofC0 (c0_pb0 R)
      · exact VSpec.ofC0 (c0_pb1 R)
      · exact (VSpec.ofHS (hs_qpK1 R)).sub ((D.inf.p0.h₁_spec.mul (VSpec.ofC0 (ht.mul (c0_aq0 R 1)))).cast_deg (by ring))
      · exact (VSpec.ofHS (hs_qpK2 R)).sub ((D.inf.p0.h₁_spec.mul (VSpec.ofC0 (ht.mul (c0_aq0 R 2)))).cast_deg (by ring))
      · exact H.qpInf.k₁_spec
      · exact (VSpec.ofHS (hs_qp12 R)).sub (D.inf.p0.h₁_spec.mul (VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl))))
      · exact H.qpInf.w₁_spec.neg
      · exact VSpec.ofC0 (ht.mul (c0_aq0 R 0))
      · exact VSpec.ofC0 (ht.mul (c0_aq0 R 1))
      · exact VSpec.ofC0 (ht.mul (c0_aq0 R 2))
      · exact VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl))
      · exact VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl))
      · exact VSpec.ofC0 (ht.mul (c0_aq1 R 0))
      · exact VSpec.ofC0 (ht.mul (c0_aq1 R 1))
      · exact VSpec.ofC0 (ht.mul (c0_aq1 R 2))
      · exact VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl))
      · exact VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl))
      · exact VSpec.ofC0 (ht.mul (c0_aq1 R 1))
      · exact VSpec.ofC0 (ht.mul (c0_aq1 R 2))
      · exact (VSpec.ofC0 ht).mul D.inf.q1.h₆_spec
      · exact VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl))
      · exact (VSpec.ofC0 ht).mul D.inf.q1.h₇_spec
      · exact (VSpec.ofC0 (c0_yQ R)).neg
      · exact VSpec.ofC0 (c0_xQ R)
      · exact (VSpec.ofC0 (c0_yQ R)).neg
      · exact VSpec.ofC0 (c0_xQ R)
      · exact VSpec.zero)
    (fun j l ↦ by
      have ht := c0_t (withPin := true) R
      fin_cases j <;> fin_cases l <;>
        (simp only [sum_fin9, predS9Deg, zero_mul, mul_zero, add_zero, zero_add, vd_zero, vd_neg,
          smul_zero, neg_zero, np_0, np_1, np_m1, np_m2, one_zsmul, neg_one_zsmul, neg_neg,
          p1V_d_c0' (c0_pa0 R), p1V_d_c0' (c0_pb0 R), p1V_d_c0' (c0_pb1 R),
          p1V_d_c0' (ht.mul (c0_aq0 R _)), p1V_d_c0' (ht.mul (c0_aq1 R _)),
          p1V_d_c0' (c0_xQ R), p1V_d_c0' (c0_yQ R), neg_mul, mul_neg, predH1Qy, predH1RRy] <;>
         first
          | rfl
          | (rw [vd_mul0_cl R (VSpec.ofC0 ht).mem (p1V_d_c0' ht), D.inf.q1.dh₆, mul_zero])
          | (rw [vd_mul0_cl R (VSpec.ofC0 ht).mem (p1V_d_c0' ht), D.inf.q1.dh₇];
             simp only [mul_sub, p1V_mul, mul_assoc]; abel)
          | (rw [vd_sub, p1V_d, d_qpK1, vd_mul_rcl R D.inf.p0.h₁_spec.mem (p1V_d_c0' (ht.mul (c0_aq0 R 1))),
             D.inf.p0.dh₁]; simp only [p1V_add, p1V_mul, mul_assoc]; abel)
          | (rw [vd_sub, p1V_d, d_qpK2, vd_mul_rcl R D.inf.p0.h₁_spec.mem (p1V_d_c0' (ht.mul (c0_aq0 R 2))),
             D.inf.p0.dh₁]; simp only [p1V_add, p1V_mul, mul_assoc]; abel)
          | (rw [H.qpInf.dk₁]; simp only [qpInf_pq, PQNullAt.ofPath, p1V_add, p1V_mul, mul_assoc]; abel)
          | (rw [vd_sub, p1V_d, d_qp12, vd_mul_m1 R D.inf.p0.h₁_spec.mem, D.inf.p0.dh₁, d_t_aq0R];
             simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one,
              Fin.succ_one_eq_two, p1V_add, p1V_sub, p1V_mul, add_mul, sub_mul, mul_sub, mul_assoc]; abel)
          | (rw [H.qpInf.dw₁]; simp only [qpInf_pq, PQNullAt.ofPath, p1V_add, p1V_sub, p1V_mul, sub_mul, mul_assoc]; abel)
          | (rw [d_t_aq0R]; simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one,
              Fin.succ_one_eq_two, p1V_mul, mul_assoc]; abel)
          | (rw [d_t_aq1R]; simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one,
              Fin.succ_one_eq_two, p1V_mul, mul_assoc]; abel)))

set_option maxHeartbeats 600000 in
/-- Reduced 8-vertex subquotient of `Tri1_1`: `2.p1y, r1a 2, r1b 0, r1b 1, r1b 2, r1qx, r1qy, r1qr`
(shifted by `+1` so it matches `predS9Data` with zero shift). -/
def predS8Data : Data (vAlg R) (Fin 8) :=
  mkVCol R 8 ![1, 4, 4, 4, 4, 6, 6, 7] predG0Deg
    (fun j i ↦ match j.1, i.1 with
      | 0, 1 => p1V R (pa0 R) | 0, 3 => p1V R (pb0 R) | 0, 4 => p1V R (pb1 R)
      | 0, 5 => predH1Qy R D H 1 | 0, 6 => predH1Qy R D H 2 | 0, 7 => predH1RRy R D H 1
      | 1, 5 => p1V R (at_ R * aq0 R 1) | 1, 6 => p1V R (at_ R * aq0 R 2) | 1, 7 => p1V R (at_ R * aq0R R 1)
      | 2, 5 => p1V R (at_ R * aq1 R 0) | 2, 6 => p1V R (at_ R * aq1 R 1) | 2, 7 => p1V R (at_ R * aq1R R 0)
      | 3, 5 => p1V R (at_ R * aq1 R 1) | 3, 6 => p1V R (at_ R * aq1 R 2) | 3, 7 => p1V R (at_ R * aq1R R 1)
      | 4, 5 => p1V R (at_ R * aq1 R 2) | 4, 6 => p1V R (at_ R) * D.inf.q1.h₆ | 4, 7 => p1V R (at_ R) * D.inf.q1.h₇
      | 5, 7 => -p1V R (yQ R) | 6, 7 => p1V R (xQ R)
      | _, _ => 0)
    (fun j i ↦ by
      have ht := c0_t (withPin := true) R
      rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
      · exact VSpec.ofC0 (c0_pa0 R)
      · exact VSpec.ofC0 (c0_pb0 R)
      · exact VSpec.ofC0 (c0_pb1 R)
      · exact (VSpec.ofHS (hs_qpK2 R)).sub ((D.inf.p0.h₁_spec.mul (VSpec.ofC0 (ht.mul (c0_aq0 R 2)))).cast_deg (by ring))
      · exact H.qpInf.k₁_spec
      · exact H.qpInf.w₁_spec.neg
      · exact VSpec.ofC0 (ht.mul (c0_aq0 R 1))
      · exact VSpec.ofC0 (ht.mul (c0_aq0 R 2))
      · exact VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl))
      · exact VSpec.ofC0 (ht.mul (c0_aq1 R 0))
      · exact VSpec.ofC0 (ht.mul (c0_aq1 R 1))
      · exact VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl))
      · exact VSpec.ofC0 (ht.mul (c0_aq1 R 1))
      · exact VSpec.ofC0 (ht.mul (c0_aq1 R 2))
      · exact VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl))
      · exact VSpec.ofC0 (ht.mul (c0_aq1 R 2))
      · exact (VSpec.ofC0 ht).mul D.inf.q1.h₆_spec
      · exact (VSpec.ofC0 ht).mul D.inf.q1.h₇_spec
      · exact (VSpec.ofC0 (c0_yQ R)).neg
      · exact VSpec.ofC0 (c0_xQ R)
      · exact VSpec.zero)
    (fun j l ↦ by
      have ht := c0_t (withPin := true) R
      fin_cases j <;> fin_cases l <;>
        (simp only [sum_fin8, predG0Deg, zero_mul, mul_zero, add_zero, zero_add, vd_zero, vd_neg,
          smul_zero, neg_zero, np_0, np_1, np_m1, np_m2, one_zsmul, neg_one_zsmul, neg_neg,
          p1V_d_c0' (c0_pa0 R), p1V_d_c0' (c0_pb0 R), p1V_d_c0' (c0_pb1 R),
          p1V_d_c0' (ht.mul (c0_aq0 R _)), p1V_d_c0' (ht.mul (c0_aq1 R _)),
          p1V_d_c0' (c0_xQ R), p1V_d_c0' (c0_yQ R), neg_mul, mul_neg, predH1Qy, predH1RRy] <;>
         first
          | rfl
          | (rw [vd_mul0_cl R (VSpec.ofC0 ht).mem (p1V_d_c0' ht), D.inf.q1.dh₆, mul_zero])
          | (rw [vd_mul0_cl R (VSpec.ofC0 ht).mem (p1V_d_c0' ht), D.inf.q1.dh₇];
             simp only [mul_sub, p1V_mul, mul_assoc]; abel)
          | (rw [vd_sub, p1V_d, d_qpK2, vd_mul_rcl R D.inf.p0.h₁_spec.mem (p1V_d_c0' (ht.mul (c0_aq0 R 2))),
             D.inf.p0.dh₁]; simp only [p1V_add, p1V_mul, mul_assoc]; abel)
          | (rw [H.qpInf.dk₁]; simp only [qpInf_pq, PQNullAt.ofPath, p1V_add, p1V_mul, mul_assoc]; abel)
          | (rw [H.qpInf.dw₁]; simp only [qpInf_pq, PQNullAt.ofPath, p1V_add, p1V_sub, p1V_mul, sub_mul, mul_assoc]; abel)
          | (rw [d_t_aq0R]; simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one,
              Fin.succ_one_eq_two, p1V_mul, mul_assoc]; abel)
          | (rw [d_t_aq1R]; simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one,
              Fin.succ_one_eq_two, p1V_mul, mul_assoc]; abel)))

private lemma predS9_delta (j i : Fin 9) :
    (predS9Data R D H).δ j i = match j.1, i.1 with
      | 0, 1 => p1V R (pa0 R) | 0, 2 => p1V R (pb0 R) | 0, 3 => p1V R (pb1 R)
      | 0, 4 => predH1Qy R D H 0 | 0, 5 => predH1Qy R D H 1 | 0, 6 => predH1Qy R D H 2
      | 0, 7 => predH1RRy R D H 0 | 0, 8 => predH1RRy R D H 1
      | 1, 4 => p1V R (at_ R * aq0 R 0) | 1, 5 => p1V R (at_ R * aq0 R 1) | 1, 6 => p1V R (at_ R * aq0 R 2)
      | 1, 7 => p1V R (at_ R * aq0R R 0) | 1, 8 => p1V R (at_ R * aq0R R 1)
      | 2, 4 => p1V R (at_ R * aq1 R 0) | 2, 5 => p1V R (at_ R * aq1 R 1) | 2, 6 => p1V R (at_ R * aq1 R 2)
      | 2, 7 => p1V R (at_ R * aq1R R 0) | 2, 8 => p1V R (at_ R * aq1R R 1)
      | 3, 4 => p1V R (at_ R * aq1 R 1) | 3, 5 => p1V R (at_ R * aq1 R 2)
      | 3, 6 => p1V R (at_ R) * D.inf.q1.h₆
      | 3, 7 => p1V R (at_ R * aq1R R 1)
      | 3, 8 => p1V R (at_ R) * D.inf.q1.h₇
      | 4, 7 => -p1V R (yQ R) | 5, 7 => p1V R (xQ R)
      | 5, 8 => -p1V R (yQ R) | 6, 8 => p1V R (xQ R)
      | _, _ => 0 := rfl

private lemma predS9_deg (i : Fin 9) : (predS9Data R D H).deg i = predS9Deg i := rfl

private lemma predS8_delta (j i : Fin 8) :
    (predS8Data R D H).δ j i = match j.1, i.1 with
      | 0, 1 => p1V R (pa0 R) | 0, 3 => p1V R (pb0 R) | 0, 4 => p1V R (pb1 R)
      | 0, 5 => predH1Qy R D H 1 | 0, 6 => predH1Qy R D H 2 | 0, 7 => predH1RRy R D H 1
      | 1, 5 => p1V R (at_ R * aq0 R 1) | 1, 6 => p1V R (at_ R * aq0 R 2) | 1, 7 => p1V R (at_ R * aq0R R 1)
      | 2, 5 => p1V R (at_ R * aq1 R 0) | 2, 6 => p1V R (at_ R * aq1 R 1) | 2, 7 => p1V R (at_ R * aq1R R 0)
      | 3, 5 => p1V R (at_ R * aq1 R 1) | 3, 6 => p1V R (at_ R * aq1 R 2) | 3, 7 => p1V R (at_ R * aq1R R 1)
      | 4, 5 => p1V R (at_ R * aq1 R 2) | 4, 6 => p1V R (at_ R) * D.inf.q1.h₆ | 4, 7 => p1V R (at_ R) * D.inf.q1.h₇
      | 5, 7 => -p1V R (yQ R) | 6, 7 => p1V R (xQ R)
      | _, _ => 0 := rfl

set_option maxHeartbeats 1200000 in
/-- Chain map `predG0Data → predS9Data` using `D.inf.p0.h₁`. -/
private def mapPhi0 : MapData (predG0Data R) (predS9Data R D H) :=
  let ht := c0_t (withPin := true) R
  mkVMap R (predG0Data R) (predS9Data R D H)
    ![1, 4, 4, 4, 4, 6, 6, 7] ![1, 4, 4, 4, 6, 6, 6, 7, 7] (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun j i ↦ match j.1, i.1 with
        | 0, 0 => eV R 1 | 0, 2 => D.inf.p0.h₁
        | 1, 1 => -eV R 4 | 2, 3 => -eV R 4 | 3, 4 => -eV R 4
        | 4, 6 => eV R 6 | 5, 5 => -eV R 6 | 7, 7 => -eV R 7
        | _, _ => 0)
      (fun j i ↦ by
        rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
        · exact vSpec_eV R 1
        · exact D.inf.p0.h₁_spec
        · exact (vSpec_eV R 4).neg
        · exact (vSpec_eV R 4).neg
        · exact (vSpec_eV R 4).neg
        · exact vSpec_eV R 6
        · exact (vSpec_eV R 6).neg
        · exact (vSpec_eV R 7).neg
        · exact VSpec.zero)
      (fun j l ↦ by
        have hpa0l : eV R 1 * p1V R (pa0 R) = p1V R (pa0 R) := (VSpec.ofC0 (c0_pa0 R)).left
        have hpa1l : eV R 1 * p1V R (pa1 R) = p1V R (pa1 R) := (VSpec.ofC0 (c0_pa1 R)).left
        have hpb0l : eV R 1 * p1V R (pb0 R) = p1V R (pb0 R) := (VSpec.ofC0 (c0_pb0 R)).left
        have hpb1l : eV R 1 * p1V R (pb1 R) = p1V R (pb1 R) := (VSpec.ofC0 (c0_pb1 R)).left
        have hpa0r : p1V R (pa0 R) * eV R 4 = p1V R (pa0 R) := (VSpec.ofC0 (c0_pa0 R)).right
        have hpb0r : p1V R (pb0 R) * eV R 4 = p1V R (pb0 R) := (VSpec.ofC0 (c0_pb0 R)).right
        have hpb1r : p1V R (pb1 R) * eV R 4 = p1V R (pb1 R) := (VSpec.ofC0 (c0_pb1 R)).right
        have hq0l : ∀ k, eV R 4 * p1V R (at_ R * aq0 R k) = p1V R (at_ R * aq0 R k) := fun k ↦ (VSpec.ofC0 (ht.mul (c0_aq0 R k))).left
        have hq0r : ∀ k, p1V R (at_ R * aq0 R k) * eV R 6 = p1V R (at_ R * aq0 R k) := fun k ↦ (VSpec.ofC0 (ht.mul (c0_aq0 R k))).right
        have hq1l : ∀ k, eV R 4 * p1V R (at_ R * aq1 R k) = p1V R (at_ R * aq1 R k) := fun k ↦ (VSpec.ofC0 (ht.mul (c0_aq1 R k))).left
        have hq1r : ∀ k, p1V R (at_ R * aq1 R k) * eV R 6 = p1V R (at_ R * aq1 R k) := fun k ↦ (VSpec.ofC0 (ht.mul (c0_aq1 R k))).right
        have hq0Rl : ∀ k, eV R 4 * p1V R (at_ R * aq0R R k) = p1V R (at_ R * aq0R R k) := fun k ↦ (VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 0 k) rfl))).left
        have hq0Rr : ∀ k, p1V R (at_ R * aq0R R k) * eV R 7 = p1V R (at_ R * aq0R R k) := fun k ↦ (VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 0 k) rfl))).right
        have hq1Rl : ∀ k, eV R 4 * p1V R (at_ R * aq1R R k) = p1V R (at_ R * aq1R R k) := fun k ↦ (VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 1 k) rfl))).left
        have hq1Rr : ∀ k, p1V R (at_ R * aq1R R k) * eV R 7 = p1V R (at_ R * aq1R R k) := fun k ↦ (VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 1 k) rfl))).right
        have hxQl : eV R 6 * p1V R (xQ R) = p1V R (xQ R) := (VSpec.ofC0 (c0_xQ R)).left
        have hxQr : p1V R (xQ R) * eV R 7 = p1V R (xQ R) := (VSpec.ofC0 (c0_xQ R)).right
        have hyQl : eV R 6 * p1V R (yQ R) = p1V R (yQ R) := (VSpec.ofC0 (c0_yQ R)).left
        have hyQr : p1V R (yQ R) * eV R 7 = p1V R (yQ R) := (VSpec.ofC0 (c0_yQ R)).right
        have hk1l : eV R 1 * p1V R (qpK1 R) = p1V R (qpK1 R) := (VSpec.ofHS (hs_qpK1 R)).left
        have hk1r : p1V R (qpK1 R) * eV R 6 = p1V R (qpK1 R) := (VSpec.ofHS (hs_qpK1 R)).right
        have hk2l : eV R 1 * p1V R (qpK2 R) = p1V R (qpK2 R) := (VSpec.ofHS (hs_qpK2 R)).left
        have hk2r : p1V R (qpK2 R) * eV R 6 = p1V R (qpK2 R) := (VSpec.ofHS (hs_qpK2 R)).right
        have h12l : eV R 1 * p1V R (qp12 R) = p1V R (qp12 R) := (VSpec.ofHS (hs_qp12 R)).left
        have h12r : p1V R (qp12 R) * eV R 7 = p1V R (qp12 R) := (VSpec.ofHS (hs_qp12 R)).right
        fin_cases j <;> fin_cases l <;>
          (simp only [sum_fin8, sum_fin9, predS9_delta, predS9_deg, predS9Deg, predG0_delta,
            np_0, np_1, np_m1, np_m2, one_zsmul, neg_one_zsmul,
            zero_mul, mul_zero, add_zero, zero_add, neg_zero, smul_zero, vd_zero, vd_neg, eV_d,
            neg_mul, mul_neg, neg_neg] <;>
           first
            | rfl
            | (simp only [predH1Qy, predH1RRy, D.inf.p0.dh₁, sub_mul, mul_assoc,
                hpa0l, hpa1l, hpb0l, hpb1l, hpa0r, hpb0r, hpb1r, hq0l, hq0r, hq1l, hq1r,
                hq0Rl, hq0Rr, hq1Rl, hq1Rr, hxQl, hxQr, hyQl, hyQr, hk1l, hk1r, hk2l, hk2r, h12l, h12r] <;>
               first | rfl | abel)))
private lemma mapPhi0_phi (j : Fin 9) (i : Fin 8) :
    (mapPhi0 R D H).φ j i = match j.1, i.1 with
      | 0, 0 => eV R 1 | 0, 2 => D.inf.p0.h₁
      | 1, 1 => -eV R 4 | 2, 3 => -eV R 4 | 3, 4 => -eV R 4
      | 4, 6 => eV R 6 | 5, 5 => -eV R 6 | 7, 7 => -eV R 7
      | _, _ => 0 := rfl

set_option maxHeartbeats 1200000 in
/-- `predS9Data` is acyclic over `vAlg R`. -/
theorem predS9_acyclic : IsAcyclic (predS9Data R D H) := by
  let Φ := mapPhi0 R D H
  refine isAcyclic_target_of_cone Φ (predG0_acyclic R) ?_
  let isSub : Fin 9 ⊕ Fin 8 → Bool
    | .inl j => j.1 ≤ 3
    | .inr i => i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 4
  have hp : ∀ j i, isSub i = true → ¬ isSub j = true → (cone Φ).δ j i = 0 := by
    rintro (j | j) (i | i) hi hj
    · rw [cone_inl_inl]
      fin_cases j <;> first | exact absurd rfl hj |
        (fin_cases i <;> first | exact absurd hi (by decide) | (rw [predS9_delta]; rfl))
    · rw [cone_inl_inr]; dsimp only [Φ]; rw [mapPhi0_phi]
      fin_cases j <;> first | exact absurd rfl hj |
        (fin_cases i <;> first | exact absurd hi (by decide) | rfl)
    · rfl
    · rw [cone_inr_inr]
      fin_cases j <;> first | exact absurd rfl hj |
        (fin_cases i <;> first | exact absurd hi (by decide) | (rw [predG0_delta]; exact neg_zero))
  refine isAcyclic_of_split (cone Φ) (fun x ↦ isSub x = true) hp ?_ ?_
  · let eS : Fin 4 ⊕ Fin 4 ≃ { x : Fin 9 ⊕ Fin 8 // isSub x = true } :=
      { toFun := fun | .inl 0 => ⟨.inl 0, rfl⟩ | .inl 1 => ⟨.inl 1, rfl⟩ | .inl 2 => ⟨.inl 2, rfl⟩ | .inl 3 => ⟨.inl 3, rfl⟩
                     | .inr 0 => ⟨.inr 0, rfl⟩ | .inr 1 => ⟨.inr 1, rfl⟩ | .inr 2 => ⟨.inr 3, rfl⟩ | .inr 3 => ⟨.inr 4, rfl⟩
        invFun := fun ⟨x, _⟩ ↦ match x with
          | .inl 0 => .inl 0 | .inl 1 => .inl 1 | .inl 2 => .inl 2 | .inl 3 => .inl 3
          | .inr 0 => .inr 0 | .inr 1 => .inr 1 | .inr 3 => .inr 2 | _ => .inr 3
        left_inv := fun x ↦ by rcases x with a | a <;> fin_cases a <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by rcases x with a | a <;> fin_cases a <;> first | (simp [isSub] at hx; done) | rfl }
    exact isAcyclic_pairMatch_equiv (subBy (cone Φ) _ hp) eS (fun a ↦ if a.1 = 0 then 1 else -1)
      (fun a ↦ by fin_cases a <;> rfl) (fun a ↦ by fin_cases a <;> rfl)
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> first | rfl | exact (one_zsmul _).symm | exact (neg_one_zsmul _).symm)
  · -- Split off `(inl 7, inr 7)` first, then eliminate `(inl 4, inr 6)` and `(inl 5, inr 5)` together.
    let p7 : Fin 9 ⊕ Fin 8 → Bool | .inl 7 | .inr 7 => false | _ => true
    have h7 : ∀ j i : { x // ¬ isSub x = true },
        p7 i.1 = true → ¬ p7 j.1 = true → (quotBy (cone Φ) _ hp).δ j i = 0 := by
      rintro ⟨j, hj⟩ ⟨i, hi⟩ hip hjp
      rcases j with j | j <;> rcases i with i | i
      · change (cone Φ).δ (.inl j) (.inl i) = 0; rw [cone_inl_inl]
        fin_cases j <;> first | exact absurd rfl hjp |
          (fin_cases i <;> first | exact Bool.noConfusion hip | (rw [predS9_delta]; rfl))
      · change (cone Φ).δ (.inl j) (.inr i) = 0; rw [cone_inl_inr]; dsimp only [Φ]; rw [mapPhi0_phi]
        fin_cases j <;> first | exact absurd rfl hjp |
          (fin_cases i <;> first | exact Bool.noConfusion hip | rfl)
      · rfl
      · change (cone Φ).δ (.inr j) (.inr i) = 0; rw [cone_inr_inr]
        fin_cases j <;> first | exact absurd rfl hjp |
          (fin_cases i <;> first | exact Bool.noConfusion hip | (rw [predG0_delta]; exact neg_zero))
    refine isAcyclic_of_split (quotBy (cone Φ) _ hp) (fun x ↦ p7 x.1 = true) h7 ?_ ?_
    · let e7 : Fin 3 ⊕ (Fin 2 ⊕ Fin 2) ≃ { x : { x // ¬ isSub x = true } // p7 x.1 = true } :=
        { toFun := fun
            | .inl 0 => ⟨⟨.inr ⟨2, by decide⟩, by decide⟩, rfl⟩
            | .inl 1 => ⟨⟨.inl ⟨6, by decide⟩, by decide⟩, rfl⟩
            | .inl 2 => ⟨⟨.inl ⟨8, by decide⟩, by decide⟩, rfl⟩
            | .inr (.inl 0) => ⟨⟨.inl ⟨4, by decide⟩, by decide⟩, rfl⟩
            | .inr (.inl 1) => ⟨⟨.inl ⟨5, by decide⟩, by decide⟩, rfl⟩
            | .inr (.inr 0) => ⟨⟨.inr ⟨6, by decide⟩, by decide⟩, rfl⟩
            | .inr (.inr 1) => ⟨⟨.inr ⟨5, by decide⟩, by decide⟩, rfl⟩
          invFun := fun ⟨⟨x, _⟩, _⟩ ↦ match x with
            | .inr 2 => .inl 0 | .inl 6 => .inl 1 | .inl 8 => .inl 2
            | .inl 4 => .inr (.inl 0) | .inl 5 => .inr (.inl 1)
            | .inr 6 => .inr (.inr 0) | _ => .inr (.inr 1)
          left_inv := fun x ↦ by rcases x with a | (a | a) <;> fin_cases a <;> rfl
          right_inv := fun ⟨⟨x, hx⟩, hp'⟩ ↦ by
            rcases x with a | a <;> fin_cases a <;> first | (simp [isSub, p7] at hx hp'; done) | rfl }
      let ε : Fin 3 → ℤˣ := fun k ↦ if k.1 = 2 then 1 else -1
      let T3 := changeSign (shift (mkForkTV R (aq0 R 2 * yQ R) (xQ R) ((c0_aq0 R 2).mul (c0_yQ R)) (c0_xQ R)) (-1)) ε
      refine isAcyclic_of_reindex_t e7 (isAcyclic_of_diagGauss _ T3 ![1, -1]
        (fun j ↦ by fin_cases j <;> rfl) (fun j ↦ by fin_cases j <;> rfl)
        (fun c ↦ by fin_cases c <;> rfl) (fun c ↦ by fin_cases c <;> rfl)
        (fun c₁ c₂ ↦ by fin_cases c₁ <;> fin_cases c₂ <;> rfl)
        (fun c₁ c₂ ↦ by fin_cases c₁ <;> fin_cases c₂ <;> first | rfl | exact (one_zsmul _).symm | exact (neg_one_zsmul _).symm)
        (fun j i ↦ by
          fin_cases j <;> fin_cases i <;>
            simp only [T3, ε, changeSign, shift, mkForkTV, e7, reindex, subBy, quotBy, cone, Φ,
              mapPhi0_phi, predS9_delta, predG0_delta, mkVCol, Fin.sum_univ_two, np_m1,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.coe_fn_mk,
              Units.val_one, Units.val_neg, Units.val_mul, one_zsmul, neg_one_zsmul, mul_one, one_mul,
              Nat.reduceEqDiff, ↓reduceIte,
              zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero,
              neg_mul, mul_neg, neg_neg, Fin.isValue, p1V_mul, mul_assoc] <;>
            first
              | rfl
              | (apply zsmul_units_m1; decide)
              | (apply zsmul_units_1; decide)
              | (apply zsmul_eval_eq; decide)
              | (apply zsmul_eval_neg; decide)
              | (apply zsmul_1_eq; decide)
              | abel)
        (isAcyclic_changeSign ε (isAcyclic_shift (-1) (q0InfE_acyclic R))))
    · let e2 : Unit ⊕ Unit ≃ { x : { x // ¬ isSub x = true } // ¬ p7 x.1 = true } :=
        { toFun := fun | .inl () => ⟨⟨.inl 7, by decide⟩, by decide⟩ | .inr () => ⟨⟨.inr 7, by decide⟩, by decide⟩
          invFun := fun ⟨⟨x, _⟩, _⟩ ↦ match x with | .inl 7 => .inl () | _ => .inr ()
          left_inv := fun | .inl () | .inr () => rfl
          right_inv := fun ⟨⟨x, hx⟩, hp'⟩ ↦ by
            rcases x with a | a <;> fin_cases a <;> first | (simp [isSub, p7] at hx hp'; done) | rfl }
      exact isAcyclic_pairMatch_equiv (quotBy _ _ h7) e2 (fun _ ↦ -1)
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ (neg_one_zsmul _).symm)

set_option maxHeartbeats 1200000 in
/-- Strict 7-identity chain map `predS8Data → predS9Data`. -/
private def mapPsi : MapData (predS8Data R D H) (predS9Data R D H) :=
  let ht := c0_t (withPin := true) R
  mkVMap R (predS8Data R D H) (predS9Data R D H)
    ![1, 4, 4, 4, 4, 6, 6, 7] ![1, 4, 4, 4, 6, 6, 6, 7, 7] (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun j i ↦ match j.1, i.1 with
        | 0, 0 => eV R 1 | 1, 1 => eV R 4 | 2, 3 => eV R 4 | 3, 4 => eV R 4
        | 5, 5 => eV R 6 | 6, 6 => eV R 6 | 8, 7 => eV R 7
        | _, _ => 0)
      (fun j i ↦ by
        rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
        · exact vSpec_eV R 1
        · exact vSpec_eV R 4
        · exact vSpec_eV R 4
        · exact vSpec_eV R 4
        · exact vSpec_eV R 6
        · exact vSpec_eV R 6
        · exact vSpec_eV R 7
        · exact VSpec.zero)
      (fun j l ↦ by
        have hpa0l : eV R 1 * p1V R (pa0 R) = p1V R (pa0 R) := (VSpec.ofC0 (c0_pa0 R)).left
        have hpb0l : eV R 1 * p1V R (pb0 R) = p1V R (pb0 R) := (VSpec.ofC0 (c0_pb0 R)).left
        have hpb1l : eV R 1 * p1V R (pb1 R) = p1V R (pb1 R) := (VSpec.ofC0 (c0_pb1 R)).left
        have hpa0r : p1V R (pa0 R) * eV R 4 = p1V R (pa0 R) := (VSpec.ofC0 (c0_pa0 R)).right
        have hpb0r : p1V R (pb0 R) * eV R 4 = p1V R (pb0 R) := (VSpec.ofC0 (c0_pb0 R)).right
        have hpb1r : p1V R (pb1 R) * eV R 4 = p1V R (pb1 R) := (VSpec.ofC0 (c0_pb1 R)).right
        have hq0l : ∀ k, eV R 4 * p1V R (at_ R * aq0 R k) = p1V R (at_ R * aq0 R k) := fun k ↦ (VSpec.ofC0 (ht.mul (c0_aq0 R k))).left
        have hq0r : ∀ k, p1V R (at_ R * aq0 R k) * eV R 6 = p1V R (at_ R * aq0 R k) := fun k ↦ (VSpec.ofC0 (ht.mul (c0_aq0 R k))).right
        have hq1l : ∀ k, eV R 4 * p1V R (at_ R * aq1 R k) = p1V R (at_ R * aq1 R k) := fun k ↦ (VSpec.ofC0 (ht.mul (c0_aq1 R k))).left
        have hq1r : ∀ k, p1V R (at_ R * aq1 R k) * eV R 6 = p1V R (at_ R * aq1 R k) := fun k ↦ (VSpec.ofC0 (ht.mul (c0_aq1 R k))).right
        have hq0Rl : ∀ k, eV R 4 * p1V R (at_ R * aq0R R k) = p1V R (at_ R * aq0R R k) := fun k ↦ (VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 0 k) rfl))).left
        have hq0Rr : ∀ k, p1V R (at_ R * aq0R R k) * eV R 7 = p1V R (at_ R * aq0R R k) := fun k ↦ (VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 0 k) rfl))).right
        have hq1Rl : ∀ k, eV R 4 * p1V R (at_ R * aq1R R k) = p1V R (at_ R * aq1R R k) := fun k ↦ (VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 1 k) rfl))).left
        have hq1Rr : ∀ k, p1V R (at_ R * aq1R R k) * eV R 7 = p1V R (at_ R * aq1R R k) := fun k ↦ (VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 1 k) rfl))).right
        have htl : eV R 4 * p1V R (at_ R) = p1V R (at_ R) := (VSpec.ofC0 ht).left
        have hxQl : eV R 6 * p1V R (xQ R) = p1V R (xQ R) := (VSpec.ofC0 (c0_xQ R)).left
        have hxQr : p1V R (xQ R) * eV R 7 = p1V R (xQ R) := (VSpec.ofC0 (c0_xQ R)).right
        have hyQl : eV R 6 * p1V R (yQ R) = p1V R (yQ R) := (VSpec.ofC0 (c0_yQ R)).left
        have hyQr : p1V R (yQ R) * eV R 7 = p1V R (yQ R) := (VSpec.ofC0 (c0_yQ R)).right
        have hk2l : eV R 1 * p1V R (qpK2 R) = p1V R (qpK2 R) := (VSpec.ofHS (hs_qpK2 R)).left
        have hk2r : p1V R (qpK2 R) * eV R 6 = p1V R (qpK2 R) := (VSpec.ofHS (hs_qpK2 R)).right
        fin_cases j <;> fin_cases l <;>
          (simp only [sum_fin8, sum_fin9, predS9_delta, predS8_delta,
            zero_mul, mul_zero, add_zero, zero_add, neg_zero, smul_zero,
            vd_zero, eV_d, neg_mul, mul_neg] <;>
           first
            | rfl
            | (simp only [predH1Qy, predH1RRy, mul_sub, sub_mul, neg_mul, mul_neg, ← mul_assoc, htl,
                D.inf.q1.h₆_spec.right, D.inf.q1.h₇_spec.right, D.inf.p0.h₁_spec.left,
                H.qpInf.k₁_spec.left, H.qpInf.k₁_spec.right, H.qpInf.w₁_spec.left, H.qpInf.w₁_spec.right,
                hpa0l, hpb0l, hpb1l, hpa0r, hpb0r, hpb1r, hq0l, hq0r, hq1l, hq1r,
                hq0Rl, hq0Rr, hq1Rl, hq1Rr, hxQl, hxQr, hyQl, hyQr, hk2l, hk2r] <;>
               try simp only [mul_assoc, hq0r, hq0Rr, hq1r, hq1Rr,
                 D.inf.q1.h₆_spec.right, D.inf.q1.h₇_spec.right])))

private lemma mapPsi_phi (j : Fin 9) (i : Fin 8) :
    (mapPsi R D H).φ j i = match j.1, i.1 with
      | 0, 0 => eV R 1 | 1, 1 => eV R 4 | 2, 3 => eV R 4 | 3, 4 => eV R 4
      | 5, 5 => eV R 6 | 6, 6 => eV R 6 | 8, 7 => eV R 7
      | _, _ => 0 := rfl

set_option maxHeartbeats 1200000 in
/-- `predS8Data` is acyclic over `vAlg R`, via the strict 7-identity map from `predS9Data`. -/
theorem predS8_acyclic : IsAcyclic (predS8Data R D H) := by
  let Ψ := mapPsi R D H
  refine isAcyclic_of_cone Ψ (predS9_acyclic R D H) ?_
  let isSub : Fin 9 ⊕ Fin 8 → Bool
    | .inl j => j.1 ≤ 3
    | .inr i => i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 4
  have hp : ∀ j i, isSub i = true → ¬ isSub j = true → (cone Ψ).δ j i = 0 := by
    rintro (j | j) (i | i) hi hj
    · rw [cone_inl_inl]
      fin_cases j <;> first | exact absurd rfl hj |
        (fin_cases i <;> first | exact absurd hi (by decide) | (rw [predS9_delta]; rfl))
    · rw [cone_inl_inr]; dsimp only [Ψ]; rw [mapPsi_phi]
      fin_cases j <;> first | exact absurd rfl hj |
        (fin_cases i <;> first | exact absurd hi (by decide) | rfl)
    · rfl
    · rw [cone_inr_inr]
      fin_cases j <;> first | exact absurd rfl hj |
        (fin_cases i <;> first | exact absurd hi (by decide) | (rw [predS8_delta]; exact neg_zero))
  refine isAcyclic_of_split (cone Ψ) (fun x ↦ isSub x = true) hp ?_ ?_
  · let eS : Fin 4 ⊕ Fin 4 ≃ { x : Fin 9 ⊕ Fin 8 // isSub x = true } :=
      { toFun := fun | .inl 0 => ⟨.inl 0, rfl⟩ | .inl 1 => ⟨.inl 1, rfl⟩ | .inl 2 => ⟨.inl 2, rfl⟩ | .inl 3 => ⟨.inl 3, rfl⟩
                     | .inr 0 => ⟨.inr 0, rfl⟩ | .inr 1 => ⟨.inr 1, rfl⟩ | .inr 2 => ⟨.inr 3, rfl⟩ | .inr 3 => ⟨.inr 4, rfl⟩
        invFun := fun ⟨x, _⟩ ↦ match x with
          | .inl 0 => .inl 0 | .inl 1 => .inl 1 | .inl 2 => .inl 2 | .inl 3 => .inl 3
          | .inr 0 => .inr 0 | .inr 1 => .inr 1 | .inr 3 => .inr 2 | _ => .inr 3
        left_inv := fun x ↦ by rcases x with a | a <;> fin_cases a <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by rcases x with a | a <;> fin_cases a <;> first | (simp [isSub] at hx; done) | rfl }
    exact isAcyclic_pairMatch_equiv (subBy (cone Ψ) _ hp) eS (fun _ ↦ 1)
      (fun a ↦ by fin_cases a <;> rfl) (fun a ↦ by fin_cases a <;> rfl)
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> first | rfl | exact (one_zsmul _).symm)
  · let p8 : Fin 9 ⊕ Fin 8 → Bool | .inl 8 | .inr 7 => false | _ => true
    have h8 : ∀ j i : { x // ¬ isSub x = true },
        p8 i.1 = true → ¬ p8 j.1 = true → (quotBy (cone Ψ) _ hp).δ j i = 0 := by
      rintro ⟨j, hj⟩ ⟨i, hi⟩ hip hjp
      rcases j with j | j <;> rcases i with i | i
      · change (cone Ψ).δ (.inl j) (.inl i) = 0; rw [cone_inl_inl]
        fin_cases j <;> first | exact absurd rfl hjp |
          (fin_cases i <;> first | exact Bool.noConfusion hip | (rw [predS9_delta]; rfl))
      · change (cone Ψ).δ (.inl j) (.inr i) = 0; rw [cone_inl_inr]; dsimp only [Ψ]; rw [mapPsi_phi]
        fin_cases j <;> first | exact absurd rfl hjp |
          (fin_cases i <;> first | exact Bool.noConfusion hip | rfl)
      · rfl
      · change (cone Ψ).δ (.inr j) (.inr i) = 0; rw [cone_inr_inr]
        fin_cases j <;> first | exact absurd rfl hjp |
          (fin_cases i <;> first | exact Bool.noConfusion hip | (rw [predS8_delta]; exact neg_zero))
    refine isAcyclic_of_split (quotBy (cone Ψ) _ hp) (fun x ↦ p8 x.1 = true) h8 ?_ ?_
    · let e7 : Fin 3 ⊕ (Fin 2 ⊕ Fin 2) ≃ { x : { x // ¬ isSub x = true } // p8 x.1 = true } :=
        { toFun := fun
            | .inl 0 => ⟨⟨.inr ⟨2, by decide⟩, by decide⟩, rfl⟩
            | .inl 1 => ⟨⟨.inl ⟨4, by decide⟩, by decide⟩, rfl⟩
            | .inl 2 => ⟨⟨.inl ⟨7, by decide⟩, by decide⟩, rfl⟩
            | .inr (.inl 0) => ⟨⟨.inl ⟨5, by decide⟩, by decide⟩, rfl⟩
            | .inr (.inl 1) => ⟨⟨.inl ⟨6, by decide⟩, by decide⟩, rfl⟩
            | .inr (.inr 0) => ⟨⟨.inr ⟨5, by decide⟩, by decide⟩, rfl⟩
            | .inr (.inr 1) => ⟨⟨.inr ⟨6, by decide⟩, by decide⟩, rfl⟩
          invFun := fun ⟨⟨x, _⟩, _⟩ ↦ match x with
            | .inr 2 => .inl 0 | .inl 4 => .inl 1 | .inl 7 => .inl 2
            | .inl 5 => .inr (.inl 0) | .inl 6 => .inr (.inl 1)
            | .inr 5 => .inr (.inr 0) | _ => .inr (.inr 1)
          left_inv := fun x ↦ by rcases x with a | (a | a) <;> fin_cases a <;> rfl
          right_inv := fun ⟨⟨x, hx⟩, hp'⟩ ↦ by
            rcases x with a | a <;> fin_cases a <;> first | (simp [isSub, p8] at hx hp'; done) | rfl }
      let ε : Fin 3 → ℤˣ := fun k ↦ if k.1 = 0 then -1 else 1
      let T3 := changeSign (shift (mkForkTV R (aq1 R 0 * xQ R) (yQ R) ((c0_aq1 R 0).mul (c0_xQ R)) (c0_yQ R)) (-1)) ε
      refine isAcyclic_of_reindex_t e7 (isAcyclic_of_diagGauss _ T3 ![1, 1]
        (fun j ↦ by fin_cases j <;> rfl) (fun j ↦ by fin_cases j <;> rfl)
        (fun c ↦ by fin_cases c <;> rfl) (fun c ↦ by fin_cases c <;> rfl)
        (fun c₁ c₂ ↦ by fin_cases c₁ <;> fin_cases c₂ <;> rfl)
        (fun c₁ c₂ ↦ by fin_cases c₁ <;> fin_cases c₂ <;> first | rfl | exact (one_zsmul _).symm)
        (fun j i ↦ by
          fin_cases j <;> fin_cases i <;>
            simp only [T3, ε, changeSign, shift, mkForkTV, e7, reindex, subBy, quotBy, cone, Ψ,
              mapPsi_phi, predS9_delta, predS8_delta, mkVCol, Fin.sum_univ_two, np_m1,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.coe_fn_mk,
              Units.val_one, Units.val_neg, Units.val_mul, one_zsmul, neg_one_zsmul, mul_one, one_mul,
              Nat.reduceEqDiff, ↓reduceIte,
              zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero,
              neg_mul, mul_neg, neg_neg, Fin.isValue, p1V_mul, mul_assoc] <;>
            first
              | rfl
              | (apply zsmul_units_m1; decide)
              | (apply zsmul_units_1; decide)
              | (apply zsmul_eval_eq; decide)
              | (apply zsmul_eval_neg; decide)
              | (apply zsmul_1_eq; decide)
              | abel)
        (isAcyclic_changeSign ε (isAcyclic_shift (-1) (q1ZeroE_acyclic R))))
    · let e2 : Unit ⊕ Unit ≃ { x : { x // ¬ isSub x = true } // ¬ p8 x.1 = true } :=
        { toFun := fun | .inl () => ⟨⟨.inl 8, by decide⟩, by decide⟩ | .inr () => ⟨⟨.inr 7, by decide⟩, by decide⟩
          invFun := fun ⟨⟨x, _⟩, _⟩ ↦ match x with | .inl 8 => .inl () | _ => .inr ()
          left_inv := fun | .inl () | .inr () => rfl
          right_inv := fun ⟨⟨x, hx⟩, hp'⟩ ↦ by
            rcases x with a | a <;> fin_cases a <;> first | (simp [isSub, p8] at hx hp'; done) | rfl }
      exact isAcyclic_pairMatch_equiv (quotBy _ _ h8) e2 (fun _ ↦ 1)
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ (one_zsmul _).symm)

end ReducedComplexes

/-! ## Section 3: Induced test acyclicity for `Tri1_0` and `Tri1_1` -/

section InducedTests

variable {R : Type} [CommRing R] {D : PredData R} {H : PredHData R D}
variable {φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))}
variable {hv : P1PredDiagVertexMap R D φ}

private abbrev ptSize' (t : P1Test R true) : ℕ :=
  @DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) t
private abbrev ptV' (t : P1Test R true) (i : Fin (ptSize' t)) : Fin 8 :=
  @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) t i
private abbrev ptDeg' (t : P1Test R true) (i : Fin (ptSize' t)) : ℤ :=
  @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) t i
private abbrev ptDel' (t : P1Test R true) (j i : Fin (ptSize' t)) : (p1Alg R true).A :=
  @DrinfeldTest.δ R _ 8 (p1DiagQuiver true) (p1QD R true) t j i

private lemma phi_mul (φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D)))
    (x y : pathAlgebra R (P1V true)) :
    φ.toAlgebraHom (x * y) = φ.toAlgebraHom x * φ.toAlgebraHom y := map_mul φ.toAlgebraHom x y
private lemma phi_sub (φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D)))
    (x y : pathAlgebra R (P1V true)) :
    φ.toAlgebraHom (x - y) = φ.toAlgebraHom x - φ.toAlgebraHom y := map_sub φ.toAlgebraHom x y
private lemma phi_neg (φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D)))
    (x : pathAlgebra R (P1V true)) :
    φ.toAlgebraHom (-x) = -φ.toAlgebraHom x := map_neg φ.toAlgebraHom x

private lemma ind_ne {t : P1Test R true}
    {p q : { p : Fin (ptSize' t) × PredIdx // p.2.vert = ptV' t p.1 }} (hab : p.1.1 ≠ q.1.1) :
    (p1PredInduceSub R D φ hv t).δ p q =
      pVal R (D := D) (φ.toAlgebraHom (ptDel' t p.1.1 q.1.1)) p.1.2 q.1.2 := by
  change (if p.1.1 = q.1.1 then _ else 0) + _ = _
  rw [ite_eq_right hab, zero_add]

private lemma ind_eq {t : P1Test R true}
    {p q : { p : Fin (ptSize' t) × PredIdx // p.2.vert = ptV' t p.1 }} (hab : p.1.1 = q.1.1) :
    (p1PredInduceSub R D φ hv t).δ p q =
      ((ptDeg' t p.1.1).negOnePow : ℤ) • p1PredDelta R D p.1.2 q.1.2 := by
  change (if p.1.1 = q.1.1 then _ else 0) + pVal R (D := D) (φ.toAlgebraHom (ptDel' t p.1.1 q.1.1)) p.1.2 q.1.2 = _
  have htri : ptDel' t p.1.1 q.1.1 = 0 :=
    @DrinfeldTest.δ_tri R _ 8 (p1DiagQuiver true) (p1QD R true) t p.1.1 q.1.1 (by rw [hab])
  rw [ite_eq_left hab, htri, map_zero]; exact add_zero _

private lemma ind_gt {t : P1Test R true}
    {p q : { p : Fin (ptSize' t) × PredIdx // p.2.vert = ptV' t p.1 }} (h : q.1.1.1 < p.1.1.1) :
    (p1PredInduceSub R D φ hv t).δ p q = 0 := by
  have htri : ptDel' t p.1.1 q.1.1 = 0 :=
    @DrinfeldTest.δ_tri R _ 8 (p1DiagQuiver true) (p1QD R true) t p.1.1 q.1.1 (by omega)
  rw [ind_ne (by intro he; omega), htri, map_zero]; rfl

private lemma val_predH1_eq (j : PredIdx) (hj : j = .p1r ∨ j = .p1x ∨ j = .p1y) (i : PredIdx) :
    pVal R (predH1 R D H) j i = match j, i with
      | .p1x, .r0a 0 => p1V R (pa0 R) | .p1r, .r0a 0 => p1V R (spa0 R)
      | .p1x, .r0a 1 => p1V R (pa1 R) | .p1y, .r0a 1 => p1V R (pa0 R) | .p1r, .r0a 1 => -p1V R (spa1 R)
      | .p1x, .r0b 0 => p1V R (pb1 R) | .p1y, .r0b 0 => p1V R (pb0 R) | .p1r, .r0b 0 => -p1V R (spb1 R)
      | .p1y, .r0b 1 => p1V R (pb1 R) | .p1r, .r0b 1 => -p1V R (spb2 R)
      | .p1x, .r0q k => predH1Qx R D H k | .p1y, .r0q k => predH1Qy R D H k | .p1r, .r0q k => predH1Qr R D H k
      | .p1x, .r0qr k => predH1RRx R D H k | .p1y, .r0qr k => predH1RRy R D H k | .p1r, .r0qr k => predH1RRr R D H k
      | _, _ => 0 := by
  have ht := c0_t (withPin := true) R
  have hm : ∀ (b : PredIdx) {d : ℤ} (fx fy r : (vAlg R).A),
      VSpec R 1 b.base d fx → VSpec R 1 b.base d fy → VSpec R 0 b.base (d - 1) r →
      pVal R (mkP1Mat R D b fx fy r) j i =
        if i = b then (match j with | .p1x => fx | .p1y => fy | .p1r => r | _ => 0) else 0 := by
    intro b d fx fy r hfx hfy hr
    unfold mkP1Mat; simp only [pVal_add, val_pSingle, PredIdx.base]
    by_cases hib : i = b
    · subst hib; rcases hj with rfl | rfl | rfl <;>
        simp [hfx.left, hfx.right, hfy.left, hfy.right, hr.left, hr.right]
    · simp [hib]
  unfold predH1
  simp only [pVal_add, pVal_sum, Fin.sum_univ_three, Fin.sum_univ_two,
    predH1Qx, predH1Qy, predH1Qr, predH1RRx, predH1RRy, predH1RRr,
    hm (.r0a 0) _ _ _ (VSpec.ofC0 (c0_pa0 R)) VSpec.zero (VSpec.ofHS (hs_spa0 R)),
    hm (.r0a 1) _ _ _ (VSpec.ofC0 (c0_pa1 R)) (VSpec.ofC0 (c0_pa0 R)) (VSpec.ofHS (hs_spa1 R)).neg,
    hm (.r0b 0) _ _ _ (VSpec.ofC0 (c0_pb1 R)) (VSpec.ofC0 (c0_pb0 R)) (VSpec.ofHS (hs_spb1 R)).neg,
    hm (.r0b 1) _ _ _ VSpec.zero (VSpec.ofC0 (c0_pb1 R)) (VSpec.ofHS (hs_spb2 R)).neg,
    hm (.r0q 0) _ _ _ H.qp0.k₁_spec
      ((VSpec.ofHS (hs_qpK1 R)).sub ((D.inf.p0.h₁_spec.mul (VSpec.ofC0 (ht.mul (c0_aq0 R 1)))).cast_deg (by ring)))
      (H.qp0.k₀_spec.neg.sub ((D.inf.p0.h₀_spec.mul (VSpec.ofC0 (ht.mul (c0_aq0 R 1)))).cast_deg (by ring))),
    hm (.r0q 1) _ _ _
      ((VSpec.ofHS (hs_qpK1 R)).sub ((D.zero.p1.h₁_spec.mul (VSpec.ofC0 (ht.mul (c0_aq1 R 0)))).cast_deg (by ring)))
      ((VSpec.ofHS (hs_qpK2 R)).sub ((D.inf.p0.h₁_spec.mul (VSpec.ofC0 (ht.mul (c0_aq0 R 2)))).cast_deg (by ring)))
      (((VSpec.ofHS (hs_qpS R)).add ((D.zero.p1.h₀_spec.mul (VSpec.ofC0 (ht.mul (c0_aq1 R 0)))).cast_deg (by ring))).sub
        ((D.inf.p0.h₀_spec.mul (VSpec.ofC0 (ht.mul (c0_aq0 R 2)))).cast_deg (by ring))),
    hm (.r0q 2) _ _ _
      ((VSpec.ofHS (hs_qpK2 R)).sub ((D.zero.p1.h₁_spec.mul (VSpec.ofC0 (ht.mul (c0_aq1 R 1)))).cast_deg (by ring)))
      H.qpInf.k₁_spec
      (H.qpInf.k₀_spec.add ((D.zero.p1.h₀_spec.mul (VSpec.ofC0 (ht.mul (c0_aq1 R 1)))).cast_deg (by ring))),
    hm (.r0qr 0) _ _ _ H.qp0.w₁_spec
      ((VSpec.ofHS (hs_qp12 R)).sub (D.inf.p0.h₁_spec.mul (VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl)))))
      (H.qp0.w₀_spec.sub (D.inf.p0.h₀_spec.mul (VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl))))),
    hm (.r0qr 1) _ _ _
      ((VSpec.ofHS (hs_qp12 R)).sub (D.zero.p1.h₁_spec.mul (VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl)))))
      H.qpInf.w₁_spec.neg
      (H.qpInf.w₀_spec.add (D.zero.p1.h₀_spec.mul (VSpec.ofHS (ht.spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl)))))]
  rcases hj with rfl | rfl | rfl <;> cases i with
    | r0a k | r0b k | r0qr k => fin_cases k <;> simp [predH1Qx, predH1Qy, predH1Qr, predH1RRx, predH1RRy, predH1RRr]
    | r0q k => fin_cases k <;> simp [predH1Qx, predH1Qy, predH1Qr, predH1RRx, predH1RRy, predH1RRr]
    | _ => simp

private lemma val_predH1_mul_XR (j : PredIdx) (hj : j = .p1r ∨ j = .p1x ∨ j = .p1y) (i : PredIdx)
    (hi : i = .r1a 0) :
    pVal R ((predH1 R D H : (TwistEnd.dga (p1PredData R D)).A) * predXR R D) j i =
      pVal R (predH1 R D H) j (.r0a 0) := by
  subst hi
  change ∑ l : PredIdx, pVal R (predH1 R D H) j l * pVal R (predXR R D) l (.r1a 0) = _
  rw [Finset.sum_eq_single (.r0a 0)]
  · have he : pVal R (predXR R D) (.r0a 0) (.r1a 0) = eV R 4 := by
      unfold predXR; simp [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem]
    rw [he]; exact ((predH1 R D H).cut j (.r0a 0)).2
  · intro l _ hl
    have hz : pVal R (predXR R D) l (.r1a 0) = 0 := by
      unfold predXR; simp only [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]
      cases l with
      | r0a k => fin_cases k <;> simp [Fin.castSucc_zero, Fin.castSucc_one] at hl ⊢
      | _ => simp
    rw [hz, mul_zero]
  · simp

private lemma val_predH1_mul_YR (j : PredIdx) (hj : j = .p1r ∨ j = .p1x ∨ j = .p1y) (i : PredIdx)
    (hi : i.vert = 3) :
    pVal R ((predH1 R D H : (TwistEnd.dga (p1PredData R D)).A) * predYR R D) j i = match i with
      | .r1a 1 => pVal R (predH1 R D H) j (.r0a 0)
      | .r1a 2 => pVal R (predH1 R D H) j (.r0a 1)
      | .r1b 1 => pVal R (predH1 R D H) j (.r0b 0)
      | .r1b 2 => pVal R (predH1 R D H) j (.r0b 1)
      | .r1qx => pVal R (predH1 R D H) j (.r0q 1)
      | .r1qy => pVal R (predH1 R D H) j (.r0q 2)
      | .r1qr => pVal R (predH1 R D H) j (.r0qr 1)
      | _ => 0 := by
  change ∑ l : PredIdx, pVal R (predH1 R D H) j l * pVal R (predYR R D) l i = _
  have h1 : ∀ (a : PredIdx),
      (pVal R (predYR R D) a i = eV R a.base) → (∀ l, l ≠ a → pVal R (predYR R D) l i = 0) →
      ∑ l : PredIdx, pVal R (predH1 R D H) j l * pVal R (predYR R D) l i = pVal R (predH1 R D H) j a := by
    intro a ha hz
    rw [Finset.sum_eq_single a (fun l _ hl ↦ by rw [hz l hl, mul_zero]) (by simp), ha]
    exact ((predH1 R D H).cut j a).2
  cases i with
  | r1a k =>
    fin_cases k <;> dsimp only
    · rw [Fin.mk_zero]
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [show pVal R (predYR R D) l (.r1a 0) = 0 from by
          unfold predYR; simp [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle], mul_zero]
    · exact h1 (.r0a 0) (by unfold predYR; simp [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
        (fun l hl ↦ by unfold predYR; simp only [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0a m => fin_cases m <;> simp at hl ⊢ | _ => simp)
    · exact h1 (.r0a 1) (by unfold predYR; simp [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
        (fun l hl ↦ by unfold predYR; simp only [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0a m => fin_cases m <;> simp at hl ⊢ | _ => simp)
  | r1b k =>
    fin_cases k <;> dsimp only
    · rw [Fin.mk_zero]
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [show pVal R (predYR R D) l (.r1b 0) = 0 from by
          unfold predYR; simp [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle], mul_zero]
    · exact h1 (.r0b 0) (by unfold predYR; simp [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
        (fun l hl ↦ by unfold predYR; simp only [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0b m => fin_cases m <;> simp at hl ⊢ | _ => simp)
    · exact h1 (.r0b 1) (by unfold predYR; simp [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
        (fun l hl ↦ by unfold predYR; simp only [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0b m => fin_cases m <;> simp at hl ⊢ | _ => simp)
  | r1c k =>
    exact Finset.sum_eq_zero fun l _ ↦ by
      cases l with
      | r0c _ => rw [val_predH1_eq j hj]; rcases hj with rfl | rfl | rfl <;> exact zero_mul _
      | _ => rw [show pVal R (predYR R D) _ (.r1c k) = 0 from by
          unfold predYR; simp [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle], mul_zero]
  | r1qx =>
    exact h1 (.r0q 1) (by unfold predYR; simp [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
      (fun l hl ↦ by unfold predYR; simp only [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0q m => fin_cases m <;> simp at hl ⊢ | _ => simp)
  | r1qy =>
    exact h1 (.r0q 2) (by unfold predYR; simp [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
      (fun l hl ↦ by unfold predYR; simp only [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0q m => fin_cases m <;> simp at hl ⊢ | _ => simp)
  | r1qr =>
    exact h1 (.r0qr 1) (by unfold predYR; simp [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
      (fun l hl ↦ by unfold predYR; simp only [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0qr m => fin_cases m <;> simp at hl ⊢ | _ => simp)
  | _ => simp [PredIdx.vert] at hi

private lemma ind_re_ne {t : P1Test R true} {α : Type} [Fintype α] [DecidableEq α]
    (e : α ≃ { p : Fin (ptSize' t) × PredIdx // p.2.vert = ptV' t p.1 })
    {x y : α} {a b : Fin (ptSize' t)} {i j : PredIdx}
    (hx : (e x).1 = (a, i)) (hy : (e y).1 = (b, j)) (hab : a ≠ b) :
    (reindex (p1PredInduceSub R D φ hv t) e).δ x y =
      pVal R (D := D) (φ.toAlgebraHom (ptDel' t a b)) i j := by
  change (p1PredInduceSub R D φ hv t).δ (e x) (e y) = _
  rw [ind_ne (by rw [hx, hy]; exact hab), hx, hy]

private lemma ind_re_eq {t : P1Test R true} {α : Type} [Fintype α] [DecidableEq α]
    (e : α ≃ { p : Fin (ptSize' t) × PredIdx // p.2.vert = ptV' t p.1 })
    {x y : α} {a : Fin (ptSize' t)} {i j : PredIdx}
    (hx : (e x).1 = (a, i)) (hy : (e y).1 = (a, j)) :
    (reindex (p1PredInduceSub R D φ hv t) e).δ x y =
      ((ptDeg' t a).negOnePow : ℤ) • p1PredDelta R D i j := by
  change (p1PredInduceSub R D φ hv t).δ (e x) (e y) = _
  rw [ind_eq (by rw [hx, hy]), hx, hy]

private lemma ind_re_gt {t : P1Test R true} {α : Type} [Fintype α] [DecidableEq α]
    (e : α ≃ { p : Fin (ptSize' t) × PredIdx // p.2.vert = ptV' t p.1 })
    {x y : α} {a b : Fin (ptSize' t)} {i j : PredIdx}
    (hx : (e x).1 = (a, i)) (hy : (e y).1 = (b, j)) (h : b.1 < a.1) :
    (reindex (p1PredInduceSub R D φ hv t) e).δ x y = 0 := by
  change (p1PredInduceSub R D φ hv t).δ (e x) (e y) = 0
  exact ind_gt (by rw [hx, hy]; exact h)

private lemma val_predXR_mul_predC (k : Fin 3) (i : PredIdx) :
    pVal R (D := D) ((predXR R D : (TwistEnd.dga (p1PredData R D)).A) * predC R D k.castSucc) i .e =
      if i = .r0c k then eV R 4 else 0 := by
  rw [show pVal R (D := D) ((predXR R D : (TwistEnd.dga (p1PredData R D)).A) * predC R D k.castSucc) i .e =
    pVal R (pSingle R (.r0c k) .e (eV R 4)) i .e from congrArg (fun M ↦ pVal R M i .e) (predXR_mul_predC R D k)]
  simp [val_pSingle, PredIdx.base, eV_idem]

private def tri1_0_to : (Fin 3 ⊕ Fin 9) ⊕ (Fin 3 ⊕ Fin 3) → Fin 5 × PredIdx
  | .inl (.inl 0) => (0, .p1r) | .inl (.inl 1) => (0, .p1x) | .inl (.inl 2) => (1, .r0a 0)
  | .inl (.inr 0) => (0, .p1y) | .inl (.inr 1) => (1, .r0a 1)
  | .inl (.inr 2) => (1, .r0b 0) | .inl (.inr 3) => (1, .r0b 1)
  | .inl (.inr 4) => (1, .r0q 0) | .inl (.inr 5) => (1, .r0q 1) | .inl (.inr 6) => (1, .r0q 2)
  | .inl (.inr 7) => (1, .r0qr 0) | .inl (.inr 8) => (1, .r0qr 1)
  | .inr (.inl k) => (1, .r0c k)
  | .inr (.inr 0) => (2, .e) | .inr (.inr 1) => (3, .e) | .inr (.inr 2) => (4, .e)

private def tri1_1_to : (Fin 8 ⊕ Fin 8) ⊕ (Fin 4 ⊕ Fin 4) → Fin 8 × PredIdx
  | .inl (.inl 0) => (0, .p0) | .inl (.inl 1) => (1, .p1r)
  | .inl (.inl 2) => (1, .p1x) | .inl (.inl 3) => (1, .p1y)
  | .inl (.inl 4) => (2, .p1r) | .inl (.inl 5) => (2, .p1x)
  | .inl (.inl 6) => (3, .r1a 0) | .inl (.inl 7) => (3, .r1a 1)
  | .inl (.inr 0) => (2, .p1y) | .inl (.inr 1) => (3, .r1a 2)
  | .inl (.inr 2) => (3, .r1b 0) | .inl (.inr 3) => (3, .r1b 1)
  | .inl (.inr 4) => (3, .r1b 2) | .inl (.inr 5) => (3, .r1qx)
  | .inl (.inr 6) => (3, .r1qy) | .inl (.inr 7) => (3, .r1qr)
  | .inr (.inl k) => (3, .r1c k)
  | .inr (.inr 0) => (4, .e) | .inr (.inr 1) => (5, .e)
  | .inr (.inr 2) => (6, .e) | .inr (.inr 3) => (7, .e)

set_option maxHeartbeats 3200000 in
/-- Test 5 (`p1TestTri1_0`): eliminate `((1, .r0c k), (2+k, .e))` and split into `P0Zero` and `predS9Data`. -/
theorem predTestTri1_0_acyclic (hφ : PredBasicAgree R D H φ)
    (hr1 : ∀ k : Fin 3, φ.toAlgebraHom (ar1 R k) = 0) :
    IsAcyclic (p1PredInduceSub R D φ hv (p1TestTri1_0 R true)) := by
  let t := p1TestTri1_0 R true
  let e : (Fin 3 ⊕ Fin 9) ⊕ (Fin 3 ⊕ Fin 3) ≃ { p : Fin 5 × PredIdx // p.2.vert = ptV' t p.1 } :=
    { toFun := fun
        | .inl (.inl 0) => ⟨(0, .p1r), rfl⟩ | .inl (.inl 1) => ⟨(0, .p1x), rfl⟩ | .inl (.inl 2) => ⟨(1, .r0a 0), rfl⟩
        | .inl (.inr 0) => ⟨(0, .p1y), rfl⟩ | .inl (.inr 1) => ⟨(1, .r0a 1), rfl⟩
        | .inl (.inr 2) => ⟨(1, .r0b 0), rfl⟩ | .inl (.inr 3) => ⟨(1, .r0b 1), rfl⟩
        | .inl (.inr 4) => ⟨(1, .r0q 0), rfl⟩ | .inl (.inr 5) => ⟨(1, .r0q 1), rfl⟩ | .inl (.inr 6) => ⟨(1, .r0q 2), rfl⟩
        | .inl (.inr 7) => ⟨(1, .r0qr 0), rfl⟩ | .inl (.inr 8) => ⟨(1, .r0qr 1), rfl⟩
        | .inr (.inl k) => ⟨(1, .r0c k), rfl⟩
        | .inr (.inr 0) => ⟨(2, .e), rfl⟩ | .inr (.inr 1) => ⟨(3, .e), rfl⟩ | .inr (.inr 2) => ⟨(4, .e), rfl⟩
      invFun := fun ⟨(a, i), ha⟩ ↦ match a.1, i with
        | 0, .p1r => .inl (.inl 0) | 0, .p1x => .inl (.inl 1) | 0, .p1y => .inl (.inr 0)
        | 1, .r0a 0 => .inl (.inl 2) | 1, .r0a 1 => .inl (.inr 1)
        | 1, .r0b 0 => .inl (.inr 2) | 1, .r0b 1 => .inl (.inr 3)
        | 1, .r0c k => .inr (.inl k)
        | 1, .r0q 0 => .inl (.inr 4) | 1, .r0q 1 => .inl (.inr 5) | 1, .r0q 2 => .inl (.inr 6)
        | 1, .r0qr 0 => .inl (.inr 7) | 1, .r0qr 1 => .inl (.inr 8)
        | 2, .e => .inr (.inr 0) | 3, .e => .inr (.inr 1) | 4, .e => .inr (.inr 2)
        | _, _ => .inl (.inl 0)
      left_inv := fun x ↦ by
        rcases x with (a | a) | (a | a) <;> fin_cases a <;> rfl
      right_inv := fun ⟨(a, i), ha⟩ ↦ by
        have hv0 : i.vert = ![1, 2, 4, 4, 4] a := ha
        fin_cases a <;> cases i with
          | r0a k | r0b k | r0qr k => fin_cases k <;> first | (simp [PredIdx.vert] at hv0; done) | rfl
          | r0c k | r0q k => fin_cases k <;> first | (simp [PredIdx.vert] at hv0; done) | rfl
          | _ => first | (simp [PredIdx.vert] at hv0; done) | rfl }
  let T := reindex (p1PredInduceSub R D φ hv t) e
  have he_eq : ∀ x, (e x).1 = tri1_0_to x := fun x ↦ by
    rcases x with (a | a) | (a | a) <;> fin_cases a <;> rfl
  let d0 : Fin 5 → Fin 5 → (p1Alg R true).A := fun a b ↦ ptDel' t a b
  let g0 : Fin 5 → ℤ := fun a ↦ ptDeg' t a
  have h01 : d0 0 1 = ah1 R := rfl
  have hg0_0 : g0 0 = 1 := rfl
  have hg0_1 : g0 1 = 0 := rfl
  have hT_ne : ∀ (x y), (tri1_0_to x).1 ≠ (tri1_0_to y).1 →
      T.δ x y = pVal R (D := D) (φ.toAlgebraHom (d0 (tri1_0_to x).1 (tri1_0_to y).1)) (tri1_0_to x).2 (tri1_0_to y).2 :=
    fun x y hab ↦ ind_re_ne (t := t) e (he_eq x) (he_eq y) hab
  have hT_eq : ∀ (x y), (tri1_0_to x).1 = (tri1_0_to y).1 →
      T.δ x y = ((g0 (tri1_0_to x).1).negOnePow : ℤ) • p1PredDelta R D (tri1_0_to x).2 (tri1_0_to y).2 :=
    fun x y hab ↦ ind_re_eq (t := t) e (he_eq x) ((he_eq y).trans (Prod.ext hab.symm rfl))
  have hT_eq0 : ∀ (x y), (tri1_0_to x).1 = (tri1_0_to y).1 →
      p1PredDelta R D (tri1_0_to x).2 (tri1_0_to y).2 = 0 → T.δ x y = 0 :=
    fun x y hab hd ↦ by rw [hT_eq x y hab, hd, smul_zero]
  have hT_gt : ∀ (x y), (tri1_0_to y).1.1 < (tri1_0_to x).1.1 → T.δ x y = 0 :=
    fun x y h ↦ ind_re_gt (t := t) e (he_eq x) (he_eq y) h
  have hc_eq : ∀ c : Fin 3, tri1_0_to (.inr (.inr c)) = (⟨c.1 + 2, by omega⟩, .e) := fun c ↦ by
    fin_cases c <;> rfl
  have hcolE : ∀ (j : Fin 3 ⊕ Fin 9) (c : Fin 3), T.δ (.inl j) (.inr (.inr c)) = 0 := by
    intro j c
    have h0 : ∀ (k : Fin 3) (i : PredIdx) (hi : ∀ m : Fin 3, i ≠ .r0c m),
        pVal R (φ.toAlgebraHom ((xR R * ac R k.castSucc : pathAlgebra R (P1V true)))) i .e = 0 := by
      intro k i hi; rw [phi_mul φ, hφ.xR, hφ.c]
      exact (val_predXR_mul_predC (D := D) k i).trans (ite_eq_right (hi k))
    have hcol : ∀ (a : Fin 5) (c : Fin 3) (i : PredIdx),
        (a.1 = 0 → pVal R (φ.toAlgebraHom (d0 a ⟨c.1 + 2, by omega⟩)) i .e = 0) ∧
        (a.1 = 1 → (∀ m : Fin 3, i ≠ .r0c m) →
          pVal R (φ.toAlgebraHom (d0 a ⟨c.1 + 2, by omega⟩)) i .e = 0) := by
      intro a c i
      fin_cases a <;> dsimp only <;> constructor <;> intro ha
      · have heq : d0 ⟨0, by decide⟩ ⟨c.1 + 2, by omega⟩ = ar1 R c := by fin_cases c <;> rfl
        rw [heq, hr1]; rfl
      · exact absurd ha (by decide)
      · exact absurd ha (by decide)
      · intro hi
        have heq : d0 ⟨1, by decide⟩ ⟨c.1 + 2, by omega⟩ =
            (xR R * ac R c.castSucc : pathAlgebra R (P1V true)) := by fin_cases c <;> rfl
        rw [heq]; exact h0 c i hi
      all_goals first | exact absurd ha (by decide) | (intro; exact absurd ha (by decide))
    have hne : (tri1_0_to (.inl j)).1 ≠ (tri1_0_to (.inr (.inr c))).1 := by
      rw [hc_eq]; rcases j with j | j <;> fin_cases j <;> dsimp only [tri1_0_to] <;> exact Fin.ne_of_val_ne (by dsimp only; omega)
    rw [hT_ne (.inl j) (.inr (.inr c)) hne, hc_eq]
    rcases j with j | j <;> fin_cases j <;> dsimp only [tri1_0_to]
    · exact (hcol 0 c .p1r).1 rfl
    · exact (hcol 0 c .p1x).1 rfl
    · exact (hcol 1 c (.r0a 0)).2 rfl (fun _ h ↦ by cases h)
    · exact (hcol 0 c .p1y).1 rfl
    · exact (hcol 1 c (.r0a 1)).2 rfl (fun _ h ↦ by cases h)
    · exact (hcol 1 c (.r0b 0)).2 rfl (fun _ h ↦ by cases h)
    · exact (hcol 1 c (.r0b 1)).2 rfl (fun _ h ↦ by cases h)
    · exact (hcol 1 c (.r0q 0)).2 rfl (fun _ h ↦ by cases h)
    · exact (hcol 1 c (.r0q 1)).2 rfl (fun _ h ↦ by cases h)
    · exact (hcol 1 c (.r0q 2)).2 rfl (fun _ h ↦ by cases h)
    · exact (hcol 1 c (.r0qr 0)).2 rfl (fun _ h ↦ by cases h)
    · exact (hcol 1 c (.r0qr 1)).2 rfl (fun _ h ↦ by cases h)
  let T12 : Data (vAlg R) (Fin 3 ⊕ Fin 9) :=
    { deg := fun x ↦ T.deg (.inl x)
      f := fun x ↦ T.f (.inl x)
      f_mem := fun x ↦ T.f_mem (.inl x)
      f_idem := fun x ↦ T.f_idem (.inl x)
      f_d := fun x ↦ T.f_d (.inl x)
      δ := fun j i ↦ T.δ (.inl j) (.inl i)
      δ_mem := fun j i ↦ T.δ_mem (.inl j) (.inl i)
      δ_left := fun j i ↦ T.δ_left (.inl j) (.inl i)
      δ_right := fun j i ↦ T.δ_right (.inl j) (.inl i)
      mc := fun j l ↦ by
        have hmc := T.mc (.inl j) (.inl l)
        rw [Fintype.sum_sum_type] at hmc
        have hz1 : ∀ c : Fin 3, T.δ (.inl j) (.inr (.inl c)) * T.δ (.inr (.inl c)) (.inl l) = 0 := fun c ↦ by
          refine mul_eq_zero_of_left ?_ _
          have hp0 : ∀ p : PredIdx, p = .p1r ∨ p = .p1x ∨ p = .p1y →
              pVal R (φ.toAlgebraHom (ah1 R)) p (.r0c c) = 0 := fun p hp ↦ by
            rw [hφ.h1, val_predH1_eq p hp]; rcases hp with rfl | rfl | rfl <;> rfl
          rcases j with j | j <;> fin_cases j <;>
            first
              | (apply hT_eq0 <;> (dsimp only [tri1_0_to] <;> rfl))
              | (refine (hT_ne _ _ ?_).trans ?_ <;>
                 [(dsimp only [tri1_0_to] <;> decide); (dsimp only [tri1_0_to]; rw [h01]; exact hp0 _ (by simp))])
        have hzr : (∑ c : Fin 3 ⊕ Fin 3, T.δ (.inl j) (.inr c) * T.δ (.inr c) (.inl l)) = 0 := by
          rw [Fintype.sum_sum_type]; simp only [hcolE, zero_mul, hz1, Finset.sum_const_zero, add_zero]
        rw [hzr, add_zero] at hmc; exact hmc }
  refine isAcyclic_of_reindex_t e (isAcyclic_of_diagGauss T T12 (fun _ ↦ 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun c ↦ by fin_cases c <;> rfl) (fun c ↦ by fin_cases c <;> rfl)
    (fun c₁ c₂ ↦ by apply hT_eq0 <;> (dsimp only [tri1_0_to] <;> rfl))
    (fun c₁ c₂ ↦ by
      refine (hT_ne _ _ ?_).trans ?_
      · rw [hc_eq]; dsimp only [tri1_0_to]; exact Fin.ne_of_val_ne (by dsimp only; omega)
      · rw [hc_eq]; dsimp only [tri1_0_to]
        rw [show d0 1 ⟨c₂.1 + 2, by omega⟩ = (xR R * ac R c₂.castSucc : pathAlgebra R (P1V true)) from by fin_cases c₂ <;> rfl,
            phi_mul φ, hφ.xR, hφ.c]
        refine (val_predXR_mul_predC (D := D) c₂ (.r0c c₁)).trans ?_
        by_cases h : c₁ = c₂
        · subst h; simp only [↓reduceIte, Units.val_one, one_zsmul]; rfl
        · simp only [h, ↓reduceIte, PredIdx.r0c.injEq])
    (fun j i ↦ by simp [T12, hcolE]) ?_)
  have hp : ∀ j i : Fin 3 ⊕ Fin 9, i.isLeft → ¬ j.isLeft → T12.δ j i = 0 := by
    rintro (j | j) (i | i) hi hj
    · exact absurd rfl hj
    · exact absurd hi (by simp)
    · change T.δ (.inl (.inr j)) (.inl (.inl i)) = 0
      by_cases hj0 : j.1 = 0
      · have hj : j = 0 := Fin.ext hj0; subst hj
        fin_cases i <;>
          first
            | (apply hT_eq0 <;> (dsimp only [tri1_0_to] <;> rfl))
            | (refine (hT_ne _ _ ?_).trans ?_ <;>
               [(dsimp only [tri1_0_to] <;> decide);
                (dsimp only [tri1_0_to]; rw [h01, hφ.h1]; exact val_predH1_eq .p1y (by simp) _)])
      · have hj1 : (tri1_0_to (.inl (.inr j))).1 = 1 := by
          fin_cases j <;> first | exact absurd rfl hj0 | rfl
        by_cases hi2 : i.1 = 2
        · have hi' : i = 2 := Fin.ext hi2; subst hi'
          apply hT_eq0
          · exact hj1
          · fin_cases j <;> first | exact absurd rfl hj0 | rfl
        · apply hT_gt; rw [hj1]
          fin_cases i <;> first | exact absurd rfl hi2 | decide
    · exact absurd hi (by simp)
  refine isAcyclic_of_split T12 (fun x ↦ x.isLeft) hp ?_ ?_
  · let e3 : { x : Fin 3 ⊕ Fin 9 // x.isLeft } ≃ Fin 3 :=
      { toFun := fun ⟨x, _⟩ ↦ match x with | .inl k => k | .inr _ => 0
        invFun := fun k ↦ ⟨.inl k, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases x with _ | _ <;> first | rfl | exact nomatch hx
        right_inv := fun _ ↦ rfl }
    let ε3 : Fin 3 → ℤˣ := ![1, 1, -1]
    refine isAcyclic_of_congr (T₁ := reindex (changeSign (shift _ 1) ε3) e3)
      (fun ⟨x, hx⟩ ↦ by rcases x with k | _ <;> first | (fin_cases k <;> rfl) | exact nomatch hx)
      (fun ⟨x, hx⟩ ↦ by rcases x with k | _ <;> first | (fin_cases k <;> rfl) | exact nomatch hx)
      (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
        rcases j with j | _ <;> [skip; exact nomatch hj]
        rcases i with i | _ <;> [skip; exact nomatch hi]
        fin_cases j <;> fin_cases i <;>
          (symm; change T.δ _ _ = _;
           first
            | (refine (hT_gt _ _ ?_).trans ?_ <;>
               [(dsimp only [tri1_0_to] <;> decide);
                (symm; simp only [e3, ε3, reindex, changeSign, shift, mkVCol, smul_zero, Equiv.coe_fn_mk])])
            | (refine (hT_eq _ _ ?_).trans ?_ <;>
               [(dsimp only [tri1_0_to] <;> rfl);
                (dsimp only [tri1_0_to]; symm; simp [e3, ε3, reindex, changeSign, shift, p1PredDelta, mkVCol, hg0_0, hg0_1, np_0, np_1, Equiv.coe_fn_mk])])
            | (refine (hT_ne _ _ ?_).trans ?_ <;>
               [(dsimp only [tri1_0_to] <;> decide);
                (dsimp only [tri1_0_to]; rw [h01, hφ.h1, val_predH1_eq _ (by simp)];
                 simp [e3, ε3, reindex, changeSign, shift, mkVCol, np_1, Equiv.coe_fn_mk])])))
      (isAcyclic_reindex e3 (isAcyclic_changeSign ε3 (isAcyclic_shift 1 (p0ZeroV_acyclic R))))
  · let e9 : { x : Fin 3 ⊕ Fin 9 // ¬ x.isLeft } ≃ Fin 9 :=
      { toFun := fun ⟨x, _⟩ ↦ match x with | .inr k => k | .inl _ => 0
        invFun := fun k ↦ ⟨.inr k, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases x with _ | _ <;> first | rfl | exact nomatch hx rfl
        right_inv := fun _ ↦ rfl }
    refine isAcyclic_of_congr (T₁ := reindex (predS9Data R D H) e9)
      (fun ⟨x, hx⟩ ↦ by rcases x with _ | k <;> first | exact nomatch hx rfl | (fin_cases k <;> rfl))
      (fun ⟨x, hx⟩ ↦ by rcases x with _ | k <;> first | exact nomatch hx rfl | (fin_cases k <;> rfl))
      (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
        rcases j with _ | j; exact nomatch hj rfl
        rcases i with _ | i; exact nomatch hi rfl
        symm
        change T.δ (.inl (.inr j)) (.inl (.inr i)) = (predS9Data R D H).δ j i
        fin_cases j <;> fin_cases i <;>
          (rw [predS9_delta];
           first
            | (apply hT_gt; dsimp only [tri1_0_to] <;> decide)
            | (apply hT_eq0 <;> (dsimp only [tri1_0_to] <;> rfl))
            | (refine (hT_eq _ _ ?_).trans ?_ <;>
               [(dsimp only [tri1_0_to] <;> rfl);
                (dsimp only [tri1_0_to]; simp only [hg0_0, hg0_1, np_0, np_1, one_zsmul, neg_one_zsmul, smul_zero];
                 first | rfl | simp only [p1PredDelta, qR0S, qR0R, predQ0, predQ1,
                   Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
                   p1V_mul, mul_neg, neg_neg] |
                   simp [p1PredDelta, qR0S, qR0R, predQ0, predQ1, p1V_mul, mul_neg, neg_neg])])
            | (refine (hT_ne _ _ ?_).trans ?_ <;>
               [(dsimp only [tri1_0_to] <;> decide);
                (dsimp only [tri1_0_to]; rw [h01, hφ.h1]; exact val_predH1_eq .p1y (by simp) _)])))
      (isAcyclic_reindex e9 (predS9_acyclic R D H))

set_option maxHeartbeats 5600000 in
/-- Test 6 (`p1TestTri1_1`): eliminate `((3, .r1c k), (4+k, .e))`, split off `predS8Data`,
eliminate `((0, .p0), (1, .p1y))`, and split the remaining 6 vertices into two `P0Zero` copies. -/
theorem predTestTri1_1_acyclic (hφ : PredBasicAgree R D H φ)
    (hr1 : ∀ k : Fin 3, φ.toAlgebraHom (ar1 R k) = 0)
    (hr1S : ∀ k : Fin 4, φ.toAlgebraHom (pA R (.rel1S k) rfl) = 0) :
    IsAcyclic (p1PredInduceSub R D φ hv (p1TestTri1_1 R true)) := by
  let t := p1TestTri1_1 R true
  have hAlpha : ∀ k : Fin 4, φ.toAlgebraHom (tri1Alpha R k) = 0 := fun k ↦ by
    fin_cases k <;> simp [tri1Alpha, hr1, phi_mul φ, hφ.cR]
  have hBeta : ∀ k : Fin 4, φ.toAlgebraHom (tri1Beta R k) = 0 := fun k ↦ by
    fin_cases k <;> simp [tri1Beta, hr1, phi_sub φ, phi_mul φ, hφ.cR]
  have hGamma : ∀ k : Fin 4, φ.toAlgebraHom (tri1Gamma R k) = 0 := fun k ↦ by
    fin_cases k <;> simp [tri1Gamma, hr1S, phi_neg φ]
  let e : (Fin 8 ⊕ Fin 8) ⊕ (Fin 4 ⊕ Fin 4) ≃ { p : Fin 8 × PredIdx // p.2.vert = ptV' t p.1 } :=
    { toFun := fun
        | .inl (.inl 0) => ⟨(0, .p0), rfl⟩ | .inl (.inl 1) => ⟨(1, .p1r), rfl⟩
        | .inl (.inl 2) => ⟨(1, .p1x), rfl⟩ | .inl (.inl 3) => ⟨(1, .p1y), rfl⟩
        | .inl (.inl 4) => ⟨(2, .p1r), rfl⟩ | .inl (.inl 5) => ⟨(2, .p1x), rfl⟩
        | .inl (.inl 6) => ⟨(3, .r1a 0), rfl⟩ | .inl (.inl 7) => ⟨(3, .r1a 1), rfl⟩
        | .inl (.inr 0) => ⟨(2, .p1y), rfl⟩ | .inl (.inr 1) => ⟨(3, .r1a 2), rfl⟩
        | .inl (.inr 2) => ⟨(3, .r1b 0), rfl⟩ | .inl (.inr 3) => ⟨(3, .r1b 1), rfl⟩
        | .inl (.inr 4) => ⟨(3, .r1b 2), rfl⟩ | .inl (.inr 5) => ⟨(3, .r1qx), rfl⟩
        | .inl (.inr 6) => ⟨(3, .r1qy), rfl⟩ | .inl (.inr 7) => ⟨(3, .r1qr), rfl⟩
        | .inr (.inl k) => ⟨(3, .r1c k), rfl⟩
        | .inr (.inr 0) => ⟨(4, .e), rfl⟩ | .inr (.inr 1) => ⟨(5, .e), rfl⟩
        | .inr (.inr 2) => ⟨(6, .e), rfl⟩ | .inr (.inr 3) => ⟨(7, .e), rfl⟩
      invFun := fun ⟨(a, i), _⟩ ↦ match a.1, i with
        | 0, .p0 => .inl (.inl 0) | 1, .p1r => .inl (.inl 1) | 1, .p1x => .inl (.inl 2) | 1, .p1y => .inl (.inl 3)
        | 2, .p1r => .inl (.inl 4) | 2, .p1x => .inl (.inl 5) | 2, .p1y => .inl (.inr 0)
        | 3, .r1a 0 => .inl (.inl 6) | 3, .r1a 1 => .inl (.inl 7) | 3, .r1a 2 => .inl (.inr 1)
        | 3, .r1b 0 => .inl (.inr 2) | 3, .r1b 1 => .inl (.inr 3) | 3, .r1b 2 => .inl (.inr 4)
        | 3, .r1c k => .inr (.inl k)
        | 3, .r1qx => .inl (.inr 5) | 3, .r1qy => .inl (.inr 6) | 3, .r1qr => .inl (.inr 7)
        | 4, .e => .inr (.inr 0) | 5, .e => .inr (.inr 1) | 6, .e => .inr (.inr 2) | 7, .e => .inr (.inr 3)
        | _, _ => .inl (.inl 0)
      left_inv := fun x ↦ by rcases x with (a | a) | (a | a) <;> fin_cases a <;> rfl
      right_inv := fun ⟨(a, i), ha⟩ ↦ by
        have hv1 : i.vert = ![0, 1, 1, 3, 4, 4, 4, 4] a := ha
        fin_cases a <;> cases i with
          | r1a k | r1b k => fin_cases k <;> first | (simp [PredIdx.vert] at hv1; done) | rfl
          | r1c k => fin_cases k <;> first | (simp [PredIdx.vert] at hv1; done) | rfl
          | _ => first | (simp [PredIdx.vert] at hv1; done) | rfl }
  let T := reindex (p1PredInduceSub R D φ hv t) e
  have he_eq : ∀ x, (e x).1 = tri1_1_to x := fun x ↦ by
    rcases x with (a | a) | (a | a) <;> fin_cases a <;> rfl
  let d1 : Fin 8 → Fin 8 → (p1Alg R true).A := fun a b ↦ ptDel' t a b
  let g1 : Fin 8 → ℤ := fun a ↦ ptDeg' t a
  have hT_ne : ∀ (x y), (tri1_1_to x).1 ≠ (tri1_1_to y).1 →
      T.δ x y = pVal R (D := D) (φ.toAlgebraHom (d1 (tri1_1_to x).1 (tri1_1_to y).1)) (tri1_1_to x).2 (tri1_1_to y).2 :=
    fun x y hab ↦ ind_re_ne (t := t) e (he_eq x) (he_eq y) hab
  have hT_eq : ∀ (x y), (tri1_1_to x).1 = (tri1_1_to y).1 →
      T.δ x y = ((g1 (tri1_1_to x).1).negOnePow : ℤ) • p1PredDelta R D (tri1_1_to x).2 (tri1_1_to y).2 :=
    fun x y hab ↦ ind_re_eq (t := t) e (he_eq x) ((he_eq y).trans (Prod.ext hab.symm rfl))
  have hT_eq0 : ∀ (x y), (tri1_1_to x).1 = (tri1_1_to y).1 →
      p1PredDelta R D (tri1_1_to x).2 (tri1_1_to y).2 = 0 → T.δ x y = 0 :=
    fun x y hab hd ↦ by rw [hT_eq x y hab, hd, smul_zero]
  have hT_gt : ∀ (x y), (tri1_1_to y).1.1 < (tri1_1_to x).1.1 → T.δ x y = 0 :=
    fun x y h ↦ ind_re_gt (t := t) e (he_eq x) (he_eq y) h
  have h01 : d1 0 1 = yP R := rfl
  have h02 : d1 0 2 = (-(xP R) : pathAlgebra R (P1V true)) := rfl
  have h03 : d1 0 3 = ah0 R := rfl
  have h13 : d1 1 3 = (ah1 R * xR R : pathAlgebra R (P1V true)) := rfl
  have h23 : d1 2 3 = (ah1 R * yR R : pathAlgebra R (P1V true)) := rfl
  have hg1_1 : g1 1 = 0 := rfl
  have hg1_2 : g1 2 = 0 := rfl
  have hg1_3 : g1 3 = -1 := rfl
  have hc_eq : ∀ c : Fin 4, tri1_1_to (.inr (.inr c)) = (⟨c.1 + 4, by omega⟩, .e) := fun c ↦ by
    fin_cases c <;> rfl
  have hcolE : ∀ (j : Fin 8 ⊕ Fin 8) (c : Fin 4), T.δ (.inl j) (.inr (.inr c)) = 0 := by
    intro j c
    have h0g : ∀ c : Fin 4, φ.toAlgebraHom (d1 0 ⟨c.1 + 4, by omega⟩) = 0 := fun c ↦ by
      have heq : d1 0 ⟨c.1 + 4, by omega⟩ = tri1Gamma R c := by fin_cases c <;> rfl
      rw [heq]; exact hGamma c
    have h1a : ∀ c : Fin 4, φ.toAlgebraHom (d1 1 ⟨c.1 + 4, by omega⟩) = 0 := fun c ↦ by
      have heq : d1 1 ⟨c.1 + 4, by omega⟩ = (-(tri1Alpha R c) : pathAlgebra R (P1V true)) := by fin_cases c <;> rfl
      rw [heq, phi_neg φ, hAlpha c, neg_zero]
    have h2b : ∀ c : Fin 4, φ.toAlgebraHom (d1 2 ⟨c.1 + 4, by omega⟩) = 0 := fun c ↦ by
      have heq : d1 2 ⟨c.1 + 4, by omega⟩ = (-(tri1Beta R c) : pathAlgebra R (P1V true)) := by fin_cases c <;> rfl
      rw [heq, phi_neg φ, hBeta c, neg_zero]
    have h3c : ∀ (c : Fin 4) (i : PredIdx), (∀ m : Fin 4, i ≠ .r1c m) →
        pVal R (D := D) (φ.toAlgebraHom (d1 3 ⟨c.1 + 4, by omega⟩)) i .e = 0 := fun c i hi ↦ by
      have heq : d1 3 ⟨c.1 + 4, by omega⟩ = ac R c := by fin_cases c <;> rfl
      rw [heq, hφ.c, predC, val_pSingle]; simp [hi c]
    have hne : (tri1_1_to (.inl j)).1 ≠ (tri1_1_to (.inr (.inr c))).1 := by
      rw [hc_eq]; rcases j with j | j <;> fin_cases j <;> dsimp only [tri1_1_to] <;> exact Fin.ne_of_val_ne (by dsimp only; omega)
    rw [hT_ne (.inl j) (.inr (.inr c)) hne, hc_eq]
    rcases j with j | j <;> fin_cases j <;> dsimp only [tri1_1_to]
    · rw [h0g c]; rfl
    · rw [h1a c]; rfl
    · rw [h1a c]; rfl
    · rw [h1a c]; rfl
    · rw [h2b c]; rfl
    · rw [h2b c]; rfl
    · exact h3c c (.r1a 0) (fun _ h ↦ by cases h)
    · exact h3c c (.r1a 1) (fun _ h ↦ by cases h)
    · rw [h2b c]; rfl
    · exact h3c c (.r1a 2) (fun _ h ↦ by cases h)
    · exact h3c c (.r1b 0) (fun _ h ↦ by cases h)
    · exact h3c c (.r1b 1) (fun _ h ↦ by cases h)
    · exact h3c c (.r1b 2) (fun _ h ↦ by cases h)
    · exact h3c c .r1qx (fun _ h ↦ by cases h)
    · exact h3c c .r1qy (fun _ h ↦ by cases h)
    · exact h3c c .r1qr (fun _ h ↦ by cases h)
  have hcolC : ∀ (j : Fin 8 ⊕ Fin 8) (c : Fin 4), T.δ (.inl j) (.inr (.inl c)) = 0 := by
    intro j c
    have hxrc : ∀ p, p = .p1r ∨ p = .p1x ∨ p = .p1y →
        pVal R (predH1 R D H * predXR R D) p (.r1c c) = 0 := fun p hp ↦ by
      change ∑ l : PredIdx, pVal R (predH1 R D H) p l * pVal R (predXR R D) l (.r1c c) = 0
      apply Finset.sum_eq_zero; intro l _
      cases l with
      | r0c _ => rw [val_predH1_eq p hp]; rcases hp with rfl | rfl | rfl <;> exact zero_mul _
      | _ =>
        rw [show pVal R (predXR R D) _ (.r1c c) = 0 from by
          unfold predXR; simp [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle], mul_zero]
    rcases j with j | j <;> fin_cases j <;>
      first
        | (apply hT_eq0 <;> (dsimp only [tri1_1_to] <;> rfl))
        | (refine (hT_ne _ _ ?_).trans ?_ <;>
           [(dsimp only [tri1_1_to] <;> decide);
            (dsimp only [tri1_1_to];
             first
              | (rw [h03, hφ.h0, predH0, pVal_add, val_pSingle, val_pSingle]; simp)
              | (rw [h13, phi_mul φ, hφ.h1, hφ.xR]; exact hxrc _ (by simp))
              | (rw [h23, phi_mul φ, hφ.h1, hφ.yR]; exact val_predH1_mul_YR _ (by simp) _ rfl))])
  let T16 : Data (vAlg R) (Fin 8 ⊕ Fin 8) :=
    { deg := fun x ↦ T.deg (.inl x), f := fun x ↦ T.f (.inl x),
      f_mem := fun x ↦ T.f_mem (.inl x), f_idem := fun x ↦ T.f_idem (.inl x), f_d := fun x ↦ T.f_d (.inl x),
      δ := fun j i ↦ T.δ (.inl j) (.inl i), δ_mem := fun j i ↦ T.δ_mem (.inl j) (.inl i),
      δ_left := fun j i ↦ T.δ_left (.inl j) (.inl i), δ_right := fun j i ↦ T.δ_right (.inl j) (.inl i),
      mc := fun j l ↦ by
        have hmc := T.mc (.inl j) (.inl l)
        rw [Fintype.sum_sum_type] at hmc
        have hzr : (∑ c : Fin 4 ⊕ Fin 4, T.δ (.inl j) (.inr c) * T.δ (.inr c) (.inl l)) = 0 := by
          rw [Fintype.sum_sum_type]; simp only [hcolE, hcolC, zero_mul, Finset.sum_const_zero, add_zero]
        rw [hzr, add_zero] at hmc; exact hmc }
  refine isAcyclic_of_reindex_t e (isAcyclic_of_diagGauss T T16 (fun _ ↦ 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun c ↦ by fin_cases c <;> rfl) (fun c ↦ by fin_cases c <;> rfl)
    (fun c₁ c₂ ↦ by apply hT_eq0 <;> (dsimp only [tri1_1_to] <;> rfl))
    (fun c₁ c₂ ↦ by
      refine (hT_ne _ _ ?_).trans ?_
      · rw [hc_eq]; dsimp only [tri1_1_to]; exact Fin.ne_of_val_ne (by dsimp only; omega)
      · rw [hc_eq]; dsimp only [tri1_1_to]
        rw [show d1 3 ⟨c₂.1 + 4, by omega⟩ = ac R c₂ from by fin_cases c₂ <;> rfl,
            hφ.c, predC, val_pSingle]
        simp only [PredIdx.base, eV_idem, and_true, PredIdx.r1c.injEq, Units.val_one, one_zsmul]
        by_cases h : c₁ = c₂
        · subst h; simp only [↓reduceIte]; rfl
        · simp only [h, ↓reduceIte])
    (fun j i ↦ by simp [T16, hcolE]) ?_)
  have hp : ∀ j i : Fin 8 ⊕ Fin 8, i.isLeft → ¬ j.isLeft → T16.δ j i = 0 := by
    rintro (j | j) (i | i) hi hj
    · exact absurd rfl hj
    · exact absurd hi (by simp)
    · change T.δ (.inl (.inr j)) (.inl (.inl i)) = 0
      by_cases hj0 : j.1 = 0
      · have hj : j = 0 := Fin.ext hj0; subst hj
        fin_cases i <;>
          first
            | (apply hT_gt; dsimp only [tri1_1_to] <;> decide)
            | (apply hT_eq0 <;> (dsimp only [tri1_1_to] <;> rfl))
            | (refine (hT_ne _ _ ?_).trans ?_ <;>
               [(dsimp only [tri1_1_to] <;> decide);
                (dsimp only [tri1_1_to]; rw [h23, phi_mul φ, hφ.h1, hφ.yR];
                 refine (val_predH1_mul_YR .p1y (by simp) _ rfl).trans ?_;
                 first | rfl | exact val_predH1_eq .p1y (by simp) _)])
      · have hj3 : (tri1_1_to (.inl (.inr j))).1 = 3 := by
          fin_cases j <;> first | exact absurd rfl hj0 | rfl
        by_cases hi5 : i.1 ≤ 5
        · apply hT_gt; rw [hj3]
          fin_cases i <;> (dsimp only at hi5; first | omega | decide)
        · have hi67 : (tri1_1_to (.inl (.inl i))).1 = 3 := by
            fin_cases i <;> (dsimp only at hi5; first | omega | rfl)
          apply hT_eq0 _ _ (hj3.trans hi67.symm)
          have hri : i = 6 ∨ i = 7 := by omega
          rcases hri with rfl | rfl <;> fin_cases j <;> first | exact absurd rfl hj0 | rfl
    · exact absurd hi (by simp)
  refine isAcyclic_of_split T16 (fun x ↦ x.isLeft) hp ?_ ?_
  · -- Subcomplex `Q₈` (8 gens): eliminate `((0, .p0), (1, .p1y))`, then split into two `P0Zero` copies.
    let eQ : (Fin 3 ⊕ Fin 3) ⊕ (Unit ⊕ Unit) ≃ { x : Fin 8 ⊕ Fin 8 // x.isLeft } :=
      { toFun := fun
          | .inl (.inl 0) => ⟨.inl 1, rfl⟩ | .inl (.inl 1) => ⟨.inl 2, rfl⟩ | .inl (.inl 2) => ⟨.inl 6, rfl⟩
          | .inl (.inr 0) => ⟨.inl 4, rfl⟩ | .inl (.inr 1) => ⟨.inl 5, rfl⟩ | .inl (.inr 2) => ⟨.inl 7, rfl⟩
          | .inr (.inl ()) => ⟨.inl 0, rfl⟩ | .inr (.inr ()) => ⟨.inl 3, rfl⟩
        invFun := fun ⟨x, _⟩ ↦ match x with
          | .inl 0 => .inr (.inl ()) | .inl 1 => .inl (.inl 0) | .inl 2 => .inl (.inl 1)
          | .inl 3 => .inr (.inr ()) | .inl 4 => .inl (.inr 0) | .inl 5 => .inl (.inr 1)
          | .inl 6 => .inl (.inl 2) | _ => .inl (.inr 2)
        left_inv := fun x ↦ by rcases x with (a | a) | (⟨⟩ | ⟨⟩) <;> first | (fin_cases a <;> rfl) | rfl
        right_inv := fun ⟨x, hx⟩ ↦ by rcases x with k | _ <;> first | (fin_cases k <;> rfl) | exact nomatch hx }
    let Q8 := reindex (subBy T16 _ hp) eQ
    have h0row : ∀ i : Fin 3 ⊕ Fin 3, Q8.δ (.inr (.inl ())) (.inl i) =
        if i = .inr 1 then -eV R 1 else 0 := by
      rintro (i | i) <;> fin_cases i <;>
        (change T.δ _ _ = _; refine (hT_ne _ _ ?_).trans ?_ <;>
         [(dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to] <;> decide);
          (dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to];
           first
            | (rw [h01, hφ.yP, predYP, val_pSingle]; simp)
            | (rw [h02, phi_neg φ, hφ.xP]; change -pVal R (predXP R D) .p0 _ = _; simp [predXP, val_pSingle, PredIdx.base, eV_idem])
            | (rw [h03, hφ.h0, predH0, pVal_add, val_pSingle, val_pSingle]; simp))])
    have hcol3 : ∀ j : Fin 3 ⊕ Fin 3, Q8.δ (.inl j) (.inr (.inr ())) =
        if j = .inl 0 then -p1V R (xP R) else 0 := by
      rintro (j | j) <;> fin_cases j <;>
        (change T.δ _ _ = _;
         first
          | (refine (hT_gt _ _ ?_).trans ?_ <;> [(dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to] <;> decide); simp])
          | (refine (hT_eq _ _ ?_).trans ?_ <;>
             [(dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to] <;> rfl);
              (dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to]; simp [p1PredDelta, hg1_1, hg1_2, hg1_3, np_0, np_m1])]))
    refine isAcyclic_of_reindex_t eQ ((isAcyclic_of_gaussian_unit Q8 (.inr (.inl ())) (.inr (.inr ()))
      (by decide) rfl rfl
      (by change T.δ _ _ = 0; apply hT_eq0 <;> (dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to] <;> rfl))
      (by change T.δ _ _ = 0; apply hT_eq0 <;> (dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to] <;> rfl))
      (by change T.δ _ _ = 0; apply hT_gt; dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to] <;> decide) 1
      (by change T.δ _ _ = _; refine (hT_ne _ _ (by dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to] <;> decide)).trans ?_;
          dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to]; rw [h01, hφ.yP, predYP, val_pSingle];
          simp only [↓reduceIte, PredIdx.base, eV_idem]; exact (one_zsmul _).symm)).mpr ?_)
    let e6 : Fin 3 ⊕ Fin 3 ≃ { x : (Fin 3 ⊕ Fin 3) ⊕ (Unit ⊕ Unit) // x ≠ .inr (.inl ()) ∧ x ≠ .inr (.inr ()) } :=
      { toFun := fun k ↦ ⟨.inl k, by simp, by simp⟩
        invFun := fun ⟨x, _⟩ ↦ match x with | .inl k => k | .inr _ => .inl 0
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, h1, h2⟩ ↦ by rcases x with _ | (⟨⟩ | ⟨⟩) <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 }
    refine isAcyclic_of_reindex_t e6 (isAcyclic_of_split _ (fun x ↦ x.isLeft) ?_ ?_ ?_)
    · rintro (j | j) (i | i) hi hj
      · exact absurd rfl hj
      · exact absurd hi (by simp)
      · change Q8.δ (.inl (.inr j)) (.inl (.inl i)) -
            Q8.δ (.inl (.inr j)) (.inr (.inr ())) * _ * Q8.δ (.inr (.inl ())) (.inl (.inl i)) = 0
        rw [hcol3 (.inr j), ite_eq_right (fun h ↦ by cases h), zero_mul, zero_mul, sub_zero]
        fin_cases j <;> fin_cases i <;>
          (change T.δ _ _ = 0;
           first
            | (apply hT_gt; dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to] <;> decide)
            | (apply hT_eq0 <;> (dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to] <;> rfl))
            | (refine (hT_ne _ _ ?_).trans ?_ <;>
               [(dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to] <;> decide);
                (dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to]; rw [h23, phi_mul φ, hφ.h1, hφ.yR]; exact val_predH1_mul_YR _ (by simp) _ rfl)]))
      · exact absurd hi (by simp)
    · let eL : { x : Fin 3 ⊕ Fin 3 // x.isLeft } ≃ Fin 3 :=
        { toFun := fun | ⟨.inl k, _⟩ => k | ⟨.inr _, h⟩ => nomatch h
          invFun := fun k ↦ ⟨.inl k, rfl⟩
          left_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, h⟩ => nomatch h
          right_inv := fun _ ↦ rfl }
      refine isAcyclic_of_congr (T₁ := reindex _ eL)
        (fun ⟨x, hx⟩ ↦ by rcases x with k | _ <;> first | (fin_cases k <;> rfl) | exact nomatch hx)
        (fun ⟨x, hx⟩ ↦ by rcases x with k | _ <;> first | (fin_cases k <;> rfl) | exact nomatch hx)
        (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
          rcases j with j | _ <;> [skip; exact nomatch hj]
          rcases i with i | _ <;> [skip; exact nomatch hi]
          symm
          change Q8.δ (.inl (.inl j)) (.inl (.inl i)) -
              Q8.δ (.inl (.inl j)) (.inr (.inr ())) * _ * Q8.δ (.inr (.inl ())) (.inl (.inl i)) = _
          rw [h0row (.inl i), ite_eq_right (fun h ↦ by cases h), mul_zero, sub_zero]
          fin_cases j <;> fin_cases i <;>
            (change T.δ _ _ = _;
             first
              | (apply hT_gt; dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to] <;> decide)
              | (refine (hT_eq _ _ ?_).trans ?_ <;>
                 [(dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to] <;> rfl);
                  (dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to]; simp [p1PredDelta, hg1_1, hg1_2, hg1_3, np_0, np_m1, eL, reindex, mkVCol, Equiv.coe_fn_mk])])
              | (refine (hT_ne _ _ ?_).trans ?_ <;>
                 [(dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to] <;> decide);
                  (dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to]; rw [h13, phi_mul φ, hφ.h1, hφ.xR];
                   refine (val_predH1_mul_XR _ (by simp) _ rfl).trans ?_;
                   exact val_predH1_eq _ (by simp) _)])))
        (isAcyclic_reindex eL (p0ZeroV_acyclic R))
    · let eR : { x : Fin 3 ⊕ Fin 3 // ¬ x.isLeft } ≃ Fin 3 :=
        { toFun := fun | ⟨.inr k, _⟩ => k | ⟨.inl _, h⟩ => nomatch h rfl
          invFun := fun k ↦ ⟨.inr k, by simp⟩
          left_inv := fun | ⟨.inr _, _⟩ => rfl | ⟨.inl _, h⟩ => nomatch h rfl
          right_inv := fun _ ↦ rfl }
      refine isAcyclic_of_congr (T₁ := reindex _ eR)
        (fun ⟨x, hx⟩ ↦ by rcases x with _ | k <;> first | exact nomatch hx rfl | (fin_cases k <;> rfl))
        (fun ⟨x, hx⟩ ↦ by rcases x with _ | k <;> first | exact nomatch hx rfl | (fin_cases k <;> rfl))
        (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
          rcases j with _ | j; exact nomatch hj rfl
          rcases i with _ | i; exact nomatch hi rfl
          symm
          change Q8.δ (.inl (.inr j)) (.inl (.inr i)) -
              Q8.δ (.inl (.inr j)) (.inr (.inr ())) * _ * Q8.δ (.inr (.inl ())) (.inl (.inr i)) = _
          rw [hcol3 (.inr j), ite_eq_right (fun h ↦ by cases h), zero_mul, zero_mul, sub_zero]
          fin_cases j <;> fin_cases i <;>
            (change T.δ _ _ = _;
             first
              | (apply hT_gt; dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to] <;> decide)
              | (refine (hT_eq _ _ ?_).trans ?_ <;>
                 [(dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to] <;> rfl);
                  (dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to]; simp [p1PredDelta, hg1_1, hg1_2, hg1_3, np_0, np_m1, eR, reindex, mkVCol, Equiv.coe_fn_mk])])
              | (refine (hT_ne _ _ ?_).trans ?_ <;>
                 [(dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to] <;> decide);
                  (dsimp only [eQ, Equiv.coe_fn_mk, tri1_1_to]; rw [h23, phi_mul φ, hφ.h1, hφ.yR];
                   refine (val_predH1_mul_YR _ (by simp) _ rfl).trans ?_;
                   exact val_predH1_eq _ (by simp) _)])))
        (isAcyclic_reindex eR (p0ZeroV_acyclic R))
  · -- Quotient `S₈` (8 gens): `changeSign (shift predS8Data (-1)) ![-1, 1, 1, 1, 1, 1, 1, 1]`.
    let e8 : { x : Fin 8 ⊕ Fin 8 // ¬ x.isLeft } ≃ Fin 8 :=
      { toFun := fun ⟨x, _⟩ ↦ match x with | .inr k => k | .inl _ => 0
        invFun := fun k ↦ ⟨.inr k, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases x with _ | _ <;> first | rfl | exact nomatch hx rfl
        right_inv := fun _ ↦ rfl }
    let ε8 : Fin 8 → ℤˣ := fun k ↦ if k.1 = 0 then -1 else 1
    refine isAcyclic_of_congr (T₁ := reindex (changeSign (shift (predS8Data R D H) (-1)) ε8) e8)
      (fun ⟨x, hx⟩ ↦ by rcases x with _ | k <;> first | exact nomatch hx rfl | (fin_cases k <;> rfl))
      (fun ⟨x, hx⟩ ↦ by rcases x with _ | k <;> first | exact nomatch hx rfl | (fin_cases k <;> rfl))
      (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
        rcases j with _ | j; exact nomatch hj rfl
        rcases i with _ | i; exact nomatch hi rfl
        fin_cases j <;> fin_cases i <;>
          (change _ = T.δ _ _;
           simp only [e8, ε8, reindex, changeSign, shift, predS8_delta, np_m1, Equiv.coe_fn_mk,
             Units.val_mul, Units.val_one, Units.val_neg, Nat.reduceEqDiff, ↓reduceIte, Fin.isValue,
             mul_one, one_mul, neg_mul, mul_neg, neg_neg, one_zsmul, neg_one_zsmul, smul_zero, neg_zero];
           symm;
           first
            | (apply hT_gt; dsimp only [tri1_1_to] <;> decide)
            | (apply hT_eq0 <;> (dsimp only [tri1_1_to] <;> rfl))
            | (refine (hT_eq _ _ ?_).trans ?_ <;>
               [(dsimp only [tri1_1_to] <;> rfl);
                (dsimp only [tri1_1_to]; simp only [hg1_1, hg1_2, hg1_3, np_m1, np_0, one_zsmul, neg_one_zsmul, smul_zero];
                 first | rfl | simp only [p1PredDelta, predQ0, predQ1, p1V_mul, mul_neg, neg_neg] |
                   simp [p1PredDelta, predQ0, predQ1, p1V_mul, mul_neg, neg_neg])])
            | (refine (hT_ne _ _ ?_).trans ?_ <;>
               [(dsimp only [tri1_1_to] <;> decide);
                (dsimp only [tri1_1_to]; rw [h23, phi_mul φ, hφ.h1, hφ.yR];
                 refine (val_predH1_mul_YR .p1y (by simp) _ rfl).trans ?_;
                 first | rfl | exact val_predH1_eq .p1y (by simp) _)])))
      (isAcyclic_reindex e8 (isAcyclic_changeSign ε8 (isAcyclic_shift (-1) (predS8_acyclic R D H))))

end InducedTests

end IntegralARC.ProjectiveLine
