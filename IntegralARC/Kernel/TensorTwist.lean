/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TwistedEnd
public import IntegralARC.Kernel.TwistColOps

/-! # External products and functoriality of twisted-complex endomorphism DGAs

1. `TwistEnd.pushHom`: pushes `TwistEnd.dga T` forward along any DG algebra homomorphism
   `φ : A.Hom B` to `TwistEnd.dga (TwistCol.push φ T)`.
2. `TwistCol.commProd`: given two finite twisted complexes `T₁ : TwistCol.Data E ι₁` and
   `T₂ : TwistCol.Data E ι₂` over a common DG algebra `E` whose idempotents and differentials
   graded-commute, constructs their external tensor product `TwistCol.Data E (ι₁ × ι₂)` with
   standard Koszul signs corresponding to `g_{i₁} ⊗ g_{i₂}`.
3. `TwistEnd.commProdLeftHom` / `TwistEnd.commProdRightHom`: embeds any DG algebra map
   `φ₁ : B₁.Hom (TwistEnd.dga T₁)` (resp. `φ₂ : B₂.Hom (TwistEnd.dga T₂)`) whose entries
   graded-commute with `T₂` (resp. `T₁`) into `TwistEnd.dga (commProd T₁ T₂)`.
4. `TwistEnd.commProdLeft_comm_right`: when `φ₁ a` and `φ₂ b` have entrywise graded-commuting
   values, their images under `commProdLeftHom` and `commProdRightHom` graded-commute in
   `TwistEnd.dga (commProd T₁ T₂)`.
5. `TwistCol.commProdWeight`: combines strict weight functions `w₁ : ι₁ → ℕ` and `w₂ : ι₂ → ℕ`
   into a strict weight function `fun p ↦ w₁ p.1 + w₂ p.2` on `commProd T₁ T₂`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded DifferentialGradedAlgebra

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) ttAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

lemma negOnePow_eq_of_even_sub {x y : ℤ} (h : Even (x - y)) :
    x.negOnePow = y.negOnePow := by
  rcases h with ⟨k, hk⟩
  rw [show x = y + (k + k) by omega, Int.negOnePow_add, Int.negOnePow_even _ ⟨k, rfl⟩, mul_one]

section PushHom

variable {k : Type} [CommRing k] {A B : DifferentialGradedAlgebra.{0, 0} k}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Entrywise algebra homomorphism `TwistEnd.Mat T →ₐ[k] TwistEnd.Mat (TwistCol.push φ T)`. -/
def TwistEnd.pushAlgHom (φ : A.Hom B) (T : TwistCol.Data A ι) :
    TwistEnd.Mat T →ₐ[k] TwistEnd.Mat (TwistCol.push φ T) where
  toFun M :=
    ⟨Matrix.of fun j i ↦ φ.toAlgebraHom (TwistEnd.val T M j i), fun j i ↦ by
      dsimp only [Matrix.of_apply, TwistCol.push]
      rw [← map_mul, ← map_mul, (M.cut j i).1, (M.cut j i).2]
      exact ⟨rfl, rfl⟩⟩
  map_one' := TwistEnd.ext _ fun j i ↦ by
    change φ.toAlgebraHom (Matrix.diagonal T.f j i) =
      Matrix.diagonal (TwistCol.push φ T).f j i
    by_cases h : j = i
    · subst h; simp [TwistCol.push]
    · simp [h]
  map_mul' M N := TwistEnd.ext _ fun j i ↦ by
    change φ.toAlgebraHom (∑ l, TwistEnd.val T M j l * TwistEnd.val T N l i) =
      ∑ l, φ.toAlgebraHom (TwistEnd.val T M j l) * φ.toAlgebraHom (TwistEnd.val T N l i)
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_mul _ _ _
  map_zero' := TwistEnd.ext _ fun _ _ ↦ φ.toAlgebraHom.map_zero
  map_add' M N := TwistEnd.ext _ fun j i ↦ φ.toAlgebraHom.map_add _ _
  commutes' c := TwistEnd.ext _ fun j i ↦ by
    change φ.toAlgebraHom (c • Matrix.diagonal T.f j i) =
      c • Matrix.diagonal (TwistCol.push φ T).f j i
    rw [map_smul]
    by_cases h : j = i
    · subst h; simp [TwistCol.push]
    · simp [h]

/-- Functorial pushforward `TwistEnd.dga T → TwistEnd.dga (TwistCol.push φ T)`. -/
def TwistEnd.pushHom (φ : A.Hom B) (T : TwistCol.Data A ι) :
    (TwistEnd.dga T).Hom (TwistEnd.dga (TwistCol.push φ T)) where
  toAlgebraHom := TwistEnd.pushAlgHom φ T
  map_grading m M hM j i := φ.map_grading _ _ (hM j i)
  map_d M := TwistEnd.ext _ fun j l ↦ by
    have hsign : ∀ a : A.A, φ.toAlgebraHom (signTwist A a) =
        signTwist B (φ.toAlgebraHom a) := fun a ↦ by
      induction a using DirectSum.Decomposition.inductionOn A.grading with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | homogeneous x =>
        rw [signTwist_of_mem A x.2, map_zsmul,
          signTwist_of_mem B (φ.map_grading _ _ x.2)]
    change φ.toAlgebraHom (TwistEnd.dFun T M j l) =
      TwistEnd.dFun (TwistCol.push φ T) (TwistEnd.pushAlgHom φ T M) j l
    simp only [TwistEnd.dFun, map_sub, map_add, map_sum, map_mul, map_zsmul, φ.map_d, hsign]
    rfl

end PushHom

section CommProd

variable {k : Type} [CommRing k] {E : DifferentialGradedAlgebra.{0, 0} k}
  {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- Two twisted complexes over `E` graded-commute if every idempotent/differential of `T₂`
graded-commutes past every idempotent/differential of `T₁`. -/
structure TwistCol.Data.Commute (T₁ : TwistCol.Data E ι₁) (T₂ : TwistCol.Data E ι₂) : Prop where
  ff : ∀ i₁ i₂, T₂.f i₂ * T₁.f i₁ = T₁.f i₁ * T₂.f i₂
  fd : ∀ i₁ j₂ i₂, T₂.δ j₂ i₂ * T₁.f i₁ = T₁.f i₁ * T₂.δ j₂ i₂
  df : ∀ j₁ i₁ i₂, T₂.f i₂ * T₁.δ j₁ i₁ = T₁.δ j₁ i₁ * T₂.f i₂
  dd : ∀ j₁ i₁ j₂ i₂, T₂.δ j₂ i₂ * T₁.δ j₁ i₁ =
    (((T₁.deg i₁ - T₁.deg j₁ + 1) * (T₂.deg i₂ - T₂.deg j₂ + 1)).negOnePow : ℤ) •
      (T₁.δ j₁ i₁ * T₂.δ j₂ i₂)

/-- Differential entry of the external product `T₁ ⊠ T₂` corresponding to `g_{i₁} ⊗ g_{i₂}`. -/
def TwistCol.commProdDelta (T₁ : TwistCol.Data E ι₁) (T₂ : TwistCol.Data E ι₂)
    (j i : ι₁ × ι₂) : E.A :=
  (if j.2 = i.2 then
    ((T₂.deg i.2 * (T₁.deg i.1 - T₁.deg j.1 + 1)).negOnePow : ℤ) • (T₁.δ j.1 i.1 * T₂.f i.2)
  else 0) +
  (if j.1 = i.1 then
    ((T₁.deg i.1).negOnePow : ℤ) • (T₁.f i.1 * T₂.δ j.2 i.2)
  else 0)

/-- External tensor product of two graded-commuting twisted complexes over `E`. -/
def TwistCol.Data.commProd (T₁ : TwistCol.Data E ι₁) (T₂ : TwistCol.Data E ι₂)
    (hc : T₁.Commute T₂) : TwistCol.Data E (ι₁ × ι₂) where
  deg i := T₁.deg i.1 + T₂.deg i.2
  f i := T₁.f i.1 * T₂.f i.2
  f_mem i := by
    have h := SetLike.mul_mem_graded (T₁.f_mem i.1) (T₂.f_mem i.2)
    rwa [add_zero] at h
  f_idem i := by
    rw [mul_assoc (T₁.f i.1), ← mul_assoc (T₂.f i.2) (T₁.f i.1), hc.ff, mul_assoc (T₁.f i.1),
      T₂.f_idem, ← mul_assoc, T₁.f_idem]
  f_d i := by
    rw [E.leibniz 0 0 _ _ (T₁.f_mem i.1) (T₂.f_mem i.2), T₁.f_d, T₂.f_d]
    simp
  δ := TwistCol.commProdDelta T₁ T₂
  δ_mem := fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ by
    refine add_mem ?_ ?_
    · split_ifs with h
      · subst h
        have hm := zsmul_mem (SetLike.mul_mem_graded (T₁.δ_mem j₁ i₁) (T₂.f_mem j₂))
          ((T₂.deg j₂ * (T₁.deg i₁ - T₁.deg j₁ + 1)).negOnePow : ℤ)
        exact (show T₁.deg i₁ - T₁.deg j₁ + 1 + 0 =
          T₁.deg i₁ + T₂.deg j₂ - (T₁.deg j₁ + T₂.deg j₂) + 1 by ring) ▸ hm
      · exact zero_mem _
    · split_ifs with h
      · subst h
        have hm := zsmul_mem (SetLike.mul_mem_graded (T₁.f_mem j₁) (T₂.δ_mem j₂ i₂))
          ((T₁.deg j₁).negOnePow : ℤ)
        exact (show 0 + (T₂.deg i₂ - T₂.deg j₂ + 1) =
          T₁.deg j₁ + T₂.deg i₂ - (T₁.deg j₁ + T₂.deg j₂) + 1 by ring) ▸ hm
      · exact zero_mem _
  δ_left := fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ by
    dsimp only [TwistCol.commProdDelta]
    rw [mul_add]; congr 1
    · split_ifs with h
      · subst h
        rw [mul_smul_comm, mul_assoc (T₁.f j₁), ← mul_assoc (T₂.f j₂), hc.df,
          mul_assoc (T₁.δ j₁ i₁), T₂.f_idem, ← mul_assoc, T₁.δ_left]
      · exact mul_zero _
    · split_ifs with h
      · subst h
        rw [mul_smul_comm, mul_assoc (T₁.f j₁), ← mul_assoc (T₂.f j₂), hc.ff,
          mul_assoc (T₁.f j₁), T₂.δ_left, ← mul_assoc, T₁.f_idem]
      · exact mul_zero _
  δ_right := fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ by
    dsimp only [TwistCol.commProdDelta]
    rw [add_mul]; congr 1
    · split_ifs with h
      · subst h
        rw [smul_mul_assoc, mul_assoc (T₁.δ j₁ i₁), ← mul_assoc (T₂.f j₂), hc.ff,
          mul_assoc (T₁.f i₁), T₂.f_idem, ← mul_assoc, T₁.δ_right]
      · exact zero_mul _
    · split_ifs with h
      · subst h
        rw [smul_mul_assoc, mul_assoc (T₁.f j₁), ← mul_assoc (T₂.δ j₂ i₂), hc.fd,
          mul_assoc (T₁.f j₁), T₂.δ_right, ← mul_assoc, T₁.f_idem]
      · exact zero_mul _
  mc j l := by
    dsimp only [TwistCol.commProdDelta]
    simp only [add_mul (R := E.A), mul_add (R := E.A), Finset.sum_add_distrib, map_add]
    have hs11 : ∑ i : ι₁ × ι₂,
        (if j.2 = i.2 then ((T₂.deg i.2 * (T₁.deg i.1 - T₁.deg j.1 + 1)).negOnePow : ℤ) •
          (T₁.δ j.1 i.1 * T₂.f i.2) else 0) *
        (if i.2 = l.2 then ((T₂.deg l.2 * (T₁.deg l.1 - T₁.deg i.1 + 1)).negOnePow : ℤ) •
          (T₁.δ i.1 l.1 * T₂.f l.2) else 0) =
        if j.2 = l.2 then
          ((T₂.deg l.2 * (T₁.deg l.1 - T₁.deg j.1)).negOnePow : ℤ) •
            ((∑ i₁ : ι₁, T₁.δ j.1 i₁ * T₁.δ i₁ l.1) * T₂.f l.2)
        else 0 := by
      rw [Fintype.sum_prod_type]
      split_ifs with hjl
      · rw [hjl]
        rw [Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [Finset.sum_eq_single l.2 (fun i₂ _ hi₂ ↦ by simp [hi₂.symm]) (by simp)]
        simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [mul_assoc (T₁.δ j.1 i₁), ← mul_assoc (T₂.f l.2), hc.df, mul_assoc (T₁.δ i₁ l.1),
          T₂.f_idem, ← mul_assoc]
        congr 1; rw [← Units.val_mul, ← Int.negOnePow_add]
        exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨T₂.deg l.2, by ring⟩)
      · refine Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
        by_cases h1 : j.2 = i₂
        · rw [if_neg (fun h2 ↦ hjl (h1.trans h2)), mul_zero]
        · rw [if_neg h1, zero_mul]
    have hs22 : ∑ i : ι₁ × ι₂,
        (if j.1 = i.1 then ((T₁.deg i.1).negOnePow : ℤ) • (T₁.f i.1 * T₂.δ j.2 i.2) else 0) *
        (if i.1 = l.1 then ((T₁.deg l.1).negOnePow : ℤ) • (T₁.f l.1 * T₂.δ i.2 l.2) else 0) =
        if j.1 = l.1 then
          T₁.f l.1 * (∑ i₂ : ι₂, T₂.δ j.2 i₂ * T₂.δ i₂ l.2)
        else 0 := by
      rw [Fintype.sum_prod_type]
      split_ifs with hjl
      · rw [hjl]
        rw [Finset.sum_eq_single l.1 (fun i₁ _ hi₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [hi₁.symm]) (by simp), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [mul_assoc (T₁.f l.1), ← mul_assoc (T₂.δ j.2 i₂), hc.fd, mul_assoc (T₁.f l.1),
          ← mul_assoc (T₁.f l.1) (T₁.f l.1), T₁.f_idem]
        rw [← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨T₁.deg l.1, rfl⟩,
          Units.val_one, one_zsmul]
      · refine Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
        by_cases h1 : j.1 = i₁
        · rw [if_neg (fun h2 ↦ hjl (h1.trans h2)), mul_zero]
        · rw [if_neg h1, zero_mul]
    have hcross : ∑ i : ι₁ × ι₂,
        (if j.2 = i.2 then ((T₂.deg i.2 * (T₁.deg i.1 - T₁.deg j.1 + 1)).negOnePow : ℤ) •
          (T₁.δ j.1 i.1 * T₂.f i.2) else 0) *
        (if i.1 = l.1 then ((T₁.deg l.1).negOnePow : ℤ) • (T₁.f l.1 * T₂.δ i.2 l.2) else 0) +
      ∑ i : ι₁ × ι₂,
        (if j.1 = i.1 then ((T₁.deg i.1).negOnePow : ℤ) • (T₁.f i.1 * T₂.δ j.2 i.2) else 0) *
        (if i.2 = l.2 then ((T₂.deg l.2 * (T₁.deg l.1 - T₁.deg i.1 + 1)).negOnePow : ℤ) •
          (T₁.δ i.1 l.1 * T₂.f l.2) else 0) = 0 := by
      have ha : ∑ i : ι₁ × ι₂,
          (if j.2 = i.2 then ((T₂.deg i.2 * (T₁.deg i.1 - T₁.deg j.1 + 1)).negOnePow : ℤ) •
            (T₁.δ j.1 i.1 * T₂.f i.2) else 0) *
          (if i.1 = l.1 then ((T₁.deg l.1).negOnePow : ℤ) • (T₁.f l.1 * T₂.δ i.2 l.2) else 0) =
          (((T₂.deg j.2 * (T₁.deg l.1 - T₁.deg j.1 + 1) + T₁.deg l.1).negOnePow : ℤ)) •
            (T₁.δ j.1 l.1 * T₂.δ j.2 l.2) := by
        rw [Finset.sum_eq_single (l.1, j.2)
          (fun i _ hi ↦ by
            by_cases h2 : j.2 = i.2
            · by_cases h1 : i.1 = l.1
              · exact (hi (Prod.ext h1 h2.symm)).elim
              · simp [h1]
            · simp [h2]) (by simp)]
        simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [mul_assoc (T₁.δ j.1 l.1), ← mul_assoc (T₂.f j.2), hc.ff, mul_assoc (T₁.f l.1),
          T₂.δ_left, ← mul_assoc, T₁.δ_right, ← Units.val_mul, ← Int.negOnePow_add,
          add_comm (T₁.deg l.1)]
      have hb : ∑ i : ι₁ × ι₂,
          (if j.1 = i.1 then ((T₁.deg i.1).negOnePow : ℤ) • (T₁.f i.1 * T₂.δ j.2 i.2) else 0) *
          (if i.2 = l.2 then ((T₂.deg l.2 * (T₁.deg l.1 - T₁.deg i.1 + 1)).negOnePow : ℤ) •
            (T₁.δ i.1 l.1 * T₂.f l.2) else 0) =
          (((T₁.deg j.1 + T₂.deg l.2 * (T₁.deg l.1 - T₁.deg j.1 + 1) +
            (T₁.deg l.1 - T₁.deg j.1 + 1) * (T₂.deg l.2 - T₂.deg j.2 + 1)).negOnePow : ℤ)) •
            (T₁.δ j.1 l.1 * T₂.δ j.2 l.2) := by
        rw [Finset.sum_eq_single (j.1, l.2)
          (fun i _ hi ↦ by
            by_cases h1 : j.1 = i.1
            · by_cases h2 : i.2 = l.2
              · exact (hi (Prod.ext h1.symm h2)).elim
              · simp [h2]
            · simp [h1]) (by simp)]
        simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [mul_assoc (T₁.f j.1), ← mul_assoc (T₂.δ j.2 l.2), hc.dd,
          smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc (T₁.δ j.1 l.1), T₂.δ_right,
          ← mul_assoc (T₁.f j.1), T₁.δ_left]
        congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]
        exact congrArg Units.val (congrArg Int.negOnePow (by ring))
      rw [ha, hb, ← add_zsmul]
      have hopp : (T₁.deg j.1 + T₂.deg l.2 * (T₁.deg l.1 - T₁.deg j.1 + 1) +
            (T₁.deg l.1 - T₁.deg j.1 + 1) * (T₂.deg l.2 - T₂.deg j.2 + 1)).negOnePow =
          -(T₂.deg j.2 * (T₁.deg l.1 - T₁.deg j.1 + 1) + T₁.deg l.1).negOnePow := by
        rw [← neg_one_mul, ← Int.negOnePow_one, ← Int.negOnePow_add]
        exact negOnePow_eq_of_even_sub
          ⟨(T₁.deg l.1 - T₁.deg j.1 + 1) * (T₂.deg l.2 - T₂.deg j.2), by ring⟩
      rw [hopp, Units.val_neg, add_neg_cancel, zero_zsmul]
    have hd1 : ((T₁.deg j.1 + T₂.deg j.2).negOnePow : ℤ) • E.d
        (if j.2 = l.2 then ((T₂.deg l.2 * (T₁.deg l.1 - T₁.deg j.1 + 1)).negOnePow : ℤ) •
          (T₁.δ j.1 l.1 * T₂.f l.2) else 0) =
        if j.2 = l.2 then
          ((T₂.deg l.2 * (T₁.deg l.1 - T₁.deg j.1)).negOnePow : ℤ) •
            ((((T₁.deg j.1).negOnePow : ℤ) • E.d (T₁.δ j.1 l.1)) * T₂.f l.2)
        else 0 := by
      split_ifs with hjl
      · rw [hjl]
        rw [map_zsmul, E.leibniz _ 0 _ _ (T₁.δ_mem j.1 l.1) (T₂.f_mem l.2), T₂.f_d,
          mul_zero, smul_zero, add_zero, smul_mul_assoc, smul_smul, smul_smul]
        congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]
        exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨T₂.deg l.2, by ring⟩)
      · rw [map_zero, smul_zero]
    have hd2 : ((T₁.deg j.1 + T₂.deg j.2).negOnePow : ℤ) • E.d
        (if j.1 = l.1 then ((T₁.deg l.1).negOnePow : ℤ) • (T₁.f l.1 * T₂.δ j.2 l.2) else 0) =
        if j.1 = l.1 then
          T₁.f l.1 * (((T₂.deg j.2).negOnePow : ℤ) • E.d (T₂.δ j.2 l.2))
        else 0 := by
      split_ifs with hjl
      · rw [hjl]
        rw [map_zsmul, E.leibniz 0 _ _ _ (T₁.f_mem l.1) (T₂.δ_mem j.2 l.2), T₁.f_d,
          zero_mul, zero_add, mul_smul_comm, smul_smul, smul_smul]
        congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]
        exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨T₁.deg l.1, by ring⟩)
      · rw [map_zero, smul_zero]
    have hrearr : ∀ a b c d e f : E.A, a + b + (c + d) + (e + f) = (b + c) + (a + e) + (d + f) :=
      fun _ _ _ _ _ _ ↦ by abel
    simp only [Finset.sum_add_distrib, smul_add]
    rw [hs11, hs22, hd1, hd2, hrearr, hcross, zero_add]
    have h1 : (if j.2 = l.2 then ((T₂.deg l.2 * (T₁.deg l.1 - T₁.deg j.1)).negOnePow : ℤ) •
          ((∑ i₁ : ι₁, T₁.δ j.1 i₁ * T₁.δ i₁ l.1) * T₂.f l.2) else 0) +
        (if j.2 = l.2 then ((T₂.deg l.2 * (T₁.deg l.1 - T₁.deg j.1)).negOnePow : ℤ) •
          ((((T₁.deg j.1).negOnePow : ℤ) • E.d (T₁.δ j.1 l.1)) * T₂.f l.2) else 0) = 0 := by
      split_ifs
      · rw [← smul_add, ← add_mul, T₁.mc, zero_mul, smul_zero]
      · exact add_zero 0
    have h2 : (if j.1 = l.1 then T₁.f l.1 * (∑ i₂ : ι₂, T₂.δ j.2 i₂ * T₂.δ i₂ l.2) else 0) +
        (if j.1 = l.1 then T₁.f l.1 * (((T₂.deg j.2).negOnePow : ℤ) • E.d (T₂.δ j.2 l.2)) else 0) = 0 := by
      split_ifs
      · rw [← mul_add, T₂.mc, mul_zero]
      · exact add_zero 0
    rw [h1, h2, add_zero]

/-- Strict weight function on `commProd T₁ T₂` from strict weights on `T₁` and `T₂`. -/
lemma TwistCol.commProd_weight {T₁ : TwistCol.Data E ι₁} {T₂ : TwistCol.Data E ι₂}
    (hc : T₁.Commute T₂) (w₁ : ι₁ → ℕ) (w₂ : ι₂ → ℕ)
    (hw₁ : ∀ j i, T₁.δ j i ≠ 0 → w₁ j < w₁ i) (hw₂ : ∀ j i, T₂.δ j i ≠ 0 → w₂ j < w₂ i)
    (j i : ι₁ × ι₂) (h : (T₁.commProd T₂ hc).δ j i ≠ 0) :
    w₁ j.1 + w₂ j.2 < w₁ i.1 + w₂ i.2 := by
  by_cases h1 : T₁.δ j.1 i.1 ≠ 0 ∧ j.2 = i.2
  · have := hw₁ j.1 i.1 h1.1; rw [h1.2]; omega
  by_cases h2 : T₂.δ j.2 i.2 ≠ 0 ∧ j.1 = i.1
  · have := hw₂ j.2 i.2 h2.1; rw [h2.2]; omega
  exfalso; apply h
  change TwistCol.commProdDelta T₁ T₂ j i = 0
  unfold TwistCol.commProdDelta
  have ha : (if j.2 = i.2 then ((T₂.deg i.2 * (T₁.deg i.1 - T₁.deg j.1 + 1)).negOnePow : ℤ) •
      (T₁.δ j.1 i.1 * T₂.f i.2) else 0) = 0 := by
    split_ifs with he
    · rw [not_not.mp fun hn ↦ h1 ⟨hn, he⟩, zero_mul, smul_zero]
    · rfl
  have hb : (if j.1 = i.1 then ((T₁.deg i.1).negOnePow : ℤ) • (T₁.f i.1 * T₂.δ j.2 i.2) else 0) = 0 := by
    split_ifs with he
    · rw [not_not.mp fun hn ↦ h2 ⟨hn, he⟩, mul_zero, smul_zero]
    · rfl
  rw [ha, hb, add_zero]

/-- Apply a degree-`m` matrix `M` on `T₁` in the first factor of `T₁.commProd T₂`. -/
def TwistEnd.commProdLeftMat (T₁ : TwistCol.Data E ι₁) (T₂ : TwistCol.Data E ι₂)
    (hc : T₁.Commute T₂) (m : ℤ) (M : TwistEnd.Mat T₁)
    (hcf : ∀ j₁ i₁ i₂, T₂.f i₂ * TwistEnd.val T₁ M j₁ i₁ = TwistEnd.val T₁ M j₁ i₁ * T₂.f i₂) :
    TwistEnd.Mat (T₁.commProd T₂ hc) :=
  ⟨Matrix.of fun j i ↦
    if j.2 = i.2 then
      ((T₂.deg i.2 * (m + T₁.deg i.1 - T₁.deg j.1)).negOnePow : ℤ) •
        (TwistEnd.val T₁ M j.1 i.1 * T₂.f i.2)
    else 0,
   fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ by
    dsimp only [Matrix.of_apply, TwistCol.Data.commProd]
    split_ifs with h
    · subst h
      constructor
      · rw [mul_smul_comm, mul_assoc (T₁.f j₁), ← mul_assoc (T₂.f j₂), hcf,
          mul_assoc (TwistEnd.val T₁ M j₁ i₁), T₂.f_idem, ← mul_assoc, (M.cut j₁ i₁).1]
      · rw [smul_mul_assoc, mul_assoc (TwistEnd.val T₁ M j₁ i₁), ← mul_assoc (T₂.f j₂), hc.ff,
          mul_assoc (T₁.f i₁), T₂.f_idem, ← mul_assoc, (M.cut j₁ i₁).2]
    · exact ⟨mul_zero _, zero_mul _⟩⟩

@[simp] lemma TwistEnd.val_commProdLeftMat (T₁ : TwistCol.Data E ι₁) (T₂ : TwistCol.Data E ι₂)
    (hc : T₁.Commute T₂) (m : ℤ) (M : TwistEnd.Mat T₁) (hcf) (j i : ι₁ × ι₂) :
    TwistEnd.val (T₁.commProd T₂ hc) (TwistEnd.commProdLeftMat T₁ T₂ hc m M hcf) j i =
      if j.2 = i.2 then
        ((T₂.deg i.2 * (m + T₁.deg i.1 - T₁.deg j.1)).negOnePow : ℤ) •
          (TwistEnd.val T₁ M j.1 i.1 * T₂.f i.2)
      else 0 := rfl

/-- Apply a degree-`n` matrix `N` on `T₂` in the second factor of `T₁.commProd T₂`. -/
def TwistEnd.commProdRightMat (T₁ : TwistCol.Data E ι₁) (T₂ : TwistCol.Data E ι₂)
    (hc : T₁.Commute T₂) (n : ℤ) (N : TwistEnd.Mat T₂)
    (hcf : ∀ i₁ j₂ i₂, TwistEnd.val T₂ N j₂ i₂ * T₁.f i₁ = T₁.f i₁ * TwistEnd.val T₂ N j₂ i₂) :
    TwistEnd.Mat (T₁.commProd T₂ hc) :=
  ⟨Matrix.of fun j i ↦
    if j.1 = i.1 then
      ((T₁.deg i.1 * n).negOnePow : ℤ) • (T₁.f i.1 * TwistEnd.val T₂ N j.2 i.2)
    else 0,
   fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ by
    dsimp only [Matrix.of_apply, TwistCol.Data.commProd]
    split_ifs with h
    · subst h
      constructor
      · rw [mul_smul_comm, mul_assoc (T₁.f j₁), ← mul_assoc (T₂.f j₂), hc.ff,
          mul_assoc (T₁.f j₁), (N.cut j₂ i₂).1, ← mul_assoc, T₁.f_idem]
      · rw [smul_mul_assoc, mul_assoc (T₁.f j₁), ← mul_assoc (TwistEnd.val T₂ N j₂ i₂), hcf,
          mul_assoc (T₁.f j₁), (N.cut j₂ i₂).2, ← mul_assoc, T₁.f_idem]
    · exact ⟨mul_zero _, zero_mul _⟩⟩

@[simp] lemma TwistEnd.val_commProdRightMat (T₁ : TwistCol.Data E ι₁) (T₂ : TwistCol.Data E ι₂)
    (hc : T₁.Commute T₂) (n : ℤ) (N : TwistEnd.Mat T₂) (hcf) (j i : ι₁ × ι₂) :
    TwistEnd.val (T₁.commProd T₂ hc) (TwistEnd.commProdRightMat T₁ T₂ hc n N hcf) j i =
      if j.1 = i.1 then
        ((T₁.deg i.1 * n).negOnePow : ℤ) • (T₁.f i.1 * TwistEnd.val T₂ N j.2 i.2)
      else 0 := rfl

/-- Left-factor embedding of a DG algebra hom `φ₁ : B₁.Hom (TwistEnd.dga T₁)` into
`TwistEnd.dga (T₁.commProd T₂ hc)` when its entries graded-commute with `T₂.f` and `T₂.δ`. -/
def TwistEnd.commProdLeftHom {B₁ : DifferentialGradedAlgebra.{0, 0} k}
    (T₁ : TwistCol.Data E ι₁) (T₂ : TwistCol.Data E ι₂) (hc : T₁.Commute T₂)
    (φ₁ : B₁.Hom (TwistEnd.dga T₁))
    (hcf : ∀ a j₁ i₁ i₂, T₂.f i₂ * TwistEnd.val T₁ (φ₁.toAlgebraHom a) j₁ i₁ =
      TwistEnd.val T₁ (φ₁.toAlgebraHom a) j₁ i₁ * T₂.f i₂)
    (hcd : ∀ (m : ℤ) (a : B₁.A), a ∈ B₁.grading m → ∀ j₁ i₁ j₂ i₂,
      T₂.δ j₂ i₂ * TwistEnd.val T₁ (φ₁.toAlgebraHom a) j₁ i₁ =
        (((m + T₁.deg i₁ - T₁.deg j₁) * (T₂.deg i₂ - T₂.deg j₂ + 1)).negOnePow : ℤ) •
          (TwistEnd.val T₁ (φ₁.toAlgebraHom a) j₁ i₁ * T₂.δ j₂ i₂)) :
    B₁.Hom (TwistEnd.dga (T₁.commProd T₂ hc)) := by
  let P := T₁.commProd T₂ hc
  let piece : ∀ m : ℤ, B₁.grading m →ₗ[k] TwistEnd.Mat P := fun m ↦
    { toFun := fun a ↦ TwistEnd.commProdLeftMat T₁ T₂ hc m (φ₁.toAlgebraHom a.1) (hcf a.1)
      map_add' := fun x y ↦ TwistEnd.ext P fun j i ↦ by
        rw [TwistEnd.val_add, TwistEnd.val_commProdLeftMat, TwistEnd.val_commProdLeftMat,
          TwistEnd.val_commProdLeftMat]
        split_ifs
        · rw [Submodule.coe_add, map_add, TwistEnd.val_add, add_mul, smul_add]
        · exact (add_zero 0).symm
      map_smul' := fun r x ↦ TwistEnd.ext P fun j i ↦ by
        rw [RingHom.id_apply, TwistEnd.val_smul, TwistEnd.val_commProdLeftMat,
          TwistEnd.val_commProdLeftMat]
        split_ifs
        · rw [SetLike.val_smul, map_smul, TwistEnd.val_smul, smul_mul_assoc, smul_comm]
        · exact (smul_zero r).symm }
  let toLin : B₁.A →ₗ[k] TwistEnd.Mat P :=
    DirectSum.toModule k ℤ (TwistEnd.Mat P) piece ∘ₗ
      (DirectSum.decomposeLinearEquiv B₁.grading).toLinearMap
  have hto_hom : ∀ (m : ℤ) (a : B₁.A) (ha : a ∈ B₁.grading m),
      toLin a = TwistEnd.commProdLeftMat T₁ T₂ hc m (φ₁.toAlgebraHom a) (hcf a) := fun m a ha ↦ by
    change DirectSum.toModule k ℤ (TwistEnd.Mat P) piece
      (DirectSum.decompose B₁.grading a) = _
    rw [DirectSum.decompose_of_mem _ ha]
    change DirectSum.toModule k ℤ (TwistEnd.Mat P) piece
      (DirectSum.lof k ℤ (fun i ↦ B₁.grading i) m ⟨a, ha⟩) = _
    rw [DirectSum.toModule_lof]; rfl
  refine
    { toAlgebraHom :=
        { toFun := toLin
          map_one' := by
            rw [hto_hom 0 1 SetLike.GradedOne.one_mem]
            refine TwistEnd.ext P fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ ?_
            change (if j₂ = i₂ then
                ((T₂.deg i₂ * (0 + T₁.deg i₁ - T₁.deg j₁)).negOnePow : ℤ) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom 1) j₁ i₁ * T₂.f i₂) else 0) =
              Matrix.diagonal P.f (j₁, j₂) (i₁, i₂)
            rw [map_one]
            change (if j₂ = i₂ then _ • (Matrix.diagonal T₁.f j₁ i₁ * T₂.f i₂) else 0) = _
            by_cases h2 : j₂ = i₂
            · by_cases h1 : j₁ = i₁
              · subst h1 h2; simp [P, TwistCol.Data.commProd]
              · simp [h2, h1]
            · simp [h2]
          map_mul' := fun x y ↦ by
            induction x using DirectSum.Decomposition.inductionOn B₁.grading with
            | zero => simp
            | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
            | @homogeneous m x =>
              induction y using DirectSum.Decomposition.inductionOn B₁.grading with
              | zero => simp
              | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
              | @homogeneous n y =>
                rw [hto_hom (m + n) _ (SetLike.mul_mem_graded x.2 y.2),
                  hto_hom m x.1 x.2, hto_hom n y.1 y.2]
                refine TwistEnd.ext P fun j i ↦ ?_
                change (if j.2 = i.2 then _ else 0) = ∑ l : ι₁ × ι₂,
                  (if j.2 = l.2 then _ else 0) * (if l.2 = i.2 then _ else 0)
                rw [Fintype.sum_prod_type]
                split_ifs with h2
                · rw [h2, map_mul]
                  change ((T₂.deg i.2 * (m + n + T₁.deg i.1 - T₁.deg j.1)).negOnePow : ℤ) •
                    ((∑ l₁ : ι₁, TwistEnd.val T₁ (φ₁.toAlgebraHom x.1) j.1 l₁ *
                      TwistEnd.val T₁ (φ₁.toAlgebraHom y.1) l₁ i.1) * T₂.f i.2) = _
                  rw [Finset.sum_mul, Finset.smul_sum]
                  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
                  rw [Finset.sum_eq_single i.2 (fun l₂ _ hl₂ ↦ by simp [hl₂.symm]) (by simp)]
                  simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
                  conv_rhs =>
                    rw [mul_assoc (TwistEnd.val T₁ (φ₁.toAlgebraHom x.1) j.1 l₁),
                      ← mul_assoc (T₂.f i.2), hcf,
                      mul_assoc (TwistEnd.val T₁ (φ₁.toAlgebraHom y.1) l₁ i.1),
                      T₂.f_idem, ← mul_assoc]
                  congr 1; rw [← Units.val_mul, ← Int.negOnePow_add]
                  exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨0, by ring⟩)
                · refine (Finset.sum_eq_zero fun l₁ _ ↦ Finset.sum_eq_zero fun l₂ _ ↦ ?_).symm
                  by_cases h : j.2 = l₂
                  · rw [if_neg (fun h' ↦ h2 (h.trans h')), mul_zero]
                  · rw [if_neg h, zero_mul]
          map_zero' := toLin.map_zero
          map_add' := toLin.map_add
          commutes' := fun r ↦ by
            rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.algebraMap_eq_smul_one]
            congr 1
            rw [hto_hom 0 1 SetLike.GradedOne.one_mem]
            refine TwistEnd.ext P fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ ?_
            change (if j₂ = i₂ then
                ((T₂.deg i₂ * (0 + T₁.deg i₁ - T₁.deg j₁)).negOnePow : ℤ) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom 1) j₁ i₁ * T₂.f i₂) else 0) =
              Matrix.diagonal P.f (j₁, j₂) (i₁, i₂)
            rw [map_one]
            change (if j₂ = i₂ then _ • (Matrix.diagonal T₁.f j₁ i₁ * T₂.f i₂) else 0) = _
            by_cases h2 : j₂ = i₂
            · by_cases h1 : j₁ = i₁
              · subst h1 h2; simp [P, TwistCol.Data.commProd]
              · simp [h2, h1]
            · simp [h2] }
      map_grading := fun m a ha ↦ by
        change toLin a ∈ TwistEnd.gr P m
        rw [hto_hom m a ha]
        intro ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
        change (if j₂ = i₂ then _ else 0) ∈ E.grading (m + P.deg (i₁, i₂) - P.deg (j₁, j₂))
        split_ifs with h
        · subst h
          have hm := zsmul_mem (SetLike.mul_mem_graded (φ₁.map_grading m a ha j₁ i₁) (T₂.f_mem j₂))
            ((T₂.deg j₂ * (m + T₁.deg i₁ - T₁.deg j₁)).negOnePow : ℤ)
          exact (show m + T₁.deg i₁ - T₁.deg j₁ + 0 =
            m + (T₁.deg i₁ + T₂.deg j₂) - (T₁.deg j₁ + T₂.deg j₂) by ring) ▸ hm
        · exact zero_mem _
      map_d := fun a ↦ by
        have hgo : toLin (B₁.d a) = TwistEnd.dLin P (toLin a) := by
          induction a using DirectSum.Decomposition.inductionOn B₁.grading with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | @homogeneous m a =>
          have hmem : toLin a.1 ∈ TwistEnd.gr P m := by
            rw [hto_hom m a.1 a.2]; intro ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
            change (if j₂ = i₂ then _ else 0) ∈ E.grading (m + P.deg (i₁, i₂) - P.deg (j₁, j₂))
            split_ifs with h
            · subst h
              exact (show m + T₁.deg i₁ - T₁.deg j₁ + 0 =
                m + (T₁.deg i₁ + T₂.deg j₂) - (T₁.deg j₁ + T₂.deg j₂) by ring) ▸
                zsmul_mem (SetLike.mul_mem_graded (φ₁.map_grading m a.1 a.2 j₁ i₁) (T₂.f_mem j₂)) _
            · exact zero_mem _
          refine TwistEnd.ext P fun j l ↦ ?_
          change TwistEnd.val P (toLin (B₁.d a.1)) j l = TwistEnd.val P (TwistEnd.dLin P (toLin a.1)) j l
          rw [TwistEnd.val_dLin_homog P hmem j l, hto_hom (m + 1) _ (B₁.d_mem m a.1 a.2),
            hto_hom m a.1 a.2]
          dsimp only [P, TwistCol.Data.commProd, TwistCol.commProdDelta]
          simp only [TwistEnd.val_commProdLeftMat, φ₁.map_d]
          simp only [add_mul (R := E.A), mul_add (R := E.A), Finset.sum_add_distrib, map_add, smul_add]
          split_ifs with hjl
          · simp only [hjl.symm, Fintype.sum_prod_type]
            rw [show (TwistEnd.dga T₁).d (φ₁.toAlgebraHom a.1) = TwistEnd.dLin T₁ (φ₁.toAlgebraHom a.1) from rfl,
              TwistEnd.val_dLin_homog T₁ (φ₁.map_grading m a.1 a.2) j.1 l.1,
              map_zsmul, E.leibniz _ 0 _ _ (φ₁.map_grading m a.1 a.2 j.1 l.1) (T₂.f_mem j.2),
              T₂.f_d, mul_zero, smul_zero, add_zero]
            have hsumL : ∑ i₁ : ι₁, ∑ i₂ : ι₂,
                (if j.2 = i₂ then ((T₂.deg i₂ * (T₁.deg i₁ - T₁.deg j.1 + 1)).negOnePow : ℤ) •
                  (T₁.δ j.1 i₁ * T₂.f i₂) else 0) *
                (if i₂ = j.2 then ((T₂.deg j.2 * (m + T₁.deg l.1 - T₁.deg i₁)).negOnePow : ℤ) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) i₁ l.1 * T₂.f j.2) else 0) =
                ∑ i₁ : ι₁, ((T₂.deg j.2 * (m + 1 + T₁.deg l.1 - T₁.deg j.1)).negOnePow : ℤ) •
                  (T₁.δ j.1 i₁ * TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) i₁ l.1 * T₂.f j.2) := by
              refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
              rw [Finset.sum_eq_single j.2 (fun i₂ _ hi₂ ↦ by simp [hi₂.symm]) (by simp)]
              simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
              rw [mul_assoc (T₁.δ j.1 i₁), ← mul_assoc (T₂.f j.2), hcf,
                mul_assoc (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) i₁ l.1), T₂.f_idem, ← mul_assoc]
              congr 1; rw [← Units.val_mul, ← Int.negOnePow_add]
              exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨0, by ring⟩)
            have hsumR : ∑ i₁ : ι₁, ∑ i₂ : ι₂,
                (if j.2 = i₂ then ((T₂.deg i₂ * (m + T₁.deg i₁ - T₁.deg j.1)).negOnePow : ℤ) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 i₁ * T₂.f i₂) else 0) *
                (if i₂ = j.2 then ((T₂.deg j.2 * (T₁.deg l.1 - T₁.deg i₁ + 1)).negOnePow : ℤ) •
                  (T₁.δ i₁ l.1 * T₂.f j.2) else 0) =
                ∑ i₁ : ι₁, ((T₂.deg j.2 * (m + 1 + T₁.deg l.1 - T₁.deg j.1)).negOnePow : ℤ) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 i₁ * T₁.δ i₁ l.1 * T₂.f j.2) := by
              refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
              rw [Finset.sum_eq_single j.2 (fun i₂ _ hi₂ ↦ by simp [hi₂.symm]) (by simp)]
              simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
              rw [mul_assoc (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 i₁), ← mul_assoc (T₂.f j.2),
                hc.df, mul_assoc (T₁.δ i₁ l.1), T₂.f_idem, ← mul_assoc]
              congr 1; rw [← Units.val_mul, ← Int.negOnePow_add]
              exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨0, by ring⟩)
            have hdiff : ((T₂.deg j.2 * (m + 1 + T₁.deg l.1 - T₁.deg j.1)).negOnePow : ℤ) *
                  ((T₁.deg j.1).negOnePow : ℤ) =
                ((T₁.deg j.1 + T₂.deg j.2).negOnePow : ℤ) *
                  ((T₂.deg j.2 * (m + T₁.deg l.1 - T₁.deg j.1)).negOnePow : ℤ) := by
              simp only [← Units.val_mul, ← Int.negOnePow_add]
              exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨0, by ring⟩)
            have hcL : ∑ i₁ : ι₁, ∑ i₂ : ι₂,
                (if j.1 = i₁ then ((T₁.deg i₁).negOnePow : ℤ) • (T₁.f i₁ * T₂.δ j.2 i₂) else 0) *
                (if i₂ = j.2 then ((T₂.deg j.2 * (m + T₁.deg l.1 - T₁.deg i₁)).negOnePow : ℤ) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) i₁ l.1 * T₂.f j.2) else 0) =
                (((T₁.deg j.1 + T₂.deg j.2 * (m + T₁.deg l.1 - T₁.deg j.1) +
                  (m + T₁.deg l.1 - T₁.deg j.1) * (T₂.deg j.2 - T₂.deg j.2 + 1)).negOnePow : ℤ)) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 l.1 * T₂.δ j.2 j.2) := by
              rw [Finset.sum_eq_single j.1 (fun i₁ _ hi₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                  simp [hi₁.symm]) (by simp),
                Finset.sum_eq_single j.2 (fun i₂ _ hi₂ ↦ by simp [hi₂]) (by simp)]
              simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
              rw [mul_assoc (T₁.f j.1), ← mul_assoc (T₂.δ j.2 j.2), hcd m a.1 a.2,
                smul_mul_assoc, mul_smul_comm, smul_smul,
                mul_assoc (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 l.1), T₂.δ_right,
                ← mul_assoc (T₁.f j.1), ((φ₁.toAlgebraHom a.1).cut j.1 l.1).1]
              congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]
              exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨0, by ring⟩)
            have hcR : ((m.negOnePow : ℤ)) • ∑ i₁ : ι₁, ∑ i₂ : ι₂,
                (if j.2 = i₂ then ((T₂.deg i₂ * (m + T₁.deg i₁ - T₁.deg j.1)).negOnePow : ℤ) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 i₁ * T₂.f i₂) else 0) *
                (if i₁ = l.1 then ((T₁.deg l.1).negOnePow : ℤ) • (T₁.f l.1 * T₂.δ i₂ j.2) else 0) =
                (((m + T₂.deg j.2 * (m + T₁.deg l.1 - T₁.deg j.1) + T₁.deg l.1).negOnePow : ℤ)) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 l.1 * T₂.δ j.2 j.2) := by
              rw [Finset.sum_eq_single l.1 (fun i₁ _ hi₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                  simp [hi₁]) (by simp),
                Finset.sum_eq_single j.2 (fun i₂ _ hi₂ ↦ by simp [hi₂.symm]) (by simp)]
              simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
              rw [mul_assoc (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 l.1),
                ← mul_assoc (T₂.f j.2), hc.ff, mul_assoc (T₁.f l.1), T₂.δ_left,
                ← mul_assoc (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 l.1),
                ((φ₁.toAlgebraHom a.1).cut j.1 l.1).2]
              congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]
              exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨0, by ring⟩)
            have hceq : (T₁.deg j.1 + T₂.deg j.2 * (m + T₁.deg l.1 - T₁.deg j.1) +
                  (m + T₁.deg l.1 - T₁.deg j.1) * (T₂.deg j.2 - T₂.deg j.2 + 1)).negOnePow =
                (m + T₂.deg j.2 * (m + T₁.deg l.1 - T₁.deg j.1) + T₁.deg l.1).negOnePow :=
              negOnePow_eq_of_even_sub ⟨0, by ring⟩
            rw [hsumL, hsumR, hcL, hcR, hceq]
            simp only [sub_mul, add_mul (R := E.A), smul_sub, smul_add, smul_mul_assoc,
              Finset.sum_mul, Finset.smul_sum, smul_smul, hdiff]
            have hcongr : ∑ x : ι₁, (((T₂.deg j.2 * (m + 1 + T₁.deg l.1 - T₁.deg j.1)).negOnePow : ℤ) *
                  (m.negOnePow : ℤ)) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 x * T₁.δ x l.1 * T₂.f j.2) =
                ∑ x : ι₁, ((m.negOnePow : ℤ) *
                  ((T₂.deg j.2 * (m + 1 + T₁.deg l.1 - T₁.deg j.1)).negOnePow : ℤ)) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 x * T₁.δ x l.1 * T₂.f j.2) :=
              Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
            rw [hcongr]
            abel
          · rw [map_zero, smul_zero, add_zero]
            have hz1 : ∑ i₁ : ι₁, ∑ i₂ : ι₂,
                (if j.2 = i₂ then ((T₂.deg i₂ * (T₁.deg i₁ - T₁.deg j.1 + 1)).negOnePow : ℤ) •
                  (T₁.δ j.1 i₁ * T₂.f i₂) else 0) *
                (if i₂ = l.2 then ((T₂.deg l.2 * (m + T₁.deg l.1 - T₁.deg i₁)).negOnePow : ℤ) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) i₁ l.1 * T₂.f l.2) else 0) = 0 :=
              Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ by
                by_cases h : j.2 = i₂
                · rw [if_neg (fun h' ↦ hjl (h.trans h')), mul_zero]
                · rw [if_neg h, zero_mul]
            have hz2 : ∑ i₁ : ι₁, ∑ i₂ : ι₂,
                (if j.2 = i₂ then ((T₂.deg i₂ * (m + T₁.deg i₁ - T₁.deg j.1)).negOnePow : ℤ) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 i₁ * T₂.f i₂) else 0) *
                (if i₂ = l.2 then ((T₂.deg l.2 * (T₁.deg l.1 - T₁.deg i₁ + 1)).negOnePow : ℤ) •
                  (T₁.δ i₁ l.1 * T₂.f l.2) else 0) = 0 :=
              Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ by
                by_cases h : j.2 = i₂
                · rw [if_neg (fun h' ↦ hjl (h.trans h')), mul_zero]
                · rw [if_neg h, zero_mul]
            have hcL : ∑ i₁ : ι₁, ∑ i₂ : ι₂,
                (if j.1 = i₁ then ((T₁.deg i₁).negOnePow : ℤ) • (T₁.f i₁ * T₂.δ j.2 i₂) else 0) *
                (if i₂ = l.2 then ((T₂.deg l.2 * (m + T₁.deg l.1 - T₁.deg i₁)).negOnePow : ℤ) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) i₁ l.1 * T₂.f l.2) else 0) =
                (((T₁.deg j.1 + T₂.deg l.2 * (m + T₁.deg l.1 - T₁.deg j.1) +
                  (m + T₁.deg l.1 - T₁.deg j.1) * (T₂.deg l.2 - T₂.deg j.2 + 1)).negOnePow : ℤ)) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 l.1 * T₂.δ j.2 l.2) := by
              rw [Finset.sum_eq_single j.1 (fun i₁ _ hi₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                  simp [hi₁.symm]) (by simp),
                Finset.sum_eq_single l.2 (fun i₂ _ hi₂ ↦ by simp [hi₂]) (by simp)]
              simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
              rw [mul_assoc (T₁.f j.1), ← mul_assoc (T₂.δ j.2 l.2), hcd m a.1 a.2,
                smul_mul_assoc, mul_smul_comm, smul_smul,
                mul_assoc (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 l.1), T₂.δ_right,
                ← mul_assoc (T₁.f j.1), ((φ₁.toAlgebraHom a.1).cut j.1 l.1).1]
              congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]
              exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨0, by ring⟩)
            have hcR : ((m.negOnePow : ℤ)) • ∑ i₁ : ι₁, ∑ i₂ : ι₂,
                (if j.2 = i₂ then ((T₂.deg i₂ * (m + T₁.deg i₁ - T₁.deg j.1)).negOnePow : ℤ) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 i₁ * T₂.f i₂) else 0) *
                (if i₁ = l.1 then ((T₁.deg l.1).negOnePow : ℤ) • (T₁.f l.1 * T₂.δ i₂ l.2) else 0) =
                (((m + T₂.deg j.2 * (m + T₁.deg l.1 - T₁.deg j.1) + T₁.deg l.1).negOnePow : ℤ)) •
                  (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 l.1 * T₂.δ j.2 l.2) := by
              rw [Finset.sum_eq_single l.1 (fun i₁ _ hi₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                  simp [hi₁]) (by simp),
                Finset.sum_eq_single j.2 (fun i₂ _ hi₂ ↦ by simp [hi₂.symm]) (by simp)]
              simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
              rw [mul_assoc (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 l.1),
                ← mul_assoc (T₂.f j.2), hc.ff, mul_assoc (T₁.f l.1), T₂.δ_left,
                ← mul_assoc (TwistEnd.val T₁ (φ₁.toAlgebraHom a.1) j.1 l.1),
                ((φ₁.toAlgebraHom a.1).cut j.1 l.1).2]
              congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]
              exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨0, by ring⟩)
            have hceq : (T₁.deg j.1 + T₂.deg l.2 * (m + T₁.deg l.1 - T₁.deg j.1) +
                  (m + T₁.deg l.1 - T₁.deg j.1) * (T₂.deg l.2 - T₂.deg j.2 + 1)).negOnePow =
                (m + T₂.deg j.2 * (m + T₁.deg l.1 - T₁.deg j.1) + T₁.deg l.1).negOnePow :=
              negOnePow_eq_of_even_sub ⟨(m + T₁.deg l.1 - T₁.deg j.1) * (T₂.deg l.2 - T₂.deg j.2), by ring⟩
            simp only [Fintype.sum_prod_type] at *
            rw [hz1, hz2, hcL, hcR, hceq]
            simp only [zero_add, add_zero, smul_zero, sub_self]
        exact hgo }

/-- Right-factor embedding of a DG algebra hom `φ₂ : B₂.Hom (TwistEnd.dga T₂)` into
`TwistEnd.dga (T₁.commProd T₂ hc)` when its entries graded-commute with `T₁.f` and `T₁.δ`. -/
def TwistEnd.commProdRightHom {B₂ : DifferentialGradedAlgebra.{0, 0} k}
    (T₁ : TwistCol.Data E ι₁) (T₂ : TwistCol.Data E ι₂) (hc : T₁.Commute T₂)
    (φ₂ : B₂.Hom (TwistEnd.dga T₂))
    (hcf : ∀ b i₁ j₂ i₂, TwistEnd.val T₂ (φ₂.toAlgebraHom b) j₂ i₂ * T₁.f i₁ =
      T₁.f i₁ * TwistEnd.val T₂ (φ₂.toAlgebraHom b) j₂ i₂)
    (hcd : ∀ (n : ℤ) (b : B₂.A), b ∈ B₂.grading n → ∀ j₁ i₁ j₂ i₂,
      TwistEnd.val T₂ (φ₂.toAlgebraHom b) j₂ i₂ * T₁.δ j₁ i₁ =
        (((T₁.deg i₁ - T₁.deg j₁ + 1) * (n + T₂.deg i₂ - T₂.deg j₂)).negOnePow : ℤ) •
          (T₁.δ j₁ i₁ * TwistEnd.val T₂ (φ₂.toAlgebraHom b) j₂ i₂)) :
    B₂.Hom (TwistEnd.dga (T₁.commProd T₂ hc)) := by
  let P := T₁.commProd T₂ hc
  let piece : ∀ n : ℤ, B₂.grading n →ₗ[k] TwistEnd.Mat P := fun n ↦
    { toFun := fun b ↦ TwistEnd.commProdRightMat T₁ T₂ hc n (φ₂.toAlgebraHom b.1) (hcf b.1)
      map_add' := fun x y ↦ TwistEnd.ext P fun j i ↦ by
        rw [TwistEnd.val_add, TwistEnd.val_commProdRightMat, TwistEnd.val_commProdRightMat,
          TwistEnd.val_commProdRightMat]
        split_ifs
        · rw [Submodule.coe_add, map_add, TwistEnd.val_add, mul_add, smul_add]
        · exact (add_zero 0).symm
      map_smul' := fun r x ↦ TwistEnd.ext P fun j i ↦ by
        rw [RingHom.id_apply, TwistEnd.val_smul, TwistEnd.val_commProdRightMat,
          TwistEnd.val_commProdRightMat]
        split_ifs
        · rw [SetLike.val_smul, map_smul, TwistEnd.val_smul, mul_smul_comm, smul_comm]
        · exact (smul_zero r).symm }
  let toLin : B₂.A →ₗ[k] TwistEnd.Mat P :=
    DirectSum.toModule k ℤ (TwistEnd.Mat P) piece ∘ₗ
      (DirectSum.decomposeLinearEquiv B₂.grading).toLinearMap
  have hto_hom : ∀ (n : ℤ) (b : B₂.A) (hb : b ∈ B₂.grading n),
      toLin b = TwistEnd.commProdRightMat T₁ T₂ hc n (φ₂.toAlgebraHom b) (hcf b) := fun n b hb ↦ by
    change DirectSum.toModule k ℤ (TwistEnd.Mat P) piece
      (DirectSum.decompose B₂.grading b) = _
    rw [DirectSum.decompose_of_mem _ hb]
    change DirectSum.toModule k ℤ (TwistEnd.Mat P) piece
      (DirectSum.lof k ℤ (fun i ↦ B₂.grading i) n ⟨b, hb⟩) = _
    rw [DirectSum.toModule_lof]; rfl
  refine
    { toAlgebraHom :=
        { toFun := toLin
          map_one' := by
            rw [hto_hom 0 1 SetLike.GradedOne.one_mem]
            refine TwistEnd.ext P fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ ?_
            change (if j₁ = i₁ then
                ((T₁.deg i₁ * 0).negOnePow : ℤ) •
                  (T₁.f i₁ * TwistEnd.val T₂ (φ₂.toAlgebraHom 1) j₂ i₂) else 0) =
              Matrix.diagonal P.f (j₁, j₂) (i₁, i₂)
            rw [map_one]
            change (if j₁ = i₁ then _ • (T₁.f i₁ * Matrix.diagonal T₂.f j₂ i₂) else 0) = _
            by_cases h1 : j₁ = i₁
            · by_cases h2 : j₂ = i₂
              · subst h1 h2; simp [P, TwistCol.Data.commProd]
              · simp [h1, h2]
            · simp [h1]
          map_mul' := fun x y ↦ by
            induction x using DirectSum.Decomposition.inductionOn B₂.grading with
            | zero => simp
            | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
            | @homogeneous m x =>
              induction y using DirectSum.Decomposition.inductionOn B₂.grading with
              | zero => simp
              | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
              | @homogeneous n y =>
                rw [hto_hom (m + n) _ (SetLike.mul_mem_graded x.2 y.2),
                  hto_hom m x.1 x.2, hto_hom n y.1 y.2]
                refine TwistEnd.ext P fun j i ↦ ?_
                change (if j.1 = i.1 then _ else 0) = ∑ l : ι₁ × ι₂,
                  (if j.1 = l.1 then _ else 0) * (if l.1 = i.1 then _ else 0)
                rw [Fintype.sum_prod_type]
                split_ifs with h1
                · rw [h1, map_mul, Finset.sum_eq_single i.1 (fun l₁ _ hl₁ ↦
                    Finset.sum_eq_zero fun _ _ ↦ by simp [hl₁.symm]) (by simp)]
                  change ((T₁.deg i.1 * (m + n)).negOnePow : ℤ) •
                    (T₁.f i.1 * ∑ l₂ : ι₂, TwistEnd.val T₂ (φ₂.toAlgebraHom x.1) j.2 l₂ *
                      TwistEnd.val T₂ (φ₂.toAlgebraHom y.1) l₂ i.2) = _
                  rw [Finset.mul_sum, Finset.smul_sum]
                  refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
                  simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
                  rw [mul_assoc (T₁.f i.1), ← mul_assoc (TwistEnd.val T₂ (φ₂.toAlgebraHom x.1) j.2 l₂),
                    hcf, mul_assoc (T₁.f i.1), ← mul_assoc (T₁.f i.1) (T₁.f i.1), T₁.f_idem]
                  congr 1; rw [← Units.val_mul, ← Int.negOnePow_add]
                  exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨0, by ring⟩)
                · refine (Finset.sum_eq_zero fun l₁ _ ↦ Finset.sum_eq_zero fun l₂ _ ↦ ?_).symm
                  by_cases h : j.1 = l₁
                  · rw [if_neg (fun h' ↦ h1 (h.trans h')), mul_zero]
                  · rw [if_neg h, zero_mul]
          map_zero' := toLin.map_zero
          map_add' := toLin.map_add
          commutes' := fun r ↦ by
            rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.algebraMap_eq_smul_one]
            congr 1
            rw [hto_hom 0 1 SetLike.GradedOne.one_mem]
            refine TwistEnd.ext P fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ ?_
            change (if j₁ = i₁ then
                ((T₁.deg i₁ * 0).negOnePow : ℤ) •
                  (T₁.f i₁ * TwistEnd.val T₂ (φ₂.toAlgebraHom 1) j₂ i₂) else 0) =
              Matrix.diagonal P.f (j₁, j₂) (i₁, i₂)
            rw [map_one]
            change (if j₁ = i₁ then _ • (T₁.f i₁ * Matrix.diagonal T₂.f j₂ i₂) else 0) = _
            by_cases h1 : j₁ = i₁
            · by_cases h2 : j₂ = i₂
              · subst h1 h2; simp [P, TwistCol.Data.commProd]
              · simp [h1, h2]
            · simp [h1] }
      map_grading := fun n b hb ↦ by
        change toLin b ∈ TwistEnd.gr P n
        rw [hto_hom n b hb]; intro ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
        change (if j₁ = i₁ then _ else 0) ∈ E.grading (n + P.deg (i₁, i₂) - P.deg (j₁, j₂))
        split_ifs with h
        · subst h
          have hm := zsmul_mem (SetLike.mul_mem_graded (T₁.f_mem j₁) (φ₂.map_grading n b hb j₂ i₂))
            ((T₁.deg j₁ * n).negOnePow : ℤ)
          exact (show 0 + (n + T₂.deg i₂ - T₂.deg j₂) =
            n + (T₁.deg j₁ + T₂.deg i₂) - (T₁.deg j₁ + T₂.deg j₂) by ring) ▸ hm
        · exact zero_mem _
      map_d := fun b ↦ by
        have hgo : toLin (B₂.d b) = TwistEnd.dLin P (toLin b) := by
          induction b using DirectSum.Decomposition.inductionOn B₂.grading with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | @homogeneous n b =>
          have hmem : toLin b.1 ∈ TwistEnd.gr P n := by
            rw [hto_hom n b.1 b.2]; intro ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
            change (if j₁ = i₁ then _ else 0) ∈ E.grading (n + P.deg (i₁, i₂) - P.deg (j₁, j₂))
            split_ifs with h
            · subst h
              exact (show 0 + (n + T₂.deg i₂ - T₂.deg j₂) =
                n + (T₁.deg j₁ + T₂.deg i₂) - (T₁.deg j₁ + T₂.deg j₂) by ring) ▸
                zsmul_mem (SetLike.mul_mem_graded (T₁.f_mem j₁) (φ₂.map_grading n b.1 b.2 j₂ i₂)) _
            · exact zero_mem _
          refine TwistEnd.ext P fun j l ↦ ?_
          change TwistEnd.val P (toLin (B₂.d b.1)) j l = TwistEnd.val P (TwistEnd.dLin P (toLin b.1)) j l
          rw [TwistEnd.val_dLin_homog P hmem j l, hto_hom (n + 1) _ (B₂.d_mem n b.1 b.2),
            hto_hom n b.1 b.2]
          dsimp only [P, TwistCol.Data.commProd, TwistCol.commProdDelta]
          simp only [TwistEnd.val_commProdRightMat, φ₂.map_d]
          simp only [add_mul (R := E.A), mul_add (R := E.A), Finset.sum_add_distrib, map_add, smul_add]
          split_ifs with hjl
          · simp only [hjl.symm, Fintype.sum_prod_type]
            rw [show (TwistEnd.dga T₂).d (φ₂.toAlgebraHom b.1) = TwistEnd.dLin T₂ (φ₂.toAlgebraHom b.1) from rfl,
              TwistEnd.val_dLin_homog T₂ (φ₂.map_grading n b.1 b.2) j.2 l.2,
              map_zsmul, E.leibniz 0 _ _ _ (T₁.f_mem j.1) (φ₂.map_grading n b.1 b.2 j.2 l.2),
              T₁.f_d, zero_mul, zero_add]
            have hsumL : ∑ i₁ : ι₁, ∑ i₂ : ι₂,
                (if j.1 = i₁ then ((T₁.deg i₁).negOnePow : ℤ) • (T₁.f i₁ * T₂.δ j.2 i₂) else 0) *
                (if i₁ = j.1 then ((T₁.deg j.1 * n).negOnePow : ℤ) •
                  (T₁.f j.1 * TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) i₂ l.2) else 0) =
                ∑ i₂ : ι₂, ((T₁.deg j.1 * (n + 1)).negOnePow : ℤ) •
                  (T₁.f j.1 * (T₂.δ j.2 i₂ * TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) i₂ l.2)) := by
              rw [Finset.sum_eq_single j.1 (fun i₁ _ hi₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                simp [hi₁.symm]) (by simp)]
              refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
              simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
              rw [mul_assoc (T₁.f j.1), ← mul_assoc (T₂.δ j.2 i₂), hc.fd, mul_assoc (T₁.f j.1),
                ← mul_assoc (T₁.f j.1) (T₁.f j.1), T₁.f_idem]
              congr 1; rw [← Units.val_mul, ← Int.negOnePow_add]
              exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨0, by ring⟩)
            have hsumR : ∑ i₁ : ι₁, ∑ i₂ : ι₂,
                (if j.1 = i₁ then ((T₁.deg i₁ * n).negOnePow : ℤ) •
                  (T₁.f i₁ * TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) j.2 i₂) else 0) *
                (if i₁ = j.1 then ((T₁.deg j.1).negOnePow : ℤ) • (T₁.f j.1 * T₂.δ i₂ l.2) else 0) =
                ∑ i₂ : ι₂, ((T₁.deg j.1 * (n + 1)).negOnePow : ℤ) •
                  (T₁.f j.1 * (TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) j.2 i₂ * T₂.δ i₂ l.2)) := by
              rw [Finset.sum_eq_single j.1 (fun i₁ _ hi₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                simp [hi₁.symm]) (by simp)]
              refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
              simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
              rw [mul_assoc (T₁.f j.1), ← mul_assoc (TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) j.2 i₂),
                hcf, mul_assoc (T₁.f j.1), ← mul_assoc (T₁.f j.1) (T₁.f j.1), T₁.f_idem]
              congr 1; rw [← Units.val_mul, ← Int.negOnePow_add]
              exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨0, by ring⟩)
            have hdiff : ((T₁.deg j.1 * (n + 1)).negOnePow : ℤ) * ((T₂.deg j.2).negOnePow : ℤ) =
                ((T₁.deg j.1 + T₂.deg j.2).negOnePow : ℤ) *
                  (((T₁.deg j.1 * n).negOnePow : ℤ) * ((0 : ℤ).negOnePow : ℤ)) := by
              simp only [← Units.val_mul, ← Int.negOnePow_add]
              exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨0, by ring⟩)
            have hcL : ∑ i₁ : ι₁, ∑ i₂ : ι₂,
                (if j.2 = i₂ then ((T₂.deg i₂ * (T₁.deg i₁ - T₁.deg j.1 + 1)).negOnePow : ℤ) •
                  (T₁.δ j.1 i₁ * T₂.f i₂) else 0) *
                (if i₁ = j.1 then ((T₁.deg j.1 * n).negOnePow : ℤ) •
                  (T₁.f j.1 * TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) i₂ l.2) else 0) =
                (((T₂.deg j.2 * (T₁.deg j.1 - T₁.deg j.1 + 1) + T₁.deg j.1 * n).negOnePow : ℤ)) •
                  (T₁.δ j.1 j.1 * TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) j.2 l.2) := by
              rw [Finset.sum_eq_single j.1 (fun i₁ _ hi₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                  simp [hi₁]) (by simp),
                Finset.sum_eq_single j.2 (fun i₂ _ hi₂ ↦ by simp [hi₂.symm]) (by simp)]
              simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
              rw [mul_assoc (T₁.δ j.1 j.1), ← mul_assoc (T₂.f j.2), hc.ff, mul_assoc (T₁.f j.1),
                ((φ₂.toAlgebraHom b.1).cut j.2 l.2).1,
                ← mul_assoc (T₁.δ j.1 j.1), T₁.δ_right]
              congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]
              exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨0, by ring⟩)
            have hcR : ((n.negOnePow : ℤ)) • ∑ i₁ : ι₁, ∑ i₂ : ι₂,
                (if j.1 = i₁ then ((T₁.deg i₁ * n).negOnePow : ℤ) •
                  (T₁.f i₁ * TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) j.2 i₂) else 0) *
                (if i₂ = l.2 then ((T₂.deg l.2 * (T₁.deg j.1 - T₁.deg i₁ + 1)).negOnePow : ℤ) •
                  (T₁.δ i₁ j.1 * T₂.f l.2) else 0) =
                (((n + T₁.deg j.1 * n + T₂.deg l.2 * (T₁.deg j.1 - T₁.deg j.1 + 1) +
                  (T₁.deg j.1 - T₁.deg j.1 + 1) * (n + T₂.deg l.2 - T₂.deg j.2)).negOnePow : ℤ)) •
                  (T₁.δ j.1 j.1 * TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) j.2 l.2) := by
              rw [Finset.sum_eq_single j.1 (fun i₁ _ hi₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                  simp [hi₁.symm]) (by simp),
                Finset.sum_eq_single l.2 (fun i₂ _ hi₂ ↦ by simp [hi₂]) (by simp)]
              simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
              rw [mul_assoc (T₁.f j.1), ← mul_assoc (TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) j.2 l.2),
                hcd n b.1 b.2, smul_mul_assoc, mul_smul_comm, smul_smul,
                mul_assoc (T₁.δ j.1 j.1), ((φ₂.toAlgebraHom b.1).cut j.2 l.2).2,
                ← mul_assoc (T₁.f j.1), T₁.δ_left]
              congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]
              exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨0, by ring⟩)
            have hceq : (T₂.deg j.2 * (T₁.deg j.1 - T₁.deg j.1 + 1) + T₁.deg j.1 * n).negOnePow =
                (n + T₁.deg j.1 * n + T₂.deg l.2 * (T₁.deg j.1 - T₁.deg j.1 + 1) +
                  (T₁.deg j.1 - T₁.deg j.1 + 1) * (n + T₂.deg l.2 - T₂.deg j.2)).negOnePow :=
              negOnePow_eq_of_even_sub ⟨-(n + T₂.deg l.2 - T₂.deg j.2), by ring⟩
            rw [hsumL, hsumR, hcL, hcR, hceq]
            simp only [mul_sub, mul_add (R := E.A), smul_sub, smul_add, mul_smul_comm,
              Finset.mul_sum, Finset.smul_sum, smul_smul, hdiff]
            have hcongr : ∑ x : ι₂, (((T₁.deg j.1 * (n + 1)).negOnePow : ℤ) * (n.negOnePow : ℤ)) •
                  (T₁.f j.1 * (TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) j.2 x * T₂.δ x l.2)) =
                ∑ x : ι₂, ((n.negOnePow : ℤ) * ((T₁.deg j.1 * (n + 1)).negOnePow : ℤ)) •
                  (T₁.f j.1 * (TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) j.2 x * T₂.δ x l.2)) :=
              Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
            rw [hcongr]
            abel
          · rw [map_zero, smul_zero, add_zero]
            have hz1 : ∑ i₁ : ι₁, ∑ i₂ : ι₂,
                (if j.1 = i₁ then ((T₁.deg i₁).negOnePow : ℤ) • (T₁.f i₁ * T₂.δ j.2 i₂) else 0) *
                (if i₁ = l.1 then ((T₁.deg l.1 * n).negOnePow : ℤ) •
                  (T₁.f l.1 * TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) i₂ l.2) else 0) = 0 :=
              Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ by
                by_cases h : j.1 = i₁
                · rw [if_neg (fun h' ↦ hjl (h.trans h')), mul_zero]
                · rw [if_neg h, zero_mul]
            have hz2 : ∑ i₁ : ι₁, ∑ i₂ : ι₂,
                (if j.1 = i₁ then ((T₁.deg i₁ * n).negOnePow : ℤ) •
                  (T₁.f i₁ * TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) j.2 i₂) else 0) *
                (if i₁ = l.1 then ((T₁.deg l.1).negOnePow : ℤ) • (T₁.f l.1 * T₂.δ i₂ l.2) else 0) = 0 :=
              Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ by
                by_cases h : j.1 = i₁
                · rw [if_neg (fun h' ↦ hjl (h.trans h')), mul_zero]
                · rw [if_neg h, zero_mul]
            have hcL : ∑ i₁ : ι₁, ∑ i₂ : ι₂,
                (if j.2 = i₂ then ((T₂.deg i₂ * (T₁.deg i₁ - T₁.deg j.1 + 1)).negOnePow : ℤ) •
                  (T₁.δ j.1 i₁ * T₂.f i₂) else 0) *
                (if i₁ = l.1 then ((T₁.deg l.1 * n).negOnePow : ℤ) •
                  (T₁.f l.1 * TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) i₂ l.2) else 0) =
                (((T₂.deg j.2 * (T₁.deg l.1 - T₁.deg j.1 + 1) + T₁.deg l.1 * n).negOnePow : ℤ)) •
                  (T₁.δ j.1 l.1 * TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) j.2 l.2) := by
              rw [Finset.sum_eq_single l.1 (fun i₁ _ hi₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                  simp [hi₁]) (by simp),
                Finset.sum_eq_single j.2 (fun i₂ _ hi₂ ↦ by simp [hi₂.symm]) (by simp)]
              simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
              rw [mul_assoc (T₁.δ j.1 l.1), ← mul_assoc (T₂.f j.2), hc.ff, mul_assoc (T₁.f l.1),
                ((φ₂.toAlgebraHom b.1).cut j.2 l.2).1,
                ← mul_assoc (T₁.δ j.1 l.1), T₁.δ_right]
              congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]
              exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨0, by ring⟩)
            have hcR : ((n.negOnePow : ℤ)) • ∑ i₁ : ι₁, ∑ i₂ : ι₂,
                (if j.1 = i₁ then ((T₁.deg i₁ * n).negOnePow : ℤ) •
                  (T₁.f i₁ * TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) j.2 i₂) else 0) *
                (if i₂ = l.2 then ((T₂.deg l.2 * (T₁.deg l.1 - T₁.deg i₁ + 1)).negOnePow : ℤ) •
                  (T₁.δ i₁ l.1 * T₂.f l.2) else 0) =
                (((n + T₁.deg j.1 * n + T₂.deg l.2 * (T₁.deg l.1 - T₁.deg j.1 + 1) +
                  (T₁.deg l.1 - T₁.deg j.1 + 1) * (n + T₂.deg l.2 - T₂.deg j.2)).negOnePow : ℤ)) •
                  (T₁.δ j.1 l.1 * TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) j.2 l.2) := by
              rw [Finset.sum_eq_single j.1 (fun i₁ _ hi₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                  simp [hi₁.symm]) (by simp),
                Finset.sum_eq_single l.2 (fun i₂ _ hi₂ ↦ by simp [hi₂]) (by simp)]
              simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
              rw [mul_assoc (T₁.f j.1), ← mul_assoc (TwistEnd.val T₂ (φ₂.toAlgebraHom b.1) j.2 l.2),
                hcd n b.1 b.2, smul_mul_assoc, mul_smul_comm, smul_smul,
                mul_assoc (T₁.δ j.1 l.1), ((φ₂.toAlgebraHom b.1).cut j.2 l.2).2,
                ← mul_assoc (T₁.f j.1), T₁.δ_left]
              congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]
              exact congrArg Units.val (negOnePow_eq_of_even_sub ⟨0, by ring⟩)
            have hceq : (T₂.deg j.2 * (T₁.deg l.1 - T₁.deg j.1 + 1) + T₁.deg l.1 * n).negOnePow =
                (n + T₁.deg j.1 * n + T₂.deg l.2 * (T₁.deg l.1 - T₁.deg j.1 + 1) +
                  (T₁.deg l.1 - T₁.deg j.1 + 1) * (n + T₂.deg l.2 - T₂.deg j.2)).negOnePow :=
              negOnePow_eq_of_even_sub
                ⟨(T₁.deg l.1 - T₁.deg j.1 + 1) * (T₂.deg j.2 - T₂.deg l.2) - n, by ring⟩
            simp only [Fintype.sum_prod_type] at *
            rw [hz1, hz2, hcL, hcR, hceq]
            simp only [zero_add, add_zero, smul_zero, sub_self]
        exact hgo }

/-- Evaluation of `commProdLeftHom` on a homogeneous element `a ∈ B₁.grading m`. -/
lemma TwistEnd.commProdLeftHom_apply_homog {B₁ : DifferentialGradedAlgebra.{0, 0} k}
    (T₁ : TwistCol.Data E ι₁) (T₂ : TwistCol.Data E ι₂) (hc : T₁.Commute T₂)
    (φ₁ : B₁.Hom (TwistEnd.dga T₁)) (hcf hcd) {m : ℤ} {a : B₁.A} (ha : a ∈ B₁.grading m) :
    (TwistEnd.commProdLeftHom T₁ T₂ hc φ₁ hcf hcd).toAlgebraHom a =
      TwistEnd.commProdLeftMat T₁ T₂ hc m (φ₁.toAlgebraHom a) (hcf a) := by
  dsimp only [TwistEnd.commProdLeftHom]
  change DirectSum.toModule k ℤ (TwistEnd.Mat (T₁.commProd T₂ hc)) _
    (DirectSum.decompose B₁.grading a) = _
  rw [DirectSum.decompose_of_mem _ ha]
  change DirectSum.toModule k ℤ (TwistEnd.Mat (T₁.commProd T₂ hc)) _
    (DirectSum.lof k ℤ (fun i ↦ B₁.grading i) m ⟨a, ha⟩) = _
  rw [DirectSum.toModule_lof]; rfl

/-- Evaluation of `commProdRightHom` on a homogeneous element `b ∈ B₂.grading n`. -/
lemma TwistEnd.commProdRightHom_apply_homog {B₂ : DifferentialGradedAlgebra.{0, 0} k}
    (T₁ : TwistCol.Data E ι₁) (T₂ : TwistCol.Data E ι₂) (hc : T₁.Commute T₂)
    (φ₂ : B₂.Hom (TwistEnd.dga T₂)) (hcf hcd) {n : ℤ} {b : B₂.A} (hb : b ∈ B₂.grading n) :
    (TwistEnd.commProdRightHom T₁ T₂ hc φ₂ hcf hcd).toAlgebraHom b =
      TwistEnd.commProdRightMat T₁ T₂ hc n (φ₂.toAlgebraHom b) (hcf b) := by
  dsimp only [TwistEnd.commProdRightHom]
  change DirectSum.toModule k ℤ (TwistEnd.Mat (T₁.commProd T₂ hc)) _
    (DirectSum.decompose B₂.grading b) = _
  rw [DirectSum.decompose_of_mem _ hb]
  change DirectSum.toModule k ℤ (TwistEnd.Mat (T₁.commProd T₂ hc)) _
    (DirectSum.lof k ℤ (fun i ↦ B₂.grading i) n ⟨b, hb⟩) = _
  rw [DirectSum.toModule_lof]; rfl

/-- If homogeneous `a ∈ B₁.grading m` and `b ∈ B₂.grading n` have entrywise graded-commuting
images under `φ₁` and `φ₂`, their embeddings into `TwistEnd.dga (T₁.commProd T₂ hc)` graded-commute. -/
lemma TwistEnd.commProdLeft_comm_right {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} k}
    (T₁ : TwistCol.Data E ι₁) (T₂ : TwistCol.Data E ι₂) (hc : T₁.Commute T₂)
    (φ₁ : B₁.Hom (TwistEnd.dga T₁)) (hcf₁ hcd₁)
    (φ₂ : B₂.Hom (TwistEnd.dga T₂)) (hcf₂ hcd₂)
    {m n : ℤ} {a : B₁.A} {b : B₂.A} (ha : a ∈ B₁.grading m) (hb : b ∈ B₂.grading n)
    (hcomm : ∀ j₁ i₁ j₂ i₂,
      TwistEnd.val T₂ (φ₂.toAlgebraHom b) j₂ i₂ * TwistEnd.val T₁ (φ₁.toAlgebraHom a) j₁ i₁ =
        (((m + T₁.deg i₁ - T₁.deg j₁) * (n + T₂.deg i₂ - T₂.deg j₂)).negOnePow : ℤ) •
          (TwistEnd.val T₁ (φ₁.toAlgebraHom a) j₁ i₁ * TwistEnd.val T₂ (φ₂.toAlgebraHom b) j₂ i₂)) :
    (TwistEnd.commProdRightHom T₁ T₂ hc φ₂ hcf₂ hcd₂).toAlgebraHom b *
      (TwistEnd.commProdLeftHom T₁ T₂ hc φ₁ hcf₁ hcd₁).toAlgebraHom a =
    ((m * n).negOnePow : ℤ) •
      ((TwistEnd.commProdLeftHom T₁ T₂ hc φ₁ hcf₁ hcd₁).toAlgebraHom a *
        (TwistEnd.commProdRightHom T₁ T₂ hc φ₂ hcf₂ hcd₂).toAlgebraHom b) := by
  let P := T₁.commProd T₂ hc
  rw [TwistEnd.commProdLeftHom_apply_homog T₁ T₂ hc φ₁ hcf₁ hcd₁ ha,
    TwistEnd.commProdRightHom_apply_homog T₁ T₂ hc φ₂ hcf₂ hcd₂ hb]
  refine TwistEnd.ext P fun j i ↦ ?_
  change ∑ l : ι₁ × ι₂,
      TwistEnd.val P (TwistEnd.commProdRightMat T₁ T₂ hc n (φ₂.toAlgebraHom b) (hcf₂ b)) j l *
      TwistEnd.val P (TwistEnd.commProdLeftMat T₁ T₂ hc m (φ₁.toAlgebraHom a) (hcf₁ a)) l i =
    ((m * n).negOnePow : ℤ) • ∑ l : ι₁ × ι₂,
      TwistEnd.val P (TwistEnd.commProdLeftMat T₁ T₂ hc m (φ₁.toAlgebraHom a) (hcf₁ a)) j l *
      TwistEnd.val P (TwistEnd.commProdRightMat T₁ T₂ hc n (φ₂.toAlgebraHom b) (hcf₂ b)) l i
  rw [Finset.sum_eq_single (j.1, i.2)
    (fun l _ hl ↦ by
      simp only [TwistEnd.val_commProdRightMat, TwistEnd.val_commProdLeftMat]
      by_cases h1 : j.1 = l.1
      · by_cases h2 : l.2 = i.2
        · exact (hl (Prod.ext h1.symm h2)).elim
        · simp [h2]
      · simp [h1]) (by simp),
    Finset.sum_eq_single (i.1, j.2)
    (fun l _ hl ↦ by
      simp only [TwistEnd.val_commProdRightMat, TwistEnd.val_commProdLeftMat]
      by_cases h2 : j.2 = l.2
      · by_cases h1 : l.1 = i.1
        · exact (hl (Prod.ext h1 h2.symm)).elim
        · simp [h1]
      · simp [h2]) (by simp)]
  simp only [TwistEnd.val_commProdRightMat, TwistEnd.val_commProdLeftMat, ↓reduceIte,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_assoc (T₁.f j.1), ← mul_assoc (TwistEnd.val T₂ (φ₂.toAlgebraHom b) j.2 i.2), hcomm,
    smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_assoc (TwistEnd.val T₁ (φ₁.toAlgebraHom a) j.1 i.1), ((φ₂.toAlgebraHom b).cut j.2 i.2).2,
    ← mul_assoc (T₁.f j.1), ((φ₁.toAlgebraHom a).cut j.1 i.1).1]
  conv_rhs =>
    rw [mul_assoc (TwistEnd.val T₁ (φ₁.toAlgebraHom a) j.1 i.1), ← mul_assoc (T₂.f j.2), hc.ff,
      mul_assoc (T₁.f i.1), ((φ₂.toAlgebraHom b).cut j.2 i.2).1,
      ← mul_assoc (TwistEnd.val T₁ (φ₁.toAlgebraHom a) j.1 i.1), ((φ₁.toAlgebraHom a).cut j.1 i.1).2]
  congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]
  exact congrArg Units.val (negOnePow_eq_of_even_sub
    ⟨(m + T₁.deg i.1 - T₁.deg j.1) * (T₂.deg i.2 - T₂.deg j.2), by ring⟩)

end CommProd

end IntegralARC.Kernel
