/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TensorTwist
public import IntegralARC.ProjectiveLine.Successor
public import IntegralARC.PuncturedSquare.ShuffleLoc
public import IntegralARC.PuncturedSquare.ShuffleCompact

/-! # Strict successor bimodule on `psShuffleU` / `psShuffleV` (Lemma 4.3, part 1)

Constructs the two-coordinate external tensor product of `TwistCol.Data` and `TwistEnd` maps on
`shuffleDGA`, and specializes it to the localized projective-line successor `p1SuccDataU` /
`p1SuccHom` from `IntegralARC.ProjectiveLine.Successor`:

1. **Generic two-coordinate `TwistCol` product on `shuffleDGA`:**
   - `shuffleCommProdData`: external product `(TwistCol.push shuffleInclL data).commProd
     (TwistCol.push shuffleInclR data)` over `shuffleDGA D_S isPin_S` when `data.f` and `data.δ`
     are pin-free.
   - `shuffleCommProdHom`: strict DG algebra map `shuffleDGA D_T isPin_T → TwistEnd.dga
     shuffleCommProdData` induced via `shuffleLiftPair` whenever `ρ : D_T.algebra → TwistEnd.dga
     data` maps vertex idempotents and non-pin arrows to matrices with pin-free entries.
   - `shuffleCommProdHom_comp_inclL`, `shuffleCommProdHom_comp_inclR`,
     `shuffleCommProdHom_val_inclL_mul_inclR`, and `shuffleCommProdData_weight`.
2. **Specialization to the punctured-square successor:**
   - `p1SuccDataU_pinFree`, `psSuccDataU`, `psSuccWeight`, `psSuccDataU_weight_lt`,
     `psSuccBase`, `psSuccVert`, `psSuccDataU_f`.
   - `psSuccHom : (psShuffleV R).Hom (TwistEnd.dga (psSuccDataU R))`, `psSuccBim`,
     `psSuccHom_comp_inclL`, `psSuccHom_comp_inclR`.
3. **Strict evaluation formulas:**
   - `psSuccHom_idem`: diagonal vertex map matching `psSuccVert`.
   - `psSuccHom_comp_psIncl1_tmul`, `psSuccHom_comp_psIncl2_tmul`, `psSuccHom_comp_psInclD_tmul`.
   - `psSuccHom_t1`, `psSuccHom_t2`, `psSuccHom_g1`, `psSuccHom_g2`,
     `psSuccHom_eta1`, `psSuccHom_eta2`.
   - `psSuccHom_psOmega`: `psOmega R` maps strictly to the single entry `(psShuffleUHom R) (psOmega R)`
     at `((.e, .e), (.h, .h))`.
   - `psSuccHom_e_h_slice`: sign-free evaluation of `psIncl1 (a ⊗ e_4)`, `psIncl1 (a ⊗ e_5)`,
     and `psIncl1 (a ⊗ t)` for arbitrary `a : (p1PinFD R).toDGA.A`.
-/

@[expose] public noncomputable section

namespace IntegralARC.PuncturedSquare

open TauCeti TauCeti.PathAlgebra DifferentialGraded DifferentialGradedAlgebra
  IntegralARC.Lift IntegralARC.Kernel IntegralARC.ProjectiveLine
open scoped TensorProduct GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) psSuccAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

/-! ## Section 1: Generic two-coordinate `TwistCol` product on `shuffleDGA` -/

section GenericShuffleCommProd

variable {R : Type} [CommRing R] {nS nT : ℕ}
  {QS : Quiver.{0} (Fin nS)} {QT : Quiver.{0} (Fin nT)}
  (DS : @QuiverDGData R _ nS QS)
  (isPinS : ∀ {i j : Fin nS}, QS.Hom i j → Bool)
  (hpfS : ∀ {i j : Fin nS} (e : QS.Hom i j), IsPinFree (Q := QS) isPinS (DS.boundary e))
  {α : Type} [Fintype α] [DecidableEq α]
  (data : TwistCol.Data DS.algebra α)

/-- Pin-free `TwistCol.Data` pushed to the left and right factors of `shuffleDGA` graded-commute. -/
lemma shuffleCommProd_commute
    (hf : ∀ i, IsPinFree (Q := QS) isPinS (data.f i))
    (hδ : ∀ j i, IsPinFree (Q := QS) isPinS (data.δ j i)) :
    (TwistCol.push (@shuffleInclL R _ nS QS DS isPinS hpfS) data).Commute
      (TwistCol.push (@shuffleInclR R _ nS QS DS isPinS hpfS) data) where
  ff i₁ i₂ := by
    have h := @shuffleInclL_comm_R R _ nS QS DS isPinS hpfS 0 0 (data.f i₁) (data.f i₂)
      (data.f_mem i₁) (data.f_mem i₂) (Or.inl (hf i₁))
    rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h
  fd i₁ j₂ i₂ := by
    have h := @shuffleInclL_comm_R R _ nS QS DS isPinS hpfS 0 _ (data.f i₁) (data.δ j₂ i₂)
      (data.f_mem i₁) (data.δ_mem j₂ i₂) (Or.inl (hf i₁))
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h
  df j₁ i₁ i₂ := by
    have h := @shuffleInclL_comm_R R _ nS QS DS isPinS hpfS _ 0 (data.δ j₁ i₁) (data.f i₂)
      (data.δ_mem j₁ i₁) (data.f_mem i₂) (Or.inr (hf i₂))
    rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h
  dd j₁ i₁ j₂ i₂ :=
    @shuffleInclL_comm_R R _ nS QS DS isPinS hpfS _ _ (data.δ j₁ i₁) (data.δ j₂ i₂)
      (data.δ_mem j₁ i₁) (data.δ_mem j₂ i₂) (Or.inl (hδ j₁ i₁))

/-- Two-coordinate external product of a pin-free `TwistCol.Data` over `shuffleDGA`. -/
def shuffleCommProdData
    (hf : ∀ i, IsPinFree (Q := QS) isPinS (data.f i))
    (hδ : ∀ j i, IsPinFree (Q := QS) isPinS (data.δ j i)) :
    TwistCol.Data (@shuffleDGA R _ nS QS DS isPinS hpfS) (α × α) :=
  (TwistCol.push (@shuffleInclL R _ nS QS DS isPinS hpfS) data).commProd
    (TwistCol.push (@shuffleInclR R _ nS QS DS isPinS hpfS) data)
    (shuffleCommProd_commute DS isPinS hpfS data hf hδ)

/-- Strict weight function on `shuffleCommProdData` induced by a strict weight on `data`. -/
lemma shuffleCommProdData_weight
    (hf : ∀ i, IsPinFree (Q := QS) isPinS (data.f i))
    (hδ : ∀ j i, IsPinFree (Q := QS) isPinS (data.δ j i))
    (w : α → ℕ) (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i)
    (j i : α × α) (h : (shuffleCommProdData DS isPinS hpfS data hf hδ).δ j i ≠ 0) :
    w j.1 + w j.2 < w i.1 + w i.2 := by
  refine TwistCol.commProd_weight (shuffleCommProd_commute DS isPinS hpfS data hf hδ) w w
    (fun a b hab ↦ hw a b fun h0 ↦ hab (by
      change (@shuffleInclL R _ nS QS DS isPinS hpfS).toAlgebraHom (data.δ a b) = 0
      rw [h0, map_zero]))
    (fun a b hab ↦ hw a b fun h0 ↦ hab (by
      change (@shuffleInclR R _ nS QS DS isPinS hpfS).toAlgebraHom (data.δ a b) = 0
      rw [h0, map_zero])) j i h

lemma shuffleCommProdLeft_hcf {B : DifferentialGradedAlgebra.{0, 0} R}
    (hf : ∀ i, IsPinFree (Q := QS) isPinS (data.f i))
    (ρ : B.Hom (TwistEnd.dga data)) (a : B.A) (j₁ i₁ i₂ : α) :
    (@shuffleInclR R _ nS QS DS isPinS hpfS).toAlgebraHom (data.f i₂) *
        TwistEnd.val (TwistCol.push (@shuffleInclL R _ nS QS DS isPinS hpfS) data)
          (((TwistEnd.pushHom (@shuffleInclL R _ nS QS DS isPinS hpfS) data).comp ρ).toAlgebraHom a)
          j₁ i₁ =
      TwistEnd.val (TwistCol.push (@shuffleInclL R _ nS QS DS isPinS hpfS) data)
          (((TwistEnd.pushHom (@shuffleInclL R _ nS QS DS isPinS hpfS) data).comp ρ).toAlgebraHom a)
          j₁ i₁ *
        (@shuffleInclR R _ nS QS DS isPinS hpfS).toAlgebraHom (data.f i₂) := by
  change (@shuffleInclR R _ nS QS DS isPinS hpfS).toAlgebraHom (data.f i₂) *
      (@shuffleInclL R _ nS QS DS isPinS hpfS).toAlgebraHom (TwistEnd.val data (ρ.toAlgebraHom a) j₁ i₁) =
    (@shuffleInclL R _ nS QS DS isPinS hpfS).toAlgebraHom (TwistEnd.val data (ρ.toAlgebraHom a) j₁ i₁) *
      (@shuffleInclR R _ nS QS DS isPinS hpfS).toAlgebraHom (data.f i₂)
  induction a using DirectSum.Decomposition.inductionOn B.grading with
  | zero =>
    rw [map_zero, show TwistEnd.val data 0 j₁ i₁ = 0 from rfl, map_zero, mul_zero, zero_mul]
  | add x y hx hy =>
    rw [map_add, TwistEnd.val_add, map_add, mul_add, add_mul, hx, hy]
  | @homogeneous m a =>
    have h := @shuffleInclL_comm_R R _ nS QS DS isPinS hpfS _ 0
      (TwistEnd.val data (ρ.toAlgebraHom a.1) j₁ i₁) (data.f i₂)
      (ρ.map_grading m a.1 a.2 j₁ i₁) (data.f_mem i₂) (Or.inr (hf i₂))
    rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h

lemma shuffleCommProdLeft_hcd {B : DifferentialGradedAlgebra.{0, 0} R}
    (hδ : ∀ j i, IsPinFree (Q := QS) isPinS (data.δ j i))
    (ρ : B.Hom (TwistEnd.dga data)) (m : ℤ) (a : B.A) (ha : a ∈ B.grading m) (j₁ i₁ j₂ i₂ : α) :
    (@shuffleInclR R _ nS QS DS isPinS hpfS).toAlgebraHom (data.δ j₂ i₂) *
        TwistEnd.val (TwistCol.push (@shuffleInclL R _ nS QS DS isPinS hpfS) data)
          (((TwistEnd.pushHom (@shuffleInclL R _ nS QS DS isPinS hpfS) data).comp ρ).toAlgebraHom a)
          j₁ i₁ =
      (((m + data.deg i₁ - data.deg j₁) * (data.deg i₂ - data.deg j₂ + 1)).negOnePow : ℤ) •
        (TwistEnd.val (TwistCol.push (@shuffleInclL R _ nS QS DS isPinS hpfS) data)
            (((TwistEnd.pushHom (@shuffleInclL R _ nS QS DS isPinS hpfS) data).comp ρ).toAlgebraHom a)
            j₁ i₁ *
          (@shuffleInclR R _ nS QS DS isPinS hpfS).toAlgebraHom (data.δ j₂ i₂)) :=
  @shuffleInclL_comm_R R _ nS QS DS isPinS hpfS _ _
    (TwistEnd.val data (ρ.toAlgebraHom a) j₁ i₁) (data.δ j₂ i₂)
    (ρ.map_grading m a ha j₁ i₁) (data.δ_mem j₂ i₂) (Or.inr (hδ j₂ i₂))

lemma shuffleCommProdRight_hcf {B : DifferentialGradedAlgebra.{0, 0} R}
    (hf : ∀ i, IsPinFree (Q := QS) isPinS (data.f i))
    (ρ : B.Hom (TwistEnd.dga data)) (b : B.A) (i₁ j₂ i₂ : α) :
    TwistEnd.val (TwistCol.push (@shuffleInclR R _ nS QS DS isPinS hpfS) data)
          (((TwistEnd.pushHom (@shuffleInclR R _ nS QS DS isPinS hpfS) data).comp ρ).toAlgebraHom b)
          j₂ i₂ *
        (@shuffleInclL R _ nS QS DS isPinS hpfS).toAlgebraHom (data.f i₁) =
      (@shuffleInclL R _ nS QS DS isPinS hpfS).toAlgebraHom (data.f i₁) *
        TwistEnd.val (TwistCol.push (@shuffleInclR R _ nS QS DS isPinS hpfS) data)
          (((TwistEnd.pushHom (@shuffleInclR R _ nS QS DS isPinS hpfS) data).comp ρ).toAlgebraHom b)
          j₂ i₂ := by
  change (@shuffleInclR R _ nS QS DS isPinS hpfS).toAlgebraHom (TwistEnd.val data (ρ.toAlgebraHom b) j₂ i₂) *
      (@shuffleInclL R _ nS QS DS isPinS hpfS).toAlgebraHom (data.f i₁) =
    (@shuffleInclL R _ nS QS DS isPinS hpfS).toAlgebraHom (data.f i₁) *
      (@shuffleInclR R _ nS QS DS isPinS hpfS).toAlgebraHom (TwistEnd.val data (ρ.toAlgebraHom b) j₂ i₂)
  induction b using DirectSum.Decomposition.inductionOn B.grading with
  | zero =>
    rw [map_zero, show TwistEnd.val data 0 j₂ i₂ = 0 from rfl, map_zero, zero_mul, mul_zero]
  | add x y hx hy =>
    rw [map_add, TwistEnd.val_add, map_add, add_mul, mul_add, hx, hy]
  | @homogeneous n b =>
    have h := @shuffleInclL_comm_R R _ nS QS DS isPinS hpfS 0 _
      (data.f i₁) (TwistEnd.val data (ρ.toAlgebraHom b.1) j₂ i₂)
      (data.f_mem i₁) (ρ.map_grading n b.1 b.2 j₂ i₂) (Or.inl (hf i₁))
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h

lemma shuffleCommProdRight_hcd {B : DifferentialGradedAlgebra.{0, 0} R}
    (hδ : ∀ j i, IsPinFree (Q := QS) isPinS (data.δ j i))
    (ρ : B.Hom (TwistEnd.dga data)) (n : ℤ) (b : B.A) (hb : b ∈ B.grading n) (j₁ i₁ j₂ i₂ : α) :
    TwistEnd.val (TwistCol.push (@shuffleInclR R _ nS QS DS isPinS hpfS) data)
          (((TwistEnd.pushHom (@shuffleInclR R _ nS QS DS isPinS hpfS) data).comp ρ).toAlgebraHom b)
          j₂ i₂ *
        (@shuffleInclL R _ nS QS DS isPinS hpfS).toAlgebraHom (data.δ j₁ i₁) =
      (((data.deg i₁ - data.deg j₁ + 1) * (n + data.deg i₂ - data.deg j₂)).negOnePow : ℤ) •
        ((@shuffleInclL R _ nS QS DS isPinS hpfS).toAlgebraHom (data.δ j₁ i₁) *
          TwistEnd.val (TwistCol.push (@shuffleInclR R _ nS QS DS isPinS hpfS) data)
            (((TwistEnd.pushHom (@shuffleInclR R _ nS QS DS isPinS hpfS) data).comp ρ).toAlgebraHom b)
            j₂ i₂) :=
  @shuffleInclL_comm_R R _ nS QS DS isPinS hpfS _ _
    (data.δ j₁ i₁) (TwistEnd.val data (ρ.toAlgebraHom b) j₂ i₂)
    (data.δ_mem j₁ i₁) (ρ.map_grading n b hb j₂ i₂) (Or.inl (hδ j₁ i₁))

/-- Left-coordinate embedding of `ρ : B → TwistEnd.dga data` into
`TwistEnd.dga (shuffleCommProdData ...)`. -/
def shuffleCommProdLeftHom {B : DifferentialGradedAlgebra.{0, 0} R}
    (hf : ∀ i, IsPinFree (Q := QS) isPinS (data.f i))
    (hδ : ∀ j i, IsPinFree (Q := QS) isPinS (data.δ j i))
    (ρ : B.Hom (TwistEnd.dga data)) :
    B.Hom (TwistEnd.dga (shuffleCommProdData DS isPinS hpfS data hf hδ)) :=
  TwistEnd.commProdLeftHom
    (TwistCol.push (@shuffleInclL R _ nS QS DS isPinS hpfS) data)
    (TwistCol.push (@shuffleInclR R _ nS QS DS isPinS hpfS) data)
    (shuffleCommProd_commute DS isPinS hpfS data hf hδ)
    ((TwistEnd.pushHom (@shuffleInclL R _ nS QS DS isPinS hpfS) data).comp ρ)
    (shuffleCommProdLeft_hcf DS isPinS hpfS data hf ρ)
    (shuffleCommProdLeft_hcd DS isPinS hpfS data hδ ρ)

/-- Right-coordinate embedding of `ρ : B → TwistEnd.dga data` into
`TwistEnd.dga (shuffleCommProdData ...)`. -/
def shuffleCommProdRightHom {B : DifferentialGradedAlgebra.{0, 0} R}
    (hf : ∀ i, IsPinFree (Q := QS) isPinS (data.f i))
    (hδ : ∀ j i, IsPinFree (Q := QS) isPinS (data.δ j i))
    (ρ : B.Hom (TwistEnd.dga data)) :
    B.Hom (TwistEnd.dga (shuffleCommProdData DS isPinS hpfS data hf hδ)) :=
  TwistEnd.commProdRightHom
    (TwistCol.push (@shuffleInclL R _ nS QS DS isPinS hpfS) data)
    (TwistCol.push (@shuffleInclR R _ nS QS DS isPinS hpfS) data)
    (shuffleCommProd_commute DS isPinS hpfS data hf hδ)
    ((TwistEnd.pushHom (@shuffleInclR R _ nS QS DS isPinS hpfS) data).comp ρ)
    (shuffleCommProdRight_hcf DS isPinS hpfS data hf ρ)
    (shuffleCommProdRight_hcd DS isPinS hpfS data hδ ρ)

lemma shuffleCommProdLeft_mul_right_val {B : DifferentialGradedAlgebra.{0, 0} R}
    (hf : ∀ i, IsPinFree (Q := QS) isPinS (data.f i))
    (hδ : ∀ j i, IsPinFree (Q := QS) isPinS (data.δ j i))
    (ρ : B.Hom (TwistEnd.dga data))
    {m n : ℤ} {a b : B.A} (ha : a ∈ B.grading m) (hb : b ∈ B.grading n)
    (j i : α × α) :
    TwistEnd.val (shuffleCommProdData DS isPinS hpfS data hf hδ)
        ((shuffleCommProdLeftHom DS isPinS hpfS data hf hδ ρ).toAlgebraHom a *
          (shuffleCommProdRightHom DS isPinS hpfS data hf hδ ρ).toAlgebraHom b) j i =
      (((data.deg j.2 * (m + data.deg i.1 - data.deg j.1) + data.deg i.1 * n).negOnePow : ℤ)) •
        ((@shuffleInclL R _ nS QS DS isPinS hpfS).toAlgebraHom
            (TwistEnd.val data (ρ.toAlgebraHom a) j.1 i.1) *
          (@shuffleInclR R _ nS QS DS isPinS hpfS).toAlgebraHom
            (TwistEnd.val data (ρ.toAlgebraHom b) j.2 i.2)) := by
  dsimp only [shuffleCommProdLeftHom, shuffleCommProdRightHom, shuffleCommProdData]
  have hL := TwistEnd.commProdLeftHom_apply_homog
    (TwistCol.push (@shuffleInclL R _ nS QS DS isPinS hpfS) data)
    (TwistCol.push (@shuffleInclR R _ nS QS DS isPinS hpfS) data)
    (shuffleCommProd_commute DS isPinS hpfS data hf hδ)
    ((TwistEnd.pushHom (@shuffleInclL R _ nS QS DS isPinS hpfS) data).comp ρ)
    (shuffleCommProdLeft_hcf DS isPinS hpfS data hf ρ)
    (shuffleCommProdLeft_hcd DS isPinS hpfS data hδ ρ) ha
  have hR := TwistEnd.commProdRightHom_apply_homog
    (TwistCol.push (@shuffleInclL R _ nS QS DS isPinS hpfS) data)
    (TwistCol.push (@shuffleInclR R _ nS QS DS isPinS hpfS) data)
    (shuffleCommProd_commute DS isPinS hpfS data hf hδ)
    ((TwistEnd.pushHom (@shuffleInclR R _ nS QS DS isPinS hpfS) data).comp ρ)
    (shuffleCommProdRight_hcf DS isPinS hpfS data hf ρ)
    (shuffleCommProdRight_hcd DS isPinS hpfS data hδ ρ) hb
  rw [show ((TwistEnd.commProdLeftHom _ _ _ _ _ _).toAlgebraHom a) *
      ((TwistEnd.commProdRightHom _ _ _ _ _ _).toAlgebraHom b) = _ from congrArg₂ (· * ·) hL hR]
  change ∑ l : α × α, _ = _
  rw [Finset.sum_eq_single (i.1, j.2)
    (fun l _ hl ↦ by
      simp only [TwistEnd.val_commProdLeftMat, TwistEnd.val_commProdRightMat]
      by_cases h2 : j.2 = l.2
      · by_cases h1 : l.1 = i.1
        · exact (hl (Prod.ext h1 h2.symm)).elim
        · simp [h1]
      · simp [h2]) (by simp)]
  simp only [TwistEnd.val_commProdLeftMat, TwistEnd.val_commProdRightMat, ↓reduceIte,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  refine congrArg₂ (· • ·) (by dsimp only [TwistCol.push]; ring_nf) ?_
  change ((@shuffleInclL R _ nS QS DS isPinS hpfS).toAlgebraHom
      (TwistEnd.val data (ρ.toAlgebraHom a) j.1 i.1) *
      (@shuffleInclR R _ nS QS DS isPinS hpfS).toAlgebraHom (data.f j.2)) *
    ((@shuffleInclL R _ nS QS DS isPinS hpfS).toAlgebraHom (data.f i.1) *
      (@shuffleInclR R _ nS QS DS isPinS hpfS).toAlgebraHom
        (TwistEnd.val data (ρ.toAlgebraHom b) j.2 i.2)) = _
  have hff : (@shuffleInclR R _ nS QS DS isPinS hpfS).toAlgebraHom (data.f j.2) *
      (@shuffleInclL R _ nS QS DS isPinS hpfS).toAlgebraHom (data.f i.1) =
    (@shuffleInclL R _ nS QS DS isPinS hpfS).toAlgebraHom (data.f i.1) *
      (@shuffleInclR R _ nS QS DS isPinS hpfS).toAlgebraHom (data.f j.2) :=
    (shuffleCommProd_commute DS isPinS hpfS data hf hδ).ff i.1 j.2
  rw [mul_assoc, ← mul_assoc ((@shuffleInclR R _ nS QS DS isPinS hpfS).toAlgebraHom (data.f j.2)),
    hff, mul_assoc ((@shuffleInclL R _ nS QS DS isPinS hpfS).toAlgebraHom (data.f i.1)),
    ← map_mul, ((ρ.toAlgebraHom b).cut j.2 i.2).1, ← mul_assoc, ← map_mul,
    ((ρ.toAlgebraHom a).cut j.1 i.1).2]

lemma shuffleCommProd_ofPath_isPinFree
    (DT : @QuiverDGData R _ nT QT)
    (isPinT : ∀ {i j : Fin nT}, QT.Hom i j → Bool)
    (ρ : DT.algebra.Hom (TwistEnd.dga data))
    (hpf_idem : ∀ (v : Fin nT) (r c : α),
      IsPinFree (Q := QS) isPinS
        (TwistEnd.val data (ρ.toAlgebraHom (@vertexIdempotent R (Fin nT) _ QT v)) r c))
    (hpf_arrow : ∀ {u v : Fin nT} (e : QT.Hom u v), isPinT e = false → ∀ (r c : α),
      IsPinFree (Q := QS) isPinS
        (TwistEnd.val data (ρ.toAlgebraHom (@ofArrow R (Fin nT) _ QT _ _ e)) r c))
    {u v : Fin nT} (p : @Quiver.Path (Fin nT) QT u v)
    (hp : pinCount (Q := QT) isPinT p = 0) (r c : α) :
    IsPinFree (Q := QS) isPinS
      (TwistEnd.val data (ρ.toAlgebraHom (@ofPath R (Fin nT) _ QT ⟨u, v, p⟩)) r c) := by
  induction p generalizing r c with
  | nil =>
    rw [← @vertexIdempotent_eq_ofPath R (Fin nT) _ QT u]
    exact hpf_idem u r c
  | @cons v w p e ih =>
    have he : isPinT e = false := by
      rw [@pinCount_cons nT QT isPinT] at hp
      cases h : isPinT e <;> simp [h] at hp ⊢
    have hp' : pinCount (Q := QT) isPinT p = 0 := by
      rw [@pinCount_cons nT QT isPinT] at hp
      simpa [he] using hp
    have hsplit : @ofPath R (Fin nT) _ QT ⟨u, w, @Quiver.Path.cons (Fin nT) QT u v w p e⟩ =
        @ofArrow R (Fin nT) _ QT _ _ e * @ofPath R (Fin nT) _ QT ⟨u, v, p⟩ := by
      rw [@ofArrow_eq_ofPath R (Fin nT) _ QT, @ofPath_mul_ofPath_of_comp R (Fin nT) _ QT]; rfl
    rw [hsplit, map_mul]
    change IsPinFree (Q := QS) isPinS (∑ l : α, _ * _)
    exact HasPinCount.sum (Q := QS) fun l _ ↦ by
      simpa using HasPinCount.mul (Q := QS) (hpf_arrow e he r l) (ih hp' l c)

lemma shuffleCommProdHom_comm
    (DT : @QuiverDGData R _ nT QT)
    (isPinT : ∀ {i j : Fin nT}, QT.Hom i j → Bool)
    (hf : ∀ i, IsPinFree (Q := QS) isPinS (data.f i))
    (hδ : ∀ j i, IsPinFree (Q := QS) isPinS (data.δ j i))
    (ρ : DT.algebra.Hom (TwistEnd.dga data))
    (hpf_idem : ∀ (v : Fin nT) (r c : α),
      IsPinFree (Q := QS) isPinS
        (TwistEnd.val data (ρ.toAlgebraHom (@vertexIdempotent R (Fin nT) _ QT v)) r c))
    (hpf_arrow : ∀ {u v : Fin nT} (e : QT.Hom u v), isPinT e = false → ∀ (r c : α),
      IsPinFree (Q := QS) isPinS
        (TwistEnd.val data (ρ.toAlgebraHom (@ofArrow R (Fin nT) _ QT _ _ e)) r c))
    (p q : @TauCeti.Quiver.TotalPath (Fin nT) QT)
    (hpq : pinCount (Q := QT) isPinT p.2.2 = 0 ∨ pinCount (Q := QT) isPinT q.2.2 = 0) :
    (shuffleCommProdRightHom DS isPinS hpfS data hf hδ ρ).toAlgebraHom
        (@ofPath R (Fin nT) _ QT q) *
      (shuffleCommProdLeftHom DS isPinS hpfS data hf hδ ρ).toAlgebraHom
        (@ofPath R (Fin nT) _ QT p) =
    ((@Quiver.Path.addWeight (Fin nT) QT ℤ _ DT.degree p.1 p.2.1 p.2.2 *
        @Quiver.Path.addWeight (Fin nT) QT ℤ _ DT.degree q.1 q.2.1 q.2.2).negOnePow : ℤ) •
      ((shuffleCommProdLeftHom DS isPinS hpfS data hf hδ ρ).toAlgebraHom
          (@ofPath R (Fin nT) _ QT p) *
        (shuffleCommProdRightHom DS isPinS hpfS data hf hδ ρ).toAlgebraHom
          (@ofPath R (Fin nT) _ QT q)) :=
  TwistEnd.commProdLeft_comm_right _ _ _ _ _ _ _ _ _
    (@ofPath_mem_gradeBy R _ (Fin nT) QT ℤ _ DT.degree p)
    (@ofPath_mem_gradeBy R _ (Fin nT) QT ℤ _ DT.degree q)
    fun j₁ i₁ j₂ i₂ ↦
      @shuffleInclL_comm_R R _ nS QS DS isPinS hpfS _ _ _ _
        (ρ.map_grading _ _ (@ofPath_mem_gradeBy R _ (Fin nT) QT ℤ _ DT.degree p) j₁ i₁)
        (ρ.map_grading _ _ (@ofPath_mem_gradeBy R _ (Fin nT) QT ℤ _ DT.degree q) j₂ i₂)
        (hpq.imp
          (fun hp ↦ shuffleCommProd_ofPath_isPinFree DS isPinS data DT isPinT ρ hpf_idem hpf_arrow p.2.2 hp j₁ i₁)
          (fun hq ↦ shuffleCommProd_ofPath_isPinFree DS isPinS data DT isPinT ρ hpf_idem hpf_arrow q.2.2 hq j₂ i₂))

/-- Two-coordinate DG algebra homomorphism `shuffleDGA DT → TwistEnd.dga (shuffleCommProdData ...)`
induced via `shuffleLiftPair`. -/
def shuffleCommProdHom
    (DT : @QuiverDGData R _ nT QT)
    (isPinT : ∀ {i j : Fin nT}, QT.Hom i j → Bool)
    (hpfT : ∀ {i j : Fin nT} (e : QT.Hom i j), IsPinFree (Q := QT) isPinT (DT.boundary e))
    (hf : ∀ i, IsPinFree (Q := QS) isPinS (data.f i))
    (hδ : ∀ j i, IsPinFree (Q := QS) isPinS (data.δ j i))
    (ρ : DT.algebra.Hom (TwistEnd.dga data))
    (hpf_idem : ∀ (v : Fin nT) (r c : α),
      IsPinFree (Q := QS) isPinS
        (TwistEnd.val data (ρ.toAlgebraHom (@vertexIdempotent R (Fin nT) _ QT v)) r c))
    (hpf_arrow : ∀ {u v : Fin nT} (e : QT.Hom u v), isPinT e = false → ∀ (r c : α),
      IsPinFree (Q := QS) isPinS
        (TwistEnd.val data (ρ.toAlgebraHom (@ofArrow R (Fin nT) _ QT _ _ e)) r c)) :
    (@shuffleDGA R _ nT QT DT isPinT hpfT).Hom
      (TwistEnd.dga (shuffleCommProdData DS isPinS hpfS data hf hδ)) :=
  @shuffleLiftPair R _ nT QT DT isPinT hpfT _
    (shuffleCommProdLeftHom DS isPinS hpfS data hf hδ ρ)
    (shuffleCommProdRightHom DS isPinS hpfS data hf hδ ρ)
    (shuffleCommProdHom_comm DS isPinS hpfS data DT isPinT hf hδ ρ hpf_idem hpf_arrow)

lemma shuffleCommProdHom_comp_inclL
    (DT : @QuiverDGData R _ nT QT)
    (isPinT : ∀ {i j : Fin nT}, QT.Hom i j → Bool)
    (hpfT : ∀ {i j : Fin nT} (e : QT.Hom i j), IsPinFree (Q := QT) isPinT (DT.boundary e))
    (hf : ∀ i, IsPinFree (Q := QS) isPinS (data.f i))
    (hδ : ∀ j i, IsPinFree (Q := QS) isPinS (data.δ j i))
    (ρ : DT.algebra.Hom (TwistEnd.dga data))
    (hpf_idem hpf_arrow) :
    (shuffleCommProdHom DS isPinS hpfS data DT isPinT hpfT hf hδ ρ hpf_idem hpf_arrow).comp
        (@shuffleInclL R _ nT QT DT isPinT hpfT) =
      shuffleCommProdLeftHom DS isPinS hpfS data hf hδ ρ :=
  @shuffleLiftPair_comp_inclL R _ nT QT DT isPinT hpfT _ _ _ _

lemma shuffleCommProdHom_comp_inclR
    (DT : @QuiverDGData R _ nT QT)
    (isPinT : ∀ {i j : Fin nT}, QT.Hom i j → Bool)
    (hpfT : ∀ {i j : Fin nT} (e : QT.Hom i j), IsPinFree (Q := QT) isPinT (DT.boundary e))
    (hf : ∀ i, IsPinFree (Q := QS) isPinS (data.f i))
    (hδ : ∀ j i, IsPinFree (Q := QS) isPinS (data.δ j i))
    (ρ : DT.algebra.Hom (TwistEnd.dga data))
    (hpf_idem hpf_arrow) :
    (shuffleCommProdHom DS isPinS hpfS data DT isPinT hpfT hf hδ ρ hpf_idem hpf_arrow).comp
        (@shuffleInclR R _ nT QT DT isPinT hpfT) =
      shuffleCommProdRightHom DS isPinS hpfS data hf hδ ρ :=
  @shuffleLiftPair_comp_inclR R _ nT QT DT isPinT hpfT _ _ _ _

end GenericShuffleCommProd

/-! ## Section 2: Specialization to the punctured-square successor -/

section PsSucc

variable (R : Type) [CommRing R]

private lemma p1LocU_p1Forget_isPinFree (x : pathAlgebra R (P1V false)) :
    letI : Quiver.{0} (Fin 8) :=
      @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    IsPinFree (p1DrinUIsPin R)
      ((p1LocUHom R true).toAlgebraHom (p1ForgetAlgHom R x)) := by
  let Qu : Quiver.{0} (Fin 8) :=
    @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  have hpath : ∀ {i j : P1V false} (p : Quiver.Path i j),
      IsPinFree (Q := Qu) (p1DrinUIsPin R)
        ((p1LocUHom R true).toAlgebraHom (p1ForgetAlgHom R (ofPath ⟨i, j, p⟩))) := by
    intro i j p
    induction p with
    | nil =>
      rw [← vertexIdempotent_eq_ofPath, p1ForgetAlgHom_vertexIdempotent]
      change IsPinFree (Q := Qu) (p1DrinUIsPin R)
        (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) _)
      rw [@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)]
      exact HasPinCount.vertexIdempotent (Q := Qu) (p1DrinUIsPin R) _
    | @cons j k p e ih =>
      have hsplit : (ofPath ⟨i, k, p.cons e⟩ : pathAlgebra R (P1V false)) =
          ofArrow (k := R) e * ofPath ⟨i, j, p⟩ := by
        rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
      have he : e.1.isPin = false := e.2.1.resolve_left (by decide)
      rw [hsplit, map_mul, map_mul, p1ForgetAlgHom_ofArrow]
      have ha : IsPinFree (Q := Qu) (p1DrinUIsPin R)
          (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
            (@ofArrow R (Fin 8) _ (p1DiagQuiver true) _ _ (p1ForgetArrow e))) := by
        rw [@drinInclAlg_ofArrow R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)]
        exact HasPinCount.ofArrow_false (Q := Qu) (isPin := p1DrinUIsPin R) (Sum.inl (p1ForgetArrow e)) he
      have hm := HasPinCount.mul (Q := Qu) ha ih
      rwa [zero_add] at hm
  rw [pathAlgebra_eq_sum (Q := p1DiagQuiver false) x, map_sum, map_sum]
  exact HasPinCount.sum (Q := Qu) fun ⟨i, j, p⟩ _ ↦ by
    rw [map_smul, map_smul]; exact HasPinCount.smul (Q := Qu) _ (hpath p)

private lemma p1LocForgetU_isPinFree (x : (p1LocU R false).A) :
    letI : Quiver.{0} (Fin 8) :=
      @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    IsPinFree (p1DrinUIsPin R) ((p1LocForgetU R).toAlgebraHom x) := by
  let QuF : Quiver.{0} (Fin 8) :=
    @drinQuiver R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10) (p1TestsU R false)
  let QuT : Quiver.{0} (Fin 8) :=
    @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  have hpath : ∀ {i j : Fin 8} (p : @Quiver.Path (Fin 8) QuF i j),
      IsPinFree (Q := QuT) (p1DrinUIsPin R)
        ((p1LocForgetU R).toAlgebraHom (@ofPath R (Fin 8) _ QuF ⟨i, j, p⟩)) := by
    intro i j p
    induction p with
    | nil =>
      rw [← @vertexIdempotent_eq_ofPath R (Fin 8) _ QuF i]
      have hid : (p1LocForgetU R).toAlgebraHom
          ((p1LocUHom R false).toAlgebraHom (eP1 (withPin := false) R i)) =
          (p1LocUHom R true).toAlgebraHom (p1ForgetAlgHom R (eP1 (withPin := false) R i)) :=
        p1LocForgetU_apply_incl R _
      rw [← show (p1LocUHom R false).toAlgebraHom (eP1 (withPin := false) R i) =
            @vertexIdempotent R (Fin 8) _ QuF i from
          @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10) (p1TestsU R false) i,
        hid]
      exact p1LocU_p1Forget_isPinFree R _
    | @cons j k p e ih =>
      have hsplit : @ofPath R (Fin 8) _ QuF ⟨i, k, @Quiver.Path.cons (Fin 8) QuF i j k p e⟩ =
          @ofArrow R (Fin 8) _ QuF _ _ e * @ofPath R (Fin 8) _ QuF ⟨i, j, p⟩ := by
        rw [@ofArrow_eq_ofPath R (Fin 8) _ QuF, @ofPath_mul_ofPath_of_comp R (Fin 8) _ QuF]; rfl
      rw [hsplit, map_mul]
      have ha : IsPinFree (Q := QuT) (p1DrinUIsPin R)
          ((p1LocForgetU R).toAlgebraHom (@ofArrow R (Fin 8) _ QuF _ _ e)) := by
        rcases e with α | ⟨idx, a, b, rfl, rfl⟩
        · rw [← @drinInclAlg_ofArrow R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10) (p1TestsU R false)]
          change IsPinFree (Q := QuT) (p1DrinUIsPin R)
            ((p1LocForgetU R).toAlgebraHom ((p1LocUHom R false).toAlgebraHom _))
          rw [p1LocForgetU_apply_incl]
          exact p1LocU_p1Forget_isPinFree R _
        · change IsPinFree (Q := QuT) (p1DrinUIsPin R)
            ((p1LocForgetU R).toAlgebraHom
              (@drinGen R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10) (p1TestsU R false) idx a b))
          rw [p1LocForgetU_apply_gen]
          exact HasPinCount.ofArrow_false (Q := QuT) (isPin := p1DrinUIsPin R)
            (@drinArrow R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) idx _ _) rfl
      simpa using HasPinCount.mul (Q := QuT) ha ih
  rw [pathAlgebra_eq_sum (Q := QuF) x, map_sum]
  exact HasPinCount.sum (Q := QuT) fun ⟨i, j, p⟩ _ ↦ by
    rw [map_smul]; exact HasPinCount.smul (Q := QuT) _ (hpath p)

/-- Every idempotent and differential entry of `p1SuccDataU R true` is pin-free in `p1DrinUData R`. -/
lemma p1SuccDataU_pinFree :
    letI : Quiver.{0} (Fin 8) :=
      @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    (∀ i, IsPinFree (p1DrinUIsPin R) ((p1SuccDataU R true).f i)) ∧
    (∀ j i, IsPinFree (p1DrinUIsPin R) ((p1SuccDataU R true).δ j i)) := by
  refine ⟨fun i ↦ ?_, fun j i ↦ ?_⟩
  · rw [← p1LocForgetU_succF R i]
    exact p1LocForgetU_isPinFree R _
  · rw [← p1LocForgetU_succDelta R j i]
    exact p1LocForgetU_isPinFree R _

lemma p1SuccHom_idem_isPinFree (v : Fin 8) (r c : SuccIdx) :
    letI : Quiver.{0} (Fin 8) :=
      @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    IsPinFree (p1DrinUIsPin R)
      (TwistEnd.val (p1SuccDataU R true)
        ((p1SuccHom R true).toAlgebraHom
          (@vertexIdempotent R (Fin 8) _
            (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) v)) r c) := by
  have hlift : (p1LocForgetV R).toAlgebraHom ((p1LocVHom R false).toAlgebraHom (eP1 (withPin := false) R v)) =
      @vertexIdempotent R (Fin 8) _
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) v := by
    rw [p1LocForgetV_apply_incl]
    change (p1LocVHom R true).toAlgebraHom (p1ForgetAlgHom R (eP1 (withPin := false) R v)) = _
    rw [p1ForgetAlgHom_eP1]
    exact @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) v
  rw [← hlift]
  have hf := congrArg (fun g ↦ TwistEnd.val (p1SuccDataU R true)
      (g.toAlgebraHom ((p1LocVHom R false).toAlgebraHom (eP1 (withPin := false) R v))) r c)
    (p1SuccHom_forget R)
  exact hf ▸ p1LocForgetU_isPinFree R _

lemma p1SuccHom_arrow_isPinFree {u v : Fin 8}
    (e : @Quiver.Hom (Fin 8)
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) u v)
    (he : p1DrinVIsPin R e = false) (r c : SuccIdx) :
    letI : Quiver.{0} (Fin 8) :=
      @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    IsPinFree (p1DrinUIsPin R)
      (TwistEnd.val (p1SuccDataU R true)
        ((p1SuccHom R true).toAlgebraHom
          (@ofArrow R (Fin 8) _
            (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) _ _ e)) r c) := by
  have hlift : ∃ y : (p1LocV R false).A, (p1LocForgetV R).toAlgebraHom y =
      @ofArrow R (Fin 8) _
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) _ _ e := by
    rcases e with α | ⟨k, a, b, rfl, rfl⟩
    · have hα : α.1.isPin = false := he
      let e0 : @Quiver.Hom (Fin 8) (p1DiagQuiver false) u v := ⟨α.1, Or.inr hα, α.2.2.1, α.2.2.2⟩
      refine ⟨(p1LocVHom R false).toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver false) u v e0), ?_⟩
      rw [p1LocForgetV_apply_incl]
      change @drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
        (p1ForgetAlgHom R (@ofArrow R (P1V false) _ (p1DiagQuiver false) (P1V.of false u) (P1V.of false v) e0)) = _
      rw [p1ForgetAlgHom_ofArrow,
        @drinInclAlg_ofArrow R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)]
      rfl
    · let a0 := cast (congrArg Fin (p1TestsV_size R k).symm) a
      let b0 := cast (congrArg Fin (p1TestsV_size R k).symm) b
      refine ⟨@drinGen R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2) (p1TestsV R false) k a0 b0, ?_⟩
      rw [p1LocForgetV_apply_gen]
      have hcc : ∀ {n m : ℕ} (h : n = m) (x : Fin m),
          cast (congrArg Fin h) (cast (congrArg Fin h.symm) x) = x := by
        rintro n _ rfl x; rfl
      have ha : cast (congrArg Fin (p1TestsV_size R k)) a0 = a := hcc (p1TestsV_size R k) a
      have hb : cast (congrArg Fin (p1TestsV_size R k)) b0 = b := hcc (p1TestsV_size R k) b
      rw [ha, hb]; rfl
  obtain ⟨y, hy⟩ := hlift
  rw [← hy]
  have hf := congrArg (fun g ↦ TwistEnd.val (p1SuccDataU R true) (g.toAlgebraHom y) r c)
    (p1SuccHom_forget R)
  exact hf ▸ p1LocForgetU_isPinFree R _

/-- The 29 × 29-generator successor `TwistCol.Data` over `psShuffleU R`. -/
def psSuccDataU : TwistCol.Data (psShuffleU R) (SuccIdx × SuccIdx) :=
  @shuffleCommProdData R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) SuccIdx _ _
    (p1SuccDataU R true) (p1SuccDataU_pinFree R).1 (p1SuccDataU_pinFree R).2

/-- Strict weight function on `psSuccDataU R`. -/
def psSuccWeight (p : SuccIdx × SuccIdx) : ℕ := p.1.wt + p.2.wt

lemma psSuccDataU_weight_lt (j i : SuccIdx × SuccIdx) (h : (psSuccDataU R).δ j i ≠ 0) :
    psSuccWeight j < psSuccWeight i :=
  @shuffleCommProdData_weight R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) SuccIdx _ _
    (p1SuccDataU R true) (p1SuccDataU_pinFree R).1 (p1SuccDataU_pinFree R).2
    SuccIdx.wt (p1SuccDataU_wt R true) j i h

/-- Underlying base vertex in `Fin 64` cutting the idempotent `(psSuccDataU R).f p`. -/
abbrev psSuccBase (p : SuccIdx × SuccIdx) : Fin 64 := finProdFinEquiv (p.1.base, p.2.base)

/-- Target vertex in `Fin 64` assigned to `p : SuccIdx × SuccIdx` by the successor vertex map. -/
abbrev psSuccVert (p : SuccIdx × SuccIdx) : Fin 64 := finProdFinEquiv (p.1.vert, p.2.vert)

lemma psSuccDataU_f (p : SuccIdx × SuccIdx) :
    (psSuccDataU R).f p = (psShuffleUHom R).toAlgebraHom ((puncturedSquareFD R).idem (psSuccBase p)) := by
  change (psShuffleUInclL R).toAlgebraHom
      ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R p.1.base)) *
    (psShuffleUInclR R).toAlgebraHom
      ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R p.2.base)) = _
  rw [show (puncturedSquareFD R).idem (psSuccBase p) = psIdem R (finProdFinEquiv (p.1.base, p.2.base)) from rfl,
    psShuffleUHom_idem]
  change (psShuffleUInclL R).toAlgebraHom
      (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
        (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) p.1.base)) *
    (psShuffleUInclR R).toAlgebraHom
      (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
        (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) p.2.base)) = _
  rw [@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true),
    @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)]
  exact @shuffleInclL_idem_mul_inclR_idem R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) p.1.base p.2.base

/-- Strict successor DG algebra homomorphism `psShuffleV R → TwistEnd.dga (psSuccDataU R)`. -/
def psSuccHom : (psShuffleV R).Hom (TwistEnd.dga (psSuccDataU R)) :=
  @shuffleCommProdHom R _ 8 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) SuccIdx _ _
    (p1SuccDataU R true) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
    (p1SuccDataU_pinFree R).1 (p1SuccDataU_pinFree R).2
    (p1SuccHom R true) (p1SuccHom_idem_isPinFree R) (p1SuccHom_arrow_isPinFree R)

/-- Strict successor DG `(psShuffleV R, psShuffleU R)`-bimodule (Lemma 4.3). -/
def psSuccBim : DifferentialGraded.Bimodule (psShuffleV R) (psShuffleU R) :=
  TwistEnd.bimodule (psSuccDataU R) (psSuccHom R)

lemma psSuccHom_comp_inclL :
    (psSuccHom R).comp (psShuffleVInclL R) =
      @shuffleCommProdLeftHom R _ 8
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
        (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) SuccIdx _ _
        (p1SuccDataU R true) (p1LocV R true)
        (p1SuccDataU_pinFree R).1 (p1SuccDataU_pinFree R).2 (p1SuccHom R true) :=
  @shuffleCommProdHom_comp_inclL R _ 8 8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

lemma psSuccHom_comp_inclR :
    (psSuccHom R).comp (psShuffleVInclR R) =
      @shuffleCommProdRightHom R _ 8
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
        (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) SuccIdx _ _
        (p1SuccDataU R true) (p1LocV R true)
        (p1SuccDataU_pinFree R).1 (p1SuccDataU_pinFree R).2 (p1SuccHom R true) :=
  @shuffleCommProdHom_comp_inclR R _ 8 8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ## Section 3: Evaluation formulas on vertices, tensors, generators, and `psOmega` -/

private lemma psSuccHom_val_inclL_mul_inclR
    {m n : ℤ} {a b : (p1LocV R true).A}
    (ha : a ∈ (p1LocV R true).grading m) (hb : b ∈ (p1LocV R true).grading n)
    (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R)
        ((psSuccHom R).toAlgebraHom
          ((psShuffleVInclL R).toAlgebraHom a * (psShuffleVInclR R).toAlgebraHom b)) j i =
      ((j.2.deg * (m + i.1.deg - j.1.deg) + i.1.deg * n).negOnePow : ℤ) •
        ((psShuffleUInclL R).toAlgebraHom (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom a) j.1 i.1) *
          (psShuffleUInclR R).toAlgebraHom (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom b) j.2 i.2)) := by
  rw [map_mul,
    show (psSuccHom R).toAlgebraHom ((psShuffleVInclL R).toAlgebraHom a) = _ from
      congrArg (fun g ↦ g.toAlgebraHom a) (psSuccHom_comp_inclL R),
    show (psSuccHom R).toAlgebraHom ((psShuffleVInclR R).toAlgebraHom b) = _ from
      congrArg (fun g ↦ g.toAlgebraHom b) (psSuccHom_comp_inclR R)]
  exact @shuffleCommProdLeft_mul_right_val R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) SuccIdx _ _
    (p1SuccDataU R true) (p1LocV R true)
    (p1SuccDataU_pinFree R).1 (p1SuccDataU_pinFree R).2 (p1SuccHom R true)
    m n a b ha hb j i

private lemma psSuccHom_val_inclL
    {m : ℤ} {a : (p1LocV R true).A} (ha : a ∈ (p1LocV R true).grading m)
    (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R) ((psSuccHom R).toAlgebraHom ((psShuffleVInclL R).toAlgebraHom a)) j i =
      if j.2 = i.2 then
        ((i.2.deg * (m + i.1.deg - j.1.deg)).negOnePow : ℤ) •
          ((psShuffleUInclL R).toAlgebraHom
              (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom a) j.1 i.1) *
            (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f i.2))
      else 0 := by
  rw [show (psSuccHom R).toAlgebraHom ((psShuffleVInclL R).toAlgebraHom a) = _ from
      congrArg (fun g ↦ g.toAlgebraHom a) (psSuccHom_comp_inclL R)]
  have hL := TwistEnd.commProdLeftHom_apply_homog
    (TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true))
    (TwistCol.push (psShuffleUInclR R) (p1SuccDataU R true))
    (@shuffleCommProd_commute R _ 8
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
      (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) SuccIdx _ _
      (p1SuccDataU R true) (p1SuccDataU_pinFree R).1 (p1SuccDataU_pinFree R).2)
    ((TwistEnd.pushHom (psShuffleUInclL R) (p1SuccDataU R true)).comp (p1SuccHom R true))
    (@shuffleCommProdLeft_hcf R _ 8
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
      (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) SuccIdx _ _
      (p1SuccDataU R true) (p1LocV R true) (p1SuccDataU_pinFree R).1 (p1SuccHom R true))
    (@shuffleCommProdLeft_hcd R _ 8
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
      (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) SuccIdx _ _
      (p1SuccDataU R true) (p1LocV R true) (p1SuccDataU_pinFree R).2 (p1SuccHom R true)) ha
  exact congrArg (fun M ↦ TwistEnd.val (psSuccDataU R) M j i) hL

private lemma psSuccHom_val_inclR
    {n : ℤ} {b : (p1LocV R true).A} (hb : b ∈ (p1LocV R true).grading n)
    (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R) ((psSuccHom R).toAlgebraHom ((psShuffleVInclR R).toAlgebraHom b)) j i =
      if j.1 = i.1 then
        ((i.1.deg * n).negOnePow : ℤ) •
          ((psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f i.1) *
            (psShuffleUInclR R).toAlgebraHom
              (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom b) j.2 i.2))
      else 0 := by
  rw [show (psSuccHom R).toAlgebraHom ((psShuffleVInclR R).toAlgebraHom b) = _ from
      congrArg (fun g ↦ g.toAlgebraHom b) (psSuccHom_comp_inclR R)]
  have hR := TwistEnd.commProdRightHom_apply_homog
    (TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true))
    (TwistCol.push (psShuffleUInclR R) (p1SuccDataU R true))
    (@shuffleCommProd_commute R _ 8
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
      (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) SuccIdx _ _
      (p1SuccDataU R true) (p1SuccDataU_pinFree R).1 (p1SuccDataU_pinFree R).2)
    ((TwistEnd.pushHom (psShuffleUInclR R) (p1SuccDataU R true)).comp (p1SuccHom R true))
    (@shuffleCommProdRight_hcf R _ 8
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
      (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) SuccIdx _ _
      (p1SuccDataU R true) (p1LocV R true) (p1SuccDataU_pinFree R).1 (p1SuccHom R true))
    (@shuffleCommProdRight_hcd R _ 8
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
      (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) SuccIdx _ _
      (p1SuccDataU R true) (p1LocV R true) (p1SuccDataU_pinFree R).2 (p1SuccHom R true)) hb
  exact congrArg (fun M ↦ TwistEnd.val (psSuccDataU R) M j i) hR

lemma psSuccHom_comp_psIncl1_tmul
    {m n : ℤ} {a : (p1PinFD R).toDGA.A} {b : (p1DiagFD R).toDGA.A}
    (ha : a ∈ (p1PinFD R).toDGA.grading m) (hb : b ∈ (p1DiagFD R).toDGA.grading n)
    (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom
          ((psIncl1 R).toAlgebraHom
            (a ᵍ⊗ₜ[R] b : (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading))) j i =
      ((j.2.deg * (m + i.1.deg - j.1.deg) + i.1.deg * n).negOnePow : ℤ) •
        ((psShuffleUInclL R).toAlgebraHom
            (TwistEnd.val (p1SuccDataU R true)
              ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom a)) j.1 i.1) *
          (psShuffleUInclR R).toAlgebraHom
            (TwistEnd.val (p1SuccDataU R true)
              ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom ((p1ForgetHom R).toAlgebraHom b)))
              j.2 i.2)) := by
  change TwistEnd.val (psSuccDataU R) ((psSuccHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom _)) j i = _
  rw [psShuffleVHom_incl1_tmul]
  exact psSuccHom_val_inclL_mul_inclR R
    ((p1LocVHom R true).map_grading m a ha)
    ((p1LocVHom R true).map_grading n _ ((p1ForgetHom R).map_grading n b hb)) j i

lemma psSuccHom_comp_psIncl2_tmul
    {m n : ℤ} {a : (p1DiagFD R).toDGA.A} {b : (p1PinFD R).toDGA.A}
    (ha : a ∈ (p1DiagFD R).toDGA.grading m) (hb : b ∈ (p1PinFD R).toDGA.grading n)
    (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom
          ((psIncl2 R).toAlgebraHom
            (a ᵍ⊗ₜ[R] b : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading))) j i =
      ((j.2.deg * (m + i.1.deg - j.1.deg) + i.1.deg * n).negOnePow : ℤ) •
        ((psShuffleUInclL R).toAlgebraHom
            (TwistEnd.val (p1SuccDataU R true)
              ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom ((p1ForgetHom R).toAlgebraHom a)))
              j.1 i.1) *
          (psShuffleUInclR R).toAlgebraHom
            (TwistEnd.val (p1SuccDataU R true)
              ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom b)) j.2 i.2)) := by
  change TwistEnd.val (psSuccDataU R) ((psSuccHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom _)) j i = _
  rw [psShuffleVHom_incl2_tmul]
  exact psSuccHom_val_inclL_mul_inclR R
    ((p1LocVHom R true).map_grading m _ ((p1ForgetHom R).map_grading m a ha))
    ((p1LocVHom R true).map_grading n b hb) j i

lemma psSuccHom_comp_psInclD_tmul
    {m n : ℤ} {a b : (p1DiagFD R).toDGA.A}
    (ha : a ∈ (p1DiagFD R).toDGA.grading m) (hb : b ∈ (p1DiagFD R).toDGA.grading n)
    (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom
          ((psInclD R).toAlgebraHom
            (a ᵍ⊗ₜ[R] b : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading))) j i =
      ((j.2.deg * (m + i.1.deg - j.1.deg) + i.1.deg * n).negOnePow : ℤ) •
        ((psShuffleUInclL R).toAlgebraHom
            (TwistEnd.val (p1SuccDataU R true)
              ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom ((p1ForgetHom R).toAlgebraHom a)))
              j.1 i.1) *
          (psShuffleUInclR R).toAlgebraHom
            (TwistEnd.val (p1SuccDataU R true)
              ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom ((p1ForgetHom R).toAlgebraHom b)))
              j.2 i.2)) := by
  rw [← psIncl1_comp_inclD R]
  change TwistEnd.val (psSuccDataU R)
      (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom
        ((psIncl1 R).toAlgebraHom ((tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom).toAlgebraHom _))) j i = _
  rw [tensorHomPair_tmul]
  exact psSuccHom_comp_psIncl1_tmul R ((p1ForgetHom R).map_grading m a ha) hb j i

private lemma p1SuccHom_val_eP1 (v : Fin 8) (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R true)
        ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom (eP1 (withPin := true) R v))) j i =
      if j = i ∧ j.vert = v then (p1SuccDataU R true).f j else 0 :=
  p1SuccHom_idem R true v j i

lemma psSuccHom_idem (k : Fin 64) (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom ((puncturedSquareFD R).idem k)) j i =
      if j = i ∧ psSuccVert j = k then (psSuccDataU R).f j else 0 := by
  let p : Fin 8 × Fin 8 := finProdFinEquiv.symm k
  have hk : k = finProdFinEquiv (p.1, p.2) :=
    (Equiv.apply_symm_apply (finProdFinEquiv : Fin 8 × Fin 8 ≃ Fin 64) k).symm
  rw [hk, ← psInclD_idem]
  have h0 : ∀ v : Fin 8, (p1DiagFD R).idem (v : Fin (p1DiagFD R).numVertices) ∈ (p1DiagFD R).toDGA.grading 0 :=
    fun v ↦ eP1_mem (withPin := false) R v
  rw [psSuccHom_comp_psInclD_tmul R (h0 p.1) (h0 p.2) j i]
  have hfg : ∀ v : Fin 8, (p1ForgetHom R).toAlgebraHom ((p1DiagFD R).idem (v : Fin (p1DiagFD R).numVertices)) =
      eP1 (withPin := true) R v := fun v ↦ p1ForgetAlgHom_eP1 R v
  rw [hfg p.1, hfg p.2, p1SuccHom_val_eP1, p1SuccHom_val_eP1]
  by_cases h1 : j.1 = i.1 ∧ j.1.vert = p.1
  · by_cases h2 : j.2 = i.2 ∧ j.2.vert = p.2
    · have hji : j = i := Prod.ext h1.1 h2.1
      have hv : psSuccVert j = finProdFinEquiv (p.1, p.2) := by
        simp [psSuccVert, h1.2, h2.2]
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨hji, hv⟩,
        show 0 + i.1.deg - j.1.deg = 0 by rw [h1.1]; omega]
      simp only [mul_zero, add_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
      rfl
    · have hne : ¬ (j = i ∧ psSuccVert j = finProdFinEquiv (p.1, p.2)) := fun h ↦ by
        apply h2
        refine ⟨congrArg Prod.snd h.1, ?_⟩
        exact congrArg Prod.snd (finProdFinEquiv.injective h.2)
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hne, map_zero]
      exact (congrArg _ (mul_zero _)).trans (smul_zero _)
  · have hne : ¬ (j = i ∧ psSuccVert j = finProdFinEquiv (p.1, p.2)) := fun h ↦ by
      apply h1
      refine ⟨congrArg Prod.fst h.1, ?_⟩
      exact congrArg Prod.fst (finProdFinEquiv.injective h.2)
    rw [ite_eq_right h1, ite_eq_right hne, map_zero, zero_mul, smul_zero]

private lemma psSuccHom_val_left_gen0
    {x : (p1PinFD R).toDGA.A} (hx_mem : x ∈ (p1PinFD R).toDGA.grading 0)
    (hx_spec : HasSpec (withPin := true) R (P1V.of true 4) (P1V.of true 5) 0 x)
    (hx_img : (p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom x) =
      sToUMat R true (sSingle R .e .h x))
    (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom
          ((psIncl1 R).toAlgebraHom
            (x ᵍ⊗ₜ[R] (1 : (p1DiagFD R).toDGA.A) :
              (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading))) j i =
      if j.1 = .e ∧ i.1 = .h ∧ j.2 = i.2 then
        (psShuffleUInclL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom x) *
          (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f i.2)
      else 0 := by
  change TwistEnd.val (psSuccDataU R) ((psSuccHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom _)) j i = _
  rw [psShuffleVHom_incl1_tmul, map_one, map_one, map_one, mul_one,
    psSuccHom_val_inclL R ((p1LocVHom R true).map_grading 0 x hx_mem), hx_img]
  change (if j.2 = i.2 then _ • ((psShuffleUInclL R).toAlgebraHom
      ((p1LocUHom R true).toAlgebraHom (sVal R (sSingle R .e .h x) j.1 i.1)) * _) else 0) = _
  rw [val_sSingle_spec R hx_spec]
  by_cases h1 : j.1 = .e ∧ i.1 = .h
  · by_cases h2 : j.2 = i.2
    · rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2, h2⟩, h1.1, h1.2]
      simp [SuccIdx.deg]
    · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2.2)]
  · by_cases h2 : j.2 = i.2
    · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_right (fun h ↦ h1 ⟨h.1, h.2.1⟩),
        map_zero, map_zero, zero_mul, smul_zero]
    · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2.2)]

private lemma psSuccHom_val_right_gen0
    {x : (p1PinFD R).toDGA.A} (hx_mem : x ∈ (p1PinFD R).toDGA.grading 0)
    (hx_spec : HasSpec (withPin := true) R (P1V.of true 4) (P1V.of true 5) 0 x)
    (hx_img : (p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom x) =
      sToUMat R true (sSingle R .e .h x))
    (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom
          ((psIncl2 R).toAlgebraHom
            ((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R] x :
              (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading))) j i =
      if j.1 = i.1 ∧ j.2 = .e ∧ i.2 = .h then
        (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f i.1) *
          (psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom x)
      else 0 := by
  change TwistEnd.val (psSuccDataU R) ((psSuccHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom _)) j i = _
  rw [psShuffleVHom_incl2_tmul, map_one, map_one, map_one, one_mul,
    psSuccHom_val_inclR R ((p1LocVHom R true).map_grading 0 x hx_mem), hx_img]
  change (if j.1 = i.1 then _ • (_ * (psShuffleUInclR R).toAlgebraHom
      ((p1LocUHom R true).toAlgebraHom (sVal R (sSingle R .e .h x) j.2 i.2))) else 0) = _
  rw [val_sSingle_spec R hx_spec]
  by_cases h1 : j.1 = i.1
  · by_cases h2 : j.2 = .e ∧ i.2 = .h
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
      simp
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2), map_zero, map_zero]
      exact (congrArg _ (mul_zero _)).trans (smul_zero _)
  · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 h.1)]

lemma psSuccHom_t1 (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom
          ((psIncl1 R).toAlgebraHom
            (at_ R ᵍ⊗ₜ[R] (1 : (p1DiagFD R).toDGA.A) :
              (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading))) j i =
      if j.1 = .e ∧ i.1 = .h ∧ j.2 = i.2 then
        (psShuffleUInclL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (at_ R)) *
          (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f i.2)
      else 0 :=
  psSuccHom_val_left_gen0 R (c0_t R).spec.deg (c0_t R).spec (p1SuccHom_t R true) j i

lemma psSuccHom_t2 (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom
          ((psIncl2 R).toAlgebraHom
            ((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R] at_ R :
              (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading))) j i =
      if j.1 = i.1 ∧ j.2 = .e ∧ i.2 = .h then
        (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f i.1) *
          (psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (at_ R))
      else 0 :=
  psSuccHom_val_right_gen0 R (c0_t R).spec.deg (c0_t R).spec (p1SuccHom_t R true) j i

lemma psSuccHom_g1 (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom
          ((psIncl1 R).toAlgebraHom
            (ag R ᵍ⊗ₜ[R] (1 : (p1DiagFD R).toDGA.A) :
              (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading))) j i =
      if j.1 = .e ∧ i.1 = .h ∧ j.2 = i.2 then
        (psShuffleUInclL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (ag R)) *
          (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f i.2)
      else 0 :=
  psSuccHom_val_left_gen0 R (c0_g R).spec.deg (c0_g R).spec (p1SuccHom_g R true) j i

lemma psSuccHom_g2 (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom
          ((psIncl2 R).toAlgebraHom
            ((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R] ag R :
              (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading))) j i =
      if j.1 = i.1 ∧ j.2 = .e ∧ i.2 = .h then
        (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f i.1) *
          (psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (ag R))
      else 0 :=
  psSuccHom_val_right_gen0 R (c0_g R).spec.deg (c0_g R).spec (p1SuccHom_g R true) j i

lemma psSuccHom_eta1 (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom (psEta1 R)) j i =
      if j.1 = .e ∧ i.1 = .h ∧ j.2 = i.2 then
        (i.2.deg.negOnePow : ℤ) •
          ((psShuffleUInclL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (aEta R)) *
            (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f i.2))
      else 0 := by
  rw [← psIncl1_eta R]
  change TwistEnd.val (psSuccDataU R) ((psSuccHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom _)) j i = _
  rw [psShuffleVHom_incl1_tmul, map_one, map_one, map_one, mul_one,
    psSuccHom_val_inclL R ((p1LocVHom R true).map_grading (-1) _ (p1Eta_mem_grading R)),
    show p1Eta R = aEta R from rfl, p1SuccHom_eta R]
  change (if j.2 = i.2 then _ • ((psShuffleUInclL R).toAlgebraHom
      ((p1LocUHom R true).toAlgebraHom (sVal R (sSingle R .e .h (aEta R)) j.1 i.1)) * _) else 0) = _
  rw [val_sSingle_spec R (hs_aEta R)]
  by_cases h1 : j.1 = .e ∧ i.1 = .h
  · by_cases h2 : j.2 = i.2
    · rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2, h2⟩, h1.1, h1.2]
      simp [SuccIdx.deg]
    · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2.2)]
  · by_cases h2 : j.2 = i.2
    · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_right (fun h ↦ h1 ⟨h.1, h.2.1⟩),
        map_zero, map_zero, zero_mul, smul_zero]
    · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2.2)]

lemma psSuccHom_eta2 (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom (psEta2 R)) j i =
      if j.1 = i.1 ∧ j.2 = .e ∧ i.2 = .h then
        (i.1.deg.negOnePow : ℤ) •
          ((psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f i.1) *
            (psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (aEta R)))
      else 0 := by
  rw [← psIncl2_eta R]
  change TwistEnd.val (psSuccDataU R) ((psSuccHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom _)) j i = _
  rw [psShuffleVHom_incl2_tmul, map_one, map_one, map_one, one_mul,
    psSuccHom_val_inclR R ((p1LocVHom R true).map_grading (-1) _ (p1Eta_mem_grading R)),
    show p1Eta R = aEta R from rfl, p1SuccHom_eta R]
  change (if j.1 = i.1 then _ • (_ * (psShuffleUInclR R).toAlgebraHom
      ((p1LocUHom R true).toAlgebraHom (sVal R (sSingle R .e .h (aEta R)) j.2 i.2))) else 0) = _
  rw [val_sSingle_spec R (hs_aEta R)]
  by_cases h1 : j.1 = i.1
  · by_cases h2 : j.2 = .e ∧ i.2 = .h
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
      simp
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2), map_zero, map_zero]
      exact (congrArg _ (mul_zero _)).trans (smul_zero _)
  · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 h.1)]

/-- `psSuccHom ∘ psShuffleVHom` sends `psOmega R` strictly to the single entry
`(psShuffleUHom R) (psOmega R)` at `((.e, .e), (.h, .h))`. -/
lemma psSuccHom_psOmega (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom (psOmega R)) j i =
      if j = (.e, .e) ∧ i = (.h, .h) then
        (psShuffleUHom R).toAlgebraHom (psOmega R)
      else 0 := by
  have heta1U : (psShuffleUHom R).toAlgebraHom (psEta1 R) =
      (psShuffleUInclL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (aEta R)) := by
    rw [← psIncl1_eta R, psShuffleUHom_incl1_tmul, map_one, map_one, map_one, mul_one]; rfl
  have heta2U : (psShuffleUHom R).toAlgebraHom (psEta2 R) =
      (psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (aEta R)) := by
    rw [← psIncl2_eta R, psShuffleUHom_incl2_tmul, map_one, map_one, map_one, one_mul]; rfl
  have hf_eta_L : ∀ x : SuccIdx,
      (psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (aEta R)) *
        (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f x) =
      (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f x) *
        (psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (aEta R)) := fun x ↦ by
    have h := @shuffleInclL_comm_R R _ 8
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
      (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) 0 (-1)
      ((p1SuccDataU R true).f x) ((p1LocUHom R true).toAlgebraHom (aEta R))
      ((p1SuccDataU R true).f_mem x) ((p1LocUHom R true).map_grading (-1) _ (hs_aEta R).deg)
      (Or.inl ((p1SuccDataU_pinFree R).1 x))
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h
  have hf_eta_R : ∀ x : SuccIdx,
      (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f x) *
        (psShuffleUInclL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (aEta R)) =
      (psShuffleUInclL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (aEta R)) *
        (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f x) := fun x ↦ by
    have h := @shuffleInclL_comm_R R _ 8
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
      (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (-1) 0
      ((p1LocUHom R true).toAlgebraHom (aEta R)) ((p1SuccDataU R true).f x)
      ((p1LocUHom R true).map_grading (-1) _ (hs_aEta R).deg) ((p1SuccDataU R true).f_mem x)
      (Or.inr ((p1SuccDataU_pinFree R).1 x))
    rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h
  have he_eta : (p1SuccDataU R true).f .e * (p1LocUHom R true).toAlgebraHom (aEta R) =
      (p1LocUHom R true).toAlgebraHom (aEta R) := by
    change (p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R 4) * _ = _
    rw [← map_mul, (hs_aEta R).left]
  have heta_h : (p1LocUHom R true).toAlgebraHom (aEta R) * (p1SuccDataU R true).f .h =
      (p1LocUHom R true).toAlgebraHom (aEta R) := by
    change _ * (p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R 5) = _
    rw [← map_mul, (hs_aEta R).right]
  have hvm : ∀ (M N : TwistEnd.Mat (psSuccDataU R)),
      TwistEnd.val (psSuccDataU R) (M * N) j i =
        ∑ l, TwistEnd.val (psSuccDataU R) M j l * TwistEnd.val (psSuccDataU R) N l i :=
    fun _ _ ↦ rfl
  have h21 : TwistEnd.val (psSuccDataU R)
      (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom (psEta2 R * psEta1 R)) j i =
      if j = (.e, .e) ∧ i = (.h, .h) then
        (psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (aEta R)) *
          (psShuffleUInclL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (aEta R))
      else 0 := by
    rw [map_mul, hvm]
    refine (Finset.sum_congr rfl fun l _ ↦
      congrArg₂ (· * ·) (psSuccHom_eta2 R j l) (psSuccHom_eta1 R l i)).trans ?_
    by_cases hji : j = (.e, .e) ∧ i = (.h, .h)
    · rw [ite_eq_left hji, hji.1, hji.2, Finset.sum_eq_single (.e, .h)
        (fun l _ hl ↦ by
          by_cases h1 : SuccIdx.e = l.1
          · by_cases h2 : l.2 = SuccIdx.h
            · exact (hl (Prod.ext h1.symm h2)).elim
            · simp [h2]
          · simp [h1]) (by simp)]
      simp only [and_self, ↓reduceIte, SuccIdx.deg, Int.negOnePow_zero, Units.val_one, one_zsmul]
      rw [← hf_eta_L .e, mul_assoc, ← mul_assoc ((psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f .e)),
        ← map_mul, he_eta, ← hf_eta_R .h, ← mul_assoc, ← map_mul, heta_h]
    · rw [ite_eq_right hji]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs with h1 h2
      · exact (hji ⟨Prod.ext (h1.1.trans h2.1) h1.2.1, Prod.ext h2.2.1 (h2.2.2.symm.trans h1.2.2)⟩).elim
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
  have h12 : TwistEnd.val (psSuccDataU R)
      (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom (psEta1 R * psEta2 R)) j i =
      if j = (.e, .e) ∧ i = (.h, .h) then
        (psShuffleUInclL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (aEta R)) *
          (psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (aEta R))
      else 0 := by
    rw [map_mul, hvm]
    refine (Finset.sum_congr rfl fun l _ ↦
      congrArg₂ (· * ·) (psSuccHom_eta1 R j l) (psSuccHom_eta2 R l i)).trans ?_
    by_cases hji : j = (.e, .e) ∧ i = (.h, .h)
    · rw [ite_eq_left hji, hji.1, hji.2, Finset.sum_eq_single (.h, .e)
        (fun l _ hl ↦ by
          by_cases h1 : l.1 = SuccIdx.h
          · by_cases h2 : SuccIdx.e = l.2
            · exact (hl (Prod.ext h1 h2.symm)).elim
            · simp [h2]
          · simp [h1]) (by simp)]
      simp only [and_self, ↓reduceIte, SuccIdx.deg, Int.negOnePow_zero, Units.val_one, one_zsmul]
      have hff : (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .e) *
          (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f .h) =
        (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f .h) *
          (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .e) :=
        (@shuffleCommProd_commute R _ 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
          (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) SuccIdx _ _
          (p1SuccDataU R true) (p1SuccDataU_pinFree R).1 (p1SuccDataU_pinFree R).2).ff .h .e
      rw [mul_assoc, ← mul_assoc ((psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .e)),
        hff, mul_assoc ((psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f .h)),
        ← map_mul, he_eta, ← mul_assoc, ← map_mul, heta_h]
    · rw [ite_eq_right hji]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs with h1 h2
      · exact (hji ⟨Prod.ext h1.1 (h1.2.2.trans h2.2.1), Prod.ext (h2.1.symm.trans h1.2.1) h2.2.2⟩).elim
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
  have hva : ∀ (M N : TwistEnd.Mat (psSuccDataU R)),
      TwistEnd.val (psSuccDataU R) (M + N) j i =
        TwistEnd.val (psSuccDataU R) M j i + TwistEnd.val (psSuccDataU R) N j i :=
    fun _ _ ↦ rfl
  unfold psOmega
  rw [map_add, hva, h21, h12, map_add, map_mul, map_mul, heta1U, heta2U]
  split_ifs <;> simp

private lemma succIdx_vert_eq_four (x : SuccIdx) : x.vert = 4 ↔ x = .e := by
  cases x <;> simp [SuccIdx.vert]

private lemma succIdx_vert_eq_five (x : SuccIdx) : x.vert = 5 ↔ x = .h := by
  cases x <;> simp [SuccIdx.vert]

private lemma psSuccHom_val_incl1_deg0_single
    (a : (p1PinFD R).toDGA.A) {b : (p1DiagFD R).toDGA.A}
    (hb : b ∈ (p1DiagFD R).toDGA.grading 0)
    (r₂ c₂ : SuccIdx) (hr₂ : r₂.deg = 0)
    (y : (p1LocU R true).A)
    (hb_val : ∀ j₂ i₂ : SuccIdx,
      TwistEnd.val (p1SuccDataU R true)
        ((p1SuccHom R true).toAlgebraHom
          ((p1LocVHom R true).toAlgebraHom ((p1ForgetHom R).toAlgebraHom b))) j₂ i₂ =
        if j₂ = r₂ ∧ i₂ = c₂ then y else 0)
    (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom
          ((psIncl1 R).toAlgebraHom
            (a ᵍ⊗ₜ[R] b : (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading))) j i =
      if j.2 = r₂ ∧ i.2 = c₂ then
        (psShuffleUInclL R).toAlgebraHom
            (TwistEnd.val (p1SuccDataU R true)
              ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom a)) j.1 i.1) *
          (psShuffleUInclR R).toAlgebraHom y
      else 0 := by
  induction a using DirectSum.Decomposition.inductionOn (p1PinFD R).toDGA.grading with
  | zero =>
    rw [show ((0 : (p1PinFD R).toDGA.A) ᵍ⊗ₜ[R] b :
          (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) = 0 from
        TensorProduct.zero_tmul _ _, map_zero, map_zero,
      show TwistEnd.val (psSuccDataU R) 0 j i = 0 from rfl]
    split_ifs
    · rw [map_zero, map_zero, show TwistEnd.val (p1SuccDataU R true) 0 j.1 i.1 = 0 from rfl,
        map_zero, zero_mul]
    · rfl
  | add x z hx hz =>
    have hadd : ((x + z) ᵍ⊗ₜ[R] b : (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) =
        (x ᵍ⊗ₜ[R] b : (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) +
        (z ᵍ⊗ₜ[R] b : (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) :=
      TensorProduct.add_tmul x z b
    rw [hadd, map_add, map_add, TwistEnd.val_add, hx, hz]
    split_ifs
    · rw [map_add, map_add, TwistEnd.val_add, map_add, add_mul]
    · exact add_zero _
  | @homogeneous m a =>
    rw [psSuccHom_comp_psIncl1_tmul R a.2 hb j i, hb_val j.2 i.2]
    by_cases h2 : j.2 = r₂ ∧ i.2 = c₂
    · rw [ite_eq_left h2, ite_eq_left h2, h2.1, hr₂]
      simp
    · rw [ite_eq_right h2, ite_eq_right h2, map_zero]
      exact (congrArg _ (mul_zero _)).trans (smul_zero _)

/-- Sign-free evaluation of `psSuccHom ∘ psShuffleVHom` on the slice elements
`psIncl1 (a ⊗ e_4)`, `psIncl1 (a ⊗ e_5)`, and `psIncl1 (a ⊗ t)` for arbitrary
`a : (p1PinFD R).toDGA.A`. -/
lemma psSuccHom_e_h_slice (a : (p1PinFD R).toDGA.A) (j i : SuccIdx × SuccIdx) :
    (TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom
          ((psIncl1 R).toAlgebraHom
            (a ᵍ⊗ₜ[R] (p1DiagFD R).idem (4 : Fin 8) :
              (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading))) j i =
      if j.2 = .e ∧ i.2 = .e then
        (psShuffleUInclL R).toAlgebraHom
            (TwistEnd.val (p1SuccDataU R true)
              ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom a)) j.1 i.1) *
          (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .e)
      else 0) ∧
    (TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom
          ((psIncl1 R).toAlgebraHom
            (a ᵍ⊗ₜ[R] (p1DiagFD R).idem (5 : Fin 8) :
              (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading))) j i =
      if j.2 = .h ∧ i.2 = .h then
        (psShuffleUInclL R).toAlgebraHom
            (TwistEnd.val (p1SuccDataU R true)
              ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom a)) j.1 i.1) *
          (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .h)
      else 0) ∧
    (TwistEnd.val (psSuccDataU R)
        (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom
          ((psIncl1 R).toAlgebraHom
            (a ᵍ⊗ₜ[R] (at_ (withPin := false) R : (p1DiagFD R).toDGA.A) :
              (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading))) j i =
      if j.2 = .e ∧ i.2 = .h then
        (psShuffleUInclL R).toAlgebraHom
            (TwistEnd.val (p1SuccDataU R true)
              ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom a)) j.1 i.1) *
          (psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (at_ R))
      else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine psSuccHom_val_incl1_deg0_single R a (eP1_mem (withPin := false) R 4) .e .e rfl
      ((p1SuccDataU R true).f .e) (fun j₂ i₂ ↦ ?_) j i
    change TwistEnd.val (p1SuccDataU R true)
        ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom
          (p1ForgetAlgHom R (eP1 (withPin := false) R 4)))) j₂ i₂ = _
    rw [p1ForgetAlgHom_eP1, p1SuccHom_val_eP1]
    by_cases h : j₂ = i₂ ∧ j₂.vert = 4
    · have hj : j₂ = .e := (succIdx_vert_eq_four j₂).mp h.2
      rw [ite_eq_left h, ite_eq_left ⟨hj, h.1.symm.trans hj⟩, hj]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ⟨h'.1.trans h'.2.symm, by simp [h'.1]⟩)]
  · refine psSuccHom_val_incl1_deg0_single R a (eP1_mem (withPin := false) R 5) .h .h rfl
      ((p1SuccDataU R true).f .h) (fun j₂ i₂ ↦ ?_) j i
    change TwistEnd.val (p1SuccDataU R true)
        ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom
          (p1ForgetAlgHom R (eP1 (withPin := false) R 5)))) j₂ i₂ = _
    rw [p1ForgetAlgHom_eP1, p1SuccHom_val_eP1]
    by_cases h : j₂ = i₂ ∧ j₂.vert = 5
    · have hj : j₂ = .h := (succIdx_vert_eq_five j₂).mp h.2
      rw [ite_eq_left h, ite_eq_left ⟨hj, h.1.symm.trans hj⟩, hj]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ⟨h'.1.trans h'.2.symm, by simp [h'.1]⟩)]
  · refine psSuccHom_val_incl1_deg0_single R a (c0_t (withPin := false) R).spec.deg .e .h rfl
      ((p1LocUHom R true).toAlgebraHom (at_ R)) (fun j₂ i₂ ↦ ?_) j i
    change TwistEnd.val (p1SuccDataU R true)
        ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom
          (p1ForgetAlgHom R (at_ (withPin := false) R)))) j₂ i₂ = _
    rw [show p1ForgetAlgHom R (at_ (withPin := false) R) = at_ (withPin := true) R from
        p1ForgetAlgHom_pA R .t rfl, p1SuccHom_t R true]
    change (p1LocUHom R true).toAlgebraHom (sVal R (sSingle R .e .h (at_ R)) j₂ i₂) = _
    rw [val_sSingle_spec (a := .e) (b := .h) R (c0_t (withPin := true) R).spec]
    split_ifs <;> simp

end PsSucc

end IntegralARC.PuncturedSquare
