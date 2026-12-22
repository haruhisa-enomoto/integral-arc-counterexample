/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredTri1
public import IntegralARC.ProjectiveLine.SuccRel3
public import IntegralARC.ProjectiveLine.KronO2

/-! # Existence of predecessor `ν̃`, `ν̃R`, `rel3̃`, `rel3̃S` (Proposition 3.9, Step 4)

Builds the 12-slot twisted complex `predRel3Cx R D H` over `vAlg R := p1LocV R true` encoding
the equations for `(ν̃ : Fin 3, ν̃R : Fin 4, rel3̃ : Fin 2, rel3̃S : Fin 3)` in `PMat R D`, proves
it is acyclic, and extracts `PredNuRel3Data R D H` via `exists_d_eq_right` applied to the
`(predMR false, predMR true, predM)` cocycle.

## Acyclicity proof architecture
1. Split off the 24-vertex `r0c`/`r1c` subcomplex, congruent to `intMatCol (eV R 4) _ _ _ 1 kronO2E3Mat`
   (`isAcyclic_kronO2E3`).
2. Compare the 72-vertex quotient `predRel3Abq` with the 42-vertex model `predP2Rel3Cx` built on
   `P̃ = P(1)` and `P(2)` via the slot-level chain map `h̃ : P(2) → R̃_{abq}` (`predH1`, `predH0`).
   - `predP2Rel3Cx` splits into its 12-vertex `P₀`-subcomplex (`kron6Mat`) and 30-vertex
     `P₁`-quotient (3 Gaussian eliminations leaving two disjoint copies of `kron6Mat`).
   - The cone of `induceSlotMap` filters by slot `a : Fin 12` into:
     - slots `0..4`: trivial identity cones (`pairMatch`),
     - slots `5..8`: shifted `cone(h̃₁ : P̃₁ → R̃₀_{abq})`, splitting into `P0Zero` and `predS9Data`,
     - slots `9..11`: `cone(h̃₁' : P(2)₁ → R̃₁_{abq})`, splitting into `Q₈` (one Gaussian step
       to `2 × P0Zero`) and `predS8Data`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open DifferentialGradedModule hiding shift cone
open scoped BigOperators

/-! ## Section 1: Generic slot-map cone helper and `kron6Mat` -/

section SlotMapHelper

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}

lemma isAcyclic_of_reindex_p {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {T : Data A ι} (e : ι' ≃ ι)
    (h : IsAcyclic (reindex T e)) : IsAcyclic T :=
  isAcyclic_of_congr (fun _ ↦ by simp [reindex]) (fun _ ↦ by simp [reindex])
    (fun _ _ ↦ by simp [reindex]) (isAcyclic_reindex e.symm h)

lemma isAcyclic_of_shift_p {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data A ι} (c : ℤ) (h : IsAcyclic (shift T c)) : IsAcyclic T :=
  isAcyclic_of_congr (T₁ := shift (shift T c) (-c))
    (fun i ↦ by dsimp [shift]; omega) (fun _ ↦ rfl)
    (fun j i ↦ by
      dsimp [shift]
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, neg_add_cancel, Int.negOnePow_zero,
        Units.val_one, one_zsmul])
    (isAcyclic_shift (-c) h)

lemma isAcyclic_cone_id {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι) :
    IsAcyclic (cone (show MapData T T from
      { φ := fun j i ↦ if j = i then T.f i else 0
        mem := fun j i ↦ by
          split_ifs with h
          · subst h; simpa using T.f_mem j
          · exact Submodule.zero_mem _
        left := fun j i ↦ by split_ifs with h <;> first | (subst h; exact T.f_idem j) | exact mul_zero _
        right := fun j i ↦ by split_ifs with h <;> first | (subst h; exact T.f_idem j) | exact zero_mul _
        chain := fun j l ↦ by
          rw [Finset.sum_eq_single l (fun i _ hi ↦ by rw [ite_eq_right hi, mul_zero]) (by simp),
              Finset.sum_eq_single j (fun i _ hi ↦ by rw [ite_eq_right hi.symm, zero_mul]) (by simp),
              ite_eq_left rfl, ite_eq_left rfl, T.δ_right, T.δ_left]
          split_ifs with h
          · rw [T.f_d, smul_zero, add_zero]
          · rw [map_zero, smul_zero, add_zero] })) := by
  let F : MapData T T :=
    { φ := fun j i ↦ if j = i then T.f i else 0
      mem := fun j i ↦ by split_ifs with h <;> first | (subst h; simpa using T.f_mem j) | exact Submodule.zero_mem _
      left := fun j i ↦ by split_ifs with h <;> first | (subst h; exact T.f_idem j) | exact mul_zero _
      right := fun j i ↦ by split_ifs with h <;> first | (subst h; exact T.f_idem j) | exact zero_mul _
      chain := fun j l ↦ by
        rw [Finset.sum_eq_single l (fun i _ hi ↦ by rw [ite_eq_right hi, mul_zero]) (by simp),
            Finset.sum_eq_single j (fun i _ hi ↦ by rw [ite_eq_right hi.symm, zero_mul]) (by simp),
            ite_eq_left rfl, ite_eq_left rfl, T.δ_right, T.δ_left]
        split_ifs <;> simp [T.f_d] }
  let C := cone F
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let y : (module C).M := (⟨fun
    | .inl _ => 0
    | .inr j => ent C x (.inl j), fun
    | .inl _ => mul_zero _
    | .inr j => f_ent C x (.inl j)⟩ : sub C)
  refine ⟨y, fun
    | .inl _ => Submodule.zero_mem _
    | .inr j => by
      have hm := (mem_grading_iff C).mp hx (.inl j)
      rwa [show m - C.deg (.inr j) = m + 1 - C.deg (.inl j) by
        change m - (T.deg j - 1) = m + 1 - T.deg j; omega],
    ent_ext C (funext fun p ↦ ?_)⟩
  have hFsum : ∀ (j : ι) (g : ι → A.A),
      ∑ i : ι, (if j = i then T.f i else 0) * g i = T.f j * g j := fun j g ↦ by
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [ite_eq_right hi.symm, zero_mul]) (by simp),
        ite_eq_left rfl]
  rw [ent_d, Fintype.sum_sum_type]
  cases p with
  | inl j =>
    change (∑ i : ι, T.δ j i * 0) + (∑ i : ι, (if j = i then T.f i else 0) * ent C x (.inl i)) +
      sgn C (.inl j) • A.d 0 = ent C x (.inl j)
    rw [hFsum, map_zero, smul_zero, add_zero, Finset.sum_eq_zero (fun _ _ ↦ mul_zero _), zero_add]
    exact f_ent C x (.inl j)
  | inr j =>
    have hdxj := congrArg (fun z ↦ ent C z (.inl j)) hdx
    rw [ent_d, Fintype.sum_sum_type] at hdxj
    change (∑ i : ι, T.δ j i * ent C x (.inl i)) +
      (∑ i : ι, (if j = i then T.f i else 0) * ent C x (.inr i)) +
      sgn T j • A.d (ent C x (.inl j)) = 0 at hdxj
    rw [hFsum, show T.f j * ent C x (.inr j) = ent C x (.inr j) from f_ent C x (.inr j)] at hdxj
    have hsgn : sgn C (.inr j) = -sgn T j := by
      change ((T.deg j - 1).negOnePow : ℤ) = -((T.deg j).negOnePow : ℤ)
      rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
    change (∑ i : ι, (0 : A.A) * 0) + (∑ i : ι, (-T.δ j i) * ent C x (.inl i)) +
      sgn C (.inr j) • A.d (ent C x (.inl j)) = ent C x (.inr j)
    simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib,
      hsgn, neg_smul]
    rw [← neg_add]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [add_right_comm]; exact hdxj)

/-- Extract the vertex-`v₀` restriction of a `Data A ι` when `T.δ` preserves vertex `v`. -/
def vertSlice {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (T : Data A ι) (v : ι → Fin n) (hδ : ∀ j i, v j ≠ v i → T.δ j i = 0) (v₀ : Fin n) :
    Data A { i : ι // v i = v₀ } :=
  subBy T (fun i ↦ v i = v₀) (fun j i hi hj ↦ hδ j i (fun h ↦ hj (h.trans hi)))

/-- Extract the vertex-`v₀` slice of a vertex-preserving `MapData T₁ T₂`. -/
def vertSliceMap {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {n : ℕ} {T₁ : Data A ι₁} {T₂ : Data A ι₂} {v₁ : ι₁ → Fin n} {v₂ : ι₂ → Fin n}
    (hδ₁ : ∀ j i, v₁ j ≠ v₁ i → T₁.δ j i = 0) (hδ₂ : ∀ j i, v₂ j ≠ v₂ i → T₂.δ j i = 0)
    (F : MapData T₁ T₂) (hv : ∀ j i, v₂ j ≠ v₁ i → F.φ j i = 0) (v₀ : Fin n) :
    MapData (vertSlice T₁ v₁ hδ₁ v₀) (vertSlice T₂ v₂ hδ₂ v₀) where
  φ j i := F.φ j.1 i.1
  mem j i := F.mem j.1 i.1
  left j i := F.left j.1 i.1
  right j i := F.right j.1 i.1
  chain j l := by
    have hL : ∑ i : { i : ι₂ // v₂ i = v₀ }, T₂.δ j.1 i.1 * F.φ i.1 l.1 =
        ∑ i : ι₂, T₂.δ j.1 i * F.φ i l.1 :=
      (sum_subtype_of_zero _ (fun i : ι₂ ↦ T₂.δ j.1 i * F.φ i l.1) fun i hi ↦ by
        rw [hv i l.1 (l.2.symm ▸ hi), mul_zero]).symm
    have hR : ∑ i : { i : ι₁ // v₁ i = v₀ }, F.φ j.1 i.1 * T₁.δ i.1 l.1 =
        ∑ i : ι₁, F.φ j.1 i * T₁.δ i l.1 :=
      (sum_subtype_of_zero _ (fun i : ι₁ ↦ F.φ j.1 i * T₁.δ i l.1) fun i hi ↦ by
        rw [hv j.1 i (fun h ↦ hi (h.symm.trans j.2)), zero_mul]).symm
    change (∑ i : { i : ι₂ // v₂ i = v₀ }, T₂.δ j.1 i.1 * F.φ i.1 l.1) + sgn T₂ j.1 • A.d (F.φ j.1 l.1) =
      ∑ i : { i : ι₁ // v₁ i = v₀ }, F.φ j.1 i.1 * T₁.δ i.1 l.1
    rw [hL, hR]; exact F.chain j.1 l.1

/-- Slot-level chain map induced by a vertex-preserving `MapData T₁ T₂` intertwining two
`SlotData` sharing the same `sv` and `sd`. -/
def induceSlotMap {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {n s : ℕ} {T₁ : Data A ι₁} {T₂ : Data A ι₂} {v₁ : ι₁ → Fin n} {v₂ : ι₂ → Fin n}
    (S₁ : SlotData T₁ n v₁ s) (S₂ : SlotData T₂ n v₂ s)
    (hδ₁ : ∀ j i, v₁ j ≠ v₁ i → T₁.δ j i = 0) (hδ₂ : ∀ j i, v₂ j ≠ v₂ i → T₂.δ j i = 0)
    (hsv : S₁.sv = S₂.sv) (hsd : S₁.sd = S₂.sd)
    (F : MapData T₁ T₂) (hv : ∀ j i, v₂ j ≠ v₁ i → F.φ j i = 0)
    (hcomm : ∀ (a c : Fin s) (j : ι₂) (l : ι₁), v₂ j = S₂.sv a → v₁ l = S₁.sv c →
      ∑ i : ι₂, TwistEnd.val T₂ (S₂.mat a c) j i * F.φ i l =
      ∑ i : ι₁, F.φ j i * TwistEnd.val T₁ (S₁.mat a c) i l) :
    MapData (induceSlot T₁ n v₁ S₁ hδ₁) (induceSlot T₂ n v₂ S₂ hδ₂) where
  φ p q := if p.1.1 = q.1.1 then F.φ p.1.2 q.1.2 else 0
  mem p q := by
    split_ifs with h
    · have hm := F.mem p.1.2 q.1.2
      have hd : T₁.deg q.1.2 - T₂.deg p.1.2 =
          (S₁.sd q.1.1 + T₁.deg q.1.2) - (S₂.sd p.1.1 + T₂.deg p.1.2) := by
        rw [← h, hsd]; ring
      change F.φ p.1.2 q.1.2 ∈ A.grading ((S₁.sd q.1.1 + T₁.deg q.1.2) - (S₂.sd p.1.1 + T₂.deg p.1.2))
      rwa [← hd]
    · exact Submodule.zero_mem _
  left p q := by split_ifs <;> first | exact F.left p.1.2 q.1.2 | exact mul_zero _
  right p q := by split_ifs <;> first | exact F.right p.1.2 q.1.2 | exact zero_mul _
  chain p q := by
    rcases p with ⟨⟨a, j⟩, hj⟩; rcases q with ⟨⟨c, l⟩, hl⟩
    have hL : ∑ r : { r : Fin s × ι₂ // v₂ r.2 = S₂.sv r.1 },
          (induceSlot T₂ n v₂ S₂ hδ₂).δ ⟨(a, j), hj⟩ r * (if r.1.1 = c then F.φ r.1.2 l else 0) =
        ∑ i : { i : ι₂ // v₂ i = S₂.sv c },
          ((if a = c then ((S₂.sd a).negOnePow : ℤ) • T₂.δ j i.1 else 0) +
            TwistEnd.val T₂ (S₂.mat a c) j i.1) * F.φ i.1 l := by
      have hsub := sum_subtype_of_zero (fun r : Fin s × ι₂ ↦ v₂ r.2 = S₂.sv r.1)
        (fun r ↦ ((if a = r.1 then ((S₂.sd a).negOnePow : ℤ) • T₂.δ j r.2 else 0) +
          TwistEnd.val T₂ (S₂.mat a r.1) j r.2) * (if r.1 = c then F.φ r.2 l else 0))
        (fun ⟨b, i⟩ hbi ↦ by
          dsimp only; by_cases hbc : b = c
          · subst hbc; rw [ite_eq_left rfl, hv i l (fun h ↦ hbi (by rw [h, hl, hsv])), mul_zero]
          · rw [ite_eq_right hbc, mul_zero])
      refine hsub.symm.trans ?_
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single c (fun b _ hbc ↦ Finset.sum_eq_zero fun i _ ↦ by
        dsimp only; rw [ite_eq_right hbc, mul_zero]) (by simp)]
      exact (sum_subtype_of_zero _ (fun i : ι₂ ↦ ((if a = c then ((S₂.sd a).negOnePow : ℤ) • T₂.δ j i else 0) +
        TwistEnd.val T₂ (S₂.mat a c) j i) * (if c = c then F.φ i l else 0)) fun i hi ↦ by
        rw [ite_eq_left rfl, hv i l (fun h ↦ hi (by rw [h, hl, hsv])), mul_zero]).trans
        (Finset.sum_congr rfl fun i _ ↦ by rw [ite_eq_left rfl])
    have hR : ∑ r : { r : Fin s × ι₁ // v₁ r.2 = S₁.sv r.1 },
          (if a = r.1.1 then F.φ j r.1.2 else 0) * (induceSlot T₁ n v₁ S₁ hδ₁).δ r ⟨(c, l), hl⟩ =
        ∑ i : { i : ι₁ // v₁ i = S₁.sv a },
          F.φ j i.1 * ((if a = c then ((S₁.sd a).negOnePow : ℤ) • T₁.δ i.1 l else 0) +
            TwistEnd.val T₁ (S₁.mat a c) i.1 l) := by
      have hsub := sum_subtype_of_zero (fun r : Fin s × ι₁ ↦ v₁ r.2 = S₁.sv r.1)
        (fun r ↦ (if a = r.1 then F.φ j r.2 else 0) *
          ((if r.1 = c then ((S₁.sd r.1).negOnePow : ℤ) • T₁.δ r.2 l else 0) +
            TwistEnd.val T₁ (S₁.mat r.1 c) r.2 l))
        (fun ⟨b, i⟩ hbi ↦ by
          dsimp only; by_cases hab : a = b
          · subst hab; rw [ite_eq_left rfl, hv j i (fun h ↦ hbi (by rw [← h, hj, ← hsv])), zero_mul]
          · rw [ite_eq_right hab, zero_mul])
      refine hsub.symm.trans ?_
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a (fun b _ hab ↦ Finset.sum_eq_zero fun i _ ↦ by
        dsimp only; rw [ite_eq_right hab.symm, zero_mul]) (by simp)]
      exact (sum_subtype_of_zero _ (fun i : ι₁ ↦ (if a = a then F.φ j i else 0) *
        ((if a = c then ((S₁.sd a).negOnePow : ℤ) • T₁.δ i l else 0) +
          TwistEnd.val T₁ (S₁.mat a c) i l)) fun i hi ↦ by
        rw [ite_eq_left rfl, hv j i (fun h ↦ hi (by rw [← h, hj, ← hsv])), zero_mul]).trans
        (Finset.sum_congr rfl fun i _ ↦ by rw [ite_eq_left rfl])
    change (∑ r, _) + ((S₂.sd a + T₂.deg j).negOnePow : ℤ) • A.d (if a = c then F.φ j l else 0) = _
    rw [hL, hR]
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    have hc_eq : ∑ i : { i : ι₂ // v₂ i = S₂.sv c }, TwistEnd.val T₂ (S₂.mat a c) j i.1 * F.φ i.1 l =
        ∑ i : { i : ι₁ // v₁ i = S₁.sv a }, F.φ j i.1 * TwistEnd.val T₁ (S₁.mat a c) i.1 l := by
      rw [← sum_subtype_of_zero _ (fun i : ι₂ ↦ TwistEnd.val T₂ (S₂.mat a c) j i * F.φ i l)
            fun i hi ↦ by rw [hv i l (fun h ↦ hi (by rw [h, hl, hsv])), mul_zero],
          ← sum_subtype_of_zero _ (fun i : ι₁ ↦ F.φ j i * TwistEnd.val T₁ (S₁.mat a c) i l)
            fun i hi ↦ by rw [hv j i (fun h ↦ hi (by rw [← h, hj, ← hsv])), zero_mul]]
      exact hcomm a c j l hj hl
    rw [add_right_comm, hc_eq]; congr 1
    by_cases hac : a = c
    · subst hac; rw [ite_eq_left rfl]
      simp only [↓reduceIte, ite_true, smul_mul_assoc, mul_smul_comm, ← Finset.smul_sum, hsd,
        Int.negOnePow_add, Units.val_mul, ← smul_smul, ← smul_add]
      congr 1
      rw [← sum_subtype_of_zero (fun i : ι₂ ↦ v₂ i = S₂.sv a) (fun i ↦ T₂.δ j i * F.φ i l)
            fun i hi ↦ by rw [hv i l (fun h ↦ hi (by rw [h, hl, hsv])), mul_zero],
          ← sum_subtype_of_zero (fun i : ι₁ ↦ v₁ i = S₁.sv a) (fun i ↦ F.φ j i * T₁.δ i l)
            fun i hi ↦ by rw [hv j i (fun h ↦ hi (by rw [← h, hj, ← hsv])), zero_mul]]
      exact F.chain j l
    · simp [hac]

set_option maxHeartbeats 800000 in
/-- If `S₁, S₂` are strictly upper-triangular in slots, `induceSlot T₂` is acyclic, and every
vertex-slice cone `cone (vertSliceMap F v₀)` is acyclic, then `induceSlot T₁` is acyclic. -/
theorem isAcyclic_of_slotMap {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {n s : ℕ}
    {T₁ : Data A ι₁} {T₂ : Data A ι₂} {v₁ : ι₁ → Fin n} {v₂ : ι₂ → Fin n}
    (S₁ : SlotData T₁ n v₁ s) (S₂ : SlotData T₂ n v₂ s)
    (hδ₁ : ∀ j i, v₁ j ≠ v₁ i → T₁.δ j i = 0) (hδ₂ : ∀ j i, v₂ j ≠ v₂ i → T₂.δ j i = 0)
    (hsv : S₁.sv = S₂.sv) (hsd : S₁.sd = S₂.sd)
    (htri₁ : ∀ a b, b ≤ a → S₁.mat a b = 0) (htri₂ : ∀ a b, b ≤ a → S₂.mat a b = 0)
    (F : MapData T₁ T₂) (hv : ∀ j i, v₂ j ≠ v₁ i → F.φ j i = 0)
    (hcomm : ∀ (a c : Fin s) (j : ι₂) (l : ι₁), v₂ j = S₂.sv a → v₁ l = S₁.sv c →
      ∑ i : ι₂, TwistEnd.val T₂ (S₂.mat a c) j i * F.φ i l =
      ∑ i : ι₁, F.φ j i * TwistEnd.val T₁ (S₁.mat a c) i l)
    (hT₂ : IsAcyclic (induceSlot T₂ n v₂ S₂ hδ₂))
    (hcone : ∀ a : Fin s, IsAcyclic (cone (vertSliceMap hδ₁ hδ₂ F hv (S₂.sv a)))) :
    IsAcyclic (induceSlot T₁ n v₁ S₁ hδ₁) := by
  let Φ := induceSlotMap S₁ S₂ hδ₁ hδ₂ hsv hsd F hv hcomm
  let C := cone Φ
  let lay : { p : Fin s × ι₂ // v₂ p.2 = S₂.sv p.1 } ⊕ { p : Fin s × ι₁ // v₁ p.2 = S₁.sv p.1 } → Fin s :=
    Sum.elim (fun p ↦ p.1.1) (fun p ↦ p.1.1)
  have hmono : ∀ p q, lay q < lay p → C.δ p q = 0 := by
    rintro (⟨⟨a, j⟩, hj⟩ | ⟨⟨a, j⟩, hj⟩) (⟨⟨b, i⟩, hi⟩ | ⟨⟨b, i⟩, hi⟩) h <;> dsimp only [lay, Sum.elim] at h
    · change (if a = b then ((S₂.sd a).negOnePow : ℤ) • T₂.δ j i else 0) + TwistEnd.val T₂ (S₂.mat a b) j i = 0
      rw [ite_eq_right (ne_of_gt h), htri₂ a b (le_of_lt h), show TwistEnd.val T₂ 0 j i = 0 from rfl]; exact add_zero _
    · change (if a = b then F.φ j i else 0) = 0; exact ite_eq_right (ne_of_gt h)
    · rfl
    · change -((if a = b then ((S₁.sd a).negOnePow : ℤ) • T₁.δ j i else 0) + TwistEnd.val T₁ (S₁.mat a b) j i) = 0
      rw [ite_eq_right (ne_of_gt h), htri₁ a b (le_of_lt h), show TwistEnd.val T₁ 0 j i = 0 from rfl]; exact neg_eq_zero.mpr (add_zero _)
  have hC : IsAcyclic C := isAcyclic_of_layers C lay hmono fun a ↦ by
    let e : { i : ι₂ // v₂ i = S₂.sv a } ⊕ { i : ι₁ // v₁ i = S₂.sv a } ≃ { p // lay p = a } :=
      { toFun := fun
          | .inl ⟨j, hj⟩ => ⟨.inl ⟨(a, j), hj⟩, rfl⟩
          | .inr ⟨i, hi⟩ => ⟨.inr ⟨(a, i), hsv.symm ▸ hi⟩, rfl⟩
        invFun := fun
          | ⟨.inl ⟨⟨b, j⟩, hj⟩, hb⟩ => .inl ⟨j, (hb : b = a) ▸ hj⟩
          | ⟨.inr ⟨⟨b, i⟩, hi⟩, hb⟩ => .inr ⟨i, hsv ▸ (hb : b = a) ▸ hi⟩
        left_inv := fun | .inl _ | .inr _ => rfl
        right_inv := fun
          | ⟨.inl ⟨⟨b, j⟩, hj⟩, hb⟩ => by dsimp only [lay] at hb; subst hb; rfl
          | ⟨.inr ⟨⟨b, i⟩, hi⟩, hb⟩ => by dsimp only [lay] at hb; subst hb; rfl }
    let ε : { i : ι₂ // v₂ i = S₂.sv a } ⊕ { i : ι₁ // v₁ i = S₂.sv a } → ℤˣ :=
      Sum.elim (fun _ ↦ 1) (fun _ ↦ (S₂.sd a).negOnePow)
    refine isAcyclic_of_reindex_p e (isAcyclic_of_congr
      (T₁ := changeSign (shift (cone (vertSliceMap hδ₁ hδ₂ F hv (S₂.sv a))) (S₂.sd a)) ε) ?_ ?_ ?_
      (isAcyclic_changeSign ε (isAcyclic_shift (S₂.sd a) (hcone a))))
    · rintro (⟨j, hj⟩ | ⟨i, hi⟩)
      · dsimp [changeSign, shift, cone, vertSlice, subBy, e, reindex, layerSlice, C, induceSlot]; omega
      · dsimp [changeSign, shift, cone, vertSlice, subBy, e, reindex, layerSlice, C, induceSlot]
        rw [hsd]; omega
    · rintro (⟨j, hj⟩ | ⟨i, hi⟩) <;> rfl
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩) (⟨i, hi⟩ | ⟨i, hi⟩)
      · change ((1 * 1 : ℤˣ) : ℤ) • ((S₂.sd a).negOnePow : ℤ) • T₂.δ j i =
          (if a = a then ((S₂.sd a).negOnePow : ℤ) • T₂.δ j i else 0) + TwistEnd.val T₂ (S₂.mat a a) j i
        rw [mul_one, Units.val_one, one_zsmul, ite_eq_left rfl, htri₂ a a le_rfl]
        exact (add_zero _).symm
      · change ((1 * (S₂.sd a).negOnePow : ℤˣ) : ℤ) • ((S₂.sd a).negOnePow : ℤ) • F.φ j i =
          if a = a then F.φ j i else 0
        rw [one_mul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul,
          ite_eq_left rfl]
      · simp [changeSign, shift, cone, reindex, layerSlice, e, C]
      · change (((S₂.sd a).negOnePow * (S₂.sd a).negOnePow : ℤˣ) : ℤ) •
            ((S₂.sd a).negOnePow : ℤ) • (-T₁.δ j i) =
          -((if a = a then ((S₁.sd a).negOnePow : ℤ) • T₁.δ j i else 0) + TwistEnd.val T₁ (S₁.mat a a) j i)
        rw [Int.units_mul_self, Units.val_one, one_zsmul, smul_neg, ite_eq_left rfl, hsd,
          htri₁ a a le_rfl, show TwistEnd.val T₁ 0 j i = 0 from rfl, add_zero]
  have hp : ∀ p q : { p : Fin s × ι₂ // v₂ p.2 = S₂.sv p.1 } ⊕ { p : Fin s × ι₁ // v₁ p.2 = S₁.sv p.1 },
      q.isLeft = true → ¬ p.isLeft = true → C.δ p q = 0 := by
    rintro (p | p) (q | q) hq hp' <;> first | exact absurd rfl hp' | exact Bool.noConfusion hq | rfl
  let I₂ := { p : Fin s × ι₂ // v₂ p.2 = S₂.sv p.1 }
  let I₁ := { p : Fin s × ι₁ // v₁ p.2 = S₁.sv p.1 }
  have hsub : IsAcyclic (subBy C (fun p : I₂ ⊕ I₁ ↦ p.isLeft = true) hp) := by
    let eL : { p : I₂ ⊕ I₁ // p.isLeft = true } ≃ I₂ :=
      { toFun := fun | ⟨.inl x, _⟩ => x | ⟨.inr _, h⟩ => nomatch h
        invFun := fun x ↦ ⟨.inl x, rfl⟩
        left_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, h⟩ => nomatch h
        right_inv := fun _ ↦ rfl }
    exact isAcyclic_of_congr (T₁ := reindex (induceSlot T₂ n v₂ S₂ hδ₂) eL)
      (fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, h⟩ => nomatch h)
      (fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, h⟩ => nomatch h)
      (fun | ⟨.inl _, _⟩, ⟨.inl _, _⟩ => rfl | ⟨.inr _, h⟩, _ => nomatch h | _, ⟨.inr _, h⟩ => nomatch h)
      (isAcyclic_reindex eL hT₂)
  have hquot := isAcyclic_quot_of_split C (fun p : I₂ ⊕ I₁ ↦ p.isLeft = true) hp hC hsub
  let eR : I₁ ≃ { p : I₂ ⊕ I₁ // ¬ p.isLeft = true } :=
    { toFun := fun x ↦ ⟨.inr x, Bool.noConfusion⟩
      invFun := fun | ⟨.inr x, _⟩ => x | ⟨.inl _, h⟩ => nomatch h rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun | ⟨.inr _, _⟩ => rfl | ⟨.inl _, h⟩ => nomatch h rfl }
  refine isAcyclic_of_shift_p (-1) (isAcyclic_of_congr
    (T₁ := reindex (quotBy C (fun p : I₂ ⊕ I₁ ↦ p.isLeft = true) hp) eR)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun j i ↦ by
      change -((induceSlot T₁ n v₁ S₁ hδ₁).δ j i) = ((-1 : ℤ).negOnePow : ℤ) • _
      rw [show ((-1 : ℤ).negOnePow : ℤ) = -1 by decide, neg_one_zsmul])
    (isAcyclic_reindex eR hquot))

/-- The `6 × 6` unimodular matrix appearing in `predP2Rel3Cx` (`rows: 3,4,5,6,7,8`,
`cols: 9x,9y,10x,10y,11x,11y`). -/
def kron6Mat (r c : Fin 6) : ℤ :=
  match r.1, c.1 with
  | 0, 0 | 1, 2 | 2, 1 | 3, 0 | 4, 2 | 5, 4 => 1
  | 3, 3 | 4, 5 => -1
  | _, _ => 0

/-- Explicit integer inverse of `kron6Mat`. -/
def kron6Inv (r c : Fin 6) : ℤ :=
  match r.1, c.1 with
  | 0, 0 | 1, 2 | 2, 1 | 3, 0 | 4, 5 | 5, 1 => 1
  | 3, 3 | 5, 4 => -1
  | _, _ => 0

lemma isAcyclic_kron6 (e : A.A) (he_mem : e ∈ A.grading 0) (he_idem : e * e = e)
    (hde : A.d e = 0) (d : ℤ) :
    IsAcyclic (intMatCol e he_mem he_idem hde d kron6Mat) :=
  isAcyclic_of_intMatInv e he_mem he_idem hde d kron6Mat kron6Inv
    (by decide) (by decide)

end SlotMapHelper

/-! ## Section 2: Reusable `pVal` and `P0Zero` helpers over `vAlg R` -/

section PredRel3Helpers

variable (R : Type) [CommRing R]

private lemma np_0 : ((0 : ℤ).negOnePow : ℤ) = 1 := rfl
private lemma np_1 : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
private lemma np_2 : ((2 : ℤ).negOnePow : ℤ) = 1 := by decide
private lemma np_m1 : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide

private lemma testV_ac (k : Fin 10 ⊕ Fin 2) :
    IsAcyclic (push (p1LocVHom R true)
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k))) :=
  @isAcyclic_of_drinTest R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)
    (p1TestsV R true) k

/-- The 3-vertex `P0Zero` complex (`p1r, p1x, e` in degs `1, 0, -1`) is acyclic over `vAlg R`. -/
lemma p0ZeroV_acyclic_p :
    IsAcyclic (mkVCol R 3 ![0, 1, 4] ![1, 0, -1]
      (fun j i ↦ match j.1, i.1 with
        | 0, 1 => p1V R (yP R) | 1, 2 => p1V R (pa0 R) | 0, 2 => p1V R (spa0 R) | _, _ => 0)
      (fun j i ↦ by
        fin_cases j <;> fin_cases i <;>
          first | exact VSpec.zero | exact VSpec.ofC0 (c0_yP R) | exact VSpec.ofC0 (c0_pa0 R)
                | exact VSpec.ofHS (hs_spa0 R))
      (fun j l ↦ by
        fin_cases j <;> fin_cases l <;>
          simp [Fin.sum_univ_three, p1V_d, (c0_yP (withPin := true) R).closed,
            (c0_pa0 (withPin := true) R).closed, dP1_spa0, p1V_zero, p1V_mul, vd_zero])) :=
  isAcyclic_of_congr (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | rfl | exact p1V_zero R)
    (testV_ac R (.inl 1))

private lemma p1V_predS9_delta (D : PredData R) (H : PredHData R D) (j i : Fin 9) :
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

private lemma p1V_predS8_delta (D : PredData R) (H : PredHData R D) (j i : Fin 8) :
    (predS8Data R D H).δ j i = match j.1, i.1 with
      | 0, 1 => p1V R (pa0 R) | 0, 3 => p1V R (pb0 R) | 0, 4 => p1V R (pb1 R)
      | 0, 5 => predH1Qy R D H 1 | 0, 6 => predH1Qy R D H 2 | 0, 7 => predH1RRy R D H 1
      | 1, 5 => p1V R (at_ R * aq0 R 1) | 1, 6 => p1V R (at_ R * aq0 R 2) | 1, 7 => p1V R (at_ R * aq0R R 1)
      | 2, 5 => p1V R (at_ R * aq1 R 0) | 2, 6 => p1V R (at_ R * aq1 R 1) | 2, 7 => p1V R (at_ R * aq1R R 0)
      | 3, 5 => p1V R (at_ R * aq1 R 1) | 3, 6 => p1V R (at_ R * aq1 R 2) | 3, 7 => p1V R (at_ R * aq1R R 1)
      | 4, 5 => p1V R (at_ R * aq1 R 2) | 4, 6 => p1V R (at_ R) * D.inf.q1.h₆ | 4, 7 => p1V R (at_ R) * D.inf.q1.h₇
      | 5, 7 => -p1V R (yQ R) | 6, 7 => p1V R (xQ R)
      | _, _ => 0 := rfl

variable {D : PredData R} {H : PredHData R D}

lemma pVal_predXP (j i : PredIdx) :
    pVal R (predXP R D) j i = if j = .p0 ∧ i = .p1x then eV R 1 else 0 := by
  unfold predXP; rw [val_pSingle]; split_ifs <;> simp [PredIdx.base, eV_idem]

lemma pVal_predYP (j i : PredIdx) :
    pVal R (predYP R D) j i = if j = .p0 ∧ i = .p1y then eV R 1 else 0 := by
  unfold predYP; rw [val_pSingle]; split_ifs <;> simp [PredIdx.base, eV_idem]

lemma pVal_predXR_r0c (k : Fin 3) (l : Fin 4) :
    pVal R (predXR R D) (.r0c k) (.r1c l) = if l = k.castSucc then eV R 4 else 0 := by
  unfold predXR
  simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle,
    reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero, zero_add,
    PredIdx.r0c.injEq, PredIdx.r1c.injEq, PredIdx.base, eV_idem]
  fin_cases k <;> fin_cases l <;> simp

lemma pVal_predYR_r0c (k : Fin 3) (l : Fin 4) :
    pVal R (predYR R D) (.r0c k) (.r1c l) = if l = k.succ then eV R 4 else 0 := by
  unfold predYR
  simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle,
    reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero, zero_add,
    PredIdx.r0c.injEq, PredIdx.r1c.injEq, PredIdx.base, eV_idem]
  fin_cases k <;> fin_cases l <;> simp

lemma pVal_predH1_eq (j : PredIdx) (hj : j = .p1r ∨ j = .p1x ∨ j = .p1y) (i : PredIdx) :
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
  simp only [pVal_add, Fin.sum_univ_three, Fin.sum_univ_two,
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

lemma pVal_predH1_cut (j i : PredIdx) (h : j.vert ≠ 1 ∨ i.vert ≠ 2) :
    pVal R (predH1 R D H) j i = 0 := by
  have hm : ∀ (b : PredIdx) (fx fy r : (vAlg R).A), b.vert = 2 →
      pVal R (mkP1Mat R D b fx fy r) j i = 0 := fun b fx fy r hb ↦ by
    unfold mkP1Mat; simp only [pVal_add, val_pSingle]
    split_ifs <;> first | rfl | simp_all [PredIdx.vert]
  unfold predH1
  simp only [pVal_add, Fin.sum_univ_three, Fin.sum_univ_two]
  repeat rw [hm _ _ _ _ rfl]
  simp only [add_zero]

lemma pVal_predH0_eq (j i : PredIdx) :
    pVal R (predH0 R D) j i =
      if j = .p0 then
        match i with
        | .r1a 2 => -D.inf.p0.h₁
        | .r1b 0 => D.zero.p1.h₁
        | _ => 0
      else 0 := by
  unfold predH0; simp only [pVal_add, val_pSingle]
  by_cases hj : j = .p0
  · subst hj; simp only [true_and, ↓reduceIte, PredIdx.base]
    cases i with
    | r1a k => fin_cases k <;> simp [D.inf.p0.h₁_spec.left, D.inf.p0.h₁_spec.right]
    | r1b k => fin_cases k <;> simp [D.zero.p1.h₁_spec.left, D.zero.p1.h₁_spec.right]
    | _ => simp
  · simp [hj]

lemma pVal_predH1_mul_XR_eq (j i : PredIdx) :
    pVal R (predH1 R D H * predXR R D) j i = match i with
      | .r1a 0 => pVal R (predH1 R D H) j (.r0a 0)
      | .r1a 1 => pVal R (predH1 R D H) j (.r0a 1)
      | .r1b 0 => pVal R (predH1 R D H) j (.r0b 0)
      | .r1b 1 => pVal R (predH1 R D H) j (.r0b 1)
      | .r1qx => pVal R (predH1 R D H) j (.r0q 0)
      | .r1qy => pVal R (predH1 R D H) j (.r0q 1)
      | .r1qr => pVal R (predH1 R D H) j (.r0qr 0)
      | _ => 0 := by
  change ∑ l : PredIdx, pVal R (predH1 R D H) j l * pVal R (predXR R D) l i = _
  have h1 : ∀ (a : PredIdx), pVal R (predXR R D) a i = eV R a.base →
      (∀ l, l ≠ a → pVal R (predXR R D) l i = 0) →
      ∑ l : PredIdx, pVal R (predH1 R D H) j l * pVal R (predXR R D) l i = pVal R (predH1 R D H) j a := by
    intro a ha hz
    rw [Finset.sum_eq_single a (fun l _ hl ↦ by rw [hz l hl, mul_zero]) (by simp), ha]
    exact ((predH1 R D H).cut j a).2
  cases i with
  | r1a k =>
    fin_cases k
    · exact h1 (.r0a 0) (by unfold predXR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
        (fun l hl ↦ by unfold predXR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0a m => fin_cases m <;> simp at hl ⊢ | _ => simp)
    · exact h1 (.r0a 1) (by unfold predXR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
        (fun l hl ↦ by unfold predXR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0a m => fin_cases m <;> simp at hl ⊢ | _ => simp)
    · exact Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_right _ (by
        change pVal R (predXR R D) l (.r1a 2) = 0
        unfold predXR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle])
  | r1b k =>
    fin_cases k
    · exact h1 (.r0b 0) (by unfold predXR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
        (fun l hl ↦ by unfold predXR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0b m => fin_cases m <;> simp at hl ⊢ | _ => simp)
    · exact h1 (.r0b 1) (by unfold predXR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
        (fun l hl ↦ by unfold predXR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0b m => fin_cases m <;> simp at hl ⊢ | _ => simp)
    · exact Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_right _ (by
        change pVal R (predXR R D) l (.r1b 2) = 0
        unfold predXR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle])
  | r1c k =>
    exact Finset.sum_eq_zero fun l _ ↦ by
      cases l with
      | r0c _ =>
        by_cases hj : j = .p1r ∨ j = .p1x ∨ j = .p1y
        · rw [pVal_predH1_eq R j hj]; rcases hj with rfl | rfl | rfl <;> exact zero_mul _
        · rw [pVal_predH1_cut R j _ (Or.inl (by cases j <;> simp_all [PredIdx.vert])), zero_mul]
      | _ => rw [show pVal R (predXR R D) _ (.r1c k) = 0 from by
          unfold predXR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle], mul_zero]
  | r1qx =>
    exact h1 (.r0q 0) (by unfold predXR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
      (fun l hl ↦ by unfold predXR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0q m => fin_cases m <;> simp at hl ⊢ | _ => simp)
  | r1qy =>
    exact h1 (.r0q 1) (by unfold predXR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
      (fun l hl ↦ by unfold predXR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0q m => fin_cases m <;> simp at hl ⊢ | _ => simp)
  | r1qr =>
    exact h1 (.r0qr 0) (by unfold predXR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
      (fun l hl ↦ by unfold predXR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0qr m => fin_cases m <;> simp at hl ⊢ | _ => simp)
  | _ =>
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [show pVal R (predXR R D) l _ = 0 from by
        unfold predXR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle], mul_zero]

lemma pVal_predH1_mul_YR_eq (j i : PredIdx) :
    pVal R (predH1 R D H * predYR R D) j i = match i with
      | .r1a 1 => pVal R (predH1 R D H) j (.r0a 0)
      | .r1a 2 => pVal R (predH1 R D H) j (.r0a 1)
      | .r1b 1 => pVal R (predH1 R D H) j (.r0b 0)
      | .r1b 2 => pVal R (predH1 R D H) j (.r0b 1)
      | .r1qx => pVal R (predH1 R D H) j (.r0q 1)
      | .r1qy => pVal R (predH1 R D H) j (.r0q 2)
      | .r1qr => pVal R (predH1 R D H) j (.r0qr 1)
      | _ => 0 := by
  change ∑ l : PredIdx, pVal R (predH1 R D H) j l * pVal R (predYR R D) l i = _
  have h1 : ∀ (a : PredIdx), pVal R (predYR R D) a i = eV R a.base →
      (∀ l, l ≠ a → pVal R (predYR R D) l i = 0) →
      ∑ l : PredIdx, pVal R (predH1 R D H) j l * pVal R (predYR R D) l i = pVal R (predH1 R D H) j a := by
    intro a ha hz
    rw [Finset.sum_eq_single a (fun l _ hl ↦ by rw [hz l hl, mul_zero]) (by simp), ha]
    exact ((predH1 R D H).cut j a).2
  cases i with
  | r1a k =>
    fin_cases k
    · exact Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_right _ (by
        change pVal R (predYR R D) l (.r1a 0) = 0
        unfold predYR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle])
    · exact h1 (.r0a 0) (by unfold predYR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
        (fun l hl ↦ by unfold predYR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0a m => fin_cases m <;> simp at hl ⊢ | _ => simp)
    · exact h1 (.r0a 1) (by unfold predYR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
        (fun l hl ↦ by unfold predYR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0a m => fin_cases m <;> simp at hl ⊢ | _ => simp)
  | r1b k =>
    fin_cases k
    · exact Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_right _ (by
        change pVal R (predYR R D) l (.r1b 0) = 0
        unfold predYR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle])
    · exact h1 (.r0b 0) (by unfold predYR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
        (fun l hl ↦ by unfold predYR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0b m => fin_cases m <;> simp at hl ⊢ | _ => simp)
    · exact h1 (.r0b 1) (by unfold predYR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
        (fun l hl ↦ by unfold predYR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0b m => fin_cases m <;> simp at hl ⊢ | _ => simp)
  | r1c k =>
    exact Finset.sum_eq_zero fun l _ ↦ by
      cases l with
      | r0c _ =>
        by_cases hj : j = .p1r ∨ j = .p1x ∨ j = .p1y
        · rw [pVal_predH1_eq R j hj]; rcases hj with rfl | rfl | rfl <;> exact zero_mul _
        · rw [pVal_predH1_cut R j _ (Or.inl (by cases j <;> simp_all [PredIdx.vert])), zero_mul]
      | _ => rw [show pVal R (predYR R D) _ (.r1c k) = 0 from by
          unfold predYR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle], mul_zero]
  | r1qx =>
    exact h1 (.r0q 1) (by unfold predYR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
      (fun l hl ↦ by unfold predYR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0q m => fin_cases m <;> simp at hl ⊢ | _ => simp)
  | r1qy =>
    exact h1 (.r0q 2) (by unfold predYR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
      (fun l hl ↦ by unfold predYR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0q m => fin_cases m <;> simp at hl ⊢ | _ => simp)
  | r1qr =>
    exact h1 (.r0qr 1) (by unfold predYR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle, PredIdx.base, eV_idem])
      (fun l hl ↦ by unfold predYR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle]; cases l with | r0qr m => fin_cases m <;> simp at hl ⊢ | _ => simp)
  | _ =>
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [show pVal R (predYR R D) l _ = 0 from by
        unfold predYR; simp [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle], mul_zero]

lemma pVal_predXP_H1 (j i : PredIdx) :
    pVal R (predXP R D * predH1 R D H) j i = if j = .p0 then pVal R (predH1 R D H) .p1x i else 0 := by
  change ∑ l : PredIdx, pVal R (predXP R D) j l * pVal R (predH1 R D H) l i = _
  rw [Finset.sum_eq_single .p1x (fun l _ hl ↦ by
    rw [pVal_predXP, ite_eq_right (fun ⟨_, h⟩ ↦ hl h), zero_mul]) (by simp), pVal_predXP]
  by_cases hj : j = .p0
  · subst hj; simp only [and_self, ↓reduceIte]; exact ((predH1 R D H).cut .p1x i).1
  · simp only [hj, false_and, ↓reduceIte, zero_mul]

lemma pVal_predYP_H1 (j i : PredIdx) :
    pVal R (predYP R D * predH1 R D H) j i = if j = .p0 then pVal R (predH1 R D H) .p1y i else 0 := by
  change ∑ l : PredIdx, pVal R (predYP R D) j l * pVal R (predH1 R D H) l i = _
  rw [Finset.sum_eq_single .p1y (fun l _ hl ↦ by
    rw [pVal_predYP, ite_eq_right (fun ⟨_, h⟩ ↦ hl h), zero_mul]) (by simp), pVal_predYP]
  by_cases hj : j = .p0
  · subst hj; simp only [and_self, ↓reduceIte]; exact ((predH1 R D H).cut .p1y i).1
  · simp only [hj, false_and, ↓reduceIte, zero_mul]

lemma pVal_predXR_cut (j i : PredIdx) (h : j.vert ≠ 2 ∨ i.vert ≠ 3) :
    pVal R (predXR R D) j i = 0 := by
  have hs : ∀ (u v : PredIdx), u.vert = 2 → v.vert = 3 →
      pVal R (pSingle R (D := D) u v (eV R u.base)) j i = 0 := fun u v hu hv ↦ by
    rw [val_pSingle]; exact ite_eq_right fun ⟨h1, h2⟩ ↦ by subst h1 h2; rcases h with h | h <;> exact h ‹_›
  unfold predXR
  simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three]
  rw [hs (.r0a 0) _ rfl rfl, hs (.r0a 1) _ rfl rfl, hs (.r0b 0) _ rfl rfl, hs (.r0b 1) _ rfl rfl,
      hs (.r0c 0) _ rfl rfl, hs (.r0c 1) _ rfl rfl, hs (.r0c 2) _ rfl rfl,
      hs (.r0q 0) _ rfl rfl, hs (.r0q 1) _ rfl rfl, hs (.r0qr 0) _ rfl rfl]
  simp only [add_zero]

lemma pVal_predYR_cut (j i : PredIdx) (h : j.vert ≠ 2 ∨ i.vert ≠ 3) :
    pVal R (predYR R D) j i = 0 := by
  have hs : ∀ (u v : PredIdx), u.vert = 2 → v.vert = 3 →
      pVal R (pSingle R (D := D) u v (eV R u.base)) j i = 0 := fun u v hu hv ↦ by
    rw [val_pSingle]; exact ite_eq_right fun ⟨h1, h2⟩ ↦ by subst h1 h2; rcases h with h | h <;> exact h ‹_›
  unfold predYR
  simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three]
  rw [hs (.r0a 0) _ rfl rfl, hs (.r0a 1) _ rfl rfl, hs (.r0b 0) _ rfl rfl, hs (.r0b 1) _ rfl rfl,
      hs (.r0c 0) _ rfl rfl, hs (.r0c 1) _ rfl rfl, hs (.r0c 2) _ rfl rfl,
      hs (.r0q 1) _ rfl rfl, hs (.r0q 2) _ rfl rfl, hs (.r0qr 1) _ rfl rfl]
  simp only [add_zero]

end PredRel3Helpers

/-! ## Section 3: The 12-slot `rel3` complex `predRel3Cx` -/

section PredRel3Slot

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)

/-- Generic 12-slot matrix builder for any `(xP, yP, xR, yR, h1, h0)` in `TwistEnd.Mat T`. -/
def mkRel3SlotMat {ι : Type} [Fintype ι] [DecidableEq ι] {T : Data (vAlg R) ι}
    (xp yp xr yr h1 h0 : TwistEnd.Mat T) (a b : Fin 12) : TwistEnd.Mat T :=
  match a.1, b.1 with
  | 0, 3 => -yp | 0, 5 => xp * h1 | 0, 9 => h0
  | 1, 3 => -xp | 1, 4 => yp | 1, 6 => xp * h1 | 1, 10 => -h0
  | 2, 4 => -xp | 2, 7 => xp * h1 | 2, 8 => yp * h1 | 2, 11 => -h0
  | 3, 9 => h1 * xr | 4, 10 => h1 * xr
  | 5, 9 => yr | 6, 9 => xr | 6, 10 => -yr | 7, 10 => xr | 7, 11 => -yr | 8, 11 => xr
  | _, _ => 0

lemma mkRel3SlotMat_tri {ι : Type} [Fintype ι] [DecidableEq ι] {T : Data (vAlg R) ι}
    (xp yp xr yr h1 h0 : TwistEnd.Mat T) (a b : Fin 12) (h : b ≤ a) :
    mkRel3SlotMat R xp yp xr yr h1 h0 a b = 0 := by
  have : b.1 ≤ a.1 := h
  unfold mkRel3SlotMat; split <;> first | rfl | omega

set_option maxHeartbeats 800000 in
/-- Build a `SlotData T 8 v 12` from any valid `(xP, yP, xR, yR, h1, h0)`. -/
def mkRel3SlotData {ι : Type} [Fintype ι] [DecidableEq ι] {T : Data (vAlg R) ι}
    (v : ι → Fin 8) (xp yp xr yr h1 h0 : TwistEnd.Mat T)
    (hxp : xp ∈ TwistEnd.gr T 0) (hyp : yp ∈ TwistEnd.gr T 0)
    (hxr : xr ∈ TwistEnd.gr T 0) (hyr : yr ∈ TwistEnd.gr T 0)
    (hh1 : h1 ∈ TwistEnd.gr T 0) (hh0 : h0 ∈ TwistEnd.gr T (-1))
    (dxp : TwistEnd.dLin T xp = 0) (dyp : TwistEnd.dLin T yp = 0)
    (dxr : TwistEnd.dLin T xr = 0) (dyr : TwistEnd.dLin T yr = 0)
    (dh1 : TwistEnd.dLin T h1 = 0) (dh0 : TwistEnd.dLin T h0 = yp * h1 * xr - xp * h1 * yr)
    (cxp : ∀ j i, (v j ≠ 0 ∨ v i ≠ 1) → TwistEnd.val T xp j i = 0)
    (cyp : ∀ j i, (v j ≠ 0 ∨ v i ≠ 1) → TwistEnd.val T yp j i = 0)
    (cxr : ∀ j i, (v j ≠ 2 ∨ v i ≠ 3) → TwistEnd.val T xr j i = 0)
    (cyr : ∀ j i, (v j ≠ 2 ∨ v i ≠ 3) → TwistEnd.val T yr j i = 0)
    (ch1 : ∀ j i, (v j ≠ 1 ∨ v i ≠ 2) → TwistEnd.val T h1 j i = 0)
    (ch0 : ∀ j i, (v j ≠ 0 ∨ v i ≠ 3) → TwistEnd.val T h0 j i = 0) :
    SlotData T 8 v 12 where
  sv := rel3SlotVert
  sd := rel3SlotDeg
  mat := mkRel3SlotMat R xp yp xr yr h1 h0
  mem a b := by
    have h12 : xp * h1 ∈ TwistEnd.gr T 0 := by simpa using SetLike.mul_mem_graded hxp hh1
    have h13 : yp * h1 ∈ TwistEnd.gr T 0 := by simpa using SetLike.mul_mem_graded hyp hh1
    have h23 : h1 * xr ∈ TwistEnd.gr T 0 := by simpa using SetLike.mul_mem_graded hh1 hxr
    unfold mkRel3SlotMat; split
    case h_20 => exact Submodule.zero_mem _
    case h_1 => rw [show a = 0 from Fin.ext ‹_›, show b = 3 from Fin.ext ‹_›]; exact Submodule.neg_mem _ hyp
    case h_2 => rw [show a = 0 from Fin.ext ‹_›, show b = 5 from Fin.ext ‹_›]; exact h12
    case h_3 => rw [show a = 0 from Fin.ext ‹_›, show b = 9 from Fin.ext ‹_›]; exact hh0
    case h_4 => rw [show a = 1 from Fin.ext ‹_›, show b = 3 from Fin.ext ‹_›]; exact Submodule.neg_mem _ hxp
    case h_5 => rw [show a = 1 from Fin.ext ‹_›, show b = 4 from Fin.ext ‹_›]; exact hyp
    case h_6 => rw [show a = 1 from Fin.ext ‹_›, show b = 6 from Fin.ext ‹_›]; exact h12
    case h_7 => rw [show a = 1 from Fin.ext ‹_›, show b = 10 from Fin.ext ‹_›]; exact Submodule.neg_mem _ hh0
    case h_8 => rw [show a = 2 from Fin.ext ‹_›, show b = 4 from Fin.ext ‹_›]; exact Submodule.neg_mem _ hxp
    case h_9 => rw [show a = 2 from Fin.ext ‹_›, show b = 7 from Fin.ext ‹_›]; exact h12
    case h_10 => rw [show a = 2 from Fin.ext ‹_›, show b = 8 from Fin.ext ‹_›]; exact h13
    case h_11 => rw [show a = 2 from Fin.ext ‹_›, show b = 11 from Fin.ext ‹_›]; exact Submodule.neg_mem _ hh0
    case h_12 => rw [show a = 3 from Fin.ext ‹_›, show b = 9 from Fin.ext ‹_›]; exact h23
    case h_13 => rw [show a = 4 from Fin.ext ‹_›, show b = 10 from Fin.ext ‹_›]; exact h23
    case h_14 => rw [show a = 5 from Fin.ext ‹_›, show b = 9 from Fin.ext ‹_›]; exact hyr
    case h_15 => rw [show a = 6 from Fin.ext ‹_›, show b = 9 from Fin.ext ‹_›]; exact hxr
    case h_16 => rw [show a = 6 from Fin.ext ‹_›, show b = 10 from Fin.ext ‹_›]; exact Submodule.neg_mem _ hyr
    case h_17 => rw [show a = 7 from Fin.ext ‹_›, show b = 10 from Fin.ext ‹_›]; exact hxr
    case h_18 => rw [show a = 7 from Fin.ext ‹_›, show b = 11 from Fin.ext ‹_›]; exact Submodule.neg_mem _ hyr
    case h_19 => rw [show a = 8 from Fin.ext ‹_›, show b = 11 from Fin.ext ‹_›]; exact hxr
  cut a b j i h := by
    have cmul : ∀ {X Y : TwistEnd.Mat T} {p q r : Fin 8},
        (∀ x y, (v x ≠ p ∨ v y ≠ q) → TwistEnd.val T X x y = 0) →
        (∀ x y, (v x ≠ q ∨ v y ≠ r) → TwistEnd.val T Y x y = 0) →
        (v j ≠ p ∨ v i ≠ r) → TwistEnd.val T (X * Y) j i = 0 := fun {X Y _ _ _} hX hY hji ↦ by
      change ∑ l : ι, TwistEnd.val T X j l * TwistEnd.val T Y l i = 0
      exact Finset.sum_eq_zero fun l _ ↦ by
        rcases hji with h1 | h2
        · rw [hX j l (Or.inl h1), zero_mul]
        · rw [hY l i (Or.inr h2), mul_zero]
    have cneg : ∀ {X : TwistEnd.Mat T}, TwistEnd.val T X j i = 0 → TwistEnd.val T (-X) j i = 0 :=
      fun {X} hX ↦ by change -TwistEnd.val T X j i = 0; rw [hX, neg_zero]
    have hv_eq : ∀ (a' b' : Fin 12), a.1 = a'.1 → b.1 = b'.1 →
        v j ≠ rel3SlotVert a' ∨ v i ≠ rel3SlotVert b' := fun a' b' ha hb ↦ by
      rwa [Fin.ext ha, Fin.ext hb] at h
    unfold mkRel3SlotMat
    split
    · exact cneg (cyp j i (hv_eq 0 3 ‹_› ‹_›))
    · exact cmul cxp ch1 (hv_eq 0 5 ‹_› ‹_›)
    · exact ch0 j i (hv_eq 0 9 ‹_› ‹_›)
    · exact cneg (cxp j i (hv_eq 1 3 ‹_› ‹_›))
    · exact cyp j i (hv_eq 1 4 ‹_› ‹_›)
    · exact cmul cxp ch1 (hv_eq 1 6 ‹_› ‹_›)
    · exact cneg (ch0 j i (hv_eq 1 10 ‹_› ‹_›))
    · exact cneg (cxp j i (hv_eq 2 4 ‹_› ‹_›))
    · exact cmul cxp ch1 (hv_eq 2 7 ‹_› ‹_›)
    · exact cmul cyp ch1 (hv_eq 2 8 ‹_› ‹_›)
    · exact cneg (ch0 j i (hv_eq 2 11 ‹_› ‹_›))
    · exact cmul ch1 cxr (hv_eq 3 9 ‹_› ‹_›)
    · exact cmul ch1 cxr (hv_eq 4 10 ‹_› ‹_›)
    · exact cyr j i (hv_eq 5 9 ‹_› ‹_›)
    · exact cxr j i (hv_eq 6 9 ‹_› ‹_›)
    · exact cneg (cyr j i (hv_eq 6 10 ‹_› ‹_›))
    · exact cxr j i (hv_eq 7 10 ‹_› ‹_›)
    · exact cneg (cyr j i (hv_eq 7 11 ‹_› ‹_›))
    · exact cxr j i (hv_eq 8 11 ‹_› ‹_›)
    · rfl
  mc a c := by
    have hd_prod : ∀ (X Y : TwistEnd.Mat T), X ∈ TwistEnd.gr T 0 →
        TwistEnd.dLin T X = 0 → TwistEnd.dLin T Y = 0 → TwistEnd.dLin T (X * Y) = 0 := by
      intro X Y hX hdX hdY
      have := DGA.leibniz_left (TwistEnd.dga T) hX Y
      change TwistEnd.dLin T (X * Y) = TwistEnd.dLin T X * Y + ((0 : ℤ).negOnePow : ℤ) • (X * TwistEnd.dLin T Y) at this
      rw [this, hdX, hdY, zero_mul, mul_zero, smul_zero, add_zero]
    have hsum12 : ∀ (g : Fin 12 → TwistEnd.Mat T),
        ∑ b : Fin 12, g b = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 :=
      fun g ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
    have hab1 : ∀ (u v : TwistEnd.Mat T), (-u + v) + (u - v) = 0 := fun u v ↦ by
      rw [sub_eq_add_neg]; exact (fun {G : Type} [AddCommGroup G] (a b : G) ↦ by abel) u v
    have hab2 : ∀ (u v : TwistEnd.Mat T), (u - v) + -(u - v) = 0 := fun u v ↦ add_neg_cancel (u - v)
    have hab3 : ∀ (u v : TwistEnd.Mat T), -v + u - (u - v) = 0 := fun u v ↦ by
      exact (fun {G : Type} [AddCommGroup G] (a b : G) ↦ by abel) u v
    by_cases hband : a.1 < 3 ∧ 9 ≤ c.1
    · rcases hband with ⟨ha, hc⟩
      have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> (try omega) <;> simp
      have hc' : c = 9 ∨ c = 10 ∨ c = 11 := by fin_cases c <;> (try omega) <;> simp
      rw [hsum12]; dsimp only [mkRel3SlotMat]
      rcases ha' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
        simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 12).1 = 3 from rfl, show (4 : Fin 12).1 = 4 from rfl,
          show (5 : Fin 12).1 = 5 from rfl, show (6 : Fin 12).1 = 6 from rfl,
          show (7 : Fin 12).1 = 7 from rfl, show (8 : Fin 12).1 = 8 from rfl,
          show (9 : Fin 12).1 = 9 from rfl, show (10 : Fin 12).1 = 10 from rfl,
          show (11 : Fin 12).1 = 11 from rfl,
          rel3SlotDeg, np_2, one_zsmul, map_zero, map_neg, dh0,
          zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero, neg_mul, mul_neg, mul_assoc,
          neg_add_cancel, add_neg_cancel, ← sub_eq_add_neg] <;>
        first | rfl | exact hab1 _ _ | exact hab2 _ _ | exact hab3 _ _
    · have hs0 : ∑ b : Fin 12, mkRel3SlotMat R xp yp xr yr h1 h0 a b * mkRel3SlotMat R xp yp xr yr h1 h0 b c = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          by_cases h1' : a.1 < 3
          · by_cases hb : 3 ≤ b.1
            · rw [show mkRel3SlotMat R xp yp xr yr h1 h0 b c = 0 by unfold mkRel3SlotMat; split <;> first | rfl | omega, mul_zero]
            · rw [show mkRel3SlotMat R xp yp xr yr h1 h0 a b = 0 by unfold mkRel3SlotMat; split <;> first | rfl | omega, zero_mul]
          · by_cases hb : 9 ≤ b.1
            · rw [show mkRel3SlotMat R xp yp xr yr h1 h0 b c = 0 by unfold mkRel3SlotMat; split <;> first | rfl | omega, mul_zero]
            · rw [show mkRel3SlotMat R xp yp xr yr h1 h0 a b = 0 by unfold mkRel3SlotMat; split <;> first | rfl | omega, zero_mul]
      have hd0 : TwistEnd.dLin T (mkRel3SlotMat R xp yp xr yr h1 h0 a c) = 0 := by
        unfold mkRel3SlotMat; split
        case h_20 => exact map_zero _
        case h_3 | h_7 | h_11 => exact absurd ⟨by omega, by omega⟩ hband
        case h_1 | h_5 => first | (rw [map_neg, dyp, neg_zero]) | exact dyp
        case h_2 | h_6 | h_9 => exact hd_prod xp h1 hxp dxp dh1
        case h_4 | h_8 => rw [map_neg, dxp, neg_zero]
        case h_10 => exact hd_prod yp h1 hyp dyp dh1
        case h_12 | h_13 => exact hd_prod h1 xr hh1 dh1 dxr
        case h_14 | h_16 | h_18 => first | exact dyr | (rw [map_neg, dyr, neg_zero])
        case h_15 | h_17 | h_19 => exact dxr
      rw [hs0, hd0, smul_zero, add_zero]

/-- `rel3` `SlotData` for `p1PredData R D`. -/
def predRel3SlotData : SlotData (p1PredData R D) 8 PredIdx.vert 12 :=
  mkRel3SlotData R PredIdx.vert (predXP R D) (predYP R D) (predXR R D) (predYR R D)
    (predH1 R D H) (predH0 R D)
    (predXP_mem R D) (predYP_mem R D) (predXR_mem R D) (predYR_mem R D)
    (predH1_mem R D H) (predH0_mem R D)
    (pD_predXP R D) (pD_predYP R D) (pD_predXR R D) (pD_predYR R D)
    (pD_predH1 R D H) (pD_predH0 R D H)
    (fun j i h ↦ by change pVal R (predXP R D) j i = 0; rw [pVal_predXP]; exact ite_eq_right fun ⟨h1, h2⟩ ↦ by subst h1 h2; simp [PredIdx.vert] at h)
    (fun j i h ↦ by change pVal R (predYP R D) j i = 0; rw [pVal_predYP]; exact ite_eq_right fun ⟨h1, h2⟩ ↦ by subst h1 h2; simp [PredIdx.vert] at h)
    (pVal_predXR_cut R) (pVal_predYR_cut R) (pVal_predH1_cut R)
    (fun j i h ↦ by
      change pVal R (predH0 R D) j i = 0; rw [pVal_predH0_eq]; split_ifs with hj
      · subst hj; cases i with
        | r1a k => fin_cases k <;> simp_all [PredIdx.vert]
        | r1b k => fin_cases k <;> simp_all [PredIdx.vert]
        | _ => rfl
      · rfl)

/-- Index type of the 96-vertex `predRel3Cx`. -/
abbrev PredRel3Idx := { p : Fin 12 × PredIdx // p.2.vert = rel3SlotVert p.1 }

/-- The 96-vertex 12-slot `rel3` complex over `vAlg R`. -/
def predRel3Cx : Data (vAlg R) PredRel3Idx :=
  induceSlot (p1PredData R D) 8 PredIdx.vert (predRel3SlotData R D H)
    (fun _ _ h ↦ p1PredDelta_vert R D _ _ h)

end PredRel3Slot

/-! ## Section 4: The 14-generator `P̃ ⊕ P(2)` model and acyclicity of `predP2Rel3Cx` -/

section P2Model

/-- 14 generators of `P̃ = P(1)` (verts `0, 1`) and `P(2)` (verts `2, 3`). -/
inductive P2Idx : Type
  | p0 | p1r | p1x | p1y
  | q0r | q0x | q0y
  | q1p0 | q1rx | q1xx | q1yx | q1ry | q1xy | q1yy
  deriving DecidableEq

namespace P2Idx

def all : List P2Idx :=
  [.p0, .p1r, .p1x, .p1y, .q0r, .q0x, .q0y, .q1p0, .q1rx, .q1xx, .q1yx, .q1ry, .q1xy, .q1yy]

theorem mem_all (i : P2Idx) : i ∈ all := by cases i <;> decide

instance : Fintype P2Idx := Fintype.ofList all mem_all

@[reducible] def vert : P2Idx → Fin 8
  | .p0 => 0
  | .p1r | .p1x | .p1y => 1
  | .q0r | .q0x | .q0y => 2
  | _ => 3

@[reducible] def base : P2Idx → Fin 8
  | .p1r | .q0r | .q1rx | .q1ry => 0
  | _ => 1

@[reducible] def deg : P2Idx → ℤ
  | .p1r | .q0r | .q1p0 | .q1rx | .q1ry => 1
  | _ => 0

end P2Idx

variable (R : Type) [CommRing R]

def p2Delta : P2Idx → P2Idx → (vAlg R).A
  | .p1r, .p1x | .q0r, .q0x | .q1rx, .q1xx | .q1ry, .q1xy => p1V R (yP R)
  | .p1r, .p1y | .q0r, .q0y | .q1rx, .q1yx | .q1ry, .q1yy => -p1V R (xP R)
  | .q1p0, .q1yx => eV R 1
  | .q1p0, .q1xy => -eV R 1
  | _, _ => 0

lemma p2Delta_spec (j i : P2Idx) :
    VSpec R j.base i.base (i.deg - j.deg + 1) (p2Delta R j i) := by
  cases j <;> cases i <;> first
    | exact VSpec.zero | exact VSpec.ofC0 (c0_yP R) | exact (VSpec.ofC0 (c0_xP R)).neg
    | exact eV_spec R 1 | exact (eV_spec R 1).neg

def p2Data : Data (vAlg R) P2Idx where
  deg := P2Idx.deg
  f i := eV R i.base
  f_mem i := eV_mem R i.base
  f_idem i := eV_idem R i.base
  f_d i := eV_d R i.base
  δ := p2Delta R
  δ_mem j i := (p2Delta_spec R j i).mem
  δ_left j i := (p2Delta_spec R j i).left
  δ_right j i := (p2Delta_spec R j i).right
  mc j l := by
    have hmul : ∀ i : P2Idx, p2Delta R j i * p2Delta R i l = 0 := fun i ↦ by
      cases j <;> cases i <;> first | exact zero_mul _ | (cases l <;> exact mul_zero _)
    have hd : (vAlg R).d (p2Delta R j l) = 0 := by
      cases j <;> cases l <;> simp [p2Delta, vd_zero, vd_neg, eV_d, p1V_d,
        (c0_xP (withPin := true) R).closed, (c0_yP (withPin := true) R).closed, p1V_zero]
    change (∑ i : P2Idx, p2Delta R j i * p2Delta R i l) + _ = 0
    simp [hmul, hd]

lemma p2Delta_vert (j i : P2Idx) (h : j.vert ≠ i.vert) : (p2Data R).δ j i = 0 := by
  cases j <;> cases i <;> first | rfl | exact absurd rfl h

private abbrev P2Mat := TwistEnd.Mat (p2Data R)
private abbrev p2S (a b : P2Idx) (x : (vAlg R).A) : P2Mat R := TwistEnd.single (p2Data R) a b x
private abbrev p2V (M : P2Mat R) (j i : P2Idx) : (vAlg R).A := TwistEnd.val (p2Data R) M j i

private def p2XP : P2Mat R := p2S R .p0 .p1x (eV R 1)
private def p2YP : P2Mat R := p2S R .p0 .p1y (eV R 1)
private def p2H1 : P2Mat R :=
  p2S R .p1r .q0r (eV R 0) + p2S R .p1x .q0x (eV R 1) + p2S R .p1y .q0y (eV R 1)
private def p2XR : P2Mat R :=
  p2S R .q0r .q1rx (eV R 0) + p2S R .q0x .q1xx (eV R 1) + p2S R .q0y .q1yx (eV R 1)
private def p2YR : P2Mat R :=
  p2S R .q0r .q1ry (eV R 0) + p2S R .q0x .q1xy (eV R 1) + p2S R .q0y .q1yy (eV R 1)
private def p2H0 : P2Mat R := p2S R .p0 .q1p0 (eV R 1)

private lemma p2S_val (a b j i : P2Idx) (h : a.base = b.base) :
    p2V R (p2S R a b (eV R a.base)) j i = if j = a ∧ i = b then eV R a.base else 0 := by
  change (if j = a ∧ i = b then eV R a.base * eV R a.base * eV R b.base else 0) = _
  rw [h, eV_idem, eV_idem]

private lemma p2S_mem (a b : P2Idx) (m : ℤ) (hb : a.base = b.base) (hd : m + b.deg - a.deg = 0) :
    p2S R a b (eV R a.base) ∈ TwistEnd.gr (p2Data R) m := fun j i ↦ by
  rw [show TwistEnd.val (p2Data R) (p2S R a b (eV R a.base)) j i =
    if j = a ∧ i = b then eV R a.base else 0 from p2S_val R a b j i hb]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    change eV R j.base ∈ (vAlg R).grading (m + i.deg - j.deg)
    rw [hd]; exact eV_mem R j.base
  · exact Submodule.zero_mem _

private lemma p2D_eq (M : P2Mat R) (m : ℤ) (hM : M ∈ TwistEnd.gr (p2Data R) m) (N : P2Mat R)
    (h : ∀ j l : P2Idx,
      (∑ i : P2Idx, p2Delta R j i * p2V R M i l) +
        (j.deg.negOnePow : ℤ) • (vAlg R).d (p2V R M j l) -
        (m.negOnePow : ℤ) • (∑ i : P2Idx, p2V R M j i * p2Delta R i l) = p2V R N j l) :
    TwistEnd.dLin (p2Data R) M = N :=
  TwistEnd.ext _ fun j l ↦ (TwistEnd.val_dLin_homog (p2Data R) hM j l).trans (h j l)

private lemma sum_p2Idx {M : Type*} [AddCommMonoid M] (f : P2Idx → M) :
    ∑ i : P2Idx, f i =
      f .p0 + f .p1r + f .p1x + f .p1y + f .q0r + f .q0x + f .q0y +
      f .q1p0 + f .q1rx + f .q1xx + f .q1yx + f .q1ry + f .q1xy + f .q1yy := by
  change (Finset.mk _ _).sum f = _
  simp [P2Idx.all, add_assoc]

private lemma p2_val_mul_s (a b c j l : P2Idx) (h1 : a.base = b.base) (h2 : b.base = c.base) :
    p2V R (p2S R a b (eV R a.base) * p2S R b c (eV R b.base)) j l =
      if j = a ∧ l = c then eV R a.base else 0 := by
  change ∑ i : P2Idx, p2V R (p2S R a b (eV R a.base)) j i * p2V R (p2S R b c (eV R b.base)) i l = _
  rw [Finset.sum_eq_single b (fun i _ hi ↦ by
    rw [p2S_val R a b j i h1, ite_eq_right (fun ⟨_, h⟩ ↦ hi h), zero_mul]) (by simp),
    p2S_val R a b j b h1, p2S_val R b c b l h2]
  split_ifs <;> simp_all [eV_idem]

set_option maxHeartbeats 1600000 in
private def p2Rel3SlotData : SlotData (p2Data R) 8 P2Idx.vert 12 :=
  have hxp : p2XP R ∈ TwistEnd.gr (p2Data R) 0 := p2S_mem R .p0 .p1x 0 rfl rfl
  have hyp : p2YP R ∈ TwistEnd.gr (p2Data R) 0 := p2S_mem R .p0 .p1y 0 rfl rfl
  have hh1 : p2H1 R ∈ TwistEnd.gr (p2Data R) 0 :=
    Submodule.add_mem _ (Submodule.add_mem _ (p2S_mem R .p1r .q0r 0 rfl rfl)
      (p2S_mem R .p1x .q0x 0 rfl rfl)) (p2S_mem R .p1y .q0y 0 rfl rfl)
  have hxr : p2XR R ∈ TwistEnd.gr (p2Data R) 0 :=
    Submodule.add_mem _ (Submodule.add_mem _ (p2S_mem R .q0r .q1rx 0 rfl rfl)
      (p2S_mem R .q0x .q1xx 0 rfl rfl)) (p2S_mem R .q0y .q1yx 0 rfl rfl)
  have hyr : p2YR R ∈ TwistEnd.gr (p2Data R) 0 :=
    Submodule.add_mem _ (Submodule.add_mem _ (p2S_mem R .q0r .q1ry 0 rfl rfl)
      (p2S_mem R .q0x .q1xy 0 rfl rfl)) (p2S_mem R .q0y .q1yy 0 rfl rfl)
  have hh0 : p2H0 R ∈ TwistEnd.gr (p2Data R) (-1) := p2S_mem R .p0 .q1p0 (-1) rfl (by decide)
  have vXP : ∀ j i, p2V R (p2XP R) j i = if j = .p0 ∧ i = .p1x then eV R 1 else 0 :=
    fun j i ↦ p2S_val R .p0 .p1x j i rfl
  have vYP : ∀ j i, p2V R (p2YP R) j i = if j = .p0 ∧ i = .p1y then eV R 1 else 0 :=
    fun j i ↦ p2S_val R .p0 .p1y j i rfl
  have vH1 : ∀ j i, p2V R (p2H1 R) j i = match j, i with
      | .p1r, .q0r => eV R 0 | .p1x, .q0x | .p1y, .q0y => eV R 1 | _, _ => 0 := fun j i ↦ by
    unfold p2H1; change p2V R _ j i + p2V R _ j i + p2V R _ j i = _
    rw [p2S_val R .p1r .q0r j i rfl, p2S_val R .p1x .q0x j i rfl, p2S_val R .p1y .q0y j i rfl]
    cases j <;> cases i <;> simp
  have vXR : ∀ j i, p2V R (p2XR R) j i = match j, i with
      | .q0r, .q1rx => eV R 0 | .q0x, .q1xx | .q0y, .q1yx => eV R 1 | _, _ => 0 := fun j i ↦ by
    unfold p2XR; change p2V R _ j i + p2V R _ j i + p2V R _ j i = _
    rw [p2S_val R .q0r .q1rx j i rfl, p2S_val R .q0x .q1xx j i rfl, p2S_val R .q0y .q1yx j i rfl]
    cases j <;> cases i <;> simp
  have vYR : ∀ j i, p2V R (p2YR R) j i = match j, i with
      | .q0r, .q1ry => eV R 0 | .q0x, .q1xy | .q0y, .q1yy => eV R 1 | _, _ => 0 := fun j i ↦ by
    unfold p2YR; change p2V R _ j i + p2V R _ j i + p2V R _ j i = _
    rw [p2S_val R .q0r .q1ry j i rfl, p2S_val R .q0x .q1xy j i rfl, p2S_val R .q0y .q1yy j i rfl]
    cases j <;> cases i <;> simp
  have vH0 : ∀ j i, p2V R (p2H0 R) j i = if j = .p0 ∧ i = .q1p0 then eV R 1 else 0 :=
    fun j i ↦ p2S_val R .p0 .q1p0 j i rfl
  have hcl : ∀ (j i : P2Idx), (j.vert = 0 ∨ j.vert = 1 ∨ j.vert = 2) → True := fun _ _ _ ↦ trivial
  have hdx := p1V_d R (xP R); have hdy := p1V_d R (yP R)
  have hxx : eV R 0 * p1V R (xP R) = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).left
  have hxr1 : p1V R (xP R) * eV R 1 = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).right
  have hyy : eV R 0 * p1V R (yP R) = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).left
  have hyr1 : p1V R (yP R) * eV R 1 = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).right
  have h11 : eV R 1 * eV R 1 = eV R 1 := eV_idem R 1
  have hv0 : ∀ j l : P2Idx, p2V R 0 j l = 0 := fun _ _ ↦ rfl
  mkRel3SlotData R P2Idx.vert (p2XP R) (p2YP R) (p2XR R) (p2YR R) (p2H1 R) (p2H0 R)
    hxp hyp hxr hyr hh1 hh0
    (p2D_eq R _ 0 hxp 0 fun j l ↦ by
      rw [sum_p2Idx, sum_p2Idx, hv0]; cases j <;> cases l <;>
        simp [p2Delta, vXP, vd_zero, eV_d, h11])
    (p2D_eq R _ 0 hyp 0 fun j l ↦ by
      rw [sum_p2Idx, sum_p2Idx, hv0]; cases j <;> cases l <;>
        simp [p2Delta, vYP, vd_zero, eV_d, h11])
    (p2D_eq R _ 0 hxr 0 fun j l ↦ by
      rw [sum_p2Idx, sum_p2Idx, hv0]; cases j <;> cases l <;>
        simp [p2Delta, vXR, vd_zero, eV_d, hxx, hxr1, hyy, hyr1])
    (p2D_eq R _ 0 hyr 0 fun j l ↦ by
      rw [sum_p2Idx, sum_p2Idx, hv0]; cases j <;> cases l <;>
        simp [p2Delta, vYR, vd_zero, eV_d, hxx, hxr1, hyy, hyr1])
    (p2D_eq R _ 0 hh1 0 fun j l ↦ by
      rw [sum_p2Idx, sum_p2Idx, hv0]; cases j <;> cases l <;>
        simp [p2Delta, vH1, vd_zero, eV_d, hxx, hxr1, hyy, hyr1])
    (p2D_eq R _ (-1) hh0 _ fun j l ↦ by
      have h1 : p2V R (p2YP R * p2H1 R * p2XR R) j l = if j = .p0 ∧ l = .q1yx then eV R 1 else 0 := by
        change ∑ a, (∑ b, p2V R (p2YP R) j b * p2V R (p2H1 R) b a) * p2V R (p2XR R) a l = _
        rw [Finset.sum_eq_single .q0y (fun a _ ha ↦ by
          refine mul_eq_zero_of_left (Finset.sum_eq_zero fun b _ ↦ ?_) _
          rw [vYP]; split_ifs with h; · rw [h.2, vH1]; cases a <;> first | exact absurd rfl ha | rfl | exact mul_zero _
          · exact zero_mul _) (by simp)]
        rw [Finset.sum_eq_single .p1y (fun b _ hb ↦ by
          rw [vYP, ite_eq_right (fun ⟨_, h⟩ ↦ hb h), zero_mul]) (by simp), vYP, vH1, vXR]
        cases j <;> cases l <;> simp [h11]
      have h2 : p2V R (p2XP R * p2H1 R * p2YR R) j l = if j = .p0 ∧ l = .q1xy then eV R 1 else 0 := by
        change ∑ a, (∑ b, p2V R (p2XP R) j b * p2V R (p2H1 R) b a) * p2V R (p2YR R) a l = _
        rw [Finset.sum_eq_single .q0x (fun a _ ha ↦ by
          refine mul_eq_zero_of_left (Finset.sum_eq_zero fun b _ ↦ ?_) _
          rw [vXP]; split_ifs with h; · rw [h.2, vH1]; cases a <;> first | exact absurd rfl ha | rfl | exact mul_zero _
          · exact zero_mul _) (by simp)]
        rw [Finset.sum_eq_single .p1x (fun b _ hb ↦ by
          rw [vXP, ite_eq_right (fun ⟨_, h⟩ ↦ hb h), zero_mul]) (by simp), vXP, vH1, vYR]
        cases j <;> cases l <;> simp [h11]
      change _ = p2V R (p2YP R * p2H1 R * p2XR R) j l - p2V R (p2XP R * p2H1 R * p2YR R) j l
      rw [h1, h2]
      rw [Finset.sum_eq_single .p0 (fun i _ hi ↦ by
        rw [show p2V R (p2H0 R) i l = 0 from by rw [vH0]; exact ite_eq_right fun ⟨h, _⟩ ↦ hi h, mul_zero]) (by simp)]
      rw [Finset.sum_eq_single .q1p0 (fun i _ hi ↦ by
        rw [show p2V R (p2H0 R) j i = 0 from by rw [vH0]; exact ite_eq_right fun ⟨_, h⟩ ↦ hi h, zero_mul]) (by simp)]
      rw [show p2Delta R j .p0 = 0 from by cases j <;> rfl, zero_mul, zero_add]
      rw [show (vAlg R).d (p2V R (p2H0 R) j l) = 0 from by rw [vH0]; split_ifs <;> simp [eV_d, vd_zero],
        smul_zero, zero_sub, vH0]
      by_cases hj : j = .p0
      · subst hj; cases l <;> simp [p2Delta, np_m1, h11]
      · simp [hj])
    (fun j i h ↦ by change p2V R (p2XP R) j i = 0; rw [vXP]; exact ite_eq_right fun ⟨a, b⟩ ↦ by subst a b; simp [P2Idx.vert] at h)
    (fun j i h ↦ by change p2V R (p2YP R) j i = 0; rw [vYP]; exact ite_eq_right fun ⟨a, b⟩ ↦ by subst a b; simp [P2Idx.vert] at h)
    (fun j i h ↦ by change p2V R (p2XR R) j i = 0; rw [vXR]; cases j <;> cases i <;> first | rfl | simp [P2Idx.vert] at h)
    (fun j i h ↦ by change p2V R (p2YR R) j i = 0; rw [vYR]; cases j <;> cases i <;> first | rfl | simp [P2Idx.vert] at h)
    (fun j i h ↦ by change p2V R (p2H1 R) j i = 0; rw [vH1]; cases j <;> cases i <;> first | rfl | simp [P2Idx.vert] at h)
    (fun j i h ↦ by change p2V R (p2H0 R) j i = 0; rw [vH0]; exact ite_eq_right fun ⟨a, b⟩ ↦ by subst a b; simp [P2Idx.vert] at h)

private abbrev P2Rel3Idx := { p : Fin 12 × P2Idx // p.2.vert = rel3SlotVert p.1 }

private def p2Rel3Cx : Data (vAlg R) P2Rel3Idx :=
  induceSlot (p2Data R) 8 P2Idx.vert (p2Rel3SlotData R) (p2Delta_vert R)

set_option maxHeartbeats 800000 in
private lemma p2Rel3Slot_val (a b : Fin 12) (j i : P2Idx) :
    p2V R ((p2Rel3SlotData R).mat a b) j i = match a.1, b.1 with
      | 0, 3 => if j = .p0 ∧ i = .p1y then -eV R 1 else 0
      | 0, 5 => if j = .p0 ∧ i = .q0x then eV R 1 else 0
      | 0, 9 => if j = .p0 ∧ i = .q1p0 then eV R 1 else 0
      | 1, 3 => if j = .p0 ∧ i = .p1x then -eV R 1 else 0
      | 1, 4 => if j = .p0 ∧ i = .p1y then eV R 1 else 0
      | 1, 6 => if j = .p0 ∧ i = .q0x then eV R 1 else 0
      | 1, 10 => if j = .p0 ∧ i = .q1p0 then -eV R 1 else 0
      | 2, 4 => if j = .p0 ∧ i = .p1x then -eV R 1 else 0
      | 2, 7 => if j = .p0 ∧ i = .q0x then eV R 1 else 0
      | 2, 8 => if j = .p0 ∧ i = .q0y then eV R 1 else 0
      | 2, 11 => if j = .p0 ∧ i = .q1p0 then -eV R 1 else 0
      | 3, 9 | 4, 10 => match j, i with
        | .p1r, .q1rx => eV R 0 | .p1x, .q1xx | .p1y, .q1yx => eV R 1 | _, _ => 0
      | 5, 9 => match j, i with
        | .q0r, .q1ry => eV R 0 | .q0x, .q1xy | .q0y, .q1yy => eV R 1 | _, _ => 0
      | 6, 9 | 7, 10 | 8, 11 => match j, i with
        | .q0r, .q1rx => eV R 0 | .q0x, .q1xx | .q0y, .q1yx => eV R 1 | _, _ => 0
      | 6, 10 | 7, 11 => match j, i with
        | .q0r, .q1ry => -eV R 0 | .q0x, .q1xy | .q0y, .q1yy => -eV R 1 | _, _ => 0
      | _, _ => 0 := by
  have h1 : p2V R (p2XP R * p2H1 R) j i = if j = .p0 ∧ i = .q0x then eV R 1 else 0 := by
    change ∑ l, p2V R (p2XP R) j l * p2V R (p2H1 R) l i = _
    rw [Finset.sum_eq_single .p1x (fun l _ hl ↦ by
      rw [p2XP, p2S_val R .p0 .p1x j l rfl, ite_eq_right (fun ⟨_, h⟩ ↦ hl h), zero_mul]) (by simp),
      p2XP, p2S_val R .p0 .p1x j .p1x rfl]
    unfold p2H1; change _ * (p2V R _ .p1x i + p2V R _ .p1x i + p2V R _ .p1x i) = _
    rw [p2S_val R .p1r .q0r .p1x i rfl, p2S_val R .p1x .q0x .p1x i rfl, p2S_val R .p1y .q0y .p1x i rfl]
    cases j <;> cases i <;> simp [eV_idem]
  have h2 : p2V R (p2YP R * p2H1 R) j i = if j = .p0 ∧ i = .q0y then eV R 1 else 0 := by
    change ∑ l, p2V R (p2YP R) j l * p2V R (p2H1 R) l i = _
    rw [Finset.sum_eq_single .p1y (fun l _ hl ↦ by
      rw [p2YP, p2S_val R .p0 .p1y j l rfl, ite_eq_right (fun ⟨_, h⟩ ↦ hl h), zero_mul]) (by simp),
      p2YP, p2S_val R .p0 .p1y j .p1y rfl]
    unfold p2H1; change _ * (p2V R _ .p1y i + p2V R _ .p1y i + p2V R _ .p1y i) = _
    rw [p2S_val R .p1r .q0r .p1y i rfl, p2S_val R .p1x .q0x .p1y i rfl, p2S_val R .p1y .q0y .p1y i rfl]
    cases j <;> cases i <;> simp [eV_idem]
  have h3 : p2V R (p2H1 R * p2XR R) j i = match j, i with
      | .p1r, .q1rx => eV R 0 | .p1x, .q1xx | .p1y, .q1yx => eV R 1 | _, _ => 0 := by
    change ∑ l, p2V R (p2H1 R) j l * p2V R (p2XR R) l i = _
    rw [sum_p2Idx]
    have vH : ∀ x y, p2V R (p2H1 R) x y = match x, y with
        | .p1r, .q0r => eV R 0 | .p1x, .q0x | .p1y, .q0y => eV R 1 | _, _ => 0 := fun x y ↦ by
      unfold p2H1; change p2V R _ x y + p2V R _ x y + p2V R _ x y = _
      rw [p2S_val R .p1r .q0r x y rfl, p2S_val R .p1x .q0x x y rfl, p2S_val R .p1y .q0y x y rfl]
      cases x <;> cases y <;> simp
    have vX : ∀ x y, p2V R (p2XR R) x y = match x, y with
        | .q0r, .q1rx => eV R 0 | .q0x, .q1xx | .q0y, .q1yx => eV R 1 | _, _ => 0 := fun x y ↦ by
      unfold p2XR; change p2V R _ x y + p2V R _ x y + p2V R _ x y = _
      rw [p2S_val R .q0r .q1rx x y rfl, p2S_val R .q0x .q1xx x y rfl, p2S_val R .q0y .q1yx x y rfl]
      cases x <;> cases y <;> simp
    simp only [vH, vX]; cases j <;> cases i <;> simp [eV_idem]
  have vYR : ∀ x y, p2V R (p2YR R) x y = match x, y with
      | .q0r, .q1ry => eV R 0 | .q0x, .q1xy | .q0y, .q1yy => eV R 1 | _, _ => 0 := fun x y ↦ by
    unfold p2YR; change p2V R _ x y + p2V R _ x y + p2V R _ x y = _
    rw [p2S_val R .q0r .q1ry x y rfl, p2S_val R .q0x .q1xy x y rfl, p2S_val R .q0y .q1yy x y rfl]
    cases x <;> cases y <;> simp
  have vXR : ∀ x y, p2V R (p2XR R) x y = match x, y with
      | .q0r, .q1rx => eV R 0 | .q0x, .q1xx | .q0y, .q1yx => eV R 1 | _, _ => 0 := fun x y ↦ by
    unfold p2XR; change p2V R _ x y + p2V R _ x y + p2V R _ x y = _
    rw [p2S_val R .q0r .q1rx x y rfl, p2S_val R .q0x .q1xx x y rfl, p2S_val R .q0y .q1yx x y rfl]
    cases x <;> cases y <;> simp
  have hnegY : p2V R (-p2YR R) j i = match j, i with
      | .q0r, .q1ry => -eV R 0 | .q0x, .q1xy | .q0y, .q1yy => -eV R 1 | _, _ => 0 := by
    change -p2V R (p2YR R) j i = _; rw [vYR]; cases j <;> cases i <;> simp
  have hnegXP : p2V R (-p2XP R) j i = if j = .p0 ∧ i = .p1x then -eV R 1 else 0 := by
    change -p2V R (p2XP R) j i = _; rw [p2XP, p2S_val R .p0 .p1x j i rfl]; split_ifs <;> simp
  have hnegYP : p2V R (-p2YP R) j i = if j = .p0 ∧ i = .p1y then -eV R 1 else 0 := by
    change -p2V R (p2YP R) j i = _; rw [p2YP, p2S_val R .p0 .p1y j i rfl]; split_ifs <;> simp
  have hYP : p2V R (p2YP R) j i = if j = .p0 ∧ i = .p1y then eV R 1 else 0 := p2S_val R .p0 .p1y j i rfl
  have hH0 : p2V R (p2H0 R) j i = if j = .p0 ∧ i = .q1p0 then eV R 1 else 0 := p2S_val R .p0 .q1p0 j i rfl
  have hnegH0 : p2V R (-p2H0 R) j i = if j = .p0 ∧ i = .q1p0 then -eV R 1 else 0 := by
    change -p2V R (p2H0 R) j i = _; rw [p2H0, p2S_val R .p0 .q1p0 j i rfl]; split_ifs <;> simp
  change p2V R (mkRel3SlotMat R _ _ _ _ _ _ a b) j i = _
  unfold mkRel3SlotMat
  rcases a with ⟨an, han⟩; rcases b with ⟨bn, hbn⟩
  interval_cases an <;> interval_cases bn <;> dsimp only <;>
    first | rfl | exact h1 | exact h2 | exact hnegXP | exact hnegYP | exact hYP | exact hH0 | exact hnegH0 |
      (refine h3.trans (by cases j <;> cases i <;> rfl)) |
      (refine (vYR j i).trans (by cases j <;> cases i <;> rfl)) |
      (refine (vXR j i).trans (by cases j <;> cases i <;> rfl)) |
      (refine hnegY.trans (by cases j <;> cases i <;> rfl))

private def p2R0Row (r : Fin 6) : Fin 12 × P2Idx :=
  match r.1 with
  | 0 => (3, .p1r) | 1 => (4, .p1r) | 2 => (5, .q0r)
  | 3 => (6, .q0r) | 4 => (7, .q0r) | _ => (8, .q0r)

private def p2R0Col (c : Fin 6) : Fin 12 × P2Idx :=
  match c.1 with
  | 0 => (9, .q1rx) | 1 => (9, .q1ry) | 2 => (10, .q1rx)
  | 3 => (10, .q1ry) | 4 => (11, .q1rx) | _ => (11, .q1ry)

private def p2R1XRow (r : Fin 6) : Fin 12 × P2Idx :=
  match r.1 with
  | 0 => (3, .p1x) | 1 => (4, .p1x) | 2 => (5, .q0x)
  | 3 => (6, .q0x) | 4 => (7, .q0x) | _ => (8, .q0x)

private def p2R1XCol (c : Fin 6) : Fin 12 × P2Idx :=
  match c.1 with
  | 0 => (9, .q1xx) | 1 => (9, .q1xy) | 2 => (10, .q1xx)
  | 3 => (10, .q1xy) | 4 => (11, .q1xx) | _ => (11, .q1xy)

private def p2R1YRow (r : Fin 6) : Fin 12 × P2Idx :=
  match r.1 with
  | 0 => (3, .p1y) | 1 => (4, .p1y) | 2 => (5, .q0y)
  | 3 => (6, .q0y) | 4 => (7, .q0y) | _ => (8, .q0y)

private def p2R1YCol (c : Fin 6) : Fin 12 × P2Idx :=
  match c.1 with
  | 0 => (9, .q1yx) | 1 => (9, .q1yy) | 2 => (10, .q1yx)
  | 3 => (10, .q1yy) | 4 => (11, .q1yx) | _ => (11, .q1yy)

private lemma p2Rel3Cx_delta (p q : P2Rel3Idx) :
    (p2Rel3Cx R).δ p q =
      (if p.1.1 = q.1.1 then ((rel3SlotDeg p.1.1).negOnePow : ℤ) • p2Delta R p.1.2 q.1.2 else 0) +
      p2V R ((p2Rel3SlotData R).mat p.1.1 q.1.1) p.1.2 q.1.2 := rfl

set_option maxHeartbeats 4000000 in
private theorem p2Rel3Cx_acyclic : IsAcyclic (p2Rel3Cx R) := by
  have hp : ∀ p q : P2Rel3Idx, q.1.2.base = 0 → ¬ p.1.2.base = 0 → (p2Rel3Cx R).δ p q = 0 := by
    rintro ⟨⟨a, j⟩, hj⟩ ⟨⟨b, i⟩, hi⟩ hi0 hj0
    rw [p2Rel3Cx_delta, p2Rel3Slot_val]
    have hd : p2Delta R j i = 0 := by cases i <;> (try simp [P2Idx.base] at hi0) <;> cases j <;> rfl
    rw [hd, smul_zero, ite_self, zero_add]
    split <;> first | rfl | (split_ifs with h <;> first | rfl | (rcases h with ⟨rfl, rfl⟩; simp at hi0)) |
      (cases i <;> (try simp [P2Idx.base] at hi0) <;> cases j <;> first | rfl | simp [P2Idx.base] at hj0)
  refine isAcyclic_of_split (p2Rel3Cx R) (fun p ↦ p.1.2.base = 0) hp ?_ ?_
  · -- Subcomplex `base = 0` (12 gens): `kron6Mat` at `eV R 0`, deg `2`.
    let e0 : Fin 6 ⊕ Fin 6 ≃ { p : P2Rel3Idx // p.1.2.base = 0 } :=
      { toFun := fun
          | .inl r => ⟨⟨p2R0Row r, by fin_cases r <;> rfl⟩, by fin_cases r <;> rfl⟩
          | .inr c => ⟨⟨p2R0Col c, by fin_cases c <;> rfl⟩, by fin_cases c <;> rfl⟩
        invFun := fun ⟨⟨⟨a, j⟩, hj⟩, hb⟩ ↦ match a.1, j with
          | 3, .p1r => .inl 0 | 4, .p1r => .inl 1 | 5, .q0r => .inl 2
          | 6, .q0r => .inl 3 | 7, .q0r => .inl 4 | 8, .q0r => .inl 5
          | 9, .q1rx => .inr 0 | 9, .q1ry => .inr 1 | 10, .q1rx => .inr 2
          | 10, .q1ry => .inr 3 | 11, .q1rx => .inr 4 | _, _ => .inr 5
        left_inv := fun
          | .inl r => by fin_cases r <;> rfl
          | .inr c => by fin_cases c <;> rfl
        right_inv := fun ⟨⟨⟨a, j⟩, hj⟩, hb⟩ ↦ by
          cases j <;> (try simp [P2Idx.base] at hb) <;> fin_cases a <;>
            first | (simp [P2Idx.vert, rel3SlotVert] at hj; done) | rfl }
    refine isAcyclic_of_reindex_p e0 (isAcyclic_of_congr
      (T₁ := intMatCol (eV R 0) (eV_mem R 0) (eV_idem R 0) (eV_d R 0) 2 kron6Mat)
      (fun | .inl r => by fin_cases r <;> rfl | .inr c => by fin_cases c <;> rfl)
      (fun | .inl r => by fin_cases r <;> rfl | .inr c => by fin_cases c <;> rfl)
      (fun x y ↦ by
        have h0_s : ∀ (a b : Fin 12) (u v : P2Idx), (a.1 ≤ 8 → b.1 ≤ 8) → 3 ≤ a.1 → 3 ≤ b.1 →
            p2V R ((p2Rel3SlotData R).mat a b) u v = 0 := fun a b u v hab ha3 hb3 ↦ by
          rw [p2Rel3Slot_val]; split <;> first | rfl | omega
        have h0_g : ∀ (a b : Fin 12) (u v : P2Idx), 9 ≤ a.1 →
            p2V R ((p2Rel3SlotData R).mat a b) u v = 0 := fun a b u v ha9 ↦ by
          rw [p2Rel3Slot_val]; split <;> first | rfl | omega
        have hd0 : ∀ (u v : P2Idx), u.base = 0 → v.base = 0 → p2Delta R u v = 0 := fun u v hu hv ↦ by
          cases u <;> (try exact absurd hu (by decide)) <;> cases v <;> first | rfl | exact absurd hv (by decide)
        change _ = (p2Rel3Cx R).δ (e0 x).1 (e0 y).1
        rw [p2Rel3Cx_delta, hd0 _ _ (e0 x).2 (e0 y).2, smul_zero, ite_self, zero_add]
        rcases x with r | r <;> rcases y with c | c
        · exact (h0_s _ _ _ _ (fun _ ↦ by fin_cases c <;> decide) (by fin_cases r <;> decide) (by fin_cases c <;> decide)).symm
        · rcases r with ⟨rn, _⟩; rcases c with ⟨cn, _⟩
          interval_cases rn <;> interval_cases cn <;>
            (dsimp only [e0, Equiv.coe_fn_mk]; rw [p2Rel3Slot_val];
             simp only [intMatCol, kron6Mat, p2R0Row, p2R0Col,
               Fin.isValue, Fin.val_one, Fin.val_two, Fin.val_mk, Fin.val_ofNat,
               Nat.reduceMod, Nat.reduceEqDiff, Nat.reduceDiv, ↓reduceIte,
               zero_zsmul, one_zsmul, neg_one_zsmul, and_self, and_false, false_and, true_and, and_true,
               Prod.mk.injEq, reduceCtorEq, Fin.reduceEq];
             try rfl)
        · exact (h0_g _ _ _ _ (by fin_cases r <;> decide)).symm
        · exact (h0_g _ _ _ _ (by fin_cases r <;> decide)).symm)
      (isAcyclic_kron6 (eV R 0) (eV_mem R 0) (eV_idem R 0) (eV_d R 0) 2))
  · -- Quotient `base = 1` (30 gens): eliminate 3 `p0 ↔ q1p0` pairs, then `kron6Mat ⊕ kron6Mat`.
    let mk1 : ((Fin 6 ⊕ Fin 6) ⊕ (Fin 6 ⊕ Fin 6)) ⊕ (Fin 3 ⊕ Fin 3) → Fin 12 × P2Idx
      | .inl (.inl (.inl r)) => p2R1XRow r | .inl (.inl (.inr c)) => p2R1XCol c
      | .inl (.inr (.inl r)) => p2R1YRow r | .inl (.inr (.inr c)) => p2R1YCol c
      | .inr (.inl 0) => (0, .p0) | .inr (.inl 1) => (1, .p0) | .inr (.inl 2) => (2, .p0)
      | .inr (.inr 0) => (9, .q1p0) | .inr (.inr 1) => (10, .q1p0) | .inr (.inr 2) => (11, .q1p0)
    have hmk1_v : ∀ x, (mk1 x).2.vert = rel3SlotVert (mk1 x).1 := by
      rintro (((r | c) | (r | c)) | (k | k)) <;> first | (fin_cases r <;> rfl) | (fin_cases c <;> rfl) | (fin_cases k <;> rfl)
    have hmk1_b : ∀ x, ¬ (mk1 x).2.base = 0 := by
      rintro (((r | c) | (r | c)) | (k | k)) <;> first | (fin_cases r <;> decide) | (fin_cases c <;> decide) | (fin_cases k <;> decide)
    let e1 : ((Fin 6 ⊕ Fin 6) ⊕ (Fin 6 ⊕ Fin 6)) ⊕ (Fin 3 ⊕ Fin 3) ≃
        { p : P2Rel3Idx // ¬ p.1.2.base = 0 } :=
      { toFun := fun x ↦ ⟨⟨mk1 x, hmk1_v x⟩, hmk1_b x⟩
        invFun := fun ⟨⟨⟨a, j⟩, hj⟩, hb⟩ ↦ match a.1, j with
          | 3, .p1x => .inl (.inl (.inl 0)) | 4, .p1x => .inl (.inl (.inl 1))
          | 5, .q0x => .inl (.inl (.inl 2)) | 6, .q0x => .inl (.inl (.inl 3))
          | 7, .q0x => .inl (.inl (.inl 4)) | 8, .q0x => .inl (.inl (.inl 5))
          | 9, .q1xx => .inl (.inl (.inr 0)) | 9, .q1xy => .inl (.inl (.inr 1))
          | 10, .q1xx => .inl (.inl (.inr 2)) | 10, .q1xy => .inl (.inl (.inr 3))
          | 11, .q1xx => .inl (.inl (.inr 4)) | 11, .q1xy => .inl (.inl (.inr 5))
          | 3, .p1y => .inl (.inr (.inl 0)) | 4, .p1y => .inl (.inr (.inl 1))
          | 5, .q0y => .inl (.inr (.inl 2)) | 6, .q0y => .inl (.inr (.inl 3))
          | 7, .q0y => .inl (.inr (.inl 4)) | 8, .q0y => .inl (.inr (.inl 5))
          | 9, .q1yx => .inl (.inr (.inr 0)) | 9, .q1yy => .inl (.inr (.inr 1))
          | 10, .q1yx => .inl (.inr (.inr 2)) | 10, .q1yy => .inl (.inr (.inr 3))
          | 11, .q1yx => .inl (.inr (.inr 4)) | 11, .q1yy => .inl (.inr (.inr 5))
          | 0, .p0 => .inr (.inl 0) | 1, .p0 => .inr (.inl 1) | 2, .p0 => .inr (.inl 2)
          | 9, .q1p0 => .inr (.inr 0) | 10, .q1p0 => .inr (.inr 1) | _, _ => .inr (.inr 2)
        left_inv := fun x ↦ by rcases x with ((r | c) | (r | c)) | (k | k) <;> first | (fin_cases r <;> rfl) | (fin_cases c <;> rfl) | (fin_cases k <;> rfl)
        right_inv := fun ⟨⟨⟨a, j⟩, hj⟩, hb⟩ ↦ by
          cases j <;> (try exact absurd rfl hb) <;> fin_cases a <;>
            first | (simp [P2Idx.vert, rel3SlotVert] at hj; done) | rfl }
    let K6 := intMatCol (eV R 1) (eV_mem R 1) (eV_idem R 1) (eV_d R 1) 1 kron6Mat
    let K12 : Data (vAlg R) ((Fin 6 ⊕ Fin 6) ⊕ (Fin 6 ⊕ Fin 6)) :=
      { deg := Sum.elim K6.deg K6.deg, f := fun _ ↦ eV R 1,
        f_mem := fun _ ↦ eV_mem R 1, f_idem := fun _ ↦ eV_idem R 1, f_d := fun _ ↦ eV_d R 1,
        δ := fun x y ↦ match x, y with | .inl a, .inl b => K6.δ a b | .inr a, .inr b => K6.δ a b | _, _ => 0
        δ_mem := fun x y ↦ by rcases x with a | a <;> rcases y with b | b <;> first | exact K6.δ_mem a b | exact Submodule.zero_mem _
        δ_left := fun x y ↦ by rcases x with a | a <;> rcases y with b | b <;> first | exact K6.δ_left a b | exact mul_zero _
        δ_right := fun x y ↦ by rcases x with a | a <;> rcases y with b | b <;> first | exact K6.δ_right a b | exact zero_mul _
        mc := fun x y ↦ by
          change ∑ z, _ + _ = 0
          rw [Fintype.sum_sum_type]
          rcases x with a | a <;> rcases y with b | b
          · simp only [zero_mul, mul_zero, Finset.sum_const_zero, add_zero]; exact K6.mc a b
          · simp only [zero_mul, mul_zero, Finset.sum_const_zero, add_zero, vd_zero, smul_zero]
          · simp only [zero_mul, mul_zero, Finset.sum_const_zero, add_zero, vd_zero, smul_zero]
          · simp only [zero_mul, mul_zero, Finset.sum_const_zero, zero_add]; exact K6.mc a b }
    have hK6 : IsAcyclic K6 := isAcyclic_kron6 (eV R 1) (eV_mem R 1) (eV_idem R 1) (eV_d R 1) 1
    have hK12 : IsAcyclic K12 := by
      refine isAcyclic_of_split K12 (fun x ↦ x.isLeft = true) (fun j i hi hj ↦ by
        rcases j with _ | _ <;> rcases i with _ | _ <;> simp_all [K12]) ?_ ?_
      · exact isAcyclic_of_reindex_p
          { toFun := fun x ↦ ⟨.inl x, rfl⟩
            invFun := fun | ⟨.inl x, _⟩ => x | ⟨.inr _, h⟩ => nomatch h
            left_inv := fun _ ↦ rfl
            right_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, h⟩ => nomatch h } hK6
      · exact isAcyclic_of_reindex_p
          { toFun := fun x ↦ ⟨.inr x, Bool.noConfusion⟩
            invFun := fun | ⟨.inr x, _⟩ => x | ⟨.inl _, h⟩ => nomatch h rfl
            left_inv := fun _ ↦ rfl
            right_inv := fun | ⟨.inr _, _⟩ => rfl | ⟨.inl _, h⟩ => nomatch h rfl } hK6
    let Q := reindex (quotBy (p2Rel3Cx R) (fun p ↦ p.1.2.base = 0) hp) e1
    have hcol : ∀ j (c : Fin 3), Q.δ (.inl j) (.inr (.inr c)) = 0 := by
      intro j c
      have hj3 : 3 ≤ (mk1 (.inl j)).1.1 := by rcases j with (r | r) | (r | r) <;> fin_cases r <;> decide
      have hjq : (mk1 (.inl j)).2 ≠ .p0 := by rcases j with (r | r) | (r | r) <;> fin_cases r <;> decide
      have hd : ∀ u : P2Idx, p2Delta R u .q1p0 = 0 := fun u ↦ by cases u <;> rfl
      have hc : (mk1 (.inr (.inr c))).2 = .q1p0 := by fin_cases c <;> rfl
      change (p2Rel3Cx R).δ (e1 (.inl j)).1 (e1 (.inr (.inr c))).1 = 0
      rw [p2Rel3Cx_delta]; dsimp only [e1, Equiv.coe_fn_mk]
      rw [hc, hd, smul_zero, ite_self, zero_add, p2Rel3Slot_val]
      split <;> first | rfl | exact absurd rfl hjq | omega |
        (cases (mk1 (.inl j)).2 <;> rfl)
    refine isAcyclic_of_reindex_p e1 (isAcyclic_of_diagGauss Q K12 ![1, -1, -1]
      (fun j ↦ by rcases j with (r | r) | (r | r) <;> fin_cases r <;> rfl)
      (fun j ↦ by rcases j with (r | r) | (r | r) <;> fin_cases r <;> rfl)
      (fun c ↦ by fin_cases c <;> rfl) (fun c ↦ by fin_cases c <;> rfl)
      (fun c₁ c₂ ↦ by
        rcases c₁ with ⟨a, _⟩; rcases c₂ with ⟨b, _⟩
        change (p2Rel3Cx R).δ (e1 (.inr (.inl ⟨a, _⟩))).1 (e1 (.inr (.inl ⟨b, _⟩))).1 = 0
        rw [p2Rel3Cx_delta]
        interval_cases a <;> interval_cases b <;>
          (dsimp only [e1, Equiv.coe_fn_mk, mk1]; rw [show p2Delta R .p0 .p0 = 0 from rfl, smul_zero, ite_self, zero_add, p2Rel3Slot_val]; rfl))
      (fun c₁ c₂ ↦ by
        rcases c₁ with ⟨a, _⟩; rcases c₂ with ⟨b, _⟩
        change (p2Rel3Cx R).δ (e1 (.inr (.inl ⟨a, _⟩))).1 (e1 (.inr (.inr ⟨b, _⟩))).1 = _
        rw [p2Rel3Cx_delta]
        interval_cases a <;> interval_cases b <;>
          (dsimp only [e1, Equiv.coe_fn_mk, mk1]; rw [show p2Delta R .p0 .q1p0 = 0 from rfl, smul_zero, ite_self, zero_add, p2Rel3Slot_val];
           simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Fin.val_ofNat,
             Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Nat.reduceMod, Fin.reduceEq, ↓reduceIte,
             and_self, and_false, false_and, reduceCtorEq,
             Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
             Matrix.tail_cons, Matrix.cons_val_fin_one,
             Units.val_one, Units.val_neg, one_zsmul, neg_one_zsmul, zero_zsmul] <;>
           first | rfl |
             (change eV R 1 = (1 : ℤ) • eV R 1; rw [one_zsmul]) |
             (change -eV R 1 = (-1 : ℤ) • eV R 1; rw [neg_one_zsmul])))
      (fun j i ↦ by
        simp only [hcol, zero_mul, smul_zero, Finset.sum_const_zero, sub_zero]
        have hstep := fun (p q : ((Fin 6 ⊕ Fin 6) ⊕ (Fin 6 ⊕ Fin 6))) ↦
          show Q.δ (.inl p) (.inl q) = (if (mk1 (.inl p)).1 = (mk1 (.inl q)).1 then
              ((rel3SlotDeg (mk1 (.inl p)).1).negOnePow : ℤ) • p2Delta R (mk1 (.inl p)).2 (mk1 (.inl q)).2 else 0) +
              p2V R ((p2Rel3SlotData R).mat (mk1 (.inl p)).1 (mk1 (.inl q)).1) (mk1 (.inl p)).2 (mk1 (.inl q)).2 from
            p2Rel3Cx_delta R (e1 (.inl p)).1 (e1 (.inl q)).1
        have hx : ∀ (r c : Fin 6), K6.δ (.inl r) (.inr c) = Q.δ (.inl (.inl (.inl r))) (.inl (.inl (.inr c))) := by
          rintro ⟨rn, hrn⟩ ⟨cn, hcn⟩; rw [hstep]
          interval_cases rn <;> interval_cases cn <;>
            (rw [p2Rel3Slot_val];
             simp only [K6, intMatCol, kron6Mat, p2Delta, p2R1XRow, p2R1XCol, mk1,
               Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Fin.val_ofNat,
               Nat.reduceMod, Nat.reduceEqDiff, Nat.reduceDiv, ↓reduceIte,
               zero_zsmul, one_zsmul, neg_one_zsmul, smul_zero, ite_self, zero_add, add_zero, neg_zero,
               and_self, and_false, false_and, true_and, and_true, Prod.mk.injEq, reduceCtorEq, Fin.reduceEq];
             try rfl)
        have hy : ∀ (r c : Fin 6), K6.δ (.inl r) (.inr c) = Q.δ (.inl (.inr (.inl r))) (.inl (.inr (.inr c))) := by
          rintro ⟨rn, hrn⟩ ⟨cn, hcn⟩; rw [hstep]
          interval_cases rn <;> interval_cases cn <;>
            (rw [p2Rel3Slot_val];
             simp only [K6, intMatCol, kron6Mat, p2Delta, p2R1YRow, p2R1YCol, mk1,
               Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Fin.val_ofNat,
               Nat.reduceMod, Nat.reduceEqDiff, Nat.reduceDiv, ↓reduceIte,
               zero_zsmul, one_zsmul, neg_one_zsmul, smul_zero, ite_self, zero_add, add_zero, neg_zero,
               and_self, and_false, false_and, true_and, and_true, Prod.mk.injEq, reduceCtorEq, Fin.reduceEq];
             try rfl)
        have hzero : ∀ (p q : (Fin 6 ⊕ Fin 6) ⊕ (Fin 6 ⊕ Fin 6)),
            p2Delta R (mk1 (.inl p)).2 (mk1 (.inl q)).2 = 0 →
            p2V R ((p2Rel3SlotData R).mat (mk1 (.inl p)).1 (mk1 (.inl q)).1) (mk1 (.inl p)).2 (mk1 (.inl q)).2 = 0 →
            (0 : (vAlg R).A) = Q.δ (.inl p) (.inl q) := fun p q h1 h2 ↦ by
          rw [hstep, h1, h2, smul_zero, ite_self, add_zero]
        have h0_slot : ∀ (a b : Fin 12) (u v : P2Idx), (a.1 ≤ 8 → b.1 ≤ 8) → 3 ≤ a.1 → 3 ≤ b.1 →
            p2V R ((p2Rel3SlotData R).mat a b) u v = 0 := fun a b u v hab ha3 hb3 ↦ by
          rw [p2Rel3Slot_val]; split <;> first | rfl | omega
        have h0_ge9 : ∀ (a b : Fin 12) (u v : P2Idx), 9 ≤ a.1 →
            p2V R ((p2Rel3SlotData R).mat a b) u v = 0 := fun a b u v ha9 ↦ by
          rw [p2Rel3Slot_val]; split <;> first | rfl | omega
        have h0_xy : ∀ (r c : Fin 6),
            p2V R ((p2Rel3SlotData R).mat (p2R1XRow r).1 (p2R1YCol c).1) (p2R1XRow r).2 (p2R1YCol c).2 = 0 := by
          rintro ⟨rn, _⟩ ⟨cn, _⟩; rw [p2Rel3Slot_val]; interval_cases rn <;> interval_cases cn <;> rfl
        have h0_yx : ∀ (r c : Fin 6),
            p2V R ((p2Rel3SlotData R).mat (p2R1YRow r).1 (p2R1XCol c).1) (p2R1YRow r).2 (p2R1XCol c).2 = 0 := by
          rintro ⟨rn, _⟩ ⟨cn, _⟩; rw [p2Rel3Slot_val]; interval_cases rn <;> interval_cases cn <;> rfl
        have hd_zero_all : ∀ (p q : (Fin 6 ⊕ Fin 6) ⊕ (Fin 6 ⊕ Fin 6)),
            p2Delta R (mk1 (.inl p)).2 (mk1 (.inl q)).2 = 0 := by
          intro p q
          have hp : (mk1 (.inl p)).2.base = 1 ∧ (mk1 (.inl p)).2 ≠ .q1p0 := by
            rcases p with (r | r) | (r | r) <;> fin_cases r <;> decide
          have : ∀ u v : P2Idx, u.base = 1 → u ≠ .q1p0 → p2Delta R u v = 0 := fun u v hb hq ↦ by
            cases u <;> first | exact absurd hb (by decide) | exact absurd rfl hq | (cases v <;> rfl)
          exact this _ _ hp.1 hp.2
        have hz : ∀ (p q : (Fin 6 ⊕ Fin 6) ⊕ (Fin 6 ⊕ Fin 6)),
            p2V R ((p2Rel3SlotData R).mat (mk1 (.inl p)).1 (mk1 (.inl q)).1) (mk1 (.inl p)).2 (mk1 (.inl q)).2 = 0 →
            (0 : (vAlg R).A) = Q.δ (.inl p) (.inl q) := fun p q h2 ↦ hzero p q (hd_zero_all p q) h2
        rcases j with (r | r) | (r | r) <;> rcases i with (c | c) | (c | c)
        · exact hz _ _ (h0_slot _ _ _ _ (fun _ ↦ by fin_cases c <;> decide) (by fin_cases r <;> decide) (by fin_cases c <;> decide))
        · exact hx r c
        · exact hz _ _ (h0_slot _ _ _ _ (fun _ ↦ by fin_cases c <;> decide) (by fin_cases r <;> decide) (by fin_cases c <;> decide))
        · exact hz _ _ (h0_xy r c)
        · exact hz _ _ (h0_ge9 _ _ _ _ (by fin_cases r <;> decide))
        · exact hz _ _ (h0_ge9 _ _ _ _ (by fin_cases r <;> decide))
        · exact hz _ _ (h0_ge9 _ _ _ _ (by fin_cases r <;> decide))
        · exact hz _ _ (h0_ge9 _ _ _ _ (by fin_cases r <;> decide))
        · exact hz _ _ (h0_slot _ _ _ _ (fun _ ↦ by fin_cases c <;> decide) (by fin_cases r <;> decide) (by fin_cases c <;> decide))
        · exact hz _ _ (h0_yx r c)
        · exact hz _ _ (h0_slot _ _ _ _ (fun _ ↦ by fin_cases c <;> decide) (by fin_cases r <;> decide) (by fin_cases c <;> decide))
        · exact hy r c
        · exact hz _ _ (h0_ge9 _ _ _ _ (by fin_cases r <;> decide))
        · exact hz _ _ (h0_ge9 _ _ _ _ (by fin_cases r <;> decide))
        · exact hz _ _ (h0_ge9 _ _ _ _ (by fin_cases r <;> decide))
        · exact hz _ _ (h0_ge9 _ _ _ _ (by fin_cases r <;> decide)))
      hK12)

end P2Model

/-! ## Section 5: Acyclicity of `predRel3Cx` via `induceSlotMap` and `isAcyclic_kronO2E3` -/

section PredRel3Acyclic

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)

/-- Predicate identifying the `r0c`/`r1c` generators of `PredIdx`. -/
@[reducible] def isCIdx : PredIdx → Bool
  | .r0c _ | .r1c _ => true
  | _ => false

lemma isCIdx_hp (j i : PredIdx) (hi : isCIdx i = true) (hj : ¬ isCIdx j = true) :
    (p1PredData R D).δ j i = 0 := by
  cases i <;> first | exact Bool.noConfusion hi | (cases j with
    | r0q k => fin_cases k <;> rfl
    | _ => rfl)

/-- Quotient of `p1PredData R D` killing `r0c` and `r1c`. -/
abbrev AbqIdx := { i : PredIdx // ¬ isCIdx i = true }
def predAbqData : Data (vAlg R) AbqIdx :=
  quotBy (p1PredData R D) (fun i ↦ isCIdx i = true) (isCIdx_hp R D)

lemma predAbqDelta_vert (j i : AbqIdx) (h : j.1.vert ≠ i.1.vert) :
    (predAbqData R D).δ j i = 0 := p1PredDelta_vert R D j.1 i.1 h

/-- Restrict a `PMat R D` with no non-`c` → `c` entries to `TwistEnd.Mat (predAbqData R D)`. -/
private def toAbqMat (M : PMat R D) : TwistEnd.Mat (predAbqData R D) where
  mat := Matrix.of fun j i ↦ pVal R M j.1 i.1
  cut j i := M.cut j.1 i.1

private lemma toAbqMat_mem {M : PMat R D} {m : ℤ} (hM : M ∈ TwistEnd.gr (p1PredData R D) m) :
    toAbqMat R D M ∈ TwistEnd.gr (predAbqData R D) m := fun j i ↦ hM j.1 i.1

private lemma toAbqMat_mul {M N : PMat R D}
    (hN : ∀ l : PredIdx, isCIdx l = true → ∀ j : AbqIdx, pVal R M j.1 l = 0) :
    toAbqMat R D (M * N) = toAbqMat R D M * toAbqMat R D N :=
  TwistEnd.ext _ fun j i ↦
    sum_subtype_of_zero (fun l : PredIdx ↦ ¬ isCIdx l = true)
      (fun l ↦ pVal R M j.1 l * pVal R N l i.1) fun l hl ↦ by
        rw [hN l (not_not.mp hl) j, zero_mul]

private lemma toAbqMat_d {M : PMat R D} {m : ℤ} (hM : M ∈ TwistEnd.gr (p1PredData R D) m)
    (hMc : ∀ l : PredIdx, isCIdx l = true → ∀ j : AbqIdx, pVal R M j.1 l = 0) :
    TwistEnd.dLin (predAbqData R D) (toAbqMat R D M) = toAbqMat R D (pD R M) := by
  refine TwistEnd.ext _ fun j l ↦ ?_
  rw [TwistEnd.val_dLin_homog (predAbqData R D) (toAbqMat_mem R D hM) j l]
  change _ = TwistEnd.val (p1PredData R D) (TwistEnd.dLin (p1PredData R D) M) j.1 l.1
  rw [TwistEnd.val_dLin_homog (p1PredData R D) hM j.1 l.1]
  have h1 : ∑ i : AbqIdx, p1PredDelta R D j.1 i.1 * pVal R M i.1 l.1 =
      ∑ i : PredIdx, p1PredDelta R D j.1 i * pVal R M i l.1 :=
    (sum_subtype_of_zero _ (fun i : PredIdx ↦ p1PredDelta R D j.1 i * pVal R M i l.1) fun i hi ↦ by
      rw [show p1PredDelta R D j.1 i = 0 from isCIdx_hp R D j.1 i (by simpa using hi) j.2, zero_mul]).symm
  have h2 : ∑ i : AbqIdx, pVal R M j.1 i.1 * p1PredDelta R D i.1 l.1 =
      ∑ i : PredIdx, pVal R M j.1 i * p1PredDelta R D i l.1 :=
    (sum_subtype_of_zero _ (fun i : PredIdx ↦ pVal R M j.1 i * p1PredDelta R D i l.1) fun i hi ↦ by rw [hMc i (by simpa using hi) j, zero_mul]).symm
  change (∑ i : AbqIdx, p1PredDelta R D j.1 i.1 * pVal R M i.1 l.1) + _ -
      (m.negOnePow : ℤ) • (∑ i : AbqIdx, pVal R M j.1 i.1 * p1PredDelta R D i.1 l.1) = _
  rw [h1, h2]; rfl

private lemma pVal_toAbq_noC_XP (l : PredIdx) (hl : isCIdx l = true) (j : AbqIdx) :
    pVal R (predXP R D) j.1 l = 0 := by rw [pVal_predXP]; split_ifs with h <;> first | (cases h.2; simp at hl) | rfl

private lemma pVal_toAbq_noC_YP (l : PredIdx) (hl : isCIdx l = true) (j : AbqIdx) :
    pVal R (predYP R D) j.1 l = 0 := by rw [pVal_predYP]; split_ifs with h <;> first | (cases h.2; simp at hl) | rfl

private lemma pVal_toAbq_noC_H1 (l : PredIdx) (hl : isCIdx l = true) (j : AbqIdx) :
    pVal R (predH1 R D H) j.1 l = 0 := by
  rcases j with ⟨j, hj'⟩
  by_cases hj : j = .p1r ∨ j = .p1x ∨ j = .p1y
  · rw [pVal_predH1_eq R j hj]; rcases hj with rfl | rfl | rfl <;> cases l <;> first | rfl | simp at hl
  · exact pVal_predH1_cut R j l (Or.inl (by cases j <;> simp_all [PredIdx.vert]))

private lemma pVal_toAbq_noC_H0 (l : PredIdx) (hl : isCIdx l = true) (j : AbqIdx) :
    pVal R (predH0 R D) j.1 l = 0 := by
  rw [pVal_predH0_eq]; split_ifs <;> first | (cases l <;> first | rfl | simp at hl) | rfl

private lemma pVal_toAbq_noC_XR (l : PredIdx) (hl : isCIdx l = true) (j : AbqIdx) :
    pVal R (predXR R D) j.1 l = 0 := by
  cases l
  case r0c k =>
    exact pVal_predXR_cut R j.1 (.r0c k) (Or.inr (fun h ↦ by simp [PredIdx.vert] at h))
  case r1c k =>
    unfold predXR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle,
      reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero, zero_add]
    have hjc : ∀ m : Fin 3, j.1 ≠ .r0c m := fun m h ↦ j.2 (by rw [h])
    simp only [eq_false (hjc 0), eq_false (hjc 1), eq_false (hjc 2), false_and, ↓reduceIte, add_zero]
  all_goals exact Bool.noConfusion hl

private lemma pVal_toAbq_noC_YR (l : PredIdx) (hl : isCIdx l = true) (j : AbqIdx) :
    pVal R (predYR R D) j.1 l = 0 := by
  cases l
  case r0c k =>
    exact pVal_predYR_cut R j.1 (.r0c k) (Or.inr (fun h ↦ by simp [PredIdx.vert] at h))
  case r1c k =>
    unfold predYR; simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle,
      reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero, zero_add]
    have hjc : ∀ m : Fin 3, j.1 ≠ .r0c m := fun m h ↦ j.2 (by rw [h])
    simp only [eq_false (hjc 0), eq_false (hjc 1), eq_false (hjc 2), false_and, ↓reduceIte, add_zero]
  all_goals exact Bool.noConfusion hl

private def predAbqRel3SlotData : SlotData (predAbqData R D) 8 (·.1.vert) 12 :=
  mkRel3SlotData R (·.1.vert) (toAbqMat R D (predXP R D)) (toAbqMat R D (predYP R D))
    (toAbqMat R D (predXR R D)) (toAbqMat R D (predYR R D))
    (toAbqMat R D (predH1 R D H)) (toAbqMat R D (predH0 R D))
    (toAbqMat_mem R D (predXP_mem R D)) (toAbqMat_mem R D (predYP_mem R D))
    (toAbqMat_mem R D (predXR_mem R D)) (toAbqMat_mem R D (predYR_mem R D))
    (toAbqMat_mem R D (predH1_mem R D H)) (toAbqMat_mem R D (predH0_mem R D))
    (by rw [toAbqMat_d R D (predXP_mem R D) (pVal_toAbq_noC_XP R D), pD_predXP]; rfl)
    (by rw [toAbqMat_d R D (predYP_mem R D) (pVal_toAbq_noC_YP R D), pD_predYP]; rfl)
    (by rw [toAbqMat_d R D (predXR_mem R D) (pVal_toAbq_noC_XR R D), pD_predXR]; rfl)
    (by rw [toAbqMat_d R D (predYR_mem R D) (pVal_toAbq_noC_YR R D), pD_predYR]; rfl)
    (by rw [toAbqMat_d R D (predH1_mem R D H) (pVal_toAbq_noC_H1 R D H), pD_predH1]; rfl)
    (by
      rw [toAbqMat_d R D (predH0_mem R D) (pVal_toAbq_noC_H0 R D), pD_predH0 R D H,
          ← toAbqMat_mul R D (pVal_toAbq_noC_YP R D), ← toAbqMat_mul R D (pVal_toAbq_noC_XP R D),
          ← toAbqMat_mul R D (fun l hl j ↦ by
            rw [pVal_predYP_H1]; split_ifs <;> first | exact pVal_toAbq_noC_H1 R D H l hl ⟨.p1y, by decide⟩ | rfl),
          ← toAbqMat_mul R D (fun l hl j ↦ by
            rw [pVal_predXP_H1]; split_ifs <;> first | exact pVal_toAbq_noC_H1 R D H l hl ⟨.p1x, by decide⟩ | rfl)]; rfl)
    (fun j i h ↦ by change pVal R (predXP R D) j.1 i.1 = 0; rw [pVal_predXP]; exact ite_eq_right fun ⟨a, b⟩ ↦ by rw [a, b] at h; simp [PredIdx.vert] at h)
    (fun j i h ↦ by change pVal R (predYP R D) j.1 i.1 = 0; rw [pVal_predYP]; exact ite_eq_right fun ⟨a, b⟩ ↦ by rw [a, b] at h; simp [PredIdx.vert] at h)
    (fun j i h ↦ pVal_predXR_cut R j.1 i.1 h)
    (fun j i h ↦ pVal_predYR_cut R j.1 i.1 h)
    (fun j i h ↦ pVal_predH1_cut R j.1 i.1 h)
    (fun j i h ↦ by
      change pVal R (predH0 R D) j.1 i.1 = 0; rw [pVal_predH0_eq]; split_ifs with hj
      · rcases i with ⟨i, _⟩; rw [hj] at h; cases i with
        | r1a k => fin_cases k <;> simp_all [PredIdx.vert]
        | r1b k => fin_cases k <;> simp_all [PredIdx.vert]
        | _ => rfl
      · rfl)

/-- The vertex-preserving `MapData (predAbqData R D) (p2Data R)` representing
`id : P̃ → P̃` on verts `0, 1`, `predH1 : P(2)₀ → R̃₀_{abq}` on vert `2`, and
`(predH0, predH1*predXR, predH1*predYR) : P(2)₁ → R̃₁_{abq}` on vert `3`. -/
def h2Phi (j : P2Idx) (i : AbqIdx) : (vAlg R).A :=
  match j with
  | .p0 => if i.1 = .p0 then eV R 1 else 0
  | .p1r => if i.1 = .p1r then eV R 0 else 0
  | .p1x => if i.1 = .p1x then eV R 1 else 0
  | .p1y => if i.1 = .p1y then eV R 1 else 0
  | .q0r => pVal R (predH1 R D H) .p1r i.1
  | .q0x => pVal R (predH1 R D H) .p1x i.1
  | .q0y => pVal R (predH1 R D H) .p1y i.1
  | .q1p0 => pVal R (predH0 R D) .p0 i.1
  | .q1rx => pVal R (predH1 R D H * predXR R D) .p1r i.1
  | .q1xx => pVal R (predH1 R D H * predXR R D) .p1x i.1
  | .q1yx => pVal R (predH1 R D H * predXR R D) .p1y i.1
  | .q1ry => pVal R (predH1 R D H * predYR R D) .p1r i.1
  | .q1xy => pVal R (predH1 R D H * predYR R D) .p1x i.1
  | .q1yy => pVal R (predH1 R D H * predYR R D) .p1y i.1

lemma h2Phi_vert (j : P2Idx) (i : AbqIdx) (h : j.vert ≠ i.1.vert) :
    h2Phi R D H j i = 0 := by
  rcases i with ⟨i, _⟩
  cases j <;> dsimp only [h2Phi, P2Idx.vert] at h ⊢
  · exact ite_eq_right fun hi ↦ h (by rw [hi])
  · exact ite_eq_right fun hi ↦ h (by rw [hi])
  · exact ite_eq_right fun hi ↦ h (by rw [hi])
  · exact ite_eq_right fun hi ↦ h (by rw [hi])
  · exact pVal_predH1_cut R _ _ (Or.inr h.symm)
  · exact pVal_predH1_cut R _ _ (Or.inr h.symm)
  · exact pVal_predH1_cut R _ _ (Or.inr h.symm)
  · rw [pVal_predH0_eq]; split_ifs
    · cases i <;> simp_all [PredIdx.vert]
    · rfl
  · rw [pVal_predH1_mul_XR_eq]; cases i <;> simp_all [PredIdx.vert]
  · rw [pVal_predH1_mul_XR_eq]; cases i <;> simp_all [PredIdx.vert]
  · rw [pVal_predH1_mul_XR_eq]; cases i <;> simp_all [PredIdx.vert]
  · rw [pVal_predH1_mul_YR_eq]; cases i <;> simp_all [PredIdx.vert]
  · rw [pVal_predH1_mul_YR_eq]; cases i <;> simp_all [PredIdx.vert]
  · rw [pVal_predH1_mul_YR_eq]; cases i <;> simp_all [PredIdx.vert]

set_option maxHeartbeats 1600000 in
def h2Map : MapData (predAbqData R D) (p2Data R) where
  φ := h2Phi R D H
  mem j i := by
    have hHX : predH1 R D H * predXR R D ∈ TwistEnd.gr (p1PredData R D) 0 := by
      simpa using SetLike.mul_mem_graded (predH1_mem R D H) (predXR_mem R D)
    have hHY : predH1 R D H * predYR R D ∈ TwistEnd.gr (p1PredData R D) 0 := by
      simpa using SetLike.mul_mem_graded (predH1_mem R D H) (predYR_mem R D)
    have h1 : ∀ (a : PredIdx) (v : Fin 8), a.base = v →
        (if i.1 = a then eV R v else 0) ∈ (vAlg R).grading (i.1.deg - a.deg) := fun a v _ ↦ by
      split_ifs with h
      · rw [h, sub_self]; exact eV_mem R v
      · exact Submodule.zero_mem _
    have hm_H1 : ∀ a : PredIdx, pVal R (predH1 R D H) a i.1 ∈ (vAlg R).grading (i.1.deg - a.deg) := fun a ↦ by
      have := predH1_mem R D H a i.1
      change pVal R (predH1 R D H) a i.1 ∈ (vAlg R).grading ((0 : ℤ) + i.1.deg - a.deg) at this
      rwa [show (0 : ℤ) + i.1.deg - a.deg = i.1.deg - a.deg by omega] at this
    have hm_HX : ∀ a : PredIdx, pVal R (predH1 R D H * predXR R D) a i.1 ∈ (vAlg R).grading (i.1.deg - a.deg) := fun a ↦ by
      have := hHX a i.1
      change pVal R (predH1 R D H * predXR R D) a i.1 ∈ (vAlg R).grading ((0 : ℤ) + i.1.deg - a.deg) at this
      rwa [show (0 : ℤ) + i.1.deg - a.deg = i.1.deg - a.deg by omega] at this
    have hm_HY : ∀ a : PredIdx, pVal R (predH1 R D H * predYR R D) a i.1 ∈ (vAlg R).grading (i.1.deg - a.deg) := fun a ↦ by
      have := hHY a i.1
      change pVal R (predH1 R D H * predYR R D) a i.1 ∈ (vAlg R).grading ((0 : ℤ) + i.1.deg - a.deg) at this
      rwa [show (0 : ℤ) + i.1.deg - a.deg = i.1.deg - a.deg by omega] at this
    cases j <;> dsimp only [h2Phi, p2Data, predAbqData, quotBy, p1PredData, P2Idx.deg]
    · exact h1 .p0 1 rfl
    · exact h1 .p1r 0 rfl
    · exact h1 .p1x 1 rfl
    · exact h1 .p1y 1 rfl
    · exact hm_H1 .p1r
    · exact hm_H1 .p1x
    · exact hm_H1 .p1y
    · have := predH0_mem R D .p0 i.1
      change pVal R (predH0 R D) .p0 i.1 ∈ (vAlg R).grading ((-1 : ℤ) + i.1.deg - 0) at this
      rwa [show (-1 : ℤ) + i.1.deg - 0 = i.1.deg - 1 by omega] at this
    · exact hm_HX .p1r
    · exact hm_HX .p1x
    · exact hm_HX .p1y
    · exact hm_HY .p1r
    · exact hm_HY .p1x
    · exact hm_HY .p1y
  left j i := by
    cases j <;> dsimp only [h2Phi, p2Data, P2Idx.base]
    · split_ifs <;> first | exact eV_idem R 1 | exact mul_zero _
    · split_ifs <;> first | exact eV_idem R 0 | exact mul_zero _
    · split_ifs <;> first | exact eV_idem R 1 | exact mul_zero _
    · split_ifs <;> first | exact eV_idem R 1 | exact mul_zero _
    · exact ((predH1 R D H).cut .p1r i.1).1
    · exact ((predH1 R D H).cut .p1x i.1).1
    · exact ((predH1 R D H).cut .p1y i.1).1
    · exact ((predH0 R D).cut .p0 i.1).1
    · exact ((predH1 R D H * predXR R D).cut .p1r i.1).1
    · exact ((predH1 R D H * predXR R D).cut .p1x i.1).1
    · exact ((predH1 R D H * predXR R D).cut .p1y i.1).1
    · exact ((predH1 R D H * predYR R D).cut .p1r i.1).1
    · exact ((predH1 R D H * predYR R D).cut .p1x i.1).1
    · exact ((predH1 R D H * predYR R D).cut .p1y i.1).1
  right j i := by
    cases j <;> dsimp only [h2Phi, predAbqData, quotBy, p1PredData]
    · split_ifs with h <;> first | (rw [h]; exact eV_idem R 1) | exact zero_mul _
    · split_ifs with h <;> first | (rw [h]; exact eV_idem R 0) | exact zero_mul _
    · split_ifs with h <;> first | (rw [h]; exact eV_idem R 1) | exact zero_mul _
    · split_ifs with h <;> first | (rw [h]; exact eV_idem R 1) | exact zero_mul _
    · exact ((predH1 R D H).cut .p1r i.1).2
    · exact ((predH1 R D H).cut .p1x i.1).2
    · exact ((predH1 R D H).cut .p1y i.1).2
    · exact ((predH0 R D).cut .p0 i.1).2
    · exact ((predH1 R D H * predXR R D).cut .p1r i.1).2
    · exact ((predH1 R D H * predXR R D).cut .p1x i.1).2
    · exact ((predH1 R D H * predXR R D).cut .p1y i.1).2
    · exact ((predH1 R D H * predYR R D).cut .p1r i.1).2
    · exact ((predH1 R D H * predYR R D).cut .p1x i.1).2
    · exact ((predH1 R D H * predYR R D).cut .p1y i.1).2
  chain j l := by
    have hHX_m : predH1 R D H * predXR R D ∈ TwistEnd.gr (p1PredData R D) 0 := by
      simpa using SetLike.mul_mem_graded (predH1_mem R D H) (predXR_mem R D)
    have hHY_m : predH1 R D H * predYR R D ∈ TwistEnd.gr (p1PredData R D) 0 := by
      simpa using SetLike.mul_mem_graded (predH1_mem R D H) (predYR_mem R D)
    have hcl0 : ∀ (M : PMat R D), M ∈ TwistEnd.gr (p1PredData R D) 0 → pD R M = 0 →
        (∀ i : PredIdx, isCIdx i = true → ∀ a : PredIdx, a.vert = 1 → pVal R M a i = 0) →
        ∀ a : PredIdx, a.vert = 1 →
        (∑ i : PredIdx, p1PredDelta R D a i * pVal R M i l.1) + (a.deg.negOnePow : ℤ) • (vAlg R).d (pVal R M a l.1) =
          ∑ i : AbqIdx, pVal R M a i.1 * p1PredDelta R D i.1 l.1 := by
      intro M hM hdM hMc a ha
      have h0 := congrArg (fun X ↦ pVal R X a l.1) hdM
      change TwistEnd.val (p1PredData R D) (TwistEnd.dLin (p1PredData R D) M) a l.1 = 0 at h0
      rw [TwistEnd.val_dLin_homog (p1PredData R D) hM a l.1, np_0, one_zsmul] at h0
      have hR : ∑ i : AbqIdx, pVal R M a i.1 * p1PredDelta R D i.1 l.1 =
          ∑ i : PredIdx, pVal R M a i * p1PredDelta R D i l.1 :=
        (sum_subtype_of_zero _ (fun i : PredIdx ↦ pVal R M a i * p1PredDelta R D i l.1) fun i hi ↦ by rw [hMc i (by simpa using hi) a ha, zero_mul]).symm
      rw [hR]; exact sub_eq_zero.mp h0
    have hHX_d : pD R (predH1 R D H * predXR R D) = 0 := by
      let A : (TwistEnd.dga (p1PredData R D)).A := predH1 R D H
      let B : (TwistEnd.dga (p1PredData R D)).A := predXR R D
      exact (DGA.leibniz_left (TwistEnd.dga (p1PredData R D)) (a := A) (predH1_mem R D H) B).trans
        (by change pD R (predH1 R D H) * predXR R D + ((0 : ℤ).negOnePow : ℤ) • (predH1 R D H * pD R (predXR R D)) = 0
            rw [pD_predH1, pD_predXR, zero_mul, mul_zero, smul_zero, add_zero])
    have hHY_d : pD R (predH1 R D H * predYR R D) = 0 := by
      let A : (TwistEnd.dga (p1PredData R D)).A := predH1 R D H
      let B : (TwistEnd.dga (p1PredData R D)).A := predYR R D
      exact (DGA.leibniz_left (TwistEnd.dga (p1PredData R D)) (a := A) (predH1_mem R D H) B).trans
        (by change pD R (predH1 R D H) * predYR R D + ((0 : ℤ).negOnePow : ℤ) • (predH1 R D H * pD R (predYR R D)) = 0
            rw [pD_predH1, pD_predYR, zero_mul, mul_zero, smul_zero, add_zero])
    have hmc_H1 : ∀ i, isCIdx i = true → ∀ a, a.vert = 1 → pVal R (predH1 R D H) a i = 0 :=
      fun i hi a ha ↦ pVal_toAbq_noC_H1 R D H i hi ⟨a, by cases a <;> simp_all [PredIdx.vert, isCIdx]⟩
    have hmc_HX : ∀ i, isCIdx i = true → ∀ a, a.vert = 1 → pVal R (predH1 R D H * predXR R D) a i = 0 :=
      fun i hi _ _ ↦ by rw [pVal_predH1_mul_XR_eq]; cases i with | r1c _ | r0c _ => rfl | _ => simp at hi
    have hmc_HY : ∀ i, isCIdx i = true → ∀ a, a.vert = 1 → pVal R (predH1 R D H * predYR R D) a i = 0 :=
      fun i hi _ _ ↦ by rw [pVal_predH1_mul_YR_eq]; cases i with | r1c _ | r0c _ => rfl | _ => simp at hi
    have hsub_s : ∀ (a : AbqIdx) (x : (vAlg R).A),
        ∑ i : AbqIdx, (if i.1 = a.1 then x else 0) * p1PredDelta R D i.1 l.1 = x * p1PredDelta R D a.1 l.1 :=
      fun a x ↦ by
        rw [Finset.sum_eq_single a (fun i _ hi ↦ by rw [ite_eq_right (fun h ↦ hi (Subtype.ext h)), zero_mul]) (by simp),
            ite_eq_left rfl]
    cases j
    · -- p0
      rw [sum_p2Idx]; dsimp only [p2Data, p2Delta, h2Phi, P2Idx.deg, predAbqData, quotBy, p1PredData]
      rw [hsub_s ⟨.p0, by decide⟩]
      have hd0 : p1PredDelta R D .p0 l.1 = 0 := by cases l.1 <;> rfl
      rw [hd0, mul_zero]; split_ifs <;> simp [vd_zero, eV_d]
    · -- p1r
      rw [sum_p2Idx]; dsimp only [p2Data, p2Delta, h2Phi, P2Idx.deg, predAbqData, quotBy, p1PredData]
      rw [hsub_s ⟨.p1r, by decide⟩]
      rcases l with ⟨l, hl⟩; cases l <;> simp [p1PredDelta, vd_zero, eV_d, np_1,
        show eV R 0 * p1V R (yP R) = p1V R (yP R) from (VSpec.ofC0 (c0_yP R)).left,
        show p1V R (yP R) * eV R 1 = p1V R (yP R) from (VSpec.ofC0 (c0_yP R)).right,
        show eV R 0 * p1V R (xP R) = p1V R (xP R) from (VSpec.ofC0 (c0_xP R)).left,
        show p1V R (xP R) * eV R 1 = p1V R (xP R) from (VSpec.ofC0 (c0_xP R)).right]
    · -- p1x
      rw [sum_p2Idx]; dsimp only [p2Data, p2Delta, h2Phi, P2Idx.deg, predAbqData, quotBy, p1PredData]
      rw [hsub_s ⟨.p1x, by decide⟩]
      cases l.1 <;> simp [p1PredDelta, vd_zero, eV_d]
    · -- p1y
      rw [sum_p2Idx]; dsimp only [p2Data, p2Delta, h2Phi, P2Idx.deg, predAbqData, quotBy, p1PredData]
      rw [hsub_s ⟨.p1y, by decide⟩]
      cases l.1 <;> simp [p1PredDelta, vd_zero, eV_d]
    · -- q0r
      have h := hcl0 _ (predH1_mem R D H) (pD_predH1 R D H) hmc_H1 .p1r rfl
      rw [sum_predIdx] at h; rw [sum_p2Idx]
      simpa [p2Data, p2Delta, h2Phi, p1PredDelta, predAbqData, quotBy, p1PredData] using h
    · -- q0x
      have h := hcl0 _ (predH1_mem R D H) (pD_predH1 R D H) hmc_H1 .p1x rfl
      rw [sum_predIdx] at h; rw [sum_p2Idx]
      simpa [p2Data, p2Delta, h2Phi, p1PredDelta, predAbqData, quotBy, p1PredData] using h
    · -- q0y
      have h := hcl0 _ (predH1_mem R D H) (pD_predH1 R D H) hmc_H1 .p1y rfl
      rw [sum_predIdx] at h; rw [sum_p2Idx]
      simpa [p2Data, p2Delta, h2Phi, p1PredDelta, predAbqData, quotBy, p1PredData] using h
    · -- q1p0
      have h0 := congrArg (fun X ↦ pVal R X .p0 l.1) (pD_predH0 R D H)
      change TwistEnd.val (p1PredData R D) (TwistEnd.dLin (p1PredData R D) (predH0 R D)) .p0 l.1 = _ at h0
      rw [TwistEnd.val_dLin_homog (p1PredData R D) (predH0_mem R D) .p0 l.1] at h0
      change (∑ i : PredIdx, p1PredDelta R D .p0 i * pVal R (predH0 R D) i l.1) +
        ((0 : ℤ).negOnePow : ℤ) • (vAlg R).d (pVal R (predH0 R D) .p0 l.1) -
        ((-1 : ℤ).negOnePow : ℤ) • (∑ i : PredIdx, pVal R (predH0 R D) .p0 i * p1PredDelta R D i l.1) =
        pVal R (predYP R D * predH1 R D H * predXR R D) .p0 l.1 -
        pVal R (predXP R D * predH1 R D H * predYR R D) .p0 l.1 at h0
      have hR : ∑ i : AbqIdx, pVal R (predH0 R D) .p0 i.1 * p1PredDelta R D i.1 l.1 =
          ∑ i : PredIdx, pVal R (predH0 R D) .p0 i * p1PredDelta R D i l.1 :=
        (sum_subtype_of_zero _ (fun i : PredIdx ↦ pVal R (predH0 R D) .p0 i * p1PredDelta R D i l.1) fun i hi ↦ by rw [pVal_toAbq_noC_H0 R D i (by simpa using hi) ⟨.p0, by decide⟩, zero_mul]).symm
      have hL0 : ∑ i : PredIdx, p1PredDelta R D .p0 i * pVal R (predH0 R D) i l.1 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by cases i <;> exact zero_mul _
      have hY : pVal R (predYP R D * predH1 R D H * predXR R D) .p0 l.1 =
          pVal R (predH1 R D H * predXR R D) .p1y l.1 := by
        rw [mul_assoc]; change ∑ i, pVal R (predYP R D) .p0 i * pVal R (predH1 R D H * predXR R D) i l.1 = _
        rw [Finset.sum_eq_single .p1y (fun i _ hi ↦ by rw [pVal_predYP, ite_eq_right (fun ⟨_, h⟩ ↦ hi h), zero_mul]) (by simp),
            pVal_predYP, ite_eq_left ⟨rfl, rfl⟩]; exact ((predH1 R D H * predXR R D).cut .p1y l.1).1
      have hX : pVal R (predXP R D * predH1 R D H * predYR R D) .p0 l.1 =
          pVal R (predH1 R D H * predYR R D) .p1x l.1 := by
        rw [mul_assoc]; change ∑ i, pVal R (predXP R D) .p0 i * pVal R (predH1 R D H * predYR R D) i l.1 = _
        rw [Finset.sum_eq_single .p1x (fun i _ hi ↦ by rw [pVal_predXP, ite_eq_right (fun ⟨_, h⟩ ↦ hi h), zero_mul]) (by simp),
            pVal_predXP, ite_eq_left ⟨rfl, rfl⟩]; exact ((predH1 R D H * predYR R D).cut .p1x l.1).1
      change _ = ∑ i : AbqIdx, pVal R (predH0 R D) .p0 i.1 * p1PredDelta R D i.1 l.1
      rw [hR, sum_p2Idx]
      rw [hL0, zero_add, np_0, np_m1, one_zsmul, neg_one_zsmul, sub_neg_eq_add] at h0
      have hd0 := eq_sub_of_add_eq h0
      simp only [p2Data, p2Delta, h2Phi, zero_mul, zero_add, add_zero, neg_mul]
      change eV R 1 * pVal R (predH1 R D H * predXR R D) .p1y l.1 +
          -(eV R 1 * pVal R (predH1 R D H * predYR R D) .p1x l.1) +
          ((1 : ℤ).negOnePow : ℤ) • (vAlg R).d (pVal R (predH0 R D) .p0 l.1) = _
      rw [show eV R 1 * pVal R (predH1 R D H * predXR R D) .p1y l.1 = _ from ((predH1 R D H * predXR R D).cut .p1y l.1).1,
          show eV R 1 * pVal R (predH1 R D H * predYR R D) .p1x l.1 = _ from ((predH1 R D H * predYR R D).cut .p1x l.1).1,
          np_1, neg_one_zsmul, hd0, hY, hX]
      exact (fun {G : Type} [AddCommGroup G] (a b c : G) ↦ (by abel : a + -b + -(a - b - c) = c)) _ _ _
    · -- q1rx
      have h := hcl0 _ hHX_m hHX_d hmc_HX .p1r rfl
      rw [sum_predIdx] at h; rw [sum_p2Idx]
      simpa [p2Data, p2Delta, h2Phi, p1PredDelta, predAbqData, quotBy, p1PredData] using h
    · -- q1xx
      have h := hcl0 _ hHX_m hHX_d hmc_HX .p1x rfl
      rw [sum_predIdx] at h; rw [sum_p2Idx]
      simpa [p2Data, p2Delta, h2Phi, p1PredDelta, predAbqData, quotBy, p1PredData] using h
    · -- q1yx
      have h := hcl0 _ hHX_m hHX_d hmc_HX .p1y rfl
      rw [sum_predIdx] at h; rw [sum_p2Idx]
      simpa [p2Data, p2Delta, h2Phi, p1PredDelta, predAbqData, quotBy, p1PredData] using h
    · -- q1ry
      have h := hcl0 _ hHY_m hHY_d hmc_HY .p1r rfl
      rw [sum_predIdx] at h; rw [sum_p2Idx]
      simpa [p2Data, p2Delta, h2Phi, p1PredDelta, predAbqData, quotBy, p1PredData] using h
    · -- q1xy
      have h := hcl0 _ hHY_m hHY_d hmc_HY .p1x rfl
      rw [sum_predIdx] at h; rw [sum_p2Idx]
      simpa [p2Data, p2Delta, h2Phi, p1PredDelta, predAbqData, quotBy, p1PredData] using h
    · -- q1yy
      have h := hcl0 _ hHY_m hHY_d hmc_HY .p1y rfl
      rw [sum_predIdx] at h; rw [sum_p2Idx]
      simpa [p2Data, p2Delta, h2Phi, p1PredDelta, predAbqData, quotBy, p1PredData] using h

private lemma h2Map_phi (j : P2Idx) (i : AbqIdx) : (h2Map R D H).φ j i = h2Phi R D H j i := rfl

set_option maxHeartbeats 1600000 in
lemma h2Cone_v2_acyclic :
    IsAcyclic (cone (vertSliceMap (predAbqDelta_vert R D) (p2Delta_vert R)
      (h2Map R D H) (h2Phi_vert R D H) 2)) := by
  let C := cone (vertSliceMap (predAbqDelta_vert R D) (p2Delta_vert R) (h2Map R D H) (h2Phi_vert R D H) 2)
  let mk : Fin 3 ⊕ Fin 9 → { i : P2Idx // i.vert = 2 } ⊕ { i : AbqIdx // i.1.vert = 2 }
    | .inl 0 => .inl ⟨.q0r, rfl⟩ | .inl 1 => .inl ⟨.q0x, rfl⟩ | .inl 2 => .inr ⟨⟨.r0a 0, by decide⟩, rfl⟩
    | .inr 0 => .inl ⟨.q0y, rfl⟩ | .inr 1 => .inr ⟨⟨.r0a 1, by decide⟩, rfl⟩
    | .inr 2 => .inr ⟨⟨.r0b 0, by decide⟩, rfl⟩ | .inr 3 => .inr ⟨⟨.r0b 1, by decide⟩, rfl⟩
    | .inr 4 => .inr ⟨⟨.r0q 0, by decide⟩, rfl⟩ | .inr 5 => .inr ⟨⟨.r0q 1, by decide⟩, rfl⟩
    | .inr 6 => .inr ⟨⟨.r0q 2, by decide⟩, rfl⟩ | .inr 7 => .inr ⟨⟨.r0qr 0, by decide⟩, rfl⟩
    | .inr 8 => .inr ⟨⟨.r0qr 1, by decide⟩, rfl⟩
  let e : Fin 3 ⊕ Fin 9 ≃ _ :=
    { toFun := mk
      invFun := fun
        | .inl ⟨.q0r, _⟩ => .inl 0 | .inl ⟨.q0x, _⟩ => .inl 1 | .inl ⟨.q0y, _⟩ => .inr 0
        | .inl ⟨_, _⟩ => .inl 0
        | .inr ⟨⟨.r0a 0, _⟩, _⟩ => .inl 2 | .inr ⟨⟨.r0a 1, _⟩, _⟩ => .inr 1
        | .inr ⟨⟨.r0b 0, _⟩, _⟩ => .inr 2 | .inr ⟨⟨.r0b 1, _⟩, _⟩ => .inr 3
        | .inr ⟨⟨.r0q 0, _⟩, _⟩ => .inr 4 | .inr ⟨⟨.r0q 1, _⟩, _⟩ => .inr 5
        | .inr ⟨⟨.r0q 2, _⟩, _⟩ => .inr 6 | .inr ⟨⟨.r0qr 0, _⟩, _⟩ => .inr 7
        | .inr ⟨⟨.r0qr 1, _⟩, _⟩ => .inr 8
        | .inr _ => .inl 0
      left_inv := fun x ↦ by rcases x with k | k <;> fin_cases k <;> rfl
      right_inv := fun
        | .inl ⟨j, hj⟩ => by cases j <;> first | rfl | exact absurd hj (by decide)
        | .inr ⟨⟨i, hi⟩, hv⟩ => by cases i with
          | r0a k | r0b k | r0qr k => fin_cases k <;> rfl
          | r0q k => fin_cases k <;> rfl
          | r0c _ => exact absurd rfl hi
          | _ => simp [PredIdx.vert] at hv }
  refine isAcyclic_of_reindex_p e (isAcyclic_of_split _ (fun x ↦ x.isLeft = true) ?_ ?_ ?_)
  · rintro (j | j) (i | i) hi hj
    · exact absurd rfl hj
    · exact absurd hi (by simp)
    · fin_cases j <;> fin_cases i <;>
        first | rfl | exact neg_zero | (exact pVal_predH1_eq R .p1y (by simp) (.r0a 0)) |
          (change -p1PredDelta R D _ (.r0a 0) = 0; exact neg_zero)
    · exact absurd hi (by simp)
  · refine isAcyclic_of_reindex_p
      { toFun := fun k ↦ ⟨.inl k, rfl⟩
        invFun := fun | ⟨.inl k, _⟩ => k | ⟨.inr _, h⟩ => nomatch h
        left_inv := fun _ ↦ rfl, right_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, h⟩ => nomatch h } ?_
    exact isAcyclic_of_congr (fun k ↦ by fin_cases k <;> rfl) (fun k ↦ by fin_cases k <;> rfl)
      (fun j i ↦ by
        fin_cases j <;> fin_cases i <;>
          first | rfl | exact neg_zero.symm |
            (exact (pVal_predH1_eq R .p1r (by simp) (.r0a 0)).symm) |
            (exact (pVal_predH1_eq R .p1x (by simp) (.r0a 0)).symm))
      (p0ZeroV_acyclic_p R)
  · refine isAcyclic_of_reindex_p
      { toFun := fun k ↦ ⟨.inr k, Bool.noConfusion⟩
        invFun := fun | ⟨.inr k, _⟩ => k | ⟨.inl _, h⟩ => nomatch h rfl
        left_inv := fun _ ↦ rfl, right_inv := fun | ⟨.inr _, _⟩ => rfl | ⟨.inl _, h⟩ => nomatch h rfl } ?_
    have hpy : ∀ i : PredIdx, pVal R (predH1 R D H) .p1y i = match i with
      | .r0a 1 => p1V R (pa0 R) | .r0b 0 => p1V R (pb0 R) | .r0b 1 => p1V R (pb1 R)
      | .r0q k => predH1Qy R D H k | .r0qr k => predH1RRy R D H k | _ => 0 :=
      fun i ↦ (pVal_predH1_eq R (D := D) (H := H) .p1y (Or.inr (Or.inr rfl)) i).trans (by
        cases i <;> first | rfl | (rename_i k; fin_cases k <;> rfl))
    let ε : Fin 9 → ℤˣ := fun k ↦ if k.1 = 0 then -1 else 1
    exact isAcyclic_of_congr
      (T₁ := changeSign (shift (predS9Data R D H) (-1)) ε)
      (fun k ↦ by fin_cases k <;> rfl) (fun k ↦ by fin_cases k <;> rfl)
      (fun j i ↦ by
        rcases j with ⟨jn, hjn⟩; rcases i with ⟨in_, hin_⟩
        interval_cases jn
        · interval_cases in_ <;>
            simp only [changeSign, shift, ε, p1V_predS9_delta, np_m1, Fin.val_mk, Nat.reduceEqDiff,
              ↓reduceIte, Units.val_mul, Units.val_one, Units.val_neg, mul_one, mul_neg,
              one_zsmul, neg_one_zsmul, smul_zero, neg_neg, neg_zero]
          · rfl
          · exact show p1V R (pa0 R) = pVal R (predH1 R D H) .p1y (.r0a 1) from (hpy (.r0a 1)).symm
          · exact show p1V R (pb0 R) = pVal R (predH1 R D H) .p1y (.r0b 0) from (hpy (.r0b 0)).symm
          · exact show p1V R (pb1 R) = pVal R (predH1 R D H) .p1y (.r0b 1) from (hpy (.r0b 1)).symm
          · exact show predH1Qy R D H 0 = pVal R (predH1 R D H) .p1y (.r0q 0) from (hpy (.r0q 0)).symm
          · exact show predH1Qy R D H 1 = pVal R (predH1 R D H) .p1y (.r0q 1) from (hpy (.r0q 1)).symm
          · exact show predH1Qy R D H 2 = pVal R (predH1 R D H) .p1y (.r0q 2) from (hpy (.r0q 2)).symm
          · exact show predH1RRy R D H 0 = pVal R (predH1 R D H) .p1y (.r0qr 0) from (hpy (.r0qr 0)).symm
          · exact show predH1RRy R D H 1 = pVal R (predH1 R D H) .p1y (.r0qr 1) from (hpy (.r0qr 1)).symm
        all_goals
          interval_cases in_ <;>
            simp only [changeSign, shift, ε, p1V_predS9_delta, np_m1, Nat.reduceEqDiff, ↓reduceIte,
              Units.val_mul, Units.val_one, Units.val_neg, mul_one, mul_neg,
              one_zsmul, neg_one_zsmul, smul_zero, neg_neg, neg_zero] <;>
            first | rfl | exact neg_zero.symm |
              (change _ = -p1PredDelta R D _ _; simp only [p1PredDelta, qR0S, qR0R, predQ0, predQ1,
                Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
                p1V_mul, mul_neg, neg_neg]))
      (isAcyclic_changeSign ε (isAcyclic_shift (-1) (predS9_acyclic R D H)))

set_option maxHeartbeats 2400000 in
lemma h2Cone_v3_acyclic :
    IsAcyclic (cone (vertSliceMap (predAbqDelta_vert R D) (p2Delta_vert R)
      (h2Map R D H) (h2Phi_vert R D H) 3)) := by
  let mk : Fin 8 ⊕ Fin 8 → { i : P2Idx // i.vert = 3 } ⊕ { i : AbqIdx // i.1.vert = 3 }
    | .inl 0 => .inl ⟨.q1p0, rfl⟩ | .inl 1 => .inl ⟨.q1rx, rfl⟩
    | .inl 2 => .inl ⟨.q1xx, rfl⟩ | .inl 3 => .inl ⟨.q1yx, rfl⟩
    | .inl 4 => .inl ⟨.q1ry, rfl⟩ | .inl 5 => .inl ⟨.q1xy, rfl⟩
    | .inl 6 => .inr ⟨⟨.r1a 0, by decide⟩, rfl⟩ | .inl 7 => .inr ⟨⟨.r1a 1, by decide⟩, rfl⟩
    | .inr 0 => .inl ⟨.q1yy, rfl⟩ | .inr 1 => .inr ⟨⟨.r1a 2, by decide⟩, rfl⟩
    | .inr 2 => .inr ⟨⟨.r1b 0, by decide⟩, rfl⟩ | .inr 3 => .inr ⟨⟨.r1b 1, by decide⟩, rfl⟩
    | .inr 4 => .inr ⟨⟨.r1b 2, by decide⟩, rfl⟩ | .inr 5 => .inr ⟨⟨.r1qx, by decide⟩, rfl⟩
    | .inr 6 => .inr ⟨⟨.r1qy, by decide⟩, rfl⟩ | .inr 7 => .inr ⟨⟨.r1qr, by decide⟩, rfl⟩
  let e : Fin 8 ⊕ Fin 8 ≃ _ :=
    { toFun := mk
      invFun := fun
        | .inl ⟨.q1p0, _⟩ => .inl 0 | .inl ⟨.q1rx, _⟩ => .inl 1 | .inl ⟨.q1xx, _⟩ => .inl 2
        | .inl ⟨.q1yx, _⟩ => .inl 3 | .inl ⟨.q1ry, _⟩ => .inl 4 | .inl ⟨.q1xy, _⟩ => .inl 5
        | .inl ⟨.q1yy, _⟩ => .inr 0
        | .inl _ => .inl 0
        | .inr ⟨⟨.r1a 0, _⟩, _⟩ => .inl 6 | .inr ⟨⟨.r1a 1, _⟩, _⟩ => .inl 7
        | .inr ⟨⟨.r1a 2, _⟩, _⟩ => .inr 1 | .inr ⟨⟨.r1b 0, _⟩, _⟩ => .inr 2
        | .inr ⟨⟨.r1b 1, _⟩, _⟩ => .inr 3 | .inr ⟨⟨.r1b 2, _⟩, _⟩ => .inr 4
        | .inr ⟨⟨.r1qx, _⟩, _⟩ => .inr 5 | .inr ⟨⟨.r1qy, _⟩, _⟩ => .inr 6
        | .inr ⟨⟨.r1qr, _⟩, _⟩ => .inr 7
        | .inr _ => .inl 0
      left_inv := fun x ↦ by rcases x with k | k <;> fin_cases k <;> rfl
      right_inv := fun
        | .inl ⟨j, hj⟩ => by cases j <;> first | rfl | exact absurd hj (by decide)
        | .inr ⟨⟨i, hi⟩, hv⟩ => by cases i with
          | r1a k | r1b k => fin_cases k <;> rfl
          | r1qx | r1qy | r1qr => rfl
          | r1c _ => exact absurd rfl hi
          | _ => simp [PredIdx.vert] at hv }
  refine isAcyclic_of_reindex_p e (isAcyclic_of_split _ (fun x ↦ x.isLeft = true) ?_ ?_ ?_)
  · rintro (j | j) (i | i) hi hj
    · exact absurd rfl hj
    · exact absurd hi (by simp)
    · fin_cases j <;> fin_cases i <;>
        first | rfl | exact neg_zero |
          (change pVal R (predH1 R D H * predYR R D) .p1y _ = 0; rw [pVal_predH1_mul_YR_eq];
           first | rfl | exact pVal_predH1_eq R .p1y (by simp) _) |
          (change -p1PredDelta R D _ _ = 0; exact neg_zero)
    · exact absurd hi (by simp)
  · -- Subcomplex `Q₈` (8 gens): eliminate `(0, 3) = (q1p0, q1yx)`, then split `2 × P0Zero`.
    let eQ : (Fin 3 ⊕ Fin 3) ⊕ (Unit ⊕ Unit) ≃ { x : Fin 8 ⊕ Fin 8 // x.isLeft = true } :=
      { toFun := fun
          | .inl (.inl 0) => ⟨.inl 1, rfl⟩ | .inl (.inl 1) => ⟨.inl 2, rfl⟩ | .inl (.inl 2) => ⟨.inl 6, rfl⟩
          | .inl (.inr 0) => ⟨.inl 4, rfl⟩ | .inl (.inr 1) => ⟨.inl 5, rfl⟩ | .inl (.inr 2) => ⟨.inl 7, rfl⟩
          | .inr (.inl ()) => ⟨.inl 0, rfl⟩ | .inr (.inr ()) => ⟨.inl 3, rfl⟩
        invFun := fun
          | ⟨.inl 0, _⟩ => .inr (.inl ()) | ⟨.inl 1, _⟩ => .inl (.inl 0) | ⟨.inl 2, _⟩ => .inl (.inl 1)
          | ⟨.inl 3, _⟩ => .inr (.inr ()) | ⟨.inl 4, _⟩ => .inl (.inr 0) | ⟨.inl 5, _⟩ => .inl (.inr 1)
          | ⟨.inl 6, _⟩ => .inl (.inl 2) | ⟨.inl 7, _⟩ => .inl (.inr 2)
          | ⟨.inr _, h⟩ => nomatch h
        left_inv := fun x ↦ by rcases x with (a | a) | (⟨⟩ | ⟨⟩) <;> first | (fin_cases a <;> rfl) | rfl
        right_inv := fun x ↦ by rcases x with ⟨k | _, h⟩ <;> first | (fin_cases k <;> rfl) | exact nomatch h }
    refine isAcyclic_of_reindex_p eQ ?_
    let C3 := cone (vertSliceMap (predAbqDelta_vert R D) (p2Delta_vert R) (h2Map R D H) (h2Phi_vert R D H) 3)
    let Q8 : Data (vAlg R) ((Fin 3 ⊕ Fin 3) ⊕ (Unit ⊕ Unit)) :=
      reindex (subBy (reindex C3 e) (fun x ↦ x.isLeft = true) (fun j i hi hj ↦ by
        rcases j with j | j <;> rcases i with i | i
        · exact absurd rfl hj
        · exact absurd hi (by simp)
        · fin_cases j <;> fin_cases i <;>
            first | rfl | exact neg_zero |
              (change pVal R (predH1 R D H * predYR R D) .p1y _ = 0; rw [pVal_predH1_mul_YR_eq];
               first | rfl | exact pVal_predH1_eq R .p1y (by simp) _) |
              (change -p1PredDelta R D _ _ = 0; exact neg_zero)
        · exact absurd hi (by simp))) eQ
    have h0r : ∀ i : Fin 3 ⊕ Fin 3, Q8.δ (.inr (.inl ())) (.inl i) = if i = .inr 1 then -eV R 1 else 0 := by
      rintro (i | i) <;> fin_cases i <;> first | rfl | (change pVal R (predH0 R D) .p0 _ = 0; simp [pVal_predH0_eq])
    have hc3 : ∀ j : Fin 3 ⊕ Fin 3, Q8.δ (.inl j) (.inr (.inr ())) = if j = .inl 0 then -p1V R (xP R) else 0 := by
      rintro (j | j) <;> fin_cases j <;> rfl
    refine (isAcyclic_of_gaussian_unit Q8 (.inr (.inl ())) (.inr (.inr ()))
      (by decide) rfl rfl rfl rfl rfl 1 (one_zsmul _).symm).mpr ?_
    let e6 : Fin 3 ⊕ Fin 3 ≃ { x : (Fin 3 ⊕ Fin 3) ⊕ (Unit ⊕ Unit) // x ≠ .inr (.inl ()) ∧ x ≠ .inr (.inr ()) } :=
      { toFun := fun k ↦ ⟨.inl k, by simp, by simp⟩
        invFun := fun | ⟨.inl k, _⟩ => k | ⟨.inr _, _⟩ => .inl 0
        left_inv := fun _ ↦ rfl
        right_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr (.inl ()), h, _⟩ => nomatch h rfl | ⟨.inr (.inr ()), _, h⟩ => nomatch h rfl }
    refine isAcyclic_of_reindex_p e6 (isAcyclic_of_split _ (fun x ↦ x.isLeft = true) ?_ ?_ ?_)
    · rintro (j | j) (i | i) hi hj
      · exact absurd rfl hj
      · exact absurd hi (by simp)
      · change Q8.δ (.inl (.inr j)) (.inl (.inl i)) -
            Q8.δ (.inl (.inr j)) (.inr (.inr ())) * _ * Q8.δ (.inr (.inl ())) (.inl (.inl i)) = 0
        rw [hc3 (.inr j), ite_eq_right (fun h ↦ by cases h), zero_mul, zero_mul, sub_zero]
        fin_cases j <;> fin_cases i <;>
          first | rfl | exact neg_zero | (change pVal R (predH1 R D H * predYR R D) _ (.r1a 0) = 0; rw [pVal_predH1_mul_YR_eq]; rfl)
      · exact absurd hi (by simp)
    · refine isAcyclic_of_reindex_p
        { toFun := fun k ↦ ⟨.inl k, rfl⟩
          invFun := fun | ⟨.inl k, _⟩ => k | ⟨.inr _, h⟩ => nomatch h
          left_inv := fun _ ↦ rfl, right_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, h⟩ => nomatch h } ?_
      exact isAcyclic_of_congr (fun k ↦ by fin_cases k <;> rfl) (fun k ↦ by fin_cases k <;> rfl)
        (fun j i ↦ by
          symm; change Q8.δ (.inl (.inl j)) (.inl (.inl i)) - _ * Q8.δ (.inr (.inl ())) (.inl (.inl i)) = _
          rw [h0r (.inl i), ite_eq_right (fun h ↦ by cases h), mul_zero, sub_zero]
          fin_cases j <;> fin_cases i <;> first | rfl | exact neg_zero |
            (change pVal R (predH1 R D H * predXR R D) _ (.r1a 0) = _;
             rw [pVal_predH1_mul_XR_eq, pVal_predH1_eq R _ (by simp)]; rfl))
        (p0ZeroV_acyclic_p R)
    · refine isAcyclic_of_reindex_p
        { toFun := fun k ↦ ⟨.inr k, Bool.noConfusion⟩
          invFun := fun | ⟨.inr k, _⟩ => k | ⟨.inl _, h⟩ => nomatch h rfl
          left_inv := fun _ ↦ rfl, right_inv := fun | ⟨.inr _, _⟩ => rfl | ⟨.inl _, h⟩ => nomatch h rfl } ?_
      exact isAcyclic_of_congr (fun k ↦ by fin_cases k <;> rfl) (fun k ↦ by fin_cases k <;> rfl)
        (fun j i ↦ by
          symm; change Q8.δ (.inl (.inr j)) (.inl (.inr i)) - Q8.δ (.inl (.inr j)) (.inr (.inr ())) * _ * _ = _
          rw [hc3 (.inr j), ite_eq_right (fun h ↦ by cases h), zero_mul, zero_mul, sub_zero]
          fin_cases j <;> fin_cases i <;> first | rfl | exact neg_zero |
            (change pVal R (predH1 R D H * predYR R D) _ (.r1a 1) = _;
             rw [pVal_predH1_mul_YR_eq, pVal_predH1_eq R _ (by simp)]; rfl))
        (p0ZeroV_acyclic_p R)
  · -- Quotient `S₈` (8 gens): `changeSign (shift (predS8Data R D H) (-1)) ![-1, 1, ..., 1]`.
    refine isAcyclic_of_reindex_p
      { toFun := fun k ↦ ⟨.inr k, Bool.noConfusion⟩
        invFun := fun | ⟨.inr k, _⟩ => k | ⟨.inl _, h⟩ => nomatch h rfl
        left_inv := fun _ ↦ rfl, right_inv := fun | ⟨.inr _, _⟩ => rfl | ⟨.inl _, h⟩ => nomatch h rfl } ?_
    have hpy : ∀ i : PredIdx, pVal R (predH1 R D H) .p1y i = match i with
      | .r0a 1 => p1V R (pa0 R) | .r0b 0 => p1V R (pb0 R) | .r0b 1 => p1V R (pb1 R)
      | .r0q k => predH1Qy R D H k | .r0qr k => predH1RRy R D H k | _ => 0 :=
      fun i ↦ (pVal_predH1_eq R (D := D) (H := H) .p1y (Or.inr (Or.inr rfl)) i).trans (by
        cases i <;> first | rfl | (rename_i k; fin_cases k <;> rfl))
    let ε : Fin 8 → ℤˣ := fun k ↦ if k.1 = 0 then -1 else 1
    exact isAcyclic_of_congr
      (T₁ := changeSign (shift (predS8Data R D H) (-1)) ε)
      (fun k ↦ by fin_cases k <;> rfl) (fun k ↦ by fin_cases k <;> rfl)
      (fun j i ↦ by
        rcases j with ⟨jn, hjn⟩; rcases i with ⟨in_, hin_⟩
        interval_cases jn
        · interval_cases in_ <;>
            simp only [changeSign, shift, ε, p1V_predS8_delta, np_m1, Fin.val_mk, Nat.reduceEqDiff,
              ↓reduceIte, Units.val_mul, Units.val_one, Units.val_neg, mul_one, mul_neg,
              one_zsmul, neg_one_zsmul, smul_zero, neg_neg, neg_zero]
          · rfl
          · exact show p1V R (pa0 R) = pVal R (predH1 R D H * predYR R D) .p1y (.r1a 2) from
              ((pVal_predH1_mul_YR_eq R (D := D) (H := H) .p1y (.r1a 2)).trans (hpy (.r0a 1))).symm
          · exact show 0 = pVal R (predH1 R D H * predYR R D) .p1y (.r1b 0) from
              (pVal_predH1_mul_YR_eq R (D := D) (H := H) .p1y (.r1b 0)).symm
          · exact show p1V R (pb0 R) = pVal R (predH1 R D H * predYR R D) .p1y (.r1b 1) from
              ((pVal_predH1_mul_YR_eq R (D := D) (H := H) .p1y (.r1b 1)).trans (hpy (.r0b 0))).symm
          · exact show p1V R (pb1 R) = pVal R (predH1 R D H * predYR R D) .p1y (.r1b 2) from
              ((pVal_predH1_mul_YR_eq R (D := D) (H := H) .p1y (.r1b 2)).trans (hpy (.r0b 1))).symm
          · exact show predH1Qy R D H 1 = pVal R (predH1 R D H * predYR R D) .p1y .r1qx from
              ((pVal_predH1_mul_YR_eq R (D := D) (H := H) .p1y .r1qx).trans (hpy (.r0q 1))).symm
          · exact show predH1Qy R D H 2 = pVal R (predH1 R D H * predYR R D) .p1y .r1qy from
              ((pVal_predH1_mul_YR_eq R (D := D) (H := H) .p1y .r1qy).trans (hpy (.r0q 2))).symm
          · exact show predH1RRy R D H 1 = pVal R (predH1 R D H * predYR R D) .p1y .r1qr from
              ((pVal_predH1_mul_YR_eq R (D := D) (H := H) .p1y .r1qr).trans (hpy (.r0qr 1))).symm
        all_goals
          interval_cases in_ <;>
            simp only [changeSign, shift, ε, p1V_predS8_delta, np_m1, Nat.reduceEqDiff, ↓reduceIte,
              Units.val_mul, Units.val_one, Units.val_neg, mul_one, mul_neg,
              one_zsmul, neg_one_zsmul, smul_zero, neg_neg, neg_zero] <;>
            first | rfl | exact neg_zero.symm |
              (change _ = -p1PredDelta R D _ _; simp only [p1PredDelta, predQ0, predQ1, p1V_mul, mul_neg, neg_neg]))
      (isAcyclic_changeSign ε (isAcyclic_shift (-1) (predS8_acyclic R D H)))

set_option maxHeartbeats 2400000 in
private lemma h2Map_comm (a c : Fin 12) (j : P2Idx) (l : AbqIdx)
    (hj : j.vert = rel3SlotVert a) (hl : l.1.vert = rel3SlotVert c) :
    ∑ i : P2Idx, p2V R ((p2Rel3SlotData R).mat a c) j i * h2Phi R D H i l =
    ∑ i : AbqIdx, h2Phi R D H j i * TwistEnd.val (predAbqData R D) ((predAbqRel3SlotData R D H).mat a c) i l := by
  have hXP_eq : ∀ (x : P2Idx) (y : AbqIdx),
      ∑ i : P2Idx, p2V R (p2XP R) x i * h2Phi R D H i y =
      ∑ i : AbqIdx, h2Phi R D H x i * pVal R (predXP R D) i.1 y.1 := fun x y ↦ by
    rw [Finset.sum_eq_single .p1x (fun i _ hi ↦ by
      rw [p2XP, p2S_val R .p0 .p1x x i rfl, ite_eq_right (fun ⟨_, h⟩ ↦ hi h), zero_mul]) (by simp)]
    rw [Finset.sum_eq_single ⟨.p0, by decide⟩ (fun i _ hi ↦ by
      rw [pVal_predXP, ite_eq_right (fun ⟨h, _⟩ ↦ hi (Subtype.ext h)), mul_zero]) (by simp)]
    rw [p2XP, p2S_val R .p0 .p1x x .p1x rfl, pVal_predXP]
    by_cases hx : x = .p0
    · subst hx; dsimp only [h2Phi]; simp only [true_and, ↓reduceIte, eV_idem]
    · have hxv : x.vert ≠ 0 := by cases x <;> first | exact absurd rfl hx | decide
      rw [h2Phi_vert R D H x ⟨.p0, by decide⟩ hxv, ite_eq_right (fun ⟨h, _⟩ ↦ hx h), zero_mul, zero_mul]
  have hYP_eq : ∀ (x : P2Idx) (y : AbqIdx),
      ∑ i : P2Idx, p2V R (p2YP R) x i * h2Phi R D H i y =
      ∑ i : AbqIdx, h2Phi R D H x i * pVal R (predYP R D) i.1 y.1 := fun x y ↦ by
    rw [Finset.sum_eq_single .p1y (fun i _ hi ↦ by
      rw [p2YP, p2S_val R .p0 .p1y x i rfl, ite_eq_right (fun ⟨_, h⟩ ↦ hi h), zero_mul]) (by simp)]
    rw [Finset.sum_eq_single ⟨.p0, by decide⟩ (fun i _ hi ↦ by
      rw [pVal_predYP, ite_eq_right (fun ⟨h, _⟩ ↦ hi (Subtype.ext h)), mul_zero]) (by simp)]
    rw [p2YP, p2S_val R .p0 .p1y x .p1y rfl, pVal_predYP]
    by_cases hx : x = .p0
    · subst hx; dsimp only [h2Phi]; simp only [true_and, ↓reduceIte, eV_idem]
    · have hxv : x.vert ≠ 0 := by cases x <;> first | exact absurd rfl hx | decide
      rw [h2Phi_vert R D H x ⟨.p0, by decide⟩ hxv, ite_eq_right (fun ⟨h, _⟩ ↦ hx h), zero_mul, zero_mul]
  have hH1_eq : ∀ (x : P2Idx) (y : AbqIdx),
      ∑ i : P2Idx, p2V R (p2H1 R) x i * h2Phi R D H i y =
      ∑ i : AbqIdx, h2Phi R D H x i * pVal R (predH1 R D H) i.1 y.1 := fun x y ↦ by
    have vH : ∀ u w, p2V R (p2H1 R) u w = match u, w with
        | .p1r, .q0r => eV R 0 | .p1x, .q0x | .p1y, .q0y => eV R 1 | _, _ => 0 := fun u w ↦ by
      unfold p2H1; change p2V R _ u w + p2V R _ u w + p2V R _ u w = _
      rw [p2S_val R .p1r .q0r u w rfl, p2S_val R .p1x .q0x u w rfl, p2S_val R .p1y .q0y u w rfl]
      cases u <;> cases w <;> simp
    have h1 : ∀ (a2 a1 : P2Idx) (p : PredIdx) (hp : ¬ isCIdx p = true),
        (∀ i, p2V R (p2H1 R) a2 i = if i = a1 then eV R p.base else 0) →
        (∀ i : AbqIdx, h2Phi R D H a2 i = if i.1 = p then eV R p.base else 0) →
        h2Phi R D H a1 y = pVal R (predH1 R D H) p y.1 →
        ∑ i : P2Idx, p2V R (p2H1 R) a2 i * h2Phi R D H i y =
        ∑ i : AbqIdx, h2Phi R D H a2 i * pVal R (predH1 R D H) i.1 y.1 := by
      intro a2 a1 p hp hL hR hv
      rw [Finset.sum_eq_single a1 (fun i _ hi ↦ by rw [hL i, ite_eq_right hi, zero_mul]) (by simp),
          Finset.sum_eq_single ⟨p, hp⟩ (fun i _ hi ↦ by rw [hR i, ite_eq_right (fun h ↦ hi (Subtype.ext h)), zero_mul]) (by simp),
          hL a1, hR ⟨p, hp⟩, ite_eq_left rfl, ite_eq_left rfl, hv]
    cases x
    case p1r => exact h1 .p1r .q0r .p1r (by decide) (fun i ↦ by rw [vH]; cases i <;> rfl) (fun _ ↦ rfl) rfl
    case p1x => exact h1 .p1x .q0x .p1x (by decide) (fun i ↦ by rw [vH]; cases i <;> rfl) (fun _ ↦ rfl) rfl
    case p1y => exact h1 .p1y .q0y .p1y (by decide) (fun i ↦ by rw [vH]; cases i <;> rfl) (fun _ ↦ rfl) rfl
    all_goals
      rw [Finset.sum_eq_zero (fun i _ ↦ by rw [vH]; cases i <;> exact zero_mul _),
          Finset.sum_eq_zero (fun i _ ↦ by
            by_cases hi : i.1.vert = 1
            · rw [h2Phi_vert R D H _ i (by rw [hi]; decide), zero_mul]
            · rw [pVal_predH1_cut R i.1 y.1 (Or.inl hi), mul_zero])]
  have hXR_eq : ∀ (x : P2Idx) (y : AbqIdx),
      ∑ i : P2Idx, p2V R (p2XR R) x i * h2Phi R D H i y =
      ∑ i : AbqIdx, h2Phi R D H x i * pVal R (predXR R D) i.1 y.1 := fun x y ↦ by
    have vX : ∀ u w, p2V R (p2XR R) u w = match u, w with
        | .q0r, .q1rx => eV R 0 | .q0x, .q1xx | .q0y, .q1yx => eV R 1 | _, _ => 0 := fun u w ↦ by
      unfold p2XR; change p2V R _ u w + p2V R _ u w + p2V R _ u w = _
      rw [p2S_val R .q0r .q1rx u w rfl, p2S_val R .q0x .q1xx u w rfl, p2S_val R .q0y .q1yx u w rfl]
      cases u <;> cases w <;> simp
    have h1 : ∀ (a2 a1 : P2Idx) (p : PredIdx),
        (∀ i, p2V R (p2XR R) a2 i = if i = a1 then eV R p.base else 0) →
        h2Phi R D H a1 y = pVal R (predH1 R D H * predXR R D) p y.1 →
        (∀ i : AbqIdx, h2Phi R D H a2 i = pVal R (predH1 R D H) p i.1) →
        (∀ i : PredIdx, isCIdx i = true → pVal R (predH1 R D H) p i = 0) →
        ∑ i : P2Idx, p2V R (p2XR R) a2 i * h2Phi R D H i y =
        ∑ i : AbqIdx, h2Phi R D H a2 i * pVal R (predXR R D) i.1 y.1 := by
      intro a2 a1 p hL hv hR hnc
      rw [Finset.sum_eq_single a1 (fun i _ hi ↦ by rw [hL i, ite_eq_right hi, zero_mul]) (by simp),
          hL a1, ite_eq_left rfl, hv,
          show eV R p.base * pVal R (predH1 R D H * predXR R D) p y.1 =
            pVal R (predH1 R D H * predXR R D) p y.1 from ((predH1 R D H * predXR R D).cut p y.1).1]
      symm
      refine (Finset.sum_congr rfl fun i _ ↦ by rw [hR i]).trans ?_
      have hsub := sum_subtype_of_zero (fun i : PredIdx ↦ ¬ isCIdx i = true)
        (fun i ↦ pVal R (predH1 R D H) p i * pVal R (predXR R D) i y.1)
        fun i hi ↦ by rw [hnc i (not_not.mp hi), zero_mul]
      exact hsub.symm
    cases x
    case q0r => exact h1 .q0r .q1rx .p1r (fun i ↦ by rw [vX]; cases i <;> rfl) rfl (fun _ ↦ rfl) (fun i hi ↦ pVal_toAbq_noC_H1 R D H i hi ⟨.p1r, by decide⟩)
    case q0x => exact h1 .q0x .q1xx .p1x (fun i ↦ by rw [vX]; cases i <;> rfl) rfl (fun _ ↦ rfl) (fun i hi ↦ pVal_toAbq_noC_H1 R D H i hi ⟨.p1x, by decide⟩)
    case q0y => exact h1 .q0y .q1yx .p1y (fun i ↦ by rw [vX]; cases i <;> rfl) rfl (fun _ ↦ rfl) (fun i hi ↦ pVal_toAbq_noC_H1 R D H i hi ⟨.p1y, by decide⟩)
    all_goals
      rw [Finset.sum_eq_zero (fun i _ ↦ by rw [vX]; cases i <;> exact zero_mul _),
          Finset.sum_eq_zero (fun i _ ↦ by
            by_cases hi : i.1.vert = 2
            · rw [h2Phi_vert R D H _ i (by rw [hi]; decide), zero_mul]
            · rw [pVal_predXR_cut R i.1 y.1 (Or.inl hi), mul_zero])]
  have hYR_eq : ∀ (x : P2Idx) (y : AbqIdx),
      ∑ i : P2Idx, p2V R (p2YR R) x i * h2Phi R D H i y =
      ∑ i : AbqIdx, h2Phi R D H x i * pVal R (predYR R D) i.1 y.1 := fun x y ↦ by
    have vY : ∀ u w, p2V R (p2YR R) u w = match u, w with
        | .q0r, .q1ry => eV R 0 | .q0x, .q1xy | .q0y, .q1yy => eV R 1 | _, _ => 0 := fun u w ↦ by
      unfold p2YR; change p2V R _ u w + p2V R _ u w + p2V R _ u w = _
      rw [p2S_val R .q0r .q1ry u w rfl, p2S_val R .q0x .q1xy u w rfl, p2S_val R .q0y .q1yy u w rfl]
      cases u <;> cases w <;> simp
    have h1 : ∀ (a2 a1 : P2Idx) (p : PredIdx),
        (∀ i, p2V R (p2YR R) a2 i = if i = a1 then eV R p.base else 0) →
        h2Phi R D H a1 y = pVal R (predH1 R D H * predYR R D) p y.1 →
        (∀ i : AbqIdx, h2Phi R D H a2 i = pVal R (predH1 R D H) p i.1) →
        (∀ i : PredIdx, isCIdx i = true → pVal R (predH1 R D H) p i = 0) →
        ∑ i : P2Idx, p2V R (p2YR R) a2 i * h2Phi R D H i y =
        ∑ i : AbqIdx, h2Phi R D H a2 i * pVal R (predYR R D) i.1 y.1 := by
      intro a2 a1 p hL hv hR hnc
      rw [Finset.sum_eq_single a1 (fun i _ hi ↦ by rw [hL i, ite_eq_right hi, zero_mul]) (by simp),
          hL a1, ite_eq_left rfl, hv,
          show eV R p.base * pVal R (predH1 R D H * predYR R D) p y.1 =
            pVal R (predH1 R D H * predYR R D) p y.1 from ((predH1 R D H * predYR R D).cut p y.1).1]
      symm
      refine (Finset.sum_congr rfl fun i _ ↦ by rw [hR i]).trans ?_
      have hsub := sum_subtype_of_zero (fun i : PredIdx ↦ ¬ isCIdx i = true)
        (fun i ↦ pVal R (predH1 R D H) p i * pVal R (predYR R D) i y.1)
        fun i hi ↦ by rw [hnc i (not_not.mp hi), zero_mul]
      exact hsub.symm
    cases x
    case q0r => exact h1 .q0r .q1ry .p1r (fun i ↦ by rw [vY]; cases i <;> rfl) rfl (fun _ ↦ rfl) (fun i hi ↦ pVal_toAbq_noC_H1 R D H i hi ⟨.p1r, by decide⟩)
    case q0x => exact h1 .q0x .q1xy .p1x (fun i ↦ by rw [vY]; cases i <;> rfl) rfl (fun _ ↦ rfl) (fun i hi ↦ pVal_toAbq_noC_H1 R D H i hi ⟨.p1x, by decide⟩)
    case q0y => exact h1 .q0y .q1yy .p1y (fun i ↦ by rw [vY]; cases i <;> rfl) rfl (fun _ ↦ rfl) (fun i hi ↦ pVal_toAbq_noC_H1 R D H i hi ⟨.p1y, by decide⟩)
    all_goals
      rw [Finset.sum_eq_zero (fun i _ ↦ by rw [vY]; cases i <;> exact zero_mul _),
          Finset.sum_eq_zero (fun i _ ↦ by
            by_cases hi : i.1.vert = 2
            · rw [h2Phi_vert R D H _ i (by rw [hi]; decide), zero_mul]
            · rw [pVal_predYR_cut R i.1 y.1 (Or.inl hi), mul_zero])]
  have hH0_eq : ∀ (x : P2Idx) (y : AbqIdx),
      ∑ i : P2Idx, p2V R (p2H0 R) x i * h2Phi R D H i y =
      ∑ i : AbqIdx, h2Phi R D H x i * pVal R (predH0 R D) i.1 y.1 := fun x y ↦ by
    rw [Finset.sum_eq_single .q1p0 (fun i _ hi ↦ by
      rw [p2H0, p2S_val R .p0 .q1p0 x i rfl, ite_eq_right (fun ⟨_, h⟩ ↦ hi h), zero_mul]) (by simp)]
    rw [Finset.sum_eq_single ⟨.p0, by decide⟩ (fun i _ hi ↦ by
      rw [pVal_predH0_eq, ite_eq_right (fun h ↦ hi (Subtype.ext h)), mul_zero]) (by simp)]
    rw [p2H0, p2S_val R .p0 .q1p0 x .q1p0 rfl]
    by_cases hx : x = .p0
    · subst hx; simp [h2Phi, eV_idem]
    · have hxv : x.vert ≠ 0 := by cases x <;> first | exact absurd rfl hx | decide
      rw [h2Phi_vert R D H x ⟨.p0, by decide⟩ hxv, ite_eq_right (fun ⟨h, _⟩ ↦ hx h), zero_mul, zero_mul]
  have hmul : ∀ (A2 B2 : P2Mat R) (A1 B1 : TwistEnd.Mat (predAbqData R D)),
      (∀ x y, ∑ i : P2Idx, p2V R A2 x i * h2Phi R D H i y = ∑ i : AbqIdx, h2Phi R D H x i * TwistEnd.val _ A1 i y) →
      (∀ x y, ∑ i : P2Idx, p2V R B2 x i * h2Phi R D H i y = ∑ i : AbqIdx, h2Phi R D H x i * TwistEnd.val _ B1 i y) →
      ∀ x y, ∑ i : P2Idx, p2V R (A2 * B2) x i * h2Phi R D H i y =
             ∑ i : AbqIdx, h2Phi R D H x i * TwistEnd.val _ (A1 * B1) i y := by
    intro A2 B2 A1 B1 hA hB x y
    change ∑ i, (∑ m, p2V R A2 x m * p2V R B2 m i) * h2Phi R D H i y =
           ∑ i, h2Phi R D H x i * (∑ m, TwistEnd.val _ A1 i m * TwistEnd.val _ B1 m y)
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    calc ∑ m, ∑ i, p2V R A2 x m * (p2V R B2 m i * h2Phi R D H i y)
        = ∑ m, p2V R A2 x m * (∑ i, p2V R B2 m i * h2Phi R D H i y) :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ m, p2V R A2 x m * (∑ i, h2Phi R D H m i * TwistEnd.val _ B1 i y) :=
          Finset.sum_congr rfl fun m _ ↦ congrArg _ (hB m y)
      _ = ∑ i, (∑ m, p2V R A2 x m * h2Phi R D H m i) * TwistEnd.val _ B1 i y := by
          simp only [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]; simp only [← Finset.sum_mul]
      _ = ∑ i, (∑ m, h2Phi R D H x m * TwistEnd.val _ A1 m i) * TwistEnd.val _ B1 i y :=
          Finset.sum_congr rfl fun i _ ↦ congrArg (· * _) (hA x i)
      _ = ∑ m, ∑ i, h2Phi R D H x m * (TwistEnd.val _ A1 m i * TwistEnd.val _ B1 i y) := by
          simp only [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
  have hneg : ∀ (A2 : P2Mat R) (A1 : TwistEnd.Mat (predAbqData R D)),
      (∑ i : P2Idx, p2V R A2 j i * h2Phi R D H i l = ∑ i : AbqIdx, h2Phi R D H j i * TwistEnd.val _ A1 i l) →
      ∑ i : P2Idx, p2V R (-A2) j i * h2Phi R D H i l = ∑ i : AbqIdx, h2Phi R D H j i * TwistEnd.val _ (-A1) i l := by
    intro A2 A1 h
    change ∑ i, (-p2V R A2 j i) * h2Phi R D H i l = ∑ i, h2Phi R D H j i * (-TwistEnd.val _ A1 i l)
    simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, h]
  change ∑ i, p2V R (mkRel3SlotMat R _ _ _ _ _ _ a c) j i * h2Phi R D H i l =
         ∑ i, h2Phi R D H j i * TwistEnd.val _ (mkRel3SlotMat R _ _ _ _ _ _ a c) i l
  have hzero : ∀ (M2 : P2Mat R) (M1 : TwistEnd.Mat (predAbqData R D)), M2 = 0 → M1 = 0 →
      ∑ i : P2Idx, p2V R M2 j i * h2Phi R D H i l =
      ∑ i : AbqIdx, h2Phi R D H j i * TwistEnd.val _ M1 i l := fun M2 M1 h2 h1 ↦ by
    rw [h2, h1]; exact (Finset.sum_eq_zero fun _ _ ↦ zero_mul _).trans (Finset.sum_eq_zero fun _ _ ↦ mul_zero _).symm
  unfold mkRel3SlotMat
  split
  case h_1 => exact hneg _ _ (hYP_eq j l)
  case h_2 | h_6 | h_9 => exact hmul (p2XP R) (p2H1 R) (toAbqMat R D (predXP R D)) (toAbqMat R D (predH1 R D H)) hXP_eq hH1_eq j l
  case h_3 => exact hH0_eq j l
  case h_4 | h_8 => exact hneg _ _ (hXP_eq j l)
  case h_5 => exact hYP_eq j l
  case h_7 | h_11 => exact hneg _ _ (hH0_eq j l)
  case h_10 => exact hmul (p2YP R) (p2H1 R) (toAbqMat R D (predYP R D)) (toAbqMat R D (predH1 R D H)) hYP_eq hH1_eq j l
  case h_12 | h_13 => exact hmul (p2H1 R) (p2XR R) (toAbqMat R D (predH1 R D H)) (toAbqMat R D (predXR R D)) hH1_eq hXR_eq j l
  case h_14 => exact hYR_eq j l
  case h_15 | h_17 | h_19 => exact hXR_eq j l
  case h_16 | h_18 => exact hneg _ _ (hYR_eq j l)
  case h_20 => exact hzero _ _ rfl rfl

set_option maxHeartbeats 1600000 in
private theorem predRel3Abq_acyclic :
    IsAcyclic (induceSlot (predAbqData R D) 8 (·.1.vert) (predAbqRel3SlotData R D H)
      (predAbqDelta_vert R D)) := by
  refine isAcyclic_of_slotMap (predAbqRel3SlotData R D H) (p2Rel3SlotData R)
    (predAbqDelta_vert R D) (p2Delta_vert R) rfl rfl
    (mkRel3SlotMat_tri R _ _ _ _ _ _) (mkRel3SlotMat_tri R _ _ _ _ _ _)
    (h2Map R D H) (h2Phi_vert R D H) (h2Map_comm R D H) (p2Rel3Cx_acyclic R) fun a ↦ ?_
  have hv0 : IsAcyclic (cone (vertSliceMap (predAbqDelta_vert R D) (p2Delta_vert R)
      (h2Map R D H) (h2Phi_vert R D H) 0)) := by
    let T0 := vertSlice (predAbqData R D) (·.1.vert) (predAbqDelta_vert R D) 0
    let e0 : { i : P2Idx // i.vert = 0 } ≃ { i : AbqIdx // i.1.vert = 0 } :=
      { toFun := fun ⟨.p0, _⟩ ↦ ⟨⟨.p0, by decide⟩, rfl⟩
        invFun := fun ⟨⟨.p0, _⟩, _⟩ ↦ ⟨.p0, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> first | rfl | simp [P2Idx.vert] at hx
        right_inv := fun ⟨⟨x, _⟩, hx⟩ ↦ by cases x <;> first | rfl | simp [PredIdx.vert] at hx }
    refine isAcyclic_of_reindex_p (e0.symm.sumCongr (.refl _))
      (isAcyclic_of_congr ?_ ?_ ?_ (isAcyclic_cone_id T0))
    · rintro (⟨⟨x, _⟩, hx⟩ | ⟨⟨x, _⟩, hx⟩) <;> cases x <;> first | rfl | simp [PredIdx.vert] at hx
    · rintro (⟨⟨x, _⟩, hx⟩ | ⟨⟨x, _⟩, hx⟩) <;> cases x <;> first | rfl | simp [PredIdx.vert] at hx
    · rintro (⟨⟨x, _⟩, hx⟩ | ⟨⟨x, _⟩, hx⟩) (⟨⟨y, _⟩, hy⟩ | ⟨⟨y, _⟩, hy⟩) <;>
        cases x <;> (try simp [PredIdx.vert] at hx) <;>
        cases y <;> (try simp [PredIdx.vert] at hy) <;>
        first | rfl | exact neg_zero.symm | simp [cone, vertSlice, subBy, e0, h2Map, h2Phi]
  have hv1 : IsAcyclic (cone (vertSliceMap (predAbqDelta_vert R D) (p2Delta_vert R)
      (h2Map R D H) (h2Phi_vert R D H) 1)) := by
    let T1 := vertSlice (predAbqData R D) (·.1.vert) (predAbqDelta_vert R D) 1
    let e1 : { i : P2Idx // i.vert = 1 } ≃ { i : AbqIdx // i.1.vert = 1 } :=
      { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
          | .p1r, _ => ⟨⟨.p1r, by decide⟩, rfl⟩
          | .p1x, _ => ⟨⟨.p1x, by decide⟩, rfl⟩
          | .p1y, _ => ⟨⟨.p1y, by decide⟩, rfl⟩
          | .p0, hx | .q0r, hx | .q0x, hx | .q0y, hx | .q1p0, hx | .q1rx, hx | .q1xx, hx | .q1yx, hx
          | .q1ry, hx | .q1xy, hx | .q1yy, hx => nomatch hx
        invFun := fun ⟨⟨x, hxc⟩, hx⟩ ↦ match x, hxc, hx with
          | .p1r, _, _ => ⟨.p1r, rfl⟩
          | .p1x, _, _ => ⟨.p1x, rfl⟩
          | .p1y, _, _ => ⟨.p1y, rfl⟩
          | .p0, _, hx | .r0a _, _, hx | .r0b _, _, hx | .r0c _, _, hx | .r0q _, _, hx | .r0qr _, _, hx
          | .r1a _, _, hx | .r1b _, _, hx | .r1c _, _, hx | .r1qx, _, hx | .r1qy, _, hx | .r1qr, _, hx
          | .e, _, hx | .h, _, hx | .q0x, _, hx | .q0y, _, hx | .q0r, _, hx | .q1, _, hx => nomatch hx
        left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> first | rfl | exact nomatch hx
        right_inv := fun ⟨⟨x, hxc⟩, hx⟩ ↦ by cases x <;> first | rfl | exact nomatch hx }
    refine isAcyclic_of_reindex_p (e1.symm.sumCongr (.refl _))
      (isAcyclic_of_congr ?_ ?_ ?_ (isAcyclic_cone_id T1))
    · rintro (⟨⟨x, _⟩, hx⟩ | ⟨⟨x, _⟩, hx⟩) <;> cases x <;> first | rfl | simp [PredIdx.vert] at hx
    · rintro (⟨⟨x, _⟩, hx⟩ | ⟨⟨x, _⟩, hx⟩) <;> cases x <;> first | rfl | simp [PredIdx.vert] at hx
    · rintro (⟨⟨x, _⟩, hx⟩ | ⟨⟨x, _⟩, hx⟩) (⟨⟨y, _⟩, hy⟩ | ⟨⟨y, _⟩, hy⟩) <;>
        cases x <;> (try simp [PredIdx.vert] at hx) <;>
        cases y <;> (try simp [PredIdx.vert] at hy) <;>
        first | rfl | exact neg_zero.symm |
          simp [cone, vertSlice, vertSliceMap, subBy, e1, h2Map, h2Phi, p2Data, p2Delta,
            predAbqData, quotBy, p1PredData, p1PredDelta, reindex]
  fin_cases a <;>
    first | exact hv0 | exact hv1 | exact h2Cone_v2_acyclic R D H | exact h2Cone_v3_acyclic R D H

set_option maxHeartbeats 2400000 in
/-- The 96-vertex `rel3` complex `predRel3Cx R D H` is acyclic over `vAlg R`. -/
theorem predRel3Cx_acyclic : IsAcyclic (predRel3Cx R D H) := by
  have hp : ∀ p q : PredRel3Idx, isCIdx q.1.2 = true → ¬ isCIdx p.1.2 = true →
      (predRel3Cx R D H).δ p q = 0 := by
    rintro ⟨⟨a, j⟩, hj⟩ ⟨⟨b, i⟩, hi⟩ hic hjc
    change (if a = b then ((rel3SlotDeg a).negOnePow : ℤ) • (p1PredData R D).δ j i else 0) +
      pVal R ((predRel3SlotData R D H).mat a b) j i = 0
    rw [isCIdx_hp R D j i hic hjc, smul_zero, ite_self, zero_add]
    have hmul : ∀ (A B : PMat R D), (∀ l, isCIdx l = true → ∀ u : AbqIdx, pVal R A u.1 l = 0) →
        (∀ l, isCIdx l = true → ∀ u : AbqIdx, pVal R B u.1 l = 0) → pVal R (A * B) j i = 0 :=
      fun A B hA hB ↦ by
        change ∑ l : PredIdx, pVal R A j l * pVal R B l i = 0
        exact Finset.sum_eq_zero fun l _ ↦ by
          by_cases hl : isCIdx l = true
          · rw [hA l hl ⟨j, hjc⟩, zero_mul]
          · rw [hB i hic ⟨l, hl⟩, mul_zero]
    have hneg : ∀ (A : PMat R D), pVal R A j i = 0 → pVal R (-A) j i = 0 := fun A h ↦ by
      change -pVal R A j i = 0; rw [h, neg_zero]
    change pVal R (mkRel3SlotMat R _ _ _ _ _ _ a b) j i = 0
    unfold mkRel3SlotMat; split
    case h_20 => rfl
    case h_1 | h_5 => first | exact hneg _ (pVal_toAbq_noC_YP R D i hic ⟨j, hjc⟩) | exact pVal_toAbq_noC_YP R D i hic ⟨j, hjc⟩
    case h_2 | h_6 | h_9 => exact hmul _ _ (pVal_toAbq_noC_XP R D) (pVal_toAbq_noC_H1 R D H)
    case h_3 | h_7 | h_11 => first | exact pVal_toAbq_noC_H0 R D i hic ⟨j, hjc⟩ | exact hneg _ (pVal_toAbq_noC_H0 R D i hic ⟨j, hjc⟩)
    case h_4 | h_8 => exact hneg _ (pVal_toAbq_noC_XP R D i hic ⟨j, hjc⟩)
    case h_10 => exact hmul _ _ (pVal_toAbq_noC_YP R D) (pVal_toAbq_noC_H1 R D H)
    case h_12 | h_13 => exact hmul _ _ (pVal_toAbq_noC_H1 R D H) (pVal_toAbq_noC_XR R D)
    case h_14 | h_16 | h_18 => first | exact pVal_toAbq_noC_YR R D i hic ⟨j, hjc⟩ | exact hneg _ (pVal_toAbq_noC_YR R D i hic ⟨j, hjc⟩)
    case h_15 | h_17 | h_19 => exact pVal_toAbq_noC_XR R D i hic ⟨j, hjc⟩
  refine isAcyclic_of_split (predRel3Cx R D H) (fun p ↦ isCIdx p.1.2 = true) hp ?_ ?_
  · -- Subcomplex `isCIdx` (24 gens): `kronO2E3Mat` at `eV R 4`, deg `1`.
    let eC : Fin 12 ⊕ Fin 12 ≃ { p : PredRel3Idx // isCIdx p.1.2 = true } :=
      { toFun := fun
          | .inl row => ⟨⟨(⟨5 + row.1 / 3, by omega⟩, .r0c ⟨row.1 % 3, by omega⟩),
              by have : row.1 / 3 = 0 ∨ row.1 / 3 = 1 ∨ row.1 / 3 = 2 ∨ row.1 / 3 = 3 := by omega
                 rcases this with h | h | h | h <;> simp [h, rel3SlotVert, PredIdx.vert]⟩, rfl⟩
          | .inr col => ⟨⟨(⟨9 + col.1 / 4, by omega⟩, .r1c ⟨col.1 % 4, by omega⟩),
              by have : col.1 / 4 = 0 ∨ col.1 / 4 = 1 ∨ col.1 / 4 = 2 := by omega
                 rcases this with h | h | h <;> simp [h, rel3SlotVert, PredIdx.vert]⟩, rfl⟩
        invFun := fun ⟨⟨⟨a, x⟩, ha⟩, hx⟩ ↦ match x, ha, hx with
          | .r0c i, ha, _ => .inl ⟨3 * (a.1 - 5) + i.1, by
              have : 5 ≤ a.1 ∧ a.1 ≤ 8 := by rcases a with ⟨an, han⟩; dsimp only at ha ⊢; interval_cases an <;> simp [rel3SlotVert, PredIdx.vert] at ha ⊢
              omega⟩
          | .r1c j, ha, _ => .inr ⟨4 * (a.1 - 9) + j.1, by
              have : 9 ≤ a.1 ∧ a.1 ≤ 11 := by rcases a with ⟨an, han⟩; dsimp only at ha ⊢; interval_cases an <;> simp [rel3SlotVert, PredIdx.vert] at ha ⊢
              omega⟩
          | .p0, _, hx | .p1r, _, hx | .p1x, _, hx | .p1y, _, hx
          | .r0a _, _, hx | .r0b _, _, hx | .r0q _, _, hx | .r0qr _, _, hx
          | .r1a _, _, hx | .r1b _, _, hx | .r1qx, _, hx | .r1qy, _, hx | .r1qr, _, hx
          | .e, _, hx | .h, _, hx | .q0x, _, hx | .q0y, _, hx | .q0r, _, hx | .q1, _, hx => nomatch hx
        left_inv := fun
          | .inl row => congrArg Sum.inl (Fin.ext (by simp; omega))
          | .inr col => congrArg Sum.inr (Fin.ext (by simp; omega))
        right_inv := fun ⟨⟨⟨a, x⟩, ha⟩, hx⟩ ↦ match x, ha, hx with
          | .r0c i, ha, _ => by
              have : 5 ≤ a.1 ∧ a.1 ≤ 8 := by rcases a with ⟨an, han⟩; dsimp only at ha ⊢; interval_cases an <;> simp [rel3SlotVert, PredIdx.vert] at ha ⊢
              refine Subtype.ext (Subtype.ext (Prod.ext (Fin.ext ?_) (congrArg PredIdx.r0c (Fin.ext ?_)))) <;>
                dsimp only <;> omega
          | .r1c j, ha, _ => by
              have : 9 ≤ a.1 ∧ a.1 ≤ 11 := by rcases a with ⟨an, han⟩; dsimp only at ha ⊢; interval_cases an <;> simp [rel3SlotVert, PredIdx.vert] at ha ⊢
              refine Subtype.ext (Subtype.ext (Prod.ext (Fin.ext ?_) (congrArg PredIdx.r1c (Fin.ext ?_)))) <;>
                dsimp only <;> omega
          | .p0, _, hx | .p1r, _, hx | .p1x, _, hx | .p1y, _, hx
          | .r0a _, _, hx | .r0b _, _, hx | .r0q _, _, hx | .r0qr _, _, hx
          | .r1a _, _, hx | .r1b _, _, hx | .r1qx, _, hx | .r1qy, _, hx | .r1qr, _, hx
          | .e, _, hx | .h, _, hx | .q0x, _, hx | .q0y, _, hx | .q0r, _, hx | .q1, _, hx => nomatch hx }
    refine isAcyclic_of_reindex_p eC (isAcyclic_of_congr
      (T₁ := intMatCol (eV R 4) (eV_mem R 4) (eV_idem R 4) (eV_d R 4) 1 kronO2E3Mat) ?_ ?_ ?_
      (isAcyclic_kronO2E3 (eV R 4) (eV_mem R 4) (eV_idem R 4) (eV_d R 4) 1))
    · rintro (row | col)
      · have : row.1 / 3 = 0 ∨ row.1 / 3 = 1 ∨ row.1 / 3 = 2 ∨ row.1 / 3 = 3 := by omega
        rcases this with h | h | h | h <;>
          (change (1 : ℤ) = rel3SlotDeg ⟨5 + row.1 / 3, _⟩ + PredIdx.deg (.r0c ⟨row.1 % 3, Nat.mod_lt _ (by decide)⟩);
           simp [rel3SlotDeg, PredIdx.deg, h])
      · have : col.1 / 4 = 0 ∨ col.1 / 4 = 1 ∨ col.1 / 4 = 2 := by omega
        rcases this with h | h | h <;>
          (change (1 - 1 : ℤ) = rel3SlotDeg ⟨9 + col.1 / 4, _⟩ + PredIdx.deg (.r1c ⟨col.1 % 4, Nat.mod_lt _ (by decide)⟩);
           simp [rel3SlotDeg, PredIdx.deg, h])
    · rintro (_ | _) <;> rfl
    · rintro (row | row) (col | col)
      · change 0 = (if _ then _ else 0) + pVal R (mkRel3SlotMat R _ _ _ _ _ _ _ _) _ _
        dsimp only [eC, Equiv.coe_fn_mk]
        rw [show (p1PredData R D).δ (.r0c _) (.r0c _) = 0 from rfl, smul_zero, ite_self, zero_add]
        have : 5 + row.1 / 3 < 9 ∧ 5 + col.1 / 3 < 9 := by omega
        unfold mkRel3SlotMat; split <;> first | rfl | (dsimp only at *; omega)
      · change kronO2E3Mat row col • eV R 4 = (if _ then _ else 0) + pVal R (mkRel3SlotMat R _ _ _ _ _ _ _ _) _ _
        dsimp only [eC, Equiv.coe_fn_mk]
        rw [show (p1PredData R D).δ (.r0c _) (.r1c _) = 0 from rfl, smul_zero, ite_self, zero_add]
        have hr : row.1 / 3 = 0 ∨ row.1 / 3 = 1 ∨ row.1 / 3 = 2 ∨ row.1 / 3 = 3 := by omega
        have hc : col.1 / 4 = 0 ∨ col.1 / 4 = 1 ∨ col.1 / 4 = 2 := by omega
        unfold kronO2E3Mat mkRel3SlotMat
        rcases hr with hr | hr | hr | hr <;> rcases hc with hc | hc | hc <;>
          simp only [hr, hc, Fin.mk_eq_mk, Nat.add_zero, Nat.reduceAdd, Nat.reduceEqDiff,
            false_and, true_and, ↓reduceIte, add_zero, zero_add, zero_smul] <;>
          first | rfl |
            (try rw [show ∀ M : PMat R D, pVal R (-M) _ _ = -pVal R M _ _ from fun _ ↦ rfl]) <;>
            simp only [pVal_predXR_r0c, pVal_predYR_r0c, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] <;>
            split_ifs <;> simp
      · change 0 = (if _ then _ else 0) + pVal R (mkRel3SlotMat R _ _ _ _ _ _ _ _) _ _
        dsimp only [eC, Equiv.coe_fn_mk]
        rw [show (p1PredData R D).δ (.r1c _) (.r0c _) = 0 from rfl, smul_zero, ite_self, zero_add]
        have : 9 ≤ 9 + row.1 / 4 ∧ 5 + col.1 / 3 < 9 := by omega
        unfold mkRel3SlotMat; split <;> first | rfl | (dsimp only at *; omega)
      · change 0 = (if _ then _ else 0) + pVal R (mkRel3SlotMat R _ _ _ _ _ _ _ _) _ _
        dsimp only [eC, Equiv.coe_fn_mk]
        rw [show (p1PredData R D).δ (.r1c _) (.r1c _) = 0 from rfl, smul_zero, ite_self, zero_add]
        have : 9 ≤ 9 + row.1 / 4 := by omega
        unfold mkRel3SlotMat; split <;> first | rfl | (dsimp only at *; omega)
  · -- Quotient `¬ isCIdx` (72 gens): identical to `predRel3Abq`.
    let eQ : { p : Fin 12 × AbqIdx // p.2.1.vert = rel3SlotVert p.1 } ≃
        { p : PredRel3Idx // ¬ isCIdx p.1.2 = true } :=
      { toFun := fun ⟨⟨a, ⟨i, hi⟩⟩, hv⟩ ↦ ⟨⟨(a, i), hv⟩, hi⟩
        invFun := fun ⟨⟨⟨a, i⟩, hv⟩, hi⟩ ↦ ⟨⟨a, ⟨i, hi⟩⟩, hv⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine isAcyclic_of_reindex_p eQ (isAcyclic_of_congr
      (T₁ := induceSlot (predAbqData R D) 8 (·.1.vert) (predAbqRel3SlotData R D H) (predAbqDelta_vert R D))
      (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
      (predRel3Abq_acyclic R D H))
    rintro ⟨⟨a, ⟨j, hj⟩⟩, hjv⟩ ⟨⟨b, ⟨i, hi⟩⟩, hiv⟩
    change (if a = b then _ else 0) + TwistEnd.val (predAbqData R D)
        (mkRel3SlotMat R _ _ _ _ _ _ a b) ⟨j, hj⟩ ⟨i, hi⟩ =
      (if a = b then _ else 0) + pVal R (mkRel3SlotMat R _ _ _ _ _ _ a b) j i
    congr 1
    have hmul : ∀ (A B : PMat R D), (∀ l, isCIdx l = true → ∀ u : AbqIdx, pVal R A u.1 l = 0) →
        TwistEnd.val (predAbqData R D) (toAbqMat R D A * toAbqMat R D B) ⟨j, hj⟩ ⟨i, hi⟩ =
          pVal R (A * B) j i := fun A B hA ↦ by rw [← toAbqMat_mul R D hA]; rfl
    unfold mkRel3SlotMat
    split
    all_goals first
      | exact hmul _ _ (pVal_toAbq_noC_XP R D)
      | exact hmul _ _ (pVal_toAbq_noC_YP R D)
      | exact hmul _ _ (pVal_toAbq_noC_H1 R D H)
      | rfl

end PredRel3Acyclic

/-! ## Section 6: `PredNuRel3Data` and `exists_predNuRel3` -/

section PredNuRel3

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)

/-- Package of `(ν̃, ν̃R, rel3̃, rel3̃S)` matrices in `PMat R D` satisfying all idempotent cuts,
degrees, and `p1LabelBoundary` equations for `abv 2`, `abvR 2`, `rel3`, and `rel3S`. -/
structure PredNuRel3Data where
  nu : Fin 3 → PMat R D
  nuR : Fin 4 → PMat R D
  rel3 : Fin 2 → PMat R D
  rel3S : Fin 3 → PMat R D
  nu_mem : ∀ k, nu k ∈ TwistEnd.gr (p1PredData R D) 0
  nuR_mem : ∀ k, nuR k ∈ TwistEnd.gr (p1PredData R D) (-1)
  rel3_mem : ∀ k, rel3 k ∈ TwistEnd.gr (p1PredData R D) (-1)
  rel3S_mem : ∀ k, rel3S k ∈ TwistEnd.gr (p1PredData R D) (-2)
  nu_cut : ∀ k, pIdem R 3 * nu k = nu k ∧ nu k * pIdem R 4 = nu k
  nuR_cut : ∀ k, pIdem R 2 * nuR k = nuR k ∧ nuR k * pIdem R 4 = nuR k
  rel3_cut : ∀ k, pIdem R 1 * rel3 k = rel3 k ∧ rel3 k * pIdem R 4 = rel3 k
  rel3S_cut : ∀ k, pIdem R 0 * rel3S k = rel3S k ∧ rel3S k * pIdem R 4 = rel3S k
  d_nu : ∀ k, pD R (nu k) = 0
  d_nuR0 : pD R (nuR 0) = predYR R D * nu 0
  d_nuR1 : pD R (nuR 1) = predXR R D * nu 0 - predYR R D * nu 1
  d_nuR2 : pD R (nuR 2) = predXR R D * nu 1 - predYR R D * nu 2
  d_nuR3 : pD R (nuR 3) = predXR R D * nu 2
  d_rel3_0 : pD R (rel3 0) = predH1 R D H * predXR R D * nu 0 - predM R D
  d_rel3_1 : pD R (rel3 1) = predH1 R D H * predXR R D * nu 1
  d_rel3S_0 : pD R (rel3S 0) = predYP R D * rel3 0 -
    (predH0 R D * nu 0 + predXP R D * predH1 R D H * nuR 0 - predMR R D false)
  d_rel3S_1 : pD R (rel3S 1) = predXP R D * rel3 0 - predYP R D * rel3 1 -
    (-(predH0 R D * nu 1) + predXP R D * predH1 R D H * nuR 1 - predMR R D true)
  d_rel3S_2 : pD R (rel3S 2) = predXP R D * rel3 1 -
    (-(predH0 R D * nu 2) + predXP R D * predH1 R D H * nuR 2 +
      predYP R D * predH1 R D H * nuR 3)

theorem exists_predNuRel3 : Nonempty (PredNuRel3Data R D H) := by
  let T := predRel3Cx R D H
  let S := predRel3SlotData R D H
  let Xmat : Fin 12 → PMat R D := fun a ↦
    match a.1 with
    | 0 => predMR R D false
    | 1 => predMR R D true
    | 3 => predM R D
    | _ => 0
  have hX_cut : ∀ a j i, (j.vert ≠ rel3SlotVert a ∨ i ≠ .e) → pVal R (Xmat a) j i = 0 := by
    intro a j i h
    dsimp only [Xmat]; split
    case h_4 => rfl
    case h_1 => rfl
    case h_2 =>
      rw [show a = 1 from Fin.ext ‹_›] at h
      unfold predMR; rw [val_pSingle]; split_ifs <;>
        first | rfl | (rcases h with h | h <;> simp_all [PredIdx.vert, rel3SlotVert])
    case h_3 =>
      rw [show a = 3 from Fin.ext ‹_›] at h
      unfold predM mkP1Mat; simp only [pVal_add, val_pSingle]; split_ifs <;>
        first | rfl | (simp only [add_zero, zero_add]; rfl) | (rcases h with h | h <;> simp_all [PredIdx.vert, rel3SlotVert])
  have hX_mem : ∀ a, Xmat a ∈ TwistEnd.gr (p1PredData R D) (1 - rel3SlotDeg a) := by
    intro a; fin_cases a <;> dsimp only [Xmat, rel3SlotDeg] <;>
      first | exact Submodule.zero_mem _ | exact predMR_mem R D _ | exact predM_mem R D
  let xM : (module T).M := (⟨fun p ↦ pVal R (Xmat p.1.1) p.1.2 .e,
    fun p ↦ ((Xmat p.1.1).cut p.1.2 .e).1⟩ : sub T)
  have hxM_mem : xM ∈ (module T).grading (0 + 1) := fun p ↦ by
    have hm := hX_mem p.1.1 p.1.2 .e
    have hd : 1 - rel3SlotDeg p.1.1 + PredIdx.deg .e - p.1.2.deg = 0 + 1 - T.deg p := by
      change 1 - rel3SlotDeg p.1.1 + 0 - p.1.2.deg = 1 - (rel3SlotDeg p.1.1 + p.1.2.deg); omega
    rwa [← hd]
  have hdxM : (module T).d xM = 0 := by
    refine ent_ext T (funext fun ⟨⟨a, j⟩, hj⟩ ↦ ?_)
    rw [ent_d]
    have hsum : ∑ q : PredRel3Idx, T.δ ⟨⟨a, j⟩, hj⟩ q * ent T xM q =
        ∑ b : Fin 12, pVal R (S.mat a b * Xmat b) j .e +
          ((rel3SlotDeg a).negOnePow : ℤ) • ∑ i : PredIdx, p1PredDelta R D j i * pVal R (Xmat a) i .e := by
      have hfull : ∑ q : PredRel3Idx, T.δ ⟨⟨a, j⟩, hj⟩ q * ent T xM q =
          ∑ q : Fin 12 × PredIdx, ((if a = q.1 then ((rel3SlotDeg a).negOnePow : ℤ) •
            p1PredDelta R D j q.2 else 0) + pVal R (S.mat a q.1) j q.2) * pVal R (Xmat q.1) q.2 .e := by
        let f : Fin 12 × PredIdx → (vAlg R).A := fun q ↦
          ((if a = q.1 then ((rel3SlotDeg a).negOnePow : ℤ) •
            p1PredDelta R D j q.2 else 0) + pVal R (S.mat a q.1) j q.2) * pVal R (Xmat q.1) q.2 .e
        exact (sum_subtype_of_zero (fun q : Fin 12 × PredIdx ↦ q.2.vert = rel3SlotVert q.1) f
          fun ⟨b, i⟩ hbi ↦ by dsimp only [f]; rw [hX_cut b i .e (Or.inl hbi), mul_zero]).symm
      rw [hfull, Fintype.sum_prod_type]
      simp only [add_mul, Finset.sum_add_distrib, Finset.smul_sum]
      rw [add_comm]; congr 1
      rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [ite_eq_right hb.symm, zero_mul]) (by simp)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ite_eq_left rfl, smul_mul_assoc]
    have hd_term : sgn T ⟨⟨a, j⟩, hj⟩ • (vAlg R).d (ent T xM ⟨⟨a, j⟩, hj⟩) =
        ((rel3SlotDeg a).negOnePow : ℤ) • ((j.deg.negOnePow : ℤ) • (vAlg R).d (pVal R (Xmat a) j .e)) := by
      change ((rel3SlotDeg a + j.deg).negOnePow : ℤ) • (vAlg R).d _ = _
      rw [smul_smul, Int.negOnePow_add, Units.val_mul]; rfl
    have hdX : pVal R (pD R (Xmat a)) j .e =
        ∑ i : PredIdx, p1PredDelta R D j i * pVal R (Xmat a) i .e +
          (j.deg.negOnePow : ℤ) • (vAlg R).d (pVal R (Xmat a) j .e) := by
      have h := TwistEnd.val_dLin_homog (p1PredData R D) (hX_mem a) j .e
      have h0 : ∑ i : PredIdx, pVal R (Xmat a) j i * p1PredDelta R D i .e = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          by_cases hi : i = .e
          · subst hi; exact mul_zero _
          · rw [hX_cut a j i (Or.inr hi), zero_mul]
      change pVal R (pD R (Xmat a)) j .e =
          (∑ i : PredIdx, p1PredDelta R D j i * pVal R (Xmat a) i .e) +
            (j.deg.negOnePow : ℤ) • (vAlg R).d (pVal R (Xmat a) j .e) -
            ((1 - rel3SlotDeg a).negOnePow : ℤ) •
              (∑ i : PredIdx, pVal R (Xmat a) j i * p1PredDelta R D i .e) at h
      rw [h0, smul_zero, sub_zero] at h; exact h
    rw [hsum, hd_term, add_assoc, ← smul_add, ← hdX]
    have hmc : ∑ b : Fin 12, S.mat a b * Xmat b + ((rel3SlotDeg a).negOnePow : ℤ) • pD R (Xmat a) = 0 := by
      have hs : ∑ b : Fin 12, S.mat a b * Xmat b = S.mat a 3 * predM R D := by
        refine Finset.sum_eq_single 3 (fun b _ hb ↦ ?_) (by simp)
        by_cases hb0 : b.1 < 3
        · have : S.mat a b = 0 := by change mkRel3SlotMat R _ _ _ _ _ _ a b = 0; unfold mkRel3SlotMat; split <;> first | rfl | omega
          rw [this, zero_mul]
        · have : Xmat b = 0 := by dsimp only [Xmat]; split <;> first | rfl | omega | (exact absurd (Fin.ext ‹_›) hb)
          rw [this, mul_zero]
      rw [hs]
      by_cases ha0 : a = 0
      · subst ha0; change (-predYP R D) * predM R D + ((2 : ℤ).negOnePow : ℤ) • pD R (predMR R D false) = 0
        rw [pD_predMR_false, show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_smul, neg_mul, neg_add_cancel]
      by_cases ha1 : a = 1
      · subst ha1; change (-predXP R D) * predM R D + ((2 : ℤ).negOnePow : ℤ) • pD R (predMR R D true) = 0
        rw [pD_predMR_true, show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_smul, neg_mul, neg_add_cancel]
      by_cases ha3 : a = 3
      · subst ha3; change 0 * predM R D + ((1 : ℤ).negOnePow : ℤ) • pD R (predM R D) = 0
        rw [pD_predM, zero_mul, smul_zero, add_zero]
      have hM : S.mat a 3 = 0 := by
        have h0 : a.1 ≠ 0 := fun h ↦ ha0 (Fin.ext h); have h1 : a.1 ≠ 1 := fun h ↦ ha1 (Fin.ext h)
        change mkRel3SlotMat R _ _ _ _ _ _ a 3 = 0; unfold mkRel3SlotMat; split <;> first | rfl | omega
      have hX : Xmat a = 0 := by
        have h0 : a.1 ≠ 0 := fun h ↦ ha0 (Fin.ext h); have h1 : a.1 ≠ 1 := fun h ↦ ha1 (Fin.ext h)
        have h3 : a.1 ≠ 3 := fun h ↦ ha3 (Fin.ext h)
        dsimp only [Xmat]; split <;> first | rfl | omega
      rw [hM, hX, zero_mul, show pD R (D := D) 0 = 0 from map_zero _, smul_zero, add_zero]
    exact (congrArg (fun M ↦ pVal R M j .e) hmc).trans rfl
  obtain ⟨y, hy_mem, hdy, hye⟩ := exists_d_eq_right (predRel3Cx_acyclic R D H)
    (eV_mem R 4) (eV_idem R 4) (eV_d R 4) hxM_mem hdxM
    (fun p ↦ ((Xmat p.1.1).cut p.1.2 .e).2)
  let Y : Fin 12 → PMat R D := fun a ↦
    ⟨Matrix.of fun j i ↦ if h : i = .e ∧ j.vert = rel3SlotVert a then ent T y ⟨(a, j), h.2⟩ else 0,
      fun j i ↦ by
        dsimp only [Matrix.of_apply]; split_ifs with h
        · rcases h with ⟨rfl, hj⟩; exact ⟨f_ent T y ⟨(a, j), hj⟩, hye ⟨(a, j), hj⟩⟩
        · exact ⟨mul_zero _, zero_mul _⟩⟩
  have hY_mem : ∀ a, Y a ∈ TwistEnd.gr (p1PredData R D) (-rel3SlotDeg a) := fun a j i ↦ by
    change (if h : i = .e ∧ j.vert = rel3SlotVert a then ent T y ⟨(a, j), h.2⟩ else 0) ∈ _
    split_ifs with h
    · rcases h with ⟨rfl, hj⟩
      have hm := (mem_grading_iff T).mp hy_mem ⟨(a, j), hj⟩
      change ent T y ⟨(a, j), hj⟩ ∈ (vAlg R).grading (-rel3SlotDeg a + PredIdx.deg .e - j.deg)
      rwa [show -rel3SlotDeg a + PredIdx.deg .e - j.deg = 0 - T.deg ⟨(a, j), hj⟩ by
        change -rel3SlotDeg a + 0 - j.deg = 0 - (rel3SlotDeg a + j.deg); omega]
    · exact Submodule.zero_mem _
  have hY_cut : ∀ a, pIdem R (rel3SlotVert a) * Y a = Y a ∧ Y a * pIdem R 4 = Y a := by
    intro a; constructor
    · refine TwistEnd.ext _ fun j i ↦ ?_
      change ∑ r : PredIdx, pVal R (pIdem R (rel3SlotVert a)) j r * pVal R (Y a) r i = pVal R (Y a) j i
      rw [Finset.sum_eq_single j (fun r _ hr ↦ by
        rw [val_pIdem, ite_eq_right (fun ⟨h, _⟩ ↦ hr h.symm), zero_mul]) (by simp), val_pIdem]
      by_cases h : i = .e ∧ j.vert = rel3SlotVert a
      · rcases h with ⟨rfl, hj⟩; simp only [true_and, hj, ↓reduceIte]; exact ((Y a).cut j .e).1
      · rw [show pVal R (Y a) j i = 0 from dite_eq_right h, mul_zero]
    · refine TwistEnd.ext _ fun j i ↦ ?_
      change ∑ r : PredIdx, pVal R (Y a) j r * pVal R (pIdem R 4) r i = pVal R (Y a) j i
      rw [Finset.sum_eq_single i (fun r _ hr ↦ by
        rw [val_pIdem, ite_eq_right (fun ⟨h, _⟩ ↦ hr h), mul_zero]) (by simp), val_pIdem]
      by_cases h : i = .e ∧ j.vert = rel3SlotVert a
      · rcases h with ⟨rfl, hj⟩; simp only [true_and, PredIdx.vert, ↓reduceIte]; exact ((Y a).cut j .e).2
      · rw [show pVal R (Y a) j i = 0 from dite_eq_right h, zero_mul]
  have hdY : ∀ a : Fin 12,
      pD R (Y a) = ((rel3SlotDeg a).negOnePow : ℤ) • (Xmat a - ∑ b : Fin 12, S.mat a b * Y b) := by
    intro a; refine TwistEnd.ext _ fun j l ↦ ?_
    by_cases h : l = .e ∧ j.vert = rel3SlotVert a
    · rcases h with ⟨rfl, hj⟩
      have heq := congrArg (fun z ↦ ent T z ⟨(a, j), hj⟩) hdy
      rw [ent_d] at heq
      have hLHS : pVal R (pD R (Y a)) j .e =
          ∑ i : PredIdx, p1PredDelta R D j i * pVal R (Y a) i .e +
            (j.deg.negOnePow : ℤ) • (vAlg R).d (ent T y ⟨(a, j), hj⟩) := by
        change TwistEnd.val (p1PredData R D) (TwistEnd.dLin (p1PredData R D) (Y a)) j .e = _
        rw [TwistEnd.val_dLin_homog (p1PredData R D) (hY_mem a) j .e]
        have s3 : ∑ i : PredIdx, pVal R (Y a) j i * p1PredDelta R D i .e = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            by_cases hi : i = .e
            · subst hi; exact mul_zero _
            · rw [show pVal R (Y a) j i = 0 from dite_eq_right (fun ⟨he, _⟩ ↦ hi he), zero_mul]
        change (∑ i : PredIdx, p1PredDelta R D j i * pVal R (Y a) i .e) +
            (j.deg.negOnePow : ℤ) • (vAlg R).d (pVal R (Y a) j .e) -
            ((-rel3SlotDeg a).negOnePow : ℤ) •
              (∑ i : PredIdx, pVal R (Y a) j i * p1PredDelta R D i .e) = _
        rw [s3, smul_zero, sub_zero, show pVal R (Y a) j .e = ent T y ⟨(a, j), hj⟩ from dite_eq_left ⟨rfl, hj⟩]
      have hfull : ∑ q : PredRel3Idx, T.δ ⟨(a, j), hj⟩ q * ent T y q =
          ((rel3SlotDeg a).negOnePow : ℤ) • (∑ i : PredIdx, p1PredDelta R D j i * pVal R (Y a) i .e) +
          ∑ b : Fin 12, pVal R (S.mat a b * Y b) j .e := by
        let g (q : Fin 12 × PredIdx) : (vAlg R).A :=
          ((if a = q.1 then ((rel3SlotDeg a).negOnePow : ℤ) • p1PredDelta R D j q.2 else 0) +
            pVal R (S.mat a q.1) j q.2) * pVal R (Y q.1) q.2 .e
        have h1 : ∑ q : PredRel3Idx, T.δ ⟨(a, j), hj⟩ q * ent T y q = ∑ q : PredRel3Idx, g q.1 :=
          Finset.sum_congr rfl fun ⟨⟨b, i⟩, hi⟩ _ ↦
            congrArg _ (show pVal R (Y b) i .e = ent T y ⟨(b, i), hi⟩ from dite_eq_left ⟨rfl, hi⟩).symm
        have h2 : ∑ q : PredRel3Idx, g q.1 = ∑ q : Fin 12 × PredIdx, g q :=
          (sum_subtype_of_zero _ g fun ⟨b, i⟩ hbi ↦ by
            dsimp only [g]; rw [show pVal R (Y b) i .e = 0 from dite_eq_right (fun ⟨_, h⟩ ↦ hbi h), mul_zero]).symm
        rw [h1, h2, Fintype.sum_prod_type]
        simp only [g, add_mul, Finset.sum_add_distrib]
        refine congrArg (· + ∑ b : Fin 12, ∑ i : PredIdx, pVal R (S.mat a b) j i * pVal R (Y b) i .e) ?_
        rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun i _ ↦ by
          rw [ite_eq_right hb.symm, zero_mul]) (by simp), Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [ite_eq_left rfl, smul_mul_assoc]
      rw [hfull] at heq
      have hsgn : ((rel3SlotDeg a).negOnePow : ℤ) • pVal R (pD R (Y a)) j .e +
          ∑ b : Fin 12, pVal R (S.mat a b * Y b) j .e = pVal R (Xmat a) j .e := by
        rw [hLHS, smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add, add_right_comm]; exact heq
      rw [TwistEnd.val_zsmul]
      change _ = ((rel3SlotDeg a).negOnePow : ℤ) • (pVal R (Xmat a) j .e - TwistEnd.val (p1PredData R D) (∑ b, S.mat a b * Y b) j .e)
      rw [TwistEnd.val_sum]
      have hsq : ((rel3SlotDeg a).negOnePow : ℤ) * ((rel3SlotDeg a).negOnePow : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      have := congrArg (fun z ↦ ((rel3SlotDeg a).negOnePow : ℤ) • z) (eq_sub_of_add_eq hsgn)
      rwa [smul_smul, hsq, one_smul] at this
    · have hdl := TwistEnd.val_dLin_homog (p1PredData R D) (hY_mem a) j l
      have s1 : ∑ i : PredIdx, p1PredDelta R D j i * pVal R (Y a) i l = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          by_cases h1 : l = .e ∧ i.vert = rel3SlotVert a
          · rw [p1PredDelta_vert R D j i (fun hv ↦ h ⟨h1.1, hv.trans h1.2⟩), zero_mul]
          · rw [show pVal R (Y a) i l = 0 from dite_eq_right h1, mul_zero]
      have s3 : ∑ i : PredIdx, pVal R (Y a) j i * p1PredDelta R D i l = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          by_cases hi : i = .e
          · subst hi; rw [show p1PredDelta R D .e l = 0 from by cases l <;> rfl, mul_zero]
          · rw [show pVal R (Y a) j i = 0 from dite_eq_right (fun ⟨he, _⟩ ↦ hi he), zero_mul]
      have sR : pVal R (∑ b : Fin 12, S.mat a b * Y b) j l = 0 := by
        change TwistEnd.val (p1PredData R D) (∑ b : Fin 12, S.mat a b * Y b) j l = 0
        rw [TwistEnd.val_sum]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        change ∑ i : PredIdx, pVal R (S.mat a b) j i * pVal R (Y b) i l = 0
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hl : l = .e ∧ i.vert = rel3SlotVert b
        · rw [show pVal R (S.mat a b) j i = 0 from S.cut a b j i (Or.inl fun hv ↦ h ⟨hl.1, hv⟩), zero_mul]
        · rw [show pVal R (Y b) i l = 0 from dite_eq_right hl, mul_zero]
      change pVal R (pD R (Y a)) j l =
          ((rel3SlotDeg a).negOnePow : ℤ) • (pVal R (Xmat a) j l - pVal R (∑ b, S.mat a b * Y b) j l)
      change pVal R (pD R (Y a)) j l =
          (∑ i : PredIdx, p1PredDelta R D j i * pVal R (Y a) i l) +
            (j.deg.negOnePow : ℤ) • (vAlg R).d (pVal R (Y a) j l) -
            ((-rel3SlotDeg a).negOnePow : ℤ) •
              (∑ i : PredIdx, pVal R (Y a) j i * p1PredDelta R D i l) at hdl
      rw [hdl, s1, s3, show pVal R (Y a) j l = 0 from dite_eq_right h, map_zero, smul_zero, smul_zero,
          add_zero, sub_zero, hX_cut a j l (by tauto), sR, sub_zero, smul_zero]
  have hsum12 : ∀ (g : Fin 12 → PMat R D),
      ∑ b : Fin 12, g b = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 :=
    fun g ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
  refine ⟨fun k ↦ Y ⟨9 + k.1, by omega⟩, fun k ↦ Y ⟨5 + k.1, by omega⟩,
    fun k ↦ Y ⟨3 + k.1, by omega⟩, fun k ↦ Y ⟨k.1, by omega⟩,
    fun k ↦ by fin_cases k; exact hY_mem 9; exact hY_mem 10; exact hY_mem 11,
    fun k ↦ by fin_cases k; exact hY_mem 5; exact hY_mem 6; exact hY_mem 7; exact hY_mem 8,
    fun k ↦ by fin_cases k; exact hY_mem 3; exact hY_mem 4,
    fun k ↦ by fin_cases k; exact hY_mem 0; exact hY_mem 1; exact hY_mem 2,
    fun k ↦ by fin_cases k; exact hY_cut 9; exact hY_cut 10; exact hY_cut 11,
    fun k ↦ by fin_cases k; exact hY_cut 5; exact hY_cut 6; exact hY_cut 7; exact hY_cut 8,
    fun k ↦ by fin_cases k; exact hY_cut 3; exact hY_cut 4,
    fun k ↦ by fin_cases k; exact hY_cut 0; exact hY_cut 1; exact hY_cut 2,
    fun k ↦ by
      fin_cases k <;>
        (rw [hdY]; rw [hsum12]; simp [S, predRel3SlotData, mkRel3SlotData, mkRel3SlotMat, Xmat, rel3SlotDeg]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change pD R (Y 5) = _; rw [hdY 5, hsum12]
    change ((1 : ℤ).negOnePow : ℤ) • (0 - (0 * Y 0 + 0 * Y 1 + 0 * Y 2 + 0 * Y 3 + 0 * Y 4 +
      0 * Y 5 + 0 * Y 6 + 0 * Y 7 + 0 * Y 8 + predYR R D * Y 9 + 0 * Y 10 + 0 * Y 11)) = _
    simp [np_1]
  · change pD R (Y 6) = _; rw [hdY 6, hsum12]
    change ((1 : ℤ).negOnePow : ℤ) • (0 - (0 * Y 0 + 0 * Y 1 + 0 * Y 2 + 0 * Y 3 + 0 * Y 4 +
      0 * Y 5 + 0 * Y 6 + 0 * Y 7 + 0 * Y 8 + predXR R D * Y 9 + (-predYR R D) * Y 10 + 0 * Y 11)) = _
    simp [np_1, sub_eq_add_neg]; exact add_comm _ _
  · change pD R (Y 7) = _; rw [hdY 7, hsum12]
    change ((1 : ℤ).negOnePow : ℤ) • (0 - (0 * Y 0 + 0 * Y 1 + 0 * Y 2 + 0 * Y 3 + 0 * Y 4 +
      0 * Y 5 + 0 * Y 6 + 0 * Y 7 + 0 * Y 8 + 0 * Y 9 + predXR R D * Y 10 + (-predYR R D) * Y 11)) = _
    simp [np_1, sub_eq_add_neg]; exact add_comm _ _
  · change pD R (Y 8) = _; rw [hdY 8, hsum12]
    change ((1 : ℤ).negOnePow : ℤ) • (0 - (0 * Y 0 + 0 * Y 1 + 0 * Y 2 + 0 * Y 3 + 0 * Y 4 +
      0 * Y 5 + 0 * Y 6 + 0 * Y 7 + 0 * Y 8 + 0 * Y 9 + 0 * Y 10 + predXR R D * Y 11)) = _
    simp [np_1]
  · change pD R (Y 3) = _; rw [hdY 3, hsum12]
    change ((1 : ℤ).negOnePow : ℤ) • (predM R D - (0 * Y 0 + 0 * Y 1 + 0 * Y 2 + 0 * Y 3 + 0 * Y 4 +
      0 * Y 5 + 0 * Y 6 + 0 * Y 7 + 0 * Y 8 + (predH1 R D H * predXR R D) * Y 9 + 0 * Y 10 + 0 * Y 11)) = _
    simp [np_1]
  · change pD R (Y 4) = _; rw [hdY 4, hsum12]
    change ((1 : ℤ).negOnePow : ℤ) • (0 - (0 * Y 0 + 0 * Y 1 + 0 * Y 2 + 0 * Y 3 + 0 * Y 4 +
      0 * Y 5 + 0 * Y 6 + 0 * Y 7 + 0 * Y 8 + 0 * Y 9 + (predH1 R D H * predXR R D) * Y 10 + 0 * Y 11)) = _
    simp [np_1]
  · have h4 : ∀ {G : Type} [AddCommGroup G] (a b c d : G), a - (-b + c + d) = b - (d + c - a) := fun _ _ _ _ ↦ by abel
    change pD R (Y 0) = _; rw [hdY 0, hsum12]
    change ((2 : ℤ).negOnePow : ℤ) • (predMR R D false - (0 * Y 0 + 0 * Y 1 + 0 * Y 2 +
      (-predYP R D) * Y 3 + 0 * Y 4 + (predXP R D * predH1 R D H) * Y 5 + 0 * Y 6 + 0 * Y 7 +
      0 * Y 8 + predH0 R D * Y 9 + 0 * Y 10 + 0 * Y 11)) = _
    simp only [zero_mul, neg_mul, zero_add, add_zero, np_2, one_smul]; exact h4 _ _ _ _
  · have h5 : ∀ {G : Type} [AddCommGroup G] (a b c d e : G), a - (-b + c + d + -e) = b - c - (-e + d - a) := fun _ _ _ _ _ ↦ by abel
    change pD R (Y 1) = _; rw [hdY 1, hsum12]
    change ((2 : ℤ).negOnePow : ℤ) • (predMR R D true - (0 * Y 0 + 0 * Y 1 + 0 * Y 2 +
      (-predXP R D) * Y 3 + predYP R D * Y 4 + 0 * Y 5 + (predXP R D * predH1 R D H) * Y 6 +
      0 * Y 7 + 0 * Y 8 + 0 * Y 9 + (-predH0 R D) * Y 10 + 0 * Y 11)) = _
    simp only [zero_mul, neg_mul, zero_add, add_zero, np_2, one_smul]; exact h5 _ _ _ _ _
  · have h4 : ∀ {G : Type} [AddCommGroup G] (a b c d : G), 0 - (-a + b + c + -d) = a - (-d + b + c) := fun _ _ _ _ ↦ by abel
    change pD R (Y 2) = _; rw [hdY 2, hsum12]
    change ((2 : ℤ).negOnePow : ℤ) • (0 - (0 * Y 0 + 0 * Y 1 + 0 * Y 2 + 0 * Y 3 +
      (-predXP R D) * Y 4 + 0 * Y 5 + 0 * Y 6 + (predXP R D * predH1 R D H) * Y 7 +
      (predYP R D * predH1 R D H) * Y 8 + 0 * Y 9 + 0 * Y 10 + (-predH0 R D) * Y 11)) = _
    simp only [zero_mul, neg_mul, zero_add, add_zero, np_2, one_smul]; exact h4 _ _ _ _

end PredNuRel3

end IntegralARC.ProjectiveLine
