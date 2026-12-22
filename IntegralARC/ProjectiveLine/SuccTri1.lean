/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccH
public import IntegralARC.ProjectiveLine.SuccTri
public import IntegralARC.Kernel.DrinfeldTwisted

/-! # Acyclicity of Triangle-1 successor complexes over `p1LocU`

Proves acyclicity over `p1LocU R withPin` of the two Triangle-1 successor tests:
- `induceTestSub (p1SuccDataU R withPin) SuccIdx.vert φ hv (p1TestsU R withPin 5)` (`p1TestTri1_0`),
- `induceTestSub (p1SuccDataU R withPin) SuccIdx.vert φ hv (p1TestsU R withPin 6)` (`p1TestTri1_1`),

and exports the explicit reduced twisted complexes `succC0Data` (`Fin 6`, `Tri1_0'` after
eliminating `r0c 0..2`) and `succC1Data` (`Fin 8`, `Tri1_1'` after eliminating `p0x, p0y,
r1c 0..3`) together with `succC0_acyclic` and `succC1_acyclic`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

/-! ## Section 1: General `TwistCol` and `dP1` helpers -/

section Helpers

variable {k : Type} [CommRing k] {A B : DifferentialGradedAlgebra.{0, 0} k}

/-- Push a `MapData` forward along a DG algebra homomorphism. -/
def pushMapData {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {T : Data A ι} {T' : Data A ι'} (f : A.Hom B) (F : MapData T T') :
    MapData (push f T) (push f T') where
  φ j i := f.toAlgebraHom (F.φ j i)
  mem j i := f.map_grading _ _ (F.mem j i)
  left j i := by change f.toAlgebraHom (T'.f j) * f.toAlgebraHom (F.φ j i) = _; rw [← map_mul, F.left]
  right j i := by change f.toAlgebraHom (F.φ j i) * f.toAlgebraHom (T.f i) = _; rw [← map_mul, F.right]
  chain j l := by
    have h := congrArg f.toAlgebraHom (F.chain j l)
    change ∑ i, f.toAlgebraHom (T'.δ j i) * f.toAlgebraHom (F.φ i l) +
        sgn T' j • B.d (f.toAlgebraHom (F.φ j l)) =
      ∑ i, f.toAlgebraHom (F.φ j i) * f.toAlgebraHom (T.δ i l)
    rw [map_add, map_sum, map_sum, map_zsmul, f.map_d] at h
    simpa only [map_mul] using h

private lemma isAcyclic_push_cone_iff {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {T : Data A ι} {T' : Data A ι'}
    (f : A.Hom B) (F : MapData T T') :
    IsAcyclic (push f (cone F)) ↔ IsAcyclic (cone (pushMapData f F)) :=
  ⟨isAcyclic_of_congr (fun _ ↦ rfl) (fun x ↦ by cases x <;> rfl)
    (fun j i ↦ by cases j <;> cases i <;> simp [push, cone, pushMapData]),
   isAcyclic_of_congr (fun _ ↦ rfl) (fun x ↦ by cases x <;> rfl)
    (fun j i ↦ by cases j <;> cases i <;> simp [push, cone, pushMapData])⟩

private lemma isAcyclic_push_of_cone {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {T : Data A ι} {T' : Data A ι'}
    (f : A.Hom B) (F : MapData T T')
    (hT' : IsAcyclic (push f T')) (hC : IsAcyclic (push f (cone F))) :
    IsAcyclic (push f T) :=
  isAcyclic_of_cone (pushMapData f F) hT' ((isAcyclic_push_cone_iff f F).mp hC)

private lemma isAcyclic_push_target_of_cone {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {T : Data A ι} {T' : Data A ι'}
    (f : A.Hom B) (F : MapData T T')
    (hT : IsAcyclic (push f T)) (hC : IsAcyclic (push f (cone F))) :
    IsAcyclic (push f T') :=
  isAcyclic_target_of_cone (pushMapData f F) hT ((isAcyclic_push_cone_iff f F).mp hC)

private lemma isAcyclic_push_shift {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data A ι} (f : A.Hom B) (c : ℤ) (hT : IsAcyclic (push f T)) :
    IsAcyclic (push f (shift T c)) :=
  isAcyclic_of_congr (T₁ := shift (push f T) c) (T₂ := push f (shift T c))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun j i ↦ by simp [push, shift]) (isAcyclic_shift c hT)

private lemma isAcyclic_push_of_shift {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data A ι} (f : A.Hom B) (c : ℤ) (hT : IsAcyclic (push f (shift T c))) :
    IsAcyclic (push f T) :=
  isAcyclic_of_congr (T₁ := push f (shift (shift T c) (-c))) (T₂ := push f T)
    (fun i ↦ by dsimp [push, shift]; omega) (fun _ ↦ rfl)
    (fun j i ↦ by
      dsimp [push, shift]
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
        neg_add_cancel, Int.negOnePow_zero, Units.val_one, one_smul])
    (isAcyclic_push_shift f (-c) hT)

private lemma isAcyclic_push_changeSign {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data A ι} (f : A.Hom B) (ε : ι → ℤˣ) (hT : IsAcyclic (push f T)) :
    IsAcyclic (push f (changeSign T ε)) :=
  isAcyclic_of_congr (T₁ := changeSign (push f T) ε) (T₂ := push f (changeSign T ε))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun j i ↦ by simp [push, changeSign]) (isAcyclic_changeSign ε hT)

private lemma isAcyclic_push_reindex {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {T : Data A ι} (f : A.Hom B) (e : ι' ≃ ι)
    (hT : IsAcyclic (push f T)) : IsAcyclic (push f (reindex T e)) :=
  isAcyclic_of_congr (T₁ := reindex (push f T) e) (T₂ := push f (reindex T e))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (isAcyclic_reindex e hT)

private lemma isAcyclic_push_of_congr {ι : Type} [Fintype ι] [DecidableEq ι]
    {T₁ T₂ : Data A ι} (f : A.Hom B)
    (hdeg : ∀ i, T₁.deg i = T₂.deg i) (hf : ∀ i, T₁.f i = T₂.f i)
    (hδ : ∀ j i, T₁.δ j i = T₂.δ j i) (h1 : IsAcyclic (push f T₁)) :
    IsAcyclic (push f T₂) :=
  isAcyclic_of_congr hdeg (fun i ↦ congrArg f.toAlgebraHom (hf i))
    (fun j i ↦ congrArg f.toAlgebraHom (hδ j i)) h1

private lemma isAcyclic_reindex_symm {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (T : Data A ι) (e : α ≃ ι) (h : IsAcyclic (reindex T e)) :
    IsAcyclic T :=
  isAcyclic_of_congr (T₁ := reindex (reindex T e) e.symm)
    (fun x ↦ by simp [reindex]) (fun x ↦ by simp [reindex]) (fun j i ↦ by simp [reindex])
    (isAcyclic_reindex e.symm h)

private lemma isAcyclic_push_pairMatch_equiv {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (f : A.Hom B) (T : Data A ι) (e : α ⊕ α ≃ ι) (s : α → ℤˣ)
    (hdeg : ∀ a, T.deg (e (.inl a)) = T.deg (e (.inr a)) + 1)
    (hf : ∀ a, T.f (e (.inl a)) = T.f (e (.inr a)))
    (hzero : ∀ a b, T.δ (e (.inr a)) (e (.inl b)) = 0)
    (hdiag : ∀ a b, T.δ (e (.inl a)) (e (.inr b)) =
      if a = b then (s a : ℤ) • T.f (e (.inl a)) else 0) :
    IsAcyclic (push f T) :=
  isAcyclic_push_of_congr f (T₁ := reindex (reindex T e) e.symm)
    (fun x ↦ by simp [reindex]) (fun x ↦ by simp [reindex]) (fun j i ↦ by simp [reindex])
    (isAcyclic_push_reindex f e.symm (isAcyclic_pairMatch (push f (reindex T e)) s hdeg
      (fun a ↦ congrArg f.toAlgebraHom (hf a))
      (fun a b ↦ by change f.toAlgebraHom (T.δ _ _) = 0; rw [hzero a b, map_zero])
      (fun a b ↦ by change f.toAlgebraHom (T.δ _ _) = _; rw [hdiag a b]; split_ifs <;> simp [push, reindex])))

private lemma isAcyclic_push_of_split {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : A.Hom B) (T : Data A ι) (p : ι → Prop) [DecidablePred p]
    (hp : ∀ j i, p i → ¬ p j → T.δ j i = 0)
    (hsub : IsAcyclic (push f (subBy T p hp)))
    (hquot : IsAcyclic (push f (quotBy T p hp))) :
    IsAcyclic (push f T) := by
  have hp' : ∀ j i, p i → ¬ p j → (push f T).δ j i = 0 := fun j i hi hj ↦ by
    change f.toAlgebraHom (T.δ j i) = 0; rw [hp j i hi hj, map_zero]
  exact isAcyclic_of_split (push f T) p hp'
    (isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) hsub)
    (isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) hquot)

/-- Elementary row operation `row a ↦ row a + u * row b` when column `a` of `T.δ` vanishes. -/
def elemRowZeroCol {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι)
    (a b : ι) (hdeg : T.deg a = T.deg b)
    (hcol : ∀ j, T.δ j a = 0)
    (u : A.A) (hu_mem : u ∈ A.grading 0) (hdu : A.d u = 0)
    (hu_l : T.f a * u = u) : Data A ι where
  deg := T.deg
  f := T.f
  f_mem := T.f_mem
  f_idem := T.f_idem
  f_d := T.f_d
  δ j i := T.δ j i + if j = a then u * T.δ b i else 0
  δ_mem j i := by
    refine Submodule.add_mem _ (T.δ_mem j i) ?_
    split_ifs with hj
    · subst hj
      have hm := SetLike.mul_mem_graded hu_mem (T.δ_mem b i)
      rwa [zero_add, ← hdeg] at hm
    · exact Submodule.zero_mem _
  δ_left j i := by
    rw [mul_add, T.δ_left]; congr 1
    split_ifs with hj
    · subst hj; rw [← mul_assoc, hu_l]
    · exact mul_zero _
  δ_right j i := by
    rw [add_mul, T.δ_right]; congr 1
    split_ifs with hj
    · rw [mul_assoc, T.δ_right]
    · exact zero_mul _
  mc j l := by
    have hmul : ∀ i : ι,
        (T.δ j i + if j = a then u * T.δ b i else 0) *
          (T.δ i l + if i = a then u * T.δ b l else 0) =
        T.δ j i * T.δ i l + if j = a then u * (T.δ b i * T.δ i l) else 0 := fun i ↦ by
      by_cases hi : i = a
      · subst hi; simp [hcol]
      · simp only [hi, ↓reduceIte, add_zero, add_mul]
        split_ifs <;> simp [mul_assoc]
    simp_rw [hmul, Finset.sum_add_distrib]
    by_cases hj : j = a
    · subst hj
      simp only [↓reduceIte, ← Finset.mul_sum, map_add, smul_add]
      have hdu' : A.d (u * T.δ b l) = u * A.d (T.δ b l) := by
        rw [DGA.leibniz_left A hu_mem, hdu, zero_mul, zero_add, Int.negOnePow_zero,
          Units.val_one, one_zsmul]
      rw [hdu', ← mul_smul_comm, show ((T.deg j).negOnePow : ℤ) = ((T.deg b).negOnePow : ℤ) by rw [hdeg]]
      calc ∑ i, T.δ j i * T.δ i l + u * ∑ i, T.δ b i * T.δ i l +
            (((T.deg b).negOnePow : ℤ) • A.d (T.δ j l) + u * ((T.deg b).negOnePow : ℤ) • A.d (T.δ b l))
          = (∑ i, T.δ j i * T.δ i l + ((T.deg j).negOnePow : ℤ) • A.d (T.δ j l)) +
            u * (∑ i, T.δ b i * T.δ i l + ((T.deg b).negOnePow : ℤ) • A.d (T.δ b l)) := by
              rw [hdeg, mul_add]; abel
        _ = 0 := by rw [T.mc, T.mc, mul_zero, add_zero]
    · simp only [hj, ↓reduceIte, Finset.sum_const_zero, add_zero]
      exact T.mc j l

set_option maxHeartbeats 400000 in
private lemma isAcyclic_of_elemRowZeroCol {ι : Type} [Fintype ι] [DecidableEq ι]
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
  let x' : (module E).M := (⟨fun j ↦ ent T x j + if j = a then u * ent T x b else 0, fun j ↦ by
    dsimp only [E, elemRowZeroCol]; rw [mul_add, f_ent]; congr 1
    split_ifs with hj
    · subst hj; rw [← mul_assoc, hu_l]
    · exact mul_zero _⟩ : sub E)
  have hx' : x' ∈ (module E).grading (m + 1) := fun j ↦ by
    change ent T x j + (if j = a then u * ent T x b else 0) ∈ A.grading (m + 1 - T.deg j)
    refine Submodule.add_mem _ ((mem_grading_iff T).mp hx j) ?_
    split_ifs with hj
    · subst hj
      have hm := SetLike.mul_mem_graded hu_mem ((mem_grading_iff T).mp hx b)
      rwa [zero_add, ← hdeg] at hm
    · exact Submodule.zero_mem _
  have hdx' : (module E).d x' = 0 := ent_ext E (funext fun j ↦ by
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
  let y : (module T).M := (⟨fun j ↦ ent E y' j - if j = a then u * ent E y' b else 0, fun j ↦ by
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

/-- Pushforward version of `isAcyclic_of_elemRowZeroCol`. -/
private lemma isAcyclic_push_of_elemRowZeroCol {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : A.Hom B) (T : Data A ι) (a b : ι) (hab : a ≠ b) (hdeg : T.deg a = T.deg b)
    (hcol : ∀ j, T.δ j a = 0)
    (u : A.A) (hu_mem : u ∈ A.grading 0) (hdu : A.d u = 0)
    (hu_l : T.f a * u = u)
    (hE : IsAcyclic (push f (elemRowZeroCol T a b hdeg hcol u hu_mem hdu hu_l))) :
    IsAcyclic (push f T) :=
  isAcyclic_of_elemRowZeroCol (push f T) a b hab hdeg
    (fun j ↦ by change f.toAlgebraHom (T.δ j a) = 0; rw [hcol j, map_zero])
    (f.toAlgebraHom u) (f.map_grading 0 _ hu_mem) (by rw [← f.map_d, hdu, map_zero])
    (by change f.toAlgebraHom (T.f a) * _ = _; rw [← map_mul, hu_l])
    (isAcyclic_of_congr
      (T₁ := push f (elemRowZeroCol T a b hdeg hcol u hu_mem hdu hu_l))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun j i ↦ by
        change f.toAlgebraHom (T.δ j i + if j = a then u * T.δ b i else 0) = _
        rw [map_add]; congr 1
        split_ifs <;> simp [push]) hE)

/-- Batch Gaussian elimination of a purely diagonal `α ⊕ α` block (`L→L = R→R = R→L = 0`). -/
theorem isAcyclic_of_diagGauss {S α : Type} [Fintype S] [DecidableEq S]
    [Fintype α] [DecidableEq α]
    (T : Data A (S ⊕ (α ⊕ α))) (T' : Data A S) (s : α → ℤˣ)
    (hdeg_s : ∀ j, T'.deg j = T.deg (.inl j))
    (hf_s : ∀ j, T'.f j = T.f (.inl j))
    (hdeg_p : ∀ c, T.deg (.inr (.inl c)) = T.deg (.inr (.inr c)) + 1)
    (hf_p : ∀ c, T.f (.inr (.inl c)) = T.f (.inr (.inr c)))
    (hLL : ∀ c₁ c₂, T.δ (.inr (.inl c₁)) (.inr (.inl c₂)) = 0)
    (hLR : ∀ c₁ c₂, T.δ (.inr (.inl c₁)) (.inr (.inr c₂)) =
      if c₁ = c₂ then (s c₁ : ℤ) • T.f (.inr (.inl c₁)) else 0)
    (hδ : ∀ j i, T'.δ j i = T.δ (.inl j) (.inl i) -
      ∑ c : α, (s c : ℤ) • (T.δ (.inl j) (.inr (.inr c)) * T.δ (.inr (.inl c)) (.inl i)))
    (hT' : IsAcyclic T') : IsAcyclic T := by
  have hsq : ∀ c, (s c : ℤ) * (s c : ℤ) = 1 := fun c ↦ by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  -- Helper: expand `(module T).d w` at `.inr (.inl c)` when `L` vanishes.
  have hLR_sum : ∀ (w : (module T).M) (c : α),
      ∑ c' : α, T.δ (.inr (.inl c)) (.inr (.inr c')) * ent T w (.inr (.inr c')) =
        (s c : ℤ) • ent T w (.inr (.inr c)) := fun w c ↦ by
    rw [Finset.sum_eq_single c (fun c' _ hc ↦ by rw [hLR c c', ite_eq_right hc.symm, zero_mul]) (by simp),
      hLR c c, ite_eq_left rfl, smul_mul_assoc, hf_p c, f_ent]
  have hR_of_closed : ∀ (w : (module T).M), (module T).d w = 0 →
      (∀ c, ent T w (.inr (.inl c)) = 0) →
      ∀ c, ent T w (.inr (.inr c)) =
        -((s c : ℤ) • ∑ i : S, T.δ (.inr (.inl c)) (.inl i) * ent T w (.inl i)) := by
    intro w hdw hwL c
    have h := congrArg (fun z ↦ (s c : ℤ) • ent T z (.inr (.inl c))) hdw
    rw [ent_d, Fintype.sum_sum_type, Fintype.sum_sum_type, hLR_sum, hwL c, map_zero, smul_zero,
      add_zero] at h
    simp only [hLL, zero_mul, Finset.sum_const_zero, zero_add] at h
    have h0 : ent T 0 (.inr (.inl c)) = 0 := rfl
    rw [h0, smul_zero] at h
    change (s c : ℤ) • (∑ i : S, T.δ (.inr (.inl c)) (.inl i) * ent T w (.inl i) +
      (s c : ℤ) • ent T w (.inr (.inr c))) = 0 at h
    rw [smul_add, smul_smul, hsq c, one_smul] at h
    exact eq_neg_of_add_eq_zero_right h
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  -- Step 1: subtract `d y₀` to kill the `L` entries of `x`.
  let y₀ : (module T).M := (⟨fun p ↦ match p with
    | .inl _ => 0
    | .inr (.inl _) => 0
    | .inr (.inr c) => (s c : ℤ) • ent T x (.inr (.inl c)), fun p ↦ by
    rcases p with _ | c | c
    · exact mul_zero _
    · exact mul_zero _
    · dsimp only; rw [← hf_p c, mul_smul_comm, f_ent]⟩ : sub T)
  have hy₀ : y₀ ∈ (module T).grading m := fun p ↦ by
    rcases p with _ | c | c
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · have hm := zsmul_mem ((mem_grading_iff T).mp hx (.inr (.inl c))) (s c : ℤ)
      change (s c : ℤ) • ent T x (.inr (.inl c)) ∈ A.grading (m - T.deg (.inr (.inr c)))
      rwa [show m - T.deg (.inr (.inr c)) = m + 1 - T.deg (.inr (.inl c)) by have := hdeg_p c; omega]
  let x' : (module T).M := x - (module T).d y₀
  have hx' : x' ∈ (module T).grading (m + 1) := Submodule.sub_mem _ hx ((module T).d_mem m y₀ hy₀)
  have hdx' : (module T).d x' = 0 := by
    change (module T).d (x - (module T).d y₀) = 0
    rw [map_sub, hdx, show (module T).d ((module T).d y₀) = 0 from dLin_dLin T y₀, sub_self]
  have hx'L : ∀ c, ent T x' (.inr (.inl c)) = 0 := fun c ↦ by
    change ent T x (.inr (.inl c)) - ent T ((module T).d y₀) (.inr (.inl c)) = 0
    rw [ent_d, Fintype.sum_sum_type, Fintype.sum_sum_type, hLR_sum]
    have h0S : ∀ i : S, ent T y₀ (.inl i) = 0 := fun _ ↦ rfl
    have h0L : ∀ c' : α, ent T y₀ (.inr (.inl c')) = 0 := fun _ ↦ rfl
    simp only [h0S, h0L, mul_zero, Finset.sum_const_zero, zero_add, map_zero, smul_zero, add_zero]
    change ent T x (.inr (.inl c)) - (s c : ℤ) • ((s c : ℤ) • ent T x (.inr (.inl c))) = 0
    rw [smul_smul, hsq c, one_smul, sub_self]
  have hx'R := hR_of_closed x' hdx' hx'L
  -- Step 2: solve `d_{T'} z_S = x'_S`.
  let xS : (module T').M := (⟨fun j ↦ ent T x' (.inl j), fun j ↦ by rw [hf_s j]; exact f_ent T x' (.inl j)⟩ : sub T')
  have hxS : xS ∈ (module T').grading (m + 1) := fun j ↦ by
    change ent T x' (.inl j) ∈ A.grading (m + 1 - T'.deg j)
    rw [hdeg_s j]; exact (mem_grading_iff T).mp hx' (.inl j)
  have hdxS : (module T').d xS = 0 := ent_ext T' (funext fun j ↦ by
    rw [ent_d]
    have h := congrArg (fun z ↦ ent T z (.inl j)) hdx'
    rw [ent_d, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    change _ = 0 at h
    simp only [hx'L, mul_zero, Finset.sum_const_zero, zero_add] at h
    simp only [hδ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, smul_mul_assoc]
    have hcomm : ∑ i : S, ∑ c : α, (s c : ℤ) •
        (T.δ (.inl j) (.inr (.inr c)) * T.δ (.inr (.inl c)) (.inl i) * ent T' xS i) =
        -(∑ c : α, T.δ (.inl j) (.inr (.inr c)) * ent T x' (.inr (.inr c))) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hx'R c, mul_neg, mul_smul_comm, Finset.mul_sum, Finset.smul_sum, neg_neg]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc]; rfl
    change ∑ i : S, T.δ (.inl j) (.inl i) * ent T' xS i -
      ∑ i : S, ∑ c : α, (s c : ℤ) • (T.δ (.inl j) (.inr (.inr c)) * T.δ (.inr (.inl c)) (.inl i) * ent T' xS i) +
      sgn T' j • A.d (ent T' xS j) = 0
    rw [hcomm, show sgn T' j = sgn T (.inl j) by change ((T'.deg j).negOnePow : ℤ) = _; rw [hdeg_s j]]
    change ∑ i, T.δ (.inl j) (.inl i) * ent T x' (.inl i) - _ + sgn T (.inl j) • A.d (ent T x' (.inl j)) = 0
    rw [sub_neg_eq_add]; exact h)
  obtain ⟨zS, hzS, hdzS⟩ := DifferentialGradedModule.exists_d_eq_of_acyclic hT' m xS hxS hdxS
  -- Step 3: lift `zS` to `y₁` with `d y₁ = x'`.
  let y₁ : (module T).M := (⟨fun p ↦ match p with
    | .inl j => ent T' zS j
    | .inr (.inl _) => 0
    | .inr (.inr c) => -((s c : ℤ) • ∑ i : S, T.δ (.inr (.inl c)) (.inl i) * ent T' zS i), fun p ↦ by
    rcases p with j | c | c
    · rw [← hf_s j]; exact f_ent T' zS j
    · exact mul_zero _
    · dsimp only; rw [← hf_p c, mul_neg, mul_smul_comm, Finset.mul_sum]
      congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, T.δ_left]⟩ : sub T)
  have hy₁ : y₁ ∈ (module T).grading m := fun p ↦ by
    rcases p with j | c | c
    · change ent T' zS j ∈ A.grading (m - T.deg (.inl j))
      rw [← hdeg_s j]; exact (mem_grading_iff T').mp hzS j
    · exact Submodule.zero_mem _
    · refine Submodule.neg_mem _ (zsmul_mem (Submodule.sum_mem _ fun i _ ↦ ?_) _)
      have hzi : ent T' zS i ∈ A.grading (m - T.deg (.inl i)) := by
        have := (mem_grading_iff T').mp hzS i; rwa [hdeg_s i] at this
      have hm := SetLike.mul_mem_graded (T.δ_mem (.inr (.inl c)) (.inl i)) hzi
      rwa [show T.deg (.inl i) - T.deg (.inr (.inl c)) + 1 + (m - T.deg (.inl i)) =
        m - T.deg (.inr (.inr c)) by have := hdeg_p c; omega] at hm
  have hdy₁_S : ∀ j : S, ent T ((module T).d y₁) (.inl j) = ent T x' (.inl j) := fun j ↦ by
    rw [ent_d, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h0L : ∀ c : α, ent T y₁ (.inr (.inl c)) = 0 := fun _ ↦ rfl
    simp only [h0L, mul_zero, Finset.sum_const_zero, zero_add]
    have h := congrArg (fun z ↦ ent T' z j) hdzS
    rw [ent_d] at h
    simp only [hδ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, smul_mul_assoc] at h
    have hcomm : ∑ c : α, T.δ (.inl j) (.inr (.inr c)) * ent T y₁ (.inr (.inr c)) =
        -(∑ i : S, ∑ c : α, (s c : ℤ) •
          (T.δ (.inl j) (.inr (.inr c)) * T.δ (.inr (.inl c)) (.inl i) * ent T' zS i)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change T.δ (.inl j) (.inr (.inr c)) * -((s c : ℤ) • ∑ i : S, T.δ (.inr (.inl c)) (.inl i) * ent T' zS i) = _
      rw [mul_neg, mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc]
    rw [hcomm, show sgn T (.inl j) = sgn T' j by rw [sgn, sgn, hdeg_s j]]
    change ∑ i, T.δ (.inl j) (.inl i) * ent T' zS i + -_ + sgn T' j • A.d (ent T' zS j) = ent T' xS j
    rw [← sub_eq_add_neg]; exact h
  have hdy₁_L : ∀ c : α, ent T ((module T).d y₁) (.inr (.inl c)) = 0 := fun c ↦ by
    rw [ent_d, Fintype.sum_sum_type, Fintype.sum_sum_type, hLR_sum]
    have h0L : ∀ c' : α, ent T y₁ (.inr (.inl c')) = 0 := fun _ ↦ rfl
    simp only [h0L, mul_zero, Finset.sum_const_zero, zero_add, map_zero, smul_zero, add_zero]
    change ∑ i : S, T.δ (.inr (.inl c)) (.inl i) * ent T' zS i +
      (s c : ℤ) • -((s c : ℤ) • ∑ i : S, T.δ (.inr (.inl c)) (.inl i) * ent T' zS i) = 0
    rw [smul_neg, smul_smul, hsq c, one_smul, add_neg_cancel]
  have hdy₁_R : ∀ c : α, ent T ((module T).d y₁) (.inr (.inr c)) = ent T x' (.inr (.inr c)) := fun c ↦ by
    rw [hR_of_closed ((module T).d y₁) (dLin_dLin T y₁) hdy₁_L c, hx'R c]
    simp_rw [hdy₁_S]
  refine ⟨y₀ + y₁, Submodule.add_mem _ hy₀ hy₁, ent_ext T (funext fun p ↦ ?_)⟩
  rw [map_add]
  change ent T ((module T).d y₀) p + ent T ((module T).d y₁) p = ent T x p
  have hp : ent T ((module T).d y₁) p = ent T x' p := by
    rcases p with j | c | c
    · exact hdy₁_S j
    · rw [hdy₁_L c, hx'L c]
    · exact hdy₁_R c
  rw [hp]
  change ent T ((module T).d y₀) p + (ent T x p - ent T ((module T).d y₀) p) = ent T x p
  abel

/-- View an element of `(p1Alg R withPin).A` as an element of `pathAlgebra R (P1V withPin)`. -/
private def p1A {R : Type} [CommRing R] {withPin : Bool} (x : (p1Alg R withPin).A) :
    pathAlgebra R (P1V withPin) := x

private lemma p1A_eq {R : Type} [CommRing R] {withPin : Bool} {x y : (p1Alg R withPin).A}
    (h : p1A x = p1A y) : x = y := h

private lemma p1A_zero {R : Type} [CommRing R] {withPin : Bool} :
    p1A (R := R) (withPin := withPin) 0 = 0 := rfl

private lemma p1A_neg {R : Type} [CommRing R] {withPin : Bool} (x : (p1Alg R withPin).A) :
    p1A (-x) = -p1A x := rfl

private lemma p1A_add {R : Type} [CommRing R] {withPin : Bool} (x y : (p1Alg R withPin).A) :
    p1A (x + y) = p1A x + p1A y := rfl

private lemma p1A_sub {R : Type} [CommRing R] {withPin : Bool} (x y : (p1Alg R withPin).A) :
    p1A (x - y) = p1A x - p1A y := rfl

private lemma p1A_mul {R : Type} [CommRing R] {withPin : Bool} (x y : (p1Alg R withPin).A) :
    p1A (x * y) = p1A x * p1A y := rfl

private lemma p1A_zsmul {R : Type} [CommRing R] {withPin : Bool} (n : ℤ) (x : (p1Alg R withPin).A) :
    p1A (n • x) = n • p1A x := rfl

private lemma p1LocU_eq_p1U {R : Type} [CommRing R] {withPin : Bool} (x : (p1Alg R withPin).A) :
    (p1LocUHom R withPin).toAlgebraHom x = p1U R (p1A x) := rfl

private lemma p1LocU_zero_p1 {R : Type} [CommRing R] {withPin : Bool} :
    (p1LocUHom R withPin).toAlgebraHom (0 : pathAlgebra R (P1V withPin)) = 0 :=
  (p1LocUHom R withPin).toAlgebraHom.map_zero

private lemma p1LocU_zero_a {R : Type} [CommRing R] {withPin : Bool} :
    (p1LocUHom R withPin).toAlgebraHom (0 : (p1Alg R withPin).A) = 0 :=
  (p1LocUHom R withPin).toAlgebraHom.map_zero

private lemma p1U_zero {R : Type} [CommRing R] {withPin : Bool} :
    p1U (R := R) (withPin := withPin) 0 = 0 :=
  (p1LocUHom R withPin).toAlgebraHom.map_zero

private lemma p1U_neg {R : Type} [CommRing R] {withPin : Bool} (x : pathAlgebra R (P1V withPin)) :
    p1U R (-x) = -p1U R x :=
  (p1LocUHom R withPin).toAlgebraHom.map_neg x

private lemma p1U_add {R : Type} [CommRing R] {withPin : Bool} (x y : pathAlgebra R (P1V withPin)) :
    p1U R (x + y) = p1U R x + p1U R y :=
  (p1LocUHom R withPin).toAlgebraHom.map_add x y

private lemma p1U_sub {R : Type} [CommRing R] {withPin : Bool} (x y : pathAlgebra R (P1V withPin)) :
    p1U R (x - y) = p1U R x - p1U R y :=
  (p1LocUHom R withPin).toAlgebraHom.map_sub x y

private lemma p1U_mul {R : Type} [CommRing R] {withPin : Bool} (x y : pathAlgebra R (P1V withPin)) :
    p1U R (x * y) = p1U R x * p1U R y :=
  (p1LocUHom R withPin).toAlgebraHom.map_mul x y

private def toA {R : Type} [CommRing R] {withPin : Bool} (x : pathAlgebra R (P1V withPin)) :
    (p1Alg R withPin).A := x

private lemma p1A_toA {R : Type} [CommRing R] {withPin : Bool} (x : pathAlgebra R (P1V withPin)) :
    p1A (toA x) = x := rfl

private def uP1 {R : Type} [CommRing R] {withPin : Bool} (x : pathAlgebra R (P1V withPin)) :
    (p1LocU R withPin).A := (p1LocUHom R withPin).toAlgebraHom x

private lemma uP1_zero {R : Type} [CommRing R] {withPin : Bool} :
    uP1 (R := R) (withPin := withPin) 0 = 0 :=
  (p1LocUHom R withPin).toAlgebraHom.map_zero

private lemma uP1_neg {R : Type} [CommRing R] {withPin : Bool} (x : pathAlgebra R (P1V withPin)) :
    uP1 (-x) = -uP1 x :=
  (p1LocUHom R withPin).toAlgebraHom.map_neg x

private lemma uP1_add {R : Type} [CommRing R] {withPin : Bool} (x y : pathAlgebra R (P1V withPin)) :
    uP1 (x + y) = uP1 x + uP1 y :=
  (p1LocUHom R withPin).toAlgebraHom.map_add x y

private lemma uP1_sub {R : Type} [CommRing R] {withPin : Bool} (x y : pathAlgebra R (P1V withPin)) :
    uP1 (x - y) = uP1 x - uP1 y :=
  (p1LocUHom R withPin).toAlgebraHom.map_sub x y

private lemma uP1_mul {R : Type} [CommRing R] {withPin : Bool} (x y : pathAlgebra R (P1V withPin)) :
    uP1 (x * y) = uP1 x * uP1 y :=
  (p1LocUHom R withPin).toAlgebraHom.map_mul x y

private lemma push_δ_uP1 {R : Type} [CommRing R] {withPin : Bool} {ι : Type} [Fintype ι]
    (C : Data (p1Alg R withPin) ι) (j i : ι) :
    (push (p1LocUHom R withPin) C).δ j i = uP1 (p1A (C.δ j i)) := rfl

private lemma push_f_uP1 {R : Type} [CommRing R] {withPin : Bool} {ι : Type} [Fintype ι]
    (C : Data (p1Alg R withPin) ι) (i : ι) :
    (push (p1LocUHom R withPin) C).f i = uP1 (p1A (C.f i)) := rfl

private lemma p1A_shift {R : Type} [CommRing R] {withPin : Bool} {ι : Type} [Fintype ι]
    (T : Data (p1Alg R withPin) ι) (c : ℤ) (j i : ι) :
    p1A ((shift T c).δ j i) = (c.negOnePow : ℤ) • p1A (T.δ j i) := rfl

private lemma p1A_changeSign_δ {R : Type} [CommRing R] {withPin : Bool} {ι : Type} [Fintype ι]
    (T : Data (p1Alg R withPin) ι) (ε : ι → ℤˣ) (j i : ι) :
    p1A ((changeSign T ε).δ j i) = ((ε j * ε i : ℤˣ) : ℤ) • p1A (T.δ j i) := rfl

private lemma p1A_reindex_δ {R : Type} [CommRing R] {withPin : Bool} {ι ι' : Type} [Fintype ι] [Fintype ι']
    (T : Data (p1Alg R withPin) ι) (e : ι' ≃ ι) (j i : ι') :
    p1A ((reindex T e).δ j i) = p1A (T.δ (e j) (e i)) := rfl

private lemma p1A_subBy_δ {R : Type} [CommRing R] {withPin : Bool} {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Data (p1Alg R withPin) ι) (p : ι → Prop) [DecidablePred p] (hp) (j i : { x // p x }) :
    p1A ((subBy T p hp).δ j i) = p1A (T.δ j.1 i.1) := rfl

private lemma p1A_quotBy_δ {R : Type} [CommRing R] {withPin : Bool} {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Data (p1Alg R withPin) ι) (p : ι → Prop) [DecidablePred p] (hp) (j i : { x // ¬ p x }) :
    p1A ((quotBy T p hp).δ j i) = p1A (T.δ j.1 i.1) := rfl

private lemma p1A_cone_δ {R : Type} [CommRing R] {withPin : Bool} {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    {T₁ : Data (p1Alg R withPin) ι₁} {T₂ : Data (p1Alg R withPin) ι₂} (F : MapData T₁ T₂) (j i : ι₂ ⊕ ι₁) :
    p1A ((cone F).δ j i) = match j, i with
      | .inl j, .inl i => p1A (T₂.δ j i)
      | .inl j, .inr i => p1A (F.φ j i)
      | .inr _, .inl _ => 0
      | .inr j, .inr i => -p1A (T₁.δ j i) := by
  rcases j with j | j <;> rcases i with i | i <;> rfl

private lemma elemRowZeroCol_δ_p1 {R : Type} [CommRing R] {withPin : Bool} {ι : Type}
    [Fintype ι] [DecidableEq ι]
    (T : Data (p1Alg R withPin) ι) (a b : ι) (hdeg hcol u hu hdu hul) (j i : ι) :
    p1A ((elemRowZeroCol T a b hdeg hcol u hu hdu hul).δ j i) =
      p1A (T.δ j i) + if j = a then p1A u * p1A (T.δ b i) else 0 := rfl

private lemma p1A_mkP1Col {R : Type} [CommRing R] {withPin : Bool} {n : ℕ}
    (v : Fin n → P1V withPin) (deg : Fin n → ℤ)
    (δ : Fin n → Fin n → pathAlgebra R (P1V withPin)) (hs) (hmc) (j i : Fin n) :
    p1A ((mkP1Col (withPin := withPin) n v deg δ hs hmc).δ j i) = δ j i := rfl

/-- Build a `MapData` over `p1Alg R withPin` with chain condition stated in `pathAlgebra R (P1V withPin)`. -/
private def mkP1Map {R : Type} [CommRing R] {withPin : Bool} {s s' : ℕ}
    (T : Data (p1Alg R withPin) (Fin s)) (T' : Data (p1Alg R withPin) (Fin s'))
    (v : Fin s → P1V withPin) (v' : Fin s' → P1V withPin)
    (hf : ∀ i, T.f i = eP1 R (v i).toFin) (hf' : ∀ j, T'.f j = eP1 R (v' j).toFin)
    (φ : Fin s' → Fin s → pathAlgebra R (P1V withPin))
    (hspec : ∀ j i, HasSpec R (v' j) (v i) (T.deg i - T'.deg j) (φ j i))
    (hchain : ∀ j l, ∑ i, p1A (T'.δ j i) * φ i l +
      sgn T' j • dP1 R (φ j l) = ∑ i, φ j i * p1A (T.δ i l)) :
    MapData T T' where
  φ := φ
  mem j i := (hspec j i).deg
  left j i := by rw [hf' j]; exact (hspec j i).left
  right j i := by rw [hf i]; exact (hspec j i).right
  chain := hchain

private lemma p1A_mkP1Map {R : Type} [CommRing R] {withPin : Bool} {s s' : ℕ}
    (T : Data (p1Alg R withPin) (Fin s)) (T' : Data (p1Alg R withPin) (Fin s'))
    (v : Fin s → P1V withPin) (v' : Fin s' → P1V withPin)
    (hf : ∀ i, T.f i = eP1 R (v i).toFin) (hf' : ∀ j, T'.f j = eP1 R (v' j).toFin)
    (φ : Fin s' → Fin s → pathAlgebra R (P1V withPin)) (hs) (hc) (j : Fin s') (i : Fin s) :
    p1A ((mkP1Map T T' v v' hf hf' φ hs hc).φ j i) = φ j i := rfl

/-- `p1TestU_acyclic` specialized to a `DrinfeldTest` index with `push (p1LocUHom R withPin)`. -/
private lemma push_test_acyclic (R : Type) [CommRing R] (withPin : Bool) (k : Fin 10) :
    IsAcyclic (push (p1LocUHom R withPin)
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
        (p1TestsU R withPin k))) :=
  p1TestU_acyclic R withPin k

/-! ### Differential helpers for `p1Alg` -/

section DP1Helpers

variable (R : Type) [CommRing R] {withPin : Bool}

private lemma sgn_negOnePow_0 : (Int.negOnePow 0 : ℤ) = 1 := rfl
private lemma sgn_negOnePow_1 : (Int.negOnePow 1 : ℤ) = -1 := rfl
private lemma sgn_negOnePow_2 : (Int.negOnePow 2 : ℤ) = 1 := rfl
private lemma sgn_negOnePow_neg1 : (Int.negOnePow (-1) : ℤ) = -1 := rfl
private lemma sgn_negOnePow_neg2 : (Int.negOnePow (-2) : ℤ) = 1 := rfl
private lemma sgn_negOnePow_neg3 : (Int.negOnePow (-3) : ℤ) = -1 := rfl

private lemma dP1_c0_mul_neg1_mul_c0 {a b c d_ : P1V withPin}
    {x y z : pathAlgebra R (P1V withPin)} {dy : ℤ}
    (hx : Closed0 R a b x) (hy : HasSpec R b c dy y) (hz : Closed0 R c d_ z) :
    dP1 R (x * y * z) = x * dP1 R y * z := by
  rw [dP1_mul_right_closed R (hx.spec.mul hy) hz.closed, dP1_mul_deg0 R hx.spec hx.closed]

private lemma dP1_abvR (w : Fin 3) (k : Fin 4) :
    dP1 (withPin := withPin) R (pA R (.abvR w k) rfl) = p1LabelBoundary R (.abvR w k) :=
  dP1_pA R (.abvR w k) rfl

private lemma dP1_cR (k : Fin 5) :
    dP1 (withPin := withPin) R (acR R k) = p1LabelBoundary R (.cR k) :=
  dP1_pA R (.cR k) rfl

private lemma dP1_t_q0R (k : Fin 2) :
    dP1 (withPin := withPin) R (at_ R * aq0R R k) =
      at_ R * aq0 R k.castSucc * yQ R - at_ R * aq0 R k.succ * xQ R := by
  rw [dP1_mul_deg0 R (c0_t R).spec (c0_t R).closed, dP1_pA]
  fin_cases k <;> simp only [p1LabelBoundary, mul_sub, mul_assoc] <;> rfl

private lemma dP1_t_q1R (k : Fin 2) :
    dP1 (withPin := withPin) R (at_ R * aq1R R k) =
      at_ R * aq1 R k.castSucc * yQ R - at_ R * aq1 R k.succ * xQ R := by
  rw [dP1_mul_deg0 R (c0_t R).spec (c0_t R).closed, dP1_pA]
  fin_cases k <;> simp only [p1LabelBoundary, mul_sub, mul_assoc] <;> rfl

private lemma dP1_t_VR (k : Fin 3) :
    dP1 (withPin := withPin) R (at_ R * aVR R k) =
      at_ R * aV R k.castSucc * yQ R - at_ R * aV R k.succ * xQ R := by
  rw [dP1_mul_deg0 R (c0_t R).spec (c0_t R).closed, dP1_pA]
  fin_cases k <;> simp only [p1LabelBoundary, mul_sub, mul_assoc] <;> rfl

/-- Helper for `HasSpec` of `r1_k * t * V_l`. -/
private lemma c0_tV (k : Fin 4) : Closed0 (withPin := withPin) R 4 6 (at_ R * aV R k) :=
  (c0_t R).mul (c0_aV R k)
private lemma c0_tq0 (k : Fin 3) : Closed0 (withPin := withPin) R 4 6 (at_ R * aq0 R k) :=
  (c0_t R).mul (c0_aq0 R k)
private lemma c0_tq1 (k : Fin 3) : Closed0 (withPin := withPin) R 4 6 (at_ R * aq1 R k) :=
  (c0_t R).mul (c0_aq1 R k)

/-- `mkForkT f g`: `E (4, 0), Q₀ (6, 0) --(t*f, g)--> Q₁ (7, -1)` is acyclic whenever
`mkFork3 5 6 7 f g` is acyclic (combining with `p1TestTInv`). -/
private def mkForkT (f g : pathAlgebra R (P1V withPin))
    (hf : Closed0 R 5 7 f) (hg : Closed0 R 6 7 g) : Data (p1Alg R withPin) (Fin 3) :=
  mkP1Col 3 ![4, 6, 7] ![0, 0, -1]
    (fun j i ↦ match j.1, i.1 with
      | 0, 2 => at_ R * f
      | 1, 2 => g
      | _, _ => 0)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact HasSpec.zero R | exact ((c0_t R).mul hf).spec | exact hg.spec)
    (fun j l ↦ by
      fin_cases j <;> fin_cases l <;>
        simp [Fin.sum_univ_three, ((c0_t R).mul hf).closed, hg.closed])

set_option maxHeartbeats 400000 in
private lemma isAcyclic_push_mkForkT (f g : pathAlgebra R (P1V withPin))
    (hf : Closed0 R 5 7 f) (hg : Closed0 R 6 7 g)
    (hF3 : IsAcyclic (push (p1LocUHom R withPin)
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
        (mkFork3 R 5 6 7 f g hf hg)))) :
    IsAcyclic (push (p1LocUHom R withPin) (mkForkT R f g hf hg)) := by
  let T3 : Data (p1Alg R withPin) (Fin 3) :=
    @DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
      (mkFork3 R 5 6 7 f g hf hg)
  let F : MapData T3 (mkForkT R f g hf hg) :=
    mkP1Map T3 (mkForkT R f g hf hg) ![5, 6, 7] ![4, 6, 7]
      (fun i ↦ by fin_cases i <;> rfl) (fun j ↦ by fin_cases j <;> rfl)
      (fun j i ↦ match j.1, i.1 with
        | 0, 0 => at_ R
        | 1, 1 => eP1 R 6
        | 2, 2 => eP1 R 7
        | _, _ => 0)
      (fun j i ↦ by
        fin_cases j <;> fin_cases i <;> dsimp only
        · exact (c0_t R).spec
        · exact HasSpec.zero R
        · exact HasSpec.zero R
        · exact HasSpec.zero R
        · exact hs_eP1 R 6
        · exact HasSpec.zero R
        · exact HasSpec.zero R
        · exact HasSpec.zero R
        · exact hs_eP1 R 7)
      (fun j l ↦ by
        fin_cases j <;> fin_cases l <;>
          dsimp only [T3, mkFork3, mkForkT, mkP1Test, mkP1Col, DrinfeldTest.toTwistCol, sgn, p1A] <;>
          (try simp only [↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero]) <;>
          simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, Fin.val_castSucc, Fin.val_last,
            zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero,
            (c0_t R).closed, eP1_d,
            mul_eP1_right R ((c0_t R).mul hf).spec 7, mul_eP1_right R hg.spec 7,
            eP1_mul_left R hg.spec 6])
  let p : Fin 3 ⊕ Fin 3 → Bool | .inl 0 | .inr 0 => true | _ => false
  have hp : ∀ j i, p i = true → ¬ p j = true → (cone F).δ j i = 0 := by
    rintro (j | j) (i | i) hi hj <;> fin_cases i
    · fin_cases j
      · exact absurd rfl hj
      · rfl
      · rfl
    · simp [p] at hi
    · simp [p] at hi
    · fin_cases j
      · exact absurd rfl hj
      · rfl
      · rfl
    · simp [p] at hi
    · simp [p] at hi
    · fin_cases j <;> rfl
    · simp [p] at hi
    · simp [p] at hi
    · fin_cases j
      · exact absurd rfl hj
      · change -(0 : pathAlgebra R (P1V withPin)) = 0; exact neg_zero
      · change -(0 : pathAlgebra R (P1V withPin)) = 0; exact neg_zero
    · simp [p] at hi
    · simp [p] at hi
  refine isAcyclic_push_target_of_cone (p1LocUHom R withPin) F hF3
    (isAcyclic_push_of_split (p1LocUHom R withPin) (cone F) (fun x ↦ p x = true) hp ?_ ?_)
  · let eS : { x : Fin 3 ⊕ Fin 3 // p x = true } ≃ Fin 2 :=
      { toFun := fun ⟨x, _⟩ ↦ match x with | .inl _ => 0 | .inr _ => 1
        invFun := fun k ↦ match k.1 with | 0 => ⟨.inl 0, rfl⟩ | _ => ⟨.inr 0, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with ⟨_ | k, hk⟩ | ⟨_ | k, hk⟩
          · rfl
          · simp [p] at hx
          · rfl
          · simp [p] at hx
        right_inv := fun k ↦ by fin_cases k <;> rfl }
    refine isAcyclic_push_of_congr (p1LocUHom R withPin)
      (T₁ := reindex (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
        (p1TestsU R withPin 0)) eS)
      (fun ⟨x, hx⟩ ↦ by rcases x with ⟨_ | k, _⟩ | ⟨_ | k, _⟩ <;> first | rfl | simp [p] at hx)
      (fun ⟨x, hx⟩ ↦ by rcases x with ⟨_ | k, _⟩ | ⟨_ | k, _⟩ <;> first | rfl | simp [p] at hx)
      (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
        rcases j with ⟨_ | _, _⟩ | ⟨_ | _, _⟩ <;> rcases i with ⟨_ | _, _⟩ | ⟨_ | _, _⟩ <;>
          first | (simp [p] at hj; done) | (simp [p] at hi; done) |
            (dsimp only [eS, reindex, subBy, cone, F, mkP1Map, T3, mkFork3, mkForkT, mkP1Test,
              mkP1Col, DrinfeldTest.toTwistCol]; first | rfl | exact neg_zero.symm))
      (isAcyclic_push_reindex (p1LocUHom R withPin) eS (push_test_acyclic R withPin 0))
  · let eQ : Fin 2 ⊕ Fin 2 ≃ { x : Fin 3 ⊕ Fin 3 // ¬ p x = true } :=
      { toFun := fun x ↦ match x with
          | .inl 0 => ⟨.inl 1, by simp [p]⟩ | .inl 1 => ⟨.inl 2, by simp [p]⟩
          | .inr 0 => ⟨.inr 1, by simp [p]⟩ | .inr 1 => ⟨.inr 2, by simp [p]⟩
        invFun := fun ⟨x, hx⟩ ↦ match x with
          | .inl 1 => .inl 0 | .inl 2 => .inl 1
          | .inr 1 => .inr 0 | .inr 2 => .inr 1
          | .inl 0 | .inr 0 => by simp [p] at hx
        left_inv := fun x ↦ by rcases x with a | a <;> fin_cases a <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with a | a <;> fin_cases a <;> first | (simp [p] at hx; done) | rfl }
    exact isAcyclic_push_pairMatch_equiv (p1LocUHom R withPin) (quotBy (cone F) _ hp) eQ (fun _ ↦ 1)
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
      (fun a b ↦ by
        fin_cases a <;> fin_cases b
        · simp only [↓reduceIte, Units.val_one, one_zsmul]; rfl
        · simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]; rfl
        · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; rfl
        · simp only [↓reduceIte, Units.val_one, one_zsmul]; rfl)

end DP1Helpers

end Helpers

/-! ## Section 2: Reduced complexes `succC0Data` and `succC1Data` -/

section ReducedData

variable (R : Type) [CommRing R] (withPin : Bool)

/-- Reduced 6-vertex Triangle-1(0) successor complex (`Tri1_0'` after cancelling `r0c 0..2`):
`p1 (0, deg 1), r0a 0, r0a 1, r0b 0, r0b 1 (4, deg 0), r0q (6, deg -1)`. -/
def succC0Data : Data (p1Alg R withPin) (Fin 6) :=
  mkP1Col 6 ![0, 4, 4, 4, 4, 6] ![1, 0, 0, 0, 0, -1]
    (fun j i ↦ match j.1, i.1 with
      | 0, 1 => xP R * pa0 R
      | 0, 2 => xP R * pa1 R
      | 0, 3 => yP R * pb0 R
      | 0, 4 => yP R * pb1 R
      | 0, 5 => succH1_r0q R
      | 1, 5 => at_ R * aq0 R 1
      | 2, 5 => at_ R * aq0 R 2
      | 3, 5 => at_ R * aq1 R 0
      | 4, 5 => at_ R * aq1 R 1
      | _, _ => 0)
    (fun j i ↦ by
      rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
      · exact ((c0_xP R).mul (c0_pa0 R)).spec
      · exact ((c0_xP R).mul (c0_pa1 R)).spec
      · exact ((c0_yP R).mul (c0_pb0 R)).spec
      · exact ((c0_yP R).mul (c0_pb1 R)).spec
      · exact hs_succH1_r0q R
      · exact ((c0_t R).mul (c0_aq0 R 1)).spec
      · exact ((c0_t R).mul (c0_aq0 R 2)).spec
      · exact ((c0_t R).mul (c0_aq1 R 0)).spec
      · exact ((c0_t R).mul (c0_aq1 R 1)).spec
      · exact HasSpec.zero R)
    (fun j l ↦ by
      simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, Fin.val_castSucc, Fin.val_last]
      fin_cases j <;> fin_cases l <;>
        (simp only [zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero,
          Fin.zero_eta, ← Fin.succ_mk, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
          Int.negOnePow_zero, Int.negOnePow_one, Units.val_one, Units.val_neg,
          neg_one_zsmul, one_zsmul];
         try (simp only [((c0_xP R).mul (c0_pa0 R)).closed, ((c0_xP R).mul (c0_pa1 R)).closed,
           ((c0_yP R).mul (c0_pb0 R)).closed, ((c0_yP R).mul (c0_pb1 R)).closed,
           ((c0_t R).mul (c0_aq0 R _)).closed, ((c0_t R).mul (c0_aq1 R _)).closed,
           dP1_succH1_r0q, smul_zero, add_zero, neg_one_zsmul, ← mul_assoc] <;> abel)))

set_option maxHeartbeats 800000 in
/-- Reduced 8-vertex Triangle-1(1) successor complex (`Tri1_1'` after cancelling `p0x, p0y,
r1c 0..3`): `p0r (1, deg 0), r1a 0..2, r1b 0..2 (4, deg -1), r1q (7, deg -2)`. -/
def succC1Data : Data (p1Alg R withPin) (Fin 8) :=
  mkP1Col 8 ![1, 4, 4, 4, 4, 4, 4, 7] ![0, -1, -1, -1, -1, -1, -1, -2]
    (fun j i ↦ match j.1, i.1 with
      | 0, 1 => -(pa0 R)
      | 0, 2 => -(pa1 R)
      | 0, 5 => -(pb0 R)
      | 0, 6 => -(pb1 R)
      | 0, 7 => succH0_r1q_r R
      | 1, 7 => -(at_ R * aq0 R 0 * yQ R)
      | 2, 7 => -(at_ R * aq0 R 1 * yQ R)
      | 3, 7 => -(at_ R * aq0 R 2 * yQ R)
      | 4, 7 => -(at_ R * aq1 R 0 * xQ R)
      | 5, 7 => -(at_ R * aq1 R 1 * xQ R)
      | 6, 7 => -(at_ R * aq1 R 2 * xQ R)
      | _, _ => 0)
    (fun j i ↦ by
      rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
      · exact (c0_pa0 R).neg.spec
      · exact (c0_pa1 R).neg.spec
      · exact (c0_pb0 R).neg.spec
      · exact (c0_pb1 R).neg.spec
      · exact hs_succH0_r1q_r R
      · exact (((c0_t R).mul (c0_aq0 R 0)).mul (c0_yQ R)).neg.spec
      · exact (((c0_t R).mul (c0_aq0 R 1)).mul (c0_yQ R)).neg.spec
      · exact (((c0_t R).mul (c0_aq0 R 2)).mul (c0_yQ R)).neg.spec
      · exact (((c0_t R).mul (c0_aq1 R 0)).mul (c0_xQ R)).neg.spec
      · exact (((c0_t R).mul (c0_aq1 R 1)).mul (c0_xQ R)).neg.spec
      · exact (((c0_t R).mul (c0_aq1 R 2)).mul (c0_xQ R)).neg.spec
      · exact HasSpec.zero R)
    (fun j l ↦ by
      simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, Fin.val_castSucc, Fin.val_last]
      fin_cases j <;> fin_cases l <;>
        (simp only [zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero];
         try (simp only [map_neg, neg_zero, smul_zero, neg_mul_neg,
           Fin.zero_eta, ← Fin.succ_mk, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
           Int.negOnePow_zero, Units.val_one, one_zsmul,
           (c0_pa0 R).closed, (c0_pa1 R).closed, (c0_pb0 R).closed, (c0_pb1 R).closed,
           (((c0_t R).mul (c0_aq0 R _)).mul (c0_yQ R)).closed,
           (((c0_t R).mul (c0_aq1 R _)).mul (c0_xQ R)).closed,
           dP1_succH0_r1q_r, ← mul_assoc] <;> abel)))

end ReducedData

/-! ## Section 3: Part 1 — `succG1Data` and `succC0_acyclic` -/

section Part1

variable (R : Type) [CommRing R] {withPin : Bool}

private def g1_1x_q : pathAlgebra R (P1V withPin) :=
  ah1 R * xR R * ar2 R +
    (tri1Alpha R 0 * (at_ R * aV R 0) + tri1Alpha R 1 * (at_ R * aV R 1) +
     tri1Alpha R 2 * (at_ R * aV R 2) + tri1Alpha R 3 * (at_ R * aV R 3))

private def g1_1y_q : pathAlgebra R (P1V withPin) :=
  ah1 R * yR R * ar2 R -
    ah1 R * aaR R 0 * (at_ R * aq0 R 0) + ah1 R * aaR R 1 * (at_ R * aq0 R 1) +
    ah1 R * aaR R 2 * (at_ R * aq0 R 2) -
    ah1 R * abR R 0 * (at_ R * aq1 R 0) + ah1 R * abR R 1 * (at_ R * aq1 R 1) +
    ah1 R * abR R 2 * (at_ R * aq1 R 2) +
    (tri1Beta R 0 * (at_ R * aV R 0) + tri1Beta R 1 * (at_ R * aV R 1) +
     tri1Beta R 2 * (at_ R * aV R 2) + tri1Beta R 3 * (at_ R * aV R 3))

private def g1_0_q : pathAlgebra R (P1V withPin) :=
  ah0 R * ar2 R -
    (tri1Gamma R 0 * (at_ R * aV R 0) + tri1Gamma R 1 * (at_ R * aV R 1) +
     tri1Gamma R 2 * (at_ R * aV R 2) + tri1Gamma R 3 * (at_ R * aV R 3))

private lemma hs_g1_1x_q : HasSpec (withPin := withPin) R 1 6 (-1) (g1_1x_q R) :=
  (((c0_h1 R).mul (c0_xR R)).spec.mul (HasSpec.ofLabel R .rel2 rfl)).add
    (((((hs_tri1Alpha R 0).mul (c0_tV R 0).spec).add ((hs_tri1Alpha R 1).mul (c0_tV R 1).spec)).add
      ((hs_tri1Alpha R 2).mul (c0_tV R 2).spec)).add ((hs_tri1Alpha R 3).mul (c0_tV R 3).spec))

private lemma hs_g1_1y_q : HasSpec (withPin := withPin) R 1 6 (-1) (g1_1y_q R) :=
  ((((((((c0_h1 R).mul (c0_yR R)).spec.mul (HasSpec.ofLabel R .rel2 rfl)).sub
    (((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 0 0) rfl)).mul (c0_tq0 R 0).spec)).add
    (((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 0 1) rfl)).mul (c0_tq0 R 1).spec)).add
    (((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 0 2) rfl)).mul (c0_tq0 R 2).spec)).sub
    (((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)).mul (c0_tq1 R 0).spec)).add
    (((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)).mul (c0_tq1 R 1).spec)).add
    (((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)).mul (c0_tq1 R 2).spec) |>.add
    (((((hs_tri1Beta R 0).mul (c0_tV R 0).spec).add ((hs_tri1Beta R 1).mul (c0_tV R 1).spec)).add
      ((hs_tri1Beta R 2).mul (c0_tV R 2).spec)).add ((hs_tri1Beta R 3).mul (c0_tV R 3).spec))

private lemma hs_g1_0_q : HasSpec (withPin := withPin) R 0 6 (-2) (g1_0_q R) :=
  ((HasSpec.ofLabel R .h0 rfl).mul (HasSpec.ofLabel R .rel2 rfl)).sub
    (((((hs_tri1Gamma R 0).mul (c0_tV R 0).spec).add ((hs_tri1Gamma R 1).mul (c0_tV R 1).spec)).add
      ((hs_tri1Gamma R 2).mul (c0_tV R 2).spec)).add ((hs_tri1Gamma R 3).mul (c0_tV R 3).spec))

private lemma dP1_g1_1x_q :
    dP1 (withPin := withPin) R (g1_1x_q R) =
      pa0 R * (at_ R * aq0 R 0) + pa1 R * (at_ R * aq0 R 1) + ah1 R * xR R * aa R 2 * (at_ R * aq0 R 2) +
      pb0 R * (at_ R * aq1 R 0) + pb1 R * (at_ R * aq1 R 1) + ah1 R * xR R * ab R 2 * (at_ R * aq1 R 2) := by
  unfold g1_1x_q
  simp only [map_add]
  rw [dP1_mul_deg0 R ((c0_h1 R).mul (c0_xR R)).spec ((c0_h1 R).mul (c0_xR R)).closed, dP1_ar2,
    dP1_mul_right_closed R (hs_tri1Alpha R 0) (c0_tV R 0).closed,
    dP1_mul_right_closed R (hs_tri1Alpha R 1) (c0_tV R 1).closed,
    dP1_mul_right_closed R (hs_tri1Alpha R 2) (c0_tV R 2).closed,
    dP1_mul_right_closed R (hs_tri1Alpha R 3) (c0_tV R 3).closed]
  simp only [dP1_tri1Alpha, dot3, dot4, pa0, pa1, pb0, pb1, mul_add, mul_sub, mul_assoc]
  abel

private lemma dP1_g1_1y_q :
    dP1 (withPin := withPin) R (g1_1y_q R) =
      pa0 R * (at_ R * aq0 R 1) + pa1 R * (at_ R * aq0 R 2) +
      pb0 R * (at_ R * aq1 R 1) + pb1 R * (at_ R * aq1 R 2) := by
  unfold g1_1y_q
  simp only [map_add, map_sub]
  rw [dP1_mul_deg0 R ((c0_h1 R).mul (c0_yR R)).spec ((c0_h1 R).mul (c0_yR R)).closed, dP1_ar2,
    dP1_c0_mul_neg1_mul_c0 R (c0_h1 R) (HasSpec.ofLabel R (.abvR 0 0) rfl) (c0_tq0 R 0),
    dP1_c0_mul_neg1_mul_c0 R (c0_h1 R) (HasSpec.ofLabel R (.abvR 0 1) rfl) (c0_tq0 R 1),
    dP1_c0_mul_neg1_mul_c0 R (c0_h1 R) (HasSpec.ofLabel R (.abvR 0 2) rfl) (c0_tq0 R 2),
    dP1_c0_mul_neg1_mul_c0 R (c0_h1 R) (HasSpec.ofLabel R (.abvR 1 0) rfl) (c0_tq1 R 0),
    dP1_c0_mul_neg1_mul_c0 R (c0_h1 R) (HasSpec.ofLabel R (.abvR 1 1) rfl) (c0_tq1 R 1),
    dP1_c0_mul_neg1_mul_c0 R (c0_h1 R) (HasSpec.ofLabel R (.abvR 1 2) rfl) (c0_tq1 R 2),
    dP1_mul_right_closed R (hs_tri1Beta R 0) (c0_tV R 0).closed,
    dP1_mul_right_closed R (hs_tri1Beta R 1) (c0_tV R 1).closed,
    dP1_mul_right_closed R (hs_tri1Beta R 2) (c0_tV R 2).closed,
    dP1_mul_right_closed R (hs_tri1Beta R 3) (c0_tV R 3).closed]
  simp only [dP1_abvR, dP1_tri1Beta, p1LabelBoundary, dot3, dot4, pa0, pa1, pb0, pb1,
    mul_add, mul_sub, sub_mul, add_mul, mul_assoc]
  abel

private lemma dP1_g1_0_q :
    dP1 (withPin := withPin) R (g1_0_q R) =
      yP R * g1_1x_q R - xP R * g1_1y_q R -
      (spa0 R * (at_ R * aq0 R 0) - spa1 R * (at_ R * aq0 R 1) +
        (yP R * ah1 R * aaR R 3 - spa2 R) * (at_ R * aq0 R 2) +
       spb0 R * (at_ R * aq1 R 0) - spb1 R * (at_ R * aq1 R 1) +
        (yP R * ah1 R * abR R 3 - spb2 R) * (at_ R * aq1 R 2)) := by
  unfold g1_0_q g1_1x_q g1_1y_q spa0 spa1 spa2 spb0 spb1 spb2
  simp only [map_add, map_sub]
  rw [dP1_mul_degNeg1 R (HasSpec.ofLabel R .h0 rfl), dP1_pA, dP1_ar2,
    dP1_mul_right_closed R (hs_tri1Gamma R 0) (c0_tV R 0).closed,
    dP1_mul_right_closed R (hs_tri1Gamma R 1) (c0_tV R 1).closed,
    dP1_mul_right_closed R (hs_tri1Gamma R 2) (c0_tV R 2).closed,
    dP1_mul_right_closed R (hs_tri1Gamma R 3) (c0_tV R 3).closed]
  simp only [dP1_tri1Gamma, p1LabelBoundary, dot3, dot4, mul_add, add_mul, mul_sub, sub_mul,
    neg_mul, mul_neg, mul_assoc]
  abel

private def g1Deg (i : Fin 10) : ℤ := match i.1 with | 0 => 1 | 1 | 2 => 0 | 9 => -2 | _ => -1

set_option maxHeartbeats 800000 in
/-- Intermediate 10-vertex complex `succG1Data` (`RHom(𝒪(-2), P → E² → Q)`). -/
private def succG1Data : Data (p1Alg R withPin) (Fin 10) :=
  mkP1Col 10 ![0, 1, 1, 4, 4, 4, 4, 4, 4, 6] g1Deg
    (fun j i ↦ match j.1, i.1 with
      | 0, 1 => yP R
      | 0, 2 => -(xP R)
      | 1, 3 => pa0 R | 1, 4 => pa1 R | 1, 5 => ah1 R * xR R * aa R 2
      | 1, 6 => pb0 R | 1, 7 => pb1 R | 1, 8 => ah1 R * xR R * ab R 2
      | 2, 4 => pa0 R | 2, 5 => pa1 R | 2, 7 => pb0 R | 2, 8 => pb1 R
      | 0, 3 => spa0 R | 0, 4 => -(spa1 R) | 0, 5 => yP R * ah1 R * aaR R 3 - spa2 R
      | 0, 6 => spb0 R | 0, 7 => -(spb1 R) | 0, 8 => yP R * ah1 R * abR R 3 - spb2 R
      | 3, 9 => -(at_ R * aq0 R 0) | 4, 9 => -(at_ R * aq0 R 1) | 5, 9 => -(at_ R * aq0 R 2)
      | 6, 9 => -(at_ R * aq1 R 0) | 7, 9 => -(at_ R * aq1 R 1) | 8, 9 => -(at_ R * aq1 R 2)
      | 1, 9 => g1_1x_q R | 2, 9 => g1_1y_q R | 0, 9 => g1_0_q R
      | _, _ => 0)
    (fun j i ↦ by
      rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
      · exact (c0_yP R).spec
      · exact (c0_xP R).neg.spec
      · exact (c0_pa0 R).spec
      · exact (c0_pa1 R).spec
      · exact (((c0_h1 R).mul (c0_xR R)).mul (c0_aa R 2)).spec
      · exact (c0_pb0 R).spec
      · exact (c0_pb1 R).spec
      · exact (((c0_h1 R).mul (c0_xR R)).mul (c0_ab R 2)).spec
      · exact (c0_pa0 R).spec
      · exact (c0_pa1 R).spec
      · exact (c0_pb0 R).spec
      · exact (c0_pb1 R).spec
      · exact hs_spa0 R
      · exact (hs_spa1 R).neg
      · exact (((c0_yP R).mul (c0_h1 R)).spec.mul (HasSpec.ofLabel R (.abvR 0 3) rfl)).sub (hs_spa2 R)
      · exact hs_spb0 R
      · exact (hs_spb1 R).neg
      · exact (((c0_yP R).mul (c0_h1 R)).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).sub (hs_spb2 R)
      · exact (c0_tq0 R 0).neg.spec
      · exact (c0_tq0 R 1).neg.spec
      · exact (c0_tq0 R 2).neg.spec
      · exact (c0_tq1 R 0).neg.spec
      · exact (c0_tq1 R 1).neg.spec
      · exact (c0_tq1 R 2).neg.spec
      · exact hs_g1_1x_q R
      · exact hs_g1_1y_q R
      · exact hs_g1_0_q R
      · exact HasSpec.zero R)
    (fun j l ↦ by
      have ha3 : dP1 (withPin := withPin) R (yP R * ah1 R * aaR R 3 - spa2 R) =
          yP R * (ah1 R * xR R * aa R 2) - xP R * pa1 R := by
        rw [map_sub, dP1_mul_deg0 R ((c0_yP R).mul (c0_h1 R)).spec ((c0_yP R).mul (c0_h1 R)).closed,
          dP1_abvR, dP1_spa2]; simp only [p1LabelBoundary, mul_assoc]
      have hb3 : dP1 (withPin := withPin) R (yP R * ah1 R * abR R 3 - spb2 R) =
          yP R * (ah1 R * xR R * ab R 2) - xP R * pb1 R := by
        rw [map_sub, dP1_mul_deg0 R ((c0_yP R).mul (c0_h1 R)).spec ((c0_yP R).mul (c0_h1 R)).closed,
          dP1_abvR, dP1_spb2]; simp only [p1LabelBoundary, mul_assoc]
      simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, Fin.val_castSucc, Fin.val_last]
      fin_cases j <;> fin_cases l <;>
        (dsimp only [g1Deg];
         simp only [zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero];
         try (simp only [map_neg, neg_zero, smul_zero, mul_neg, neg_mul,
           sgn_negOnePow_0, sgn_negOnePow_1, sgn_negOnePow_neg1, sgn_negOnePow_neg2,
           one_zsmul, neg_one_zsmul,
           (c0_yP R).closed, (c0_xP R).closed, (c0_pa0 R).closed, (c0_pa1 R).closed,
           (c0_pb0 R).closed, (c0_pb1 R).closed,
           (((c0_h1 R).mul (c0_xR R)).mul (c0_aa R 2)).closed,
           (((c0_h1 R).mul (c0_xR R)).mul (c0_ab R 2)).closed,
           (c0_tq0 R _).closed, (c0_tq1 R _).closed,
           dP1_spa0, dP1_spa1, dP1_spb0, dP1_spb1, ha3, hb3,
           dP1_g1_1x_q, dP1_g1_1y_q, dP1_g1_0_q] <;> abel)))

private def tri2_0Vert : Fin 12 → P1V withPin :=
  fun i ↦ if i.1 = 0 then 3 else if i.1 = 11 then 6 else 4

private def tri2_0Data : Data (p1Alg R withPin) (Fin 12) :=
  @DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin 7)

private lemma p1A_tri2_0 (j i : Fin 12) :
    p1A ((tri2_0Data (withPin := withPin) R).δ j i) =
      match j.1, i.1 with
      | 0, 11 => ar2 R
      | 0, k => tri2_0In R k
      | k, 11 => tri2_0Out R k
      | _, _ => 0 := by
  fin_cases j <;> fin_cases i <;> rfl

set_option maxHeartbeats 1200000 in
private def mapF1 : MapData (shift (tri2_0Data (withPin := withPin) R) (-1))
    (succG1Data (withPin := withPin) R) :=
  mkP1Map (shift (tri2_0Data R) (-1)) (succG1Data R) (tri2_0Vert (withPin := withPin))
    ![0, 1, 1, 4, 4, 4, 4, 4, 4, 6]
    (fun i ↦ by fin_cases i <;> rfl) (fun j ↦ by fin_cases j <;> rfl)
      (fun j i ↦ match j.1, i.1 with
        | 1, 0 => ah1 R * xR R | 2, 0 => ah1 R * yR R | 0, 0 => ah0 R
        | 3, 1 | 4, 2 | 5, 3 | 6, 4 | 7, 5 | 8, 6 => -(eP1 R 4)
        | 9, 11 => -(eP1 R 6)
        | 2, 1 => -(ah1 R * aaR R 0) | 2, 2 => ah1 R * aaR R 1 | 2, 3 => ah1 R * aaR R 2
        | 2, 4 => -(ah1 R * abR R 0) | 2, 5 => ah1 R * abR R 1 | 2, 6 => ah1 R * abR R 2
        | 1, 7 => -(tri1Alpha R 0) | 1, 8 => -(tri1Alpha R 1)
        | 1, 9 => -(tri1Alpha R 2) | 1, 10 => -(tri1Alpha R 3)
        | 2, 7 => -(tri1Beta R 0) | 2, 8 => -(tri1Beta R 1)
        | 2, 9 => -(tri1Beta R 2) | 2, 10 => -(tri1Beta R 3)
        | 0, 7 => tri1Gamma R 0 | 0, 8 => tri1Gamma R 1
        | 0, 9 => tri1Gamma R 2 | 0, 10 => tri1Gamma R 3
        | _, _ => 0)
      (fun j i ↦ by
        rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
        · exact ((c0_h1 R).mul (c0_xR R)).spec
        · exact ((c0_h1 R).mul (c0_yR R)).spec
        · exact HasSpec.ofLabel R .h0 rfl
        · exact (hs_eP1 R 4).neg
        · exact (hs_eP1 R 4).neg
        · exact (hs_eP1 R 4).neg
        · exact (hs_eP1 R 4).neg
        · exact (hs_eP1 R 4).neg
        · exact (hs_eP1 R 4).neg
        · exact (hs_eP1 R 6).neg
        · exact ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 0 0) rfl)).neg
        · exact (c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 0 1) rfl)
        · exact (c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 0 2) rfl)
        · exact ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)).neg
        · exact (c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)
        · exact (c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)
        · exact (hs_tri1Alpha R 0).neg
        · exact (hs_tri1Alpha R 1).neg
        · exact (hs_tri1Alpha R 2).neg
        · exact (hs_tri1Alpha R 3).neg
        · exact (hs_tri1Beta R 0).neg
        · exact (hs_tri1Beta R 1).neg
        · exact (hs_tri1Beta R 2).neg
        · exact (hs_tri1Beta R 3).neg
        · exact hs_tri1Gamma R 0
        · exact hs_tri1Gamma R 1
        · exact hs_tri1Gamma R 2
        · exact hs_tri1Gamma R 3
        · exact HasSpec.zero R)
      (fun j l ↦ by
        have h_cl1 := ((c0_h1 (withPin := withPin) R).mul (c0_xR R)).closed
        have h_cl2 := ((c0_h1 (withPin := withPin) R).mul (c0_yR R)).closed
        have h_daR : ∀ k : Fin 4, dP1 (withPin := withPin) R (ah1 R * aaR R k) = ah1 R * p1LabelBoundary R (.abvR 0 k) :=
          fun k ↦ by rw [dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_abvR]
        have h_dbR : ∀ k : Fin 4, dP1 (withPin := withPin) R (ah1 R * abR R k) = ah1 R * p1LabelBoundary R (.abvR 1 k) :=
          fun k ↦ by rw [dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_abvR]
        have h_e4_q0 : ∀ k : Fin 3, eP1 (withPin := withPin) R 4 * (at_ R * aq0 R k) = at_ R * aq0 R k :=
          fun k ↦ eP1_mul_left R (c0_tq0 R k).spec 4
        have h_e4_q1 : ∀ k : Fin 3, eP1 (withPin := withPin) R 4 * (at_ R * aq1 R k) = at_ R * aq1 R k :=
          fun k ↦ eP1_mul_left R (c0_tq1 R k).spec 4
        have h_aa_e4 : ∀ k : Fin 3, aa (withPin := withPin) R k * eP1 R 4 = aa R k :=
          fun k ↦ mul_eP1_right R (c0_aa R k).spec 4
        have h_ab_e4 : ∀ k : Fin 3, ab (withPin := withPin) R k * eP1 R 4 = ab R k :=
          fun k ↦ mul_eP1_right R (c0_ab R k).spec 4
        have h_q0_e6 : ∀ k : Fin 3, at_ (withPin := withPin) R * aq0 R k * eP1 R 6 = at_ R * aq0 R k :=
          fun k ↦ mul_eP1_right R (c0_tq0 R k).spec 6
        have h_q1_e6 : ∀ k : Fin 3, at_ (withPin := withPin) R * aq1 R k * eP1 R 6 = at_ R * aq1 R k :=
          fun k ↦ mul_eP1_right R (c0_tq1 R k).spec 6
        have h_pa0_e := mul_eP1_right R (c0_pa0 (withPin := withPin) R).spec 4
        have h_pa1_e := mul_eP1_right R (c0_pa1 (withPin := withPin) R).spec 4
        have h_pb0_e := mul_eP1_right R (c0_pb0 (withPin := withPin) R).spec 4
        have h_pb1_e := mul_eP1_right R (c0_pb1 (withPin := withPin) R).spec 4
        have h_xa2_e := mul_eP1_right R (((c0_h1 (withPin := withPin) R).mul (c0_xR R)).mul (c0_aa R 2)).spec 4
        have h_xb2_e := mul_eP1_right R (((c0_h1 (withPin := withPin) R).mul (c0_xR R)).mul (c0_ab R 2)).spec 4
        have h_spa0_e := mul_eP1_right R (hs_spa0 (withPin := withPin) R) 4
        have h_spa1_e := mul_eP1_right R (hs_spa1 (withPin := withPin) R) 4
        have h_spa2_e := mul_eP1_right R ((((c0_yP (withPin := withPin) R).mul (c0_h1 R)).spec.mul
          (HasSpec.ofLabel R (.abvR 0 3) rfl)).sub (hs_spa2 R)) 4
        have h_spb0_e := mul_eP1_right R (hs_spb0 (withPin := withPin) R) 4
        have h_spb1_e := mul_eP1_right R (hs_spb1 (withPin := withPin) R) 4
        have h_spb2_e := mul_eP1_right R ((((c0_yP (withPin := withPin) R).mul (c0_h1 R)).spec.mul
          (HasSpec.ofLabel R (.abvR 1 3) rfl)).sub (hs_spb2 R)) 4
        have h_g1x_e := mul_eP1_right R (hs_g1_1x_q (withPin := withPin) R) 6
        have h_g1y_e := mul_eP1_right R (hs_g1_1y_q (withPin := withPin) R) 6
        have h_g10_e := mul_eP1_right R (hs_g1_0_q (withPin := withPin) R) 6
        simp only [p1A_shift, p1A_tri2_0, sgn_negOnePow_neg1, neg_one_zsmul,
          Fin.sum_univ_castSucc, Fin.sum_univ_zero]
        dsimp only [succG1Data, g1Deg, shift, mkP1Col, sgn, p1A]
        simp only [Fin.val_castSucc, Fin.val_last, tri2_0In, tri2_0Out, ↓reduceIte,
          zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero]
        fin_cases j <;>
          (simp only [Fin.val_castSucc, Fin.val_last, tri2_0In, tri2_0Out, ↓reduceIte,
             zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero] <;>
           fin_cases l <;>
           (simp only [Fin.val_castSucc, Fin.val_last, tri2_0In, tri2_0Out, ↓reduceIte,
              zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero] <;>
            (try simp only [sgn_negOnePow_0, sgn_negOnePow_1, sgn_negOnePow_neg1, sgn_negOnePow_neg2,
              one_zsmul, neg_one_zsmul, map_neg, neg_zero, smul_zero, mul_neg, neg_mul, neg_neg,
              zero_mul, mul_zero, add_zero, zero_add,
              h_cl1, h_cl2, eP1_d, dP1_pA, dP1_tri1Alpha, dP1_tri1Beta, dP1_tri1Gamma,
              h_daR, h_dbR, h_e4_q0, h_e4_q1, h_aa_e4, h_ab_e4, h_q0_e6, h_q1_e6,
              h_pa0_e, h_pa1_e, h_pb0_e, h_pb1_e, h_xa2_e, h_xb2_e,
              h_spa0_e, h_spa1_e, h_spa2_e, h_spb0_e, h_spb1_e, h_spb2_e,
              h_g1x_e, h_g1y_e, h_g10_e]) <;>
            (try simp only [p1LabelBoundary, pa0, pa1, pb0, pb1, spa0, spa1, spa2, spb0, spb1, spb2,
              g1_1x_q, g1_1y_q, g1_0_q, dot3, dot4,
              mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_add, neg_sub, neg_neg,
              mul_assoc]) <;>
            abel)))

set_option maxHeartbeats 800000 in
private lemma succG1_acyclic :
    IsAcyclic (push (p1LocUHom R withPin) (succG1Data (withPin := withPin) R)) := by
  let T2 : Data (p1Alg R withPin) (Fin 12) :=
    shift (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
      (p1TestsU R withPin 7)) (-1)
  have hT2 : IsAcyclic (push (p1LocUHom R withPin) T2) :=
    isAcyclic_push_shift (p1LocUHom R withPin) (-1) (push_test_acyclic R withPin 7)
  let F1 : MapData T2 (succG1Data R) := mapF1 (withPin := withPin) R
  -- Split `cone F1` into `p` (`Tri1_1`, 8 vertices) and `¬ p` (`pairMatch`, 7 pairs).
  let isSub1 : Fin 10 ⊕ Fin 12 → Bool
    | .inl j => j.1 ≤ 2
    | .inr i => i.1 = 0 ∨ (7 ≤ i.1 ∧ i.1 ≤ 10)
  have hp1 : ∀ j i, isSub1 i = true → ¬ isSub1 j = true → (cone F1).δ j i = 0 := by
    rintro (j | j) (i | i) hi hj
    · fin_cases j <;> fin_cases i <;>
        first | (simp [isSub1] at hi; done) | (simp [isSub1] at hj; done) | rfl
    · fin_cases j <;> fin_cases i <;>
        first | (simp [isSub1] at hi; done) | (simp [isSub1] at hj; done) | rfl
    · rfl
    · refine p1A_eq ?_
      change -p1A ((shift (tri2_0Data R) (-1)).δ j i) = 0
      rw [p1A_shift, p1A_tri2_0, sgn_negOnePow_neg1, neg_one_zsmul, neg_neg]
      fin_cases j <;> fin_cases i <;>
        first | (simp [isSub1] at hi; done) | (simp [isSub1] at hj; done) | rfl
  refine isAcyclic_push_target_of_cone (p1LocUHom R withPin) F1 hT2
    (isAcyclic_push_of_split (p1LocUHom R withPin) (cone F1) (fun x ↦ isSub1 x = true) hp1 ?_ ?_)
  · let eS : { x : Fin 10 ⊕ Fin 12 // isSub1 x = true } ≃ Fin 8 :=
      { toFun := fun ⟨x, hx⟩ ↦ match x with
          | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2
          | .inr 0 => 3 | .inr 7 => 4 | .inr 8 => 5 | .inr 9 => 6 | .inr 10 => 7
          | .inl _ | .inr _ => 0
        invFun := fun k ↦ match k.1 with
          | 0 => ⟨.inl 0, rfl⟩ | 1 => ⟨.inl 1, rfl⟩ | 2 => ⟨.inl 2, rfl⟩
          | 3 => ⟨.inr 0, rfl⟩ | 4 => ⟨.inr 7, rfl⟩ | 5 => ⟨.inr 8, rfl⟩
          | 6 => ⟨.inr 9, rfl⟩ | _ => ⟨.inr 10, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with a | a <;> fin_cases a <;> first | (simp [isSub1] at hx; done) | rfl
        right_inv := fun k ↦ by fin_cases k <;> rfl }
    refine isAcyclic_push_of_congr (p1LocUHom R withPin)
      (T₁ := reindex (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
        (p1TestsU R withPin 6)) eS)
      (fun ⟨x, hx⟩ ↦ by rcases x with a | a <;> fin_cases a <;> first | (simp [isSub1] at hx; done) | rfl)
      (fun ⟨x, hx⟩ ↦ by rcases x with a | a <;> fin_cases a <;> first | (simp [isSub1] at hx; done) | rfl)
      (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
        rcases j with j | j <;> rcases i with i | i
        · fin_cases j <;> fin_cases i <;>
            first | (simp [isSub1] at hj; done) | (simp [isSub1] at hi; done) | rfl
        · fin_cases j <;> fin_cases i <;>
            first | (simp [isSub1] at hj; done) | (simp [isSub1] at hi; done) | rfl
        · fin_cases j <;> fin_cases i <;>
            first | (simp [isSub1] at hj; done) | (simp [isSub1] at hi; done) |
              (change _ = (0 : (p1Alg R withPin).A); rfl)
        · refine p1A_eq ?_
          change _ = -p1A ((shift (tri2_0Data R) (-1)).δ j i)
          rw [p1A_shift, p1A_tri2_0, sgn_negOnePow_neg1, neg_one_zsmul, neg_neg]
          fin_cases j <;> fin_cases i <;>
            first | (simp [isSub1] at hj; done) | (simp [isSub1] at hi; done) | rfl)
      (isAcyclic_push_reindex (p1LocUHom R withPin) eS (push_test_acyclic R withPin 6))
  · let eQ : Fin 7 ⊕ Fin 7 ≃ { x : Fin 10 ⊕ Fin 12 // ¬ isSub1 x = true } :=
      { toFun := fun x ↦ match x with
          | .inl 0 => ⟨.inl 3, by simp [isSub1]⟩ | .inl 1 => ⟨.inl 4, by simp [isSub1]⟩
          | .inl 2 => ⟨.inl 5, by simp [isSub1]⟩ | .inl 3 => ⟨.inl 6, by simp [isSub1]⟩
          | .inl 4 => ⟨.inl 7, by simp [isSub1]⟩ | .inl 5 => ⟨.inl 8, by simp [isSub1]⟩
          | .inl 6 => ⟨.inl 9, by simp [isSub1]⟩
          | .inr 0 => ⟨.inr 1, by simp [isSub1]⟩ | .inr 1 => ⟨.inr 2, by simp [isSub1]⟩
          | .inr 2 => ⟨.inr 3, by simp [isSub1]⟩ | .inr 3 => ⟨.inr 4, by simp [isSub1]⟩
          | .inr 4 => ⟨.inr 5, by simp [isSub1]⟩ | .inr 5 => ⟨.inr 6, by simp [isSub1]⟩
          | .inr 6 => ⟨.inr 11, by simp [isSub1]⟩
        invFun := fun ⟨x, hx⟩ ↦ match x with
          | .inl 3 => .inl 0 | .inl 4 => .inl 1 | .inl 5 => .inl 2 | .inl 6 => .inl 3
          | .inl 7 => .inl 4 | .inl 8 => .inl 5 | .inl 9 => .inl 6
          | .inr 1 => .inr 0 | .inr 2 => .inr 1 | .inr 3 => .inr 2 | .inr 4 => .inr 3
          | .inr 5 => .inr 4 | .inr 6 => .inr 5 | .inr 11 => .inr 6
          | .inl _ | .inr _ => .inl 0
        left_inv := fun x ↦ by rcases x with a | a <;> fin_cases a <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with a | a <;> fin_cases a <;> first | (simp [isSub1] at hx; done) | rfl }
    exact isAcyclic_push_pairMatch_equiv (p1LocUHom R withPin) (quotBy (cone F1) _ hp1) eQ (fun _ ↦ -1)
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
      (fun a b ↦ by
        fin_cases a <;> fin_cases b <;>
          first
          | (simp only [↓reduceIte, Units.val_neg, Units.val_one, neg_one_zsmul]; rfl)
          | (simp only [if_neg (by decide : _ ≠ _)]; rfl))

set_option maxHeartbeats 1200000 in
private def mapF0 (withPin : Bool) :
    MapData (succG1Data (withPin := withPin) R) (shift (succC0Data R withPin) (-1)) :=
  mkP1Map (succG1Data R) _ ![0, 1, 1, 4, 4, 4, 4, 4, 4, 6] ![0, 4, 4, 4, 4, 6]
    (fun i ↦ by fin_cases i <;> rfl) (fun j ↦ by fin_cases j <;> rfl)
      (fun j i ↦ match j.1, i.1 with
        | 0, 1 => -(yP R)
        | 1, 4 | 2, 5 | 3, 6 | 4, 7 => eP1 R 4
        | 5, 9 => eP1 R 6
        | 0, 3 => -(spa0 R) | 0, 4 => spa1 R
        | 0, 5 => -(yP R * ah1 R * aaR R 3 - spa2 R)
        | 0, 8 => -(yP R * ah1 R * abR R 3)
        | _, _ => 0)
      (fun j i ↦ by
        rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
        · exact (c0_yP R).neg.spec
        · exact hs_eP1 R 4
        · exact hs_eP1 R 4
        · exact hs_eP1 R 4
        · exact hs_eP1 R 4
        · exact hs_eP1 R 6
        · exact (hs_spa0 R).neg
        · exact hs_spa1 R
        · exact ((((c0_yP R).mul (c0_h1 R)).spec.mul (HasSpec.ofLabel R (.abvR 0 3) rfl)).sub (hs_spa2 R)).neg
        · exact (((c0_yP R).mul (c0_h1 R)).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl)).neg
        · exact HasSpec.zero R)
      (fun j l ↦ by
        have ha3 : dP1 (withPin := withPin) R (yP R * ah1 R * aaR R 3 - spa2 R) =
            yP R * (ah1 R * xR R * aa R 2) - xP R * pa1 R := by
          rw [map_sub, dP1_mul_deg0 R ((c0_yP R).mul (c0_h1 R)).spec ((c0_yP R).mul (c0_h1 R)).closed,
            dP1_abvR, dP1_spa2]; simp only [p1LabelBoundary, mul_assoc]
        have hb3 : dP1 (withPin := withPin) R (yP R * ah1 R * abR R 3) =
            yP R * (ah1 R * xR R * ab R 2) := by
          rw [dP1_mul_deg0 R ((c0_yP R).mul (c0_h1 R)).spec ((c0_yP R).mul (c0_h1 R)).closed,
            dP1_abvR]; simp only [p1LabelBoundary, mul_assoc]
        have h_cl_yP := (c0_yP (withPin := withPin) R).closed
        have h_e4_q0 : ∀ k : Fin 3, eP1 (withPin := withPin) R 4 * (at_ R * aq0 R k) = at_ R * aq0 R k :=
          fun k ↦ eP1_mul_left R (c0_tq0 R k).spec 4
        have h_e4_q1 : ∀ k : Fin 3, eP1 (withPin := withPin) R 4 * (at_ R * aq1 R k) = at_ R * aq1 R k :=
          fun k ↦ eP1_mul_left R (c0_tq1 R k).spec 4
        have h_q0_e6 : ∀ k : Fin 3, at_ (withPin := withPin) R * aq0 R k * eP1 R 6 = at_ R * aq0 R k :=
          fun k ↦ mul_eP1_right R (c0_tq0 R k).spec 6
        have h_q1_e6 : ∀ k : Fin 3, at_ (withPin := withPin) R * aq1 R k * eP1 R 6 = at_ R * aq1 R k :=
          fun k ↦ mul_eP1_right R (c0_tq1 R k).spec 6
        have h_xpa0 := mul_eP1_right R ((c0_xP (withPin := withPin) R).mul (c0_pa0 R)).spec 4
        have h_xpa1 := mul_eP1_right R ((c0_xP (withPin := withPin) R).mul (c0_pa1 R)).spec 4
        have h_ypb0 := mul_eP1_right R ((c0_yP (withPin := withPin) R).mul (c0_pb0 R)).spec 4
        have h_ypb1 := mul_eP1_right R ((c0_yP (withPin := withPin) R).mul (c0_pb1 R)).spec 4
        have h_r0q_e := mul_eP1_right R (hs_succH1_r0q (withPin := withPin) R) 6
        simp only [p1A_shift, sgn_negOnePow_neg1, neg_one_zsmul,
          Fin.sum_univ_castSucc, Fin.sum_univ_zero]
        dsimp only [succC0Data, succG1Data, g1Deg, shift, mkP1Col, sgn, p1A]
        simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte,
          zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero]
        fin_cases j <;>
          (simp only [↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero] <;>
           fin_cases l <;>
           (simp only [↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero] <;>
            (try simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
              Int.reduceAdd, Int.reduceSub, Int.reduceNeg,
              sgn_negOnePow_0, sgn_negOnePow_1, sgn_negOnePow_2, sgn_negOnePow_neg1, sgn_negOnePow_neg2, sgn_negOnePow_neg3,
              one_zsmul, neg_one_zsmul, zero_mul, mul_zero, add_zero, zero_add,
              map_zero, map_neg, smul_zero, neg_zero, mul_neg, neg_mul, neg_neg,
              h_cl_yP, eP1_d, dP1_spa0, dP1_spa1, ha3, hb3,
              h_e4_q0, h_e4_q1, h_q0_e6, h_q1_e6, h_xpa0, h_xpa1, h_ypb0, h_ypb1, h_r0q_e]) <;>
            (try simp only [succH1_r0q, g1_1x_q, tri1Alpha, spa2,
              mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_add, neg_sub, neg_neg,
              mul_assoc]) <;>
            abel)))

set_option maxHeartbeats 3200000 in
/-- `succC0Data` is acyclic over `p1LocU R withPin`. -/
theorem succC0_acyclic (withPin : Bool) :
    IsAcyclic (push (p1LocUHom R withPin) (succC0Data R withPin)) := by
  let C0s := shift (succC0Data R withPin) (-1)
  refine isAcyclic_push_of_shift (p1LocUHom R withPin) (-1) ?_
  let F0 : MapData (succG1Data (withPin := withPin) R) C0s := mapF0 R withPin
  -- Split `cone F0` into `isSub0` (6 vertices) and 5 identity pairs.
  let isSub0 : Fin 6 ⊕ Fin 10 → Bool
    | .inl j => j.1 = 0
    | .inr i => i.1 ≤ 3 ∨ i.1 = 8
  have hp0 : ∀ j i, isSub0 i = true → ¬ isSub0 j = true → (cone F0).δ j i = 0 := by
    rintro (j | j) (i | i) hi hj <;> fin_cases j <;> fin_cases i <;>
      first | (simp [isSub0] at hi; done) | (simp [isSub0] at hj; done) | rfl | exact neg_zero |
        exact smul_zero ((-1 : ℤ).negOnePow : ℤ)
  refine isAcyclic_push_target_of_cone (p1LocUHom R withPin) F0 (succG1_acyclic R)
    (isAcyclic_push_of_split (p1LocUHom R withPin) (cone F0) (fun x ↦ isSub0 x = true) hp0 ?_ ?_)
  · -- Elementary row op on `subBy`: `R:0 ↦ R:0 - L:p1`, then split into `P0Zero[-1]` and `P1Inf[-1]`.
    let e6 : Fin 6 ≃ { x : Fin 6 ⊕ Fin 10 // isSub0 x = true } :=
      { toFun := fun k ↦ match k.1 with
          | 0 => ⟨.inl 0, rfl⟩ | 1 => ⟨.inr 0, rfl⟩ | 2 => ⟨.inr 1, rfl⟩
          | 3 => ⟨.inr 2, rfl⟩ | 4 => ⟨.inr 3, rfl⟩ | _ => ⟨.inr 8, rfl⟩
        invFun := fun ⟨x, hx⟩ ↦ match x with
          | .inl 0 => 0 | .inr 0 => 1 | .inr 1 => 2 | .inr 2 => 3 | .inr 3 => 4 | .inr 8 => 5
          | .inl _ | .inr _ => 0
        left_inv := fun k ↦ by fin_cases k <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with a | a <;> fin_cases a <;> first | (simp [isSub0] at hx; done) | rfl }
    let S6 := reindex (subBy (cone F0) (fun x ↦ isSub0 x = true) hp0) e6
    refine isAcyclic_push_of_congr (p1LocUHom R withPin) (T₁ := reindex S6 e6.symm)
      (fun x ↦ by simp [S6, reindex]) (fun x ↦ by simp [S6, reindex])
      (fun j i ↦ by simp [S6, reindex]) (isAcyclic_push_reindex (p1LocUHom R withPin) e6.symm ?_)
    have hcol : ∀ j : Fin 6, S6.δ j 1 = 0 := fun j ↦ by
      fin_cases j <;> first | rfl | exact neg_zero
    let E6 := elemRowZeroCol S6 1 0 rfl hcol (toA (-(eP1 R 0)))
      (hs_eP1 R 0).neg.deg (by change dP1 R (-eP1 R 0) = 0; rw [map_neg, eP1_d, neg_zero])
      (hs_eP1 R 0).neg.left
    refine isAcyclic_push_of_elemRowZeroCol (p1LocUHom R withPin) S6 1 0 (by decide) rfl hcol
      (toA (-(eP1 R 0))) (hs_eP1 R 0).neg.deg
      (by change dP1 R (-eP1 R 0) = 0; rw [map_neg, eP1_d, neg_zero]) (hs_eP1 R 0).neg.left ?_
    have he6 : ∀ k : Fin 6, (e6 k).1 = match k.1 with
        | 0 => .inl 0 | 1 => .inr 0 | 2 => .inr 1 | 3 => .inr 2 | 4 => .inr 3 | _ => .inr 8 :=
      fun k ↦ by fin_cases k <;> rfl
    have hE6 : ∀ j i : Fin 6, p1A (E6.δ j i) =
        p1A ((cone F0).δ (e6 j).1 (e6 i).1) +
          if j.1 = 1 then -(eP1 R 0) * p1A ((cone F0).δ (e6 0).1 (e6 i).1) else 0 :=
      fun j i ↦ by fin_cases j <;> fin_cases i <;> rfl
    let p6 : Fin 6 → Bool | 0 | 2 | 4 => true | _ => false
    have hp6 : ∀ j i, p6 i = true → ¬ p6 j = true → E6.δ j i = 0 := by
      have hy0 := eP1_mul_left R (c0_yP (withPin := withPin) R).spec 0
      have hs0 := eP1_mul_left R (hs_spa0 (withPin := withPin) R) 0
      intro j i hi hj
      fin_cases j <;> fin_cases i <;>
        first | (simp [p6] at hi; done) | (simp [p6] at hj; done) |
          (refine p1A_eq ?_;
           simp only [hE6, p1A_zero, p1A_cone_δ, he6, C0s, p1A_shift, sgn_negOnePow_neg1,
             Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
             Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte];
           try (dsimp only [F0, mapF0]; simp only [p1A_mkP1Map]);
           try (dsimp only [succC0Data, succG1Data]; simp only [p1A_mkP1Col]);
           try dsimp only;
           try simp only [Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
             Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
             neg_one_zsmul, zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero,
             mul_neg, neg_mul, neg_neg, smul_zero, hy0, hs0, add_neg_cancel, neg_add_cancel];
           try rfl; try abel)
    refine isAcyclic_push_of_split (p1LocUHom R withPin) E6 (fun x ↦ p6 x = true) hp6 ?_ ?_
    · let eA : { x : Fin 6 // p6 x = true } ≃ Fin 3 :=
        { toFun := fun ⟨x, _⟩ ↦ match x.1 with | 0 => 0 | 2 => 1 | _ => 2
          invFun := fun k ↦ match k.1 with | 0 => ⟨0, rfl⟩ | 1 => ⟨2, rfl⟩ | _ => ⟨4, rfl⟩
          left_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl
          right_inv := fun k ↦ by fin_cases k <;> rfl }
      have heA : ∀ x : { x : Fin 6 // p6 x = true },
          eA x = match x.1.1 with | 0 => 0 | 2 => 1 | _ => 2 := fun _ ↦ rfl
      let T1 : Data (p1Alg R withPin) (Fin 3) :=
        @DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin 1)
      have hT1 : ∀ j i : Fin 3, p1A (T1.δ j i) = match j.1, i.1 with
          | 0, 1 => yP R | 1, 2 => pa0 R | 0, 2 => spa0 R | _, _ => 0 :=
        fun j i ↦ by fin_cases j <;> fin_cases i <;> rfl
      refine isAcyclic_push_of_congr (p1LocUHom R withPin)
        (T₁ := reindex (shift T1 (-1)) eA)
        (fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl)
        (fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl)
        (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
          fin_cases j <;> fin_cases i <;> first | (simp [p6] at hj; done) | (simp [p6] at hi; done) |
            (refine p1A_eq ?_;
             simp only [p1A_reindex_δ, p1A_shift, p1A_subBy_δ, hE6, p1A_cone_δ, heA, he6, C0s,
               sgn_negOnePow_neg1, hT1,
               Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
               Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte];
             try (dsimp only [F0, mapF0]; simp only [p1A_mkP1Map]);
             try (dsimp only [succC0Data, succG1Data]; simp only [p1A_mkP1Col]);
             try dsimp only;
             try simp only [Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
               Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
               neg_one_zsmul, neg_zero, smul_zero, zero_mul, mul_zero, add_zero, zero_add,
               neg_neg];
             try rfl; try abel))
        (isAcyclic_push_reindex (p1LocUHom R withPin) eA
          (isAcyclic_push_shift (p1LocUHom R withPin) (-1)
            (show IsAcyclic (push (p1LocUHom R withPin) T1) from push_test_acyclic R withPin 1)))
    · let eB : { x : Fin 6 // ¬ p6 x = true } ≃ Fin 3 :=
        { toFun := fun ⟨x, _⟩ ↦ match x.1 with | 1 => 0 | 3 => 1 | _ => 2
          invFun := fun k ↦ match k.1 with
            | 0 => ⟨1, by simp [p6]⟩ | 1 => ⟨3, by simp [p6]⟩ | _ => ⟨5, by simp [p6]⟩
          left_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl
          right_inv := fun k ↦ by fin_cases k <;> rfl }
      have heB : ∀ x : { x : Fin 6 // ¬ p6 x = true },
          eB x = match x.1.1 with | 1 => 0 | 3 => 1 | _ => 2 := fun _ ↦ rfl
      let T2 : Data (p1Alg R withPin) (Fin 3) :=
        @DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin 2)
      have hT2 : ∀ j i : Fin 3, p1A (T2.δ j i) = match j.1, i.1 with
          | 0, 1 => xP R | 1, 2 => pb1 R | 0, 2 => spb2 R | _, _ => 0 :=
        fun j i ↦ by fin_cases j <;> fin_cases i <;> rfl
      let εB : Fin 3 → ℤˣ := fun k ↦ if k.1 = 0 then -1 else 1
      have hB1 : IsAcyclic (push (p1LocUHom R withPin) T2) := push_test_acyclic R withPin 2
      have hB2 : IsAcyclic (push (p1LocUHom R withPin) (shift T2 (-1))) :=
        isAcyclic_push_shift (p1LocUHom R withPin) (-1) hB1
      have hB3 : IsAcyclic (push (p1LocUHom R withPin) (changeSign (shift T2 (-1)) εB)) :=
        isAcyclic_push_changeSign (p1LocUHom R withPin) εB hB2
      have hB4 : IsAcyclic (push (p1LocUHom R withPin) (reindex (changeSign (shift T2 (-1)) εB) eB)) :=
        isAcyclic_push_reindex (p1LocUHom R withPin) eB hB3
      refine isAcyclic_push_of_congr (p1LocUHom R withPin)
        (T₁ := reindex (changeSign (shift T2 (-1)) εB) eB)
        (fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl)
        (fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl)
        (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
          have hb3 : eP1 R 0 * (yP R * ah1 R * abR (withPin := withPin) R 3) =
              yP R * ah1 R * abR R 3 :=
            eP1_mul_left R (((c0_yP (withPin := withPin) R).mul (c0_h1 R)).spec.mul
              (HasSpec.ofLabel R (.abvR 1 3) rfl)) 0
          fin_cases j <;> fin_cases i <;> first | (simp [p6] at hj; done) | (simp [p6] at hi; done) |
            (refine p1A_eq ?_;
             simp only [p1A_reindex_δ, p1A_changeSign_δ, p1A_shift, p1A_quotBy_δ, hE6, p1A_cone_δ,
               heB, he6, C0s, εB, sgn_negOnePow_neg1, hT2,
               Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
               Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte];
             try (dsimp only [F0, mapF0]; simp only [p1A_mkP1Map]);
             try (dsimp only [succC0Data, succG1Data]; simp only [p1A_mkP1Col]);
             try dsimp only;
             try simp only [Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
               Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
               Units.val_one, Units.val_neg, Units.val_mul, mul_one, one_mul, neg_mul_neg,
               one_zsmul, neg_one_zsmul, neg_smul, smul_neg,
               mul_neg, neg_mul, neg_neg, neg_zero, neg_sub, smul_zero,
               add_zero, zero_add, sub_zero, zero_mul, mul_zero, hb3,
               sub_add_cancel, add_sub_cancel_right];
             try rfl; try (rw [neg_sub, sub_add_cancel]);
             try (change spb2 R = -(yP R * ah1 R * abR R 3 - spb2 R) + yP R * ah1 R * abR R 3;
                  rw [neg_sub, sub_add_cancel])))
        hB4
  · let eQ : Fin 5 ⊕ Fin 5 ≃ { x : Fin 6 ⊕ Fin 10 // ¬ isSub0 x = true } :=
      { toFun := fun x ↦ match x with
          | .inl 0 => ⟨.inl 1, by simp [isSub0]⟩ | .inl 1 => ⟨.inl 2, by simp [isSub0]⟩
          | .inl 2 => ⟨.inl 3, by simp [isSub0]⟩ | .inl 3 => ⟨.inl 4, by simp [isSub0]⟩
          | .inl 4 => ⟨.inl 5, by simp [isSub0]⟩
          | .inr 0 => ⟨.inr 4, by simp [isSub0]⟩ | .inr 1 => ⟨.inr 5, by simp [isSub0]⟩
          | .inr 2 => ⟨.inr 6, by simp [isSub0]⟩ | .inr 3 => ⟨.inr 7, by simp [isSub0]⟩
          | .inr 4 => ⟨.inr 9, by simp [isSub0]⟩
        invFun := fun ⟨x, hx⟩ ↦ match x with
          | .inl 1 => .inl 0 | .inl 2 => .inl 1 | .inl 3 => .inl 2 | .inl 4 => .inl 3 | .inl 5 => .inl 4
          | .inr 4 => .inr 0 | .inr 5 => .inr 1 | .inr 6 => .inr 2 | .inr 7 => .inr 3 | .inr 9 => .inr 4
          | .inl _ | .inr _ => .inl 0
        left_inv := fun x ↦ by rcases x with a | a <;> fin_cases a <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with a | a <;> fin_cases a <;> first | (simp [isSub0] at hx; done) | rfl }
    exact isAcyclic_push_pairMatch_equiv (p1LocUHom R withPin) (quotBy (cone F0) _ hp0) eQ (fun _ ↦ 1)
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
      (fun a b ↦ by
        fin_cases a <;> fin_cases b <;>
          first
          | (simp only [↓reduceIte, Units.val_one, one_zsmul]; rfl)
          | (simp only [if_neg (by decide : _ ≠ _)]; rfl))

end Part1

/-! ## Section 4: Part 2 — `succM1Data`, `succM2Data`, `succG0Data`, and `succC1_acyclic` -/

section Part2

variable (R : Type) [CommRing R] {withPin : Bool}

private def m1_3y_6x : pathAlgebra R (P1V withPin) :=
  aa R 0 * (at_ R * aq0 R 1) + aa R 1 * (at_ R * aq0 R 2) +
  ab R 0 * (at_ R * aq1 R 1) + ab R 1 * (at_ R * aq1 R 2) -
  ac R 0 * (at_ R * aV R 1) - ac R 1 * (at_ R * aV R 2) - ac R 2 * (at_ R * aV R 3)

private def m1_2_6x : pathAlgebra R (P1V withPin) :=
  aaR R 0 * (at_ R * aq0 R 0) - aaR R 1 * (at_ R * aq0 R 1) - aaR R 2 * (at_ R * aq0 R 2) +
  abR R 0 * (at_ R * aq1 R 0) - abR R 1 * (at_ R * aq1 R 1) - abR R 2 * (at_ R * aq1 R 2) -
  acR R 0 * (at_ R * aV R 0) + acR R 1 * (at_ R * aV R 1) + acR R 2 * (at_ R * aV R 2) +
  acR R 3 * (at_ R * aV R 3) - yR R * ar2 R

private def m2_2_6y : pathAlgebra R (P1V withPin) :=
  xR R * ar2 R - aaR R 3 * (at_ R * aq0 R 2) - abR R 3 * (at_ R * aq1 R 2) +
  acR R 4 * (at_ R * aV R 3)

private lemma c0_m1_3y_6x : Closed0 (withPin := withPin) R 3 6 (m1_3y_6x R) :=
  (((((((c0_aa R 0).mul (c0_tq0 R 1)).add ((c0_aa R 1).mul (c0_tq0 R 2))).add
    ((c0_ab R 0).mul (c0_tq1 R 1))).add ((c0_ab R 1).mul (c0_tq1 R 2))).sub
    ((c0_ac R 0).mul (c0_tV R 1))).sub ((c0_ac R 1).mul (c0_tV R 2))).sub
    ((c0_ac R 2).mul (c0_tV R 3))

private lemma hs_m1_2_6x : HasSpec (withPin := withPin) R 2 6 (-1) (m1_2_6x R) :=
  ((((((((((HasSpec.ofLabel R (.abvR 0 0) rfl).mul (c0_tq0 R 0).spec).sub
    ((HasSpec.ofLabel R (.abvR 0 1) rfl).mul (c0_tq0 R 1).spec)).sub
    ((HasSpec.ofLabel R (.abvR 0 2) rfl).mul (c0_tq0 R 2).spec)).add
    ((HasSpec.ofLabel R (.abvR 1 0) rfl).mul (c0_tq1 R 0).spec)).sub
    ((HasSpec.ofLabel R (.abvR 1 1) rfl).mul (c0_tq1 R 1).spec)).sub
    ((HasSpec.ofLabel R (.abvR 1 2) rfl).mul (c0_tq1 R 2).spec)).sub
    ((HasSpec.ofLabel R (.cR 0) rfl).mul (c0_tV R 0).spec)).add
    ((HasSpec.ofLabel R (.cR 1) rfl).mul (c0_tV R 1).spec)).add
    ((HasSpec.ofLabel R (.cR 2) rfl).mul (c0_tV R 2).spec)).add
    ((HasSpec.ofLabel R (.cR 3) rfl).mul (c0_tV R 3).spec) |>.sub
    ((c0_yR R).spec.mul (HasSpec.ofLabel R .rel2 rfl))

private lemma hs_m2_2_6y : HasSpec (withPin := withPin) R 2 6 (-1) (m2_2_6y R) :=
  ((((c0_xR R).spec.mul (HasSpec.ofLabel R .rel2 rfl)).sub
    ((HasSpec.ofLabel R (.abvR 0 3) rfl).mul (c0_tq0 R 2).spec)).sub
    ((HasSpec.ofLabel R (.abvR 1 3) rfl).mul (c0_tq1 R 2).spec)).add
    ((HasSpec.ofLabel R (.cR 4) rfl).mul (c0_tV R 3).spec)

private lemma dP1_m1_2_6x : dP1 (withPin := withPin) R (m1_2_6x R) = -(xR R * m1_3y_6x R) := by
  unfold m1_2_6x m1_3y_6x
  simp only [map_add, map_sub]
  rw [dP1_mul_right_closed R (HasSpec.ofLabel R (.abvR 0 0) rfl) (c0_tq0 R 0).closed,
    dP1_mul_right_closed R (HasSpec.ofLabel R (.abvR 0 1) rfl) (c0_tq0 R 1).closed,
    dP1_mul_right_closed R (HasSpec.ofLabel R (.abvR 0 2) rfl) (c0_tq0 R 2).closed,
    dP1_mul_right_closed R (HasSpec.ofLabel R (.abvR 1 0) rfl) (c0_tq1 R 0).closed,
    dP1_mul_right_closed R (HasSpec.ofLabel R (.abvR 1 1) rfl) (c0_tq1 R 1).closed,
    dP1_mul_right_closed R (HasSpec.ofLabel R (.abvR 1 2) rfl) (c0_tq1 R 2).closed,
    dP1_mul_right_closed R (HasSpec.ofLabel R (.cR 0) rfl) (c0_tV R 0).closed,
    dP1_mul_right_closed R (HasSpec.ofLabel R (.cR 1) rfl) (c0_tV R 1).closed,
    dP1_mul_right_closed R (HasSpec.ofLabel R (.cR 2) rfl) (c0_tV R 2).closed,
    dP1_mul_right_closed R (HasSpec.ofLabel R (.cR 3) rfl) (c0_tV R 3).closed,
    dP1_mul_deg0 R (c0_yR R).spec (c0_yR R).closed]
  simp only [dP1_pA, dP1_ar2, p1LabelBoundary, dot3, dot4, mul_add, mul_sub, sub_mul, add_mul, mul_assoc]
  abel

private lemma dP1_m2_2_6y :
    dP1 (withPin := withPin) R (m2_2_6y R) =
      xR R * aa R 0 * (at_ R * aq0 R 0) + xR R * aa R 1 * (at_ R * aq0 R 1) +
      xR R * ab R 0 * (at_ R * aq1 R 0) + xR R * ab R 1 * (at_ R * aq1 R 1) -
      xR R * ac R 0 * (at_ R * aV R 0) - xR R * ac R 1 * (at_ R * aV R 1) -
      xR R * ac R 2 * (at_ R * aV R 2) := by
  unfold m2_2_6y
  simp only [map_add, map_sub]
  rw [dP1_mul_deg0 R (c0_xR R).spec (c0_xR R).closed, dP1_ar2,
    dP1_mul_right_closed R (HasSpec.ofLabel R (.abvR 0 3) rfl) (c0_tq0 R 2).closed,
    dP1_mul_right_closed R (HasSpec.ofLabel R (.abvR 1 3) rfl) (c0_tq1 R 2).closed,
    dP1_mul_right_closed R (HasSpec.ofLabel R (.cR 4) rfl) (c0_tV R 3).closed]
  simp only [dP1_pA, p1LabelBoundary, dot3, dot4, mul_add, mul_sub, mul_assoc]
  abel

private def m1Deg (i : Fin 7) : ℤ := match i.1 with | 0 => 1 | 1 => 0 | 6 => -2 | _ => -1

set_option maxHeartbeats 800000 in
/-- Intermediate 7-vertex complex `succM1Data`. -/
private def succM1Data : Data (p1Alg R withPin) (Fin 7) :=
  mkP1Col 7 ![2, 3, 4, 4, 4, 6, 7] m1Deg
    (fun j i ↦ match j.1, i.1 with
      | 0, 1 => -(xR R)
      | 0, 2 => -(aaR R 3) | 0, 3 => -(abR R 3) | 0, 4 => -(acR R 4)
      | 1, 2 => aa R 2 | 1, 3 => ab R 2 | 1, 4 => ac R 3
      | 1, 5 => m1_3y_6x R | 0, 5 => m1_2_6x R
      | 2, 6 => at_ R * aq0 R 2 * yQ R | 3, 6 => at_ R * aq1 R 2 * yQ R
      | 4, 6 => -(at_ R * aV R 3 * yQ R) | 5, 6 => xQ R
      | 1, 6 => -(ar2 R * yQ R) + tri2_1Corr2 R | 0, 6 => -(pA R .rel2S rfl)
      | _, _ => 0)
    (fun j i ↦ by
      rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
      · exact (c0_xR R).neg.spec
      · exact (HasSpec.ofLabel R (.abvR 0 3) rfl).neg
      · exact (HasSpec.ofLabel R (.abvR 1 3) rfl).neg
      · exact (HasSpec.ofLabel R (.cR 4) rfl).neg
      · exact (c0_aa R 2).spec
      · exact (c0_ab R 2).spec
      · exact (c0_ac R 3).spec
      · exact (c0_m1_3y_6x R).spec
      · exact hs_m1_2_6x R
      · exact ((c0_tq0 R 2).mul (c0_yQ R)).spec
      · exact ((c0_tq1 R 2).mul (c0_yQ R)).spec
      · exact ((c0_tV R 3).mul (c0_yQ R)).neg.spec
      · exact (c0_xQ R).spec
      · exact ((HasSpec.ofLabel R .rel2 rfl).mul (c0_yQ R).spec).neg.add (hs_tri2_1Corr2 R)
      · exact (HasSpec.ofLabel R .rel2S rfl).neg
      · exact HasSpec.zero R)
    (fun j l ↦ by
      have h16 : dP1 (withPin := withPin) R (-(ar2 R * yQ R) + tri2_1Corr2 R) =
          -(aa R 2 * (at_ R * aq0 R 2 * yQ R) + ab R 2 * (at_ R * aq1 R 2 * yQ R) -
            ac R 3 * (at_ R * aV R 3 * yQ R) + m1_3y_6x R * xQ R) := by
        rw [map_add, map_neg, dP1_mul_right_closed R (HasSpec.ofLabel R .rel2 rfl) (c0_yQ R).closed,
          dP1_ar2, dP1_tri2_1Corr2]
        unfold m1_3y_6x dot3 dot4
        simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]; abel
      have h06 : dP1 (withPin := withPin) R (pA R .rel2S rfl) =
          xR R * (-(ar2 R * yQ R) + tri2_1Corr2 R) + aaR R 3 * (at_ R * aq0 R 2 * yQ R) +
          abR R 3 * (at_ R * aq1 R 2 * yQ R) - acR R 4 * (at_ R * aV R 3 * yQ R) -
          m1_2_6x R * xQ R := by
        rw [dP1_ar2S]; unfold m1_2_6x tri2_1Corr2 tele3 tele4
        simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]; abel
      simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, Fin.val_castSucc, Fin.val_last]
      fin_cases j <;> fin_cases l <;>
        (dsimp only [m1Deg];
         simp only [zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero];
         try (simp only [map_neg, neg_zero, smul_zero, mul_neg, neg_mul, neg_neg,
           sgn_negOnePow_0, sgn_negOnePow_1, sgn_negOnePow_neg1, sgn_negOnePow_neg2,
           one_zsmul, neg_one_zsmul,
           (c0_xR R).closed, (c0_aa R 2).closed, (c0_ab R 2).closed, (c0_ac R 3).closed,
           (c0_m1_3y_6x R).closed, (c0_xQ R).closed,
           ((c0_tq0 R 2).mul (c0_yQ R)).closed, ((c0_tq1 R 2).mul (c0_yQ R)).closed,
           ((c0_tV R 3).mul (c0_yQ R)).closed,
           dP1_abvR, dP1_cR, p1LabelBoundary, dP1_m1_2_6x, h16, h06] <;> abel)))

set_option maxHeartbeats 1200000 in
private def mapFM1 : MapData (tri2_0Data (withPin := withPin) R)
    (succM1Data (withPin := withPin) R) :=
  mkP1Map (tri2_0Data R) (succM1Data R) (tri2_0Vert (withPin := withPin))
    ![2, 3, 4, 4, 4, 6, 7]
    (fun i ↦ by fin_cases i <;> rfl) (fun j ↦ by fin_cases j <;> rfl)
      (fun j i ↦ match j.1, i.1 with
        | 0, 0 => -(yR R)
        | 0, 1 => aaR R 0 | 0, 2 => -(aaR R 1) | 0, 3 => -(aaR R 2)
        | 0, 4 => abR R 0 | 0, 5 => -(abR R 1) | 0, 6 => -(abR R 2)
        | 0, 7 => acR R 0 | 0, 8 => -(acR R 1) | 0, 9 => -(acR R 2) | 0, 10 => -(acR R 3)
        | 1, 2 => aa R 0 | 1, 3 => aa R 1
        | 1, 5 => ab R 0 | 1, 6 => ab R 1
        | 1, 8 => ac R 0 | 1, 9 => ac R 1 | 1, 10 => ac R 2
        | 5, 11 => eP1 R 6
        | _, _ => 0)
      (fun j i ↦ by
        rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
        · exact (c0_yR R).neg.spec
        · exact HasSpec.ofLabel R (.abvR 0 0) rfl
        · exact (HasSpec.ofLabel R (.abvR 0 1) rfl).neg
        · exact (HasSpec.ofLabel R (.abvR 0 2) rfl).neg
        · exact HasSpec.ofLabel R (.abvR 1 0) rfl
        · exact (HasSpec.ofLabel R (.abvR 1 1) rfl).neg
        · exact (HasSpec.ofLabel R (.abvR 1 2) rfl).neg
        · exact HasSpec.ofLabel R (.cR 0) rfl
        · exact (HasSpec.ofLabel R (.cR 1) rfl).neg
        · exact (HasSpec.ofLabel R (.cR 2) rfl).neg
        · exact (HasSpec.ofLabel R (.cR 3) rfl).neg
        · exact (c0_aa R 0).spec
        · exact (c0_aa R 1).spec
        · exact (c0_ab R 0).spec
        · exact (c0_ab R 1).spec
        · exact (c0_ac R 0).spec
        · exact (c0_ac R 1).spec
        · exact (c0_ac R 2).spec
        · exact hs_eP1 R 6
        · exact HasSpec.zero R)
      (fun j l ↦ by
        have h_yR := (c0_yR (withPin := withPin) R).closed
        have h_aa : ∀ k : Fin 3, dP1 (withPin := withPin) R (aa R k) = 0 := fun k ↦ (c0_aa R k).closed
        have h_ab : ∀ k : Fin 3, dP1 (withPin := withPin) R (ab R k) = 0 := fun k ↦ (c0_ab R k).closed
        have h_ac : ∀ k : Fin 4, dP1 (withPin := withPin) R (ac R k) = 0 := fun k ↦ (c0_ac R k).closed
        have h_m1_3y := mul_eP1_right R (c0_m1_3y_6x (withPin := withPin) R).spec 6
        have h_m1_2 := mul_eP1_right R (hs_m1_2_6x (withPin := withPin) R) 6
        have h_q0_e6 : ∀ k : Fin 3, at_ (withPin := withPin) R * aq0 R k * eP1 R 6 = at_ R * aq0 R k :=
          fun k ↦ mul_eP1_right R (c0_tq0 R k).spec 6
        have h_q1_e6 : ∀ k : Fin 3, at_ (withPin := withPin) R * aq1 R k * eP1 R 6 = at_ R * aq1 R k :=
          fun k ↦ mul_eP1_right R (c0_tq1 R k).spec 6
        have h_tV_e6 : ∀ k : Fin 4, at_ (withPin := withPin) R * aV R k * eP1 R 6 = at_ R * aV R k :=
          fun k ↦ mul_eP1_right R (c0_tV R k).spec 6
        have h_e6_xQ := eP1_mul_left R (c0_xQ (withPin := withPin) R).spec 6
        simp only [p1A_tri2_0, Fin.sum_univ_castSucc, Fin.sum_univ_zero]
        dsimp only [succM1Data, m1Deg, mkP1Col, sgn, p1A]
        simp only [Fin.val_castSucc, Fin.val_last, tri2_0In, tri2_0Out, ↓reduceIte,
          zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero]
        fin_cases j <;>
          (simp only [↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero] <;>
           fin_cases l <;>
           (simp only [↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero] <;>
            (try simp only [sgn_negOnePow_0, sgn_negOnePow_1, sgn_negOnePow_neg1, sgn_negOnePow_neg2,
              one_zsmul, neg_one_zsmul, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
              map_zero, map_neg, smul_zero, neg_zero, mul_neg, neg_mul, neg_neg,
              h_yR, h_aa, h_ab, h_ac, eP1_d, dP1_abvR, dP1_cR,
              h_m1_3y, h_m1_2, h_q0_e6, h_q1_e6, h_tV_e6, h_e6_xQ]) <;>
            (try simp only [p1LabelBoundary, m1_3y_6x, m1_2_6x, dot3, dot4,
              mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_add, neg_sub, neg_neg,
              mul_assoc]) <;>
            abel)))

set_option maxHeartbeats 1600000 in
private lemma succM1_acyclic :
    IsAcyclic (push (p1LocUHom R withPin) (succM1Data (withPin := withPin) R)) := by
  let T2 : Data (p1Alg R withPin) (Fin 12) := tri2_0Data (withPin := withPin) R
  let F : MapData T2 (succM1Data R) := mapFM1 (withPin := withPin) R
  refine isAcyclic_push_target_of_cone (p1LocUHom R withPin) F
    (show IsAcyclic (push (p1LocUHom R withPin) T2) from push_test_acyclic R withPin 7) ?_
  -- Eliminate the single pair `(.inl 5, .inr 11)` via `isAcyclic_of_gaussian_unit`.
  let C := cone F
  have hgu := isAcyclic_of_gaussian_unit (push (p1LocUHom R withPin) C) (.inl 5) (.inr 11)
    (by decide) rfl rfl (by change (p1LocUHom R withPin).toAlgebraHom 0 = 0; exact map_zero _)
    (by change (p1LocUHom R withPin).toAlgebraHom (-0) = 0; rw [map_neg, map_zero, neg_zero])
    (by change (p1LocUHom R withPin).toAlgebraHom 0 = 0; exact map_zero _) 1
    (by change (p1LocUHom R withPin).toAlgebraHom (C.f (.inl 5)) = (1 : ℤ) • _; rw [one_zsmul]; rfl)
  refine hgu.mpr ?_
  -- Compare the 17-vertex Gaussian quotient with `changeSign Tri2_1`.
  let e17 : { x : Fin 7 ⊕ Fin 12 // x ≠ .inl 5 ∧ x ≠ .inr 11 } ≃ Fin 17 :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl 0 => 0 | .inl 1 => 2 | .inl 2 => 6 | .inl 3 => 10 | .inl 4 => 15 | .inl 6 => 16
        | .inr 0 => 1
        | .inr 1 => 3 | .inr 2 => 4 | .inr 3 => 5
        | .inr 4 => 7 | .inr 5 => 8 | .inr 6 => 9
        | .inr 7 => 11 | .inr 8 => 12 | .inr 9 => 13 | .inr 10 => 14
        | .inl 5 => absurd rfl hx.1 | .inr 11 => absurd rfl hx.2
      invFun := fun k ↦ match k.1 with
        | 0 => ⟨.inl 0, by decide⟩ | 1 => ⟨.inr 0, by decide⟩ | 2 => ⟨.inl 1, by decide⟩
        | 3 => ⟨.inr 1, by decide⟩ | 4 => ⟨.inr 2, by decide⟩ | 5 => ⟨.inr 3, by decide⟩
        | 6 => ⟨.inl 2, by decide⟩ | 7 => ⟨.inr 4, by decide⟩ | 8 => ⟨.inr 5, by decide⟩
        | 9 => ⟨.inr 6, by decide⟩ | 10 => ⟨.inl 3, by decide⟩ | 11 => ⟨.inr 7, by decide⟩
        | 12 => ⟨.inr 8, by decide⟩ | 13 => ⟨.inr 9, by decide⟩ | 14 => ⟨.inr 10, by decide⟩
        | 15 => ⟨.inl 4, by decide⟩ | _ => ⟨.inl 6, by decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with a | a <;> fin_cases a <;>
          first | exact absurd rfl hx.1 | exact absurd rfl hx.2 | rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  let ε : Fin 17 → ℤˣ := fun k ↦ if k.1 = 1 then -1 else 1
  refine isAcyclic_of_congr
    (T₁ := reindex (push (p1LocUHom R withPin) (changeSign
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
        (p1TestsU R withPin 8)) ε)) e17)
    (fun ⟨x, hx⟩ ↦ by
      rcases x with a | a <;> fin_cases a <;>
        first | exact absurd rfl hx.1 | exact absurd rfl hx.2 | rfl)
    (fun ⟨x, hx⟩ ↦ by
      rcases x with a | a <;> fin_cases a <;>
        first | exact absurd rfl hx.1 | exact absurd rfl hx.2 | rfl)
    (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
      have h_r2_e6 := mul_eP1_right R (HasSpec.ofLabel (withPin := withPin) R .rel2 rfl) 6
      have h_q0_e6 : ∀ k : Fin 3, at_ (withPin := withPin) R * aq0 R k * eP1 R 6 = at_ R * aq0 R k :=
        fun k ↦ mul_eP1_right R (c0_tq0 R k).spec 6
      have h_q1_e6 : ∀ k : Fin 3, at_ (withPin := withPin) R * aq1 R k * eP1 R 6 = at_ R * aq1 R k :=
        fun k ↦ mul_eP1_right R (c0_tq1 R k).spec 6
      have h_tV_e6 : ∀ k : Fin 4, at_ (withPin := withPin) R * aV R k * eP1 R 6 = at_ R * aV R k :=
        fun k ↦ mul_eP1_right R (c0_tV R k).spec 6
      have hf5 : p1A (C.f (.inl 5)) = eP1 R 6 := rfl
      have hmul_sub : ∀ a b c : (p1Alg R withPin).A,
          (p1LocUHom R withPin).toAlgebraHom (a - b * ((1 : ℤ) • C.f (.inl 5)) * c) =
            (p1LocUHom R withPin).toAlgebraHom a -
              (p1LocUHom R withPin).toAlgebraHom b * ((1 : ℤ) • (p1LocUHom R withPin).toAlgebraHom (C.f (.inl 5))) *
                (p1LocUHom R withPin).toAlgebraHom c := fun a b c ↦ by
        simp only [one_zsmul, map_sub, map_mul]
      change (p1LocUHom R withPin).toAlgebraHom _ =
        (p1LocUHom R withPin).toAlgebraHom (C.δ j i) -
          (p1LocUHom R withPin).toAlgebraHom (C.δ j (.inr 11)) *
            ((1 : ℤ) • (p1LocUHom R withPin).toAlgebraHom (C.f (.inl 5))) *
            (p1LocUHom R withPin).toAlgebraHom (C.δ (.inl 5) i)
      rw [← hmul_sub]
      refine congrArg (p1LocUHom R withPin).toAlgebraHom (p1A_eq ?_)
      change ((ε (e17 ⟨j, hj⟩) * ε (e17 ⟨i, hi⟩) : ℤˣ) : ℤ) •
        p1A ((@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
          (p1TestsU R withPin 8)).δ (e17 ⟨j, hj⟩) (e17 ⟨i, hi⟩)) =
        p1A (C.δ j i) - p1A (C.δ j (.inr 11)) * ((1 : ℤ) • p1A (C.f (.inl 5))) * p1A (C.δ (.inl 5) i)
      rw [hf5, one_zsmul]
      rcases j with j | j <;> rcases i with i | i
      · fin_cases j <;> fin_cases i <;>
          first | exact absurd rfl hj.1 | exact absurd rfl hi.1 |
            (dsimp only [e17, ε, C, cone, F, mapFM1, mkP1Map, succM1Data, mkP1Col, p1A,
               p1TestsU, p1TestTri2_1, tri2_1Del, tri2_1In0, tri2_1In1, tri2_1In2, tri2_1Out,
               mkP1Test, DrinfeldTest.toTwistCol, Equiv.coe_fn_mk];
             simp only [↓reduceIte, ite_self, Units.val_one, Units.val_neg, Units.val_mul,
               mul_one, one_mul, neg_mul_neg, one_zsmul, neg_one_zsmul, neg_smul, smul_neg, smul_zero,
               zero_mul, mul_zero, sub_zero, zero_sub, neg_zero, mul_neg, neg_mul, neg_neg,
               Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.le_refl, and_self, and_false, false_and,
               true_and, and_true, Fin.reduceEq, Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one,
               Fin.val_two, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
               mul_add, add_mul, mul_sub, sub_mul, mul_assoc])
      · fin_cases j <;> fin_cases i <;>
          first | exact absurd rfl hj.1 | exact absurd rfl hi.2 |
            (dsimp only [e17, ε, C, cone, F, mapFM1, mkP1Map, succM1Data, mkP1Col, p1A,
               p1TestsU, p1TestTri2_1, tri2_1Del, tri2_1In0, tri2_1In1, tri2_1In2, tri2_1Out,
               mkP1Test, DrinfeldTest.toTwistCol, Equiv.coe_fn_mk];
             simp only [↓reduceIte, ite_self, Units.val_one, Units.val_neg, Units.val_mul,
               mul_one, one_mul, neg_mul_neg, one_zsmul, neg_one_zsmul, neg_smul, smul_neg, smul_zero,
               zero_mul, mul_zero, sub_zero, zero_sub, neg_zero, mul_neg, neg_mul, neg_neg,
               Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.le_refl, and_self, and_false, false_and,
               true_and, and_true, Fin.reduceEq, Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one,
               Fin.val_two, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
               mul_add, add_mul, mul_sub, sub_mul, mul_assoc])
      · fin_cases j <;> fin_cases i <;>
          first | exact absurd rfl hj.2 | exact absurd rfl hi.1 |
            (simp only [C, p1A_cone_δ, T2, p1A_tri2_0];
             dsimp only [e17, ε, F, mapFM1, mkP1Map, succM1Data, mkP1Col,
               p1A, p1TestsU, p1TestTri2_1, tri2_1Del, tri2_1In0, tri2_1In1,
               tri2_1In2, tri2_1Out, tri2_0In, tri2_0Out, mkP1Test, DrinfeldTest.toTwistCol,
               Equiv.coe_fn_mk];
             simp only [↓reduceIte, ite_self, Units.val_one, Units.val_neg, Units.val_mul,
               mul_one, one_mul, neg_mul_neg, one_zsmul, neg_one_zsmul, neg_smul, smul_neg, smul_zero,
               zero_mul, mul_zero, sub_zero, zero_sub, neg_zero, mul_neg, neg_mul, neg_neg,
               Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.le_refl, and_self, and_false, false_and,
               true_and, and_true, Fin.reduceEq, Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one,
               Fin.val_two, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
               h_r2_e6, h_q0_e6, h_q1_e6, h_tV_e6,
               mul_add, add_mul, mul_sub, sub_mul, mul_assoc])
      · fin_cases j <;> fin_cases i <;>
          first | exact absurd rfl hj.2 | exact absurd rfl hi.2 |
            (simp only [C, p1A_cone_δ, T2, p1A_tri2_0];
             dsimp only [e17, ε, F, mapFM1, mkP1Map, succM1Data, mkP1Col,
               p1A, p1TestsU, p1TestTri2_1, tri2_1Del, tri2_1In0, tri2_1In1,
               tri2_1In2, tri2_1Out, tri2_0In, tri2_0Out, mkP1Test, DrinfeldTest.toTwistCol,
               Equiv.coe_fn_mk];
             simp only [↓reduceIte, ite_self, Units.val_one, Units.val_neg, Units.val_mul,
               mul_one, one_mul, neg_mul_neg, one_zsmul, neg_one_zsmul, neg_smul, smul_neg, smul_zero,
               zero_mul, mul_zero, sub_zero, zero_sub, neg_zero, mul_neg, neg_mul, neg_neg,
               Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.le_refl, and_self, and_false, false_and,
               true_and, and_true, Fin.reduceEq, Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one,
               Fin.val_two, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod]))
    (isAcyclic_reindex e17 (isAcyclic_push_changeSign (p1LocUHom R withPin) ε
      (push_test_acyclic R withPin 8)))

private def m2Deg (i : Fin 11) : ℤ := match i.1 with | 0 => 1 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => 0 | 10 => -2 | _ => -1

set_option maxHeartbeats 800000 in
/-- Intermediate 11-vertex complex `succM2Data` (`RHom(𝒪(-1), R → E² ⊕ E(1) → Q)`). -/
private def succM2Data : Data (p1Alg R withPin) (Fin 11) :=
  mkP1Col 11 ![2, 4, 4, 4, 4, 4, 4, 4, 6, 6, 7] m2Deg
    (fun j i ↦ match j.1, i.1 with
      | 0, 1 => -(xR R * aa R 0) | 0, 2 => -(xR R * aa R 1)
      | 0, 3 => -(xR R * ab R 0) | 0, 4 => -(xR R * ab R 1)
      | 0, 5 => -(xR R * ac R 0) | 0, 6 => -(xR R * ac R 1) | 0, 7 => -(xR R * ac R 2)
      | 1, 8 => at_ R * aq0 R 1 | 2, 8 => at_ R * aq0 R 2
      | 3, 8 => at_ R * aq1 R 1 | 4, 8 => at_ R * aq1 R 2
      | 5, 8 => -(at_ R * aV R 1) | 6, 8 => -(at_ R * aV R 2) | 7, 8 => -(at_ R * aV R 3)
      | 1, 9 => -(at_ R * aq0 R 0) | 2, 9 => -(at_ R * aq0 R 1)
      | 3, 9 => -(at_ R * aq1 R 0) | 4, 9 => -(at_ R * aq1 R 1)
      | 5, 9 => at_ R * aV R 0 | 6, 9 => at_ R * aV R 1 | 7, 9 => at_ R * aV R 2
      | 1, 10 => at_ R * aq0R R 0 | 2, 10 => at_ R * aq0R R 1
      | 3, 10 => at_ R * aq1R R 0 | 4, 10 => at_ R * aq1R R 1
      | 5, 10 => -(at_ R * aVR R 0) | 6, 10 => -(at_ R * aVR R 1) | 7, 10 => -(at_ R * aVR R 2)
      | 8, 10 => xQ R | 9, 10 => yQ R
      | 0, 8 => m1_2_6x R | 0, 9 => m2_2_6y R | 0, 10 => -(pA R .rel2S rfl)
      | _, _ => 0)
    (fun j i ↦ by
      rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
      · exact ((c0_xR R).mul (c0_aa R 0)).neg.spec
      · exact ((c0_xR R).mul (c0_aa R 1)).neg.spec
      · exact ((c0_xR R).mul (c0_ab R 0)).neg.spec
      · exact ((c0_xR R).mul (c0_ab R 1)).neg.spec
      · exact ((c0_xR R).mul (c0_ac R 0)).neg.spec
      · exact ((c0_xR R).mul (c0_ac R 1)).neg.spec
      · exact ((c0_xR R).mul (c0_ac R 2)).neg.spec
      · exact (c0_tq0 R 1).spec
      · exact (c0_tq0 R 2).spec
      · exact (c0_tq1 R 1).spec
      · exact (c0_tq1 R 2).spec
      · exact (c0_tV R 1).neg.spec
      · exact (c0_tV R 2).neg.spec
      · exact (c0_tV R 3).neg.spec
      · exact (c0_tq0 R 0).neg.spec
      · exact (c0_tq0 R 1).neg.spec
      · exact (c0_tq1 R 0).neg.spec
      · exact (c0_tq1 R 1).neg.spec
      · exact (c0_tV R 0).spec
      · exact (c0_tV R 1).spec
      · exact (c0_tV R 2).spec
      · exact (c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl)
      · exact (c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl)
      · exact (c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl)
      · exact (c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl)
      · exact ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 0) rfl)).neg
      · exact ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 1) rfl)).neg
      · exact ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 2) rfl)).neg
      · exact (c0_xQ R).spec
      · exact (c0_yQ R).spec
      · exact hs_m1_2_6x R
      · exact hs_m2_2_6y R
      · exact (HasSpec.ofLabel R .rel2S rfl).neg
      · exact HasSpec.zero R)
    (fun j l ↦ by
      have h010 : dP1 (withPin := withPin) R (pA R .rel2S rfl) =
          xR R * tri2_1Corr2 R - m1_2_6x R * xQ R - m2_2_6y R * yQ R := by
        rw [dP1_ar2S]; unfold m1_2_6x m2_2_6y tri2_1Corr2 tele3 tele4
        simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]; abel
      simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, Fin.val_castSucc, Fin.val_last]
      fin_cases j <;> fin_cases l <;>
        (dsimp only [m2Deg];
         simp only [zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero];
         try (simp only [map_neg, neg_zero, smul_zero, mul_neg, neg_mul, neg_neg,
           sgn_negOnePow_0, sgn_negOnePow_1, sgn_negOnePow_neg1, sgn_negOnePow_neg2,
           one_zsmul, neg_one_zsmul,
           ((c0_xR R).mul (c0_aa R _)).closed, ((c0_xR R).mul (c0_ab R _)).closed,
           ((c0_xR R).mul (c0_ac R _)).closed,
           (c0_tq0 R _).closed, (c0_tq1 R _).closed, (c0_tV R _).closed,
           (c0_xQ R).closed, (c0_yQ R).closed,
           dP1_t_q0R, dP1_t_q1R, dP1_t_VR, Fin.reduceCastSucc, Fin.reduceSucc, dP1_m1_2_6x, dP1_m2_2_6y, h010,
           m1_3y_6x, tri2_1Corr2, mul_add, mul_sub, mul_assoc] <;> abel)))

set_option maxHeartbeats 1200000 in
private def mapFM2 : MapData (tri2_0Data (withPin := withPin) R)
    (succM2Data (withPin := withPin) R) :=
  mkP1Map (tri2_0Data R) (succM2Data R) (tri2_0Vert (withPin := withPin))
    ![2, 4, 4, 4, 4, 4, 4, 4, 6, 6, 7]
    (fun i ↦ by fin_cases i <;> rfl) (fun j ↦ by fin_cases j <;> rfl)
      (fun j i ↦ match j.1, i.1 with
        | 0, 0 => -(xR R)
        | 1, 1 | 2, 2 | 3, 4 | 4, 5 | 5, 7 | 6, 8 | 7, 9 => eP1 R 4
        | 9, 11 => -(eP1 R 6)
        | 0, 3 => aaR R 3 | 0, 6 => abR R 3 | 0, 10 => acR R 4
        | _, _ => 0)
      (fun j i ↦ by
        rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
        · exact (c0_xR R).neg.spec
        · exact hs_eP1 R 4
        · exact hs_eP1 R 4
        · exact hs_eP1 R 4
        · exact hs_eP1 R 4
        · exact hs_eP1 R 4
        · exact hs_eP1 R 4
        · exact hs_eP1 R 4
        · exact (hs_eP1 R 6).neg
        · exact HasSpec.ofLabel R (.abvR 0 3) rfl
        · exact HasSpec.ofLabel R (.abvR 1 3) rfl
        · exact HasSpec.ofLabel R (.cR 4) rfl
        · exact HasSpec.zero R)
      (fun j l ↦ by
        have h_xR := (c0_xR (withPin := withPin) R).closed
        have h_xaa : ∀ k : Fin 3, xR (withPin := withPin) R * aa R k * eP1 R 4 = xR R * aa R k :=
          fun k ↦ mul_eP1_right R ((c0_xR R).mul (c0_aa R k)).spec 4
        have h_xab : ∀ k : Fin 3, xR (withPin := withPin) R * ab R k * eP1 R 4 = xR R * ab R k :=
          fun k ↦ mul_eP1_right R ((c0_xR R).mul (c0_ab R k)).spec 4
        have h_xac : ∀ k : Fin 4, xR (withPin := withPin) R * ac R k * eP1 R 4 = xR R * ac R k :=
          fun k ↦ mul_eP1_right R ((c0_xR R).mul (c0_ac R k)).spec 4
        have h_q0_e6 : ∀ k : Fin 3, at_ (withPin := withPin) R * aq0 R k * eP1 R 6 = at_ R * aq0 R k :=
          fun k ↦ mul_eP1_right R (c0_tq0 R k).spec 6
        have h_q1_e6 : ∀ k : Fin 3, at_ (withPin := withPin) R * aq1 R k * eP1 R 6 = at_ R * aq1 R k :=
          fun k ↦ mul_eP1_right R (c0_tq1 R k).spec 6
        have h_tV_e6 : ∀ k : Fin 4, at_ (withPin := withPin) R * aV R k * eP1 R 6 = at_ R * aV R k :=
          fun k ↦ mul_eP1_right R (c0_tV R k).spec 6
        have h_m2_e6 := mul_eP1_right R (hs_m2_2_6y (withPin := withPin) R) 6
        have h_e4_q0 : ∀ k : Fin 3, eP1 (withPin := withPin) R 4 * (at_ R * aq0 R k) = at_ R * aq0 R k :=
          fun k ↦ eP1_mul_left R (c0_tq0 R k).spec 4
        have h_e4_q1 : ∀ k : Fin 3, eP1 (withPin := withPin) R 4 * (at_ R * aq1 R k) = at_ R * aq1 R k :=
          fun k ↦ eP1_mul_left R (c0_tq1 R k).spec 4
        have h_e4_tV : ∀ k : Fin 4, eP1 (withPin := withPin) R 4 * (at_ R * aV R k) = at_ R * aV R k :=
          fun k ↦ eP1_mul_left R (c0_tV R k).spec 4
        simp only [p1A_tri2_0, Fin.sum_univ_castSucc, Fin.sum_univ_zero]
        dsimp only [succM2Data, m2Deg, mkP1Col, sgn, p1A]
        simp only [Fin.val_castSucc, Fin.val_last, tri2_0In, tri2_0Out, ↓reduceIte,
          zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero]
        fin_cases j <;>
          (simp only [↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero] <;>
           fin_cases l <;>
           (simp only [↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero] <;>
            (try simp only [sgn_negOnePow_0, sgn_negOnePow_1, sgn_negOnePow_neg1, sgn_negOnePow_neg2,
              one_zsmul, neg_one_zsmul, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
              map_zero, map_neg, smul_zero, neg_zero, mul_neg, neg_mul, neg_neg,
              h_xR, eP1_d, dP1_abvR, dP1_cR,
              h_xaa, h_xab, h_xac, h_q0_e6, h_q1_e6, h_tV_e6, h_m2_e6, h_e4_q0, h_e4_q1, h_e4_tV]) <;>
            (try simp only [p1LabelBoundary, m2_2_6y, dot3, dot4,
              mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_add, neg_sub, neg_neg,
              mul_assoc]) <;>
            abel)))

set_option maxHeartbeats 1600000 in
private lemma succM2_acyclic :
    IsAcyclic (push (p1LocUHom R withPin) (succM2Data (withPin := withPin) R)) := by
  let T2 : Data (p1Alg R withPin) (Fin 12) := tri2_0Data (withPin := withPin) R
  let F : MapData T2 (succM2Data R) := mapFM2 (withPin := withPin) R
  refine isAcyclic_push_target_of_cone (p1LocUHom R withPin) F
    (show IsAcyclic (push (p1LocUHom R withPin) T2) from push_test_acyclic R withPin 7) ?_
  -- Step 1: eliminate `(.inl 9, .inr 11)` via `isAcyclic_of_gaussian_unit`.
  let C := cone F
  have hgu := isAcyclic_of_gaussian_unit (push (p1LocUHom R withPin) C) (.inl 9) (.inr 11)
    (by decide) rfl rfl (by change (p1LocUHom R withPin).toAlgebraHom 0 = 0; exact map_zero _)
    (by change (p1LocUHom R withPin).toAlgebraHom (-0) = 0; rw [map_neg, map_zero, neg_zero])
    (by change (p1LocUHom R withPin).toAlgebraHom 0 = 0; exact map_zero _) (-1)
    (by change (p1LocUHom R withPin).toAlgebraHom (-(C.f (.inl 9))) = (-1 : ℤ) • _; rw [map_neg, neg_one_zsmul]; rfl)
  refine hgu.mpr ?_
  -- Step 2: eliminate the 7 diagonal pairs `(L:1..7, R:{1,2,4,5,7,8,9})` via `isAcyclic_of_diagGauss`.
  let e21 : Fin 7 ⊕ (Fin 7 ⊕ Fin 7) ≃ { x : Fin 11 ⊕ Fin 12 // x ≠ .inl 9 ∧ x ≠ .inr 11 } :=
    { toFun := fun x ↦ match x with
        | .inl a => match a.1 with
          | 0 => ⟨.inl 0, by decide⟩ | 1 => ⟨.inr 0, by decide⟩ | 2 => ⟨.inr 3, by decide⟩
          | 3 => ⟨.inr 6, by decide⟩ | 4 => ⟨.inr 10, by decide⟩ | 5 => ⟨.inl 8, by decide⟩
          | _ => ⟨.inl 10, by decide⟩
        | .inr (.inl a) => match a.1 with
          | 0 => ⟨.inl 1, by decide⟩ | 1 => ⟨.inl 2, by decide⟩ | 2 => ⟨.inl 3, by decide⟩
          | 3 => ⟨.inl 4, by decide⟩ | 4 => ⟨.inl 5, by decide⟩ | 5 => ⟨.inl 6, by decide⟩
          | _ => ⟨.inl 7, by decide⟩
        | .inr (.inr a) => match a.1 with
          | 0 => ⟨.inr 1, by decide⟩ | 1 => ⟨.inr 2, by decide⟩ | 2 => ⟨.inr 4, by decide⟩
          | 3 => ⟨.inr 5, by decide⟩ | 4 => ⟨.inr 7, by decide⟩ | 5 => ⟨.inr 8, by decide⟩
          | _ => ⟨.inr 9, by decide⟩
      invFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl 0 => .inl 0 | .inr 0 => .inl 1 | .inr 3 => .inl 2 | .inr 6 => .inl 3
        | .inr 10 => .inl 4 | .inl 8 => .inl 5 | .inl 10 => .inl 6
        | .inl 1 => .inr (.inl 0) | .inl 2 => .inr (.inl 1) | .inl 3 => .inr (.inl 2)
        | .inl 4 => .inr (.inl 3) | .inl 5 => .inr (.inl 4) | .inl 6 => .inr (.inl 5)
        | .inl 7 => .inr (.inl 6)
        | .inr 1 => .inr (.inr 0) | .inr 2 => .inr (.inr 1) | .inr 4 => .inr (.inr 2)
        | .inr 5 => .inr (.inr 3) | .inr 7 => .inr (.inr 4) | .inr 8 => .inr (.inr 5)
        | .inr 9 => .inr (.inr 6)
        | .inl 9 => absurd rfl hx.1 | .inr 11 => absurd rfl hx.2
      left_inv := fun x ↦ by rcases x with a | a | a <;> fin_cases a <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with a | a <;> fin_cases a <;>
          first | exact absurd rfl hx.1 | exact absurd rfl hx.2 | rfl }
  let ε7 : Fin 7 → ℤˣ := fun k ↦ if 2 ≤ k.1 ∧ k.1 ≤ 4 then -1 else 1
  have he21 : ∀ x : Fin 7 ⊕ (Fin 7 ⊕ Fin 7), (e21 x).1 = match x with
      | .inl a => match a.1 with
        | 0 => .inl 0 | 1 => .inr 0 | 2 => .inr 3 | 3 => .inr 6 | 4 => .inr 10 | 5 => .inl 8 | _ => .inl 10
      | .inr (.inl a) => match a.1 with
        | 0 => .inl 1 | 1 => .inl 2 | 2 => .inl 3 | 3 => .inl 4 | 4 => .inl 5 | 5 => .inl 6 | _ => .inl 7
      | .inr (.inr a) => match a.1 with
        | 0 => .inr 1 | 1 => .inr 2 | 2 => .inr 4 | 3 => .inr 5 | 4 => .inr 7 | 5 => .inr 8 | _ => .inr 9 :=
    fun x ↦ by rcases x with a | a | a <;> fin_cases a <;> rfl
  refine isAcyclic_reindex_symm _ e21 (isAcyclic_of_diagGauss _
      (push (p1LocUHom R withPin) (changeSign (succM1Data R) ε7)) (fun _ ↦ 1)
      (fun j ↦ by fin_cases j <;> rfl)
      (fun j ↦ by fin_cases j <;> rfl)
      (fun c ↦ by fin_cases c <;> rfl)
      (fun c ↦ by fin_cases c <;> rfl)
      (fun c₁ c₂ ↦ by
        dsimp only [reindex, gaussian]
        simp only [push_δ_uP1, push_f_uP1, Units.val_neg, Units.val_one, neg_one_zsmul, one_zsmul,
          ← uP1_neg, ← uP1_mul, ← uP1_sub, ← uP1_zero]
        refine congrArg uP1 ?_
        fin_cases c₁ <;> fin_cases c₂ <;>
          (simp only [C, p1A_cone_δ, he21];
           dsimp only [cone, F, mapFM2, mkP1Map, succM2Data, mkP1Col, p1A];
           simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero, smul_zero];
           try rfl))
      (fun c₁ c₂ ↦ by
        dsimp only [reindex, gaussian]
        fin_cases c₁ <;> fin_cases c₂ <;>
          (simp only [Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
             Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
             push_δ_uP1, push_f_uP1, Units.val_neg, Units.val_one, neg_one_zsmul, one_zsmul,
             ← uP1_neg, ← uP1_mul, ← uP1_sub, ← uP1_zero];
           refine congrArg uP1 ?_;
           simp only [C, p1A_cone_δ, he21];
           dsimp only [cone, F, mapFM2, mkP1Map, succM2Data, mkP1Col, p1A];
           simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero, smul_zero];
           try rfl))
      (fun j i ↦ by
        have h_r2_e6 := mul_eP1_right R (HasSpec.ofLabel (withPin := withPin) R .rel2 rfl) 6
        have h_q0_e6 : ∀ k : Fin 3, at_ (withPin := withPin) R * aq0 R k * eP1 R 6 = at_ R * aq0 R k :=
          fun k ↦ mul_eP1_right R (c0_tq0 R k).spec 6
        have h_q1_e6 : ∀ k : Fin 3, at_ (withPin := withPin) R * aq1 R k * eP1 R 6 = at_ R * aq1 R k :=
          fun k ↦ mul_eP1_right R (c0_tq1 R k).spec 6
        have h_tV_e6 : ∀ k : Fin 4, at_ (withPin := withPin) R * aV R k * eP1 R 6 = at_ R * aV R k :=
          fun k ↦ mul_eP1_right R (c0_tV R k).spec 6
        have h_m1_e6 := mul_eP1_right R (c0_m1_3y_6x (withPin := withPin) R).spec 6
        have h_e6_yQ := eP1_mul_left R (c0_yQ (withPin := withPin) R).spec 6
        have h_e6_xQ := eP1_mul_left R (c0_xQ (withPin := withPin) R).spec 6
        have hf9 : p1A (C.f (.inl 9)) = eP1 R 6 := rfl
        dsimp only [reindex, gaussian]
        rw [Fin.sum_univ_seven]
        simp only [push_δ_uP1, push_f_uP1, Units.val_one, Units.val_neg, one_zsmul, neg_one_zsmul,
          ← uP1_neg, ← uP1_mul, ← uP1_add, ← uP1_sub]
        refine congrArg uP1 ?_
        simp only [hf9, p1A_changeSign_δ, C, p1A_cone_δ, he21]
        fin_cases j <;> fin_cases i <;>
          (dsimp only; simp only [T2, p1A_tri2_0];
           dsimp only [ε7, cone, F, mapFM2, mkP1Map, succM2Data, succM1Data, mkP1Col,
             tri2_0In, tri2_0Out, p1A];
           simp only [Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
             Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff,
             Nat.reduceLeDiff, Nat.le_refl, and_self, and_false, false_and, ↓reduceIte,
             Units.val_neg, Units.val_one, Units.val_mul, mul_one, one_mul, neg_mul_neg,
             neg_one_zsmul, one_zsmul, neg_smul, smul_neg,
             zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
             mul_neg, neg_mul, neg_neg, neg_zero, smul_zero,
             h_r2_e6, h_q0_e6, h_q1_e6, h_tV_e6, h_m1_e6, h_e6_yQ, h_e6_xQ];
           try (simp only [m1_3y_6x, tri2_1Corr2, dot3, dot4,
             mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, neg_add, neg_sub, neg_neg,
             mul_assoc]; abel)))
      (isAcyclic_push_changeSign (p1LocUHom R withPin) ε7 (succM1_acyclic R)))

private def g0_1_6x : pathAlgebra R (P1V withPin) :=
  ah1 R * m1_2_6x R -
  (ar1 R 0 * (at_ R * aV R 1) + ar1 R 1 * (at_ R * aV R 2) + ar1 R 2 * (at_ R * aV R 3))

private def g0_1_6y : pathAlgebra R (P1V withPin) :=
  ah1 R * m2_2_6y R +
  ar1 R 0 * (at_ R * aV R 0) + ar1 R 1 * (at_ R * aV R 1) + ar1 R 2 * (at_ R * aV R 2)

private def g0_1_7 : pathAlgebra R (P1V withPin) :=
  -(ah1 R * pA R .rel2S rfl) -
  ar1 R 0 * (at_ R * aVR R 0) - ar1 R 1 * (at_ R * aVR R 1) - ar1 R 2 * (at_ R * aVR R 2)

private lemma hs_g0_1_6x : HasSpec (withPin := withPin) R 1 6 (-1) (g0_1_6x R) :=
  ((c0_h1 R).spec.mul (hs_m1_2_6x R)).sub
    ((((HasSpec.ofLabel R (.rel1 0) rfl).mul (c0_tV R 1).spec).add
      ((HasSpec.ofLabel R (.rel1 1) rfl).mul (c0_tV R 2).spec)).add
      ((HasSpec.ofLabel R (.rel1 2) rfl).mul (c0_tV R 3).spec))

private lemma hs_g0_1_6y : HasSpec (withPin := withPin) R 1 6 (-1) (g0_1_6y R) :=
  ((((c0_h1 R).spec.mul (hs_m2_2_6y R)).add
    ((HasSpec.ofLabel R (.rel1 0) rfl).mul (c0_tV R 0).spec)).add
    ((HasSpec.ofLabel R (.rel1 1) rfl).mul (c0_tV R 1).spec)).add
    ((HasSpec.ofLabel R (.rel1 2) rfl).mul (c0_tV R 2).spec)

private lemma hs_g0_1_7 : HasSpec (withPin := withPin) R 1 7 (-2) (g0_1_7 R) :=
  (((((c0_h1 R).spec.mul (HasSpec.ofLabel R .rel2S rfl)).neg).sub
    ((HasSpec.ofLabel R (.rel1 0) rfl).mul ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 0) rfl)))).sub
    ((HasSpec.ofLabel R (.rel1 1) rfl).mul ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 1) rfl)))).sub
    ((HasSpec.ofLabel R (.rel1 2) rfl).mul ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 2) rfl)))

set_option maxHeartbeats 1600000 in
private lemma dP1_g0_1_7 :
    dP1 (withPin := withPin) R (g0_1_7 R) =
      -(pa0 R * (at_ R * aq0R R 0) + pa1 R * (at_ R * aq0R R 1) +
        pb0 R * (at_ R * aq1R R 0) + pb1 R * (at_ R * aq1R R 1)) +
      g0_1_6x R * xQ R + g0_1_6y R * yQ R := by
  have hr : ∀ k : Fin 3, dP1 (withPin := withPin) R (ar1 R k * (at_ R * aVR R k)) =
      ah1 R * xR R * ac R k.castSucc * (at_ R * aVR R k) -
      ar1 R k * (at_ R * aV R k.castSucc * yQ R - at_ R * aV R k.succ * xQ R) := fun k ↦ by
    rw [dP1_mul_degNeg1 R (HasSpec.ofLabel R (.rel1 k) rfl), dP1_pA, dP1_t_VR]
    fin_cases k <;> rfl
  unfold g0_1_7 g0_1_6x g0_1_6y m1_2_6x m2_2_6y
  simp only [map_sub, map_neg]
  rw [dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_ar2S, hr 0, hr 1, hr 2]
  simp only [tele3, tele4, pa0, pa1, pb0, pb1, Fin.reduceCastSucc, Fin.reduceSucc,
    mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  abel

private def g0Deg (i : Fin 8) : ℤ := match i.1 with | 0 => 1 | 1 | 2 | 3 | 4 => 0 | 7 => -2 | _ => -1

set_option maxHeartbeats 800000 in
/-- Intermediate 8-vertex complex `succG0Data` (`RHom(𝒪(-1), P → E² → Q)`). -/
private def succG0Data : Data (p1Alg R withPin) (Fin 8) :=
  mkP1Col 8 ![1, 4, 4, 4, 4, 6, 6, 7] g0Deg
    (fun j i ↦ match j.1, i.1 with
      | 0, 1 => -(pa0 R) | 0, 2 => -(pa1 R) | 0, 3 => -(pb0 R) | 0, 4 => -(pb1 R)
      | 1, 5 => at_ R * aq0 R 1 | 2, 5 => at_ R * aq0 R 2
      | 3, 5 => at_ R * aq1 R 1 | 4, 5 => at_ R * aq1 R 2
      | 1, 6 => -(at_ R * aq0 R 0) | 2, 6 => -(at_ R * aq0 R 1)
      | 3, 6 => -(at_ R * aq1 R 0) | 4, 6 => -(at_ R * aq1 R 1)
      | 1, 7 => at_ R * aq0R R 0 | 2, 7 => at_ R * aq0R R 1
      | 3, 7 => at_ R * aq1R R 0 | 4, 7 => at_ R * aq1R R 1
      | 5, 7 => xQ R | 6, 7 => yQ R
      | 0, 5 => g0_1_6x R | 0, 6 => g0_1_6y R | 0, 7 => g0_1_7 R
      | _, _ => 0)
    (fun j i ↦ by
      rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
      · exact (c0_pa0 R).neg.spec
      · exact (c0_pa1 R).neg.spec
      · exact (c0_pb0 R).neg.spec
      · exact (c0_pb1 R).neg.spec
      · exact (c0_tq0 R 1).spec
      · exact (c0_tq0 R 2).spec
      · exact (c0_tq1 R 1).spec
      · exact (c0_tq1 R 2).spec
      · exact (c0_tq0 R 0).neg.spec
      · exact (c0_tq0 R 1).neg.spec
      · exact (c0_tq1 R 0).neg.spec
      · exact (c0_tq1 R 1).neg.spec
      · exact (c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl)
      · exact (c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl)
      · exact (c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl)
      · exact (c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl)
      · exact (c0_xQ R).spec
      · exact (c0_yQ R).spec
      · exact hs_g0_1_6x R
      · exact hs_g0_1_6y R
      · exact hs_g0_1_7 R
      · exact HasSpec.zero R)
    (fun j l ↦ by
      have h05 : dP1 (withPin := withPin) R (g0_1_6x R) =
          -(pa0 R * (at_ R * aq0 R 1) + pa1 R * (at_ R * aq0 R 2) +
            pb0 R * (at_ R * aq1 R 1) + pb1 R * (at_ R * aq1 R 2)) := by
        unfold g0_1_6x
        simp only [map_sub, map_add]
        rw [dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_m1_2_6x,
          dP1_mul_right_closed R (HasSpec.ofLabel R (.rel1 0) rfl) (c0_tV R 1).closed,
          dP1_mul_right_closed R (HasSpec.ofLabel R (.rel1 1) rfl) (c0_tV R 2).closed,
          dP1_mul_right_closed R (HasSpec.ofLabel R (.rel1 2) rfl) (c0_tV R 3).closed]
        simp only [dP1_pA, p1LabelBoundary, m1_3y_6x, pa0, pa1, pb0, pb1, mul_add, mul_sub,
          mul_neg, mul_assoc]
        abel
      have h06 : dP1 (withPin := withPin) R (g0_1_6y R) =
          pa0 R * (at_ R * aq0 R 0) + pa1 R * (at_ R * aq0 R 1) +
          pb0 R * (at_ R * aq1 R 0) + pb1 R * (at_ R * aq1 R 1) := by
        unfold g0_1_6y
        simp only [map_add]
        rw [dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_m2_2_6y,
          dP1_mul_right_closed R (HasSpec.ofLabel R (.rel1 0) rfl) (c0_tV R 0).closed,
          dP1_mul_right_closed R (HasSpec.ofLabel R (.rel1 1) rfl) (c0_tV R 1).closed,
          dP1_mul_right_closed R (HasSpec.ofLabel R (.rel1 2) rfl) (c0_tV R 2).closed]
        simp only [dP1_pA, p1LabelBoundary, pa0, pa1, pb0, pb1, mul_add, mul_sub, mul_assoc]
        abel
      have h07 := dP1_g0_1_7 (withPin := withPin) R
      simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, Fin.val_castSucc, Fin.val_last]
      fin_cases j <;> fin_cases l <;>
        (dsimp only [g0Deg];
         simp only [zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero];
         try (simp only [map_neg, neg_zero, smul_zero, mul_neg, neg_mul, neg_neg,
           sgn_negOnePow_0, sgn_negOnePow_1, sgn_negOnePow_neg1, sgn_negOnePow_neg2,
           one_zsmul, neg_one_zsmul,
           (c0_pa0 R).closed, (c0_pa1 R).closed, (c0_pb0 R).closed, (c0_pb1 R).closed,
           (c0_tq0 R _).closed, (c0_tq1 R _).closed, (c0_xQ R).closed, (c0_yQ R).closed,
           dP1_t_q0R, dP1_t_q1R, Fin.reduceCastSucc, Fin.reduceSucc, h05, h06, h07] <;> abel)))

set_option maxHeartbeats 1200000 in
private def mapFG0 : MapData (succM2Data (withPin := withPin) R) (succG0Data (withPin := withPin) R) :=
  mkP1Map (succM2Data R) (succG0Data R)
    ![2, 4, 4, 4, 4, 4, 4, 4, 6, 6, 7] ![1, 4, 4, 4, 4, 6, 6, 7]
    (fun i ↦ by fin_cases i <;> rfl) (fun j ↦ by fin_cases j <;> rfl)
      (fun j i ↦ match j.1, i.1 with
        | 0, 0 => ah1 R
        | 1, 1 | 2, 2 | 3, 3 | 4, 4 => eP1 R 4
        | 5, 8 | 6, 9 => eP1 R 6
        | 7, 10 => eP1 R 7
        | 0, 5 => ar1 R 0 | 0, 6 => ar1 R 1 | 0, 7 => ar1 R 2
        | _, _ => 0)
      (fun j i ↦ by
        rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
        · exact (c0_h1 R).spec
        · exact hs_eP1 R 4
        · exact hs_eP1 R 4
        · exact hs_eP1 R 4
        · exact hs_eP1 R 4
        · exact hs_eP1 R 6
        · exact hs_eP1 R 6
        · exact hs_eP1 R 7
        · exact HasSpec.ofLabel R (.rel1 0) rfl
        · exact HasSpec.ofLabel R (.rel1 1) rfl
        · exact HasSpec.ofLabel R (.rel1 2) rfl
        · exact HasSpec.zero R)
      (fun j l ↦ by
        have h_h1 := (c0_h1 (withPin := withPin) R).closed
        have h_e4_q0 : ∀ k : Fin 3, eP1 (withPin := withPin) R 4 * (at_ R * aq0 R k) = at_ R * aq0 R k :=
          fun k ↦ eP1_mul_left R (c0_tq0 R k).spec 4
        have h_e4_q1 : ∀ k : Fin 3, eP1 (withPin := withPin) R 4 * (at_ R * aq1 R k) = at_ R * aq1 R k :=
          fun k ↦ eP1_mul_left R (c0_tq1 R k).spec 4
        have h_e4_qR : ∀ (w k : Fin 2), eP1 (withPin := withPin) R 4 * (at_ R * pA R (.qR w k) rfl) =
            at_ R * pA R (.qR w k) rfl :=
          fun w k ↦ eP1_mul_left R ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR w k) rfl)) 4
        have h_e6_xQ := eP1_mul_left R (c0_xQ (withPin := withPin) R).spec 6
        have h_e6_yQ := eP1_mul_left R (c0_yQ (withPin := withPin) R).spec 6
        have h_pa0_e := mul_eP1_right R (c0_pa0 (withPin := withPin) R).spec 4
        have h_pa1_e := mul_eP1_right R (c0_pa1 (withPin := withPin) R).spec 4
        have h_pb0_e := mul_eP1_right R (c0_pb0 (withPin := withPin) R).spec 4
        have h_pb1_e := mul_eP1_right R (c0_pb1 (withPin := withPin) R).spec 4
        have h_q0_e6 : ∀ k : Fin 3, at_ (withPin := withPin) R * aq0 R k * eP1 R 6 = at_ R * aq0 R k :=
          fun k ↦ mul_eP1_right R (c0_tq0 R k).spec 6
        have h_q1_e6 : ∀ k : Fin 3, at_ (withPin := withPin) R * aq1 R k * eP1 R 6 = at_ R * aq1 R k :=
          fun k ↦ mul_eP1_right R (c0_tq1 R k).spec 6
        have h_qR_e7 : ∀ (w k : Fin 2), at_ (withPin := withPin) R * pA R (.qR w k) rfl * eP1 R 7 =
            at_ R * pA R (.qR w k) rfl :=
          fun w k ↦ mul_eP1_right R ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR w k) rfl)) 7
        have h_xQ_e7 := mul_eP1_right R (c0_xQ (withPin := withPin) R).spec 7
        have h_yQ_e7 := mul_eP1_right R (c0_yQ (withPin := withPin) R).spec 7
        have h_g0x_e := mul_eP1_right R (hs_g0_1_6x (withPin := withPin) R) 6
        have h_g0y_e := mul_eP1_right R (hs_g0_1_6y (withPin := withPin) R) 6
        have h_g07_e := mul_eP1_right R (hs_g0_1_7 (withPin := withPin) R) 7
        simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero]
        dsimp only [succG0Data, g0Deg, succM2Data, mkP1Col, sgn, p1A]
        simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte,
          zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero]
        fin_cases j <;>
          (simp only [↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero] <;>
           fin_cases l <;>
           (simp only [↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero] <;>
            (try simp only [sgn_negOnePow_0, sgn_negOnePow_1, sgn_negOnePow_neg1, sgn_negOnePow_neg2,
              one_zsmul, neg_one_zsmul, zero_mul, mul_zero, add_zero, zero_add,
              map_zero, map_neg, smul_zero, neg_zero, mul_neg, neg_mul, neg_neg,
              h_h1, eP1_d, dP1_pA,
              h_e4_q0, h_e4_q1, h_e4_qR, h_e6_xQ, h_e6_yQ,
              h_pa0_e, h_pa1_e, h_pb0_e, h_pb1_e, h_q0_e6, h_q1_e6, h_qR_e7,
              h_xQ_e7, h_yQ_e7, h_g0x_e, h_g0y_e, h_g07_e]) <;>
            (try simp only [p1LabelBoundary, pa0, pa1, pb0, pb1, g0_1_6x, g0_1_6y, g0_1_7,
              mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_add, neg_sub, neg_neg,
              mul_assoc]) <;>
            abel)))

set_option maxHeartbeats 800000 in
private lemma succG0_acyclic :
    IsAcyclic (push (p1LocUHom R withPin) (succG0Data (withPin := withPin) R)) := by
  let F : MapData (succM2Data (withPin := withPin) R) (succG0Data R) := mapFG0 (withPin := withPin) R
  let isSub : Fin 8 ⊕ Fin 11 → Bool
    | .inl j => j.1 = 0
    | .inr i => i.1 = 0 ∨ (5 ≤ i.1 ∧ i.1 ≤ 7)
  have hp : ∀ j i, isSub i = true → ¬ isSub j = true → (cone F).δ j i = 0 := by
    rintro (j | j) (i | i) hi hj <;> fin_cases j <;> fin_cases i <;>
      first | (simp [isSub] at hi; done) | (simp [isSub] at hj; done) | rfl | exact neg_zero
  refine isAcyclic_push_target_of_cone (p1LocUHom R withPin) F (succM2_acyclic R)
    (isAcyclic_push_of_split (p1LocUHom R withPin) (cone F) (fun x ↦ isSub x = true) hp ?_ ?_)
  · let eS : { x : Fin 8 ⊕ Fin 11 // isSub x = true } ≃ Fin 5 :=
      { toFun := fun ⟨x, hx⟩ ↦ match x with
          | .inl 0 => 0 | .inr 0 => 1 | .inr 5 => 2 | .inr 6 => 3 | .inr 7 => 4
          | .inl _ | .inr _ => 0
        invFun := fun k ↦ match k.1 with
          | 0 => ⟨.inl 0, rfl⟩ | 1 => ⟨.inr 0, rfl⟩ | 2 => ⟨.inr 5, rfl⟩
          | 3 => ⟨.inr 6, rfl⟩ | _ => ⟨.inr 7, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with a | a <;> fin_cases a <;> first | (simp [isSub] at hx; done) | rfl
        right_inv := fun k ↦ by fin_cases k <;> rfl }
    refine isAcyclic_push_of_congr (p1LocUHom R withPin)
      (T₁ := reindex (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
        (p1TestsU R withPin 5)) eS)
      (fun ⟨x, hx⟩ ↦ by rcases x with a | a <;> fin_cases a <;> first | (simp [isSub] at hx; done) | rfl)
      (fun ⟨x, hx⟩ ↦ by rcases x with a | a <;> fin_cases a <;> first | (simp [isSub] at hx; done) | rfl)
      (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
        rcases j with j | j <;> rcases i with i | i <;> fin_cases j <;> fin_cases i <;>
          first | (simp [isSub] at hj; done) | (simp [isSub] at hi; done) | rfl | exact neg_zero.symm |
            exact (neg_neg _).symm)
      (isAcyclic_push_reindex (p1LocUHom R withPin) eS (push_test_acyclic R withPin 5))
  · let eQ : Fin 7 ⊕ Fin 7 ≃ { x : Fin 8 ⊕ Fin 11 // ¬ isSub x = true } :=
      { toFun := fun x ↦ match x with
          | .inl 0 => ⟨.inl 1, by simp [isSub]⟩ | .inl 1 => ⟨.inl 2, by simp [isSub]⟩
          | .inl 2 => ⟨.inl 3, by simp [isSub]⟩ | .inl 3 => ⟨.inl 4, by simp [isSub]⟩
          | .inl 4 => ⟨.inl 5, by simp [isSub]⟩ | .inl 5 => ⟨.inl 6, by simp [isSub]⟩
          | .inl 6 => ⟨.inl 7, by simp [isSub]⟩
          | .inr 0 => ⟨.inr 1, by simp [isSub]⟩ | .inr 1 => ⟨.inr 2, by simp [isSub]⟩
          | .inr 2 => ⟨.inr 3, by simp [isSub]⟩ | .inr 3 => ⟨.inr 4, by simp [isSub]⟩
          | .inr 4 => ⟨.inr 8, by simp [isSub]⟩ | .inr 5 => ⟨.inr 9, by simp [isSub]⟩
          | .inr 6 => ⟨.inr 10, by simp [isSub]⟩
        invFun := fun ⟨x, hx⟩ ↦ match x with
          | .inl 1 => .inl 0 | .inl 2 => .inl 1 | .inl 3 => .inl 2 | .inl 4 => .inl 3
          | .inl 5 => .inl 4 | .inl 6 => .inl 5 | .inl 7 => .inl 6
          | .inr 1 => .inr 0 | .inr 2 => .inr 1 | .inr 3 => .inr 2 | .inr 4 => .inr 3
          | .inr 8 => .inr 4 | .inr 9 => .inr 5 | .inr 10 => .inr 6
          | .inl _ | .inr _ => .inl 0
        left_inv := fun x ↦ by rcases x with a | a <;> fin_cases a <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with a | a <;> fin_cases a <;> first | (simp [isSub] at hx; done) | rfl }
    exact isAcyclic_push_pairMatch_equiv (p1LocUHom R withPin) (quotBy (cone F) _ hp) eQ (fun _ ↦ 1)
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
      (fun a b ↦ by
        fin_cases a <;> fin_cases b <;>
          first
          | (simp only [↓reduceIte, Units.val_one, one_zsmul]; rfl)
          | (simp only [if_neg (by decide : _ ≠ _)]; rfl))

set_option maxHeartbeats 1200000 in
private def mapFC1 (withPin : Bool) :
    MapData (succC1Data R withPin) (shift (succG0Data (withPin := withPin) R) (-1)) :=
  mkP1Map (succC1Data R withPin) _
    ![1, 4, 4, 4, 4, 4, 4, 7] ![1, 4, 4, 4, 4, 6, 6, 7]
    (fun i ↦ by fin_cases i <;> rfl) (fun j ↦ by fin_cases j <;> rfl)
      (fun j i ↦ match j.1, i.1 with
        | 0, 0 => eP1 R 1
        | 1, 1 | 2, 2 | 3, 5 | 4, 6 => -(eP1 R 4)
        | 6, 7 => yQ R
        | 3, 7 => at_ R * aq1R R 0 | 4, 7 => at_ R * aq1R R 1
        | _, _ => 0)
      (fun j i ↦ by
        rcases j with ⟨j, hj⟩; rcases i with ⟨i, hi⟩; dsimp only; split
        · exact hs_eP1 R 1
        · exact (hs_eP1 R 4).neg
        · exact (hs_eP1 R 4).neg
        · exact (hs_eP1 R 4).neg
        · exact (hs_eP1 R 4).neg
        · exact (c0_yQ R).spec
        · exact (c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl)
        · exact (c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl)
        · exact HasSpec.zero R)
      (fun j l ↦ by
        have h_yQ := (c0_yQ (withPin := withPin) R).closed
        have h_e1_pa0 := eP1_mul_left R (c0_pa0 (withPin := withPin) R).spec 1
        have h_e1_pa1 := eP1_mul_left R (c0_pa1 (withPin := withPin) R).spec 1
        have h_e1_pb0 := eP1_mul_left R (c0_pb0 (withPin := withPin) R).spec 1
        have h_e1_pb1 := eP1_mul_left R (c0_pb1 (withPin := withPin) R).spec 1
        have h_e1_r1q := eP1_mul_left R (hs_succH0_r1q_r (withPin := withPin) R) 1
        have h_e4_q0y : ∀ k : Fin 3, eP1 (withPin := withPin) R 4 * (at_ R * aq0 R k * yQ R) =
            at_ R * aq0 R k * yQ R := fun k ↦ eP1_mul_left R ((c0_tq0 R k).mul (c0_yQ R)).spec 4
        have h_e4_q1x : ∀ k : Fin 3, eP1 (withPin := withPin) R 4 * (at_ R * aq1 R k * xQ R) =
            at_ R * aq1 R k * xQ R := fun k ↦ eP1_mul_left R ((c0_tq1 R k).mul (c0_xQ R)).spec 4
        have h_pa0_e := mul_eP1_right R (c0_pa0 (withPin := withPin) R).spec 4
        have h_pa1_e := mul_eP1_right R (c0_pa1 (withPin := withPin) R).spec 4
        have h_pb0_e := mul_eP1_right R (c0_pb0 (withPin := withPin) R).spec 4
        have h_pb1_e := mul_eP1_right R (c0_pb1 (withPin := withPin) R).spec 4
        simp only [p1A_shift, sgn_negOnePow_neg1, neg_one_zsmul,
          Fin.sum_univ_castSucc, Fin.sum_univ_zero]
        dsimp only [succG0Data, g0Deg, succC1Data, shift, mkP1Col, sgn, p1A]
        simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte,
          zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero]
        fin_cases j <;>
          (simp only [↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero] <;>
           fin_cases l <;>
           (simp only [↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, map_zero, smul_zero, neg_zero] <;>
            (try simp only [Int.reduceAdd, Int.reduceSub, Int.reduceNeg,
              sgn_negOnePow_0, sgn_negOnePow_1, sgn_negOnePow_2, sgn_negOnePow_neg1, sgn_negOnePow_neg2, sgn_negOnePow_neg3,
              one_zsmul, neg_one_zsmul, zero_mul, mul_zero, add_zero, zero_add,
              map_zero, map_neg, smul_zero, neg_zero, mul_neg, neg_mul, neg_neg,
              eP1_d, h_yQ, dP1_t_q1R, Fin.reduceCastSucc, Fin.reduceSucc,
              h_e1_pa0, h_e1_pa1, h_e1_pb0, h_e1_pb1, h_e1_r1q, h_e4_q0y, h_e4_q1x,
              h_pa0_e, h_pa1_e, h_pb0_e, h_pb1_e]) <;>
            (try simp only [g0_1_6y, m2_2_6y, succH0_r1q_r,
              mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, neg_add, neg_sub, neg_neg,
              mul_assoc]) <;>
            abel)))

set_option maxHeartbeats 3200000 in
/-- `succC1Data` is acyclic over `p1LocU R withPin`. -/
theorem succC1_acyclic (withPin : Bool) :
    IsAcyclic (push (p1LocUHom R withPin) (succC1Data R withPin)) := by
  let G0s := shift (succG0Data (withPin := withPin) R) (-1)
  have hG0s : IsAcyclic (push (p1LocUHom R withPin) G0s) :=
    isAcyclic_push_shift (p1LocUHom R withPin) (-1) (succG0_acyclic R)
  let F : MapData (succC1Data R withPin) G0s := mapFC1 R withPin
  let isSub : Fin 8 ⊕ Fin 8 → Bool
    | .inl j => j.1 ≤ 4
    | .inr i => i.1 ≤ 2 ∨ i.1 = 5 ∨ i.1 = 6
  have hp : ∀ j i, isSub i = true → ¬ isSub j = true → (cone F).δ j i = 0 := by
    rintro (j | j) (i | i) hi hj <;> fin_cases j <;> fin_cases i <;>
      first | (simp [isSub] at hi; done) | (simp [isSub] at hj; done) | rfl | exact neg_zero |
        exact smul_zero ((-1 : ℤ).negOnePow : ℤ)
  refine isAcyclic_push_of_cone (p1LocUHom R withPin) F hG0s
    (isAcyclic_push_of_split (p1LocUHom R withPin) (cone F) (fun x ↦ isSub x = true) hp ?_ ?_)
  · let eS : Fin 5 ⊕ Fin 5 ≃ { x : Fin 8 ⊕ Fin 8 // isSub x = true } :=
      { toFun := fun x ↦ match x with
          | .inl 0 => ⟨.inl 0, rfl⟩ | .inl 1 => ⟨.inl 1, rfl⟩ | .inl 2 => ⟨.inl 2, rfl⟩
          | .inl 3 => ⟨.inl 3, rfl⟩ | .inl 4 => ⟨.inl 4, rfl⟩
          | .inr 0 => ⟨.inr 0, rfl⟩ | .inr 1 => ⟨.inr 1, rfl⟩ | .inr 2 => ⟨.inr 2, rfl⟩
          | .inr 3 => ⟨.inr 5, rfl⟩ | .inr 4 => ⟨.inr 6, rfl⟩
        invFun := fun ⟨x, hx⟩ ↦ match x with
          | .inl 0 => .inl 0 | .inl 1 => .inl 1 | .inl 2 => .inl 2 | .inl 3 => .inl 3 | .inl 4 => .inl 4
          | .inr 0 => .inr 0 | .inr 1 => .inr 1 | .inr 2 => .inr 2 | .inr 5 => .inr 3 | .inr 6 => .inr 4
          | .inl _ | .inr _ => .inl 0
        left_inv := fun x ↦ by rcases x with a | a <;> fin_cases a <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with a | a <;> fin_cases a <;> first | (simp [isSub] at hx; done) | rfl }
    exact isAcyclic_push_pairMatch_equiv (p1LocUHom R withPin) (subBy (cone F) _ hp) eS
      (fun a ↦ if a.1 = 0 then (1 : ℤˣ) else -1)
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
      (fun a b ↦ by
        fin_cases a <;> fin_cases b <;>
          simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte,
            Units.val_one, Units.val_neg, one_zsmul, neg_one_zsmul] <;> rfl)
  · -- Remaining 6 vertices: `elemRowZeroCol` (`R:a2 ↦ R:a2 - t*q0_2 * L:6y`), split into `Q1Zero_E` and `Q0Inf_E`.
    let e6 : Fin 6 ≃ { x : Fin 8 ⊕ Fin 8 // ¬ isSub x = true } :=
      { toFun := fun k ↦ match k.1 with
          | 0 => ⟨.inl 5, by simp [isSub]⟩ | 1 => ⟨.inl 6, by simp [isSub]⟩
          | 2 => ⟨.inl 7, by simp [isSub]⟩ | 3 => ⟨.inr 3, by simp [isSub]⟩
          | 4 => ⟨.inr 4, by simp [isSub]⟩ | _ => ⟨.inr 7, by simp [isSub]⟩
        invFun := fun ⟨x, hx⟩ ↦ match x with
          | .inl 5 => 0 | .inl 6 => 1 | .inl 7 => 2 | .inr 3 => 3 | .inr 4 => 4 | .inr 7 => 5
          | .inl _ | .inr _ => 0
        left_inv := fun k ↦ by fin_cases k <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with a | a <;> fin_cases a <;> first | (simp [isSub] at hx; done) | rfl }
    let Q6 := reindex (quotBy (cone F) _ hp) e6
    refine isAcyclic_push_of_congr (p1LocUHom R withPin) (T₁ := reindex Q6 e6.symm)
      (fun x ↦ by simp [Q6, reindex]) (fun x ↦ by simp [Q6, reindex])
      (fun j i ↦ by simp [Q6, reindex]) (isAcyclic_push_reindex (p1LocUHom R withPin) e6.symm ?_)
    have hcol : ∀ j : Fin 6, Q6.δ j 3 = 0 := fun j ↦ by
      fin_cases j <;> first | rfl | exact neg_zero
    let E6 := elemRowZeroCol Q6 3 1 rfl hcol (toA (-(at_ R * aq0 R 2)))
      (c0_tq0 R 2).neg.spec.deg (c0_tq0 R 2).neg.closed
      (c0_tq0 R 2).neg.spec.left
    refine isAcyclic_push_of_elemRowZeroCol (p1LocUHom R withPin) Q6 3 1 (by decide) rfl hcol
      (toA (-(at_ R * aq0 R 2))) (c0_tq0 R 2).neg.spec.deg (c0_tq0 R 2).neg.closed
      (c0_tq0 R 2).neg.spec.left ?_
    have he6 : ∀ k : Fin 6, (e6 k).1 = match k.1 with
        | 0 => .inl 5 | 1 => .inl 6 | 2 => .inl 7 | 3 => .inr 3 | 4 => .inr 4 | _ => .inr 7 :=
      fun k ↦ by fin_cases k <;> rfl
    have hE6 : ∀ j i : Fin 6, p1A (E6.δ j i) =
        p1A ((cone F).δ (e6 j).1 (e6 i).1) +
          if j.1 = 3 then -(at_ R * aq0 R 2) * p1A ((cone F).δ (e6 1).1 (e6 i).1) else 0 :=
      fun j i ↦ by fin_cases j <;> fin_cases i <;> rfl
    let p6 : Fin 6 → Bool | 1 | 4 | 5 => true | _ => false
    have hp6 : ∀ j i, p6 i = true → ¬ p6 j = true → E6.δ j i = 0 := by
      intro j i hi hj
      fin_cases j <;> fin_cases i <;>
        first | (simp [p6] at hi; done) | (simp [p6] at hj; done) |
          (refine p1A_eq ?_;
           simp only [hE6, p1A_zero, p1A_cone_δ, he6, G0s, p1A_shift, sgn_negOnePow_neg1,
             Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
             Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte];
           try (dsimp only [F, mapFC1]; simp only [p1A_mkP1Map]);
           try (dsimp only [succG0Data, succC1Data]; simp only [p1A_mkP1Col]);
           try dsimp only;
           try simp only [Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
             Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
             neg_one_zsmul, zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero,
             mul_neg, neg_mul, neg_neg, smul_zero, add_neg_cancel, neg_add_cancel, mul_assoc];
           try rfl; try abel)
    refine isAcyclic_push_of_split (p1LocUHom R withPin) E6 (fun x ↦ p6 x = true) hp6 ?_ ?_
    · -- `subBy`: `L:6y (6,-2), R:b0 (4,-2) → R:r1q (7,-3)` = `shift (mkForkT (q1_0*xQ) yQ) (-2)`
      let eA : { x : Fin 6 // p6 x = true } ≃ Fin 3 :=
        { toFun := fun ⟨x, _⟩ ↦ match x.1 with | 4 => 0 | 1 => 1 | _ => 2
          invFun := fun k ↦ match k.1 with | 0 => ⟨4, rfl⟩ | 1 => ⟨1, rfl⟩ | _ => ⟨5, rfl⟩
          left_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl
          right_inv := fun k ↦ by fin_cases k <;> rfl }
      have heA : ∀ x : { x : Fin 6 // p6 x = true },
          eA x = match x.1.1 with | 4 => 0 | 1 => 1 | _ => 2 := fun _ ↦ rfl
      have hQ1 := isAcyclic_push_mkForkT (withPin := withPin) R (aq1 R 0 * xQ R) (yQ R)
        ((c0_aq1 R 0).mul (c0_xQ R)) (c0_yQ R) (push_test_acyclic R withPin 3)
      refine isAcyclic_push_of_congr (p1LocUHom R withPin)
        (T₁ := reindex (shift (mkForkT R (aq1 R 0 * xQ R) (yQ R)
          ((c0_aq1 R 0).mul (c0_xQ R)) (c0_yQ R)) (-2)) eA)
        (fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl)
        (fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl)
        (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
          fin_cases j <;> fin_cases i <;> first | (simp [p6] at hj; done) | (simp [p6] at hi; done) |
            (refine p1A_eq ?_;
             simp only [p1A_reindex_δ, p1A_shift, p1A_subBy_δ, hE6, p1A_cone_δ, heA, he6, G0s,
               sgn_negOnePow_neg1, sgn_negOnePow_neg2,
               Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
               Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte];
             try (dsimp only [F, mapFC1]; simp only [p1A_mkP1Map]);
             try (dsimp only [succG0Data, succC1Data, mkForkT]; simp only [p1A_mkP1Col]);
             try dsimp only;
             try simp only [Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
               Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
               one_zsmul, neg_one_zsmul, neg_zero, neg_neg, smul_zero,
               zero_mul, mul_zero, add_zero, zero_add, mul_assoc];
             try rfl; try abel))
        (isAcyclic_push_reindex (p1LocUHom R withPin) eA
          (isAcyclic_push_shift (p1LocUHom R withPin) (-2) hQ1))
    · -- `quotBy`: `R:a2 (4,-2), L:6x (6,-2) → L:7 (7,-3)` = `changeSign (shift (mkForkT (q0_2*yQ) xQ) (-2)) ![1, -1, 1]`
      let eB : { x : Fin 6 // ¬ p6 x = true } ≃ Fin 3 :=
        { toFun := fun ⟨x, _⟩ ↦ match x.1 with | 3 => 0 | 0 => 1 | _ => 2
          invFun := fun k ↦ match k.1 with
            | 0 => ⟨3, by simp [p6]⟩ | 1 => ⟨0, by simp [p6]⟩ | _ => ⟨2, by simp [p6]⟩
          left_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl
          right_inv := fun k ↦ by fin_cases k <;> rfl }
      have heB : ∀ x : { x : Fin 6 // ¬ p6 x = true },
          eB x = match x.1.1 with | 3 => 0 | 0 => 1 | _ => 2 := fun _ ↦ rfl
      let TB : Data (p1Alg R withPin) (Fin 3) :=
        mkForkT R (aq0 R 2 * yQ R) (xQ R) ((c0_aq0 R 2).mul (c0_yQ R)) (c0_xQ R)
      let εB : Fin 3 → ℤˣ := fun k ↦ if k.1 = 1 then -1 else 1
      have hQ0 : IsAcyclic (push (p1LocUHom R withPin) TB) :=
        isAcyclic_push_mkForkT (withPin := withPin) R (aq0 R 2 * yQ R) (xQ R)
          ((c0_aq0 R 2).mul (c0_yQ R)) (c0_xQ R) (push_test_acyclic R withPin 4)
      have hB2 : IsAcyclic (push (p1LocUHom R withPin) (shift TB (-2))) :=
        isAcyclic_push_shift (p1LocUHom R withPin) (-2) hQ0
      have hB3 : IsAcyclic (push (p1LocUHom R withPin) (changeSign (shift TB (-2)) εB)) :=
        isAcyclic_push_changeSign (p1LocUHom R withPin) εB hB2
      have hB4 : IsAcyclic (push (p1LocUHom R withPin) (reindex (changeSign (shift TB (-2)) εB) eB)) :=
        isAcyclic_push_reindex (p1LocUHom R withPin) eB hB3
      refine isAcyclic_push_of_congr (p1LocUHom R withPin)
        (T₁ := reindex (changeSign (shift TB (-2)) εB) eB)
        (fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl)
        (fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | (simp [p6] at hx; done) | rfl)
        (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
          fin_cases j <;> fin_cases i <;> first | (simp [p6] at hj; done) | (simp [p6] at hi; done) |
            (refine p1A_eq ?_;
             simp only [p1A_reindex_δ, p1A_changeSign_δ, p1A_shift, p1A_quotBy_δ, hE6, p1A_cone_δ,
               heB, he6, G0s, εB, sgn_negOnePow_neg1, sgn_negOnePow_neg2,
               Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
               Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte];
             try (dsimp only [F, mapFC1]; simp only [p1A_mkP1Map]);
             try (dsimp only [succG0Data, succC1Data, TB, mkForkT]; simp only [p1A_mkP1Col]);
             try dsimp only;
             try simp only [Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
               Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
               Units.val_one, Units.val_neg, Units.val_mul, mul_one, one_mul, neg_mul_neg,
               one_zsmul, neg_one_zsmul, neg_smul, smul_neg,
               mul_neg, neg_mul, neg_neg, neg_zero, smul_zero,
               add_zero, zero_add, sub_zero, zero_mul, mul_zero, mul_assoc];
             try rfl; try abel))
        hB4

end Part2

/-! ## Section 5: Induced Triangle-1 successor tests over `p1LocU` -/

section InducedTests

private lemma phi_mul_p1 {R : Type} [CommRing R] {withPin : Bool}
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (x y : pathAlgebra R (P1V withPin)) :
    φ.toAlgebraHom (x * y) = φ.toAlgebraHom x * φ.toAlgebraHom y :=
  φ.toAlgebraHom.map_mul x y

private lemma phi_sub_p1 {R : Type} [CommRing R] {withPin : Bool}
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (x y : pathAlgebra R (P1V withPin)) :
    φ.toAlgebraHom (x - y) = φ.toAlgebraHom x - φ.toAlgebraHom y :=
  φ.toAlgebraHom.map_sub x y

private lemma phi_neg_p1 {R : Type} [CommRing R] {withPin : Bool}
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (x : pathAlgebra R (P1V withPin)) :
    φ.toAlgebraHom (-x) = -φ.toAlgebraHom x :=
  φ.toAlgebraHom.map_neg x

private lemma phi_zero_p1 {R : Type} [CommRing R] {withPin : Bool}
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))) :
    φ.toAlgebraHom (0 : pathAlgebra R (P1V withPin)) = 0 :=
  φ.toAlgebraHom.map_zero

private lemma phi_zero_a {R : Type} [CommRing R] {withPin : Bool}
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))) :
    φ.toAlgebraHom (0 : (p1Alg R withPin).A) = 0 :=
  φ.toAlgebraHom.map_zero

private lemma val_zero_p1 {R : Type} [CommRing R] {withPin : Bool} (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) (0 : (TwistEnd.dga (p1SuccDataU R withPin)).A) j i = 0 := rfl

private lemma val_zero_p1' {R : Type} [CommRing R] {withPin : Bool} (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) 0 j i = 0 := rfl

private lemma sVal_zero_p1 {R : Type} [CommRing R] {withPin : Bool} (j i : SuccIdx) :
    sVal (withPin := withPin) R 0 j i = 0 := rfl

private lemma val_neg_p1 {R : Type} [CommRing R] {withPin : Bool}
    (x : (TwistEnd.dga (p1SuccDataU R withPin)).A) (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) (-x) j i = -TwistEnd.val (p1SuccDataU R withPin) x j i := rfl

private lemma val_twistEndMapAlg_eq {R : Type} [CommRing R] {withPin : Bool}
    (M : SMat (withPin := withPin) R) (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin)
      (twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) M) j i =
      p1U R (sVal R M j i) := rfl

private def phiP1 {R : Type} [CommRing R] {withPin : Bool}
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (x : pathAlgebra R (P1V withPin)) : (TwistEnd.dga (p1SuccDataU R withPin)).A :=
  φ.toAlgebraHom x

private lemma phiP1_zero {R : Type} [CommRing R] {withPin : Bool}
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))) :
    phiP1 φ 0 = 0 :=
  φ.toAlgebraHom.map_zero

private lemma phiP1_neg {R : Type} [CommRing R] {withPin : Bool}
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (x : pathAlgebra R (P1V withPin)) :
    phiP1 φ (-x) = -phiP1 φ x :=
  φ.toAlgebraHom.map_neg x

private lemma val_phiP1_zero {R : Type} [CommRing R] {withPin : Bool}
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))) (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) (phiP1 φ 0) j i = 0 := by
  rw [phiP1_zero]; rfl

private lemma induceTestSub_delta_p1 {R : Type} [CommRing R] {withPin : Bool}
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (hv : @DiagVertexMap R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1LocU R withPin)
      SuccIdx _ _ (p1SuccDataU R withPin) SuccIdx.vert φ)
    (t : @DrinfeldTest R _ 8 (p1DiagQuiver withPin) (p1QD R withPin))
    (p q : { p : Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) t) × SuccIdx //
      p.2.vert = @DrinfeldTest.v R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) t p.1 }) :
    (@induceTestSub R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1LocU R withPin)
      SuccIdx _ _ (p1SuccDataU R withPin) SuccIdx.vert φ hv t).δ p q =
    (if p.1.1 = q.1.1 then
      ((@DrinfeldTest.deg R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) t p.1.1).negOnePow : ℤ) •
        p1U R (p1A ((p1SuccData R withPin).δ p.1.2 q.1.2))
     else 0) +
      TwistEnd.val (p1SuccDataU R withPin)
        (phiP1 φ (p1A (@DrinfeldTest.δ R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) t p.1.1 q.1.1)))
        p.1.2 q.1.2 := rfl

private lemma val_twistEndMapAlg_uP1 {R : Type} [CommRing R] {withPin : Bool}
    (M : SMat (withPin := withPin) R) (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin)
      (twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) M) j i =
      uP1 (sVal R M j i) := rfl

private lemma val_neg_twistEnd {R : Type} [CommRing R] {withPin : Bool}
    (M : SMat (withPin := withPin) R) (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin)
      (-(twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) M)) j i =
      -uP1 (sVal R M j i) := rfl

private lemma val_twistEndMapAlg_mul {R : Type} [CommRing R] {withPin : Bool}
    (X Y : SMat (withPin := withPin) R) (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin)
      (twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) X *
        twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) Y) j i =
      p1U R (sVal R (X * Y) j i) :=
  congrArg (fun z ↦ TwistEnd.val (p1SuccDataU R withPin) z j i)
    ((twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin)).map_mul X Y).symm

set_option maxHeartbeats 800000 in
/-- Acyclicity of the induced successor complex for `p1TestsU 5` (`p1TestTri1_0`). -/
theorem induceTestSub_tri1_0_acyclic (R : Type) [CommRing R] (withPin : Bool)
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (hv : @DiagVertexMap R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1LocU R withPin)
      SuccIdx _ _ (p1SuccDataU R withPin) SuccIdx.vert φ)
    (hxR : φ.toAlgebraHom (xR R) = twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) (succXR R))
    (hh1 : φ.toAlgebraHom (ah1 R) = twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) (succH1 R))
    (hc : ∀ k : Fin 4, φ.toAlgebraHom (ac R k) = twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) (succC R k))
    (hr1 : ∀ k : Fin 3, φ.toAlgebraHom (ar1 R k) = 0) :
    IsAcyclic (@induceTestSub R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1LocU R withPin)
      SuccIdx _ _ (p1SuccDataU R withPin) SuccIdx.vert φ hv (p1TestsU R withPin 5)) := by
  let S := @induceTestSub R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1LocU R withPin)
    SuccIdx _ _ (p1SuccDataU R withPin) SuccIdx.vert φ hv (p1TestsU R withPin 5)
  have hxc : ∀ (k : Fin 3) (j i : SuccIdx),
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (xR R * ac R k.castSucc)) j i =
        p1U R (if j = .r0c k ∧ i = .e then eP1 R 4 else 0) := fun k j i ↦ by
    refine (congrArg (fun z ↦ TwistEnd.val (p1SuccDataU R withPin) z j i)
      (phi_mul_p1 φ (xR R) (ac R k.castSucc))).trans ?_
    rw [hxR, hc k.castSucc]
    exact (val_twistEndMapAlg_mul (succXR R) (succC R k.castSucc) j i).trans (by
      rw [succXR_mul_succC_castSucc, val_sSingle_spec R (hs_eP1 R 4)])
  have hh1_val : ∀ j i : SuccIdx,
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (ah1 R)) j i =
        p1U R (sVal R (succH1 R) j i) := fun j i ↦ by rw [hh1]; rfl
  let isDrop : Fin 5 × SuccIdx → Bool
    | (1, .r0c _) => true
    | (2, .e) | (3, .e) | (4, .e) => true
    | _ => false
  let ι := { p : Fin 5 × SuccIdx // p.2.vert =
    @DrinfeldTest.v R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin 5) p.1 }
  have hmem_inv : ∀ x : ι,
      x.1 = (0, .p1) ∨ x.1 = (1, .r0a 0) ∨ x.1 = (1, .r0a 1) ∨ x.1 = (1, .r0b 0) ∨
      x.1 = (1, .r0b 1) ∨ x.1 = (1, .r0c 0) ∨ x.1 = (1, .r0c 1) ∨ x.1 = (1, .r0c 2) ∨
      x.1 = (1, .r0q) ∨ x.1 = (2, .e) ∨ x.1 = (3, .e) ∨ x.1 = (4, .e) := by
    rintro ⟨⟨a, s⟩, h⟩
    have hv5 : ∀ a : Fin 5, (@DrinfeldTest.v R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
        (p1TestsU R withPin 5) a).1 = match a.1 with | 0 => 1 | 1 => 2 | _ => 4 :=
      fun a ↦ by fin_cases a <;> rfl
    have h' : s.vert.1 = match a.1 with | 0 => 1 | 1 => 2 | _ => 4 := (congrArg Fin.val h).trans (hv5 a)
    fin_cases a <;> cases s with
      | r0a k | r0b k => fin_cases k <;> first | exact absurd h' (by decide) | simp
      | r0c k => fin_cases k <;> first | exact absurd h' (by decide) | simp
      | r1a _ | r1b _ | r1c _ => simp only [SuccIdx.vert] at h'; omega
      | _ => first | exact absurd h' (by decide) | simp
  have hxc0 : ∀ j i : SuccIdx,
      TwistEnd.val (p1SuccDataU R withPin) (phiP1 φ (xR R * ac R 0)) j i =
        uP1 (if j = .r0c 0 ∧ i = .e then eP1 R 4 else 0) := hxc 0
  have hxc1 : ∀ j i : SuccIdx,
      TwistEnd.val (p1SuccDataU R withPin) (phiP1 φ (xR R * ac R 1)) j i =
        uP1 (if j = .r0c 1 ∧ i = .e then eP1 R 4 else 0) := hxc 1
  have hxc2 : ∀ j i : SuccIdx,
      TwistEnd.val (p1SuccDataU R withPin) (phiP1 φ (xR R * ac R 2)) j i =
        uP1 (if j = .r0c 2 ∧ i = .e then eP1 R 4 else 0) := hxc 2
  have hh1_val' : ∀ j i : SuccIdx,
      TwistEnd.val (p1SuccDataU R withPin) (phiP1 φ (ah1 R)) j i =
        uP1 (sVal R (succH1 R) j i) := hh1_val
  have hr1' : ∀ k : Fin 3, phiP1 φ (ar1 R k) = 0 := hr1
  have hδ : ∀ p q : ι, S.δ p q =
      (if p.1.1 = q.1.1 then
        ((match p.1.1.1 with | 0 => (1 : ℤ) | 1 => 0 | _ => -1).negOnePow : ℤ) •
          uP1 (p1SuccDelta R withPin p.1.2 q.1.2)
       else 0) +
      TwistEnd.val (p1SuccDataU R withPin) (phiP1 φ (match p.1.1.1, q.1.1.1 with
        | 0, 1 => ah1 R | 1, 2 => xR R * ac R 0 | 1, 3 => xR R * ac R 1 | 1, 4 => xR R * ac R 2
        | 0, 2 => ar1 R 0 | 0, 3 => ar1 R 1 | 0, 4 => ar1 R 2 | _, _ => 0)) p.1.2 q.1.2 := by
    rintro ⟨⟨a, u⟩, _⟩ ⟨⟨b, v⟩, _⟩; fin_cases a <;> fin_cases b <;> rfl
  have hf5 : ∀ p : ι, S.f p = uP1 (eP1 R p.1.2.base) := fun _ ↦ rfl
  have hp : ∀ j i : ι, isDrop i.1 = true → ¬ isDrop j.1 = true → S.δ j i = 0 := by
    intro j i hi hj
    rcases hmem_inv j with hj' | hj' | hj' | hj' | hj' | hj' | hj' | hj' | hj' | hj' | hj' | hj' <;>
      rcases hmem_inv i with hi' | hi' | hi' | hi' | hi' | hi' | hi' | hi' | hi' | hi' | hi' | hi' <;>
      rcases j with ⟨j1, j2⟩ <;> rcases i with ⟨i1, i2⟩ <;> dsimp only at hj' hi' hi hj <;>
      subst hj' hi' <;>
      first | (simp [isDrop] at hi; done) | (simp [isDrop] at hj; done) |
        (refine (hδ ⟨_, j2⟩ ⟨_, i2⟩).trans ?_;
         dsimp only;
         simp only [Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
           Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
           p1SuccDelta, hxc0, hxc1, hxc2, hh1_val', succH1, val_sSingle, sVal_add, hr1',
           val_phiP1_zero, phiP1_zero, uP1_zero, val_zero_p1, val_zero_p1', sVal_zero_p1,
           SuccIdx.r0c.injEq, SuccIdx.r0a.injEq, SuccIdx.r0b.injEq,
           reduceCtorEq, and_false, false_and, and_self, ite_self,
           smul_zero, neg_zero, add_zero, zero_add, mul_zero, zero_mul,
           Fin.sum_univ_two, Fin.sum_univ_three])
  refine isAcyclic_of_split S (fun x ↦ isDrop x.1 = true) hp ?_ ?_
  · let eS : Fin 3 ⊕ Fin 3 ≃ { x : ι // isDrop x.1 = true } :=
      { toFun := fun x ↦ match x with
          | .inl a => match a.1 with
            | 0 => ⟨⟨(1, .r0c 0), rfl⟩, rfl⟩ | 1 => ⟨⟨(1, .r0c 1), rfl⟩, rfl⟩
            | _ => ⟨⟨(1, .r0c 2), rfl⟩, rfl⟩
          | .inr a => match a.1 with
            | 0 => ⟨⟨(2, .e), rfl⟩, rfl⟩ | 1 => ⟨⟨(3, .e), rfl⟩, rfl⟩
            | _ => ⟨⟨(4, .e), rfl⟩, rfl⟩
        invFun := fun ⟨x, _⟩ ↦ match x.1.1.1, x.1.2 with
          | 1, .r0c k => .inl k | 2, .e => .inr 0 | 3, .e => .inr 1 | 4, .e => .inr 2
          | _, _ => .inl 0
        left_inv := fun x ↦ by rcases x with a | a <;> fin_cases a <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          rcases hmem_inv x with h | h | h | h | h | h | h | h | h | h | h | h <;>
            rcases x with ⟨x1, x2⟩ <;> dsimp only at h hx <;> subst h <;>
            first | (simp [isDrop] at hx; done) | rfl }
    have heS : ∀ x : Fin 3 ⊕ Fin 3, (eS x).1.1 = match x with
        | .inl a => (1, .r0c a)
        | .inr a => match a.1 with | 0 => (2, .e) | 1 => (3, .e) | _ => (4, .e) :=
      fun x ↦ by rcases x with a | a <;> fin_cases a <;> rfl
    refine isAcyclic_reindex_symm _ eS (isAcyclic_pairMatch (reindex (subBy S _ hp) eS) (fun _ ↦ 1)
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a b ↦ by
        dsimp only [reindex, subBy]
        refine (hδ (eS (.inr a)).1 (eS (.inl b)).1).trans ?_
        simp only [heS]
        fin_cases a <;> fin_cases b <;>
          (dsimp only;
           simp only [Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
             Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
             p1SuccDelta, uP1_zero, smul_zero, val_phiP1_zero, add_zero, zero_add]))
      (fun a b ↦ by
        dsimp only [reindex, subBy]
        refine (hδ (eS (.inl a)).1 (eS (.inr b)).1).trans ?_
        change _ = if a = b then ((1 : ℤˣ) : ℤ) • uP1 (eP1 R (eS (.inl a)).1.1.2.base) else 0
        simp only [heS]
        fin_cases a <;> fin_cases b <;>
          (dsimp only;
           simp only [Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
             Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
             zero_add, add_zero, smul_zero, Units.val_one, one_zsmul,
             val_phiP1_zero, uP1_zero, hxc0, hxc1, hxc2, SuccIdx.base,
             SuccIdx.r0c.injEq, reduceCtorEq, and_false, false_and, and_self];
           try rfl)))
  · let eQ : { x : ι // ¬ isDrop x.1 = true } ≃ Fin 6 :=
      { toFun := fun ⟨x, _⟩ ↦ match x.1.1.1, x.1.2 with
          | 0, .p1 => 0 | 1, .r0a k => if k.1 = 0 then 1 else 2
          | 1, .r0b k => if k.1 = 0 then 3 else 4 | 1, .r0q => 5
          | _, _ => 0
        invFun := fun k ↦ match k.1 with
          | 0 => ⟨⟨(0, .p1), rfl⟩, by simp [isDrop]⟩
          | 1 => ⟨⟨(1, .r0a 0), rfl⟩, by simp [isDrop]⟩
          | 2 => ⟨⟨(1, .r0a 1), rfl⟩, by simp [isDrop]⟩
          | 3 => ⟨⟨(1, .r0b 0), rfl⟩, by simp [isDrop]⟩
          | 4 => ⟨⟨(1, .r0b 1), rfl⟩, by simp [isDrop]⟩
          | _ => ⟨⟨(1, .r0q), rfl⟩, by simp [isDrop]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases hmem_inv x with h | h | h | h | h | h | h | h | h | h | h | h <;>
            rcases x with ⟨x1, x2⟩ <;> dsimp only at h hx <;> subst h <;>
            first | (simp [isDrop] at hx; done) | rfl
        right_inv := fun k ↦ by fin_cases k <;> rfl }
    have heQ : ∀ x : { x : ι // ¬ isDrop x.1 = true }, eQ x = match x.1.1.1.1, x.1.1.2 with
        | 0, .p1 => 0 | 1, .r0a k => if k.1 = 0 then 1 else 2
        | 1, .r0b k => if k.1 = 0 then 3 else 4 | 1, .r0q => 5 | _, _ => 0 := fun _ ↦ rfl
    refine isAcyclic_of_congr (T₁ := reindex (push (p1LocUHom R withPin) (succC0Data R withPin)) eQ)
      (fun ⟨x, hx⟩ ↦ by
        rcases hmem_inv x with h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases x with ⟨x1, x2⟩ <;> dsimp only at h hx <;> subst h <;>
          first | (simp [isDrop] at hx; done) | rfl)
      (fun ⟨x, hx⟩ ↦ by
        rcases hmem_inv x with h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases x with ⟨x1, x2⟩ <;> dsimp only at h hx <;> subst h <;>
          first | (simp [isDrop] at hx; done) | rfl)
      (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
        rcases hmem_inv j with hj' | hj' | hj' | hj' | hj' | hj' | hj' | hj' | hj' | hj' | hj' | hj' <;>
          rcases hmem_inv i with hi' | hi' | hi' | hi' | hi' | hi' | hi' | hi' | hi' | hi' | hi' | hi' <;>
          rcases j with ⟨j1, j2⟩ <;> rcases i with ⟨i1, i2⟩ <;> dsimp only at hj' hi' hi hj <;>
          subst hj' hi' <;>
          first | (simp [isDrop] at hi; done) | (simp [isDrop] at hj; done) |
            (dsimp only [reindex, quotBy]; simp only [push_δ_uP1, heQ];
             refine Eq.trans ?_ (hδ ⟨_, j2⟩ ⟨_, i2⟩).symm;
             dsimp only;
             simp [succC0Data, mkP1Col, p1SuccDelta, p1A, hh1_val', succH1, val_sSingle_spec,
               val_phiP1_zero, phiP1_zero, uP1_zero, uP1_neg, val_zero_p1, val_zero_p1', sVal_zero_p1,
               smul_zero, one_zsmul, neg_one_zsmul, neg_zero, add_zero, zero_add,
               sgn_negOnePow_0, sgn_negOnePow_1, sgn_negOnePow_neg1, sgn_negOnePow_neg2,
               (c0_xP R).mul (c0_pa0 R) |>.spec, (c0_xP R).mul (c0_pa1 R) |>.spec,
               (c0_yP R).mul (c0_pb0 R) |>.spec, (c0_yP R).mul (c0_pb1 R) |>.spec,
               hs_succH1_r0q R, sVal_add, val_sSingle,
               eP1_mul_left R ((c0_xP R).mul (c0_pa0 R)).spec 0,
               mul_eP1_right R ((c0_xP R).mul (c0_pa0 R)).spec 4,
               eP1_mul_left R ((c0_xP R).mul (c0_pa1 R)).spec 0,
               mul_eP1_right R ((c0_xP R).mul (c0_pa1 R)).spec 4,
               eP1_mul_left R ((c0_yP R).mul (c0_pb0 R)).spec 0,
               mul_eP1_right R ((c0_yP R).mul (c0_pb0 R)).spec 4,
               eP1_mul_left R ((c0_yP R).mul (c0_pb1 R)).spec 0,
               mul_eP1_right R ((c0_yP R).mul (c0_pb1 R)).spec 4,
               eP1_mul_left R (hs_succH1_r0q R) 0,
               mul_eP1_right R (hs_succH1_r0q R) 6]))
      (isAcyclic_reindex eQ (succC0_acyclic R withPin))

set_option maxHeartbeats 4000000 in
/-- Acyclicity of the induced successor complex for `p1TestsU 6` (`p1TestTri1_1`). -/
theorem induceTestSub_tri1_1_acyclic (R : Type) [CommRing R] (withPin : Bool)
    (φ : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)))
    (hv : @DiagVertexMap R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1LocU R withPin)
      SuccIdx _ _ (p1SuccDataU R withPin) SuccIdx.vert φ)
    (hxP : φ.toAlgebraHom (xP R) = twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) (succXP R))
    (hyP : φ.toAlgebraHom (yP R) = twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) (succYP R))
    (hxR : φ.toAlgebraHom (xR R) = twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) (succXR R))
    (hyR : φ.toAlgebraHom (yR R) = twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) (succYR R))
    (hh1 : φ.toAlgebraHom (ah1 R) = twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) (succH1 R))
    (hh0 : φ.toAlgebraHom (ah0 R) = twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) (succH0 R))
    (hc : ∀ k : Fin 4, φ.toAlgebraHom (ac R k) = twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) (succC R k))
    (hcR : ∀ k : Fin 5, φ.toAlgebraHom (acR R k) = 0)
    (hr1 : ∀ k : Fin 3, φ.toAlgebraHom (ar1 R k) = 0)
    (hr1S : ∀ k : Fin 4, φ.toAlgebraHom (pA R (.rel1S k) rfl) = 0) :
    IsAcyclic (@induceTestSub R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1LocU R withPin)
      SuccIdx _ _ (p1SuccDataU R withPin) SuccIdx.vert φ hv (p1TestsU R withPin 6)) := by
  let S := @induceTestSub R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1LocU R withPin)
    SuccIdx _ _ (p1SuccDataU R withPin) SuccIdx.vert φ hv (p1TestsU R withPin 6)
  have hα : ∀ k : Fin 4, φ.toAlgebraHom (tri1Alpha R k) = 0 := fun k ↦ by
    fin_cases k
    · exact hr1 0
    · exact hr1 1
    · exact hr1 2
    · exact (phi_mul_p1 φ (ah1 R) (acR R 4)).trans (by rw [hcR 4, mul_zero])
  have hβ : ∀ k : Fin 4, φ.toAlgebraHom (tri1Beta R k) = 0 := fun k ↦ by
    fin_cases k
    · exact (phi_mul_p1 φ (ah1 R) (acR R 0)).trans (by rw [hcR 0, mul_zero])
    · exact (phi_sub_p1 φ _ _).trans (by
        rw [hr1 0, (phi_mul_p1 φ (ah1 R) (acR R 1)).trans (by rw [hcR 1, mul_zero]), sub_self])
    · exact (phi_sub_p1 φ _ _).trans (by
        rw [hr1 1, (phi_mul_p1 φ (ah1 R) (acR R 2)).trans (by rw [hcR 2, mul_zero]), sub_self])
    · exact (phi_sub_p1 φ _ _).trans (by
        rw [hr1 2, (phi_mul_p1 φ (ah1 R) (acR R 3)).trans (by rw [hcR 3, mul_zero]), sub_self])
  have hγ : ∀ k : Fin 4, φ.toAlgebraHom (tri1Gamma R k) = 0 := fun k ↦ by
    fin_cases k
    · exact (phi_neg_p1 φ (pA R (.rel1S 0) rfl)).trans (by rw [hr1S 0, neg_zero])
    · exact hr1S 1
    · exact hr1S 2
    · exact hr1S 3
  have hh1x_r1c : ∀ k : Fin 4,
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (ah1 R * xR R)) .p1 (.r1c k) = 0 := fun k ↦ by
    refine (congrArg (fun z ↦ TwistEnd.val (p1SuccDataU R withPin) z .p1 (.r1c k))
      (phi_mul_p1 φ (ah1 R) (xR R))).trans ?_
    rw [hh1, hxR]
    refine (val_twistEndMapAlg_mul (succH1 R) (succXR R) .p1 (.r1c k)).trans ?_
    suffices h : sVal R (succH1 (withPin := withPin) R * succXR R) .p1 (.r1c k) = 0 by rw [h, p1U_zero]
    unfold succH1 succXR
    fin_cases k <;>
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, mul_add, sSingle_mul, reduceCtorEq,
        ↓reduceIte, add_zero, zero_add, sVal_add, val_sSingle,
        SuccIdx.r0a.injEq, SuccIdx.r0b.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one,
        Fin.val_mk, Nat.reduceEqDiff, and_false, ite_self, sVal_zero_p1]
  have hh1y_r1c : ∀ k : Fin 4,
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (ah1 R * yR R)) .p1 (.r1c k) = 0 := fun k ↦ by
    refine (congrArg (fun z ↦ TwistEnd.val (p1SuccDataU R withPin) z .p1 (.r1c k))
      (phi_mul_p1 φ (ah1 R) (yR R))).trans ?_
    rw [hh1, hyR]
    refine (val_twistEndMapAlg_mul (succH1 R) (succYR R) .p1 (.r1c k)).trans ?_
    suffices h : sVal R (succH1 (withPin := withPin) R * succYR R) .p1 (.r1c k) = 0 by rw [h, p1U_zero]
    unfold succH1 succYR
    fin_cases k <;>
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, mul_add, sSingle_mul, reduceCtorEq,
        ↓reduceIte, add_zero, zero_add, sVal_add, val_sSingle,
        SuccIdx.r0a.injEq, SuccIdx.r0b.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one,
        Fin.val_mk, Nat.reduceEqDiff, and_false, ite_self, sVal_zero_p1]
  have hα' : ∀ k : Fin 4, phiP1 φ (tri1Alpha R k) = 0 := hα
  have hβ' : ∀ k : Fin 4, phiP1 φ (tri1Beta R k) = 0 := hβ
  have hγ' : ∀ k : Fin 4, phiP1 φ (tri1Gamma R k) = 0 := hγ
  have hxP' : phiP1 φ (xP R) = twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) (succXP R) := hxP
  have hnxP_val : ∀ j i : SuccIdx,
      TwistEnd.val (p1SuccDataU R withPin) (phiP1 φ (-(xP R))) j i =
        -uP1 (sVal R (succXP R) j i) := fun j i ↦ by rw [phiP1_neg, hxP']; rfl
  have hyP' : phiP1 φ (yP R) = twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) (succYP R) := hyP
  have hh0' : phiP1 φ (ah0 R) = twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) (succH0 R) := hh0
  have hc' : ∀ k : Fin 4, phiP1 φ (ac R k) = twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin) (succC R k) := hc
  have hyP_val : ∀ j i : SuccIdx,
      TwistEnd.val (p1SuccDataU R withPin) (phiP1 φ (yP R)) j i =
        uP1 (sVal R (succYP R) j i) := fun j i ↦ by rw [hyP']; rfl
  have hh0_val : ∀ j i : SuccIdx,
      TwistEnd.val (p1SuccDataU R withPin) (phiP1 φ (ah0 R)) j i =
        uP1 (sVal R (succH0 R) j i) := fun j i ↦ by rw [hh0']; rfl
  have hc_val : ∀ (k : Fin 4) (j i : SuccIdx),
      TwistEnd.val (p1SuccDataU R withPin) (phiP1 φ (ac R k)) j i =
        uP1 (sVal R (succC R k) j i) := fun k j i ↦ by rw [hc' k]; rfl
  have hh1x_r1c' : ∀ k : Fin 4,
      TwistEnd.val (p1SuccDataU R withPin) (phiP1 φ (ah1 R * xR R)) .p1 (.r1c k) = 0 := hh1x_r1c
  have hh1y_r1c' : ∀ k : Fin 4,
      TwistEnd.val (p1SuccDataU R withPin) (phiP1 φ (ah1 R * yR R)) .p1 (.r1c k) = 0 := hh1y_r1c
  let isKeep : Fin 8 × SuccIdx → Bool
    | (0, .p0r) | (3, .r1a _) | (3, .r1b _) | (3, .r1q) => true
    | _ => false
  let ι := { p : Fin 8 × SuccIdx // p.2.vert =
    @DrinfeldTest.v R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin 6) p.1 }
  have hδ : ∀ p q : ι, S.δ p q =
      (if p.1.1 = q.1.1 then
        ((match p.1.1.1 with | 0 => (1 : ℤ) | 1 | 2 => 0 | 3 => -1 | _ => -2).negOnePow : ℤ) •
          uP1 (p1SuccDelta R withPin p.1.2 q.1.2)
       else 0) +
      TwistEnd.val (p1SuccDataU R withPin) (phiP1 φ (match p.1.1.1, q.1.1.1 with
        | 0, 1 => yP R | 0, 2 => -(xP R) | 0, 3 => ah0 R
        | 1, 3 => ah1 R * xR R | 2, 3 => ah1 R * yR R
        | 3, 4 => ac R 0 | 3, 5 => ac R 1 | 3, 6 => ac R 2 | 3, 7 => ac R 3
        | 1, 4 => -(tri1Alpha R 0) | 1, 5 => -(tri1Alpha R 1)
        | 1, 6 => -(tri1Alpha R 2) | 1, 7 => -(tri1Alpha R 3)
        | 2, 4 => -(tri1Beta R 0) | 2, 5 => -(tri1Beta R 1)
        | 2, 6 => -(tri1Beta R 2) | 2, 7 => -(tri1Beta R 3)
        | 0, 4 => tri1Gamma R 0 | 0, 5 => tri1Gamma R 1
        | 0, 6 => tri1Gamma R 2 | 0, 7 => tri1Gamma R 3
        | _, _ => 0)) p.1.2 q.1.2 := by
    rintro ⟨⟨a, u⟩, _⟩ ⟨⟨b, v⟩, _⟩; fin_cases a <;> fin_cases b <;> rfl
  have hf6 : ∀ p : ι, S.f p = uP1 (eP1 R p.1.2.base) := fun _ ↦ rfl
  have hp : ∀ j i : ι, (!isKeep i.1) = true → ¬ (!isKeep j.1) = true → S.δ j i = 0 := by
    rintro ⟨⟨a, u⟩, hu⟩ ⟨⟨b, v⟩, hv'⟩ hi hj
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hi hj
    refine (hδ ⟨(a, u), hu⟩ ⟨(b, v), hv'⟩).trans ?_
    have hu_cases : (a = 0 ∧ u = .p0r) ∨ (a = 3 ∧ ∃ k, u = .r1a k) ∨
        (a = 3 ∧ ∃ k, u = .r1b k) ∨ (a = 3 ∧ u = .r1q) := by
      unfold isKeep at hj; split at hj <;> simp_all
    have hv6 : ∀ c : Fin 8, (@DrinfeldTest.v R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
        (p1TestsU R withPin 6) c).1 = match c.1 with | 0 => 0 | 1 | 2 => 1 | 3 => 3 | _ => 4 :=
      fun c ↦ by fin_cases c <;> rfl
    have hv'n : v.vert.1 = match b.1 with | 0 => 0 | 1 | 2 => 1 | 3 => 3 | _ => 4 :=
      (congrArg Fin.val hv').trans (hv6 b)
    rcases hu_cases with ⟨rfl, rfl⟩ | ⟨rfl, k, rfl⟩ | ⟨rfl, k, rfl⟩ | ⟨rfl, rfl⟩
    · fin_cases b <;> cases v <;>
        (simp only [SuccIdx.vert] at hv'n;
         first | exact absurd hv'n (by omega) | (simp [isKeep] at hi; done) |
           (dsimp only;
            simp [p1SuccDelta, hyP_val, hnxP_val, hh0_val, hγ', succYP, succXP, succH0,
              sVal_add, val_sSingle,
              val_phiP1_zero, phiP1_zero, uP1_zero, uP1_neg,
              val_zero_p1, val_zero_p1', sVal_zero_p1, smul_zero, neg_zero, add_zero, zero_add, mul_zero, zero_mul]))
    · fin_cases b <;> cases v <;>
        (simp only [SuccIdx.vert] at hv'n;
         first | exact absurd hv'n (by omega) | (simp [isKeep] at hi; done) |
           (dsimp only;
            simp [p1SuccDelta, hc_val, succC, val_sSingle,
              val_phiP1_zero, phiP1_zero, uP1_zero, val_zero_p1, val_zero_p1', sVal_zero_p1,
              smul_zero, neg_zero, add_zero, zero_add, mul_zero, zero_mul]))
    · fin_cases b <;> cases v <;>
        (simp only [SuccIdx.vert] at hv'n;
         first | exact absurd hv'n (by omega) | (simp [isKeep] at hi; done) |
           (dsimp only;
            simp [p1SuccDelta, hc_val, succC, val_sSingle,
              val_phiP1_zero, phiP1_zero, uP1_zero, val_zero_p1, val_zero_p1', sVal_zero_p1,
              smul_zero, neg_zero, add_zero, zero_add, mul_zero, zero_mul]))
    · fin_cases b <;> cases v <;>
        (simp only [SuccIdx.vert] at hv'n;
         first | exact absurd hv'n (by omega) | (simp [isKeep] at hi; done) |
           (dsimp only;
            simp [p1SuccDelta, hc_val, succC, val_sSingle,
              val_phiP1_zero, phiP1_zero, uP1_zero, val_zero_p1, val_zero_p1', sVal_zero_p1,
              smul_zero, neg_zero, add_zero, zero_add, mul_zero, zero_mul]))
  refine isAcyclic_of_split S (fun x ↦ (!isKeep x.1) = true) hp ?_ ?_
  · let eS : Fin 6 ⊕ Fin 6 ≃ { x : ι // (!isKeep x.1) = true } :=
      { toFun := fun x ↦ match x with
          | .inl a => match a.1 with
            | 0 => ⟨⟨(0, .p0y), rfl⟩, rfl⟩ | 1 => ⟨⟨(0, .p0x), rfl⟩, rfl⟩
            | 2 => ⟨⟨(3, .r1c 0), rfl⟩, rfl⟩ | 3 => ⟨⟨(3, .r1c 1), rfl⟩, rfl⟩
            | 4 => ⟨⟨(3, .r1c 2), rfl⟩, rfl⟩ | _ => ⟨⟨(3, .r1c 3), rfl⟩, rfl⟩
          | .inr a => match a.1 with
            | 0 => ⟨⟨(1, .p1), rfl⟩, rfl⟩ | 1 => ⟨⟨(2, .p1), rfl⟩, rfl⟩
            | 2 => ⟨⟨(4, .e), rfl⟩, rfl⟩ | 3 => ⟨⟨(5, .e), rfl⟩, rfl⟩
            | 4 => ⟨⟨(6, .e), rfl⟩, rfl⟩ | _ => ⟨⟨(7, .e), rfl⟩, rfl⟩
        invFun := fun ⟨⟨⟨a, u⟩, _⟩, _⟩ ↦ match a.1, u with
          | 0, .p0y => .inl 0 | 0, .p0x => .inl 1
          | 3, .r1c k => match k.1 with | 0 => .inl 2 | 1 => .inl 3 | 2 => .inl 4 | _ => .inl 5
          | 1, .p1 => .inr 0 | 2, .p1 => .inr 1
          | 4, .e => .inr 2 | 5, .e => .inr 3 | 6, .e => .inr 4 | 7, .e => .inr 5
          | _, _ => .inl 0
        left_inv := fun x ↦ by rcases x with a | a <;> fin_cases a <;> rfl
        right_inv := fun ⟨⟨⟨a, u⟩, hu⟩, hx⟩ ↦ by
          have hv6 : ∀ b : Fin 8, (@DrinfeldTest.v R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
              (p1TestsU R withPin 6) b).1 = match b.1 with | 0 => 0 | 1 | 2 => 1 | 3 => 3 | _ => 4 :=
            fun b ↦ by fin_cases b <;> rfl
          have h' : u.vert.1 = match a.1 with | 0 => 0 | 1 | 2 => 1 | 3 => 3 | _ => 4 :=
            (congrArg Fin.val hu).trans (hv6 a)
          fin_cases a <;> cases u with
            | r1c k =>
              fin_cases k <;>
                first | (simp only [SuccIdx.vert] at h'; omega) | (simp [isKeep] at hx; done) | rfl
            | _ =>
              first | (simp only [SuccIdx.vert] at h'; omega) | (simp [isKeep] at hx; done) | rfl }
    have heS : ∀ x : Fin 6 ⊕ Fin 6, (eS x).1.1 = match x with
        | .inl a => match a.1 with
          | 0 => (0, .p0y) | 1 => (0, .p0x) | 2 => (3, .r1c 0) | 3 => (3, .r1c 1)
          | 4 => (3, .r1c 2) | _ => (3, .r1c 3)
        | .inr a => match a.1 with
          | 0 => (1, .p1) | 1 => (2, .p1) | 2 => (4, .e) | 3 => (5, .e)
          | 4 => (6, .e) | _ => (7, .e) :=
      fun x ↦ by rcases x with a | a <;> fin_cases a <;> rfl
    refine isAcyclic_reindex_symm _ eS (isAcyclic_pairMatch (reindex (subBy S _ hp) eS)
      (fun a ↦ if a.1 = 1 then (-1 : ℤˣ) else 1)
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a b ↦ by
        dsimp only [reindex, subBy]
        refine (hδ (eS (.inr a)).1 (eS (.inl b)).1).trans ?_
        simp only [heS]
        fin_cases a <;> fin_cases b <;>
          (dsimp only;
           simp only [Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
             Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
             p1SuccDelta, zero_add, add_zero, smul_zero, neg_zero, uP1_zero,
             val_phiP1_zero, phiP1_zero, phiP1_neg, val_neg_p1, val_zero_p1, val_zero_p1',
             hα', hβ', hh1x_r1c', hh1y_r1c', reduceCtorEq, and_false, false_and, and_self];
           try rfl))
      (fun a b ↦ by
        dsimp only [reindex, subBy]
        refine (hδ (eS (.inl a)).1 (eS (.inr b)).1).trans (Eq.trans ?_
          (congrArg (fun z ↦ if a = b then Units.val (if a.1 = 1 then (-1 : ℤˣ) else 1) • z else 0)
            (hf6 (eS (.inl a)).1)).symm)
        simp only [heS]
        fin_cases a <;> fin_cases b <;>
          (dsimp only;
           simp only [Fin.ext_iff, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
             Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
             zero_add, add_zero, smul_zero, neg_zero,
             Units.val_one, Units.val_neg, one_zsmul, neg_one_zsmul,
             val_phiP1_zero, phiP1_zero, val_zero_p1, val_zero_p1',
             hyP_val, hnxP_val, hc_val, hγ',
             uP1_zero, uP1_neg, succYP, succXP, succC,
             val_sSingle, SuccIdx.r1c.injEq, SuccIdx.base,
             reduceCtorEq, and_false, false_and, and_self, eP1_idem];
           try rfl)))
  · let eQ : { x : ι // ¬ (!isKeep x.1) = true } ≃ Fin 8 :=
      { toFun := fun ⟨⟨⟨a, u⟩, _⟩, _⟩ ↦ match a.1, u with
          | 0, .p0r => 0
          | 3, .r1a k => match k.1 with | 0 => 1 | 1 => 2 | _ => 3
          | 3, .r1b k => match k.1 with | 0 => 4 | 1 => 5 | _ => 6
          | 3, .r1q => 7
          | _, _ => 0
        invFun := fun k ↦ match k.1 with
          | 0 => ⟨⟨(0, .p0r), rfl⟩, by simp [isKeep]⟩
          | 1 => ⟨⟨(3, .r1a 0), rfl⟩, by simp [isKeep]⟩ | 2 => ⟨⟨(3, .r1a 1), rfl⟩, by simp [isKeep]⟩
          | 3 => ⟨⟨(3, .r1a 2), rfl⟩, by simp [isKeep]⟩ | 4 => ⟨⟨(3, .r1b 0), rfl⟩, by simp [isKeep]⟩
          | 5 => ⟨⟨(3, .r1b 1), rfl⟩, by simp [isKeep]⟩ | 6 => ⟨⟨(3, .r1b 2), rfl⟩, by simp [isKeep]⟩
          | _ => ⟨⟨(3, .r1q), rfl⟩, by simp [isKeep]⟩
        left_inv := fun ⟨⟨⟨a, u⟩, hu⟩, hx⟩ ↦ by
          have hv6 : ∀ b : Fin 8, (@DrinfeldTest.v R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
              (p1TestsU R withPin 6) b).1 = match b.1 with | 0 => 0 | 1 | 2 => 1 | 3 => 3 | _ => 4 :=
            fun b ↦ by fin_cases b <;> rfl
          have h' : u.vert.1 = match a.1 with | 0 => 0 | 1 | 2 => 1 | 3 => 3 | _ => 4 :=
            (congrArg Fin.val hu).trans (hv6 a)
          fin_cases a <;> cases u with
            | r1a k | r1b k =>
              fin_cases k <;>
                first | (simp only [SuccIdx.vert] at h'; omega) | (simp [isKeep] at hx; done) | rfl
            | _ =>
              first | (simp only [SuccIdx.vert] at h'; omega) | (simp [isKeep] at hx; done) | rfl
        right_inv := fun k ↦ by fin_cases k <;> rfl }
    have heQ_symm : ∀ k : Fin 8, (eQ.symm k).1.1 = match k.1 with
        | 0 => (0, .p0r) | 1 => (3, .r1a 0) | 2 => (3, .r1a 1) | 3 => (3, .r1a 2)
        | 4 => (3, .r1b 0) | 5 => (3, .r1b 1) | 6 => (3, .r1b 2) | _ => (3, .r1q) :=
      fun k ↦ by fin_cases k <;> rfl
    refine isAcyclic_of_congr (T₁ := reindex (push (p1LocUHom R withPin) (succC1Data R withPin)) eQ)
      (fun x ↦ by
        rw [← eQ.symm_apply_apply x]; generalize eQ x = k; fin_cases k <;> rfl)
      (fun x ↦ by
        rw [← eQ.symm_apply_apply x]; generalize eQ x = k; fin_cases k <;> rfl)
      (fun j i ↦ by
        rw [← eQ.symm_apply_apply j, ← eQ.symm_apply_apply i]
        generalize eQ j = kj; generalize eQ i = ki
        dsimp only [reindex, quotBy]
        rw [push_δ_uP1, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        refine Eq.trans ?_ (hδ (eQ.symm kj).1 (eQ.symm ki).1).symm
        simp only [heQ_symm]
        fin_cases kj <;> fin_cases ki <;>
          (dsimp only;
           simp [succC1Data, mkP1Col, p1SuccDelta, p1A, hh0_val, succH0,
             sVal_add, val_sSingle, val_phiP1_zero, phiP1_zero, uP1_zero, uP1_neg,
             val_zero_p1, val_zero_p1', sVal_zero_p1,
             smul_zero, one_zsmul, neg_one_zsmul, neg_zero, add_zero, zero_add,
             sgn_negOnePow_0, sgn_negOnePow_1, sgn_negOnePow_neg1, sgn_negOnePow_neg2,
             eP1_mul_left R (c0_pa0 R).spec 1, mul_eP1_right R (c0_pa0 R).spec 4,
             eP1_mul_left R (c0_pa1 R).spec 1, mul_eP1_right R (c0_pa1 R).spec 4,
             eP1_mul_left R (c0_pb0 R).spec 1, mul_eP1_right R (c0_pb0 R).spec 4,
             eP1_mul_left R (c0_pb1 R).spec 1, mul_eP1_right R (c0_pb1 R).spec 4,
             eP1_mul_left R (hs_succH0_r1q_r R) 1, mul_eP1_right R (hs_succH0_r1q_r R) 7]))
      (isAcyclic_reindex eQ (succC1_acyclic R withPin))

end InducedTests

end IntegralARC.ProjectiveLine
