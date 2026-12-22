/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import IntegralARC.Line.LineExtMap
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Full `Ext`-to-`D(T)` comparison on the finite-line algebra (Claim 115 §2)

This file completes the proof of Claim 115 §2 eq. (4): for a nonpositive finite-dimensional
DG `k`-algebra `T` supported in `[-d, 0]` and a finite-dimensional left `LineAlg T d`-module `X`
satisfying `Ext¹_{LineAlg T d}(X, Z) = 0` for all finite-dimensional acyclic modules `Z`,
the comparison homomorphism

```
extToDerived n : Ext^n_{LineAlg T d}(X, Y) → Hom_{D(T)}(toDG X, (toDG Y)[n])
```

is surjective for `n = 0` and bijective for every `n ≥ 1`, for every finite-dimensional
`LineAlg T d`-module `Y`.
-/

@[expose] public section

namespace IntegralARC.Line

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated CategoryTheory.Limits
open DifferentialGradedModule
open LineAlg

universe u

section AlgIdentities

variable {R : Type u} [CommRing R] {T : DifferentialGradedAlgebra R} {d : ℕ}
variable [IsSupportedIn T d]

private lemma idem_mul_pVal (i : Fin (d + 1)) (x : LineAlg T d) (r s : Fin (d + 1)) :
    (idem i * x).pVal r s = if r = i then x.pVal i s else 0 :=
  (idem_mul i x).1 r s

private lemma idem_mul_qVal (i : Fin (d + 1)) (x : LineAlg T d) (r s : Fin d) :
    (idem i * x).qVal r s = if r.castSucc = i then x.qVal r s else 0 :=
  (idem_mul i x).2 r s

private lemma mul_idem_pVal (x : LineAlg T d) (j : Fin (d + 1)) (r s : Fin (d + 1)) :
    (x * idem j).pVal r s = if s = j then x.pVal r j else 0 :=
  (mul_idem x j).1 r s

private lemma mul_idem_qVal (x : LineAlg T d) (j : Fin (d + 1)) (r s : Fin d) :
    (x * idem j).qVal r s = if s.succ = j then x.qVal r s else 0 :=
  (mul_idem x j).2 r s

private lemma pureElem_diag_zero (j : Fin (d + 1)) :
    pureElem (T := T) (d := d) j j ⟨0, Submodule.zero_mem _⟩ = 0 := by
  apply ext_val
  · intro r s; rw [pureElem_pVal, zero_pVal]; simp
  · intro r s; rw [pureElem_qVal, zero_qVal]

private lemma pureElem_diag_one (j : Fin (d + 1)) :
    pureElem (T := T) (d := d) j j ⟨1, by simpa using SetLike.one_mem_graded T.grading⟩ =
      idem j := by
  apply ext_val
  · intro r s; rw [pureElem_pVal, idem_pVal]
  · intro r s; rw [pureElem_qVal, idem_qVal]

private lemma pureElem_diag_add (j : Fin (d + 1)) (s t : T.A)
    (hs : s ∈ T.grading 0) (ht : t ∈ T.grading 0) :
    pureElem (T := T) (d := d) j j ⟨s + t, by simpa using Submodule.add_mem _ hs ht⟩ =
      pureElem j j ⟨s, by simpa using hs⟩ + pureElem j j ⟨t, by simpa using ht⟩ := by
  apply ext_val
  · intro r s'
    rw [add_pVal, pureElem_pVal, pureElem_pVal, pureElem_pVal]
    split_ifs <;> simp
  · intro r s'
    rw [add_qVal, pureElem_qVal, pureElem_qVal, pureElem_qVal, add_zero]

private lemma pureElem_diag_mul (j : Fin (d + 1)) (s t : T.A)
    (hs : s ∈ T.grading 0) (ht : t ∈ T.grading 0) :
    pureElem (T := T) (d := d) j j ⟨s, by simpa using hs⟩ *
      pureElem j j ⟨t, by simpa using ht⟩ =
    pureElem j j ⟨t * s, by simpa using SetLike.mul_mem_graded ht hs⟩ := by
  rw [pureElem_mul_pureElem]
  apply ext_val
  · intro r s'
    rw [pureElem_pVal, pureElem_pVal]
    split_ifs <;> rfl
  · intro r s'
    rw [pureElem_qVal, pureElem_qVal]

/-- The image of `T.grading (-1)` under `T.d`. -/
def InDiffRange (T : DifferentialGradedAlgebra R) (x : T.A) : Prop :=
  ∃ c : T.A, c ∈ T.grading (-1) ∧ T.d c = x

lemma inDiffRange_zero : InDiffRange T 0 :=
  ⟨0, Submodule.zero_mem _, map_zero _⟩

lemma inDiffRange_add {x y : T.A} (hx : InDiffRange T x) (hy : InDiffRange T y) :
    InDiffRange T (x + y) := by
  rcases hx with ⟨c₁, hc₁, rfl⟩
  rcases hy with ⟨c₂, hc₂, rfl⟩
  exact ⟨c₁ + c₂, Submodule.add_mem _ hc₁ hc₂, map_add _ _ _⟩

lemma inDiffRange_neg {x : T.A} (hx : InDiffRange T x) : InDiffRange T (-x) := by
  rcases hx with ⟨c, hc, rfl⟩
  exact ⟨-c, Submodule.neg_mem _ hc, map_neg _ _⟩

lemma inDiffRange_sub {x y : T.A} (hx : InDiffRange T x) (hy : InDiffRange T y) :
    InDiffRange T (x - y) := by
  rw [sub_eq_add_neg]
  exact inDiffRange_add hx (inDiffRange_neg hy)

lemma inDiffRange_zsmul (m : ℤ) {x : T.A} (hx : InDiffRange T x) :
    InDiffRange T (m • x) := by
  rcases hx with ⟨c, hc, rfl⟩
  exact ⟨m • c, zsmul_mem hc m, map_zsmul _ _ _⟩

lemma inDiffRange_sum {ι : Type*} (s : Finset ι) (f : ι → T.A)
    (hf : ∀ i ∈ s, InDiffRange T (f i)) :
    InDiffRange T (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inDiffRange_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inDiffRange_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For `b ∈ T^0` and `a ∈ T^{-1}`, `b * T.d a = T.d (b * a) ∈ T.d(T^{-1})`. -/
lemma mul_d_mem_inDiffRange (d : ℕ) [IsSupportedIn T d]
    {b a : T.A} (hb : b ∈ T.grading 0) (ha : a ∈ T.grading (-1)) :
    InDiffRange T (b * T.d a) := by
  refine ⟨b * a, ?_, ?_⟩
  · have h := SetLike.mul_mem_graded hb ha
    simpa using h
  · have hdb : T.d b = 0 :=
      IsSupportedIn.eq_zero_of_pos (T := T) (d := d) (n := 1) (by omega)
        (by simpa using T.d_mem 0 b hb)
    have hleib := T.leibniz 0 (-1) b a hb ha
    rw [hdb, zero_mul, zero_add] at hleib
    simpa using hleib

/-- Diagonal `pVal` of a product `x * y` equals `y.pVal j j * x.pVal j j` modulo `T.d(T^{-1})`. -/
lemma mul_pVal_diag_sub_inDiffRange (x y : LineAlg T d) (j : Fin (d + 1)) :
    InDiffRange T ((x * y).pVal j j - y.pVal j j * x.pVal j j) := by
  change InDiffRange T ((mul x y).pVal j j - y.pVal j j * x.pVal j j)
  rw [mul_pVal]
  have h1 : (∑ k : Fin (d + 1), y.pVal k j * x.pVal j k) = y.pVal j j * x.pVal j j := by
    rw [Finset.sum_eq_single j]
    · intro k _ hkj
      by_cases hlt : k.val < j.val
      · have hy0 : y.pVal k j = 0 :=
          IsSupportedIn.eq_zero_of_pos (d := d) (n := (j.val : ℤ) - (k.val : ℤ))
            (by omega) (y.pure k j).2
        rw [hy0, zero_mul]
      · have hgt : j.val < k.val := by omega
        have hx0 : x.pVal j k = 0 :=
          IsSupportedIn.eq_zero_of_pos (d := d) (n := (k.val : ℤ) - (j.val : ℤ))
            (by omega) (x.pure j k).2
        rw [hx0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h1]
  have hsub : y.pVal j j * x.pVal j j -
      (if hj : 0 < j.val then
        ∑ k : Fin d, sgn k.val • (y.qVal k ⟨j.val - 1, by omega⟩ * T.d (x.pVal j k.castSucc))
      else 0) +
      (if hji : j.val = 0 ∧ j.val < d then
        ∑ k : Fin d, T.d (y.pVal k.succ 0 * x.qVal ⟨j.val, hji.2⟩ k)
      else 0) - y.pVal j j * x.pVal j j =
      (if hji : j.val = 0 ∧ j.val < d then
        ∑ k : Fin d, T.d (y.pVal k.succ 0 * x.qVal ⟨j.val, hji.2⟩ k)
      else 0) -
      (if hj : 0 < j.val then
        ∑ k : Fin d, sgn k.val • (y.qVal k ⟨j.val - 1, by omega⟩ * T.d (x.pVal j k.castSucc))
      else 0) := by abel
  rw [hsub]
  apply inDiffRange_sub
  · split_ifs with hji
    · apply inDiffRange_sum
      intro k _
      refine ⟨y.pVal k.succ 0 * x.qVal ⟨j.val, hji.2⟩ k, ?_, rfl⟩
      have hm := SetLike.mul_mem_graded (y.pure k.succ 0).2 (x.diff ⟨j.val, hji.2⟩ k).2
      have hdeg : ((0 : ℕ) : ℤ) - (k.succ.val : ℤ) + ((k.val : ℤ) - (j.val : ℤ)) = -1 := by
        simp [hji.1]
      rw [← hdeg]; exact hm
    · exact inDiffRange_zero
  · split_ifs with hj
    · apply inDiffRange_sum
      intro k _
      by_cases hkj : k.val = j.val - 1
      · apply inDiffRange_zsmul
        have hb : y.qVal k ⟨j.val - 1, by omega⟩ ∈ T.grading 0 := by
          have hdeg : ((j.val - 1 : ℕ) : ℤ) - (k.val : ℤ) = 0 := by omega
          rw [← hdeg]; exact (y.diff k ⟨j.val - 1, by omega⟩).2
        have ha : x.pVal j k.castSucc ∈ T.grading (-1) := by
          have hdeg : (k.castSucc.val : ℤ) - (j.val : ℤ) = -1 := by simp; omega
          rw [← hdeg]; exact (x.pure j k.castSucc).2
        exact mul_d_mem_inDiffRange d hb ha
      · have hterm : y.qVal k ⟨j.val - 1, by omega⟩ * T.d (x.pVal j k.castSucc) = 0 := by
          by_cases hlt : k.val < j.val - 1
          · have hy0 : y.qVal k ⟨j.val - 1, by omega⟩ = 0 :=
              IsSupportedIn.eq_zero_of_pos (d := d)
                (n := ((j.val - 1 : ℕ) : ℤ) - (k.val : ℤ)) (by omega)
                (y.diff k ⟨j.val - 1, by omega⟩).2
            rw [hy0, zero_mul]
          · have hge : j.val ≤ k.val := by omega
            have hdx0 : T.d (x.pVal j k.castSucc) = 0 :=
              IsSupportedIn.eq_zero_of_pos (d := d)
                (n := (k.castSucc.val : ℤ) - (j.val : ℤ) + 1) (by simp; omega)
                (T.d_mem _ _ (x.pure j k.castSucc).2)
            rw [hdx0, mul_zero]
        rw [hterm, smul_zero]
        exact inDiffRange_zero
    · exact inDiffRange_zero

/-- Diagonal `qVal` of a product `x * y` equals
`y.pVal r.succ r.succ * x.qVal r r + y.qVal r r * x.pVal r.castSucc r.castSucc`
modulo `T.d(T^{-1})`. -/
lemma mul_qVal_diag_sub_inDiffRange (x y : LineAlg T d) (r : Fin d) :
    InDiffRange T ((x * y).qVal r r -
      (y.pVal r.succ r.succ * x.qVal r r + y.qVal r r * x.pVal r.castSucc r.castSucc)) := by
  change InDiffRange T ((mul x y).qVal r r - _)
  rw [mul_qVal]
  have h1 : (∑ k : Fin d, y.pVal k.succ r.succ * x.qVal r k) =
      y.pVal r.succ r.succ * x.qVal r r := by
    rw [Finset.sum_eq_single r]
    · intro k _ hkr
      by_cases hlt : k.val < r.val
      · have hy0 : y.pVal k.succ r.succ = 0 :=
          IsSupportedIn.eq_zero_of_pos (d := d) (n := (r.succ.val : ℤ) - (k.succ.val : ℤ))
            (by simp; omega) (y.pure k.succ r.succ).2
        rw [hy0, zero_mul]
      · have hgt : r.val < k.val := by omega
        have hx0 : x.qVal r k = 0 :=
          IsSupportedIn.eq_zero_of_pos (d := d) (n := (k.val : ℤ) - (r.val : ℤ))
            (by omega) (x.diff r k).2
        rw [hx0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  have h2 : (∑ k : Fin d, y.qVal k r * x.pVal r.castSucc k.castSucc) =
      y.qVal r r * x.pVal r.castSucc r.castSucc := by
    rw [Finset.sum_eq_single r]
    · intro k _ hkr
      by_cases hlt : k.val < r.val
      · have hy0 : y.qVal k r = 0 :=
          IsSupportedIn.eq_zero_of_pos (d := d) (n := (r.val : ℤ) - (k.val : ℤ))
            (by omega) (y.diff k r).2
        rw [hy0, zero_mul]
      · have hgt : r.val < k.val := by omega
        have hx0 : x.pVal r.castSucc k.castSucc = 0 :=
          IsSupportedIn.eq_zero_of_pos (d := d) (n := (k.castSucc.val : ℤ) - (r.castSucc.val : ℤ))
            (by simp; omega) (x.pure r.castSucc k.castSucc).2
        rw [hx0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [h1, h2]
  have hsub : y.pVal r.succ r.succ * x.qVal r r + y.qVal r r * x.pVal r.castSucc r.castSucc -
      (∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • (y.qVal k r * T.d (x.qVal r ⟨k.val - 1, by omega⟩))
      else 0) -
      (y.pVal r.succ r.succ * x.qVal r r + y.qVal r r * x.pVal r.castSucc r.castSucc) =
      -(∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • (y.qVal k r * T.d (x.qVal r ⟨k.val - 1, by omega⟩))
      else 0) := by abel
  rw [hsub]
  apply inDiffRange_neg
  apply inDiffRange_sum
  intro k _
  split_ifs with hk
  · by_cases hkr : k.val = r.val
    · apply inDiffRange_zsmul
      have hb : y.qVal k r ∈ T.grading 0 := by
        have hdeg : (r.val : ℤ) - (k.val : ℤ) = 0 := by omega
        rw [← hdeg]; exact (y.diff k r).2
      have ha : x.qVal r ⟨k.val - 1, by omega⟩ ∈ T.grading (-1) := by
        have hdeg : ((k.val - 1 : ℕ) : ℤ) - (r.val : ℤ) = -1 := by omega
        rw [← hdeg]; exact (x.diff r ⟨k.val - 1, by omega⟩).2
      exact mul_d_mem_inDiffRange d hb ha
    · have hterm : y.qVal k r * T.d (x.qVal r ⟨k.val - 1, by omega⟩) = 0 := by
        by_cases hlt : k.val < r.val
        · have hy0 : y.qVal k r = 0 :=
            IsSupportedIn.eq_zero_of_pos (d := d) (n := (r.val : ℤ) - (k.val : ℤ))
              (by omega) (y.diff k r).2
          rw [hy0, zero_mul]
        · have hgt : r.val < k.val := by omega
          have hdx0 : T.d (x.qVal r ⟨k.val - 1, by omega⟩) = 0 :=
            IsSupportedIn.eq_zero_of_pos (d := d)
              (n := ((k.val - 1 : ℕ) : ℤ) - (r.val : ℤ) + 1) (by omega)
              (T.d_mem _ _ (x.diff r ⟨k.val - 1, by omega⟩).2)
          rw [hdx0, mul_zero]
      rw [hterm, smul_zero]
      exact inDiffRange_zero
  · exact inDiffRange_zero

/-- For `t ∈ T^0`, `pureElem r.castSucc r.castSucc t * deltaElem r = diffElem r r t`. -/
lemma pureElem_mul_deltaElem_diag (r : Fin d)
    (t : T.grading ((r.castSucc.val : ℤ) - (r.castSucc.val : ℤ))) :
    pureElem r.castSucc r.castSucc t * deltaElem r =
      diffElem r r ⟨t.1, by simpa using t.2⟩ := by
  have hdt : T.d t.1 = 0 :=
    IsSupportedIn.eq_zero_of_pos (d := d) (n := 1) (by omega)
      (by simpa using T.d_mem _ _ t.2)
  apply ext_val
  · intro i l
    change (mul (pureElem r.castSucc r.castSucc t) (deltaElem r)).pVal i l = _
    rw [mul_pVal, diffElem_pVal]
    have h1 : (∑ k : Fin (d + 1), (deltaElem r).pVal k l * (pureElem r.castSucc r.castSucc t).pVal i k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [deltaElem_pVal]
    have h2 : (if hl : 0 < l.val then
        ∑ k : Fin d, sgn k.val • ((deltaElem r).qVal k ⟨l.val - 1, by omega⟩ *
          T.d ((pureElem r.castSucc r.castSucc t).pVal i k.castSucc))
      else 0) = 0 := by
      split_ifs with hl
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [pureElem_pVal]
        by_cases h : i = r.castSucc ∧ k.castSucc = r.castSucc
        · rw [if_pos h, hdt, mul_zero, smul_zero]
        · rw [if_neg h, map_zero, mul_zero, smul_zero]
      · rfl
    have h3 : (if hli : l.val = 0 ∧ i.val < d then
        ∑ k : Fin d, T.d ((deltaElem r).pVal k.succ 0 * (pureElem r.castSucc r.castSucc t).qVal ⟨i.val, hli.2⟩ k)
      else 0) = 0 := by
      split_ifs <;> simp [deltaElem_pVal]
    rw [h1, h2, h3, sub_zero, add_zero]
  · intro i l
    change (mul (pureElem r.castSucc r.castSucc t) (deltaElem r)).qVal i l = _
    rw [mul_qVal, diffElem_qVal]
    have h1 : (∑ k : Fin d, (deltaElem r).pVal k.succ l.succ * (pureElem r.castSucc r.castSucc t).qVal i k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [deltaElem_pVal]
    have h3 : (∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • ((deltaElem r).qVal k l * T.d ((pureElem r.castSucc r.castSucc t).qVal i ⟨k.val - 1, by omega⟩))
      else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp [pureElem_qVal]
    rw [h1, h3, zero_add, sub_zero]
    rw [Finset.sum_eq_single r]
    · simp only [deltaElem_qVal, pureElem_pVal]
      by_cases hi : i = r <;> by_cases hl : l = r <;> simp [hi, hl, Fin.castSucc_inj]
    · intro k _ hkr
      simp [deltaElem_qVal, hkr]
    · intro h; exact absurd (Finset.mem_univ r) h

/-- For `t ∈ T^0`, `deltaElem r * pureElem r.succ r.succ t = diffElem r r t`. -/
lemma deltaElem_mul_pureElem_diag (r : Fin d)
    (t : T.grading ((r.succ.val : ℤ) - (r.succ.val : ℤ))) :
    deltaElem r * pureElem r.succ r.succ t =
      diffElem r r ⟨t.1, by simpa using t.2⟩ := by
  apply ext_val
  · intro i l
    change (mul (deltaElem r) (pureElem r.succ r.succ t)).pVal i l = _
    rw [mul_pVal, diffElem_pVal]
    have h1 : (∑ k : Fin (d + 1), (pureElem r.succ r.succ t).pVal k l * (deltaElem r).pVal i k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [deltaElem_pVal]
    have h2 : (if hl : 0 < l.val then
        ∑ k : Fin d, sgn k.val • ((pureElem r.succ r.succ t).qVal k ⟨l.val - 1, by omega⟩ *
          T.d ((deltaElem r).pVal i k.castSucc))
      else 0) = 0 := by
      split_ifs <;> simp [pureElem_qVal]
    have h3 : (if hli : l.val = 0 ∧ i.val < d then
        ∑ k : Fin d, T.d ((pureElem r.succ r.succ t).pVal k.succ 0 * (deltaElem r).qVal ⟨i.val, hli.2⟩ k)
      else 0) = 0 := by
      split_ifs with hli
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : (0 : Fin (d + 1)) ≠ r.succ := (Fin.succ_ne_zero r).symm
        simp [pureElem_pVal, hne]
      · rfl
    rw [h1, h2, h3, sub_zero, add_zero]
  · intro i l
    change (mul (deltaElem r) (pureElem r.succ r.succ t)).qVal i l = _
    rw [mul_qVal, diffElem_qVal]
    have h2 : (∑ k : Fin d, (pureElem r.succ r.succ t).qVal k l * (deltaElem r).pVal i.castSucc k.castSucc) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [pureElem_qVal]
    have h3 : (∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • ((pureElem r.succ r.succ t).qVal k l * T.d ((deltaElem r).qVal i ⟨k.val - 1, by omega⟩))
      else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp [pureElem_qVal]
    rw [h2, h3, add_zero, sub_zero]
    rw [Finset.sum_eq_single r]
    · simp only [deltaElem_qVal, pureElem_pVal]
      by_cases hi : i = r <;> by_cases hl : l = r <;> simp [hi, hl, Fin.succ_inj]
    · intro k _ hkr
      have hks : k.succ ≠ r.succ := fun h ↦ hkr (Fin.succ_injective d h)
      simp [pureElem_pVal, hks]
    · intro h; exact absurd (Finset.mem_univ r) h

/-- When `0 < d` and `c ∈ T^{-1}`, `deltaElem 0 * pureElem 1 0 c = pureElem 0 0 (T.d c)`. -/
lemma deltaElem_zero_mul_pureElem_one_zero (hd : 0 < d) (c : T.A) (hc : c ∈ T.grading (-1)) :
    deltaElem (T := T) (d := d) ⟨0, hd⟩ *
      pureElem ⟨1, by omega⟩ 0 ⟨c, by simpa using hc⟩ =
    pureElem 0 0 ⟨T.d c, by simpa using T.d_mem (-1) c hc⟩ := by
  let c' : T.grading (((0 : Fin (d + 1)).val : ℤ) - ((⟨1, by omega⟩ : Fin (d + 1)).val : ℤ)) :=
    ⟨c, by simpa using hc⟩
  let dc' : T.grading (((0 : Fin (d + 1)).val : ℤ) - ((0 : Fin (d + 1)).val : ℤ)) :=
    ⟨T.d c, by simpa using T.d_mem (-1) c hc⟩
  change deltaElem ⟨0, hd⟩ * pureElem ⟨1, by omega⟩ 0 c' = pureElem 0 0 dc'
  apply ext_val
  · intro i l
    change (mul (deltaElem ⟨0, hd⟩) (pureElem ⟨1, by omega⟩ 0 c')).pVal i l = _
    rw [mul_pVal, pureElem_pVal]
    have h1 : (∑ k : Fin (d + 1), (pureElem ⟨1, by omega⟩ 0 c').pVal k l * (deltaElem ⟨0, hd⟩).pVal i k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [deltaElem_pVal]
    have h2 : (if hl : 0 < l.val then
        ∑ k : Fin d, sgn k.val • ((pureElem ⟨1, by omega⟩ 0 c').qVal k ⟨l.val - 1, by omega⟩ *
          T.d ((deltaElem ⟨0, hd⟩).pVal i k.castSucc))
      else 0) = 0 := by
      split_ifs <;> simp [pureElem_qVal]
    rw [h1, h2, sub_zero, zero_add]
    by_cases hil : i = 0 ∧ l = 0
    · rcases hil with ⟨rfl, rfl⟩
      rw [dif_pos ⟨rfl, hd⟩, if_pos ⟨rfl, rfl⟩]
      rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
      · have h01 : (⟨0, hd⟩ : Fin d).succ = ⟨1, by omega⟩ := by ext; simp
        rw [h01, pureElem_pVal, if_pos ⟨rfl, rfl⟩, deltaElem_qVal, if_pos ⟨rfl, rfl⟩, mul_one]
      · intro k _ hk
        rw [deltaElem_qVal, if_neg (fun h ↦ hk h.2), mul_zero, map_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hil]
      split_ifs with hli
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hl0 : l = 0 := Fin.ext hli.1
        have hi0 : i ≠ 0 := fun hi ↦ hil ⟨hi, hl0⟩
        have hi' : (⟨i.val, hli.2⟩ : Fin d) ≠ ⟨0, hd⟩ := fun h ↦ by
          have hv : i.val = 0 := congrArg Fin.val h
          exact hi0 (Fin.ext hv)
        rw [deltaElem_qVal, if_neg (fun h ↦ hi' h.1), mul_zero, map_zero]
      · rfl
  · intro i l
    change (mul (deltaElem ⟨0, hd⟩) (pureElem ⟨1, by omega⟩ 0 c')).qVal i l = _
    rw [mul_qVal, pureElem_qVal]
    have h1 : (∑ k : Fin d, (pureElem ⟨1, by omega⟩ 0 c').pVal k.succ l.succ * (deltaElem ⟨0, hd⟩).qVal i k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [pureElem_pVal, if_neg (fun h ↦ Fin.succ_ne_zero l h.2), zero_mul]
    have h2 : (∑ k : Fin d, (pureElem ⟨1, by omega⟩ 0 c').qVal k l * (deltaElem ⟨0, hd⟩).pVal i.castSucc k.castSucc) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [pureElem_qVal, zero_mul]
    have h3 : (∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • ((pureElem ⟨1, by omega⟩ 0 c').qVal k l * T.d ((deltaElem ⟨0, hd⟩).qVal i ⟨k.val - 1, by omega⟩))
      else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp [pureElem_qVal]
    rw [h1, h2, h3, add_zero, sub_zero]

/-- For `i, l : Fin d` with `i.castSucc = l.succ` and `b ∈ T^{-1}`,
`deltaElem i * pureElem i.succ l.succ b = diffElem i l b`. -/
lemma deltaElem_mul_pureElem_subdiag (i l : Fin d) (hil : i.castSucc = l.succ)
    (b : T.grading ((l.val : ℤ) - (i.val : ℤ))) :
    deltaElem i * pureElem i.succ l.succ ⟨b.1, by
      have hdeg : (l.succ.val : ℤ) - (i.succ.val : ℤ) = (l.val : ℤ) - (i.val : ℤ) := by
        simp
      rw [hdeg]; exact b.2⟩ = diffElem i l b := by
  let b' : T.grading ((l.succ.val : ℤ) - (i.succ.val : ℤ)) :=
    ⟨b.1, by have hdeg : (l.succ.val : ℤ) - (i.succ.val : ℤ) = (l.val : ℤ) - (i.val : ℤ) := by simp
             rw [hdeg]; exact b.2⟩
  change deltaElem i * pureElem i.succ l.succ b' = diffElem i l b
  apply ext_val
  · intro r s
    change (mul (deltaElem i) (pureElem i.succ l.succ b')).pVal r s = _
    rw [mul_pVal, diffElem_pVal]
    have h1 : (∑ k : Fin (d + 1), (pureElem i.succ l.succ b').pVal k s * (deltaElem i).pVal r k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [deltaElem_pVal, mul_zero]
    have h2 : (if hs : 0 < s.val then
        ∑ k : Fin d, sgn k.val • ((pureElem i.succ l.succ b').qVal k ⟨s.val - 1, by omega⟩ *
          T.d ((deltaElem i).pVal r k.castSucc))
      else 0) = 0 := by
      split_ifs <;> simp [pureElem_qVal]
    have h3 : (if hsr : s.val = 0 ∧ r.val < d then
        ∑ k : Fin d, T.d ((pureElem i.succ l.succ b').pVal k.succ 0 * (deltaElem i).qVal ⟨r.val, hsr.2⟩ k)
      else 0) = 0 := by
      split_ifs with hsr
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [pureElem_pVal, if_neg (fun h ↦ (Fin.succ_ne_zero l).symm h.2), zero_mul, map_zero]
      · rfl
    rw [h1, h2, h3, sub_zero, add_zero]
  · intro r s
    change (mul (deltaElem i) (pureElem i.succ l.succ b')).qVal r s = _
    rw [mul_qVal, diffElem_qVal]
    have h2 : (∑ k : Fin d, (pureElem i.succ l.succ b').qVal k s * (deltaElem i).pVal r.castSucc k.castSucc) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [pureElem_qVal, zero_mul]
    have h3 : (∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • ((pureElem i.succ l.succ b').qVal k s * T.d ((deltaElem i).qVal r ⟨k.val - 1, by omega⟩))
      else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp [pureElem_qVal]
    rw [h2, h3, add_zero, sub_zero]
    rw [Finset.sum_eq_single i]
    · simp only [deltaElem_qVal, pureElem_pVal]
      by_cases hr : r = i <;> by_cases hs : s = l <;> simp [hr, hs, b', Fin.succ_inj]
    · intro k _ hki
      have hks : k.succ ≠ i.succ := fun h ↦ hki (Fin.succ_injective d h)
      rw [pureElem_pVal, if_neg (fun h ↦ hks h.1), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h

lemma pureElem_subdiag_mul_deltaElem_pVal (l : Fin d) (c : T.A) (hc : c ∈ T.grading (-1))
    (r s : Fin (d + 1)) :
    (pureElem l.succ l.castSucc ⟨c, by
      have hdeg : (l.castSucc.val : ℤ) - (l.succ.val : ℤ) = -1 := by simp
      rw [hdeg]; exact hc⟩ * deltaElem l).pVal r s =
      (-(sgn l.val • pureElem l.succ l.succ ⟨T.d c, by
        simpa using T.d_mem (-1) c hc⟩)).pVal r s := by
  let c' : T.grading ((l.castSucc.val : ℤ) - (l.succ.val : ℤ)) :=
    ⟨c, by have hdeg : (l.castSucc.val : ℤ) - (l.succ.val : ℤ) = -1 := by simp
           rw [hdeg]; exact hc⟩
  let dc' : T.grading ((l.succ.val : ℤ) - (l.succ.val : ℤ)) :=
    ⟨T.d c, by simpa using T.d_mem (-1) c hc⟩
  change (mul (pureElem l.succ l.castSucc c') (deltaElem l)).pVal r s =
    (-(sgn l.val • pureElem l.succ l.succ dc')).pVal r s
  rw [mul_pVal]
  have h1 : (∑ k : Fin (d + 1), (deltaElem l).pVal k s * (pureElem l.succ l.castSucc c').pVal r k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [deltaElem_pVal, zero_mul]
  have h3 : (if hsr : s.val = 0 ∧ r.val < d then
      ∑ k : Fin d, T.d ((deltaElem l).pVal k.succ 0 * (pureElem l.succ l.castSucc c').qVal ⟨r.val, hsr.2⟩ k)
    else 0) = 0 := by
    split_ifs <;> simp [deltaElem_pVal]
  rw [h1, h3, zero_sub, add_zero]
  change -(if hs : 0 < s.val then _ else 0) = -(sgn l.val • (pureElem l.succ l.succ dc').pVal r s)
  congr 1
  by_cases hrs : r = l.succ ∧ s = l.succ
  · rcases hrs with ⟨rfl, rfl⟩
    have hs : 0 < l.succ.val := Nat.succ_pos l.val
    rw [dif_pos hs, pureElem_pVal, if_pos ⟨rfl, rfl⟩]
    rw [Finset.sum_eq_single l]
    · have hsub : (⟨l.succ.val - 1, by omega⟩ : Fin d) = l := by ext; simp
      rw [hsub, deltaElem_qVal, if_pos ⟨rfl, rfl⟩, pureElem_pVal, if_pos ⟨rfl, rfl⟩, one_mul]
    · intro k _ hkl
      rw [deltaElem_qVal, if_neg (fun h ↦ hkl h.1), zero_mul, smul_zero]
    · intro h; exact absurd (Finset.mem_univ l) h
  · rw [pureElem_pVal, if_neg hrs, smul_zero]
    split_ifs with hs
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkl : k = l
      · subst hkl
        have hsub_ne : ¬(⟨s.val - 1, by omega⟩ = k ∧ r = k.succ) := by
          rintro ⟨h1', h2'⟩
          apply hrs
          refine ⟨h2', ?_⟩
          ext
          have hv : s.val - 1 = k.val := congrArg Fin.val h1'
          simp only [Fin.val_succ]
          omega
        by_cases hr : r = k.succ
        · have hs' : (⟨s.val - 1, by omega⟩ : Fin d) ≠ k := fun h1' ↦ hsub_ne ⟨h1', hr⟩
          rw [deltaElem_qVal, if_neg (fun h ↦ hs' h.2), zero_mul, smul_zero]
        · rw [pureElem_pVal, if_neg (fun h ↦ hr h.1), map_zero, mul_zero, smul_zero]
      · rw [deltaElem_qVal, if_neg (fun h ↦ hkl h.1), zero_mul, smul_zero]
    · rfl

lemma pureElem_subdiag_mul_deltaElem_qVal (l : Fin d) (c : T.A) (hc : c ∈ T.grading (-1))
    (r s : Fin d) :
    (pureElem l.succ l.castSucc ⟨c, by
      have hdeg : (l.castSucc.val : ℤ) - (l.succ.val : ℤ) = -1 := by simp
      rw [hdeg]; exact hc⟩ * deltaElem l).qVal r s =
      if r.castSucc = l.succ ∧ s = l then c else 0 := by
  let c' : T.grading ((l.castSucc.val : ℤ) - (l.succ.val : ℤ)) :=
    ⟨c, by have hdeg : (l.castSucc.val : ℤ) - (l.succ.val : ℤ) = -1 := by simp
           rw [hdeg]; exact hc⟩
  change (mul (pureElem l.succ l.castSucc c') (deltaElem l)).qVal r s = _
  rw [mul_qVal]
  have h1 : (∑ k : Fin d, (deltaElem l).pVal k.succ s.succ * (pureElem l.succ l.castSucc c').qVal r k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [deltaElem_pVal, zero_mul]
  have h3 : (∑ k : Fin d, if hk : 0 < k.val then
      sgn k.val • ((deltaElem l).qVal k s * T.d ((pureElem l.succ l.castSucc c').qVal r ⟨k.val - 1, by omega⟩))
    else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp [pureElem_qVal]
  rw [h1, h3, zero_add, sub_zero]
  rw [Finset.sum_eq_single l]
  · rw [deltaElem_qVal, pureElem_pVal]
    by_cases h : r.castSucc = l.succ ∧ s = l
    · rw [if_pos ⟨rfl, h.2⟩, if_pos ⟨h.1, rfl⟩, if_pos h, one_mul]
    · rw [if_neg h]
      by_cases hs : s = l
      · have hr : r.castSucc ≠ l.succ := fun h' ↦ h ⟨h', hs⟩
        rw [if_pos ⟨rfl, hs⟩, if_neg (fun h' ↦ hr h'.1), mul_zero]
      · rw [if_neg (fun h' ↦ hs h'.2), zero_mul]
  · intro k _ hkl
    rw [deltaElem_qVal, if_neg (fun h ↦ hkl h.1), zero_mul]
  · intro h; exact absurd (Finset.mem_univ l) h

lemma pureElem_subdiag_mul_deltaElem_lt (l : Fin d) (hlt : l.succ.val < d)
    (c : T.A) (hc : c ∈ T.grading (-1)) :
    pureElem l.succ l.castSucc ⟨c, by
      have hdeg : (l.castSucc.val : ℤ) - (l.succ.val : ℤ) = -1 := by simp
      rw [hdeg]; exact hc⟩ * deltaElem l =
      diffElem ⟨l.succ.val, hlt⟩ l ⟨c, by
        have hdeg : (l.val : ℤ) - (l.succ.val : ℤ) = -1 := by simp
        rw [hdeg]; exact hc⟩ -
      sgn l.val • pureElem l.succ l.succ ⟨T.d c, by simpa using T.d_mem (-1) c hc⟩ := by
  apply ext_val
  · intro r s
    rw [pureElem_subdiag_mul_deltaElem_pVal l c hc r s]
    change -(sgn l.val • (pureElem l.succ l.succ _).pVal r s) =
      (diffElem ⟨l.succ.val, hlt⟩ l _).pVal r s -
        sgn l.val • (pureElem l.succ l.succ _).pVal r s
    rw [diffElem_pVal, zero_sub]
  · intro r s
    rw [pureElem_subdiag_mul_deltaElem_qVal l c hc r s]
    change (if r.castSucc = l.succ ∧ s = l then c else 0) =
      (diffElem ⟨l.succ.val, hlt⟩ l _).qVal r s -
        sgn l.val • (pureElem l.succ l.succ _).qVal r s
    rw [diffElem_qVal, pureElem_qVal, smul_zero, sub_zero]
    have hiff : (r.castSucc = l.succ ∧ s = l) ↔ (r = ⟨l.succ.val, hlt⟩ ∧ s = l) := by
      simp [Fin.ext_iff]
    by_cases h : r.castSucc = l.succ ∧ s = l
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' ↦ h (hiff.mpr h'))]

lemma pureElem_subdiag_mul_deltaElem_last (l : Fin d) (hlast : l.succ.val = d)
    (c : T.A) (hc : c ∈ T.grading (-1)) :
    pureElem l.succ l.castSucc ⟨c, by
      have hdeg : (l.castSucc.val : ℤ) - (l.succ.val : ℤ) = -1 := by simp
      rw [hdeg]; exact hc⟩ * deltaElem l =
      -(sgn l.val • pureElem l.succ l.succ ⟨T.d c, by simpa using T.d_mem (-1) c hc⟩) := by
  apply ext_val
  · intro r s
    exact pureElem_subdiag_mul_deltaElem_pVal l c hc r s
  · intro r s
    rw [pureElem_subdiag_mul_deltaElem_qVal l c hc r s]
    have hne : r.castSucc ≠ l.succ := by
      intro h
      have hv : r.val = d := by
        have := congrArg Fin.val h
        simp only [Fin.val_castSucc] at this
        rw [hlast] at this
        exact this
      have := r.isLt
      omega
    rw [if_neg (fun h ↦ hne h.1)]
    change (0 : T.A) = -(sgn l.val • (pureElem l.succ l.succ _).qVal r s)
    simp [pureElem_qVal]

lemma idem_mul_pureElem (i j : Fin (d + 1)) (a : T.grading ((j.val : ℤ) - (i.val : ℤ))) :
    idem i * pureElem i j a = pureElem i j a := by
  apply ext_val
  · intro r s
    simp only [idem_mul_pVal, pureElem_pVal]
    split_ifs <;> simp_all
  · intro r s
    simp only [idem_mul_qVal, pureElem_qVal, ite_self]

lemma pureElem_mul_idem (i j : Fin (d + 1)) (a : T.grading ((j.val : ℤ) - (i.val : ℤ))) :
    pureElem i j a * idem j = pureElem i j a := by
  apply ext_val
  · intro r s
    simp only [mul_idem_pVal, pureElem_pVal]
    split_ifs <;> simp_all
  · intro r s
    simp only [mul_idem_qVal, pureElem_qVal, ite_self]

lemma idem_mul_diffElem (i l : Fin d) (b : T.grading ((l.val : ℤ) - (i.val : ℤ))) :
    idem i.castSucc * diffElem i l b = diffElem i l b := by
  apply ext_val
  · intro r s
    simp only [idem_mul_pVal, diffElem_pVal, ite_self]
  · intro r s
    simp only [idem_mul_qVal, diffElem_qVal]
    by_cases hr : r = i <;> by_cases hs : s = l <;> simp [hr, hs, Fin.castSucc_inj]

lemma diffElem_mul_idem (i l : Fin d) (b : T.grading ((l.val : ℤ) - (i.val : ℤ))) :
    diffElem i l b * idem l.succ = diffElem i l b := by
  apply ext_val
  · intro r s
    simp only [mul_idem_pVal, diffElem_pVal, ite_self]
  · intro r s
    simp only [mul_idem_qVal, diffElem_qVal]
    by_cases hr : r = i <;> by_cases hs : s = l <;> simp [hr, hs, Fin.succ_inj]

lemma idem_mul_deltaTotal_castSucc (r : Fin d) :
    idem (T := T) (d := d) r.castSucc * deltaTotal = deltaElem r := by
  apply ext_val
  · intro i l
    rw [idem_mul_pVal, deltaElem_pVal]
    split_ifs <;> simp [deltaTotal_pVal]
  · intro i l
    rw [idem_mul_qVal, deltaElem_qVal]
    by_cases h : i = r ∧ l = r
    · rcases h with ⟨rfl, rfl⟩; simp [deltaTotal_qVal]
    · rw [if_neg h]
      split_ifs with hi
      · have hir : i = r := Fin.castSucc_injective d hi
        have hlr : l ≠ r := fun h' ↦ h ⟨hir, h'⟩
        rw [deltaTotal_qVal, if_neg (fun h' ↦ hlr (h'.symm.trans hir))]
      · rfl

lemma deltaTotal_mul_idem_zero :
    deltaTotal (T := T) (d := d) * idem 0 = 0 := by
  apply ext_val
  · intro i l
    rw [mul_idem_pVal, zero_pVal]
    split_ifs <;> simp [deltaTotal_pVal]
  · intro i l
    rw [mul_idem_qVal, zero_qVal]
    rw [if_neg (Fin.succ_ne_zero l)]

lemma deltaTotal_mul_idem_succ (r : Fin d) :
    deltaTotal (T := T) (d := d) * idem r.succ = deltaElem r := by
  apply ext_val
  · intro i l
    rw [mul_idem_pVal, deltaElem_pVal]
    split_ifs <;> simp [deltaTotal_pVal]
  · intro i l
    rw [mul_idem_qVal, deltaElem_qVal]
    by_cases h : i = r ∧ l = r
    · rcases h with ⟨rfl, rfl⟩; simp [deltaTotal_qVal]
    · rw [if_neg h]
      split_ifs with hl
      · have hlr : l = r := Fin.succ_injective d hl
        have hir : i ≠ r := fun h' ↦ h ⟨h', hlr⟩
        rw [deltaTotal_qVal, if_neg (fun h' ↦ hir (h'.trans hlr))]
      · rfl

lemma deltaTotal_mul_deltaTotal :
    deltaTotal (T := T) (d := d) * deltaTotal = 0 := by
  have hdef : deltaTotal (T := T) (d := d) = ∑ r : Fin d, deltaElem r := by
    apply ext_val
    · intro i l
      rw [sum_pVal, deltaTotal_pVal]
      exact (Finset.sum_eq_zero fun r _ ↦ deltaElem_pVal r i l).symm
    · intro i l
      rw [sum_qVal, deltaTotal_qVal]
      by_cases h : i = l
      · subst h
        rw [if_pos rfl, Finset.sum_eq_single i]
        · simp [deltaElem_qVal]
        · intro r _ hri; simp [deltaElem_qVal, Ne.symm hri]
        · intro h'; exact absurd (Finset.mem_univ i) h'
      · rw [if_neg h]
        refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
        rw [deltaElem_qVal, if_neg (by rintro ⟨rfl, rfl⟩; exact h rfl)]
  rw [hdef, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun j _ ↦ deltaElem_mul_deltaElem i j

lemma idem_zero_mul_mul_idem_zero (a : LineAlg T d) :
    idem 0 * a * idem 0 = pureElem 0 0 (a.pure 0 0) := by
  apply ext_val
  · intro i l
    rw [mul_idem_pVal, pureElem_pVal]
    by_cases h : i = 0 ∧ l = 0
    · rcases h with ⟨rfl, rfl⟩
      rw [if_pos rfl, if_pos ⟨rfl, rfl⟩, idem_mul_pVal, if_pos rfl]
    · rw [if_neg h]
      split_ifs with hl
      · rw [idem_mul_pVal, if_neg (fun hi ↦ h ⟨hi, hl⟩)]
      · rfl
  · intro i l
    rw [mul_idem_qVal, pureElem_qVal, if_neg (Fin.succ_ne_zero l)]

end AlgIdentities

section LayerShiftAndTwoLayer

variable {k : Type u} [Field k] {T : DifferentialGradedAlgebra k} {d : ℕ}
variable [IsSupportedIn T d]

/-- On any `LineAlg T d`-module `M` concentrated at a single layer `j` with `deltaTotal = 0`,
`pureElem j j (T.d c)` acts by `0` for every `c ∈ T.grading (-1)`. -/
lemma pureElem_diag_d_smul_eq_zero {M : ModuleCat.{u} (LineAlg T d)} (j : Fin (d + 1))
    (hconc : ∀ y : M, idem (T := T) (d := d) j • y = y)
    (hdelta : ∀ y : M, deltaTotal (T := T) (d := d) • y = 0)
    (c : T.A) (hc : c ∈ T.grading (-1)) (y : M) :
    pureElem (T := T) (d := d) j j ⟨T.d c, by simpa using T.d_mem (-1) c hc⟩ • y = 0 := by
  revert hconc
  refine Fin.cases ?_ ?_ j
  · intro hconc
    have hkill : ∀ (m : Fin (d + 1)) (z : M), m ≠ 0 → idem (T := T) (d := d) m • z = 0 := by
      intro m z hm0
      rw [← hconc z, ← mul_smul, idem_mul_idem, if_neg hm0, zero_smul]
    by_cases hd : 0 < d
    · have hfac := deltaElem_zero_mul_pureElem_one_zero (T := T) (d := d) hd c hc
      rw [← hfac, mul_smul]
      have hne : (⟨1, by omega⟩ : Fin (d + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      have h0 : pureElem (T := T) (d := d) ⟨1, by omega⟩ 0 ⟨c, by simpa using hc⟩ • y = 0 := by
        rw [← idem_mul_pureElem, mul_smul]
        exact hkill ⟨1, by omega⟩ _ hne
      rw [h0, smul_zero]
    · have hc0 : c = 0 :=
        IsSupportedIn.eq_zero_of_lt (T := T) (d := d) (n := -1) (by omega) hc
      have hdc0 : T.d c = 0 := by rw [hc0, map_zero]
      have h0 : pureElem (T := T) (d := d) 0 0 ⟨T.d c, by simpa using T.d_mem (-1) c hc⟩ = 0 := by
        have : pureElem (T := T) (d := d) 0 0 ⟨T.d c, by simpa using T.d_mem (-1) c hc⟩ =
            pureElem 0 0 ⟨0, Submodule.zero_mem _⟩ := by
          congr 1; exact Subtype.ext hdc0
        rw [this, pureElem_diag_zero]
      rw [h0, zero_smul]
  · intro l hconc
    have hkill : ∀ (m : Fin (d + 1)) (z : M), m ≠ l.succ → idem (T := T) (d := d) m • z = 0 := by
      intro m z hml
      rw [← hconc z, ← mul_smul, idem_mul_idem, if_neg hml, zero_smul]
    have hdl : deltaElem (T := T) (d := d) l • y = 0 := by
      rw [← idem_mul_deltaTotal_castSucc, mul_smul, hdelta y, smul_zero]
    by_cases hlt : l.succ.val < d
    · let i : Fin d := ⟨l.succ.val, hlt⟩
      have hil : i.castSucc = l.succ := by ext; rfl
      have h1 := pureElem_subdiag_mul_deltaElem_lt (T := T) (d := d) l hlt c hc
      have h2 := deltaElem_mul_pureElem_subdiag (T := T) (d := d) i l hil
        ⟨c, by
          have hdeg : (l.val : ℤ) - (i.val : ℤ) = -1 := by simp [i]
          rw [hdeg]; exact hc⟩
      have hdiff0 : diffElem (T := T) (d := d) i l ⟨c, by
          have hdeg : (l.val : ℤ) - (i.val : ℤ) = -1 := by simp [i]
          rw [hdeg]; exact hc⟩ • y = 0 := by
        rw [← h2, mul_smul]
        have hne : i.succ ≠ l.succ := by
          intro h; have := congrArg Fin.val h; simp [i] at this
        have h0 : pureElem (T := T) (d := d) i.succ l.succ ⟨c, by
            have hdeg : (l.succ.val : ℤ) - (i.succ.val : ℤ) = -1 := by simp [i]
            rw [hdeg]; exact hc⟩ • y = 0 := by
          rw [← idem_mul_pureElem, mul_smul]
          exact hkill i.succ _ hne
        rw [h0, smul_zero]
      have hlhs : (pureElem (T := T) (d := d) l.succ l.castSucc ⟨c, by
          have hdeg : (l.castSucc.val : ℤ) - (l.succ.val : ℤ) = -1 := by simp
          rw [hdeg]; exact hc⟩ * deltaElem l) • y = 0 := by
        rw [mul_smul, hdl, smul_zero]
      rw [h1, sub_smul, hdiff0, zero_sub, neg_eq_zero, smul_assoc] at hlhs
      have hsq : sgn l.val * sgn l.val = (1 : ℤ) := by
        simp [sgn, ← mul_pow]
      have := congrArg (sgn l.val • ·) hlhs
      rw [smul_zero, ← mul_zsmul, hsq, one_zsmul] at this
      exact this
    · have hlast : l.succ.val = d := by omega
      have h1 := pureElem_subdiag_mul_deltaElem_last (T := T) (d := d) l hlast c hc
      have hlhs : (pureElem (T := T) (d := d) l.succ l.castSucc ⟨c, by
          have hdeg : (l.castSucc.val : ℤ) - (l.succ.val : ℤ) = -1 := by simp
          rw [hdeg]; exact hc⟩ * deltaElem l) • y = 0 := by
        rw [mul_smul, hdl, smul_zero]
      rw [h1, neg_smul, neg_eq_zero, smul_assoc] at hlhs
      have hsq : sgn l.val * sgn l.val = (1 : ℤ) := by
        simp [sgn, ← mul_pow]
      have := congrArg (sgn l.val • ·) hlhs
      rw [smul_zero, ← mul_zsmul, hsq, one_zsmul] at this
      exact this

lemma pureElem_diag_smul_eq_of_sub_inDiffRange {M : ModuleCat.{u} (LineAlg T d)}
    (j : Fin (d + 1))
    (hconc : ∀ y : M, idem (T := T) (d := d) j • y = y)
    (hdelta : ∀ y : M, deltaTotal (T := T) (d := d) • y = 0)
    (t₁ t₂ : T.grading ((j.val : ℤ) - (j.val : ℤ)))
    (h : InDiffRange T (t₁.1 - t₂.1)) (y : M) :
    pureElem (T := T) (d := d) j j t₁ • y = pureElem (T := T) (d := d) j j t₂ • y := by
  rcases h with ⟨c, hc, hce⟩
  have hsub : pureElem (T := T) (d := d) j j t₁ - pureElem (T := T) (d := d) j j t₂ =
      pureElem j j ⟨T.d c, by simpa using T.d_mem (-1) c hc⟩ := by
    apply ext_val
    · intro r s
      change (pureElem j j t₁).pVal r s - (pureElem j j t₂).pVal r s = _
      rw [pureElem_pVal, pureElem_pVal, pureElem_pVal]
      split_ifs
      · exact hce.symm
      · simp
    · intro r s
      change (pureElem j j t₁).qVal r s - (pureElem j j t₂).qVal r s = _
      simp [pureElem_qVal]
  have h0 : (pureElem (T := T) (d := d) j j t₁ - pureElem (T := T) (d := d) j j t₂) • y = 0 := by
    rw [hsub]
    exact pureElem_diag_d_smul_eq_zero j hconc hdelta c hc y
  rw [sub_smul] at h0
  exact sub_eq_zero.mp h0

/-- On any layer-`0` module `S₀`, `deltaTotal • y = 0`. -/
lemma isLayerZero_deltaTotal_smul {S₀ : ModuleCat.{u} (LineAlg T d)} (hS₀ : IsLayerZero S₀)
    (y : S₀) : deltaTotal (T := T) (d := d) • y = 0 := by
  rw [← hS₀ y, ← mul_smul, deltaTotal_mul_idem_zero, zero_smul]

/-- Helper for `algebraMap k (LineAlg T d) c`: diagonal `pVal` gives `c • 1`, `qVal` gives `0`. -/
private lemma pureElem_zero_algebraMap_diag (c : k) (j : Fin (d + 1)) :
    pureElem (T := T) (d := d) 0 0
      ⟨(algebraMap k (LineAlg T d) c).pVal j j,
        by simpa using ((algebraMap k (LineAlg T d) c).pure j j).2⟩ =
    algebraMap k (LineAlg T d) c * idem 0 := by
  have halg : ∀ p q : Fin (d + 1),
      (algebraMap k (LineAlg T d) c).pVal p q = if p = q then c • (1 : T.A) else 0 :=
    fun p q ↦ by
      change (c • LineAlg.one (T := T) (d := d)).pVal p q = _
      rw [smul_pVal, one_pVal]; split_ifs <;> simp
  apply ext_val
  · intro a b
    rw [mul_idem_pVal, pureElem_pVal]
    change (if a = 0 ∧ b = 0 then (algebraMap k (LineAlg T d) c).pVal j j else 0) = _
    rw [halg j j, if_pos rfl]
    by_cases hb : b = 0
    · subst hb; rw [if_pos rfl, halg a 0]; by_cases ha : a = 0 <;> simp [ha]
    · rw [if_neg hb, if_neg (fun h ↦ hb h.2)]
  · intro a b
    rw [mul_idem_qVal, pureElem_qVal, if_neg (Fin.succ_ne_zero b)]

private lemma pureElem_zero_algebraMap_qVal (c : k) (r : Fin d) :
    pureElem (T := T) (d := d) 0 0
      ⟨(algebraMap k (LineAlg T d) c).qVal r r,
        by simpa using ((algebraMap k (LineAlg T d) c).diff r r).2⟩ = 0 := by
  apply ext_val
  · intro a b
    rw [pureElem_pVal, zero_pVal]
    have hq : (algebraMap k (LineAlg T d) c).qVal r r = 0 := by
      change (c • LineAlg.one (T := T) (d := d)).qVal r r = 0
      simp [smul_qVal, one_qVal]
    simp [hq]
  · intro a b; rw [pureElem_qVal, zero_qVal]

/-- Carrier for the shifted layer-`j` module associated to a layer-`0` module `S₀`. -/
structure LayerShiftCarrier (S₀ : ModuleCat.{u} (LineAlg T d)) (j : Fin (d + 1)) where
  val : S₀

instance (S₀ : ModuleCat.{u} (LineAlg T d)) (j : Fin (d + 1)) :
    AddCommGroup (LayerShiftCarrier S₀ j) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := congrArg LayerShiftCarrier.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg LayerShiftCarrier.mk (zero_add a.val)
  add_zero a := congrArg LayerShiftCarrier.mk (add_zero a.val)
  nsmul_zero a := congrArg LayerShiftCarrier.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg LayerShiftCarrier.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg LayerShiftCarrier.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg LayerShiftCarrier.mk (by
    change (Int.ofNat (n + 1)) • a.val = (Int.ofNat n) • a.val + a.val
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := congrArg LayerShiftCarrier.mk (by
    change (Int.negSucc n) • a.val = -((Int.ofNat (n + 1)) • a.val)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  neg_add_cancel a := congrArg LayerShiftCarrier.mk (neg_add_cancel a.val)
  add_comm a b := congrArg LayerShiftCarrier.mk (add_comm a.val b.val)

/-- Left `LineAlg T d`-module structure on `LayerShiftCarrier S₀ j`: `a` acts via
`pureElem (T := T) (d := d) 0 0 (a.pure j j)`. -/
def layerShiftModule (S₀ : ModuleCat.{u} (LineAlg T d)) (hS₀ : IsLayerZero S₀)
    (j : Fin (d + 1)) : Module (LineAlg T d) (LayerShiftCarrier S₀ j) where
  smul a x := ⟨pureElem (T := T) (d := d) 0 0 ⟨a.pVal j j, by simpa using (a.pure j j).2⟩ • x.val⟩
  one_smul x := by
    apply congrArg LayerShiftCarrier.mk
    have h1 : pureElem (T := T) (d := d) 0 0
        ⟨(1 : LineAlg T d).pVal j j, by simpa using ((1 : LineAlg T d).pure j j).2⟩ = idem 0 := by
      have hp : (1 : LineAlg T d).pVal j j = 1 := by simp [one_pVal]
      have : pureElem (T := T) (d := d) 0 0
          ⟨(1 : LineAlg T d).pVal j j, by simpa using ((1 : LineAlg T d).pure j j).2⟩ =
          pureElem (T := T) (d := d) 0 0 ⟨1, by simpa using SetLike.one_mem_graded T.grading⟩ := by
        congr 1; exact Subtype.ext hp
      rw [this, pureElem_diag_one]
    rw [h1, hS₀ x.val]
  mul_smul a b x := by
    apply congrArg LayerShiftCarrier.mk
    change pureElem (T := T) (d := d) 0 0 ⟨(a * b).pVal j j, _⟩ • x.val =
      pureElem (T := T) (d := d) 0 0 ⟨a.pVal j j, _⟩ •
        (pureElem (T := T) (d := d) 0 0 ⟨b.pVal j j, _⟩ • x.val)
    rw [← mul_smul, pureElem_diag_mul 0 (a.pVal j j) (b.pVal j j)
      (by simpa using (a.pure j j).2) (by simpa using (b.pure j j).2)]
    exact pureElem_diag_smul_eq_of_sub_inDiffRange 0 hS₀
      (isLayerZero_deltaTotal_smul hS₀) _ _ (mul_pVal_diag_sub_inDiffRange a b j) x.val
  smul_zero a := congrArg LayerShiftCarrier.mk (smul_zero _)
  smul_add a x y := congrArg LayerShiftCarrier.mk (smul_add _ x.val y.val)
  add_smul a b x := by
    apply congrArg LayerShiftCarrier.mk
    change pureElem (T := T) (d := d) 0 0 ⟨(a + b).pVal j j, _⟩ • x.val =
      pureElem (T := T) (d := d) 0 0 ⟨a.pVal j j, _⟩ • x.val + pureElem (T := T) (d := d) 0 0 ⟨b.pVal j j, _⟩ • x.val
    have hadd : pureElem (T := T) (d := d) 0 0
        ⟨(a + b).pVal j j, by simpa using ((a + b).pure j j).2⟩ =
        pureElem (T := T) (d := d) 0 0 ⟨a.pVal j j, by simpa using (a.pure j j).2⟩ +
        pureElem (T := T) (d := d) 0 0 ⟨b.pVal j j, by simpa using (b.pure j j).2⟩ :=
      pureElem_diag_add 0 (a.pVal j j) (b.pVal j j)
        (by simpa using (a.pure j j).2) (by simpa using (b.pure j j).2)
    rw [hadd, add_smul]
  zero_smul x := by
    apply congrArg LayerShiftCarrier.mk
    change pureElem (T := T) (d := d) 0 0 ⟨(0 : LineAlg T d).pVal j j, _⟩ • x.val = 0
    have h0 : pureElem (T := T) (d := d) 0 0
        ⟨(0 : LineAlg T d).pVal j j, by simpa using ((0 : LineAlg T d).pure j j).2⟩ = 0 :=
      pureElem_diag_zero 0
    rw [h0, zero_smul]

/-- The shifted layer-`j` module `layerShift S₀ hS₀ j` in `ModuleCat (LineAlg T d)`. -/
def layerShift (S₀ : ModuleCat.{u} (LineAlg T d)) (hS₀ : IsLayerZero S₀) (j : Fin (d + 1)) :
    ModuleCat.{u} (LineAlg T d) :=
  @ModuleCat.of (LineAlg T d) _ (LayerShiftCarrier S₀ j) _ (layerShiftModule S₀ hS₀ j)

lemma layerShift_isFiniteDim (S₀ : ModuleCat.{u} (LineAlg T d)) (hS₀ : IsLayerZero S₀)
    (hfin : IsFiniteDimMod S₀) (j : Fin (d + 1)) :
    IsFiniteDimMod (layerShift S₀ hS₀ j) := by
  letI : Module k S₀ := Module.compHom S₀ (algebraMap k (LineAlg T d))
  letI : Module k (layerShift S₀ hS₀ j) :=
    Module.compHom (layerShift S₀ hS₀ j) (algebraMap k (LineAlg T d))
  have : Module.Finite k S₀ := hfin
  let e : S₀ ≃ₗ[k] layerShift S₀ hS₀ j :=
    { toFun := LayerShiftCarrier.mk
      invFun := LayerShiftCarrier.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ by
        apply congrArg LayerShiftCarrier.mk
        change algebraMap k (LineAlg T d) c • x =
          pureElem (T := T) (d := d) 0 0 ⟨(algebraMap k (LineAlg T d) c).pVal j j, _⟩ • x
        rw [pureElem_zero_algebraMap_diag c j, mul_smul, hS₀ x] }
  exact Module.Finite.equiv e

/-- `layerShift S₀ hS₀ 0` is isomorphic to `S₀`. -/
def layerShiftZeroIso (S₀ : ModuleCat.{u} (LineAlg T d)) (hS₀ : IsLayerZero S₀) :
    layerShift S₀ hS₀ 0 ≅ S₀ :=
  letI : Module (LineAlg T d) (LayerShiftCarrier S₀ 0) := layerShiftModule S₀ hS₀ 0
  { hom := ModuleCat.ofHom
      { toFun := LayerShiftCarrier.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun a x ↦ by
          change pureElem (T := T) (d := d) 0 0 ⟨a.pVal 0 0, _⟩ • x.val = a • x.val
          have h0 : pureElem (T := T) (d := d) 0 0 ⟨a.pVal 0 0, by simpa using (a.pure 0 0).2⟩ =
              idem 0 * a * idem 0 := (idem_zero_mul_mul_idem_zero a).symm
          rw [h0, mul_smul, mul_smul, hS₀ x.val, hS₀ (a • x.val)] }
    inv := ModuleCat.ofHom
      { toFun := LayerShiftCarrier.mk
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun a x ↦ by
          apply congrArg LayerShiftCarrier.mk
          change a • x = pureElem (T := T) (d := d) 0 0 ⟨a.pVal 0 0, _⟩ • x
          have h0 : pureElem (T := T) (d := d) 0 0 ⟨a.pVal 0 0, by simpa using (a.pure 0 0).2⟩ =
              idem 0 * a * idem 0 := (idem_zero_mul_mul_idem_zero a).symm
          rw [h0, mul_smul, mul_smul, hS₀ x, hS₀ (a • x)] }
    hom_inv_id := by ext x; rfl
    inv_hom_id := by ext x; rfl }

/-- Carrier for the two-layer acyclic module `twoLayerAcyclic S₀ hS₀ r` (`r : Fin d`). -/
structure TwoLayerCarrier (S₀ : ModuleCat.{u} (LineAlg T d)) (r : Fin d) where
  fst : S₀
  snd : S₀

instance (S₀ : ModuleCat.{u} (LineAlg T d)) (r : Fin d) :
    AddCommGroup (TwoLayerCarrier S₀ r) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.fst, -x.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc a b c := congrArg₂ TwoLayerCarrier.mk (add_assoc a.fst b.fst c.fst) (add_assoc a.snd b.snd c.snd)
  zero_add a := congrArg₂ TwoLayerCarrier.mk (zero_add a.fst) (zero_add a.snd)
  add_zero a := congrArg₂ TwoLayerCarrier.mk (add_zero a.fst) (add_zero a.snd)
  nsmul_zero a := congrArg₂ TwoLayerCarrier.mk (zero_nsmul a.fst) (zero_nsmul a.snd)
  nsmul_succ n a := congrArg₂ TwoLayerCarrier.mk (succ_nsmul a.fst n) (succ_nsmul a.snd n)
  zsmul_zero' a := congrArg₂ TwoLayerCarrier.mk (zero_zsmul a.fst) (zero_zsmul a.snd)
  zsmul_succ' n a := congrArg₂ TwoLayerCarrier.mk
    (by change (Int.ofNat (n + 1)) • a.fst = (Int.ofNat n) • a.fst + a.fst
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    (by change (Int.ofNat (n + 1)) • a.snd = (Int.ofNat n) • a.snd + a.snd
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := congrArg₂ TwoLayerCarrier.mk
    (by change (Int.negSucc n) • a.fst = -((Int.ofNat (n + 1)) • a.fst)
        rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
    (by change (Int.negSucc n) • a.snd = -((Int.ofNat (n + 1)) • a.snd)
        rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  neg_add_cancel a := congrArg₂ TwoLayerCarrier.mk (neg_add_cancel a.fst) (neg_add_cancel a.snd)
  add_comm a b := congrArg₂ TwoLayerCarrier.mk (add_comm a.fst b.fst) (add_comm a.snd b.snd)

/-- Left `LineAlg T d`-module structure on `TwoLayerCarrier S₀ r` (Claim 115 §2). -/
def twoLayerModule (S₀ : ModuleCat.{u} (LineAlg T d)) (hS₀ : IsLayerZero S₀) (r : Fin d) :
    Module (LineAlg T d) (TwoLayerCarrier S₀ r) where
  smul a x :=
    ⟨pureElem (T := T) (d := d) 0 0 ⟨a.pVal r.castSucc r.castSucc, by simpa using (a.pure r.castSucc r.castSucc).2⟩ • x.fst +
      pureElem (T := T) (d := d) 0 0 ⟨a.qVal r r, by simpa using (a.diff r r).2⟩ • x.snd,
     pureElem (T := T) (d := d) 0 0 ⟨a.pVal r.succ r.succ, by simpa using (a.pure r.succ r.succ).2⟩ • x.snd⟩
  one_smul x := by
    have h1 : ∀ j : Fin (d + 1), pureElem (T := T) (d := d) 0 0
        ⟨(1 : LineAlg T d).pVal j j, by simpa using ((1 : LineAlg T d).pure j j).2⟩ = idem 0 := by
      intro j
      have hp : (1 : LineAlg T d).pVal j j = 1 := by simp [one_pVal]
      have : pureElem (T := T) (d := d) 0 0
          ⟨(1 : LineAlg T d).pVal j j, by simpa using ((1 : LineAlg T d).pure j j).2⟩ =
          pureElem (T := T) (d := d) 0 0 ⟨1, by simpa using SetLike.one_mem_graded T.grading⟩ := by
        congr 1; exact Subtype.ext hp
      rw [this, pureElem_diag_one]
    have hq0 : pureElem (T := T) (d := d) 0 0
        ⟨(1 : LineAlg T d).qVal r r, by simpa using ((1 : LineAlg T d).diff r r).2⟩ = 0 := by
      have hq : (1 : LineAlg T d).qVal r r = 0 := by simp [one_qVal]
      have : pureElem (T := T) (d := d) 0 0
          ⟨(1 : LineAlg T d).qVal r r, by simpa using ((1 : LineAlg T d).diff r r).2⟩ =
          pureElem (T := T) (d := d) 0 0 ⟨0, Submodule.zero_mem _⟩ :=
        congrArg (pureElem (T := T) (d := d) 0 0) (Subtype.ext hq)
      rw [this, pureElem_diag_zero]
    cases x with | mk u v =>
    change TwoLayerCarrier.mk _ _ = TwoLayerCarrier.mk u v
    rw [h1 r.castSucc, h1 r.succ, hq0, zero_smul, add_zero, hS₀ u, hS₀ v]
  mul_smul a b x := by
    cases x with | mk u v =>
    change TwoLayerCarrier.mk
        (pureElem (T := T) (d := d) 0 0 ⟨(a * b).pVal r.castSucc r.castSucc, _⟩ • u +
         pureElem (T := T) (d := d) 0 0 ⟨(a * b).qVal r r, _⟩ • v)
        (pureElem (T := T) (d := d) 0 0 ⟨(a * b).pVal r.succ r.succ, _⟩ • v) =
      TwoLayerCarrier.mk
        (pureElem (T := T) (d := d) 0 0 ⟨a.pVal r.castSucc r.castSucc, _⟩ •
          (pureElem (T := T) (d := d) 0 0 ⟨b.pVal r.castSucc r.castSucc, _⟩ • u +
           pureElem (T := T) (d := d) 0 0 ⟨b.qVal r r, _⟩ • v) +
         pureElem (T := T) (d := d) 0 0 ⟨a.qVal r r, _⟩ •
          (pureElem (T := T) (d := d) 0 0 ⟨b.pVal r.succ r.succ, _⟩ • v))
        (pureElem (T := T) (d := d) 0 0 ⟨a.pVal r.succ r.succ, _⟩ •
          (pureElem (T := T) (d := d) 0 0 ⟨b.pVal r.succ r.succ, _⟩ • v))
    have ha_c : a.pVal r.castSucc r.castSucc ∈ T.grading 0 := by simpa using (a.pure r.castSucc r.castSucc).2
    have hb_c : b.pVal r.castSucc r.castSucc ∈ T.grading 0 := by simpa using (b.pure r.castSucc r.castSucc).2
    have ha_s : a.pVal r.succ r.succ ∈ T.grading 0 := by simpa using (a.pure r.succ r.succ).2
    have hb_s : b.pVal r.succ r.succ ∈ T.grading 0 := by simpa using (b.pure r.succ r.succ).2
    have ha_q : a.qVal r r ∈ T.grading 0 := by simpa using (a.diff r r).2
    have hb_q : b.qVal r r ∈ T.grading 0 := by simpa using (b.diff r r).2
    have hm1 : b.qVal r r * a.pVal r.castSucc r.castSucc ∈ T.grading 0 := by
      simpa using SetLike.mul_mem_graded hb_q ha_c
    have hm2 : b.pVal r.succ r.succ * a.qVal r r ∈ T.grading 0 := by
      simpa using SetLike.mul_mem_graded hb_s ha_q
    simp only [TwoLayerCarrier.mk.injEq]
    constructor
    · rw [smul_add, ← mul_smul, ← mul_smul, ← mul_smul]
      have hfst : pureElem (T := T) (d := d) 0 0
          ⟨(a * b).pVal r.castSucc r.castSucc, by simpa using ((a * b).pure r.castSucc r.castSucc).2⟩ • u =
          (pureElem (T := T) (d := d) 0 0 ⟨a.pVal r.castSucc r.castSucc, by simpa using ha_c⟩ *
           pureElem (T := T) (d := d) 0 0 ⟨b.pVal r.castSucc r.castSucc, by simpa using hb_c⟩) • u := by
        rw [pureElem_diag_mul 0 _ _ ha_c hb_c]
        exact pureElem_diag_smul_eq_of_sub_inDiffRange 0 hS₀
          (isLayerZero_deltaTotal_smul hS₀) _ _ (mul_pVal_diag_sub_inDiffRange a b r.castSucc) u
      have hsnd : pureElem (T := T) (d := d) 0 0
          ⟨(a * b).qVal r r, by simpa using ((a * b).diff r r).2⟩ • v =
          (pureElem (T := T) (d := d) 0 0 ⟨a.pVal r.castSucc r.castSucc, by simpa using ha_c⟩ *
           pureElem (T := T) (d := d) 0 0 ⟨b.qVal r r, by simpa using hb_q⟩) • v +
          (pureElem (T := T) (d := d) 0 0 ⟨a.qVal r r, by simpa using ha_q⟩ *
           pureElem (T := T) (d := d) 0 0 ⟨b.pVal r.succ r.succ, by simpa using hb_s⟩) • v := by
        rw [pureElem_diag_mul 0 _ _ ha_c hb_q, pureElem_diag_mul 0 _ _ ha_q hb_s,
            ← add_smul, ← pureElem_diag_add 0 _ _ hm1 hm2]
        have hcomm : pureElem (T := T) (d := d) 0 0
            ⟨b.qVal r r * a.pVal r.castSucc r.castSucc + b.pVal r.succ r.succ * a.qVal r r,
              by simpa using Submodule.add_mem _ hm1 hm2⟩ =
            pureElem (T := T) (d := d) 0 0
            ⟨b.pVal r.succ r.succ * a.qVal r r + b.qVal r r * a.pVal r.castSucc r.castSucc,
              by simpa using Submodule.add_mem _ hm2 hm1⟩ := by
          congr 1; exact Subtype.ext (add_comm _ _)
        rw [hcomm]
        exact pureElem_diag_smul_eq_of_sub_inDiffRange 0 hS₀
          (isLayerZero_deltaTotal_smul hS₀) _ _ (mul_qVal_diag_sub_inDiffRange a b r) v
      rw [hfst, hsnd, add_assoc]
    · rw [← mul_smul, pureElem_diag_mul 0 _ _ ha_s hb_s]
      exact pureElem_diag_smul_eq_of_sub_inDiffRange 0 hS₀
        (isLayerZero_deltaTotal_smul hS₀) _ _ (mul_pVal_diag_sub_inDiffRange a b r.succ) v
  smul_zero a := by
    change TwoLayerCarrier.mk
        (pureElem (T := T) (d := d) 0 0 _ • (0 : S₀) + pureElem (T := T) (d := d) 0 0 _ • (0 : S₀))
        (pureElem (T := T) (d := d) 0 0 _ • (0 : S₀)) =
      TwoLayerCarrier.mk 0 0
    simp
  smul_add a x y := by
    cases x with | mk u₁ v₁ =>
    cases y with | mk u₂ v₂ =>
    change TwoLayerCarrier.mk
        (pureElem (T := T) (d := d) 0 0 _ • (u₁ + u₂) + pureElem (T := T) (d := d) 0 0 _ • (v₁ + v₂))
        (pureElem (T := T) (d := d) 0 0 _ • (v₁ + v₂)) =
      TwoLayerCarrier.mk
        ((pureElem (T := T) (d := d) 0 0 _ • u₁ + pureElem (T := T) (d := d) 0 0 _ • v₁) +
         (pureElem (T := T) (d := d) 0 0 _ • u₂ + pureElem (T := T) (d := d) 0 0 _ • v₂))
        (pureElem (T := T) (d := d) 0 0 _ • v₁ + pureElem (T := T) (d := d) 0 0 _ • v₂)
    simp only [TwoLayerCarrier.mk.injEq, smul_add]
    exact ⟨by abel, trivial⟩
  add_smul a b x := by
    cases x with | mk u v =>
    change TwoLayerCarrier.mk
        (pureElem (T := T) (d := d) 0 0 ⟨(a + b).pVal r.castSucc r.castSucc, _⟩ • u +
         pureElem (T := T) (d := d) 0 0 ⟨(a + b).qVal r r, _⟩ • v)
        (pureElem (T := T) (d := d) 0 0 ⟨(a + b).pVal r.succ r.succ, _⟩ • v) =
      TwoLayerCarrier.mk
        ((pureElem (T := T) (d := d) 0 0 ⟨a.pVal r.castSucc r.castSucc, _⟩ • u +
          pureElem (T := T) (d := d) 0 0 ⟨a.qVal r r, _⟩ • v) +
         (pureElem (T := T) (d := d) 0 0 ⟨b.pVal r.castSucc r.castSucc, _⟩ • u +
          pureElem (T := T) (d := d) 0 0 ⟨b.qVal r r, _⟩ • v))
        (pureElem (T := T) (d := d) 0 0 ⟨a.pVal r.succ r.succ, _⟩ • v +
         pureElem (T := T) (d := d) 0 0 ⟨b.pVal r.succ r.succ, _⟩ • v)
    simp only [TwoLayerCarrier.mk.injEq]
    constructor
    · rw [show pureElem (T := T) (d := d) 0 0
            ⟨(a + b).pVal r.castSucc r.castSucc, by simpa using ((a + b).pure r.castSucc r.castSucc).2⟩ =
            pureElem (T := T) (d := d) 0 0 ⟨a.pVal r.castSucc r.castSucc, by simpa using (a.pure r.castSucc r.castSucc).2⟩ +
            pureElem (T := T) (d := d) 0 0 ⟨b.pVal r.castSucc r.castSucc, by simpa using (b.pure r.castSucc r.castSucc).2⟩ from
          pureElem_diag_add 0 _ _ (by simpa using (a.pure r.castSucc r.castSucc).2)
            (by simpa using (b.pure r.castSucc r.castSucc).2),
          show pureElem (T := T) (d := d) 0 0
            ⟨(a + b).qVal r r, by simpa using ((a + b).diff r r).2⟩ =
            pureElem (T := T) (d := d) 0 0 ⟨a.qVal r r, by simpa using (a.diff r r).2⟩ +
            pureElem (T := T) (d := d) 0 0 ⟨b.qVal r r, by simpa using (b.diff r r).2⟩ from
          pureElem_diag_add 0 _ _ (by simpa using (a.diff r r).2) (by simpa using (b.diff r r).2),
          add_smul, add_smul]
      abel
    · rw [show pureElem (T := T) (d := d) 0 0
            ⟨(a + b).pVal r.succ r.succ, by simpa using ((a + b).pure r.succ r.succ).2⟩ =
            pureElem (T := T) (d := d) 0 0 ⟨a.pVal r.succ r.succ, by simpa using (a.pure r.succ r.succ).2⟩ +
            pureElem (T := T) (d := d) 0 0 ⟨b.pVal r.succ r.succ, by simpa using (b.pure r.succ r.succ).2⟩ from
          pureElem_diag_add 0 _ _ (by simpa using (a.pure r.succ r.succ).2)
            (by simpa using (b.pure r.succ r.succ).2),
          add_smul]
  zero_smul x := by
    cases x
    change TwoLayerCarrier.mk _ _ = TwoLayerCarrier.mk 0 0
    simp only [TwoLayerCarrier.mk.injEq]
    constructor
    · change pureElem (T := T) (d := d) 0 0 ⟨0, _⟩ • _ + pureElem (T := T) (d := d) 0 0 ⟨0, _⟩ • _ = 0
      rw [pureElem_diag_zero, zero_smul, zero_smul, add_zero]
    · change pureElem (T := T) (d := d) 0 0 ⟨0, _⟩ • _ = 0
      rw [pureElem_diag_zero, zero_smul]

/-- The two-layer acyclic module `twoLayerAcyclic S₀ hS₀ r` in `ModuleCat (LineAlg T d)`. -/
def twoLayerAcyclic (S₀ : ModuleCat.{u} (LineAlg T d)) (hS₀ : IsLayerZero S₀) (r : Fin d) :
    ModuleCat.{u} (LineAlg T d) :=
  @ModuleCat.of (LineAlg T d) _ (TwoLayerCarrier S₀ r) _ (twoLayerModule S₀ hS₀ r)

lemma twoLayerAcyclic_isFiniteDim (S₀ : ModuleCat.{u} (LineAlg T d)) (hS₀ : IsLayerZero S₀)
    (hfin : IsFiniteDimMod S₀) (r : Fin d) :
    IsFiniteDimMod (twoLayerAcyclic S₀ hS₀ r) := by
  letI : Module k S₀ := Module.compHom S₀ (algebraMap k (LineAlg T d))
  letI : Module k (twoLayerAcyclic S₀ hS₀ r) :=
    Module.compHom (twoLayerAcyclic S₀ hS₀ r) (algebraMap k (LineAlg T d))
  have : Module.Finite k S₀ := hfin
  let e : (S₀ × S₀) ≃ₗ[k] twoLayerAcyclic S₀ hS₀ r :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.fst, x.snd)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c p ↦ by
        rcases p with ⟨u, v⟩
        change TwoLayerCarrier.mk (algebraMap k (LineAlg T d) c • u)
            (algebraMap k (LineAlg T d) c • v) =
          TwoLayerCarrier.mk
            (pureElem (T := T) (d := d) 0 0 ⟨(algebraMap k (LineAlg T d) c).pVal r.castSucc r.castSucc, _⟩ • u +
             pureElem (T := T) (d := d) 0 0 ⟨(algebraMap k (LineAlg T d) c).qVal r r, _⟩ • v)
            (pureElem (T := T) (d := d) 0 0 ⟨(algebraMap k (LineAlg T d) c).pVal r.succ r.succ, _⟩ • v)
        rw [pureElem_zero_algebraMap_diag c r.castSucc, pureElem_zero_algebraMap_diag c r.succ,
          pureElem_zero_algebraMap_qVal c r, zero_smul, add_zero, mul_smul, mul_smul, hS₀ u, hS₀ v] }
  exact Module.Finite.equiv e

/-- `twoLayerAcyclic S₀ hS₀ r` is acyclic, witnessed by the explicit degree-`-1` contracting
homotopy `(u, v) ↦ (0, u)`. -/
lemma isAcyclicMod_twoLayerAcyclic (S₀ : ModuleCat.{u} (LineAlg T d)) (hS₀ : IsLayerZero S₀)
    (r : Fin d) :
    IsAcyclicMod (twoLayerAcyclic S₀ hS₀ r) := by
  let M := twoLayerAcyclic S₀ hS₀ r
  have hdelta : ∀ x : M, deltaTotal (T := T) (d := d) • x = ⟨x.snd, 0⟩ := by
    intro x
    change TwoLayerCarrier.mk _ _ = TwoLayerCarrier.mk x.snd 0
    have hp0 : ∀ j : Fin (d + 1), pureElem (T := T) (d := d) 0 0
        ⟨(deltaTotal (T := T) (d := d)).pVal j j, by simpa using (deltaTotal.pure j j).2⟩ = 0 := by
      intro j
      have : pureElem (T := T) (d := d) 0 0
          ⟨(deltaTotal (T := T) (d := d)).pVal j j, by simpa using (deltaTotal.pure j j).2⟩ =
          pureElem (T := T) (d := d) 0 0 ⟨0, Submodule.zero_mem _⟩ := by
        congr 1; exact Subtype.ext (deltaTotal_pVal j j)
      rw [this, pureElem_diag_zero]
    have hq1 : pureElem (T := T) (d := d) 0 0
        ⟨(deltaTotal (T := T) (d := d)).qVal r r, by simpa using (deltaTotal.diff r r).2⟩ = idem 0 := by
      have : pureElem (T := T) (d := d) 0 0
          ⟨(deltaTotal (T := T) (d := d)).qVal r r, by simpa using (deltaTotal.diff r r).2⟩ =
          pureElem (T := T) (d := d) 0 0 ⟨1, by simpa using SetLike.one_mem_graded T.grading⟩ := by
        congr 1; exact Subtype.ext (by simp [deltaTotal_qVal])
      rw [this, pureElem_diag_one]
    rw [hp0 r.castSucc, hp0 r.succ, hq1, zero_smul, zero_smul, zero_add, hS₀]
  have hidem : ∀ (j : Fin (d + 1)) (x : M),
      idem (T := T) (d := d) j • x =
        ⟨if j = r.castSucc then x.fst else 0, if j = r.succ then x.snd else 0⟩ := by
    intro j x
    change TwoLayerCarrier.mk _ _ = _
    have hq0 : pureElem (T := T) (d := d) 0 0
        ⟨(idem (T := T) (d := d) j).qVal r r, by simpa using ((idem j).diff r r).2⟩ = 0 := by
      have : pureElem (T := T) (d := d) 0 0
          ⟨(idem (T := T) (d := d) j).qVal r r, by simpa using ((idem j).diff r r).2⟩ =
          pureElem (T := T) (d := d) 0 0 ⟨0, Submodule.zero_mem _⟩ :=
        congrArg (pureElem (T := T) (d := d) 0 0) (Subtype.ext (idem_qVal j r r))
      rw [this, pureElem_diag_zero]
    have hpj : ∀ l : Fin (d + 1), pureElem (T := T) (d := d) 0 0
        ⟨(idem (T := T) (d := d) j).pVal l l, by simpa using ((idem j).pure l l).2⟩ =
        if j = l then idem 0 else 0 := by
      intro l
      by_cases hjl : j = l
      · rw [if_pos hjl]
        have hp : (idem (T := T) (d := d) j).pVal l l = 1 := by
          rw [idem_pVal, if_pos ⟨hjl.symm, hjl.symm⟩]
        have : pureElem (T := T) (d := d) 0 0
            ⟨(idem (T := T) (d := d) j).pVal l l, by simpa using ((idem j).pure l l).2⟩ =
            pureElem (T := T) (d := d) 0 0 ⟨1, by simpa using SetLike.one_mem_graded T.grading⟩ :=
          congrArg (pureElem (T := T) (d := d) 0 0) (Subtype.ext hp)
        rw [this, pureElem_diag_one]
      · rw [if_neg hjl]
        have hp : (idem (T := T) (d := d) j).pVal l l = 0 := by
          rw [idem_pVal, if_neg (fun h ↦ hjl h.1.symm)]
        have : pureElem (T := T) (d := d) 0 0
            ⟨(idem (T := T) (d := d) j).pVal l l, by simpa using ((idem j).pure l l).2⟩ =
            pureElem (T := T) (d := d) 0 0 ⟨0, Submodule.zero_mem _⟩ :=
          congrArg (pureElem (T := T) (d := d) 0 0) (Subtype.ext hp)
        rw [this, pureElem_diag_zero]
    rw [hq0, zero_smul, add_zero, hpj r.castSucc, hpj r.succ]
    simp only [TwoLayerCarrier.mk.injEq]
    constructor
    · by_cases hj : j = r.castSucc
      · rw [if_pos hj, if_pos hj, hS₀]
      · rw [if_neg hj, if_neg hj, zero_smul]
    · by_cases hj : j = r.succ
      · rw [if_pos hj, if_pos hj, hS₀]
      · rw [if_neg hj, if_neg hj, zero_smul]
  let h : (toDG M).M →ₗ[k] (toDG M).M :=
    { toFun := fun x ↦ ⟨⟨0, x.val.fst⟩⟩
      map_add' := fun _ _ ↦ ToDG.ext (congrArg₂ TwoLayerCarrier.mk (add_zero 0).symm rfl)
      map_smul' := fun c x ↦ by
        apply ToDG.ext
        change TwoLayerCarrier.mk 0
            (pureElem (T := T) (d := d) 0 0 ⟨(algebraMap k (LineAlg T d) c).pVal r.castSucc r.castSucc, _⟩ • x.val.fst +
             pureElem (T := T) (d := d) 0 0 ⟨(algebraMap k (LineAlg T d) c).qVal r r, _⟩ • x.val.snd) =
          TwoLayerCarrier.mk
            (pureElem (T := T) (d := d) 0 0 ⟨(algebraMap k (LineAlg T d) c).pVal r.castSucc r.castSucc, _⟩ • (0 : S₀) +
             pureElem (T := T) (d := d) 0 0 ⟨(algebraMap k (LineAlg T d) c).qVal r r, _⟩ • x.val.fst)
            (pureElem (T := T) (d := d) 0 0 ⟨(algebraMap k (LineAlg T d) c).pVal r.succ r.succ, _⟩ • x.val.fst)
        rw [pureElem_zero_algebraMap_diag c r.castSucc, pureElem_zero_algebraMap_diag c r.succ,
          pureElem_zero_algebraMap_qVal c r, zero_smul, zero_smul, smul_zero, add_zero, add_zero] }
  refine isAcyclicMod_of_contracting_homotopy h ?_ ?_
  · intro n x hx
    change x ∈ ToDG.grading (T := T) (d := d) (M := M) n at hx
    change h x ∈ ToDG.grading (T := T) (d := d) (M := M) (n - 1)
    by_cases hn : -(d : ℤ) ≤ n ∧ n ≤ 0
    · let j : Fin (d + 1) := ⟨(-n).toNat, by omega⟩
      have hjx : idem (T := T) (d := d) j • x.val = x.val := by
        have hx' : idem (T := T) (d := d) j • x = x := by
          simp only [ToDG.grading, dif_pos hn] at hx; exact hx
        exact congrArg ToDG.val hx'
      rw [hidem j x.val] at hjx
      by_cases hjr : j = r.castSucc
      · have hnr : (-n).toNat = r.val := by
          have := congrArg Fin.val hjr; simpa [j] using this
        have hn1 : -(d : ℤ) ≤ n - 1 ∧ n - 1 ≤ 0 := by omega
        have hidx : (⟨(-(n - 1)).toNat, by omega⟩ : Fin (d + 1)) = r.succ := by
          ext; simp; omega
        simp only [ToDG.grading, dif_pos hn1, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_setOf_eq, hidx]
        apply ToDG.ext
        change idem (T := T) (d := d) r.succ • (h x).val = (h x).val
        rw [hidem r.succ (h x).val]
        have hne : r.succ ≠ r.castSucc := by intro h'; have := congrArg Fin.val h'; simp at this
        simp [h, hne]; rfl
      · have hfst0 : x.val.fst = 0 := by
          have := congrArg TwoLayerCarrier.fst hjx
          simpa [hjr] using this.symm
        have hzero : h x = 0 := ToDG.ext (by
          change TwoLayerCarrier.mk 0 x.val.fst = TwoLayerCarrier.mk 0 0
          rw [hfst0])
        rw [hzero]
        exact Submodule.zero_mem _
    · have hx0 : x = 0 := by simpa [ToDG.grading, hn] using hx
      rw [hx0, map_zero]
      exact Submodule.zero_mem _
  · intro x
    apply ToDG.ext
    change deltaTotal (T := T) (d := d) • (h x).val + (h ⟨deltaTotal (T := T) (d := d) • x.val⟩).val = x.val
    rw [hdelta (h x).val, hdelta x.val]
    cases x with | mk xv =>
    cases xv with | mk u v =>
    exact congrArg₂ TwoLayerCarrier.mk (add_zero u) (zero_add v)

def twoLayerF (S₀ : ModuleCat.{u} (LineAlg T d)) (hS₀ : IsLayerZero S₀) (r : Fin d) :
    layerShift S₀ hS₀ r.castSucc ⟶ twoLayerAcyclic S₀ hS₀ r :=
  letI : Module (LineAlg T d) (LayerShiftCarrier S₀ r.castSucc) :=
    layerShiftModule S₀ hS₀ r.castSucc
  letI : Module (LineAlg T d) (TwoLayerCarrier S₀ r) :=
    twoLayerModule S₀ hS₀ r
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨x.val, 0⟩
      map_add' := fun _ _ ↦ congrArg₂ TwoLayerCarrier.mk rfl (add_zero 0).symm
      map_smul' := fun a x ↦ congrArg₂ TwoLayerCarrier.mk (by
        change pureElem (T := T) (d := d) 0 0 ⟨a.pVal r.castSucc r.castSucc, _⟩ • x.val =
          pureElem (T := T) (d := d) 0 0 ⟨a.pVal r.castSucc r.castSucc, _⟩ • x.val +
            pureElem (T := T) (d := d) 0 0 ⟨a.qVal r r, _⟩ • (0 : S₀)
        rw [smul_zero, add_zero]) (smul_zero _).symm }

def twoLayerG (S₀ : ModuleCat.{u} (LineAlg T d)) (hS₀ : IsLayerZero S₀) (r : Fin d) :
    twoLayerAcyclic S₀ hS₀ r ⟶ layerShift S₀ hS₀ r.succ :=
  letI : Module (LineAlg T d) (TwoLayerCarrier S₀ r) :=
    twoLayerModule S₀ hS₀ r
  letI : Module (LineAlg T d) (LayerShiftCarrier S₀ r.succ) :=
    layerShiftModule S₀ hS₀ r.succ
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨x.snd⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The short exact sequence
`0 → layerShift S₀ hS₀ r.castSucc → twoLayerAcyclic S₀ hS₀ r → layerShift S₀ hS₀ r.succ → 0`. -/
abbrev twoLayerSES (S₀ : ModuleCat.{u} (LineAlg T d)) (hS₀ : IsLayerZero S₀) (r : Fin d) :
    ShortComplex (ModuleCat.{u} (LineAlg T d)) where
  X₁ := layerShift S₀ hS₀ r.castSucc
  X₂ := twoLayerAcyclic S₀ hS₀ r
  X₃ := layerShift S₀ hS₀ r.succ
  f := twoLayerF S₀ hS₀ r
  g := twoLayerG S₀ hS₀ r
  zero := by ext x; rfl

lemma twoLayerSES_shortExact (S₀ : ModuleCat.{u} (LineAlg T d)) (hS₀ : IsLayerZero S₀)
    (r : Fin d) : (twoLayerSES S₀ hS₀ r).ShortExact := by
  have hf_val : ∀ x : layerShift S₀ hS₀ r.castSucc,
      (twoLayerSES S₀ hS₀ r).f x = ⟨x.val, 0⟩ := fun _ ↦ rfl
  have hg_val : ∀ x : twoLayerAcyclic S₀ hS₀ r,
      (twoLayerSES S₀ hS₀ r).g x = ⟨x.snd⟩ := fun _ ↦ rfl
  have : Mono (twoLayerSES S₀ hS₀ r).f :=
    (ModuleCat.mono_iff_injective _).mpr fun x y h ↦ by
      rw [hf_val, hf_val] at h
      cases x; cases y
      exact congrArg LayerShiftCarrier.mk (congrArg TwoLayerCarrier.fst h)
  have : Epi (twoLayerSES S₀ hS₀ r).g :=
    (ModuleCat.epi_iff_surjective _).mpr fun y ↦ ⟨⟨0, y.val⟩, rfl⟩
  have hex : (twoLayerSES S₀ hS₀ r).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    have hsnd : y.snd = 0 := congrArg LayerShiftCarrier.val hy
    refine ⟨⟨y.fst⟩, ?_⟩
    cases y
    change TwoLayerCarrier.mk _ 0 = TwoLayerCarrier.mk _ _
    simp only [TwoLayerCarrier.mk.injEq] at hsnd ⊢
    exact ⟨trivial, hsnd.symm⟩
  exact ShortComplex.ShortExact.mk hex

end LayerShiftAndTwoLayer

section Comparison

variable {k : Type u} [Field k] {T : DifferentialGradedAlgebra k} {d : ℕ}
variable [IsSupportedIn T d]

attribute [local instance 10000]
  DifferentialGradedModule.instPretriangulatedHomotopyCategory'

/-- The Claim 115 §2 comparison property for a pair `(X, Y)` of `LineAlg T d`-modules:
`extToDerived 0` is surjective and `extToDerived (n + 1)` is bijective for all `n : ℕ`. -/
def ExtComparisonHolds (X Y : ModuleCat.{u} (LineAlg T d)) : Prop :=
  Function.Surjective (extToDerived 0 (T := T) (d := d) (X := X) (Y := Y)) ∧
  ∀ n : ℕ, Function.Bijective (extToDerived (n + 1) (T := T) (d := d) (X := X) (Y := Y))

lemma extComparisonHolds_surj {X Y : ModuleCat.{u} (LineAlg T d)}
    (h : ExtComparisonHolds X Y) (n : ℕ) :
    Function.Surjective (extToDerived n (T := T) (d := d) (X := X) (Y := Y)) := by
  cases n with
  | zero => exact h.1
  | succ m => exact (h.2 m).2

lemma extComparisonHolds_of_iso {X Y₁ Y₂ : ModuleCat.{u} (LineAlg T d)}
    (e : Y₁ ≅ Y₂) (h : ExtComparisonHolds X Y₁) :
    ExtComparisonHolds X Y₂ := by
  have hcomp : ∀ (n : ℕ) (α : Ext.{u} X Y₁ n),
      extToDerived n (α.comp (Ext.mk₀ e.hom) (add_zero n)) =
        extToDerived n α ≫ ((toD T d).map e.hom)⟦(n : ℤ)⟧' :=
    fun n α ↦ extToDerived_natural_right n α e.hom
  have hcompInv : ∀ (n : ℕ) (β : Ext.{u} X Y₂ n),
      extToDerived n (β.comp (Ext.mk₀ e.inv) (add_zero n)) =
        extToDerived n β ≫ ((toD T d).map e.inv)⟦(n : ℤ)⟧' :=
    fun n β ↦ extToDerived_natural_right n β e.inv
  have hsurj : ∀ n, Function.Surjective (extToDerived n (T := T) (d := d) (X := X) (Y := Y₁)) →
      Function.Surjective (extToDerived n (T := T) (d := d) (X := X) (Y := Y₂)) := by
    intro n hs f
    obtain ⟨α, hα⟩ := hs (f ≫ ((toD T d).map e.inv)⟦(n : ℤ)⟧')
    refine ⟨α.comp (Ext.mk₀ e.hom) (add_zero n), ?_⟩
    rw [hcomp n α, hα, Category.assoc,
      ← (CategoryTheory.shiftFunctor (derivedCategory' T) (n : ℤ)).map_comp,
      ← (toD T d).map_comp, e.inv_hom_id, (toD T d).map_id,
      (CategoryTheory.shiftFunctor (derivedCategory' T) (n : ℤ)).map_id, Category.comp_id]
  refine ⟨hsurj 0 h.1, fun n ↦ ⟨?_, hsurj (n + 1) (h.2 n).2⟩⟩
  intro β₁ β₂ hEq
  have h1 : β₁.comp (Ext.mk₀ e.inv) (add_zero (n + 1)) =
      β₂.comp (Ext.mk₀ e.inv) (add_zero (n + 1)) := by
    apply (h.2 n).1
    rw [hcompInv, hcompInv, hEq]
  have h2 := congrArg (fun x ↦ x.comp (Ext.mk₀ e.hom) (add_zero (n + 1))) h1
  simpa only [Ext.comp_assoc _ _ _ (add_zero (n + 1)) (add_zero 0) (add_zero (n + 1)),
    Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.comp_mk₀_id] using h2

/-- An acyclic module maps to a zero object in `derivedCategory' T`. -/
lemma isZero_toD_of_isAcyclicMod {Z : ModuleCat.{u} (LineAlg T d)} (hZ : IsAcyclicMod Z) :
    IsZero ((toD T d).obj Z) := by
  apply isZero_toDerivedCategory'_of_exactAtDeg (toDG Z)
  intro n x hx hdx
  exact hZ n x hx hdx

/-- If `Y` is finite-dimensional and acyclic, and `Ext¹(X, Z) = 0` for all finite-dimensional
acyclic `Z`, then `ExtComparisonHolds X Y`. -/
lemma extComparisonHolds_of_isAcyclicMod [Module.Finite k T.A]
    {X Y : ModuleCat.{u} (LineAlg T d)}
    (hExt1 : ∀ Z : ModuleCat.{u} (LineAlg T d),
      IsFiniteDimMod Z → IsAcyclicMod Z → Subsingleton (Ext.{u} X Z 1))
    (hYfin : IsFiniteDimMod Y) (hYac : IsAcyclicMod Y) :
    ExtComparisonHolds X Y := by
  have hZ0 : IsZero ((toD T d).obj Y) := isZero_toD_of_isAcyclicMod hYac
  have hD0 : ∀ n : ℕ, Subsingleton ((toD T d).obj X ⟶ ((toD T d).obj Y)⟦(n : ℤ)⟧) := fun n ↦
    subsingleton_of_forall_eq 0 fun f ↦
      ((CategoryTheory.shiftFunctor (derivedCategory' T) (n : ℤ)).map_isZero hZ0).eq_of_tgt f 0
  refine ⟨fun f ↦ ⟨0, (hD0 0).elim _ _⟩, fun n ↦ ?_⟩
  have hE0 : Subsingleton (Ext.{u} X Y (n + 1)) :=
    ext_subsingleton_acyclic_of_ext_one X hExt1 n Y hYfin hYac
  exact ⟨fun _ _ _ ↦ hE0.elim _ _, fun _ ↦ ⟨0, (hD0 (n + 1)).elim _ _⟩⟩

private lemma toD_coyoneda_exact₂ {X : ModuleCat.{u} (LineAlg T d)}
    {S : ShortComplex (ModuleCat.{u} (LineAlg T d))} (hS : S.ShortExact) (n : ℕ)
    (α : (toD T d).obj X ⟶ ((toD T d).obj S.X₂)⟦(n : ℤ)⟧)
    (hα : α ≫ ((toD T d).map S.g)⟦(n : ℤ)⟧' = 0) :
    ∃ β : (toD T d).obj X ⟶ ((toD T d).obj S.X₁)⟦(n : ℤ)⟧,
      β ≫ ((toD T d).map S.f)⟦(n : ℤ)⟧' = α := by
  let adj := (CategoryTheory.shiftEquiv (derivedCategory' T) (n : ℤ)).symm.toAdjunction
  let α' : ((toD T d).obj X)⟦-(n : ℤ)⟧ ⟶ (toD T d).obj S.X₂ := (adj.homEquiv _ _).symm α
  have hα' : α' ≫ (toD T d).map S.g = 0 := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right]
    have hα_eq : adj.homEquiv ((toD T d).obj X) ((toD T d).obj S.X₂) α' = α :=
      Equiv.apply_symm_apply _ _
    rw [hα_eq]
    change α ≫ ((toD T d).map S.g)⟦(n : ℤ)⟧' = adj.homEquiv _ _ 0
    rw [hα, Adjunction.homEquiv_unit]
    simp
  obtain ⟨β', hβ'⟩ := Triangle.coyoneda_exact₂ _ (toD_distinguished hS) α' hα'
  have hβ'_eq : β' ≫ (toD T d).map S.f = α' := hβ'.symm
  refine ⟨adj.homEquiv ((toD T d).obj X) ((toD T d).obj S.X₁) β', ?_⟩
  have hnat := adj.homEquiv_naturality_right (X := (toD T d).obj X)
    (Y := (toD T d).obj S.X₁) (Y' := (toD T d).obj S.X₂) β' ((toD T d).map S.f)
  change adj.homEquiv ((toD T d).obj X) ((toD T d).obj S.X₁) β' ≫
    (CategoryTheory.shiftEquiv (derivedCategory' T) (n : ℤ)).symm.inverse.map ((toD T d).map S.f) = α
  rw [← hnat, hβ'_eq, Equiv.apply_symm_apply]

private lemma toD_coyoneda_exact₃_zero {X : ModuleCat.{u} (LineAlg T d)}
    {S : ShortComplex (ModuleCat.{u} (LineAlg T d))} (hS : S.ShortExact) (n : ℕ)
    (α : (toD T d).obj X ⟶ ((toD T d).obj S.X₂)⟦(n : ℤ)⟧) :
    (α ≫ ((toD T d).map S.g)⟦(n : ℤ)⟧') ≫ (toDδ hS)⟦(n : ℤ)⟧' ≫
        (shiftStepRight ((toD T d).obj S.X₁) n).hom = 0 := by
  have hzero : (toD T d).map S.g ≫ toDδ hS = 0 :=
    comp_distTriang_mor_zero₂₃ _ (toD_distinguished hS)
  rw [Category.assoc, ← Category.assoc (((toD T d).map S.g)⟦(n : ℤ)⟧'),
    ← (CategoryTheory.shiftFunctor (derivedCategory' T) (n : ℤ)).map_comp,
    hzero, (CategoryTheory.shiftFunctor (derivedCategory' T) (n : ℤ)).map_zero,
    zero_comp, Limits.comp_zero]

private lemma toD_coyoneda_exact₁ {X : ModuleCat.{u} (LineAlg T d)}
    {S : ShortComplex (ModuleCat.{u} (LineAlg T d))} (hS : S.ShortExact) (n : ℕ)
    (β : (toD T d).obj X ⟶ ((toD T d).obj S.X₁)⟦((n + 1 : ℕ) : ℤ)⟧)
    (hβ : β ≫ ((toD T d).map S.f)⟦((n + 1 : ℕ) : ℤ)⟧' = 0) :
    ∃ α : (toD T d).obj X ⟶ ((toD T d).obj S.X₃)⟦(n : ℤ)⟧,
      α ≫ (toDδ hS)⟦(n : ℤ)⟧' ≫ (shiftStepRight ((toD T d).obj S.X₁) n).hom = β := by
  let adj := (CategoryTheory.shiftEquiv (derivedCategory' T) (n : ℤ)).symm.toAdjunction
  let β₁ : (toD T d).obj X ⟶ (((toD T d).obj S.X₁)⟦(1 : ℤ)⟧)⟦(n : ℤ)⟧ :=
    β ≫ (shiftStepRight ((toD T d).obj S.X₁) n).inv
  have hnat : ((toD T d).map S.f)⟦(1 : ℤ)⟧'⟦(n : ℤ)⟧' ≫
      (shiftStepRight ((toD T d).obj S.X₂) n).hom =
      (shiftStepRight ((toD T d).obj S.X₁) n).hom ≫
        ((toD T d).map S.f)⟦((n + 1 : ℕ) : ℤ)⟧' :=
    shiftStepRight_naturality ((toD T d).map S.f) n
  have hβ₁0 : β₁ ≫ ((toD T d).map S.f)⟦(1 : ℤ)⟧'⟦(n : ℤ)⟧' = 0 := by
    rw [← cancel_mono (shiftStepRight ((toD T d).obj S.X₂) n).hom, zero_comp,
      Category.assoc, hnat, ← Category.assoc,
      show β₁ ≫ (shiftStepRight ((toD T d).obj S.X₁) n).hom = β by simp [β₁], hβ]
  let β' : ((toD T d).obj X)⟦-(n : ℤ)⟧ ⟶ ((toD T d).obj S.X₁)⟦(1 : ℤ)⟧ :=
    (adj.homEquiv _ _).symm β₁
  have hβ'0 : β' ≫ ((toD T d).map S.f)⟦(1 : ℤ)⟧' = 0 := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right]
    have hβ_eq : adj.homEquiv ((toD T d).obj X) (((toD T d).obj S.X₁)⟦(1 : ℤ)⟧) β' = β₁ :=
      Equiv.apply_symm_apply _ _
    rw [hβ_eq]
    change β₁ ≫ ((toD T d).map S.f)⟦(1 : ℤ)⟧'⟦(n : ℤ)⟧' = adj.homEquiv _ _ 0
    rw [hβ₁0, Adjunction.homEquiv_unit]
    simp
  have hrot2 := rot_of_distTriang _ (rot_of_distTriang _ (toD_distinguished hS))
  have hβ'rot : β' ≫ (Triangle.mk ((toD T d).map S.f) ((toD T d).map S.g) (toDδ hS)).rotate.rotate.mor₂ = 0 := by
    change β' ≫ (-(((toD T d).map S.f)⟦(1 : ℤ)⟧')) = 0
    rw [Preadditive.comp_neg, hβ'0, neg_zero]
  obtain ⟨α', hα'⟩ := Triangle.coyoneda_exact₂ _ hrot2 β' hβ'rot
  have hα'eq : α' ≫ toDδ hS = β' := hα'.symm
  refine ⟨adj.homEquiv ((toD T d).obj X) ((toD T d).obj S.X₃) α', ?_⟩
  rw [← Category.assoc]
  have hpush : adj.homEquiv ((toD T d).obj X) ((toD T d).obj S.X₃) α' ≫ (toDδ hS)⟦(n : ℤ)⟧' = β₁ := by
    have hnat' := adj.homEquiv_naturality_right (X := (toD T d).obj X)
      (Y := (toD T d).obj S.X₃) (Y' := ((toD T d).obj S.X₁)⟦(1 : ℤ)⟧) α' (toDδ hS)
    change adj.homEquiv ((toD T d).obj X) ((toD T d).obj S.X₃) α' ≫
      (CategoryTheory.shiftEquiv (derivedCategory' T) (n : ℤ)).symm.inverse.map (toDδ hS) = β₁
    rw [← hnat', hα'eq, Equiv.apply_symm_apply]
  rw [hpush]
  simp [β₁]

/-- Four-lemma for surjectivity of `extToDerived n` on extensions `0 → X₁ → X₂ → X₃ → 0`. -/
private lemma extToDerived_surj_of_shortExact {X : ModuleCat.{u} (LineAlg T d)}
    {S : ShortComplex (ModuleCat.{u} (LineAlg T d))} (hS : S.ShortExact) (n : ℕ)
    (h1_surj : Function.Surjective (extToDerived n (T := T) (d := d) (X := X) (Y := S.X₁)))
    (h3_surj : Function.Surjective (extToDerived n (T := T) (d := d) (X := X) (Y := S.X₃)))
    (h1_inj : Function.Injective (extToDerived (n + 1) (T := T) (d := d) (X := X) (Y := S.X₁))) :
    Function.Surjective (extToDerived n (T := T) (d := d) (X := X) (Y := S.X₂)) := by
  intro α
  obtain ⟨e₃, he₃⟩ := h3_surj (α ≫ ((toD T d).map S.g)⟦(n : ℤ)⟧')
  have hδ0 : e₃.comp hS.extClass rfl = 0 := by
    apply h1_inj
    rw [map_zero, extToDerived_covariant_δ n hS e₃, he₃]
    exact toD_coyoneda_exact₃_zero hS n α
  obtain ⟨e₂, he₂⟩ := Ext.covariant_sequence_exact₃ X hS e₃ rfl hδ0
  have hdiff_g : (α - extToDerived n e₂) ≫ ((toD T d).map S.g)⟦(n : ℤ)⟧' = 0 := by
    rw [Preadditive.sub_comp, ← extToDerived_natural_right n e₂ S.g, he₂, he₃, sub_self]
  obtain ⟨β, hβ⟩ := toD_coyoneda_exact₂ hS n (α - extToDerived n e₂) hdiff_g
  obtain ⟨e₁, he₁⟩ := h1_surj β
  refine ⟨e₂ + e₁.comp (Ext.mk₀ S.f) (add_zero n), ?_⟩
  rw [map_add, extToDerived_natural_right n e₁ S.f, he₁, hβ, add_sub_cancel]

/-- Four-lemma for injectivity of `extToDerived (n + 1)` on extensions `0 → X₁ → X₂ → X₃ → 0`. -/
private lemma extToDerived_inj_of_shortExact {X : ModuleCat.{u} (LineAlg T d)}
    {S : ShortComplex (ModuleCat.{u} (LineAlg T d))} (hS : S.ShortExact) (n : ℕ)
    (h3_surj : Function.Surjective (extToDerived n (T := T) (d := d) (X := X) (Y := S.X₃)))
    (h1_inj : Function.Injective (extToDerived (n + 1) (T := T) (d := d) (X := X) (Y := S.X₁)))
    (h3_inj : Function.Injective (extToDerived (n + 1) (T := T) (d := d) (X := X) (Y := S.X₃))) :
    Function.Injective (extToDerived (n + 1) (T := T) (d := d) (X := X) (Y := S.X₂)) := by
  intro a b hEq
  have hsub : extToDerived (n + 1) (a - b) = 0 := by rw [map_sub, hEq, sub_self]
  have hg0 : (a - b).comp (Ext.mk₀ S.g) (add_zero (n + 1)) = 0 := by
    apply h3_inj
    rw [map_zero, extToDerived_natural_right (n + 1) (a - b) S.g, hsub, zero_comp]
  obtain ⟨e₁, he₁⟩ := Ext.covariant_sequence_exact₂ X hS (a - b) hg0
  have hf0 : extToDerived (n + 1) e₁ ≫ ((toD T d).map S.f)⟦((n + 1 : ℕ) : ℤ)⟧' = 0 := by
    rw [← extToDerived_natural_right (n + 1) e₁ S.f, he₁, hsub]
  obtain ⟨α, hα⟩ := toD_coyoneda_exact₁ hS n (extToDerived (n + 1) e₁) hf0
  obtain ⟨e₃, he₃⟩ := h3_surj α
  have he₁_eq : e₁ = e₃.comp hS.extClass rfl := by
    apply h1_inj
    rw [extToDerived_covariant_δ n hS e₃, he₃, hα]
  have h0 : a - b = 0 := by
    rw [← he₁, he₁_eq,
      Ext.comp_assoc e₃ hS.extClass (Ext.mk₀ S.f) rfl (add_zero 1) (add_zero (n + 1)),
      hS.extClass_comp, Ext.comp_zero]
  exact sub_eq_zero.mp h0

/-- `ExtComparisonHolds X -` is closed under extensions `0 → S.X₁ → S.X₂ → S.X₃ → 0`. -/
lemma extComparisonHolds_of_shortExact {X : ModuleCat.{u} (LineAlg T d)}
    {S : ShortComplex (ModuleCat.{u} (LineAlg T d))} (hS : S.ShortExact)
    (h1 : ExtComparisonHolds X S.X₁) (h3 : ExtComparisonHolds X S.X₃) :
    ExtComparisonHolds X S.X₂ := by
  refine ⟨extToDerived_surj_of_shortExact hS 0 h1.1 h3.1 (h1.2 0).1, fun n ↦ ⟨?_, ?_⟩⟩
  · exact extToDerived_inj_of_shortExact hS n
      (extComparisonHolds_surj h3 n) (h1.2 n).1 (h3.2 n).1
  · exact extToDerived_surj_of_shortExact hS (n + 1)
      (h1.2 n).2 (h3.2 n).2 (h1.2 (n + 1)).1

/-- Descending induction on `j : Fin (d + 1)`: `ExtComparisonHolds X (layerShift S₀ hS₀ j)`. -/
lemma extComparisonHolds_layerShift [Module.Finite k T.A]
    {X : ModuleCat.{u} (LineAlg T d)} (hXfin : IsFiniteDimMod X)
    (hExt1 : ∀ Z : ModuleCat.{u} (LineAlg T d),
      IsFiniteDimMod Z → IsAcyclicMod Z → Subsingleton (Ext.{u} X Z 1))
    (S₀ : ModuleCat.{u} (LineAlg T d)) (hS₀ : IsLayerZero S₀) (hS₀fin : IsFiniteDimMod S₀) :
    ∀ j : Fin (d + 1), ExtComparisonHolds X (layerShift S₀ hS₀ j) := by
  intro j
  induction j using Fin.induction with
  | zero =>
    have h0 : ExtComparisonHolds X S₀ :=
      ⟨(extToDerived_bijective_of_layerZero 0 X S₀ hXfin hS₀).2,
       fun n ↦ extToDerived_bijective_of_layerZero (n + 1) X S₀ hXfin hS₀⟩
    exact extComparisonHolds_of_iso (layerShiftZeroIso S₀ hS₀).symm h0
  | succ r ih =>
    let S := twoLayerSES S₀ hS₀ r
    have hS : S.ShortExact := twoLayerSES_shortExact S₀ hS₀ r
    have hZfin : IsFiniteDimMod S.X₂ := twoLayerAcyclic_isFiniteDim S₀ hS₀ hS₀fin r
    have hZac : IsAcyclicMod S.X₂ := isAcyclicMod_twoLayerAcyclic S₀ hS₀ r
    have hZ0 : IsZero ((toD T d).obj S.X₂) := isZero_toD_of_isAcyclicMod hZac
    have hdist := toD_distinguished hS
    have hδ_iso : IsIso (toDδ hS) :=
      (Triangle.isZero₂_iff_isIso₃ _ hdist).mp hZ0
    have hδD_bij : ∀ n : ℕ, Function.Bijective
        (fun f : (toD T d).obj X ⟶ ((toD T d).obj S.X₃)⟦(n : ℤ)⟧ ↦
          f ≫ (toDδ hS)⟦(n : ℤ)⟧' ≫ (shiftStepRight ((toD T d).obj S.X₁) n).hom) := by
      intro n
      have : IsIso ((toDδ hS)⟦(n : ℤ)⟧' ≫ (shiftStepRight ((toD T d).obj S.X₁) n).hom) :=
        IsIso.comp_isIso
      refine ⟨fun f₁ f₂ h ↦ (cancel_mono _).mp h, fun g ↦ ?_⟩
      refine ⟨g ≫ inv ((toDδ hS)⟦(n : ℤ)⟧' ≫ (shiftStepRight ((toD T d).obj S.X₁) n).hom), by simp⟩
    have hδE_surj : ∀ n : ℕ, Function.Surjective
        (fun e : Ext.{u} X S.X₃ n ↦ e.comp hS.extClass rfl) := by
      intro n e₁
      have hsub : Subsingleton (Ext.{u} X S.X₂ (n + 1)) :=
        ext_subsingleton_acyclic_of_ext_one X hExt1 n S.X₂ hZfin hZac
      exact Ext.covariant_sequence_exact₁ X hS e₁ (hsub.elim _ 0) rfl
    have hδE_inj : ∀ n : ℕ, Function.Injective
        (fun e : Ext.{u} X S.X₃ (n + 1) ↦ e.comp hS.extClass rfl) := by
      intro n a b hEq
      dsimp only at hEq
      have h0 : (a - b).comp hS.extClass rfl = 0 := by
        have hadd := Ext.add_comp (a - b) b hS.extClass rfl
        rw [sub_add_cancel, hEq] at hadd
        exact add_right_cancel (by rw [← hadd, zero_add])
      obtain ⟨e₂, he₂⟩ := Ext.covariant_sequence_exact₃ X hS (a - b) rfl h0
      have hsub : Subsingleton (Ext.{u} X S.X₂ (n + 1)) :=
        ext_subsingleton_acyclic_of_ext_one X hExt1 n S.X₂ hZfin hZac
      have he₂0 : e₂ = 0 := hsub.elim _ 0
      rw [he₂0, Ext.zero_comp] at he₂
      exact sub_eq_zero.mp he₂.symm
    constructor
    · intro f
      obtain ⟨e₁, he₁⟩ := (ih.2 0).2 (f ≫ (toDδ hS)⟦((0 : ℕ) : ℤ)⟧' ≫
        (shiftStepRight ((toD T d).obj S.X₁) 0).hom)
      obtain ⟨e₃, he₃⟩ := hδE_surj 0 e₁
      dsimp only at he₃
      refine ⟨e₃, ?_⟩
      apply (hδD_bij 0).1
      dsimp only
      rw [← extToDerived_covariant_δ 0 hS e₃, he₃, he₁]
    · intro n
      constructor
      · intro a b hEq
        apply hδE_inj n
        dsimp only
        apply (ih.2 (n + 1)).1
        rw [extToDerived_covariant_δ (n + 1) hS a, extToDerived_covariant_δ (n + 1) hS b, hEq]
      · intro f
        obtain ⟨e₁, he₁⟩ := (ih.2 (n + 1)).2 (f ≫ (toDδ hS)⟦((n + 1 : ℕ) : ℤ)⟧' ≫
          (shiftStepRight ((toD T d).obj S.X₁) (n + 1)).hom)
        obtain ⟨e₃, he₃⟩ := hδE_surj (n + 1) e₁
        dsimp only at he₃
        refine ⟨e₃, ?_⟩
        apply (hδD_bij (n + 1)).1
        dsimp only
        rw [← extToDerived_covariant_δ (n + 1) hS e₃, he₃, he₁]

end Comparison

section SimpleClassification

variable {k : Type u} [Field k] {T : DifferentialGradedAlgebra k} {d : ℕ}
variable [IsSupportedIn T d]

/-- Action of any `a : LineAlg T d` on an element `z` of a module `Y` with
`∀ k > j, idem k • y = 0` and `idem j • z = z`, `deltaTotal • z = 0`. -/
private lemma act_on_top_cocycle {Y : ModuleCat.{u} (LineAlg T d)} (j : Fin (d + 1))
    (hmax : ∀ (l : Fin (d + 1)) (y : Y), j.val < l.val → idem (T := T) (d := d) l • y = 0)
    (z : Y) (hjz : idem (T := T) (d := d) j • z = z) (hdz : deltaTotal (T := T) (d := d) • z = 0)
    (a : LineAlg T d) :
    a • z = pureElem j j (a.pure j j) • z := by
  have hkill_ne : ∀ l : Fin (d + 1), l ≠ j → idem (T := T) (d := d) l • z = 0 := by
    intro l hlj
    rw [← hjz, ← mul_smul, idem_mul_idem, if_neg hlj, zero_smul]
  have hpure : ∀ (i l : Fin (d + 1)),
      pureElem i l (a.pure i l) • z =
        if i = j ∧ l = j then pureElem j j (a.pure j j) • z else 0 := by
    intro i l
    by_cases h : i = j ∧ l = j
    · rcases h with ⟨rfl, rfl⟩; rw [if_pos ⟨rfl, rfl⟩]
    · rw [if_neg h]
      by_cases hlj : l = j
      · subst l
        have hij : i ≠ j := fun h' ↦ h ⟨h', rfl⟩
        by_cases hgt : j.val < i.val
        · rw [← idem_mul_pureElem, mul_smul]
          exact hmax i _ hgt
        · have hlt : i.val < j.val := by omega
          have ha0 : a.pVal i j = 0 :=
            IsSupportedIn.eq_zero_of_pos (d := d) (n := (j.val : ℤ) - (i.val : ℤ))
              (by omega) (a.pure i j).2
          have h0 : pureElem i j (a.pure i j) = 0 := by
            apply ext_val
            · intro r s; rw [pureElem_pVal, zero_pVal]; split_ifs <;> simp [ha0]
            · intro r s; rw [pureElem_qVal, zero_qVal]
          rw [h0, zero_smul]
      · rw [← pureElem_mul_idem, mul_smul, hkill_ne l hlj, smul_zero]
  have hdiff : ∀ (i l : Fin d), diffElem i l (a.diff i l) • z = 0 := by
    intro i l
    by_cases hls : l.succ = j
    · by_cases hgt : j.val < i.castSucc.val
      · rw [← idem_mul_diffElem, mul_smul]
        exact hmax i.castSucc _ hgt
      · by_cases hlt : i.val < l.val
        · have ha0 : a.qVal i l = 0 :=
            IsSupportedIn.eq_zero_of_pos (d := d) (n := (l.val : ℤ) - (i.val : ℤ))
              (by omega) (a.diff i l).2
          have h0 : diffElem i l (a.diff i l) = 0 := by
            apply ext_val
            · intro r s; rw [diffElem_pVal, zero_pVal]
            · intro r s; rw [diffElem_qVal, zero_qVal]; split_ifs <;> simp [ha0]
          rw [h0, zero_smul]
        · have hjval : j.val = l.val + 1 := by
            have := congrArg Fin.val hls; simpa using this.symm
          have hil_cases : i = l ∨ i.castSucc = l.succ := by
            by_cases heq : i.val = l.val
            · left; exact Fin.ext heq
            · right; ext; simp only [Fin.val_castSucc, Fin.val_succ] at hgt ⊢; omega
          rcases hil_cases with rfl | hics
          · have hfac : pureElem i.castSucc i.castSucc ⟨a.qVal i i, by simpa using (a.diff i i).2⟩ *
                deltaElem i = diffElem i i (a.diff i i) :=
              pureElem_mul_deltaElem_diag i ⟨a.qVal i i, by simpa using (a.diff i i).2⟩
            rw [← hfac, mul_smul, ← idem_mul_deltaTotal_castSucc, mul_smul, hdz, smul_zero, smul_zero]
          · have hfac := deltaElem_mul_pureElem_subdiag i l hics (a.diff i l)
            rw [← hfac, mul_smul, ← idem_mul_pureElem, mul_smul]
            have hisgt : j.val < i.succ.val := by
              have hval : i.val = l.val + 1 := by
                have := congrArg Fin.val hics; simpa using this
              simp only [Fin.val_succ]; omega
            rw [hmax i.succ _ hisgt, smul_zero]
    · rw [← diffElem_mul_idem, mul_smul, hkill_ne l.succ hls, smul_zero]
  conv_lhs => rw [LineAlg.decompose a]
  rw [add_smul, Finset.sum_smul, Finset.sum_smul]
  have hs2 : (∑ i : Fin d, (∑ l : Fin d, diffElem i l (a.diff i l)) • z) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_smul]
    exact Finset.sum_eq_zero fun l _ ↦ hdiff i l
  rw [hs2, add_zero]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_smul]
    rw [Finset.sum_eq_single j]
    · intro l _ hlj; rw [hpure j l, if_neg (fun h ↦ hlj h.2)]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i _ hij
    rw [Finset.sum_smul]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [hpure i l, if_neg (fun h ↦ hij h.1)]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Carrier wrapper giving a layer-`0` module structure on a module concentrated at layer `j`. -/
private structure LayerZeroWrap (Y : ModuleCat.{u} (LineAlg T d)) where
  val : Y

private instance (Y : ModuleCat.{u} (LineAlg T d)) : AddCommGroup (LayerZeroWrap Y) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := congrArg LayerZeroWrap.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg LayerZeroWrap.mk (zero_add a.val)
  add_zero a := congrArg LayerZeroWrap.mk (add_zero a.val)
  nsmul_zero a := congrArg LayerZeroWrap.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg LayerZeroWrap.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg LayerZeroWrap.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg LayerZeroWrap.mk (by
    change (Int.ofNat (n + 1)) • a.val = (Int.ofNat n) • a.val + a.val
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := congrArg LayerZeroWrap.mk (by
    change (Int.negSucc n) • a.val = -((Int.ofNat (n + 1)) • a.val)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  neg_add_cancel a := congrArg LayerZeroWrap.mk (neg_add_cancel a.val)
  add_comm a b := congrArg LayerZeroWrap.mk (add_comm a.val b.val)

/-- Every nonzero simple finite-dimensional `LineAlg T d`-module `Y` is either acyclic
or isomorphic to `layerShift S₀ hS₀ j` for some finite-dimensional layer-`0` module `S₀`. -/
lemma simple_isAcyclic_or_layerShift (Y : ModuleCat.{u} (LineAlg T d))
    (hYfin : IsFiniteDimMod Y) (hYnontriv : Nontrivial Y)
    (hsimple : ∀ U : Submodule (LineAlg T d) Y, U = ⊥ ∨ U = ⊤) :
    IsAcyclicMod Y ∨
      ∃ (j : Fin (d + 1)) (S₀ : ModuleCat.{u} (LineAlg T d)) (hS₀ : IsLayerZero S₀),
        IsFiniteDimMod S₀ ∧ Nonempty (Y ≅ layerShift S₀ hS₀ j) := by
  classical
  have hex : ∃ n : ℕ, ∃ (hn : n < d + 1), ∃ y : Y, idem (T := T) (d := d) ⟨n, hn⟩ • y ≠ 0 := by
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    by_contra hnone
    push_neg at hnone
    have : y = 0 := by
      calc y = (1 : LineAlg T d) • y := (one_smul _ y).symm
        _ = (∑ j : Fin (d + 1), idem (T := T) (d := d) j) • y := by rw [sum_idem]
        _ = ∑ j : Fin (d + 1), idem j • y := by rw [Finset.sum_smul]
        _ = 0 := Finset.sum_eq_zero fun j _ ↦ hnone j.val j.isLt y
    exact hy this
  let S_idx : Finset (Fin (d + 1)) :=
    Finset.univ.filter (fun j ↦ ∃ y : Y, idem (T := T) (d := d) j • y ≠ 0)
  have hS_ne : S_idx.Nonempty := by
    rcases hex with ⟨n, hn, y, hy⟩
    exact ⟨⟨n, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy⟩⟩
  let j : Fin (d + 1) := S_idx.max' hS_ne
  have hj_mem : j ∈ S_idx := Finset.max'_mem S_idx hS_ne
  obtain ⟨y_top, hy_top⟩ := (Finset.mem_filter.mp hj_mem).2
  have hmax : ∀ (l : Fin (d + 1)) (y : Y), j.val < l.val → idem (T := T) (d := d) l • y = 0 := by
    intro l y hgt
    by_contra hne
    have hl_mem : l ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hne⟩
    have hle : l ≤ j := Finset.le_max' S_idx l hl_mem
    exact Nat.not_lt_of_ge hle hgt
  let U : Submodule (LineAlg T d) Y :=
    { carrier := { z : Y | idem (T := T) (d := d) j • z = z ∧ deltaTotal (T := T) (d := d) • z = 0 }
      zero_mem' := ⟨smul_zero _, smul_zero _⟩
      add_mem' := fun {x y} hx hy ↦
        ⟨by rw [smul_add, hx.1, hy.1], by rw [smul_add, hx.2, hy.2, add_zero]⟩
      smul_mem' := fun a {z} hz ↦ by
        rw [act_on_top_cocycle j hmax z hz.1 hz.2 a]
        constructor
        · rw [← mul_smul, idem_mul_pureElem]
        · refine Fin.cases ?_ ?_ j
          · rw [← mul_smul, ← pureElem_mul_idem, ← mul_assoc]
            have : deltaTotal * pureElem 0 0 (a.pure 0 0) = 0 := by
              rw [← idem_mul_pureElem, ← mul_assoc, deltaTotal_mul_idem_zero, zero_mul]
            rw [this, zero_mul, zero_smul]
          · intro r
            rw [← mul_smul]
            have h1 : deltaTotal (T := T) (d := d) * pureElem r.succ r.succ (a.pure r.succ r.succ) =
                deltaElem r * pureElem r.succ r.succ (a.pure r.succ r.succ) := by
              conv_lhs => rw [← idem_mul_pureElem, ← mul_assoc, deltaTotal_mul_idem_succ]
            have h2 : deltaElem r * pureElem r.succ r.succ (a.pure r.succ r.succ) =
                pureElem r.castSucc r.castSucc ⟨a.pVal r.succ r.succ, by simpa using (a.pure r.succ r.succ).2⟩ *
                  deltaElem r := by
              rw [deltaElem_mul_pureElem_diag, pureElem_mul_deltaElem_diag]
            rw [h1, h2, mul_smul, ← idem_mul_deltaTotal_castSucc, mul_smul, hz.2, smul_zero, smul_zero] }
  rcases hsimple U with hUbot | hUtop
  · left
    have hj_ne0 : j ≠ 0 := by
      intro hj0
      let z := idem (T := T) (d := d) 0 • y_top
      have hz_mem : z ∈ U := by
        refine ⟨?_, ?_⟩
        · simp only [z, hj0, ← mul_smul, idem_mul_idem, ite_true]
        · simp only [z, ← mul_smul, deltaTotal_mul_idem_zero, zero_smul]
      rw [hUbot] at hz_mem
      have : idem (T := T) (d := d) j • y_top = 0 := by rw [hj0]; exact hz_mem
      exact hy_top this
    let r : Fin d := ⟨j.val - 1, by
      have := j.isLt
      have : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ hj_ne0 (Fin.ext h))
      omega⟩
    have hj_eq : j = r.succ := by
      ext; simp [r]; have : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ hj_ne0 (Fin.ext h)); omega
    let W : Submodule (LineAlg T d) Y :=
      { carrier := { z : Y | idem (T := T) (d := d) r.succ • z + idem (T := T) (d := d) r.castSucc • z = z ∧
          ∃ w : Y, idem (T := T) (d := d) r.succ • w = w ∧
            idem (T := T) (d := d) r.castSucc • z = deltaTotal (T := T) (d := d) • w }
        zero_mem' := ⟨by rw [smul_zero, smul_zero, add_zero], 0, smul_zero _, by rw [smul_zero, smul_zero]⟩
        add_mem' := fun {x y} hx hy ↦ by
          rcases hx with ⟨hx1, wx, hwx1, hwx2⟩
          rcases hy with ⟨hy1, wy, hwy1, hwy2⟩
          refine ⟨?_, wx + wy, by rw [smul_add, hwx1, hwy1], by rw [smul_add, smul_add, hwx2, hwy2]⟩
          calc idem (T := T) (d := d) r.succ • (x + y) + idem (T := T) (d := d) r.castSucc • (x + y)
              = (idem (T := T) (d := d) r.succ • x + idem (T := T) (d := d) r.castSucc • x) +
                  (idem (T := T) (d := d) r.succ • y + idem (T := T) (d := d) r.castSucc • y) := by
                rw [smul_add, smul_add]; abel
            _ = x + y := by rw [hx1, hy1]
        smul_mem' := fun a {z} hz ↦ by
          rcases hz with ⟨hzsum, w, hw, hz0⟩
          show idem (T := T) (d := d) r.succ • (a • z) + idem (T := T) (d := d) r.castSucc • (a • z) = a • z ∧
            ∃ w' : Y, idem (T := T) (d := d) r.succ • w' = w' ∧
              idem (T := T) (d := d) r.castSucc • (a • z) = deltaTotal (T := T) (d := d) • w'
          have hW_mem_top : ∀ y : Y, idem (T := T) (d := d) r.succ • y = y →
              idem (T := T) (d := d) r.succ • y + idem (T := T) (d := d) r.castSucc • y = y ∧
              ∃ w' : Y, idem (T := T) (d := d) r.succ • w' = w' ∧
                idem (T := T) (d := d) r.castSucc • y = deltaTotal (T := T) (d := d) • w' := by
            intro y hy
            have h0 : idem (T := T) (d := d) r.castSucc • y = 0 := by
              rw [← hy, ← mul_smul, idem_mul_idem, if_neg ((by intro h'; have := congrArg Fin.val h'; simp at this : r.castSucc ≠ r.succ)), zero_smul]
            exact ⟨by rw [hy, h0, add_zero], 0, smul_zero _, by rw [h0, smul_zero]⟩
          have hW_mem_bot : ∀ w' : Y, idem (T := T) (d := d) r.succ • w' = w' →
              idem (T := T) (d := d) r.succ • (deltaTotal (T := T) (d := d) • w') +
                idem (T := T) (d := d) r.castSucc • (deltaTotal (T := T) (d := d) • w') =
                deltaTotal (T := T) (d := d) • w' ∧
              ∃ w'' : Y, idem (T := T) (d := d) r.succ • w'' = w'' ∧
                idem (T := T) (d := d) r.castSucc • (deltaTotal (T := T) (d := d) • w') =
                deltaTotal (T := T) (d := d) • w'' := by
            intro w' hw'
            have hdw : deltaTotal (T := T) (d := d) • w' = deltaElem (T := T) (d := d) r • w' := by
              conv_lhs => rw [← hw']
              rw [← mul_smul, deltaTotal_mul_idem_succ]
            have h1 : idem (T := T) (d := d) r.succ • (deltaTotal (T := T) (d := d) • w') = 0 := by
              rw [hdw, ← mul_smul]
              dsimp only [deltaElem]
              rw [← idem_mul_diffElem r r, ← mul_assoc, idem_mul_idem,
                if_neg ((by intro h'; have := congrArg Fin.val h'; simp at this : r.castSucc ≠ r.succ)).symm, zero_mul, zero_smul]
            have h2 : idem (T := T) (d := d) r.castSucc • (deltaTotal (T := T) (d := d) • w') =
                deltaTotal (T := T) (d := d) • w' := by
              rw [hdw, ← mul_smul]
              dsimp only [deltaElem]
              rw [idem_mul_diffElem r r]
            exact ⟨by rw [h1, h2, zero_add], w', hw', h2⟩
          have hW_add : ∀ {x₁ x₂ : Y},
              (idem (T := T) (d := d) r.succ • x₁ + idem (T := T) (d := d) r.castSucc • x₁ = x₁ ∧
                ∃ w₁ : Y, idem (T := T) (d := d) r.succ • w₁ = w₁ ∧
                  idem (T := T) (d := d) r.castSucc • x₁ = deltaTotal (T := T) (d := d) • w₁) →
              (idem (T := T) (d := d) r.succ • x₂ + idem (T := T) (d := d) r.castSucc • x₂ = x₂ ∧
                ∃ w₂ : Y, idem (T := T) (d := d) r.succ • w₂ = w₂ ∧
                  idem (T := T) (d := d) r.castSucc • x₂ = deltaTotal (T := T) (d := d) • w₂) →
              idem (T := T) (d := d) r.succ • (x₁ + x₂) + idem (T := T) (d := d) r.castSucc • (x₁ + x₂) = x₁ + x₂ ∧
                ∃ w' : Y, idem (T := T) (d := d) r.succ • w' = w' ∧
                  idem (T := T) (d := d) r.castSucc • (x₁ + x₂) = deltaTotal (T := T) (d := d) • w' := by
            rintro x₁ x₂ ⟨h1a, w₁, hw₁a, hw₁b⟩ ⟨h2a, w₂, hw₂a, hw₂b⟩
            refine ⟨?_, w₁ + w₂, by rw [smul_add, hw₁a, hw₂a], by rw [smul_add, smul_add, hw₁b, hw₂b]⟩
            calc idem (T := T) (d := d) r.succ • (x₁ + x₂) + idem (T := T) (d := d) r.castSucc • (x₁ + x₂)
                = (idem (T := T) (d := d) r.succ • x₁ + idem (T := T) (d := d) r.castSucc • x₁) +
                    (idem (T := T) (d := d) r.succ • x₂ + idem (T := T) (d := d) r.castSucc • x₂) := by
                  rw [smul_add, smul_add]; abel
              _ = x₁ + x₂ := by rw [h1a, h2a]
          have hW_zero : idem (T := T) (d := d) r.succ • (0 : Y) + idem (T := T) (d := d) r.castSucc • (0 : Y) = 0 ∧
              ∃ w' : Y, idem (T := T) (d := d) r.succ • w' = w' ∧
                idem (T := T) (d := d) r.castSucc • (0 : Y) = deltaTotal (T := T) (d := d) • w' :=
            ⟨by rw [smul_zero, smul_zero, add_zero], 0, smul_zero _, by rw [smul_zero, smul_zero]⟩
          have hW_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Y),
              (∀ i ∈ s, idem (T := T) (d := d) r.succ • f i + idem (T := T) (d := d) r.castSucc • f i = f i ∧
                ∃ w' : Y, idem (T := T) (d := d) r.succ • w' = w' ∧
                  idem (T := T) (d := d) r.castSucc • f i = deltaTotal (T := T) (d := d) • w') →
              idem (T := T) (d := d) r.succ • (∑ i ∈ s, f i) + idem (T := T) (d := d) r.castSucc • (∑ i ∈ s, f i) = ∑ i ∈ s, f i ∧
                ∃ w' : Y, idem (T := T) (d := d) r.succ • w' = w' ∧
                  idem (T := T) (d := d) r.castSucc • (∑ i ∈ s, f i) = deltaTotal (T := T) (d := d) • w' := by
            intro ι s f hf
            induction s using Finset.induction_on with
            | empty => simpa using hW_zero
            | @insert x s hx ih =>
              rw [Finset.sum_insert hx]
              exact hW_add (hf x (Finset.mem_insert_self x s))
                (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          have hmax_r : ∀ (l : Fin (d + 1)) (y : Y), r.succ.val < l.val → idem (T := T) (d := d) l • y = 0 := by
            intro l y hlt; exact hmax l y (hj_eq ▸ hlt)
          let z₁ := idem (T := T) (d := d) r.succ • z
          let z₀ := idem (T := T) (d := d) r.castSucc • z
          have hz₁ : idem (T := T) (d := d) r.succ • z₁ = z₁ := by
            simp only [z₁, ← mul_smul, idem_mul_idem, ite_true]
          have hz₀ : idem (T := T) (d := d) r.castSucc • z₀ = z₀ := by
            simp only [z₀, ← mul_smul, idem_mul_idem, ite_true]
          have hz₀_eq : z₀ = deltaTotal • w := hz0
          have hsplit : a • z = a • z₁ + a • z₀ := by rw [← smul_add, hzsum]
          rw [hsplit]
          apply hW_add
          · rw [LineAlg.decompose a, add_smul, Finset.sum_smul, Finset.sum_smul]
            apply hW_add
            · apply hW_sum; intro i _; rw [Finset.sum_smul]; apply hW_sum; intro l _
              by_cases hl : l = r.succ
              · subst l
                by_cases hgt : r.succ.val < i.val
                · have h0 : pureElem i r.succ (a.pure i r.succ) • z₁ = 0 := by
                    rw [← idem_mul_pureElem, mul_smul]; exact hmax_r i _ hgt
                  rw [h0]; exact hW_zero
                · by_cases hlt : i.val < r.succ.val
                  · have ha0 : a.pVal i r.succ = 0 :=
                      IsSupportedIn.eq_zero_of_pos (d := d) (n := (r.succ.val : ℤ) - (i.val : ℤ))
                        (by omega) (a.pure i r.succ).2
                    have h0 : pureElem i r.succ (a.pure i r.succ) = 0 := by
                      apply ext_val
                      · intro p q; rw [pureElem_pVal, zero_pVal]; split_ifs <;> simp [ha0]
                      · intro p q; rw [pureElem_qVal, zero_qVal]
                    rw [h0, zero_smul]; exact hW_zero
                  · have hi : i = r.succ := Fin.ext (by omega)
                    subst i
                    apply hW_mem_top
                    rw [← mul_smul, idem_mul_pureElem]
              · have h0 : pureElem i l (a.pure i l) • z₁ = 0 := by
                  rw [← pureElem_mul_idem, mul_smul, ← hz₁, ← mul_smul (idem l) (idem r.succ),
                    idem_mul_idem, if_neg hl, zero_smul, smul_zero]
                rw [h0]; exact hW_zero
            · apply hW_sum; intro i _; rw [Finset.sum_smul]; apply hW_sum; intro l _
              by_cases hl : l = r
              · subst l
                by_cases hgt : r.succ.val < i.castSucc.val
                · have h0 : diffElem i r (a.diff i r) • z₁ = 0 := by
                    rw [← idem_mul_diffElem, mul_smul]; exact hmax_r i.castSucc _ hgt
                  rw [h0]; exact hW_zero
                · by_cases hlt : i.val < r.val
                  · have ha0 : a.qVal i r = 0 :=
                      IsSupportedIn.eq_zero_of_pos (d := d) (n := (r.val : ℤ) - (i.val : ℤ))
                        (by omega) (a.diff i r).2
                    have h0 : diffElem i r (a.diff i r) = 0 := by
                      apply ext_val
                      · intro p q; rw [diffElem_pVal, zero_pVal]
                      · intro p q; rw [diffElem_qVal, zero_qVal]; split_ifs <;> simp [ha0]
                    rw [h0, zero_smul]; exact hW_zero
                  · by_cases hir : i = r
                    · subst i
                      have heq : diffElem r r (a.diff r r) • z₁ =
                          deltaTotal (T := T) (d := d) •
                            (pureElem r.succ r.succ ⟨a.qVal r r, by simpa using (a.diff r r).2⟩ • z₁) := by
                        have hfac : deltaElem r * pureElem r.succ r.succ ⟨a.qVal r r, by simpa using (a.diff r r).2⟩ =
                            diffElem r r (a.diff r r) :=
                          deltaElem_mul_pureElem_diag r ⟨a.qVal r r, by simpa using (a.diff r r).2⟩
                        rw [← hfac, mul_smul, ← deltaTotal_mul_idem_succ, mul_smul,
                          ← mul_smul (idem r.succ), idem_mul_pureElem]
                      rw [heq]
                      apply hW_mem_bot
                      rw [← mul_smul, idem_mul_pureElem]
                    · have hics : i.castSucc = r.succ := by
                        ext; simp only [Fin.val_castSucc, Fin.val_succ] at hgt ⊢
                        have : i.val ≠ r.val := fun h ↦ hir (Fin.ext h); omega
                      have h0 : diffElem i r (a.diff i r) • z₁ = 0 := by
                        have hfac := deltaElem_mul_pureElem_subdiag i r hics (a.diff i r)
                        rw [← hfac, mul_smul, ← idem_mul_pureElem, mul_smul]
                        have hisgt : r.succ.val < i.succ.val := by
                          have hv : i.val = r.val + 1 := by
                            have := congrArg Fin.val hics; simpa using this
                          simp only [Fin.val_succ]; omega
                        rw [hmax_r i.succ _ hisgt, smul_zero]
                      rw [h0]; exact hW_zero
              · have hls : l.succ ≠ r.succ := fun h ↦ hl (Fin.succ_injective d h)
                have h0 : diffElem i l (a.diff i l) • z₁ = 0 := by
                  rw [← diffElem_mul_idem, mul_smul, ← hz₁, ← mul_smul (idem l.succ) (idem r.succ),
                    idem_mul_idem, if_neg hls, zero_smul, smul_zero]
                rw [h0]; exact hW_zero
          · rw [LineAlg.decompose a, add_smul, Finset.sum_smul, Finset.sum_smul]
            apply hW_add
            · apply hW_sum; intro i _; rw [Finset.sum_smul]; apply hW_sum; intro l _
              by_cases hl : l = r.castSucc
              · subst l
                by_cases hgt : r.succ.val < i.val
                · have h0 : pureElem i r.castSucc (a.pure i r.castSucc) • z₀ = 0 := by
                    rw [← idem_mul_pureElem, mul_smul]; exact hmax_r i _ hgt
                  rw [h0]; exact hW_zero
                · by_cases hlt : i.val < r.castSucc.val
                  · have ha0 : a.pVal i r.castSucc = 0 :=
                      IsSupportedIn.eq_zero_of_pos (d := d) (n := (r.castSucc.val : ℤ) - (i.val : ℤ))
                        (by omega) (a.pure i r.castSucc).2
                    have h0 : pureElem i r.castSucc (a.pure i r.castSucc) = 0 := by
                      apply ext_val
                      · intro p q; rw [pureElem_pVal, zero_pVal]; split_ifs <;> simp [ha0]
                      · intro p q; rw [pureElem_qVal, zero_qVal]
                    rw [h0, zero_smul]; exact hW_zero
                  · by_cases hi : i = r.castSucc
                    · subst i
                      have heq : pureElem r.castSucc r.castSucc (a.pure r.castSucc r.castSucc) • z₀ =
                          deltaTotal (T := T) (d := d) •
                            (pureElem r.succ r.succ ⟨a.pVal r.castSucc r.castSucc, by simpa using (a.pure r.castSucc r.castSucc).2⟩ • w) := by
                        rw [hz₀_eq, ← hw, ← mul_smul (deltaTotal (T := T) (d := d)), deltaTotal_mul_idem_succ,
                          ← mul_smul, pureElem_mul_deltaElem_diag,
                          ← deltaElem_mul_pureElem_diag r ⟨a.pVal r.castSucc r.castSucc, by simpa using (a.pure r.castSucc r.castSucc).2⟩,
                          mul_smul, ← deltaTotal_mul_idem_succ, mul_smul,
                          ← mul_smul (idem r.succ), idem_mul_pureElem, hw]
                      rw [heq]
                      apply hW_mem_bot
                      rw [← mul_smul, idem_mul_pureElem]
                    · have his : i = r.succ := by
                        ext; simp only [Fin.val_castSucc, Fin.val_succ] at hgt hlt ⊢
                        have : i.val ≠ r.val := fun h ↦ hi (Fin.ext (by simp [h]))
                        omega
                      subst i
                      apply hW_mem_top
                      rw [← mul_smul, idem_mul_pureElem]
              · have h0 : pureElem i l (a.pure i l) • z₀ = 0 := by
                  rw [← pureElem_mul_idem, mul_smul, ← hz₀, ← mul_smul (idem l) (idem r.castSucc),
                    idem_mul_idem, if_neg hl, zero_smul, smul_zero]
                rw [h0]; exact hW_zero
            · apply hW_sum; intro i _; rw [Finset.sum_smul]; apply hW_sum; intro l _
              by_cases hls : l.succ = r.castSucc
              · by_cases hgt : r.succ.val < i.castSucc.val
                · have h0 : diffElem i l (a.diff i l) • z₀ = 0 := by
                    rw [← idem_mul_diffElem, mul_smul]; exact hmax_r i.castSucc _ hgt
                  rw [h0]; exact hW_zero
                · by_cases hlt : i.val < l.val
                  · have ha0 : a.qVal i l = 0 :=
                      IsSupportedIn.eq_zero_of_pos (d := d) (n := (l.val : ℤ) - (i.val : ℤ))
                        (by omega) (a.diff i l).2
                    have h0 : diffElem i l (a.diff i l) = 0 := by
                      apply ext_val
                      · intro p q; rw [diffElem_pVal, zero_pVal]
                      · intro p q; rw [diffElem_qVal, zero_qVal]; split_ifs <;> simp [ha0]
                    rw [h0, zero_smul]; exact hW_zero
                  · by_cases hil : i = l
                    · subst i
                      have h0 : diffElem l l (a.diff l l) • z₀ = 0 := by
                        have hfac : pureElem l.castSucc l.castSucc ⟨a.qVal l l, by simpa using (a.diff l l).2⟩ *
                            deltaElem l = diffElem l l (a.diff l l) :=
                          pureElem_mul_deltaElem_diag l ⟨a.qVal l l, by simpa using (a.diff l l).2⟩
                        rw [← hfac, mul_smul, ← idem_mul_deltaTotal_castSucc, mul_smul, hz₀_eq,
                          ← mul_smul (deltaTotal (T := T) (d := d)) (deltaTotal (T := T) (d := d)),
                          deltaTotal_mul_deltaTotal, zero_smul, smul_zero, smul_zero]
                      rw [h0]; exact hW_zero
                    · by_cases hir : i = r
                      · subst i
                        have hics : r.castSucc = l.succ := hls.symm
                        have heq : diffElem r l (a.diff r l) • z₀ =
                            deltaTotal (T := T) (d := d) •
                              (pureElem r.succ l.succ ⟨(a.diff r l).1, by
                                have hdeg : (l.succ.val : ℤ) - (r.succ.val : ℤ) = (l.val : ℤ) - (r.val : ℤ) := by simp
                                rw [hdeg]; exact (a.diff r l).2⟩ • z₀) := by
                          have hfac := deltaElem_mul_pureElem_subdiag r l hics (a.diff r l)
                          rw [← hfac, mul_smul, ← deltaTotal_mul_idem_succ, mul_smul,
                            ← mul_smul (idem r.succ), idem_mul_pureElem]
                        rw [heq]
                        apply hW_mem_bot
                        rw [← mul_smul, idem_mul_pureElem]
                      · have his : i.castSucc = r.succ := by
                          have hlval : l.val + 1 = r.val := by
                            have := congrArg Fin.val hls; simpa using this
                          have hil' : i.val ≠ l.val := fun h ↦ hil (Fin.ext h)
                          have hir' : i.val ≠ r.val := fun h ↦ hir (Fin.ext h)
                          ext; simp only [Fin.val_castSucc, Fin.val_succ] at hgt ⊢; omega
                        apply hW_mem_top
                        rw [← his, ← mul_smul, idem_mul_diffElem]
              · have h0 : diffElem i l (a.diff i l) • z₀ = 0 := by
                  rw [← diffElem_mul_idem, mul_smul, ← hz₀, ← mul_smul (idem l.succ) (idem r.castSucc),
                    idem_mul_idem, if_neg hls, zero_smul, smul_zero]
                rw [h0]; exact hW_zero }
    have hW_ne_bot : W ≠ ⊥ := by
      intro hWbot
      let z : Y := idem (T := T) (d := d) r.succ • y_top
      have hz_mem : z ∈ W := by
        have hz1 : idem (T := T) (d := d) r.succ • z = z := by
          simp only [z, ← mul_smul, idem_mul_idem, ↓reduceIte]
        have hz0 : idem (T := T) (d := d) r.castSucc • z = 0 := by
          simp only [z, ← mul_smul, idem_mul_idem, if_neg ((by intro h'; have := congrArg Fin.val h'; simp at this : r.castSucc ≠ r.succ)), zero_smul]
        exact ⟨by rw [hz1, hz0, add_zero], 0, smul_zero _, by rw [hz0, smul_zero]⟩
      rw [hWbot] at hz_mem
      have : idem (T := T) (d := d) j • y_top = 0 := by rw [hj_eq]; exact hz_mem
      exact hy_top this
    have hWtop : W = ⊤ := (hsimple W).resolve_left hW_ne_bot
    intro n x hx hdx
    change x ∈ ToDG.grading (T := T) (d := d) (M := Y) n at hx
    have hdx' : deltaTotal (T := T) (d := d) • x.val = 0 := congrArg ToDG.val hdx
    by_cases hn : -(d : ℤ) ≤ n ∧ n ≤ 0
    · let l : Fin (d + 1) := ⟨(-n).toNat, by omega⟩
      have hlx : idem (T := T) (d := d) l • x.val = x.val := by
        have hx' : idem (T := T) (d := d) l • x = x := by
          simp only [ToDG.grading, dif_pos hn] at hx; exact hx
        exact congrArg ToDG.val hx'
      have hxW : x.val ∈ W := hWtop ▸ trivial
      rcases hxW with ⟨hxsum, w, hw, hx0⟩
      by_cases hlr : l = r.castSucc
      · have hnr : (-n).toNat = r.val := by
          have := congrArg Fin.val hlr; simpa [l] using this
        have hn1 : -(d : ℤ) ≤ n - 1 ∧ n - 1 ≤ 0 := by omega
        have hidx : (⟨(-(n - 1)).toNat, by omega⟩ : Fin (d + 1)) = r.succ := by
          ext; simp; omega
        refine ⟨⟨w⟩, ?_, ?_⟩
        · change (⟨w⟩ : ToDG T d Y) ∈ ToDG.grading (T := T) (d := d) (M := Y) (n - 1)
          simp only [ToDG.grading, dif_pos hn1, Submodule.mem_mk, AddSubmonoid.mem_mk,
            AddSubsemigroup.mem_mk, Set.mem_setOf_eq, hidx]
          exact ToDG.ext hw
        · exact ToDG.ext (by
            change deltaTotal (T := T) (d := d) • w = x.val
            rw [← hx0, ← hlr, hlx])
      · by_cases hlrs : l = r.succ
        · have hxU : x.val ∈ U := ⟨hj_eq ▸ hlrs ▸ hlx, hdx'⟩
          rw [hUbot] at hxU
          exact ⟨0, Submodule.zero_mem _, ToDG.ext (by
            change deltaTotal (T := T) (d := d) • (0 : Y) = x.val
            rw [smul_zero, hxU])⟩
        · have hxzero : x.val = 0 := by
            calc x.val = idem (T := T) (d := d) l • x.val := hlx.symm
              _ = idem (T := T) (d := d) l • (idem (T := T) (d := d) r.succ • x.val + idem (T := T) (d := d) r.castSucc • x.val) := by rw [hxsum]
              _ = (idem (T := T) (d := d) l * idem (T := T) (d := d) r.succ) • x.val + (idem (T := T) (d := d) l * idem (T := T) (d := d) r.castSucc) • x.val := by
                  rw [smul_add, ← mul_smul, ← mul_smul]
              _ = 0 := by rw [idem_mul_idem, idem_mul_idem, if_neg hlrs, if_neg hlr]; simp
          exact ⟨0, Submodule.zero_mem _, ToDG.ext (by
            change deltaTotal (T := T) (d := d) • (0 : Y) = x.val
            rw [smul_zero, hxzero])⟩
    · have hx0 : x = 0 := by simpa [ToDG.grading, hn] using hx
      exact ⟨0, Submodule.zero_mem _, by rw [map_zero, hx0]⟩
  · right
    have hconc : ∀ z : Y, idem j • z = z := fun z ↦ (show z ∈ U from hUtop ▸ trivial).1
    have hdelta : ∀ z : Y, deltaTotal • z = 0 := fun z ↦ (show z ∈ U from hUtop ▸ trivial).2
    have hact : ∀ (a : LineAlg T d) (z : Y), a • z = pureElem j j (a.pure j j) • z :=
      fun a z ↦ act_on_top_cocycle j hmax z (hconc z) (hdelta z) a
    let modS₀ : Module (LineAlg T d) (LayerZeroWrap Y) :=
      { smul := fun a z ↦ ⟨pureElem (T := T) (d := d) j j ⟨a.pVal 0 0, by simpa using (a.pure 0 0).2⟩ • z.val⟩
        one_smul := fun z ↦ by
          apply congrArg LayerZeroWrap.mk
          have hp : (1 : LineAlg T d).pVal 0 0 = 1 := by simp [one_pVal]
          have h1 : pureElem (T := T) (d := d) j j
              ⟨(1 : LineAlg T d).pVal 0 0, by simpa using ((1 : LineAlg T d).pure 0 0).2⟩ = idem j := by
            have : pureElem (T := T) (d := d) j j
                ⟨(1 : LineAlg T d).pVal 0 0, by simpa using ((1 : LineAlg T d).pure 0 0).2⟩ =
                pureElem j j ⟨1, by simpa using SetLike.one_mem_graded T.grading⟩ :=
              congrArg (pureElem j j) (Subtype.ext hp)
            rw [this, pureElem_diag_one]
          exact (congrArg (· • z.val) h1).trans (hconc z.val)
        mul_smul := fun a b z ↦ by
          apply congrArg LayerZeroWrap.mk
          change pureElem (T := T) (d := d) j j ⟨(a * b).pVal 0 0, _⟩ • z.val =
            pureElem (T := T) (d := d) j j ⟨a.pVal 0 0, _⟩ •
              (pureElem (T := T) (d := d) j j ⟨b.pVal 0 0, _⟩ • z.val)
          rw [← mul_smul, pureElem_diag_mul j (a.pVal 0 0) (b.pVal 0 0)
            (by simpa using (a.pure 0 0).2) (by simpa using (b.pure 0 0).2)]
          exact pureElem_diag_smul_eq_of_sub_inDiffRange j hconc hdelta _ _
            (mul_pVal_diag_sub_inDiffRange a b 0) z.val
        smul_zero := fun a ↦ congrArg LayerZeroWrap.mk (smul_zero _)
        smul_add := fun a x y ↦ congrArg LayerZeroWrap.mk (smul_add _ x.val y.val)
        add_smul := fun a b z ↦ by
          apply congrArg LayerZeroWrap.mk
          have ha0 : a.pVal 0 0 ∈ T.grading 0 := by simpa using (a.pure 0 0).2
          have hb0 : b.pVal 0 0 ∈ T.grading 0 := by simpa using (b.pure 0 0).2
          change pureElem (T := T) (d := d) j j ⟨(a + b).pVal 0 0, _⟩ • z.val =
            pureElem (T := T) (d := d) j j ⟨a.pVal 0 0, _⟩ • z.val +
              pureElem (T := T) (d := d) j j ⟨b.pVal 0 0, _⟩ • z.val
          have hadd : pureElem (T := T) (d := d) j j
              ⟨a.pVal 0 0 + b.pVal 0 0, by simpa only [sub_self] using Submodule.add_mem _ ha0 hb0⟩ =
              pureElem j j ⟨a.pVal 0 0, by simpa using ha0⟩ +
              pureElem j j ⟨b.pVal 0 0, by simpa using hb0⟩ :=
            pureElem_diag_add j _ _ ha0 hb0
          exact (congrArg (· • z.val) hadd).trans (add_smul _ _ z.val)
        zero_smul := fun z ↦ by
          apply congrArg LayerZeroWrap.mk
          change pureElem (T := T) (d := d) j j ⟨(0 : LineAlg T d).pVal 0 0, _⟩ • z.val = 0
          have h0 : pureElem (T := T) (d := d) j j
              ⟨(0 : LineAlg T d).pVal 0 0, by simpa using ((0 : LineAlg T d).pure 0 0).2⟩ = 0 :=
            pureElem_diag_zero j
          rw [h0, zero_smul] }
    let S₀ : ModuleCat.{u} (LineAlg T d) := @ModuleCat.of (LineAlg T d) _ (LayerZeroWrap Y) _ modS₀
    have hS₀ : IsLayerZero S₀ := fun z ↦ by
      apply congrArg LayerZeroWrap.mk
      have hp : (idem (T := T) (d := d) 0).pVal 0 0 = 1 := by simp [idem_pVal]
      have h1 : pureElem (T := T) (d := d) j j
          ⟨(idem (T := T) (d := d) 0).pVal 0 0,
            by simpa only [sub_self] using (by simpa using ((idem (T := T) (d := d) 0).pure 0 0).2 : (idem (T := T) (d := d) 0).pVal 0 0 ∈ T.grading 0)⟩ = idem j := by
        have : pureElem (T := T) (d := d) j j
            ⟨(idem (T := T) (d := d) 0).pVal 0 0,
              by simpa only [sub_self] using (by simpa using ((idem (T := T) (d := d) 0).pure 0 0).2 : (idem (T := T) (d := d) 0).pVal 0 0 ∈ T.grading 0)⟩ =
            pureElem j j ⟨1, by simpa only [sub_self] using SetLike.one_mem_graded T.grading⟩ :=
          congrArg (pureElem j j) (Subtype.ext hp)
        rw [this, pureElem_diag_one]
      change pureElem (T := T) (d := d) j j ⟨(idem (T := T) (d := d) 0).pVal 0 0, _⟩ • z.val = z.val
      rw [h1, hconc z.val]
    have hS₀fin : IsFiniteDimMod S₀ := by
      letI : Module k Y := Module.compHom Y (algebraMap k (LineAlg T d))
      letI : Module k S₀ := Module.compHom S₀ (algebraMap k (LineAlg T d))
      have : Module.Finite k Y := hYfin
      let e : Y ≃ₗ[k] S₀ :=
        { toFun := LayerZeroWrap.mk
          invFun := LayerZeroWrap.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun c z ↦ by
            apply congrArg LayerZeroWrap.mk
            change algebraMap k (LineAlg T d) c • z =
              pureElem (T := T) (d := d) j j ⟨(algebraMap k (LineAlg T d) c).pVal 0 0, _⟩ • z
            rw [hact (algebraMap k (LineAlg T d) c) z]
            have heq : (algebraMap k (LineAlg T d) c).pVal j j =
                (algebraMap k (LineAlg T d) c).pVal 0 0 := by
              change (c • LineAlg.one (T := T) (d := d)).pVal j j =
                (c • LineAlg.one (T := T) (d := d)).pVal 0 0
              simp [smul_pVal, one_pVal]
            congr 2; exact Subtype.ext heq }
      exact Module.Finite.equiv e
    let isoHom : Y ⟶ layerShift S₀ hS₀ j :=
      letI : Module (LineAlg T d) (LayerShiftCarrier S₀ j) := layerShiftModule S₀ hS₀ j
      ModuleCat.ofHom
        { toFun := fun z ↦ ⟨⟨z⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun a z ↦ by
            apply congrArg LayerShiftCarrier.mk
            apply congrArg LayerZeroWrap.mk
            change a • z = pureElem (T := T) (d := d) j j
              ⟨(pureElem (T := T) (d := d) 0 0 ⟨a.pVal j j, _⟩).pVal 0 0, _⟩ • z
            rw [hact a z]
            congr 2 }
    let isoInv : layerShift S₀ hS₀ j ⟶ Y :=
      letI : Module (LineAlg T d) (LayerShiftCarrier S₀ j) := layerShiftModule S₀ hS₀ j
      ModuleCat.ofHom
        { toFun := fun z ↦ z.val.val
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun a z ↦ by
            change pureElem (T := T) (d := d) j j
              ⟨(pureElem (T := T) (d := d) 0 0 ⟨a.pVal j j, _⟩).pVal 0 0, _⟩ • z.val.val = a • z.val.val
            rw [hact a z.val.val]
            congr 2 }
    let iso : Y ≅ layerShift S₀ hS₀ j :=
      { hom := isoHom
        inv := isoInv
        hom_inv_id := by ext; rfl
        inv_hom_id := by ext; rfl }
    exact ⟨j, S₀, hS₀, hS₀fin, ⟨iso⟩⟩

/-- **Main theorem of Claim 115 §2 eq. (4)**: if `X` is a finite-dimensional `LineAlg T d`-module
satisfying `Ext¹_{LineAlg T d}(X, Z) = 0` for all finite-dimensional acyclic modules `Z`,
then for every finite-dimensional `LineAlg T d`-module `Y`:
- `extToDerived 0 : Ext⁰(X, Y) → Hom_{D(T)}(toDG X, toDG Y)` is surjective;
- `extToDerived (n + 1) : Ext^{n+1}(X, Y) → Hom_{D(T)}(toDG X, (toDG Y)[n+1])` is bijective
  for all `n : ℕ`. -/
theorem extComparisonHolds_of_ext_one_acyclic [Module.Finite k T.A]
    (X : ModuleCat.{u} (LineAlg T d)) (hXfin : IsFiniteDimMod X)
    (hExt1 : ∀ Z : ModuleCat.{u} (LineAlg T d),
      IsFiniteDimMod Z → IsAcyclicMod Z → Subsingleton (Ext.{u} X Z 1))
    (Y : ModuleCat.{u} (LineAlg T d)) (hYfin : IsFiniteDimMod Y) :
    ExtComparisonHolds X Y := by
  suffices hmain : ∀ m : ℕ, ∀ (Y : ModuleCat.{u} (LineAlg T d)) (hYfin : IsFiniteDimMod Y),
      @Module.finrank k Y _ _ (Module.compHom Y (algebraMap k (LineAlg T d))) = m →
      ExtComparisonHolds X Y by
    exact hmain _ Y hYfin rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Y hYfin hrank
    letI : Module k Y := Module.compHom Y (algebraMap k (LineAlg T d))
    have : Module.Finite k Y := hYfin
    by_cases hsub : Subsingleton Y
    · have hYac : IsAcyclicMod Y := fun n x _ _ ↦
        ⟨0, Submodule.zero_mem _, by rw [map_zero]; exact ToDG.ext (@Subsingleton.elim Y hsub 0 x.val)⟩
      exact extComparisonHolds_of_isAcyclicMod hExt1 hYfin hYac
    · have hYnontriv : Nontrivial Y := not_subsingleton_iff_nontrivial.mp hsub
      by_cases hsimple : ∀ U : Submodule (LineAlg T d) Y, U = ⊥ ∨ U = ⊤
      · rcases simple_isAcyclic_or_layerShift Y hYfin hYnontriv hsimple with
          hYac | ⟨j, S₀, hS₀, hS₀fin, ⟨iso⟩⟩
        · exact extComparisonHolds_of_isAcyclicMod hExt1 hYfin hYac
        · exact extComparisonHolds_of_iso iso.symm
            (extComparisonHolds_layerShift hXfin hExt1 S₀ hS₀ hS₀fin j)
      · push_neg at hsimple
        obtain ⟨U, hUbot, hUtop⟩ := hsimple
        let Y₁ : ModuleCat.{u} (LineAlg T d) := ModuleCat.of (LineAlg T d) U
        let Y₃ : ModuleCat.{u} (LineAlg T d) := ModuleCat.of (LineAlg T d) (Y ⧸ U)
        let S : ShortComplex (ModuleCat.{u} (LineAlg T d)) :=
          { X₁ := Y₁, X₂ := Y, X₃ := Y₃
            f := ModuleCat.ofHom U.subtype
            g := ModuleCat.ofHom U.mkQ
            zero := by ext x; exact (Submodule.Quotient.mk_eq_zero U).mpr x.2 }
        have hS : S.ShortExact := by
          have : Mono S.f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
          have : Epi S.g := (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective U)
          have hex : S.Exact := by
            rw [ShortComplex.moduleCat_exact_iff]
            intro y hy
            exact ⟨⟨y, (Submodule.Quotient.mk_eq_zero U).mp hy⟩, rfl⟩
          exact ShortComplex.ShortExact.mk hex
        letI : Module k Y₁ := Module.compHom Y₁ (algebraMap k (LineAlg T d))
        letI : Module k Y₃ := Module.compHom Y₃ (algebraMap k (LineAlg T d))
        let UK : Submodule k Y :=
          { carrier := U
            add_mem' := fun hx hy ↦ U.add_mem hx hy
            zero_mem' := U.zero_mem
            smul_mem' := fun c _ hx ↦ U.smul_mem (algebraMap k (LineAlg T d) c) hx }
        have hY₁fin : IsFiniteDimMod Y₁ := by
          let ιK : Y₁ →ₗ[k] Y :=
            { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          exact Module.Finite.of_injective ιK Subtype.val_injective
        have hY₃fin : IsFiniteDimMod Y₃ := by
          let πK : Y →ₗ[k] Y₃ :=
            { toFun := U.mkQ, map_add' := map_add U.mkQ,
              map_smul' := fun c y ↦ map_smul U.mkQ (algebraMap k (LineAlg T d) c) y }
          exact Module.Finite.of_surjective πK (Submodule.mkQ_surjective U)
        have heq₁ : @Module.finrank k Y₁ _ _ (Module.compHom Y₁ (algebraMap k (LineAlg T d))) =
            Module.finrank k UK := by
          let e₁ : Y₁ ≃ₗ[k] UK :=
            { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
              map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          exact e₁.finrank_eq
        have heq₃ : @Module.finrank k Y₃ _ _ (Module.compHom Y₃ (algebraMap k (LineAlg T d))) =
            Module.finrank k (Y ⧸ UK) := by
          let πK : Y →ₗ[k] Y₃ :=
            { toFun := U.mkQ, map_add' := map_add U.mkQ,
              map_smul' := fun c y ↦ map_smul U.mkQ (algebraMap k (LineAlg T d) c) y }
          have hker : LinearMap.ker πK = UK := by
            ext y; exact Submodule.Quotient.mk_eq_zero U
          let e₃ : (Y ⧸ UK) ≃ₗ[k] Y₃ :=
            (Submodule.quotEquivOfEq UK (LinearMap.ker πK) hker.symm).trans
              (LinearMap.quotKerEquivOfSurjective πK (Submodule.mkQ_surjective U))
          exact e₃.finrank_eq.symm
        have hadd := Submodule.finrank_quotient_add_finrank UK
        have hUK_pos : 0 < Module.finrank k UK := by
          have : Nontrivial UK := by
            have hne : UK ≠ ⊥ := fun h ↦ hUbot (by ext x; exact Set.ext_iff.mp (congrArg SetLike.coe h) x)
            exact Submodule.nontrivial_iff_ne_bot.mpr hne
          exact Module.finrank_pos
        have hQ_pos : 0 < Module.finrank k (Y ⧸ UK) := by
          have : Nontrivial (Y ⧸ UK) := by
            have hne : UK ≠ ⊤ := fun h ↦ hUtop (by ext x; exact Set.ext_iff.mp (congrArg SetLike.coe h) x)
            exact Submodule.Quotient.nontrivial_iff.mpr hne
          exact Module.finrank_pos
        have hr₁ : @Module.finrank k Y₁ _ _ (Module.compHom Y₁ (algebraMap k (LineAlg T d))) < m := by
          rw [heq₁, ← hrank]; omega
        have hr₃ : @Module.finrank k Y₃ _ _ (Module.compHom Y₃ (algebraMap k (LineAlg T d))) < m := by
          rw [heq₃, ← hrank]; omega
        exact extComparisonHolds_of_shortExact hS
          (ih _ hr₁ Y₁ hY₁fin rfl) (ih _ hr₃ Y₃ hY₃fin rfl)

end SimpleClassification

end IntegralARC.Line
