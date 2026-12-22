/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.Gr1Corner

/-! # The universal Morita context of a twisted complex

`plusData data` adds one free generator of degree zero to `data : TwistCol.Data U α`. Its
endomorphism algebra `TwistEnd.dga (plusData data)` carries a Morita context `plusCtx data`
(`Full`: the two corners are complementary and the `U`-corner is exactly `U`).
`MCtx.plus` and `MCtx.slice` transport contexts along enlargement and along coordinate slices.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.Kernel
  IntegralARC.Lift.FiniteDirectedDGA IntegralARC.Kernel.Env TauCeti
open scoped TensorProduct DirectSum BigOperators

variable {R : Type} [CommRing R]

/-- A Morita context whose `U`-corner is exactly `U` and complementary to the matrix corner. -/
structure MCtx.Full {U Λ : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    {data : TwistCol.Data U α} (c : MCtx data Λ) where
  ret : Λ.A →ₗ[R] U.A
  ret_mem : ∀ (n : ℤ) (x : Λ.A), x ∈ Λ.grading n → ret x ∈ U.grading n
  ret_φ : ∀ u, ret (c.φ.toLin u) = u
  φ_ret : ∀ x, c.φ.toLin (ret x) = c.φ.toLin 1 * x * c.φ.toLin 1
  φq : ∀ j, c.φ.toLin 1 * c.q j = 0
  pφ : ∀ j, c.p j * c.φ.toLin 1 = 0
  hone : c.hom.toLin 1 + c.φ.toLin 1 = 1

section Plus

variable {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]

/-- Adjoin one free generator of degree zero. -/
def plusData (data : TwistCol.Data U α) : TwistCol.Data U (Option α) where
  deg i := i.elim 0 data.deg
  f i := i.elim 1 data.f
  f_mem i := by cases i; exacts [SetLike.one_mem_graded _, data.f_mem _]
  f_idem i := by cases i; exacts [one_mul _, data.f_idem _]
  f_d i := by cases i; exacts [U.d_one, data.f_d _]
  δ
    | some j, some i => data.δ j i
    | some _, none => 0
    | none, _ => 0
  δ_mem j i := by
    rcases j with _ | j <;> rcases i with _ | i
    exacts [Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _, data.δ_mem j i]
  δ_left j i := by
    rcases j with _ | j <;> rcases i with _ | i
    exacts [mul_zero _, mul_zero _, mul_zero _, data.δ_left j i]
  δ_right j i := by
    rcases j with _ | j <;> rcases i with _ | i
    exacts [zero_mul _, zero_mul _, zero_mul _, data.δ_right j i]
  mc j l := by
    rcases j with _ | j <;> rcases l with _ | l <;> simp only [Fintype.sum_option, mul_zero, zero_mul, map_zero,
      smul_zero, add_zero, Finset.sum_const_zero, zero_add]
    exact data.mc j l

variable (data : TwistCol.Data U α)

lemma plus_ext {M N : (TwistEnd.dga (plusData data)).A}
    (h : ∀ j i, TwistEnd.val (plusData data) M j i = TwistEnd.val (plusData data) N j i) : M = N :=
  TwistEnd.ext (plusData data) h

lemma plus_val_mul (M N : (TwistEnd.dga (plusData data)).A) (j i : Option α) :
    TwistEnd.val (plusData data) (M * N) j i =
      TwistEnd.val (plusData data) M j none * TwistEnd.val (plusData data) N none i +
        ∑ l, TwistEnd.val (plusData data) M j (some l) * TwistEnd.val (plusData data) N (some l) i :=
  Fintype.sum_option _

/-- The elementary matrix with entry `r`, cut by the idempotents. -/
def plusE (a b : Option α) (r : U.A) : (TwistEnd.dga (plusData data)).A :=
  TwistEnd.single (plusData data) a b r

lemma plusE_val (a b : Option α) (r : U.A) (j i : Option α) :
    TwistEnd.val (plusData data) (plusE data a b r) j i =
      if j = a ∧ i = b then (plusData data).f a * r * (plusData data).f b else 0 := rfl

lemma plusE_mem (a b : Option α) {n : ℤ} {r : U.A} (hr : r ∈ U.grading n) :
    plusE data a b r ∈ (TwistEnd.dga (plusData data)).grading
      (n - (plusData data).deg b + (plusData data).deg a) :=
  TwistEnd.single_mem (plusData data) a b hr

lemma plusE_mul (a b a' b' : Option α) (r s : U.A) :
    plusE data a b r * plusE data a' b' s =
      if b = a' then plusE data a b' (r * (plusData data).f b * s) else 0 := by
  refine plus_ext data fun j i ↦ ?_
  have hm : TwistEnd.val (plusData data) (plusE data a b r * plusE data a' b' s) j i =
      ∑ l, TwistEnd.val (plusData data) (plusE data a b r) j l *
        TwistEnd.val (plusData data) (plusE data a' b' s) l i := rfl
  rw [hm, Finset.sum_eq_single b]
  · by_cases h : b = a'
    · subst h
      rw [if_pos rfl, plusE_val, plusE_val, plusE_val]
      by_cases hj : j = a <;> by_cases hi : i = b' <;> simp only [hj, hi, and_self, and_true, and_false, true_and,
        false_and, if_true, if_false, mul_zero, zero_mul]
      simp only [← mul_assoc]
      rw [mul_assoc _ ((plusData data).f b) ((plusData data).f b), (plusData data).f_idem]
    · rw [if_neg h, plusE_val, plusE_val, if_neg (fun hh : b = a' ∧ i = b' ↦ h hh.1), mul_zero]; rfl
  · intro l _ hl
    rw [plusE_val, if_neg (fun hh ↦ hl hh.2), zero_mul]
  · simp

/-- The universal Morita context. -/
def plusCtx : MCtx data (TwistEnd.dga (plusData data)) where
  φ :=
    { toLin :=
        { toFun := fun u ↦ plusE data none none u
          map_add' := fun u v ↦ plus_ext data fun j i ↦ by
            change _ = TwistEnd.val _ (plusE data none none u) j i + TwistEnd.val _ (plusE data none none v) j i
            simp only [plusE_val]
            split_ifs
            · rw [mul_add, add_mul]
            · rw [add_zero]
          map_smul' := fun r u ↦ plus_ext data fun j i ↦ by
            change _ = r • TwistEnd.val _ (plusE data none none u) j i
            simp only [plusE_val]
            split_ifs
            · rw [mul_smul_comm, smul_mul_assoc]
            · rw [smul_zero] }
      map_mul := fun u v ↦ by
        change plusE data none none (u * v) = plusE data none none u * plusE data none none v
        rw [plusE_mul, if_pos rfl]
        change _ = plusE data none none (u * 1 * v)
        rw [mul_one]
      map_grading := fun n u hu ↦ by
        have h := plusE_mem data none none hu
        change _ ∈ (TwistEnd.dga (plusData data)).grading (n - 0 + 0) at h
        rwa [sub_zero, add_zero] at h
      map_d := fun u ↦ by
        induction u using DirectSum.Decomposition.inductionOn U.grading with
        | zero => simp only [map_zero]
        | add a b ha hb => simp only [map_add, ha, hb]
        | @homogeneous n u =>
          have h := plusE_mem data none none u.2
          change _ ∈ (TwistEnd.dga (plusData data)).grading (n - 0 + 0) at h
          rw [sub_zero, add_zero] at h
          refine plus_ext data fun j i ↦ ?_
          refine Eq.trans ?_ (TwistEnd.val_dLin_homog (plusData data) h j i).symm
          change TwistEnd.val _ (plusE data none none (U.d u.1)) j i = _
          simp only [Fintype.sum_option, plusE_val]
          rcases j with _ | j <;> rcases i with _ | i <;>
            simp [plusData, TwistCol.sgn] }
  q j := plusE data (some j) none 1
  p j := plusE data none (some j) 1
  q_mem j := by
    have h := plusE_mem data (some j) none (SetLike.one_mem_graded U.grading)
    change _ ∈ (TwistEnd.dga (plusData data)).grading (0 - 0 + data.deg j) at h
    rwa [sub_zero, zero_add] at h
  p_mem j := by
    have h := plusE_mem data none (some j) (SetLike.one_mem_graded U.grading)
    change _ ∈ (TwistEnd.dga (plusData data)).grading (0 - data.deg j + 0) at h
    rwa [zero_sub, add_zero] at h
  q_f j := by
    change plusE data (some j) none 1 * plusE data none none (data.f j) = _
    rw [plusE_mul, if_pos rfl]
    refine plus_ext data fun a b ↦ ?_
    simp only [plusE_val]
    split_ifs
    · change data.f j * (1 * 1 * data.f j) * 1 = data.f j * 1 * 1
      simp only [one_mul, mul_one, data.f_idem]
    · rfl
  f_p j := by
    change plusE data none none (data.f j) * plusE data none (some j) 1 = _
    rw [plusE_mul, if_pos rfl]
    refine plus_ext data fun a b ↦ ?_
    simp only [plusE_val]
    split_ifs
    · change 1 * (data.f j * 1 * 1) * data.f j = 1 * 1 * data.f j
      simp only [one_mul, mul_one, data.f_idem]
    · rfl
  pq l j := by
    change _ = if l = j then plusE data none none (data.f j) else 0
    rw [plusE_mul]
    by_cases h : l = j
    · subst h
      rw [if_pos rfl, if_pos rfl]
      change plusE data none none (1 * data.f l * 1) = _
      rw [one_mul, mul_one]
    · rw [if_neg h, if_neg (fun hh ↦ h (Option.some.inj hh))]
  d_q j := by
    have h := plusE_mem data (some j) none (SetLike.one_mem_graded U.grading)
    refine plus_ext data fun a b ↦ ?_
    refine (TwistEnd.val_dLin_homog (plusData data) h a b).trans ?_
    have hR : TwistEnd.val (plusData data) (∑ k, plusE data (some k) none 1 * plusE data none none (data.δ k j)) a b =
        ∑ k, TwistEnd.val (plusData data) (plusE data (some k) none (data.δ k j)) a b := by
      refine Eq.trans ?_ (Finset.sum_congr rfl fun k _ ↦ congrArg (fun M ↦ TwistEnd.val (plusData data) M a b)
        (show plusE data (some k) none 1 * plusE data none none (data.δ k j) = plusE data (some k) none (data.δ k j) by
          rw [plusE_mul, if_pos rfl]
          change plusE data (some k) none (1 * 1 * data.δ k j) = _
          rw [one_mul, one_mul]))
      exact map_sum (⟨⟨fun M : (TwistEnd.dga (plusData data)).A ↦ TwistEnd.val (plusData data) M a b, rfl⟩,
        fun _ _ ↦ rfl⟩ : (TwistEnd.dga (plusData data)).A →+ U.A) _ _
    refine Eq.trans ?_ hR.symm
    simp only [Fintype.sum_option, plusE_val]
    rcases a with _ | a <;> rcases b with _ | b <;>
      simp [plusData, TwistCol.sgn, data.f_d, data.δ_right, data.δ_left, apply_ite U.d]
  d_p l := by
    have h := plusE_mem data none (some l) (SetLike.one_mem_graded U.grading)
    have h' : plusE data none (some l) 1 ∈ (TwistEnd.dga (plusData data)).grading (-data.deg l) := by
      change _ ∈ (TwistEnd.dga (plusData data)).grading (0 - data.deg l + 0) at h
      rwa [zero_sub, add_zero] at h
    refine plus_ext data fun a b ↦ ?_
    refine (TwistEnd.val_dLin_homog (plusData data) h' a b).trans ?_
    have hR : TwistEnd.val (plusData data) (-(((data.deg l).negOnePow : ℤ) •
        ∑ k, plusE data none none (data.δ l k) * plusE data none (some k) 1)) a b =
        -(((data.deg l).negOnePow : ℤ) • ∑ k, TwistEnd.val (plusData data) (plusE data none (some k) (data.δ l k)) a b) := by
      have h2 : TwistEnd.val (plusData data) (∑ k, plusE data none none (data.δ l k) * plusE data none (some k) 1) a b =
          ∑ k, TwistEnd.val (plusData data) (plusE data none (some k) (data.δ l k)) a b := by
        refine Eq.trans ?_ (Finset.sum_congr rfl fun k _ ↦ congrArg (fun M ↦ TwistEnd.val (plusData data) M a b)
          (show plusE data none none (data.δ l k) * plusE data none (some k) 1 = plusE data none (some k) (data.δ l k) by
            rw [plusE_mul, if_pos rfl]
            change plusE data none (some k) (data.δ l k * 1 * 1) = _
            rw [mul_one, mul_one]))
        exact map_sum (⟨⟨fun M : (TwistEnd.dga (plusData data)).A ↦ TwistEnd.val (plusData data) M a b, rfl⟩,
          fun _ _ ↦ rfl⟩ : (TwistEnd.dga (plusData data)).A →+ U.A) _ _
      rw [← h2]; rfl
    refine Eq.trans ?_ hR.symm
    simp only [Fintype.sum_option, plusE_val]
    rcases a with _ | a <;> rcases b with _ | b <;>
      simp [plusData, TwistCol.sgn, data.f_d, data.δ_right, data.δ_left, apply_ite U.d, Int.negOnePow_neg]

/-- The universal Morita context is full. -/
def plusFull : (plusCtx data).Full where
  ret :=
    { toFun := fun M ↦ TwistEnd.val (plusData data) M none none
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ret_mem n x hx := by
    have h := hx none none
    change _ ∈ U.grading (n + 0 - 0) at h
    rwa [add_zero, sub_zero] at h
  ret_φ u := by
    change 1 * u * 1 = u
    rw [one_mul, mul_one]
  φ_ret x := by
    refine plus_ext data fun j i ↦ ?_
    change TwistEnd.val _ (plusE data none none (TwistEnd.val (plusData data) x none none)) j i =
      TwistEnd.val _ (plusE data none none 1 * x * plusE data none none 1) j i
    rw [plus_val_mul, plus_val_mul]
    simp only [plusE_val]
    rcases j with _ | j <;> rcases i with _ | i <;> simp [plusData]
  φq j := by
    change plusE data none none 1 * plusE data (some j) none 1 = 0
    rw [plusE_mul, if_neg (by simp)]
  pφ j := by
    change plusE data none (some j) 1 * plusE data none none 1 = 0
    rw [plusE_mul, if_neg (by simp)]
  hone := by
    rw [MCtx.hom_one]
    refine plus_ext data fun a b ↦ ?_
    have h1 : ∀ j, (plusCtx data).q j * (plusCtx data).p j = plusE data (some j) (some j) 1 := fun j ↦ by
      change plusE data (some j) none 1 * plusE data none (some j) 1 = _
      rw [plusE_mul, if_pos rfl]
      change plusE data (some j) (some j) (1 * 1 * 1) = _
      rw [one_mul, one_mul]
    have hS : TwistEnd.val (plusData data) (∑ j, (plusCtx data).q j * (plusCtx data).p j) a b =
        ∑ j, TwistEnd.val (plusData data) (plusE data (some j) (some j) 1) a b := by
      refine Eq.trans ?_ (Finset.sum_congr rfl fun k _ ↦ congrArg (fun M ↦ TwistEnd.val (plusData data) M a b) (h1 k))
      exact map_sum (⟨⟨fun M : (TwistEnd.dga (plusData data)).A ↦ TwistEnd.val (plusData data) M a b, rfl⟩,
        fun _ _ ↦ rfl⟩ : (TwistEnd.dga (plusData data)).A →+ U.A) _ _
    change TwistEnd.val (plusData data) (∑ j, (plusCtx data).q j * (plusCtx data).p j) a b +
      TwistEnd.val (plusData data) (plusE data none none 1) a b = Matrix.diagonal (plusData data).f a b
    rw [hS, Matrix.diagonal_apply]
    simp only [plusE_val]
    rcases a with _ | a <;> rcases b with _ | b <;> simp [plusData, data.f_idem, ite_and, eq_comm]

end Plus

namespace MCtx

variable {U T Λ : DifferentialGradedAlgebra.{0, 0} R} {α D : Type} [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D]

/-- A context for `data` with orthogonal corners is a context for `plusData data`. -/
def plus {data : TwistCol.Data U α} (c : MCtx data Λ) (hq : ∀ j, c.φ.toLin 1 * c.q j = 0)
    (hp : ∀ j, c.p j * c.φ.toLin 1 = 0) : MCtx (plusData data) Λ where
  φ := c.φ
  q j := j.elim (c.φ.toLin 1) c.q
  p j := j.elim (c.φ.toLin 1) c.p
  q_mem j := by cases j; exacts [c.φ.one_mem, c.q_mem _]
  p_mem j := by
    cases j
    · change c.φ.toLin 1 ∈ Λ.grading (-0)
      rw [neg_zero]; exact c.φ.one_mem
    · exact c.p_mem _
  q_f j := by cases j; exacts [c.φ.one_idem, c.q_f _]
  f_p j := by cases j; exacts [c.φ.one_idem, c.f_p _]
  pq l j := by
    rcases l with _ | l <;> rcases j with _ | j
    · exact c.φ.one_idem
    · exact hq j
    · exact hp l
    · change c.p l * c.q j = if some l = some j then c.φ.toLin (data.f j) else 0
      rw [c.pq]; simp only [Option.some.injEq]
  d_q j := by
    rcases j with _ | j
    · change Λ.d (c.φ.toLin 1) = _
      rw [c.φ.one_d, Fintype.sum_option]
      simp [plusData]
    · change Λ.d (c.q j) = _
      rw [c.d_q, Fintype.sum_option]
      simp [plusData]
  d_p l := by
    rcases l with _ | l
    · change Λ.d (c.φ.toLin 1) = _
      rw [c.φ.one_d, Fintype.sum_option]
      simp [plusData]
    · change Λ.d (c.p l) = _
      rw [c.d_p, Fintype.sum_option]
      simp [plusData]

/-- Restriction of a context along a coordinate slice `s : U → T`, `ι : α → D`. -/
def slice {dataT : TwistCol.Data T D} (c : MCtx dataT Λ) (data : TwistCol.Data U α) (s : NUHom U T)
    (ι : α → D) (hι : Function.Injective ι) (hdeg : ∀ j, dataT.deg (ι j) = data.deg j)
    (hf : ∀ j, dataT.f (ι j) = s.toLin (data.f j))
    (hδ : ∀ k j, dataT.δ (ι k) (ι j) = s.toLin (data.δ k j))
    (hδq : ∀ k j, k ∉ Set.range ι → dataT.δ k (ι j) = 0)
    (hδp : ∀ k j, k ∉ Set.range ι → dataT.δ (ι j) k = 0) : MCtx data Λ where
  φ := c.φ.comp s
  q j := c.q (ι j)
  p j := c.p (ι j)
  q_mem j := hdeg j ▸ c.q_mem (ι j)
  p_mem j := hdeg j ▸ c.p_mem (ι j)
  q_f j := by rw [NUHom.comp_toLin, ← hf, c.q_f]
  f_p j := by rw [NUHom.comp_toLin, ← hf, c.f_p]
  pq l j := by rw [c.pq, NUHom.comp_toLin, ← hf]; simp only [hι.eq_iff]
  d_q j := by
    rw [c.d_q]
    refine Eq.trans (Finset.sum_of_injOn (s := Finset.univ) ι hι.injOn (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).symm rfl
    · intro k _ hk
      rw [hδq k j (by simpa using hk), map_zero, mul_zero]
    · intro k _
      rw [NUHom.comp_toLin, hδ]
  d_p l := by
    rw [c.d_p, hdeg]
    refine congrArg (fun z ↦ -(((data.deg l).negOnePow : ℤ) • z))
      (Finset.sum_of_injOn (s := Finset.univ) ι hι.injOn (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).symm
    · intro k _ hk
      rw [hδp k l (by simpa using hk), map_zero, zero_mul]
    · intro k _
      rw [NUHom.comp_toLin, hδ]

end MCtx

end IntegralARC.Crossing
