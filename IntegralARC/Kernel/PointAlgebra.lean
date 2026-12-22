/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TwistedEnd

/-! # Rows of a twisted complex as elements of an algebra

For a finite twisted complex `T` over `A` we add one free generator of degree `0`. In the
endomorphism algebra of the sum, the algebra `A`, the endomorphisms of `T`, and the rows
`(x_a)_{a ∈ ι}` are all elements of one DG algebra: a row is `∑ a, pt (x a) * cell a`. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.PointAlg

open DifferentialGraded TwistEnd
open scoped BigOperators

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}
  {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data A ι)

/-- `T` with one free generator added. -/
def ext : TwistCol.Data A (Unit ⊕ ι) where
  deg := Sum.elim (fun _ ↦ 0) T.deg
  f := Sum.elim (fun _ ↦ 1) T.f
  f_mem i := by rcases i with _ | i; exacts [SetLike.one_mem_graded _, T.f_mem i]
  f_idem i := by rcases i with _ | i; exacts [one_mul _, T.f_idem i]
  f_d i := by rcases i with _ | i; exacts [A.d_one, T.f_d i]
  δ j i := match j, i with | .inr j, .inr i => T.δ j i | _, _ => 0
  δ_mem j i := by
    rcases j with _ | j <;> rcases i with _ | i
    exacts [zero_mem _, zero_mem _, zero_mem _, T.δ_mem j i]
  δ_left j i := by
    rcases j with _ | j <;> rcases i with _ | i
    exacts [mul_zero _, mul_zero _, mul_zero _, T.δ_left j i]
  δ_right j i := by
    rcases j with _ | j <;> rcases i with _ | i
    exacts [zero_mul _, zero_mul _, zero_mul _, T.δ_right j i]
  mc j l := by
    rw [Fintype.sum_sum_type]
    rcases j with _ | j <;> rcases l with _ | l
    · simp
    · simp
    · simp
    · simpa using T.mc j l

/-- The endomorphism algebra of `ext T`. -/
abbrev alg : DifferentialGradedAlgebra.{0, 0} k := TwistEnd.dga (ext T)

/-- `A` as the endomorphisms of the free generator. -/
def ptFun (u : A.A) : Mat (ext T) where
  mat j i := match j, i with | .inl _, .inl _ => u | _, _ => 0
  cut j i := by
    rcases j with _ | j <;> rcases i with _ | i
    exacts [⟨one_mul _, mul_one _⟩, ⟨mul_zero _, zero_mul _⟩, ⟨mul_zero _, zero_mul _⟩,
      ⟨mul_zero _, zero_mul _⟩]

/-- Endomorphisms of `T`. -/
def blkFun (M : Mat T) : Mat (ext T) where
  mat j i := match j, i with | .inr j, .inr i => val T M j i | _, _ => 0
  cut j i := by
    rcases j with _ | j <;> rcases i with _ | i
    exacts [⟨mul_zero _, zero_mul _⟩, ⟨mul_zero _, zero_mul _⟩, ⟨mul_zero _, zero_mul _⟩, M.cut j i]

/-- The row with the entry `T.f a` at `a`. -/
def cell (a : ι) : (alg T).A := show Mat (ext T) from
  { mat := fun j i ↦ match j, i with | .inl _, .inr i => if i = a then T.f a else 0 | _, _ => 0
    cut := fun j i ↦ by
      rcases j with _ | j <;> rcases i with _ | i
      · exact ⟨mul_zero _, zero_mul _⟩
      · change (1 : A.A) * (if i = a then T.f a else 0) = (if i = a then T.f a else 0) ∧
          (if i = a then T.f a else 0) * T.f i = (if i = a then T.f a else 0)
        split_ifs with h
        · subst h; exact ⟨one_mul _, T.f_idem _⟩
        · exact ⟨mul_zero _, zero_mul _⟩
      · exact ⟨mul_zero _, zero_mul _⟩
      · exact ⟨mul_zero _, zero_mul _⟩ }

/-- The entry at `a` of a row. -/
def row (x : (alg T).A) (a : ι) : A.A := val (ext T) x (.inl ()) (.inr a)

variable {T} in
@[simp] lemma pt_ll (u : A.A) (j i : Unit) : val (ext T) (ptFun T u) (.inl j) (.inl i) = u := rfl
@[simp] lemma pt_lr (u : A.A) (j : Unit) (i : ι) : val (ext T) (ptFun T u) (.inl j) (.inr i) = 0 := rfl
@[simp] lemma pt_r (u : A.A) (j : ι) (i : Unit ⊕ ι) : val (ext T) (ptFun T u) (.inr j) i = 0 := by
  rcases i with _ | i <;> rfl
@[simp] lemma blk_l (M : Mat T) (j : Unit) (i : Unit ⊕ ι) : val (ext T) (blkFun T M) (.inl j) i = 0 := by
  rcases i with _ | i <;> rfl
@[simp] lemma blk_rl (M : Mat T) (j : ι) (i : Unit) : val (ext T) (blkFun T M) (.inr j) (.inl i) = 0 := rfl
@[simp] lemma blk_rr (M : Mat T) (j i : ι) : val (ext T) (blkFun T M) (.inr j) (.inr i) = val T M j i := rfl
@[simp] lemma cell_ll (a : ι) (j i : Unit) : val (ext T) (cell T a) (.inl j) (.inl i) = 0 := rfl
@[simp] lemma cell_lr (a : ι) (j : Unit) (i : ι) :
    val (ext T) (cell T a) (.inl j) (.inr i) = if i = a then T.f a else 0 := rfl
@[simp] lemma cell_r (a j : ι) (i : Unit ⊕ ι) : val (ext T) (cell T a) (.inr j) i = 0 := by
  rcases i with _ | i <;> rfl
@[simp] lemma ext_deg_l (j : Unit) : (ext T).deg (.inl j) = 0 := rfl
@[simp] lemma ext_deg_r (j : ι) : (ext T).deg (.inr j) = T.deg j := rfl
@[simp] lemma ext_δ_l (j : Unit) (i : Unit ⊕ ι) : (ext T).δ (.inl j) i = 0 := by rcases i with _ | i <;> rfl
@[simp] lemma ext_δ_rl (j : ι) (i : Unit) : (ext T).δ (.inr j) (.inl i) = 0 := rfl
@[simp] lemma ext_δ_rr (j i : ι) : (ext T).δ (.inr j) (.inr i) = T.δ j i := rfl

private lemma val_mul (M N : Mat (ext T)) (j i : Unit ⊕ ι) :
    val (ext T) (M * N) j i = val _ M j (.inl ()) * val _ N (.inl ()) i +
      ∑ a : ι, val _ M j (.inr a) * val _ N (.inr a) i := by
  change ∑ l, _ = _
  rw [Fintype.sum_sum_type, Fintype.sum_unique]

/-- `ptFun` as a map of rings without unit. -/
def pt : A.A →ₙ+* (alg T).A where
  toFun := ptFun T
  map_zero' := TwistEnd.ext _ fun j i ↦ by rcases j with _ | j <;> rcases i with _ | i <;> rfl
  map_add' u v := TwistEnd.ext _ fun j i ↦ by
    refine Eq.trans ?_ (val_add (ext T) (ptFun T u) (ptFun T v) j i).symm
    rcases j with _ | j <;> rcases i with _ | i <;> simp
  map_mul' u v := TwistEnd.ext _ fun j i ↦ by
    refine Eq.trans ?_ (val_mul T (ptFun T u) (ptFun T v) j i).symm
    rcases j with _ | j <;> rcases i with _ | i <;> simp

/-- `blkFun` as a map of rings without unit. -/
def blk : (TwistEnd.dga T).A →ₙ+* (alg T).A :=
  let f : Mat T →ₙ+* Mat (ext T) :=
    { toFun := blkFun T
      map_zero' := TwistEnd.ext _ fun j i ↦ by rcases j with _ | j <;> rcases i with _ | i <;> rfl
      map_add' := fun u v ↦ TwistEnd.ext _ fun j i ↦ by
        refine Eq.trans ?_ (val_add (ext T) (blkFun T u) (blkFun T v) j i).symm
        rcases j with _ | j <;> rcases i with _ | i <;> simp
        rfl
      map_mul' := fun u v ↦ TwistEnd.ext _ fun j i ↦ by
        refine Eq.trans ?_ (val_mul T (blkFun T u) (blkFun T v) j i).symm
        rcases j with _ | j <;> rcases i with _ | i <;> simp
        rfl }
  f

lemma pt_mem {m : ℤ} {u : A.A} (hu : u ∈ A.grading m) : pt T u ∈ (alg T).grading m := fun j i ↦ by
  rcases j with _ | j <;> rcases i with _ | i
  · change u ∈ A.grading (m + 0 - 0); rwa [add_zero, sub_zero]
  all_goals exact zero_mem _

lemma blk_mem {m : ℤ} {M : (TwistEnd.dga T).A} (hM : M ∈ (TwistEnd.dga T).grading m) :
    blk T M ∈ (alg T).grading m := fun j i ↦ by
  rcases j with _ | j <;> rcases i with _ | i
  exacts [zero_mem _, zero_mem _, zero_mem _, hM j i]

lemma cell_mem (a : ι) : cell T a ∈ (alg T).grading (-T.deg a) := fun j i ↦ by
  rcases j with _ | j <;> rcases i with _ | i
  · exact zero_mem _
  · change (if i = a then T.f a else 0) ∈ A.grading (-T.deg a + T.deg i - 0)
    split_ifs with h
    · subst h; rw [neg_add_cancel, sub_zero]; exact T.f_mem i
    · exact zero_mem _
  · exact zero_mem _
  · exact zero_mem _

private lemma sgn_inl : TwistCol.sgn (ext T) (.inl ()) = 1 := by
  change ((0 : ℤ).negOnePow : ℤ) = 1
  simp

lemma d_pt (u : A.A) : (alg T).d (pt T u) = pt T (A.d u) := TwistEnd.ext _ fun j i ↦ by
  change dFun (ext T) (ptFun T u) j i = val (ext T) (ptFun T (A.d u)) j i
  simp only [dFun, Fintype.sum_sum_type]
  rcases j with ⟨⟩ | j <;> rcases i with ⟨⟩ | i <;> simp [TwistCol.sgn]

private lemma d_blkFun (M : Mat T) (j i : Unit ⊕ ι) :
    dFun (ext T) (blkFun T M) j i = val (ext T) (blkFun T (dLin T M)) j i := by
  simp only [dFun, Fintype.sum_sum_type]
  rcases j with ⟨⟩ | j <;> rcases i with ⟨⟩ | i
  · simp
  · simp
  · simp
  · simp only [blk_rr, ext_δ_rr, ext_δ_rl, ext_δ_l, blk_l, blk_rl, mul_zero, zero_mul, zero_add, smul_zero,
      Finset.sum_const_zero, map_zero]
    rfl

lemma d_blk (M : (TwistEnd.dga T).A) : (alg T).d (blk T M) = blk T ((TwistEnd.dga T).d M) :=
  TwistEnd.ext _ (d_blkFun T M)

lemma pt_mul_cell (a : ι) : pt T (T.f a) * cell T a = cell T a := TwistEnd.ext _ fun j i ↦ by
  refine (val_mul T (ptFun T (T.f a)) (cell T a) j i).trans ?_
  rcases j with _ | j <;> rcases i with _ | i <;> simp [T.f_idem]

private lemma val_sum_pt_cell (u : ι → A.A) (j i : Unit ⊕ ι) :
    val (ext T) (∑ c : ι, pt T (u c) * cell T c : (alg T).A) j i =
      ∑ c : ι, (val _ (ptFun T (u c)) j (.inl ()) * val _ (cell T c) (.inl ()) i +
        ∑ b : ι, val _ (ptFun T (u c)) j (.inr b) * val _ (cell T c) (.inr b) i) :=
  (val_sum _ _ _ j i).trans (Finset.sum_congr rfl fun c _ ↦ val_mul T (ptFun T (u c)) (cell T c) j i)

private lemma cell_mul_blkFun (a : ι) (M : Mat T) (j i : Unit ⊕ ι) :
    val (ext T) (cell T a) j (.inl ()) * val _ (blkFun T M) (.inl ()) i +
      ∑ b : ι, val (ext T) (cell T a) j (.inr b) * val _ (blkFun T M) (.inr b) i =
    ∑ c : ι, (val _ (ptFun T (val T M a c)) j (.inl ()) * val _ (cell T c) (.inl ()) i +
        ∑ b : ι, val _ (ptFun T (val T M a c)) j (.inr b) * val _ (cell T c) (.inr b) i) := by
  rcases j with ⟨⟩ | j <;> rcases i with ⟨⟩ | i <;> simp [(M.cut _ _).1, (M.cut _ _).2]

/-- A row times an endomorphism. -/
lemma cell_mul_blk (a : ι) (M : (TwistEnd.dga T).A) :
    cell T a * blk T M = ∑ i : ι, pt T (val T M a i) * cell T i := TwistEnd.ext _ fun j i ↦
  (val_mul T (cell T a) (blkFun T M) j i).trans
    ((cell_mul_blkFun T a M j i).trans (val_sum_pt_cell T _ j i).symm)

lemma d_cell (a : ι) :
    (alg T).d (cell T a) = -((T.deg a).negOnePow : ℤ) • ∑ i : ι, pt T (T.δ a i) * cell T i :=
  TwistEnd.ext _ fun j i ↦ by
    refine (val_dLin_homog (ext T) (cell_mem T a) j i).trans ?_
    refine Eq.trans ?_ (congrArg (-((T.deg a).negOnePow : ℤ) • ·) (val_sum_pt_cell T _ j i)).symm
    simp only [Fintype.sum_sum_type, Int.negOnePow_neg]
    have h0 : ∀ i, A.d (if i = a then T.f a else 0) = 0 := fun i ↦ by
      split_ifs; exacts [T.f_d a, map_zero _]
    rcases j with _ | j <;> rcases i with _ | i <;> simp [h0, T.δ_left, T.δ_right]

/-! ### Entries -/

lemma row_add (x y : (alg T).A) (a : ι) : row T (x + y) a = row T x a + row T y a := rfl
lemma row_sub (x y : (alg T).A) (a : ι) : row T (x - y) a = row T x a - row T y a := rfl
lemma row_neg (x : (alg T).A) (a : ι) : row T (-x) a = -row T x a := rfl
lemma row_zero (a : ι) : row T 0 a = 0 := rfl
lemma row_zsmul (n : ℤ) (x : (alg T).A) (a : ι) : row T (n • x) a = n • row T x a := rfl

lemma row_sum {κ : Type*} (s : Finset κ) (f : κ → (alg T).A) (a : ι) :
    row T (∑ c ∈ s, f c) a = ∑ c ∈ s, row T (f c) a := val_sum _ s f _ _

lemma row_right (x : (alg T).A) (a : ι) : row T x a * T.f a = row T x a := (x.cut _ _).2

lemma row_mem {m : ℤ} {x : (alg T).A} (hx : x ∈ (alg T).grading m) (a : ι) :
    row T x a ∈ A.grading (m + T.deg a) := by
  have h := hx (.inl ()) (.inr a)
  change _ ∈ A.grading (m + T.deg a - 0) at h
  rwa [sub_zero] at h

lemma row_pt_mul (u : A.A) (x : (alg T).A) (a : ι) : row T (pt T u * x) a = u * row T x a := by
  refine (val_mul T (ptFun T u) x (.inl ()) (.inr a)).trans ?_
  simp [row]

lemma row_mul_blk (x : (alg T).A) (M : (TwistEnd.dga T).A) (a : ι) :
    row T (x * blk T M) a = ∑ c : ι, row T x c * val T M c a := by
  refine (val_mul T x (blkFun T M) (.inl ()) (.inr a)).trans ?_
  exact (congrArg (· + _) (mul_zero _)).trans (zero_add _)

lemma row_d {m : ℤ} {x : (alg T).A} (hx : x ∈ (alg T).grading m) (a : ι) :
    row T ((alg T).d x) a = A.d (row T x a) - (m.negOnePow : ℤ) • ∑ c : ι, row T x c * T.δ c a := by
  refine (val_dLin_homog (ext T) hx (.inl ()) (.inr a)).trans ?_
  simp only [Fintype.sum_sum_type, sgn_inl]
  simp [row]

end IntegralARC.Kernel.PointAlg
