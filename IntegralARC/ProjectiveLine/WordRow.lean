/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TwistedEnd
public import IntegralARC.Kernel.HomologicalEpiRestriction
public import IntegralARC.ProjectiveLine.WordPoly

/-!
# Scalars, rows and matrices in one DG algebra

Adding one free index to a twisted complex `T` over `A` gives a DG algebra of matrices which
contains `A`, the rows over `T`, and the endomorphisms of `T`. Identities between products
`scalar * row * matrix` can then be checked with `WordPoly`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}

/-- A family of homogeneous elements of a DG algebra with tabulated differentials is a
differential table for word polynomials. -/
theorem isDiff_of_dga (B : DifferentialGradedAlgebra.{0, 0} k) (ρ : ℕ → B.A)
    (D : ℕ → WordPoly.Poly) (odd : ℕ → Bool) (deg : ℕ → ℤ) (P : ℕ → Prop)
    (hmem : ∀ a, P a → ρ a ∈ B.grading (deg a))
    (hodd : ∀ a, P a → WordPoly.sg (odd a) = ((deg a).negOnePow : ℤ))
    (hd : ∀ a, P a → B.d (ρ a) = WordPoly.eval ρ (D a)) :
    WordPoly.IsDiff B.d.toAddMonoidHom ρ D odd P where
  one := DGA.d_one B
  letter := hd
  leibniz a ha y := by
    rw [hodd a ha]
    exact DGA.leibniz_left B (hmem a ha) y

namespace TwistStar

variable {ι : Type} [Fintype ι] (T : TwistCol.Data A ι)

/-- The complex `T` with one extra free generator in degree zero. -/
def data : TwistCol.Data A (Option ι) where
  deg i := i.elim 0 T.deg
  f i := i.elim 1 T.f
  f_mem i := by cases i with
    | none => exact SetLike.one_mem_graded A.grading
    | some i => exact T.f_mem i
  f_idem i := by cases i with
    | none => exact one_mul 1
    | some i => exact T.f_idem i
  f_d i := by cases i with
    | none => exact DGA.d_one A
    | some i => exact T.f_d i
  δ j i := j.elim 0 fun j ↦ i.elim 0 fun i ↦ T.δ j i
  δ_mem j i := by
    cases j with
    | none => exact Submodule.zero_mem _
    | some j => cases i with
      | none => exact Submodule.zero_mem _
      | some i => exact T.δ_mem j i
  δ_left j i := by
    cases j with
    | none => exact mul_zero _
    | some j => cases i with
      | none => exact mul_zero _
      | some i => exact T.δ_left j i
  δ_right j i := by
    cases j with
    | none => exact zero_mul _
    | some j => cases i with
      | none => exact zero_mul _
      | some i => exact T.δ_right j i
  mc j l := by
    cases j with
    | none => simp
    | some j => cases l with
      | none => simp
      | some l => simpa [Fintype.sum_option] using T.mc j l

/-- A scalar as a matrix. -/
def scal (u : A.A) : TwistEnd.Mat (data T) where
  mat j i := j.elim (i.elim u fun _ ↦ 0) fun _ ↦ 0
  cut j i := by
    cases j with
    | none => cases i with
      | none => exact ⟨one_mul u, mul_one u⟩
      | some i => exact ⟨mul_zero _, zero_mul _⟩
    | some j => exact ⟨mul_zero _, zero_mul _⟩

/-- A row over `T` as a matrix. -/
def row (x : ι → A.A) (hx : ∀ i, x i * T.f i = x i) : TwistEnd.Mat (data T) where
  mat j i := j.elim (i.elim 0 x) fun _ ↦ 0
  cut j i := by
    cases j with
    | none => cases i with
      | none => exact ⟨mul_zero _, zero_mul _⟩
      | some i => exact ⟨one_mul _, hx i⟩
    | some j => exact ⟨mul_zero _, zero_mul _⟩

/-- An endomorphism of `T` as a matrix. -/
def block (M : TwistEnd.Mat T) : TwistEnd.Mat (data T) where
  mat j i := j.elim 0 fun j ↦ i.elim 0 fun i ↦ M.mat j i
  cut j i := by
    cases j with
    | none => exact ⟨mul_zero _, zero_mul _⟩
    | some j => cases i with
      | none => exact ⟨mul_zero _, zero_mul _⟩
      | some i => exact M.cut j i

@[simp] lemma data_deg_none : (data T).deg none = 0 := rfl
@[simp] lemma data_deg_some (i : ι) : (data T).deg (some i) = T.deg i := rfl
@[simp] lemma data_δ_none (i : Option ι) : (data T).δ none i = 0 := rfl
@[simp] lemma data_δ_some_none (j : ι) : (data T).δ (some j) none = 0 := rfl
@[simp] lemma data_δ_some_some (j i : ι) : (data T).δ (some j) (some i) = T.δ j i := rfl
@[simp] lemma scal_none_none (u : A.A) : (scal T u).mat none none = u := rfl
@[simp] lemma scal_none_some (u : A.A) (i : ι) : (scal T u).mat none (some i) = 0 := rfl
@[simp] lemma scal_some (u : A.A) (j : ι) (i : Option ι) : (scal T u).mat (some j) i = 0 := rfl
@[simp] lemma row_none_none (x : ι → A.A) (hx) : (row T x hx).mat none none = 0 := rfl
@[simp] lemma row_none_some (x : ι → A.A) (hx) (i : ι) :
    (row T x hx).mat none (some i) = x i := rfl
@[simp] lemma row_some (x : ι → A.A) (hx) (j : ι) (i : Option ι) :
    (row T x hx).mat (some j) i = 0 := rfl
@[simp] lemma block_none (M : TwistEnd.Mat T) (i : Option ι) : (block T M).mat none i = 0 := rfl
@[simp] lemma block_some_none (M : TwistEnd.Mat T) (j : ι) :
    (block T M).mat (some j) none = 0 := rfl
@[simp] lemma block_some_some (M : TwistEnd.Mat T) (j i : ι) :
    (block T M).mat (some j) (some i) = M.mat j i := rfl

theorem scal_mul_scal (u v : A.A) : scal T u * scal T v = scal T (u * v) :=
  TwistEnd.ext _ fun j i ↦ by
    change ∑ l, (scal T u).mat j l * (scal T v).mat l i = (scal T (u * v)).mat j i
    cases j <;> cases i <;> simp [Fintype.sum_option]

theorem scal_mul_row (u : A.A) (x : ι → A.A) (hx) :
    scal T u * row T x hx = row T (fun i ↦ u * x i) (fun i ↦ by rw [mul_assoc, hx]) :=
  TwistEnd.ext _ fun j i ↦ by
    change ∑ l, (scal T u).mat j l * (row T x hx).mat l i = (row T _ _).mat j i
    cases j <;> cases i <;> simp [Fintype.sum_option]

theorem row_mul_block (x : ι → A.A) (hx) (M : TwistEnd.Mat T) :
    row T x hx * block T M =
      row T (fun i ↦ ∑ l, x l * M.mat l i) (fun i ↦ by
        simp only [Finset.sum_mul, mul_assoc, (M.cut _ i).2]) :=
  TwistEnd.ext _ fun j i ↦ by
    change ∑ l, (row T x hx).mat j l * (block T M).mat l i = (row T _ _).mat j i
    cases j <;> cases i <;> simp [Fintype.sum_option]

theorem block_mul_block (M N : TwistEnd.Mat T) : block T M * block T N = block T (M * N) :=
  TwistEnd.ext _ fun j i ↦ by
    change ∑ l, (block T M).mat j l * (block T N).mat l i = (block T (M * N)).mat j i
    cases j with
    | none => cases i <;> simp
    | some j => cases i with
      | none => simp [Fintype.sum_option]
      | some i =>
        simp only [Fintype.sum_option, block_some_none, block_some_some, zero_mul, zero_add]
        rfl

variable [DecidableEq ι]

theorem scal_mem {n : ℤ} {u : A.A} (hu : u ∈ A.grading n) :
    scal T u ∈ TwistEnd.gr (data T) n := fun j i ↦ by
  cases j with
  | none => cases i with
    | none => simpa using hu
    | some i => exact Submodule.zero_mem _
  | some j => exact Submodule.zero_mem _

theorem row_mem {n : ℤ} {x : ι → A.A} (hx) (h : ∀ i, x i ∈ A.grading (n + T.deg i)) :
    row T x hx ∈ TwistEnd.gr (data T) n := fun j i ↦ by
  cases j with
  | none => cases i with
    | none => exact Submodule.zero_mem _
    | some i => simpa using h i
  | some j => exact Submodule.zero_mem _

theorem block_mem {n : ℤ} {M : TwistEnd.Mat T} (hM : M ∈ TwistEnd.gr T n) :
    block T M ∈ TwistEnd.gr (data T) n := fun j i ↦ by
  cases j with
  | none => exact Submodule.zero_mem _
  | some j => cases i with
    | none => exact Submodule.zero_mem _
    | some i => exact hM j i

theorem d_scal {n : ℤ} {u : A.A} (hu : u ∈ A.grading n) :
    TwistEnd.dLin (data T) (scal T u) = scal T (A.d u) :=
  TwistEnd.ext _ fun j i ↦ by
    rw [TwistEnd.val_dLin_homog (data T) (scal_mem T hu)]
    cases j <;> cases i <;> simp [TwistCol.sgn, Fintype.sum_option]

theorem d_row {n : ℤ} {x : ι → A.A} (hx) (h : ∀ i, x i ∈ A.grading (n + T.deg i))
    (y : ι → A.A) (hy)
    (hxy : ∀ i, y i = A.d (x i) - (n.negOnePow : ℤ) • ∑ l, x l * T.δ l i) :
    TwistEnd.dLin (data T) (row T x hx) = row T y hy :=
  TwistEnd.ext _ fun j i ↦ by
    rw [TwistEnd.val_dLin_homog (data T) (row_mem T hx h)]
    cases j <;> cases i <;> simp [TwistCol.sgn, Fintype.sum_option, hxy]

theorem d_block {n : ℤ} {M : TwistEnd.Mat T} (hM : M ∈ TwistEnd.gr T n) :
    TwistEnd.dLin (data T) (block T M) = block T (TwistEnd.dLin T M) :=
  TwistEnd.ext _ fun j i ↦ by
    rw [TwistEnd.val_dLin_homog (data T) (block_mem T hM)]
    cases j with
    | none => cases i <;> simp
    | some j => cases i with
      | none => simp [Fintype.sum_option]
      | some i =>
        have := TwistEnd.val_dLin_homog T hM j i
        simp only [TwistEnd.val, Fintype.sum_option, block_some_none, block_some_some, block_none,
          data_δ_some_none, data_δ_some_some, data_δ_none, mul_zero, zero_add]
        exact this.symm

end TwistStar

end IntegralARC.Kernel
