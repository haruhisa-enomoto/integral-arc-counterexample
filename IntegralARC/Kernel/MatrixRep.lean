module

public import IntegralARC.Lift.QuiverRepresentation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-! # Matrices over a DG algebra and maps into them from a path algebra

Square matrices over a DG algebra `R` carry the entrywise differential `mxD`. A matrix is
homogeneous of degree `m` when all its entries are (`mxGr`). Products add degrees and the
differential satisfies the Leibniz rule with a homogeneous left factor (`mxD_mul`).

An evaluation of a quiver presentation in matrices with homogeneous values of the arrow degrees,
closed vertex values, and arrow values whose differential is the value of the arrow boundary,
commutes with the differentials and preserves degrees (`QuiverEvaluation.mxD_algHom`,
`QuiverEvaluation.algHom_mem_mxGr`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift

variable {k : Type} [CommRing k] (R : DifferentialGradedAlgebra.{0, 0} k)

/-- The Leibniz rule with a homogeneous left factor and an arbitrary right factor. -/
theorem DGA.leibniz_left {m : ℤ} {a : R.A} (ha : a ∈ R.grading m) (b : R.A) :
    R.d (a * b) = R.d a * b + (m.negOnePow : ℤ) • (a * R.d b) := by
  induction b using DirectSum.Decomposition.inductionOn R.grading with
  | zero => simp
  | homogeneous b => exact R.leibniz m _ a b ha b.2
  | add b c hb hc => rw [mul_add, map_add, hb, hc, map_add, mul_add, mul_add, smul_add]; abel

theorem DGA.d_one : R.d 1 = 0 := by
  have := R.leibniz 0 0 1 1 (SetLike.one_mem_graded R.grading) (SetLike.one_mem_graded R.grading)
  simp only [mul_one, Int.negOnePow_zero, Units.val_one, one_smul, one_mul] at this
  exact add_left_cancel (this.symm.trans (add_zero _).symm)

variable {Pos : Type}

/-- Matrices with all entries of degree `m`. -/
def mxGr (m : ℤ) : Submodule k (Matrix Pos Pos R.A) where
  carrier := {M | ∀ i j, M i j ∈ R.grading m}
  add_mem' ha hb i j := Submodule.add_mem _ (ha i j) (hb i j)
  zero_mem' _ _ := Submodule.zero_mem _
  smul_mem' c _ ha i j := Submodule.smul_mem _ c (ha i j)

theorem mem_mxGr {m : ℤ} {M : Matrix Pos Pos R.A} : M ∈ mxGr R m ↔ ∀ i j, M i j ∈ R.grading m :=
  Iff.rfl

theorem mxGr_mul [Fintype Pos] {m n : ℤ} {M N : Matrix Pos Pos R.A} (hM : M ∈ mxGr R m) (hN : N ∈ mxGr R n) :
    M * N ∈ mxGr R (m + n) := fun i j ↦
  Submodule.sum_mem _ fun l _ ↦ SetLike.mul_mem_graded (hM i l) (hN l j)

theorem one_mem_mxGr [DecidableEq Pos] : (1 : Matrix Pos Pos R.A) ∈ mxGr R 0 := fun i j ↦ by
  rw [Matrix.one_apply]
  split_ifs
  · exact SetLike.one_mem_graded R.grading
  · exact Submodule.zero_mem _

/-- The entrywise differential. -/
def mxD : Matrix Pos Pos R.A →ₗ[k] Matrix Pos Pos R.A := R.d.mapMatrix

theorem mxD_apply (M : Matrix Pos Pos R.A) (i j : Pos) : mxD R M i j = R.d (M i j) := rfl

theorem mxD_one [DecidableEq Pos] : mxD R (1 : Matrix Pos Pos R.A) = 0 := by
  ext i j
  rw [mxD_apply, Matrix.one_apply]
  split_ifs
  · have := R.leibniz 0 0 1 1 (SetLike.one_mem_graded R.grading) (SetLike.one_mem_graded R.grading)
    simp only [mul_one, Int.negOnePow_zero, Units.val_one, one_smul, one_mul] at this
    rw [Matrix.zero_apply]
    exact add_left_cancel (this.symm.trans (add_zero _).symm)
  · rw [map_zero, Matrix.zero_apply]

/-- The Leibniz rule for matrices with a homogeneous left factor. -/
theorem mxD_mul [Fintype Pos] {m : ℤ} {M : Matrix Pos Pos R.A} (hM : M ∈ mxGr R m) (N : Matrix Pos Pos R.A) :
    mxD R (M * N) = mxD R M * N + (m.negOnePow : ℤ) • (M * mxD R N) := by
  ext i j
  simp only [mxD_apply, Matrix.mul_apply, map_sum, Matrix.add_apply, Matrix.smul_apply,
    DGA.leibniz_left R (hM i _), Finset.sum_add_distrib, Finset.smul_sum]

theorem mxD_mem {m : ℤ} {M : Matrix Pos Pos R.A} (hM : M ∈ mxGr R m) :
    mxD R M ∈ mxGr R (m + 1) := fun i j ↦ R.d_mem m _ (hM i j)

/-! ### Cutting by a closed diagonal idempotent -/

section Cut

variable [Fintype Pos] [DecidableEq Pos] {ε : Pos → R.A} (hε0 : ∀ p, ε p ∈ R.grading 0)
  (hεd : ∀ p, R.d (ε p) = 0)

include hε0 hεd in
theorem mxD_diagonal_mul (M : Matrix Pos Pos R.A) :
    mxD R (Matrix.diagonal ε * M) = Matrix.diagonal ε * mxD R M := by
  ext i j
  rw [Matrix.diagonal_mul, mxD_apply, Matrix.diagonal_mul, mxD_apply,
    DGA.leibniz_left R (hε0 i), hεd, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one,
    one_smul]

include hε0 hεd in
theorem mxD_mul_diagonal (M : Matrix Pos Pos R.A) :
    mxD R (M * Matrix.diagonal ε) = mxD R M * Matrix.diagonal ε := by
  ext i j
  rw [Matrix.mul_diagonal, mxD_apply, Matrix.mul_diagonal, mxD_apply]
  induction M i j using DirectSum.Decomposition.inductionOn R.grading with
  | zero => simp
  | @homogeneous q x =>
    rw [R.leibniz q 0 x.1 (ε j) x.2 (hε0 j), hεd, mul_zero, smul_zero, add_zero]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]

variable {B : DifferentialGradedAlgebra.{0, 0} k} (ρ : B.A →ₐ[k] Matrix Pos Pos R.A)

/-- The DG condition of a representation, after cutting by `ε` on both sides. -/
def CutD : Prop :=
  ∀ a, Matrix.diagonal ε * ρ (B.d a) * Matrix.diagonal ε =
    Matrix.diagonal ε * mxD R (ρ a) * Matrix.diagonal ε

theorem cutD_of_eq (hd : ∀ a, ρ (B.d a) = mxD R (ρ a)) : CutD R (ε := ε) ρ := fun a ↦ by
  rw [hd]

include hε0 hεd in
theorem cutD_right (hcut : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = ρ a * Matrix.diagonal ε)
    (hd : CutD R (ε := ε) ρ) (a : B.A) :
    ρ (B.d a) * Matrix.diagonal ε = mxD R (ρ a) * Matrix.diagonal ε := by
  rw [← hcut, hd, ← mxD_diagonal_mul R hε0 hεd, ← mxD_mul_diagonal R hε0 hεd, hcut,
    mxD_mul_diagonal R hε0 hεd]

include hε0 hεd in
theorem cutD_left (hcut' : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = Matrix.diagonal ε * ρ a)
    (hd : CutD R (ε := ε) ρ) (a : B.A) :
    Matrix.diagonal ε * ρ (B.d a) = Matrix.diagonal ε * mxD R (ρ a) := by
  rw [← hcut', hd, ← mxD_diagonal_mul R hε0 hεd, ← mxD_mul_diagonal R hε0 hεd, hcut',
    mxD_diagonal_mul R hε0 hεd]

end Cut

end IntegralARC.Kernel

namespace IntegralARC.Lift.QuiverEvaluation

open IntegralARC.Kernel TauCeti TauCeti.PathAlgebra

variable {k : Type} [CommRing k] {R : DifferentialGradedAlgebra.{0, 0} k}
  {Pos : Type} [Fintype Pos] [DecidableEq Pos]
variable {n : ℕ} [Quiver (Fin n)]
  (E : QuiverEvaluation k n (Matrix Pos Pos R.A)) (D : QuiverDGData k (n := n))

/-- Degrees are preserved by an evaluation with homogeneous values. -/
theorem algHom_mem_mxGr
    (hidem : ∀ v, E.idem v ∈ mxGr R 0)
    (harr : ∀ {i j : Fin n} (a : i ⟶ j), E.arrow a ∈ mxGr R (D.degree a))
    {m : ℤ} {x : pathAlgebra k (Fin n)} (hx : x ∈ D.algebra.grading m) :
    E.algHom x ∈ mxGr R m := by
  have hpath {i j : Fin n} (q : Quiver.Path i j) :
      E.path q ∈ mxGr R (q.addWeight D.degree) := by
    induction q with
    | nil => rw [Quiver.Path.addWeight_nil]; exact hidem _
    | cons q a ih =>
      rw [Quiver.Path.addWeight_cons, path, add_comm]
      exact mxGr_mul R (harr a) ih
  change x ∈ gradeBy k D.degree m at hx
  rw [gradeBy_eq_span_image_basis] at hx
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hx
  rintro _ ⟨q, hq, rfl⟩
  change q.2.2.addWeight D.degree = m at hq
  rw [coe_pathAlgebraBasis, algHom_ofPath, ← hq]
  exact hpath q.2.2

/-- The evaluation commutes with the differentials once it does on vertices and arrows. -/
theorem mxD_algHom
    (hidemd : ∀ v, mxD R (E.idem v) = 0)
    (harr : ∀ {i j : Fin n} (a : i ⟶ j), E.arrow a ∈ mxGr R (D.degree a))
    (harrd : ∀ {i j : Fin n} (a : i ⟶ j), mxD R (E.arrow a) = E.algHom (D.boundary a))
    (x : pathAlgebra k (Fin n)) : E.algHom (D.algebra.d x) = mxD R (E.algHom x) := by
  have basisCase {i j : Fin n} (p : Quiver.Path i j) :
      E.algHom (D.algebra.d (ofPath ⟨i, j, p⟩)) = mxD R (E.algHom (ofPath ⟨i, j, p⟩)) := by
    induction p with
    | nil =>
      rw [← vertexIdempotent_eq_ofPath]
      change E.algHom (liftDerivation k D.degree D.boundary (vertexIdempotent k _)) = _
      rw [liftDerivation_vertexIdempotent, map_zero, algHom_idem, hidemd]
    | cons p a ih =>
      change E.algHom (liftDerivation k D.degree D.boundary (ofPath ⟨_, _, p.cons a⟩)) = _
      rw [← ofArrow_mul_ofPath, liftDerivation_ofArrow_mul k D.degree D.boundary
        D.boundary_left D.boundary_right, map_add, map_mul, Units.smul_def, map_zsmul, map_mul]
      change E.algHom (D.boundary a) * _ +
        (D.degree a).negOnePow.val • (E.algHom (ofArrow a) * E.algHom (D.algebra.d _)) = _
      rw [ih, map_mul, algHom_arrow, mxD_mul R (harr a), harrd]
  induction x using PathAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single x c =>
    rw [single_eq_smul_ofPath, map_smul, map_smul, basisCase x.2.2, map_smul, map_smul]

/-- The evaluation commutes with the differentials after cutting by a matrix `C` on both sides,
once it does so on vertices and arrows and its values are cut by `C` on either side. -/
theorem mxD_algHom_cut (C : Matrix Pos Pos R.A)
    (hL : ∀ x, C * E.algHom x = C * E.algHom x * C)
    (hR : ∀ x, E.algHom x * C = C * E.algHom x * C)
    (hidemd : ∀ v, C * mxD R (E.idem v) * C = 0)
    (harr : ∀ {i j : Fin n} (a : i ⟶ j), E.arrow a ∈ mxGr R (D.degree a))
    (harrd : ∀ {i j : Fin n} (a : i ⟶ j),
      C * mxD R (E.arrow a) * C = C * E.algHom (D.boundary a) * C)
    (x : pathAlgebra k (Fin n)) :
    C * E.algHom (D.algebra.d x) * C = C * mxD R (E.algHom x) * C := by
  have basisCase {i j : Fin n} (p : Quiver.Path i j) :
      C * E.algHom (D.algebra.d (ofPath ⟨i, j, p⟩)) * C =
        C * mxD R (E.algHom (ofPath ⟨i, j, p⟩)) * C := by
    induction p with
    | nil =>
      rw [← vertexIdempotent_eq_ofPath]
      change C * E.algHom (liftDerivation k D.degree D.boundary (vertexIdempotent k _)) * C = _
      rw [liftDerivation_vertexIdempotent, map_zero, algHom_idem, hidemd, mul_zero, zero_mul]
    | cons p a ih =>
      change C * E.algHom (liftDerivation k D.degree D.boundary (ofPath ⟨_, _, p.cons a⟩)) * C = _
      rw [← ofArrow_mul_ofPath, liftDerivation_ofArrow_mul k D.degree D.boundary
        D.boundary_left D.boundary_right, map_add, map_mul, Units.smul_def, map_zsmul, map_mul]
      change C * (E.algHom (D.boundary a) * _ +
        (D.degree a).negOnePow.val • (E.algHom (ofArrow a) * E.algHom (D.algebra.d _))) * C = _
      rw [map_mul, algHom_arrow, mxD_mul R (harr a)]
      set P := E.algHom (ofPath ⟨_, _, p⟩)
      set dP := E.algHom (D.algebra.d (ofPath ⟨_, _, p⟩))
      set A := E.arrow a
      set B := E.algHom (D.boundary a)
      have hP : P * C = C * P * C := hR _
      have hA : C * A = C * A * C := by
        have h := hL (ofArrow a)
        rwa [algHom_arrow] at h
      have t1 : C * (B * P) * C = C * (mxD R A * P) * C := calc
        C * (B * P) * C = C * B * (P * C) := by simp only [mul_assoc]
        _ = C * B * (C * P * C) := by rw [hP]
        _ = (C * B * C) * P * C := by simp only [mul_assoc]
        _ = (C * mxD R A * C) * P * C := by rw [harrd a]
        _ = C * mxD R A * (C * P * C) := by simp only [mul_assoc]
        _ = C * mxD R A * (P * C) := by rw [hP]
        _ = C * (mxD R A * P) * C := by simp only [mul_assoc]
      have t2 : C * (A * dP) * C = C * (A * mxD R P) * C := calc
        C * (A * dP) * C = (C * A) * dP * C := by simp only [mul_assoc]
        _ = (C * A * C) * dP * C := by rw [← hA]
        _ = C * A * (C * dP * C) := by simp only [mul_assoc]
        _ = C * A * (C * mxD R P * C) := by rw [ih]
        _ = (C * A * C) * mxD R P * C := by simp only [mul_assoc]
        _ = C * (A * mxD R P) * C := by rw [← hA]; simp only [mul_assoc]
      rw [mul_add, add_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        smul_mul_assoc, t1, t2]
  induction x using PathAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, mul_zero, zero_mul, map_zero, mul_zero, zero_mul]
  | add x y hx hy => rw [map_add, map_add, mul_add, add_mul, hx, hy, map_add, map_add, mul_add,
      add_mul]
  | single x c =>
    rw [single_eq_smul_ofPath, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, basisCase x.2.2,
      map_smul, map_smul, mul_smul_comm, smul_mul_assoc]

end IntegralARC.Lift.QuiverEvaluation
