module

public import IntegralARC.Kernel.MatrixRep
public import IntegralARC.Kernel.LeftActionBimodule

/-! # The column module of a list of idempotents

Let `ε p` (`p : Pos`) be closed degree-zero idempotents of a DG algebra `R`. The columns
`x : Pos → R` with `ε p * x p = x p` form a right DG `R`-module `colModule`, the direct sum of
the left corners `ε p R`. An algebra map `ρ` from a DG algebra `B` into matrices over `R` that
preserves degrees, commutes with the entrywise differential and keeps the columns makes it a
DG `(B, R)`-bimodule (`colBimodule`), with `B` acting by matrix multiplication.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded DifferentialGradedModule MulOpposite

variable {k : Type} [CommRing k] (R : DifferentialGradedAlgebra.{0, 0} k)
  {Pos : Type} [Fintype Pos] [DecidableEq Pos] (ε : Pos → R.A)

/-- The columns cut by the idempotents. -/
def colSub : Submodule R.Aᵐᵒᵖ (Pos → R.A) where
  carrier := {x | ∀ p, ε p * x p = x p}
  add_mem' {x y} hx hy p := by simp only [Pi.add_apply, mul_add, hx p, hy p]
  zero_mem' p := mul_zero _
  smul_mem' c x hx p := by
    simp only [Pi.smul_apply, smul_eq_mul_unop, ← mul_assoc, hx p]

/-- The columns of degree `n`. -/
def colGr (n : ℤ) : Submodule k (colSub R ε) where
  carrier := {x | ∀ p, (x : Pos → R.A) p ∈ R.grading n}
  add_mem' hx hy p := Submodule.add_mem _ (hx p) (hy p)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ hx p := Submodule.smul_mem _ c (hx p)

variable {ε} (hε0 : ∀ p, ε p ∈ R.grading 0) (hεi : ∀ p, ε p * ε p = ε p)
  (hεd : ∀ p, R.d (ε p) = 0)

/-- The column with one entry `ε p * r`. -/
def colSingle (p : Pos) (r : R.A) : colSub R ε :=
  ⟨Pi.single p (ε p * r), fun q ↦ by
    by_cases h : q = p
    · subst h; simp only [Pi.single_eq_same, ← mul_assoc, hεi]
    · simp only [Pi.single_eq_of_ne h, mul_zero]⟩

omit [Fintype Pos] in
theorem colSingle_add (p : Pos) (r s : R.A) :
    colSingle R hεi p (r + s) = colSingle R hεi p r + colSingle R hεi p s := by
  apply Subtype.ext
  simp only [colSingle, mul_add, Pi.single_add, Submodule.coe_add]

omit [Fintype Pos] in
include hε0 in
theorem colSingle_mem (p : Pos) {n : ℤ} {r : R.A} (hr : r ∈ R.grading n) :
    colSingle R hεi p r ∈ colGr R ε n := fun q ↦ by
  by_cases h : q = p
  · subst h
    change (Pi.single q (ε q * r) : Pos → R.A) q ∈ _
    rw [Pi.single_eq_same]
    simpa using SetLike.mul_mem_graded (hε0 q) hr
  · change (Pi.single p (ε p * r) : Pos → R.A) q ∈ _
    rw [Pi.single_eq_of_ne h]
    exact Submodule.zero_mem _

/-- The homogeneous column with one entry. -/
def colSingleGr (p : Pos) (n : ℤ) : R.grading n →+ colGr R ε n where
  toFun r := ⟨colSingle R hεi p r, colSingle_mem R hε0 hεi p r.2⟩
  map_zero' := by
    apply Subtype.ext; apply Subtype.ext
    simp [colSingle]
  map_add' r s := by
    apply Subtype.ext
    exact colSingle_add R hεi p r s

/-- The decomposition of a column into homogeneous columns. -/
def colDecompose : colSub R ε →+ DirectSum ℤ fun n ↦ colGr R ε n where
  toFun x := ∑ p, DirectSum.map (fun n ↦ colSingleGr R hε0 hεi p n)
    (DirectSum.decompose R.grading ((x : Pos → R.A) p))
  map_zero' := by simp
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Submodule.coe_add, Pi.add_apply, DirectSum.decompose_add, map_add]

omit [Fintype Pos] in
include hε0 in
theorem coe_map_colSingleGr (p : Pos) (z : DirectSum ℤ fun n ↦ R.grading n) :
    (DirectSum.coeAddMonoidHom (colGr R ε)
      (DirectSum.map (fun n ↦ colSingleGr R hε0 hεi p n) z)) =
      colSingle R hεi p (DirectSum.coeAddMonoidHom R.grading z) := by
  induction z using DirectSum.induction_on with
  | zero =>
    simp only [map_zero]
    apply Subtype.ext
    simp [colSingle]
  | of n r =>
    rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    rfl
  | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, colSingle_add]

/-- The columns are graded. -/
@[instance_reducible]
def colDecomposition : DirectSum.Decomposition (colGr R ε) where
  decompose' := colDecompose R hε0 hεi
  left_inv x := by
    apply Subtype.ext
    simp only [colDecompose, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum,
      coe_map_colSingleGr R hε0 hεi]
    funext q
    rw [Submodule.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single q]
    · simp only [colSingle, Pi.single_eq_same]
      rw [show DirectSum.coeAddMonoidHom R.grading (DirectSum.decompose R.grading
        ((x : Pos → R.A) q)) = (x : Pos → R.A) q from
          (DirectSum.decompose R.grading).symm_apply_apply _]
      exact x.2 q
    · intro b _ hb
      simp only [colSingle, Pi.single_eq_of_ne' hb]
    · simp
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero => simp [colDecompose]
    | of n w =>
      have hw : ∀ p, (w : Pos → R.A) p ∈ R.grading n := w.2
      simp only [DirectSum.coeAddMonoidHom_of, colDecompose, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        fun p ↦ DirectSum.decompose_of_mem R.grading (hw p), DirectSum.map_of]
      rw [← map_sum (DirectSum.of (fun n ↦ colGr R ε n) n)]
      congr 1
      apply Subtype.ext; apply Subtype.ext
      funext q
      simp only [colSingleGr, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Submodule.coe_sum,
        Finset.sum_apply, colSingle]
      rw [Finset.sum_eq_single q (fun b _ hb ↦ Pi.single_eq_of_ne' hb _) (by simp),
        Pi.single_eq_same]
      exact (w : colSub R ε).2 q
    | add y z hy hz =>
      rw [map_add, map_add, hy, hz]

omit [Fintype Pos] [DecidableEq Pos] in
include hε0 hεd in
theorem d_colSub (x : Pos → R.A) (hx : x ∈ colSub R ε) (p : Pos) :
    ε p * R.d (x p) = R.d (x p) := by
  have h := DGA.leibniz_left R (hε0 p) (x p)
  rw [hx p, hεd p, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul] at h
  exact h.symm

/-- The differential of columns. -/
def colD : colSub R ε →ₗ[k] colSub R ε where
  toFun x := ⟨fun p ↦ R.d ((x : Pos → R.A) p), d_colSub R hε0 hεd x x.2⟩
  map_add' x y := by apply Subtype.ext; funext p; simp
  map_smul' c x := by apply Subtype.ext; funext p; simp

/-- The column module. -/
def colModule : DifferentialGradedModule.{0, 0, 0} R :=
  letI := colDecomposition R hε0 hεi
  { M := colSub R ε
    grading := colGr R ε
    smul_mem := fun n m x a hx ha p ↦ by
      change (x : Pos → R.A) p * a ∈ _
      exact SetLike.mul_mem_graded (hx p) ha
    d := colD R hε0 hεd
    d_comp_d := by
      ext x p
      change R.d (R.d ((x : Pos → R.A) p)) = 0
      exact LinearMap.congr_fun R.d_comp_d _
    d_mem := fun n x hx p ↦ R.d_mem n _ (hx p)
    leibniz := fun n m x a hx ha ↦ by
      apply Subtype.ext; funext p
      change R.d ((x : Pos → R.A) p * a) =
        R.d ((x : Pos → R.A) p) * a + ((n.negOnePow : ℤ) • ((x : Pos → R.A) p * R.d a))
      exact R.leibniz n m _ a (hx p) ha }

/-! ### The left action by matrices -/

section Action

open Matrix

variable {B : DifferentialGradedAlgebra.{0, 0} k} (ρ : B.A →ₐ[k] Matrix Pos Pos R.A)
  (hcut : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = ρ a * Matrix.diagonal ε)

include hεi hcut in
theorem mulVec_mem_colSub (a : B.A) (x : Pos → R.A) (hx : x ∈ colSub R ε) :
    ρ a *ᵥ x ∈ colSub R ε := by
  have hx' : Matrix.diagonal ε *ᵥ x = x := funext fun p ↦ by
    rw [Matrix.mulVec_diagonal]; exact hx p
  have h : ρ a *ᵥ x = Matrix.diagonal ε *ᵥ ((ρ a * Matrix.diagonal ε) *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← mul_assoc, hcut, ← Matrix.mulVec_mulVec, hx']
  intro p
  rw [h, Matrix.mulVec_diagonal, ← mul_assoc, hεi]

/-- Matrix multiplication on columns. -/
def colAct (a : B.A) (x : colSub R ε) : colSub R ε :=
  ⟨ρ a *ᵥ (x : Pos → R.A), mulVec_mem_colSub R hεi ρ hcut a x x.2⟩

/-- The module structure over `B` on the columns. -/
@[instance_reducible]
def colActModule : Module B.A (colSub R ε) where
  smul := colAct R hεi ρ hcut
  one_smul x := Subtype.ext (by
    change ρ 1 *ᵥ (x : Pos → R.A) = x
    rw [map_one, Matrix.one_mulVec])
  mul_smul a b x := Subtype.ext (by
    change ρ (a * b) *ᵥ (x : Pos → R.A) = ρ a *ᵥ (ρ b *ᵥ (x : Pos → R.A))
    rw [map_mul, Matrix.mulVec_mulVec])
  smul_zero a := Subtype.ext (by
    change ρ a *ᵥ (0 : Pos → R.A) = 0
    exact Matrix.mulVec_zero _)
  smul_add a x y := Subtype.ext (by
    change ρ a *ᵥ ((x : Pos → R.A) + y) = ρ a *ᵥ (x : Pos → R.A) + ρ a *ᵥ (y : Pos → R.A)
    exact Matrix.mulVec_add _ _ _)
  add_smul a b x := Subtype.ext (by
    change ρ (a + b) *ᵥ (x : Pos → R.A) = ρ a *ᵥ (x : Pos → R.A) + ρ b *ᵥ (x : Pos → R.A)
    rw [map_add, Matrix.add_mulVec])
  zero_smul x := Subtype.ext (by
    change ρ 0 *ᵥ (x : Pos → R.A) = 0
    rw [map_zero, Matrix.zero_mulVec])

theorem colAct_apply (a : B.A) (x : colSub R ε) :
    ((letI := colActModule R hεi ρ hcut; a • x : colSub R ε) : Pos → R.A) =
      ρ a *ᵥ (x : Pos → R.A) := rfl

theorem colAct_isScalarTower :
    letI := colActModule R hεi ρ hcut
    IsScalarTower k B.A (colSub R ε) := by
  let _ := colActModule R hεi ρ hcut
  refine ⟨fun c a x ↦ Subtype.ext ?_⟩
  change ρ (c • a) *ᵥ (x : Pos → R.A) = c • (ρ a *ᵥ (x : Pos → R.A))
  rw [map_smul, Matrix.smul_mulVec]

variable (hgr : ∀ m a, a ∈ B.grading m → ρ a ∈ mxGr R m)
  (hd : CutD R (ε := ε) ρ)

include hgr in
theorem colAct_mem (m n : ℤ) (a : B.A) (x : colSub R ε) (ha : a ∈ B.grading m)
    (hx : x ∈ colGr R ε n) : colAct R hεi ρ hcut a x ∈ colGr R ε (m + n) := fun p ↦
  Submodule.sum_mem _ fun j _ ↦ SetLike.mul_mem_graded (hgr m a ha p j) (hx j)

include hε0 hεd hcut hd in
theorem mulVec_d_col (a : B.A) (x : colSub R ε) :
    ρ (B.d a) *ᵥ (x : Pos → R.A) = mxD R (ρ a) *ᵥ (x : Pos → R.A) := by
  have hx : (x : Pos → R.A) = Matrix.diagonal ε *ᵥ (x : Pos → R.A) := funext fun p ↦ by
    rw [Matrix.mulVec_diagonal]; exact (x.2 p).symm
  rw [hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, cutD_right R hε0 hεd ρ hcut hd]

include hgr hd in
theorem colAct_leibniz (m : ℤ) (a : B.A) (x : colSub R ε) (ha : a ∈ B.grading m) :
    colD R hε0 hεd (colAct R hεi ρ hcut a x) = colAct R hεi ρ hcut (B.d a) x +
      (m.negOnePow : ℤ) • colAct R hεi ρ hcut a (colD R hε0 hεd x) := by
  apply Subtype.ext; funext p
  change R.d ((ρ a *ᵥ (x : Pos → R.A)) p) = (ρ (B.d a) *ᵥ (x : Pos → R.A)) p +
    (m.negOnePow : ℤ) • (ρ a *ᵥ fun q ↦ R.d ((x : Pos → R.A) q)) p
  rw [mulVec_d_col R hε0 hεd ρ hcut hd]
  simp only [Matrix.mulVec, dotProduct, map_sum, mxD_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ DGA.leibniz_left R (hgr m a ha p j) _

theorem colAct_comm (a : B.A) (b : R.A) (x : colSub R ε) :
    colAct R hεi ρ hcut a (MulOpposite.op b • x) = MulOpposite.op b • colAct R hεi ρ hcut a x := by
  apply Subtype.ext; funext p
  change (ρ a *ᵥ fun q ↦ (x : Pos → R.A) q * b) p = (ρ a *ᵥ (x : Pos → R.A)) p * b
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- The column bimodule of a matrix representation. -/
def colBimodule : Bimodule B R :=
  letI : Module B.A (colModule R hε0 hεi hεd).M := colActModule R hεi ρ hcut
  haveI : IsScalarTower k B.A (colModule R hε0 hεi hεd).M := colAct_isScalarTower R hεi ρ hcut
  bimoduleOfAction (A := B) (colModule R hε0 hεi hεd)
    (colAct_mem R hεi ρ hcut hgr) (fun m _ a x ha _ ↦ colAct_leibniz R hε0 hεi hεd ρ hcut hgr hd m a x ha)
    (colAct_comm R hεi ρ hcut)

theorem colBimodule_rightModule :
    (colBimodule R hε0 hεi hεd ρ hcut hgr hd).rightModule = colModule R hε0 hεi hεd := rfl

end Action

end IntegralARC.Kernel
