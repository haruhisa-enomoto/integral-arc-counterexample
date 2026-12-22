module

public import IntegralARC.Kernel.ColumnProjective
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomPresentation
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomPrecompositionFunctor

/-! # The row module of a list of idempotents

For closed degree-zero idempotents `ε p` of a DG algebra `R`, the rows `x : Pos → R` with
`x p * ε p = x p` form a graded module, the direct sum of the right corners `R ε p`. A matrix
representation `ρ` of a DG algebra `B` that keeps rows and columns makes the rows a right DG
`B`-module (`rowModule`), with `B` acting by multiplication of rows by matrices.

The rows are the internal Hom of the column bimodule into `R`: a row `x` presents the map
`y ↦ ∑ p, x p * y p` (`rowHomModuleData`). Hence `rowModule ≅ Hom^•_R(P, R)` (`rowHomIso`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded DifferentialGradedModule MulOpposite DifferentialGraded.Bimodule

variable {k : Type} [CommRing k] (R : DifferentialGradedAlgebra.{0, 0} k)

/-- The Leibniz rule with a closed degree-zero right factor. -/
theorem DGA.d_mul_closed {e : R.A} (he : e ∈ R.grading 0) (hde : R.d e = 0) (b : R.A) :
    R.d (b * e) = R.d b * e := by
  induction b using DirectSum.Decomposition.inductionOn R.grading with
  | zero => simp
  | homogeneous b =>
    rw [R.leibniz _ 0 b.1 e b.2 he, hde, mul_zero, smul_zero, add_zero]
  | add b c hb hc => rw [add_mul, map_add, hb, hc, map_add, add_mul]

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] (ε : Pos → R.A)

/-- The rows cut by the idempotents. -/
def rowSub : Submodule k (Pos → R.A) where
  carrier := {x | ∀ p, x p * ε p = x p}
  add_mem' {x y} hx hy p := by simp only [Pi.add_apply, add_mul, hx p, hy p]
  zero_mem' p := zero_mul _
  smul_mem' c x hx p := by
    simp only [Pi.smul_apply, smul_mul_assoc, hx p]

/-- The rows of degree `n`. -/
def rowGr (n : ℤ) : Submodule k (rowSub R ε) where
  carrier := {x | ∀ p, (x : Pos → R.A) p ∈ R.grading n}
  add_mem' hx hy p := Submodule.add_mem _ (hx p) (hy p)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ hx p := Submodule.smul_mem _ c (hx p)

variable {ε} (hε0 : ∀ p, ε p ∈ R.grading 0) (hεi : ∀ p, ε p * ε p = ε p)
  (hεd : ∀ p, R.d (ε p) = 0)

/-- The row with one entry `r * ε p`. -/
def rowSingle (p : Pos) (r : R.A) : rowSub R ε :=
  ⟨Pi.single p (r * ε p), fun q ↦ by
    by_cases h : q = p
    · subst h; simp only [Pi.single_eq_same, mul_assoc, hεi]
    · simp only [Pi.single_eq_of_ne h, zero_mul]⟩

omit [Fintype Pos] in
theorem rowSingle_add (p : Pos) (r s : R.A) :
    rowSingle R hεi p (r + s) = rowSingle R hεi p r + rowSingle R hεi p s := by
  apply Subtype.ext
  simp only [rowSingle, add_mul, Pi.single_add, Submodule.coe_add]

omit [Fintype Pos] in
include hε0 in
theorem rowSingle_mem (p : Pos) {n : ℤ} {r : R.A} (hr : r ∈ R.grading n) :
    rowSingle R hεi p r ∈ rowGr R ε n := fun q ↦ by
  by_cases h : q = p
  · subst h
    change (Pi.single q (r * ε q) : Pos → R.A) q ∈ _
    rw [Pi.single_eq_same]
    simpa using SetLike.mul_mem_graded hr (hε0 q)
  · change (Pi.single p (r * ε p) : Pos → R.A) q ∈ _
    rw [Pi.single_eq_of_ne h]
    exact Submodule.zero_mem _

/-- The homogeneous row with one entry. -/
def rowSingleGr (p : Pos) (n : ℤ) : R.grading n →+ rowGr R ε n where
  toFun r := ⟨rowSingle R hεi p r, rowSingle_mem R hε0 hεi p r.2⟩
  map_zero' := by
    apply Subtype.ext; apply Subtype.ext
    simp [rowSingle]
  map_add' r s := by
    apply Subtype.ext
    exact rowSingle_add R hεi p r s

/-- The decomposition of a row into homogeneous rows. -/
def rowDecompose : rowSub R ε →+ DirectSum ℤ fun n ↦ rowGr R ε n where
  toFun x := ∑ p, DirectSum.map (fun n ↦ rowSingleGr R hε0 hεi p n)
    (DirectSum.decompose R.grading ((x : Pos → R.A) p))
  map_zero' := by simp
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Submodule.coe_add, Pi.add_apply, DirectSum.decompose_add, map_add]

omit [Fintype Pos] in
include hε0 in
theorem coe_map_rowSingleGr (p : Pos) (z : DirectSum ℤ fun n ↦ R.grading n) :
    (DirectSum.coeAddMonoidHom (rowGr R ε)
      (DirectSum.map (fun n ↦ rowSingleGr R hε0 hεi p n) z)) =
      rowSingle R hεi p (DirectSum.coeAddMonoidHom R.grading z) := by
  induction z using DirectSum.induction_on with
  | zero =>
    simp only [map_zero]
    apply Subtype.ext
    simp [rowSingle]
  | of n r =>
    rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    rfl
  | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, rowSingle_add]

/-- The rows are graded. -/
@[instance_reducible]
def rowDecomposition : DirectSum.Decomposition (rowGr R ε) where
  decompose' := rowDecompose R hε0 hεi
  left_inv x := by
    apply Subtype.ext
    simp only [rowDecompose, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum,
      coe_map_rowSingleGr R hε0 hεi]
    funext q
    rw [Submodule.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single q]
    · simp only [rowSingle, Pi.single_eq_same]
      rw [show DirectSum.coeAddMonoidHom R.grading (DirectSum.decompose R.grading
        ((x : Pos → R.A) q)) = (x : Pos → R.A) q from
          (DirectSum.decompose R.grading).symm_apply_apply _]
      exact x.2 q
    · intro b _ hb
      simp only [rowSingle, Pi.single_eq_of_ne' hb]
    · simp
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero => simp [rowDecompose]
    | of n w =>
      have hw : ∀ p, (w : Pos → R.A) p ∈ R.grading n := w.2
      simp only [DirectSum.coeAddMonoidHom_of, rowDecompose, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        fun p ↦ DirectSum.decompose_of_mem R.grading (hw p), DirectSum.map_of]
      rw [← map_sum (DirectSum.of (fun n ↦ rowGr R ε n) n)]
      congr 1
      apply Subtype.ext; apply Subtype.ext
      funext q
      simp only [rowSingleGr, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Submodule.coe_sum,
        Finset.sum_apply, rowSingle]
      rw [Finset.sum_eq_single q (fun b _ hb ↦ Pi.single_eq_of_ne' hb _) (by simp),
        Pi.single_eq_same]
      exact (w : rowSub R ε).2 q
    | add y z hy hz =>
      rw [map_add, map_add, hy, hz]

omit [Fintype Pos] [DecidableEq Pos] in
include hε0 hεd in
theorem d_rowSub (x : Pos → R.A) (hx : x ∈ rowSub R ε) (p : Pos) :
    R.d (x p) * ε p = R.d (x p) := by
  rw [← DGA.d_mul_closed R (hε0 p) (hεd p), hx p]

/-- The differential of rows. -/
def rowD : rowSub R ε →ₗ[k] rowSub R ε where
  toFun x := ⟨fun p ↦ R.d ((x : Pos → R.A) p), d_rowSub R hε0 hεd x x.2⟩
  map_add' x y := by apply Subtype.ext; funext p; simp
  map_smul' c x := by apply Subtype.ext; funext p; simp

/-! ### The right action by matrices -/

section Action

open Matrix

variable {B : DifferentialGradedAlgebra.{0, 0} k} (ρ : B.A →ₐ[k] Matrix Pos Pos R.A)
  (hcut' : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = Matrix.diagonal ε * ρ a)

include hεi hcut' in
theorem vecMul_mem_rowSub (a : B.A) (x : Pos → R.A) (hx : x ∈ rowSub R ε) :
    x ᵥ* ρ a ∈ rowSub R ε := by
  have hx' : x ᵥ* Matrix.diagonal ε = x := funext fun p ↦ by
    rw [Matrix.vecMul_diagonal]; exact hx p
  have h : x ᵥ* ρ a = (x ᵥ* (Matrix.diagonal ε * ρ a)) ᵥ* Matrix.diagonal ε := by
    rw [Matrix.vecMul_vecMul, hcut' a, ← Matrix.vecMul_vecMul, hx']
  intro p
  rw [h, Matrix.vecMul_diagonal, mul_assoc, hεi]

/-- Multiplication of rows by matrices. -/
def rowAct (a : B.A) (x : rowSub R ε) : rowSub R ε :=
  ⟨(x : Pos → R.A) ᵥ* ρ a, vecMul_mem_rowSub R hεi ρ hcut' a x x.2⟩

/-- The right module structure over `B` on the rows. -/
@[instance_reducible]
def rowActModule : Module B.Aᵐᵒᵖ (rowSub R ε) where
  smul b x := rowAct R hεi ρ hcut' b.unop x
  one_smul x := Subtype.ext (by
    change (x : Pos → R.A) ᵥ* ρ 1 = x
    rw [map_one, Matrix.vecMul_one])
  mul_smul a b x := Subtype.ext (by
    change (x : Pos → R.A) ᵥ* ρ ((a * b).unop) = ((x : Pos → R.A) ᵥ* ρ b.unop) ᵥ* ρ a.unop
    rw [MulOpposite.unop_mul, map_mul, Matrix.vecMul_vecMul])
  smul_zero a := Subtype.ext (by
    change (0 : Pos → R.A) ᵥ* ρ a.unop = 0
    exact Matrix.zero_vecMul _)
  smul_add a x y := Subtype.ext (by
    change ((x : Pos → R.A) + (y : Pos → R.A)) ᵥ* ρ a.unop =
      (x : Pos → R.A) ᵥ* ρ a.unop + (y : Pos → R.A) ᵥ* ρ a.unop
    exact Matrix.add_vecMul _ _ _)
  add_smul a b x := Subtype.ext (by
    change (x : Pos → R.A) ᵥ* ρ (a + b).unop =
      (x : Pos → R.A) ᵥ* ρ a.unop + (x : Pos → R.A) ᵥ* ρ b.unop
    rw [MulOpposite.unop_add, map_add, Matrix.vecMul_add])
  zero_smul x := Subtype.ext (by
    change (x : Pos → R.A) ᵥ* ρ (0 : B.Aᵐᵒᵖ).unop = 0
    rw [MulOpposite.unop_zero, map_zero, Matrix.vecMul_zero])

theorem rowAct_isScalarTower :
    letI := rowActModule R hεi ρ hcut'
    IsScalarTower k B.Aᵐᵒᵖ (rowSub R ε) := by
  let _ := rowActModule R hεi ρ hcut'
  refine ⟨fun c a x ↦ Subtype.ext ?_⟩
  change (x : Pos → R.A) ᵥ* ρ (c • a).unop = c • ((x : Pos → R.A) ᵥ* ρ a.unop)
  rw [MulOpposite.unop_smul, map_smul]
  funext q
  simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, Pi.smul_apply, Finset.smul_sum,
    mul_smul_comm]

variable (hgr : ∀ m a, a ∈ B.grading m → ρ a ∈ mxGr R m)
  (hd : CutD R (ε := ε) ρ)

include hε0 hεd hcut' hd in
theorem vecMul_d_row (a : B.A) (x : rowSub R ε) :
    (x : Pos → R.A) ᵥ* ρ (B.d a) = (x : Pos → R.A) ᵥ* mxD R (ρ a) := by
  have hx : (x : Pos → R.A) = (x : Pos → R.A) ᵥ* Matrix.diagonal ε := funext fun p ↦ by
    rw [Matrix.vecMul_diagonal]; exact (x.2 p).symm
  rw [hx, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, cutD_left R hε0 hεd ρ hcut' hd]

/-- The row module of a matrix representation, a right DG `B`-module. -/
def rowModule : DifferentialGradedModule.{0, 0, 0} B :=
  letI := rowDecomposition R hε0 hεi
  letI := rowActModule R hεi ρ hcut'
  haveI := rowAct_isScalarTower R hεi ρ hcut'
  { M := rowSub R ε
    grading := rowGr R ε
    smul_mem := fun n m x a hx ha q ↦ by
      change ((x : Pos → R.A) ᵥ* ρ a) q ∈ R.grading (n + m)
      exact Submodule.sum_mem _ fun p _ ↦ SetLike.mul_mem_graded (hx p) (hgr m a ha p q)
    d := rowD R hε0 hεd
    d_comp_d := by
      ext x p
      change R.d (R.d ((x : Pos → R.A) p)) = 0
      exact LinearMap.congr_fun R.d_comp_d _
    d_mem := fun n x hx p ↦ R.d_mem n _ (hx p)
    leibniz := fun n m x a hx ha ↦ by
      apply Subtype.ext; funext q
      change R.d (((x : Pos → R.A) ᵥ* ρ a) q) =
        ((fun p ↦ R.d ((x : Pos → R.A) p)) ᵥ* ρ a) q +
          (n.negOnePow : ℤ) • (((x : Pos → R.A) ᵥ* ρ (B.d a)) q)
      rw [vecMul_d_row R hε0 hεd ρ hcut' hd a x]
      simp only [Matrix.vecMul, dotProduct, map_sum, mxD_apply, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ R.leibniz n m _ _ (hx p) (hgr m a ha p q) }

/-- The entries of an element of the row module. -/
def rowV (x : (rowModule R hε0 hεi hεd ρ hcut' hgr hd).M) : Pos → R.A :=
  (show rowSub R ε from x).1

theorem rowV_mem (x : (rowModule R hε0 hεi hεd ρ hcut' hgr hd).M) (p : Pos) :
    rowV R hε0 hεi hεd ρ hcut' hgr hd x p * ε p = rowV R hε0 hεi hεd ρ hcut' hgr hd x p :=
  (show rowSub R ε from x).2 p

theorem rowV_ext {x y : (rowModule R hε0 hεi hεd ρ hcut' hgr hd).M}
    (h : rowV R hε0 hεi hεd ρ hcut' hgr hd x = rowV R hε0 hεi hεd ρ hcut' hgr hd y) : x = y :=
  Subtype.ext (p := fun x : Pos → R.A ↦ x ∈ rowSub R ε) h

theorem rowV_smul (a : B.A) (x : (rowModule R hε0 hεi hεd ρ hcut' hgr hd).M) :
    rowV R hε0 hεi hεd ρ hcut' hgr hd (op a • x) = rowV R hε0 hεi hεd ρ hcut' hgr hd x ᵥ* ρ a :=
  rfl

theorem rowV_d (x : (rowModule R hε0 hεi hεd ρ hcut' hgr hd).M) (p : Pos) :
    rowV R hε0 hεi hεd ρ hcut' hgr hd ((rowModule R hε0 hεi hεd ρ hcut' hgr hd).d x) p =
      R.d (rowV R hε0 hεi hεd ρ hcut' hgr hd x p) := rfl

section Hom

variable (hcut : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = ρ a * Matrix.diagonal ε)

/-- The column bimodule. -/
abbrev colBim := colBimodule R hε0 hεi hεd ρ hcut hgr hd

/-- The map presented by a row: `y ↦ ∑ p, x p * y p`. -/
def rowPairing (x : Pos → R.A) : (colModule R hε0 hεi hεd).M →ₗ[k] (regularModule R).M where
  toFun y := x ⬝ᵥ colV R hε0 hεi hεd y
  map_add' y z := by
    change x ⬝ᵥ (colV R hε0 hεi hεd y + colV R hε0 hεi hεd z) = _
    rw [dotProduct_add]
  map_smul' c y := by
    change x ⬝ᵥ (c • colV R hε0 hεi hεd y) = c • (x ⬝ᵥ colV R hε0 hεi hεd y)
    rw [dotProduct_smul]

theorem rowPairing_apply (x : Pos → R.A) (y : (colModule R hε0 hεi hεd).M) :
    rowPairing R hε0 hεi hεd x y = x ⬝ᵥ colV R hε0 hεi hεd y := rfl

theorem rowPairing_smul (x : Pos → R.A) (a : R.A) (y : (colModule R hε0 hεi hεd).M) :
    rowPairing R hε0 hεi hεd x (op a • y) =
      (op a • rowPairing R hε0 hεi hεd x y : (regularModule R).M) := by
  change x ⬝ᵥ (fun p ↦ colV R hε0 hεi hεd y p * a) = (x ⬝ᵥ colV R hε0 hεi hεd y) * a
  simp only [dotProduct, Finset.sum_mul, mul_assoc]

theorem rowPairing_mem {n : ℤ} {x : Pos → R.A} (hx : ∀ p, x p ∈ R.grading n) (i : ℤ)
    {y : (colModule R hε0 hεi hεd).M} (hy : y ∈ (colModule R hε0 hεi hεd).grading i) :
    rowPairing R hε0 hεi hεd x y ∈ (regularModule R).grading (i + n) := by
  rw [add_comm]
  exact Submodule.sum_mem _ fun p _ ↦ SetLike.mul_mem_graded (hx p) (hy p)

/-- A homogeneous row as a homogeneous map. -/
def rowHom (n : ℤ) (x : (rowModule R hε0 hεi hεd ρ hcut' hgr hd).grading n) :
    HomogeneousMap R (colModule R hε0 hεi hεd) (regularModule R) n :=
  ⟨rowPairing R hε0 hεi hεd (rowV R hε0 hεi hεd ρ hcut' hgr hd x.1),
    fun i _ hy ↦ rowPairing_mem R hε0 hεi hεd x.2 i hy,
    fun a y ↦ rowPairing_smul R hε0 hεi hεd _ a y⟩

/-- The row of values of a homogeneous map on the generators. -/
def homRow (n : ℤ) (f : HomogeneousMap R (colModule R hε0 hεi hεd) (regularModule R) n) :
    (rowModule R hε0 hεi hεd ρ hcut' hgr hd).grading n :=
  ⟨(⟨fun p ↦ f.val (colGen R hε0 hεi hεd p), fun p ↦ by
      have h := f.property.2 (ε p) (colGen R hε0 hεi hεd p)
      rw [colGen_smul_idem] at h
      exact h.symm⟩ : rowSub R ε),
    fun p ↦ by simpa using f.property.1 0 _ (colGen_mem R hε0 hεi hεd p)⟩

theorem rowHom_homRow (n : ℤ)
    (f : HomogeneousMap R (colModule R hε0 hεi hεd) (regularModule R) n) :
    rowHom R hε0 hεi hεd ρ hcut' hgr hd n (homRow R hε0 hεi hεd ρ hcut' hgr hd n f) = f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  change (fun p ↦ f.val (colGen R hε0 hεi hεd p)) ⬝ᵥ colV R hε0 hεi hεd y = f.val y
  conv_rhs => rw [← sum_colGen R hε0 hεi hεd y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [f.property.2]
  rfl

theorem homRow_rowHom (n : ℤ) (x : (rowModule R hε0 hεi hεd ρ hcut' hgr hd).grading n) :
    homRow R hε0 hεi hεd ρ hcut' hgr hd n (rowHom R hε0 hεi hεd ρ hcut' hgr hd n x) = x := by
  apply Subtype.ext
  apply rowV_ext
  funext p
  change rowV R hε0 hεi hεd ρ hcut' hgr hd x.1 ⬝ᵥ colV R hε0 hεi hεd
    (colGen R hε0 hεi hεd p) = _
  rw [colGen_val, dotProduct_single, rowV_mem]

/-- **The rows present the internal Hom of the column bimodule into `R`.** -/
def rowHomModuleData :
    HomModuleData B R (colModule R hε0 hεi hεd) (regularModule R)
      (colBim R hε0 hεi hεd ρ hgr hd hcut).leftAction where
  module := rowModule R hε0 hεi hεd ρ hcut' hgr hd
  homogeneousEquiv n :=
    { toFun := rowHom R hε0 hεi hεd ρ hcut' hgr hd n
      invFun := homRow R hε0 hεi hεd ρ hcut' hgr hd n
      left_inv := homRow_rowHom R hε0 hεi hεd ρ hcut' hgr hd n
      right_inv := rowHom_homRow R hε0 hεi hεd ρ hcut' hgr hd n
      map_add' x y := Subtype.ext (LinearMap.ext fun z ↦ by
        change (rowV R hε0 hεi hεd ρ hcut' hgr hd x.1 + rowV R hε0 hεi hεd ρ hcut' hgr hd y.1) ⬝ᵥ
          colV R hε0 hεi hεd z = _
        rw [add_dotProduct]
        rfl)
      map_smul' c x := Subtype.ext (LinearMap.ext fun z ↦ by
        change (c • rowV R hε0 hεi hεd ρ hcut' hgr hd x.1) ⬝ᵥ colV R hε0 hεi hεd z = _
        rw [smul_dotProduct]
        rfl) }
  map_d n f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    rw [homogeneousMapDifferential_val]
    change (fun p ↦ R.d (rowV R hε0 hεi hεd ρ hcut' hgr hd f.1 p)) ⬝ᵥ colV R hε0 hεi hεd y =
      R.d (rowV R hε0 hεi hεd ρ hcut' hgr hd f.1 ⬝ᵥ colV R hε0 hεi hεd y) -
        DifferentialGraded.gradedSign k n • (rowV R hε0 hεi hεd ρ hcut' hgr hd f.1 ⬝ᵥ
          colV R hε0 hεi hεd ((colModule R hε0 hεi hεd).d y))
    rw [← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul]
    simp only [dotProduct, map_sum, Finset.smul_sum, colV_d, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [DGA.leibniz_left R (show rowV R hε0 hεi hεd ρ hcut' hgr hd f.1 p ∈ R.grading n from f.2 p),
      add_sub_cancel_right]
  map_smul n m p f a x := by
    change (rowV R hε0 hεi hεd ρ hcut' hgr hd f.1 ᵥ* ρ a) ⬝ᵥ colV R hε0 hεi hεd x.1 =
      rowV R hε0 hεi hεd ρ hcut' hgr hd f.1 ⬝ᵥ colV R hε0 hεi hεd _
    let _ : Module B.A (colModule R hε0 hεi hεd).M := colActModule R hεi ρ hcut
    have _ : IsScalarTower k B.A (colModule R hε0 hεi hεd).M := colAct_isScalarTower R hεi ρ hcut
    have key := bimoduleOfAction_action (colModule R hε0 hεi hεd) (colAct_mem R hεi ρ hcut hgr)
      (fun m _ a x ha _ ↦ colAct_leibniz R hε0 hεi hεd ρ hcut hgr hd m a x ha)
      (colAct_comm R hεi ρ hcut) m p a x
    dsimp only at key ⊢
    erw [key]
    change _ = rowV R hε0 hεi hεd ρ hcut' hgr hd f.1 ⬝ᵥ (ρ a *ᵥ colV R hε0 hεi hεd x.1)
    rw [dotProduct_mulVec]

/-- **The row module is the internal Hom** of the column bimodule into `R`. -/
def rowHomIso :
    rowModule R hε0 hεi hεd ρ hcut' hgr hd ≅
      (homPresentation (colBim R hε0 hεi hεd ρ hgr hd hcut) (regularModule R)).module :=
  HomModuleData.compare (rowHomModuleData R hε0 hεi hεd ρ hcut' hgr hd hcut)
    (homPresentation (colBim R hε0 hεi hεd ρ hgr hd hcut) (regularModule R))

end Hom

end Action

end IntegralARC.Kernel
