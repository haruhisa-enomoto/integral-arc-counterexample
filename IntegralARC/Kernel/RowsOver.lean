module

public import IntegralARC.Kernel.RowModule

/-! # Rows over a module

Let `N` be a right DG module over `R` and `ε p` closed degree-zero idempotents of `R`. The rows
`m : Pos → N` with `m p ε p = m p` form a graded module. A matrix representation `ρ` of `B`
that keeps rows and columns makes them a right DG `B`-module (`module`), with
`(m b) q = ∑ p, m p ρ(b) p q`. A row `m` presents the map `y ↦ ∑ p, m p y p` out of the
column module, and the rows present the internal Hom of the column bimodule into `N`
(`homData`, `homIso`). For `N = R` these are the rows of `RowModule.lean`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.RowsOver

open DifferentialGraded DifferentialGradedModule MulOpposite DifferentialGraded.Bimodule

variable {k : Type} [CommRing k] {R : DifferentialGradedAlgebra.{0, 0} k}
  (N : DifferentialGradedModule.{0, 0, 0} R)

local instance : Module R.Aᵐᵒᵖ N.M := N.rmodule
local instance : IsScalarTower k R.Aᵐᵒᵖ N.M := N.isScalarTower

theorem smul_comm' (c : k) (a : R.A) (x : N.M) : op a • (c • x) = c • (op a • x) := by
  rw [← smul_one_smul R.Aᵐᵒᵖ c x, ← mul_smul, ← smul_one_smul R.Aᵐᵒᵖ c (op a • x), ← mul_smul]
  congr 1
  rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- `d (x e) = d x e` for a closed degree-zero `e`. -/
theorem d_smul_closed {e : R.A} (he : e ∈ R.grading 0) (hde : R.d e = 0) (x : N.M) :
    N.d (op e • x) = op e • N.d x := by
  induction x using DirectSum.Decomposition.inductionOn N.grading with
  | zero => simp
  | homogeneous x =>
    rw [N.leibniz _ 0 x.1 e x.2 he, hde, op_zero, zero_smul, smul_zero, add_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] (ε : Pos → R.A)

/-- The rows cut by the idempotents. -/
def sub : Submodule k (Pos → N.M) where
  carrier := {m | ∀ p, op (ε p) • m p = m p}
  add_mem' {x y} hx hy p := by simp only [Pi.add_apply, smul_add, hx p, hy p]
  zero_mem' p := smul_zero _
  smul_mem' c x hx p := by
    simp only [Pi.smul_apply, smul_comm' N, hx p]

/-- The rows of degree `n`. -/
def gr (n : ℤ) : Submodule k (sub N ε) where
  carrier := {x | ∀ p, (x : Pos → N.M) p ∈ N.grading n}
  add_mem' hx hy p := Submodule.add_mem _ (hx p) (hy p)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ hx p := Submodule.smul_mem _ c (hx p)

variable {ε} (hε0 : ∀ p, ε p ∈ R.grading 0) (hεi : ∀ p, ε p * ε p = ε p)
  (hεd : ∀ p, R.d (ε p) = 0)

/-- The row with one entry `x ε p`. -/
def single (p : Pos) (x : N.M) : sub N ε :=
  ⟨Pi.single p (op (ε p) • x), fun q ↦ by
    by_cases h : q = p
    · subst h; simp only [Pi.single_eq_same, ← mul_smul, ← op_mul, hεi]
    · simp only [Pi.single_eq_of_ne h, smul_zero]⟩

omit [Fintype Pos] in
theorem single_add (p : Pos) (x y : N.M) :
    single N hεi p (x + y) = single N hεi p x + single N hεi p y := by
  apply Subtype.ext
  simp only [single, smul_add, Pi.single_add, Submodule.coe_add]

omit [Fintype Pos] in
include hε0 in
theorem single_mem (p : Pos) {n : ℤ} {x : N.M} (hx : x ∈ N.grading n) :
    single N hεi p x ∈ gr N ε n := fun q ↦ by
  by_cases h : q = p
  · subst h
    change (Pi.single q (op (ε q) • x) : Pos → N.M) q ∈ _
    rw [Pi.single_eq_same]
    simpa using N.smul_mem n 0 x (ε q) hx (hε0 q)
  · change (Pi.single p (op (ε p) • x) : Pos → N.M) q ∈ _
    rw [Pi.single_eq_of_ne h]
    exact Submodule.zero_mem _

/-- The homogeneous row with one entry. -/
def singleGr (p : Pos) (n : ℤ) : N.grading n →+ gr N ε n where
  toFun x := ⟨single N hεi p x, single_mem N hε0 hεi p x.2⟩
  map_zero' := by
    apply Subtype.ext; apply Subtype.ext
    simp [single]
  map_add' x y := by
    apply Subtype.ext
    exact single_add N hεi p x y

/-- The decomposition of a row into homogeneous rows. -/
def decompose : sub N ε →+ DirectSum ℤ fun n ↦ gr N ε n where
  toFun x := ∑ p, DirectSum.map (fun n ↦ singleGr N hε0 hεi p n)
    (DirectSum.decompose N.grading ((x : Pos → N.M) p))
  map_zero' := by simp
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Submodule.coe_add, Pi.add_apply, DirectSum.decompose_add, map_add]

omit [Fintype Pos] in
theorem coe_map_singleGr (p : Pos) (z : DirectSum ℤ fun n ↦ N.grading n) :
    (DirectSum.coeAddMonoidHom (gr N ε)
      (DirectSum.map (fun n ↦ singleGr N hε0 hεi p n) z)) =
      single N hεi p (DirectSum.coeAddMonoidHom N.grading z) := by
  induction z using DirectSum.induction_on with
  | zero =>
    simp only [map_zero]
    apply Subtype.ext
    simp [single]
  | of n r =>
    rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    rfl
  | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, single_add]

/-- The rows are graded. -/
@[instance_reducible]
def decomposition : DirectSum.Decomposition (gr N ε) where
  decompose' := decompose N hε0 hεi
  left_inv x := by
    apply Subtype.ext
    simp only [decompose, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, coe_map_singleGr N hε0 hεi]
    funext q
    rw [Submodule.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single q]
    · simp only [single, Pi.single_eq_same]
      rw [show DirectSum.coeAddMonoidHom N.grading (DirectSum.decompose N.grading
        ((x : Pos → N.M) q)) = (x : Pos → N.M) q from
          (DirectSum.decompose N.grading).symm_apply_apply _]
      exact x.2 q
    · intro b _ hb
      simp only [single, Pi.single_eq_of_ne' hb]
    · simp
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero => simp [decompose]
    | of n w =>
      have hw : ∀ p, (w : Pos → N.M) p ∈ N.grading n := w.2
      simp only [DirectSum.coeAddMonoidHom_of, decompose, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        fun p ↦ DirectSum.decompose_of_mem N.grading (hw p), DirectSum.map_of]
      rw [← map_sum (DirectSum.of (fun n ↦ gr N ε n) n)]
      congr 1
      apply Subtype.ext; apply Subtype.ext
      funext q
      simp only [singleGr, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Submodule.coe_sum,
        Finset.sum_apply, single]
      rw [Finset.sum_eq_single q (fun b _ hb ↦ Pi.single_eq_of_ne' hb _) (by simp),
        Pi.single_eq_same]
      exact (w : sub N ε).2 q
    | add y z hy hz =>
      rw [map_add, map_add, hy, hz]

/-- The differential of rows. -/
def dRow : sub N ε →ₗ[k] sub N ε where
  toFun x := ⟨fun p ↦ N.d ((x : Pos → N.M) p), fun p ↦ by
    rw [← d_smul_closed N (hε0 p) (hεd p), x.2 p]⟩
  map_add' x y := by apply Subtype.ext; funext p; simp
  map_smul' c x := by apply Subtype.ext; funext p; simp

/-! ### The right action by matrices -/

section Action

open Matrix

variable {B : DifferentialGradedAlgebra.{0, 0} k} (ρ : B.A →ₐ[k] Matrix Pos Pos R.A)
  (hcut' : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = Matrix.diagonal ε * ρ a)

/-- `∑ p, m p ρ(a) p q`. -/
def actFun (a : B.A) (m : Pos → N.M) : Pos → N.M := fun q ↦ ∑ p, op (ρ a p q) • m p

theorem actFun_mul (a b : B.A) (m : Pos → N.M) :
    actFun N ρ (a * b) m = actFun N ρ b (actFun N ρ a m) := by
  funext q
  simp only [actFun, map_mul, Matrix.mul_apply, Finset.op_sum, Finset.sum_smul, Finset.smul_sum,
    ← mul_smul, ← op_mul]
  rw [Finset.sum_comm]

include hcut' in
theorem actFun_mem (a : B.A) (m : Pos → N.M) (hm : m ∈ sub N ε) : actFun N ρ a m ∈ sub N ε := by
  intro q
  simp only [actFun, Finset.smul_sum, ← mul_smul, ← op_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h1 := congrFun (congrFun (hcut' a) p) q
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
  conv_lhs => rw [← hm p, ← mul_smul, ← op_mul, ← mul_assoc, h1]
  conv_rhs => rw [← hm p, ← mul_smul, ← op_mul]

/-- Multiplication of rows by matrices. -/
def act (a : B.A) (x : sub N ε) : sub N ε :=
  ⟨actFun N ρ a x, actFun_mem N ρ hcut' a x x.2⟩

/-- The right module structure over `B` on the rows. -/
@[instance_reducible]
def actModule : Module B.Aᵐᵒᵖ (sub N ε) where
  smul b x := act N ρ hcut' b.unop x
  one_smul x := Subtype.ext (by
    change actFun N ρ 1 x = x
    funext q
    simp only [actFun, map_one]
    rw [Finset.sum_eq_single q (fun p _ hp ↦ by rw [Matrix.one_apply_ne hp, op_zero, zero_smul])
      (by simp), Matrix.one_apply_eq, op_one, one_smul])
  mul_smul a b x := Subtype.ext (by
    change actFun N ρ ((a * b).unop) x = actFun N ρ a.unop (actFun N ρ b.unop x)
    rw [MulOpposite.unop_mul, actFun_mul])
  smul_zero a := Subtype.ext (by
    change actFun N ρ a.unop 0 = 0
    funext q; simp [actFun])
  smul_add a x y := Subtype.ext (by
    change actFun N ρ a.unop ((x : Pos → N.M) + (y : Pos → N.M)) =
      actFun N ρ a.unop x + actFun N ρ a.unop y
    funext q; simp [actFun, smul_add, Finset.sum_add_distrib])
  add_smul a b x := Subtype.ext (by
    change actFun N ρ (a + b).unop x = actFun N ρ a.unop x + actFun N ρ b.unop x
    funext q; simp [actFun, add_smul, Finset.sum_add_distrib])
  zero_smul x := Subtype.ext (by
    change actFun N ρ (0 : B.Aᵐᵒᵖ).unop x = 0
    funext q; simp [actFun])

theorem act_isScalarTower :
    letI := actModule N ρ hcut'
    IsScalarTower k B.Aᵐᵒᵖ (sub N ε) := by
  let _ := actModule N ρ hcut'
  refine ⟨fun c a x ↦ Subtype.ext ?_⟩
  change actFun N ρ (c • a).unop x = c • actFun N ρ a.unop x
  funext q
  simp only [actFun, MulOpposite.unop_smul, map_smul, Matrix.smul_apply, op_smul, smul_assoc,
    Pi.smul_apply, Finset.smul_sum]

variable (hgr : ∀ m a, a ∈ B.grading m → ρ a ∈ mxGr R m)
  (hd : CutD R (ε := ε) ρ)

theorem sum_op_smul_of_mem (M M' : Matrix Pos Pos R.A)
    (hM : Matrix.diagonal ε * M = Matrix.diagonal ε * M') (m : Pos → N.M) (hm : m ∈ sub N ε)
    (q : Pos) : ∑ p, op (M p q) • m p = ∑ p, op (M' p q) • m p := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h := congrFun (congrFun hM p) q
  simp only [Matrix.diagonal_mul] at h
  rw [← hm p, ← mul_smul, ← mul_smul, ← op_mul, ← op_mul, h]

/-- The rows over `N` of a matrix representation, a right DG `B`-module. -/
def module : DifferentialGradedModule.{0, 0, 0} B :=
  letI := decomposition N hε0 hεi
  letI := actModule N ρ hcut'
  haveI := act_isScalarTower N ρ hcut'
  { M := sub N ε
    grading := gr N ε
    smul_mem := fun n m x a hx ha q ↦ by
      change actFun N ρ a x q ∈ N.grading (n + m)
      exact Submodule.sum_mem _ fun p _ ↦ N.smul_mem n m _ _ (hx p) (hgr m a ha p q)
    d := dRow N hε0 hεd
    d_comp_d := by
      ext x p
      change N.d (N.d ((x : Pos → N.M) p)) = 0
      exact LinearMap.congr_fun N.d_comp_d _
    d_mem := fun n x hx p ↦ N.d_mem n _ (hx p)
    leibniz := fun n m x a hx ha ↦ by
      apply Subtype.ext; funext q
      change N.d (actFun N ρ a x q) =
        actFun N ρ a (fun p ↦ N.d ((x : Pos → N.M) p)) q +
          (n.negOnePow : ℤ) • actFun N ρ (B.d a) x q
      have hx' := sum_op_smul_of_mem N (ρ (B.d a)) (mxD R (ρ a))
        (cutD_left R hε0 hεd ρ hcut' hd a) x x.2 q
      simp only [actFun] at hx' ⊢
      rw [hx']
      simp only [map_sum, mxD_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ N.leibniz n m _ _ (hx p) (hgr m a ha p q) }

/-- The entries of an element of the rows. -/
def ent (x : (module N hε0 hεi hεd ρ hcut' hgr hd).M) : Pos → N.M :=
  (show sub N ε from x).1

theorem ent_mem (x : (module N hε0 hεi hεd ρ hcut' hgr hd).M) (p : Pos) :
    op (ε p) • ent N hε0 hεi hεd ρ hcut' hgr hd x p = ent N hε0 hεi hεd ρ hcut' hgr hd x p :=
  (show sub N ε from x).2 p

theorem ent_ext {x y : (module N hε0 hεi hεd ρ hcut' hgr hd).M}
    (h : ent N hε0 hεi hεd ρ hcut' hgr hd x = ent N hε0 hεi hεd ρ hcut' hgr hd y) : x = y :=
  Subtype.ext (p := fun x : Pos → N.M ↦ x ∈ sub N ε) h

theorem ent_smul (a : B.A) (x : (module N hε0 hεi hεd ρ hcut' hgr hd).M) (q : Pos) :
    ent N hε0 hεi hεd ρ hcut' hgr hd (op a • x) q =
      ∑ p, op (ρ a p q) • ent N hε0 hεi hεd ρ hcut' hgr hd x p :=
  rfl

theorem ent_d (x : (module N hε0 hεi hεd ρ hcut' hgr hd).M) (p : Pos) :
    ent N hε0 hεi hεd ρ hcut' hgr hd ((module N hε0 hεi hεd ρ hcut' hgr hd).d x) p =
      N.d (ent N hε0 hεi hεd ρ hcut' hgr hd x p) := rfl

theorem mem_grading_iff {n : ℤ} {x : (module N hε0 hεi hεd ρ hcut' hgr hd).M} :
    x ∈ (module N hε0 hεi hεd ρ hcut' hgr hd).grading n ↔
      ∀ p, ent N hε0 hεi hεd ρ hcut' hgr hd x p ∈ N.grading n := Iff.rfl

/-- A row from its entries. -/
def mk (m : Pos → N.M) (hm : ∀ p, op (ε p) • m p = m p) :
    (module N hε0 hεi hεd ρ hcut' hgr hd).M :=
  (⟨m, hm⟩ : sub N ε)

theorem ent_mk (m : Pos → N.M) (hm : ∀ p, op (ε p) • m p = m p) :
    ent N hε0 hεi hεd ρ hcut' hgr hd (mk N hε0 hεi hεd ρ hcut' hgr hd m hm) = m := rfl

section Hom

variable (hcut : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = ρ a * Matrix.diagonal ε)

/-- The map presented by a row: `y ↦ ∑ p, m p y p`. -/
def pairing (m : Pos → N.M) : (colModule R hε0 hεi hεd).M →ₗ[k] N.M where
  toFun y := ∑ p, op (colV R hε0 hεi hεd y p) • m p
  map_add' y z := by
    change ∑ p, op ((colV R hε0 hεi hεd y + colV R hε0 hεi hεd z) p) • m p = _
    simp only [Pi.add_apply, op_add, add_smul, Finset.sum_add_distrib]
  map_smul' c y := by
    change ∑ p, op ((c • colV R hε0 hεi hεd y) p) • m p = c • _
    simp only [Pi.smul_apply, op_smul, smul_assoc, Finset.smul_sum]

theorem pairing_apply (m : Pos → N.M) (y : (colModule R hε0 hεi hεd).M) :
    pairing N hε0 hεi hεd m y = ∑ p, op (colV R hε0 hεi hεd y p) • m p := rfl

theorem pairing_smul (m : Pos → N.M) (a : R.A) (y : (colModule R hε0 hεi hεd).M) :
    pairing N hε0 hεi hεd m (op a • y) = op a • pairing N hε0 hεi hεd m y := by
  simp only [pairing_apply, colV_smul, Finset.smul_sum, op_mul, mul_smul]

theorem pairing_mem {n : ℤ} {m : Pos → N.M} (hm : ∀ p, m p ∈ N.grading n) (i : ℤ)
    {y : (colModule R hε0 hεi hεd).M} (hy : y ∈ (colModule R hε0 hεi hεd).grading i) :
    pairing N hε0 hεi hεd m y ∈ N.grading (i + n) := by
  rw [add_comm]
  exact Submodule.sum_mem _ fun p _ ↦ N.smul_mem n i _ _ (hm p) (hy p)

/-- A homogeneous row as a homogeneous map. -/
def rowHom (n : ℤ) (x : (module N hε0 hεi hεd ρ hcut' hgr hd).grading n) :
    HomogeneousMap R (colModule R hε0 hεi hεd) N n :=
  ⟨pairing N hε0 hεi hεd (ent N hε0 hεi hεd ρ hcut' hgr hd x.1),
    fun i _ hy ↦ pairing_mem N hε0 hεi hεd x.2 i hy,
    fun a y ↦ pairing_smul N hε0 hεi hεd _ a y⟩

/-- The row of values of a homogeneous map on the generators. -/
def homRow (n : ℤ) (f : HomogeneousMap R (colModule R hε0 hεi hεd) N n) :
    (module N hε0 hεi hεd ρ hcut' hgr hd).grading n :=
  ⟨mk N hε0 hεi hεd ρ hcut' hgr hd (fun p ↦ f.val (colGen R hε0 hεi hεd p)) fun p ↦ by
      rw [← f.property.2, colGen_smul_idem],
    fun p ↦ by
      change f.val (colGen R hε0 hεi hεd p) ∈ _
      simpa using f.property.1 0 _ (colGen_mem R hε0 hεi hεd p)⟩

theorem rowHom_homRow (n : ℤ) (f : HomogeneousMap R (colModule R hε0 hεi hεd) N n) :
    rowHom N hε0 hεi hεd ρ hcut' hgr hd n (homRow N hε0 hεi hεd ρ hcut' hgr hd n f) = f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  change ∑ p, op (colV R hε0 hεi hεd y p) • f.val (colGen R hε0 hεi hεd p) = f.val y
  conv_rhs => rw [← sum_colGen R hε0 hεi hεd y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [f.property.2]

theorem homRow_rowHom (n : ℤ) (x : (module N hε0 hεi hεd ρ hcut' hgr hd).grading n) :
    homRow N hε0 hεi hεd ρ hcut' hgr hd n (rowHom N hε0 hεi hεd ρ hcut' hgr hd n x) = x := by
  apply Subtype.ext
  apply ent_ext
  funext p
  change ∑ q, op (colV R hε0 hεi hεd (colGen R hε0 hεi hεd p) q) •
    ent N hε0 hεi hεd ρ hcut' hgr hd x.1 q = _
  rw [colGen_val, Finset.sum_eq_single p (fun q _ hq ↦ by
    rw [Pi.single_eq_of_ne hq, op_zero, zero_smul]) (by simp), Pi.single_eq_same, ent_mem]

/-- **The rows over `N` present the internal Hom of the column bimodule into `N`.** -/
def homData :
    HomModuleData B R (colModule R hε0 hεi hεd) N
      (colBim R hε0 hεi hεd ρ hgr hd hcut).leftAction where
  module := module N hε0 hεi hεd ρ hcut' hgr hd
  homogeneousEquiv n :=
    { toFun := rowHom N hε0 hεi hεd ρ hcut' hgr hd n
      invFun := homRow N hε0 hεi hεd ρ hcut' hgr hd n
      left_inv := homRow_rowHom N hε0 hεi hεd ρ hcut' hgr hd n
      right_inv := rowHom_homRow N hε0 hεi hεd ρ hcut' hgr hd n
      map_add' x y := Subtype.ext (LinearMap.ext fun z ↦ by
        change ∑ p, op (colV R hε0 hεi hεd z p) •
          (ent N hε0 hεi hεd ρ hcut' hgr hd x.1 p + ent N hε0 hεi hεd ρ hcut' hgr hd y.1 p) = _
        simp only [smul_add, Finset.sum_add_distrib]
        rfl)
      map_smul' c x := Subtype.ext (LinearMap.ext fun z ↦ by
        change ∑ p, op (colV R hε0 hεi hεd z p) • (c • ent N hε0 hεi hεd ρ hcut' hgr hd x.1 p) = _
        simp only [smul_comm' N, ← Finset.smul_sum]
        rfl) }
  map_d n f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    rw [homogeneousMapDifferential_val]
    change ∑ p, op (colV R hε0 hεi hεd y p) • N.d (ent N hε0 hεi hεd ρ hcut' hgr hd f.1 p) =
      N.d (∑ p, op (colV R hε0 hεi hεd y p) • ent N hε0 hεi hεd ρ hcut' hgr hd f.1 p) -
        DifferentialGraded.gradedSign k n • ∑ p, op (colV R hε0 hεi hεd
          ((colModule R hε0 hεi hεd).d y) p) • ent N hε0 hεi hεd ρ hcut' hgr hd f.1 p
    rw [← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul]
    simp only [map_sum, Finset.smul_sum, colV_d, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [DGModule.leibniz_any N (show ent N hε0 hεi hεd ρ hcut' hgr hd f.1 p ∈ N.grading n
      from f.2 p), add_sub_cancel_right]
  map_smul n m p f a x := by
    change ∑ q, op (colV R hε0 hεi hεd x.1 q) • actFun N ρ a
      (ent N hε0 hεi hεd ρ hcut' hgr hd f.1) q =
        ∑ q, op (colV R hε0 hεi hεd _ q) • ent N hε0 hεi hεd ρ hcut' hgr hd f.1 q
    let _ : Module B.A (colModule R hε0 hεi hεd).M := colActModule R hεi ρ hcut
    have _ : IsScalarTower k B.A (colModule R hε0 hεi hεd).M := colAct_isScalarTower R hεi ρ hcut
    have key := bimoduleOfAction_action (colModule R hε0 hεi hεd) (colAct_mem R hεi ρ hcut hgr)
      (fun m _ a x ha _ ↦ colAct_leibniz R hε0 hεi hεd ρ hcut hgr hd m a x ha)
      (colAct_comm R hεi ρ hcut) m p a x
    dsimp only at key ⊢
    erw [key]
    change _ = ∑ q, op ((ρ a *ᵥ colV R hε0 hεi hεd x.1) q) •
      ent N hε0 hεi hεd ρ hcut' hgr hd f.1 q
    simp only [actFun, Matrix.mulVec, dotProduct, Finset.op_sum, Finset.sum_smul, Finset.smul_sum,
      op_mul, mul_smul]
    exact Finset.sum_comm

/-- **The rows over `N` are the internal Hom** of the column bimodule into `N`. -/
def homIso :
    module N hε0 hεi hεd ρ hcut' hgr hd ≅
      (homPresentation (colBim R hε0 hεi hεd ρ hgr hd hcut) N).module :=
  HomModuleData.compare (homData N hε0 hεi hεd ρ hcut' hgr hd hcut)
    (homPresentation (colBim R hε0 hεi hεd ρ hgr hd hcut) N)

end Hom

end Action

end IntegralARC.Kernel.RowsOver
