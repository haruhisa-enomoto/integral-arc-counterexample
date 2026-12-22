module

public import IntegralARC.Kernel.ProjectiveClosedMap

/-! # The coinduced module of a graded complex

Let `Z` be a graded complex of `R`-modules and `e` a closed idempotent of degree `0` of a DG
algebra `A`. The finite sums of homogeneous `R`-linear maps `u : A → Z` with `u (x e) = u x` form a
right DG `A`-module `coind A e Z`, with `(u a)(x) = u (a x)` and the Hom differential. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite

/-- A graded complex of `R`-modules with independent graded pieces. -/
structure GradedComplex (R : Type) [CommRing R] where
  /-- The underlying module. -/
  M : Type
  [addCommGroup : AddCommGroup M]
  [module : Module R M]
  /-- The graded pieces. -/
  grading : ℤ → Submodule R M
  indep : iSupIndep grading
  /-- The differential. -/
  d : M →ₗ[R] M
  d_d : ∀ z, d (d z) = 0
  d_mem : ∀ (n : ℤ) (z : M), z ∈ grading n → d z ∈ grading (n + 1)

attribute [instance] GradedComplex.addCommGroup GradedComplex.module

/-- Every homogeneous cycle of positive degree shift is a boundary. -/
def GradedComplex.Acyclic {R : Type} [CommRing R] (Z : GradedComplex R) : Prop :=
  ∀ (m : ℤ) (z : Z.M), z ∈ Z.grading (m + 1) → Z.d z = 0 → ∃ w ∈ Z.grading m, Z.d w = z

variable {R : Type} [CommRing R] (A : DifferentialGradedAlgebra.{0, 0} R) (e : A.A)
  (Z : GradedComplex R)

/-- Homogeneous maps of degree `m` from `A` to `Z` with `u (x e) = u x`. -/
def coindHom (m : ℤ) : Submodule R (A.A →ₗ[R] Z.M) where
  carrier := {u | (∀ x, u (x * e) = u x) ∧ ∀ (q : ℤ) (x : A.A), x ∈ A.grading q →
    u x ∈ Z.grading (q + m)}
  add_mem' {u v} hu hv := ⟨fun x ↦ by simp only [LinearMap.add_apply, hu.1, hv.1],
    fun q x hx ↦ Submodule.add_mem _ (hu.2 q x hx) (hv.2 q x hx)⟩
  zero_mem' := ⟨fun x ↦ rfl, fun q x _ ↦ Submodule.zero_mem _⟩
  smul_mem' r u hu := ⟨fun x ↦ by simp only [LinearMap.smul_apply, hu.1],
    fun q x hx ↦ Submodule.smul_mem _ r (hu.2 q x hx)⟩

/-- Finite sums of homogeneous maps. -/
def coindCarrier : Submodule R (A.A →ₗ[R] Z.M) := ⨆ m, coindHom A e Z m

/-- Precomposition with left multiplication. -/
def precomp (a : A.A) : (A.A →ₗ[R] Z.M) →ₗ[R] (A.A →ₗ[R] Z.M) where
  toFun u := u ∘ₗ LinearMap.mulLeft R a
  map_add' _ _ := LinearMap.add_comp _ _ _
  map_smul' _ _ := LinearMap.smul_comp _ _ _

@[simp] theorem precomp_apply (a : A.A) (u : A.A →ₗ[R] Z.M) (x : A.A) :
    precomp A Z a u x = u (a * x) := rfl

theorem precomp_mem_coindHom {a : A.A} {p m : ℤ} (ha : a ∈ A.grading p) {u : A.A →ₗ[R] Z.M}
    (hu : u ∈ coindHom A e Z m) : precomp A Z a u ∈ coindHom A e Z (m + p) :=
  ⟨fun x ↦ by simp only [precomp_apply, ← mul_assoc, hu.1],
    fun q x hx ↦ by
      rw [precomp_apply]
      have := hu.2 (p + q) (a * x) (SetLike.GradedMul.mul_mem ha hx)
      rwa [show p + q + m = q + (m + p) by ring] at this⟩

theorem precomp_mem_coindCarrier (a : A.A) {u : A.A →ₗ[R] Z.M} (hu : u ∈ coindCarrier A e Z) :
    precomp A Z a u ∈ coindCarrier A e Z := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero =>
    have : precomp A Z 0 u = 0 := by ext x; simp
    rw [this]
    exact Submodule.zero_mem _
  | homogeneous a =>
    obtain ⟨a, ha⟩ := a
    induction hu using Submodule.iSup_induction' with
    | mem m u hu' =>
      exact Submodule.mem_iSup_of_mem _ (precomp_mem_coindHom A e Z ha hu')
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | add a b ha hb =>
    have : precomp A Z (a + b) u = precomp A Z a u + precomp A Z b u := by
      ext x; simp [add_mul]
    rw [this]
    exact Submodule.add_mem _ ha hb

/-- The carrier of the coinduced module. -/
abbrev Coind : Type := coindCarrier A e Z

/-- The right action by precomposition. -/
def coindAct : (A.A)ᵐᵒᵖ →+* Module.End R (Coind A e Z) where
  toFun a := (precomp A Z a.unop).restrict fun u hu ↦ precomp_mem_coindCarrier A e Z a.unop hu
  map_one' := by ext u x; simp
  map_mul' a b := by ext u x; simp [mul_assoc]
  map_zero' := by ext u x; simp
  map_add' a b := by ext u x; simp [add_mul]

instance : Module (A.A)ᵐᵒᵖ (Coind A e Z) := Module.compHom _ (coindAct A e Z)

@[simp] theorem coind_smul_apply (a : A.A) (u : Coind A e Z) (x : A.A) :
    ((op a • u : Coind A e Z) : A.A →ₗ[R] Z.M) x = (u : A.A →ₗ[R] Z.M) (a * x) := rfl

instance : IsScalarTower R (A.A)ᵐᵒᵖ (Coind A e Z) where
  smul_assoc r a u := by
    apply Subtype.ext
    ext x
    change (u : A.A →ₗ[R] Z.M) ((r • a).unop * x) = r • (u : A.A →ₗ[R] Z.M) (a.unop * x)
    rw [unop_smul, smul_mul_assoc, map_smul]

/-- The graded pieces of the coinduced module. -/
def coindGrading (m : ℤ) : Submodule R (Coind A e Z) :=
  (coindHom A e Z m).comap (coindCarrier A e Z).subtype

theorem iSupIndep_coindHom : iSupIndep (coindHom A e Z) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum m hm
  ext x
  rw [LinearMap.zero_apply]
  induction x using DirectSum.Decomposition.inductionOn A.grading with
  | zero => rw [map_zero]
  | @homogeneous q x =>
    obtain ⟨x, hx⟩ := x
    have hZ := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero Z.grading).mp Z.indep
      (s.image (q + ·)) (fun j ↦ v (j - q) x) ?_ ?_ (q + m) (Finset.mem_image_of_mem _ hm)
    · simpa using hZ
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      simpa using (hv i hi).2 q x hx
    · rw [Finset.sum_image (fun i _ j _ h ↦ by simpa using h)]
      simpa using congrArg (fun u : A.A →ₗ[R] Z.M ↦ u x) hsum
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

theorem isInternal_coindGrading : DirectSum.IsInternal (coindGrading A e Z) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum m hm
    apply Subtype.ext
    have := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (iSupIndep_coindHom A e Z) s
      (fun i ↦ (v i : A.A →ₗ[R] Z.M)) hv (by simpa using congrArg Subtype.val hsum) m hm
    simpa using this
  · rw [eq_top_iff]
    rintro ⟨u, hu⟩ -
    induction hu using Submodule.iSup_induction' with
    | mem m u hu' => exact Submodule.mem_iSup_of_mem m hu'
    | zero => exact Submodule.zero_mem _
    | add u v hu hv hu' hv' =>
      exact Submodule.add_mem _ hu' hv'

instance : DirectSum.Decomposition (coindGrading A e Z) :=
  (isInternal_coindGrading A e Z).chooseDecomposition

variable {A e}

/-- The differential of `A` on `x e`, for a closed idempotent `e` of degree `0`. -/
theorem d_mul_idem (he : e ∈ A.grading 0) (hde : A.d e = 0) (x : A.A) :
    A.d (x * e) = A.d x * e := by
  induction x using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | @homogeneous q x =>
    rw [A.leibniz q 0 x.1 e x.2 he, hde, mul_zero, smul_zero, add_zero]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]

/-- The Leibniz rule with a homogeneous left factor and any right factor. -/
theorem d_mul_left {a : A.A} {m : ℤ} (ha : a ∈ A.grading m) (x : A.A) :
    A.d (a * x) = A.d a * x + (m.negOnePow : ℤ) • (a * A.d x) := by
  induction x using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | @homogeneous q x => exact A.leibniz m q a x.1 ha x.2
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add, mul_add, smul_add]; abel

variable (A e)

/-- The Hom differential on maps of degree `m`. -/
def dMap (m : ℤ) (u : A.A →ₗ[R] Z.M) : A.A →ₗ[R] Z.M :=
  Z.d ∘ₗ u - (m.negOnePow : ℤ) • (u ∘ₗ A.d)

theorem dMap_mem_coindHom (he : e ∈ A.grading 0) (hde : A.d e = 0) {m : ℤ}
    {u : A.A →ₗ[R] Z.M} (hu : u ∈ coindHom A e Z m) : dMap A Z m u ∈ coindHom A e Z (m + 1) :=
  ⟨fun x ↦ by simp only [dMap, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      d_mul_idem he hde, hu.1],
    fun q x hx ↦ by
      simp only [dMap, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
      refine Submodule.sub_mem _ ?_ (Submodule.smul_of_tower_mem _ _ ?_)
      · have := Z.d_mem _ _ (hu.2 q x hx)
        rwa [add_assoc] at this
      · have := hu.2 (q + 1) _ (A.d_mem q x hx)
        rwa [show q + 1 + m = q + (m + 1) by ring] at this⟩

@[simp] theorem dMap_apply (m : ℤ) (u : A.A →ₗ[R] Z.M) (x : A.A) :
    dMap A Z m u x = Z.d (u x) - (m.negOnePow : ℤ) • u (A.d x) := rfl

theorem dMap_add (m : ℤ) (u v : A.A →ₗ[R] Z.M) :
    dMap A Z m (u + v) = dMap A Z m u + dMap A Z m v := by
  ext x
  simp only [dMap_apply, LinearMap.add_apply, map_add, smul_add]
  abel

theorem dMap_smul (m : ℤ) (r : R) (u : A.A →ₗ[R] Z.M) :
    dMap A Z m (r • u) = r • dMap A Z m u := by
  ext x
  simp only [dMap_apply, LinearMap.smul_apply, map_smul, smul_sub, smul_comm r]

theorem dMap_dMap (m : ℤ) (u : A.A →ₗ[R] Z.M) : dMap A Z (m + 1) (dMap A Z m u) = 0 := by
  ext x
  have h1 : A.d (A.d x) = 0 := LinearMap.congr_fun A.d_comp_d x
  rw [dMap_apply, dMap_apply, dMap_apply, h1, map_zero, smul_zero, sub_zero, map_sub, Z.d_d,
    map_zsmul, Int.negOnePow_succ, Units.val_neg, neg_smul, LinearMap.zero_apply]
  abel

variable (he : e ∈ A.grading 0) (hde : A.d e = 0)

include he hde in
/-- The differential on one graded piece, into the coinduced module. -/
def dPiece (m : ℤ) : coindGrading A e Z m →ₗ[R] Coind A e Z where
  toFun u := ⟨dMap A Z m u.1.1, Submodule.mem_iSup_of_mem (m + 1)
    (dMap_mem_coindHom A e Z he hde u.2)⟩
  map_add' _ _ := Subtype.ext (dMap_add A Z m _ _)
  map_smul' r _ := Subtype.ext (dMap_smul A Z m r _)

/-- The differential of the coinduced module. -/
def coindD : Coind A e Z →ₗ[R] Coind A e Z :=
  DirectSum.toModule R ℤ _ (dPiece A e Z he hde) ∘ₗ
    (DirectSum.decomposeLinearEquiv (coindGrading A e Z)).toLinearMap

theorem coindD_of_mem {m : ℤ} {u : Coind A e Z} (hu : u ∈ coindGrading A e Z m) :
    ((coindD A e Z he hde u : Coind A e Z) : A.A →ₗ[R] Z.M) = dMap A Z m u := by
  rw [coindD, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (coindGrading A e Z) hu]
  erw [DirectSum.toModule_lof]
  rfl

theorem coindD_mem {m : ℤ} {u : Coind A e Z} (hu : u ∈ coindGrading A e Z m) :
    coindD A e Z he hde u ∈ coindGrading A e Z (m + 1) := by
  change ((coindD A e Z he hde u : Coind A e Z) : A.A →ₗ[R] Z.M) ∈ coindHom A e Z (m + 1)
  rw [coindD_of_mem A e Z he hde hu]
  exact dMap_mem_coindHom A e Z he hde hu

theorem coindD_coindD (u : Coind A e Z) : coindD A e Z he hde (coindD A e Z he hde u) = 0 := by
  induction u using DirectSum.Decomposition.inductionOn (coindGrading A e Z) with
  | zero => simp only [map_zero]
  | @homogeneous m u =>
    apply Subtype.ext
    rw [coindD_of_mem A e Z he hde (coindD_mem A e Z he hde u.2), coindD_of_mem A e Z he hde u.2,
      dMap_dMap]
    rfl
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]

/-- **The coinduced module.** -/
def coind : DifferentialGradedModule.{0, 0, 0} A where
  M := Coind A e Z
  grading := coindGrading A e Z
  smul_mem n m u a hu ha := precomp_mem_coindHom A e Z ha hu
  d := coindD A e Z he hde
  d_comp_d := LinearMap.ext (coindD_coindD A e Z he hde)
  d_mem n u hu := coindD_mem A e Z he hde hu
  leibniz n m u a hu ha := by
    apply Subtype.ext
    rw [coindD_of_mem A e Z he hde (precomp_mem_coindHom A e Z ha hu)]
    ext x
    simp only [dMap_apply, coind_smul_apply, Submodule.coe_add, LinearMap.add_apply,
      Submodule.coe_smul_of_tower, LinearMap.smul_apply]
    rw [coindD_of_mem A e Z he hde hu, dMap_apply, d_mul_left ha, map_add, map_zsmul,
      Int.negOnePow_add, Units.val_mul, mul_smul, smul_add]
    abel

section Eval

variable {A e Z he hde} {Y : DifferentialGradedModule.{0, 0, 0} A}

/-- `x ↦ u (y x)`. -/
def evalMap (u : Y.M →ₗ[R] Z.M) (y : Y.M) : A.A →ₗ[R] Z.M where
  toFun x := u (op x • y)
  map_add' x x' := by simp only [MulOpposite.op_add, add_smul, map_add]
  map_smul' r x := by simp only [MulOpposite.op_smul, smul_assoc, map_smul, RingHom.id_apply]

@[simp] theorem evalMap_apply (u : Y.M →ₗ[R] Z.M) (y : Y.M) (x : A.A) :
    evalMap u y x = u (op x • y) := rfl

theorem evalMap_mem {u : Y.M →ₗ[R] Z.M} (hue : ∀ y, u (op e • y) = u y) {k : ℤ}
    (hdeg : ∀ (q : ℤ) (y : Y.M), y ∈ Y.grading q → u y ∈ Z.grading (q + k)) {p : ℤ} {y : Y.M}
    (hy : y ∈ Y.grading p) : evalMap u y ∈ coindHom A e Z (p + k) :=
  ⟨fun x ↦ by
      change u (op (x * e) • y) = u (op x • y)
      rw [op_mul, mul_smul, hue],
    fun q x hx ↦ by
      have := hdeg _ _ (Y.smul_mem p q y x hy hx)
      rwa [show p + q + k = q + (p + k) by ring] at this⟩

theorem evalMap_mem_carrier {u : Y.M →ₗ[R] Z.M} (hue : ∀ y, u (op e • y) = u y) {k : ℤ}
    (hdeg : ∀ (q : ℤ) (y : Y.M), y ∈ Y.grading q → u y ∈ Z.grading (q + k)) (y : Y.M) :
    evalMap u y ∈ coindCarrier A e Z := by
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero =>
    have : evalMap u (0 : Y.M) = 0 := by ext x; simp [evalMap]
    rw [this]; exact Submodule.zero_mem _
  | @homogeneous p y => exact Submodule.mem_iSup_of_mem _ (evalMap_mem hue hdeg y.2)
  | add y y' hy hy' =>
    have : evalMap u (y + y') = evalMap u y + evalMap u y' := by ext x; simp [evalMap]
    rw [this]; exact Submodule.add_mem _ hy hy'

variable (he hde) in
/-- **Closed maps out of `Y e` are boundaries.** If `Y` is homotopically projective and the
coinduced module of `Z` at `e` is acyclic, every closed map `Y e → Z` of degree `k` is a
boundary. -/
theorem exists_eq_d_add_of_coind {u : Y.M →ₗ[R] Z.M}
    (hY : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj Y))
    (hN : (coind A e Z he hde).toCochainComplex.Acyclic)
    (hue : ∀ y, u (op e • y) = u y) {k : ℤ}
    (hdeg : ∀ (q : ℤ) (y : Y.M), y ∈ Y.grading q → u y ∈ Z.grading (q + k))
    (hcl : ∀ y, Z.d (u y) = (k.negOnePow : ℤ) • u (Y.d y)) :
    ∃ H : Y.M →ₗ[R] Z.M, (∀ y, H (op e • y) = H y) ∧
      (∀ (q : ℤ) (y : Y.M), y ∈ Y.grading q → H y ∈ Z.grading (q + (k - 1))) ∧
      ∀ y, u y = Z.d (H y) + (k.negOnePow : ℤ) • H (Y.d y) := by
  let Φv : Y.M →ₗ[R] Coind A e Z :=
    { toFun := fun y ↦ ⟨evalMap u y, evalMap_mem_carrier hue hdeg y⟩
      map_add' := fun y y' ↦ Subtype.ext (LinearMap.ext fun x ↦ by
        change u (op x • (y + y')) = u (op x • y) + u (op x • y')
        rw [smul_add, map_add])
      map_smul' := fun r y ↦ Subtype.ext (LinearMap.ext fun x ↦ by
        change u (op x • (r • y)) = r • u (op x • y)
        rw [smul_comm, map_smul]) }
  have hΦ : Φv ∈ homogeneousMapSubmodule A Y (coind A e Z he hde) k :=
    ⟨fun i y hy ↦ evalMap_mem hue hdeg hy, fun a y ↦ Subtype.ext (by
      ext x
      change u (op x • op a • y) = u (op (a * x) • y)
      rw [← mul_smul, ← op_mul])⟩
  let Φ : HomogeneousMap A Y (coind A e Z he hde) k := ⟨Φv, hΦ⟩
  have hΦmem : ∀ {p : ℤ} {y : Y.M}, y ∈ Y.grading p → Φv y ∈ coindGrading A e Z (p + k) :=
    fun hy ↦ evalMap_mem hue hdeg hy
  have hdΦ : ∀ y, coindD A e Z he hde (Φv y) =
      DifferentialGraded.gradedSign R k • Φv (Y.d y) := by
    intro y
    induction y using DirectSum.Decomposition.inductionOn Y.grading with
    | zero => simp only [map_zero, smul_zero]
    | @homogeneous p y =>
      obtain ⟨y, hy⟩ := y
      apply Subtype.ext
      rw [coindD_of_mem A e Z he hde (hΦmem hy)]
      ext x
      change Z.d (u (op x • y)) - ((p + k).negOnePow : ℤ) • u (op (A.d x) • y) =
        DifferentialGraded.gradedSign R k • u (op x • Y.d y)
      induction x using DirectSum.Decomposition.inductionOn A.grading with
      | zero => simp
      | @homogeneous q x =>
        obtain ⟨x, hx⟩ := x
        rw [hcl, Y.leibniz p q y x hy hx, map_add, map_zsmul, smul_add, smul_smul,
          ← Units.val_mul, ← Int.negOnePow_add, add_comm k p, ← DifferentialGraded.intCast_negOnePow,
          Int.cast_smul_eq_zsmul]
        abel
      | add x x' hx hx' =>
        simp only [MulOpposite.op_add, add_smul, map_add, smul_add] at hx hx' ⊢
        rw [← hx, ← hx']
        abel
    | add y y' hy hy' => simp only [map_add, smul_add, hy, hy']
  have hΦcl : homogeneousMapDifferential A Φ = 0 := by
    apply Subtype.ext
    ext y : 1
    change coindD A e Z he hde (Φv y) - DifferentialGraded.gradedSign R k • Φv (Y.d y) = 0
    rw [hdΦ, sub_self]
  obtain ⟨c, hc⟩ := exists_homogeneousMapDifferential_eq hY hN Φ hΦcl
  have hcar : ∀ v ∈ coindCarrier A e Z, ∀ x, v (x * e) = v x := by
    intro v hv
    induction hv using Submodule.iSup_induction' with
    | mem m v hv' => exact hv'.1
    | zero => intro x; rfl
    | add v w _ _ hv hw => intro x; rw [LinearMap.add_apply, LinearMap.add_apply, hv, hw]
  have hd1 : A.d 1 = 0 := by
    simpa using A.leibniz 0 0 1 1 (SetLike.one_mem_graded A.grading)
      (SetLike.one_mem_graded A.grading)
  let cv : Y.M →ₗ[R] Coind A e Z := c.1
  have hcv_smul : ∀ y, cv (op e • y) = op e • cv y := fun y ↦ c.2.2 e y
  have hcv_mem : ∀ {q : ℤ} {y : Y.M}, y ∈ Y.grading q → cv y ∈ coindGrading A e Z (q + (k - 1)) :=
    fun {q y} hy ↦ c.2.1 q y hy
  have hcv_d : ∀ y, coindD A e Z he hde (cv y) -
      DifferentialGraded.gradedSign R (k - 1) • cv (Y.d y) = Φv y := fun y ↦
    LinearMap.congr_fun hc y
  let ev : Coind A e Z →ₗ[R] Z.M :=
    { toFun := fun v ↦ (v : A.A →ₗ[R] Z.M) 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨ev ∘ₗ cv, fun y ↦ ?_, fun q y hy ↦ ?_, fun y ↦ ?_⟩
  · change ((cv (op e • y) : Coind A e Z) : A.A →ₗ[R] Z.M) 1 = ((cv y : Coind A e Z) : A.A →ₗ[R] Z.M) 1
    rw [hcv_smul]
    change ((cv y : Coind A e Z) : A.A →ₗ[R] Z.M) (e * 1) = _
    rw [mul_one]
    simpa only [one_mul] using hcar _ (cv y).2 1
  · have := (hcv_mem hy).2 0 1 (SetLike.one_mem_graded A.grading)
    rwa [zero_add] at this
  · have key : ∀ y, u y = Z.d (ev (cv y)) + ((k.negOnePow : ℤ)) • ev (cv (Y.d y)) := by
      intro y
      induction y using DirectSum.Decomposition.inductionOn Y.grading with
      | zero => simp
      | @homogeneous p y =>
        obtain ⟨y, hy⟩ := y
        have h1 := congrArg (fun v : Coind A e Z ↦ (v : A.A →ₗ[R] Z.M) 1) (hcv_d y)
        simp only [Submodule.coe_sub, LinearMap.sub_apply, Submodule.coe_smul_of_tower,
          LinearMap.smul_apply] at h1
        rw [coindD_of_mem A e Z he hde (hcv_mem hy), dMap_apply, hd1, map_zero, smul_zero,
          sub_zero] at h1
        change _ - _ = u (op 1 • y) at h1
        rw [op_one, one_smul] at h1
        rw [← h1, ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul,
          Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
          mul_neg, mul_one, neg_smul, sub_neg_eq_add]
        rfl
      | add y y' hy hy' =>
        simp only [map_add, smul_add, hy, hy']
        abel
    exact key y

end Eval

end IntegralARC.Kernel
