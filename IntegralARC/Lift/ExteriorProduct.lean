module

public import IntegralARC.Lift.FiniteDirectedResolution
public import StacksFrontier.Algebra.DifferentialGraded.TensorProductInclusion
public import StacksFrontier.Algebra.DifferentialGraded.TensorProductLift
public import StacksFrontier.Algebra.DifferentialGraded.TensorProductHomPair
public import StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleOfTensor
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorFunctor
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorHomAdjunction
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionShift
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorBimoduleVariable
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorPlainTowerCounit

/-!
# Exterior Tensor Product of DG Algebras and DG Modules over Arbitrary `CommRing R`

Constructs over an arbitrary commutative ring `R : Type 0`:
1. Structural DG algebra isomorphisms:
   - `tensorSwap : A ⊗ B ≅ B ⊗ A`
   - `dgTensorAssoc` / `dgTensorAssocInv : (A₁ ⊗ A₂) ⊗ A₃ ≅ A₁ ⊗ (A₂ ⊗ A₃)`
   - `oppMap`, `oppTensorHom` / `oppTensorInv : A₁ᵒᵖ ⊗ A₂ᵒᵖ ≅ (A₁ ⊗ A₂)ᵒᵖ`
   - `tensorMiddleFour : (X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ≅ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂)`
   - `envelopingTensorToProdHom` / `envelopingTensorToProdInv :
     tensorAlgebra (A₁ ⊗ A₂) (B₁ ⊗ B₂) ≅ tensorAlgebra A₁ B₁ ⊗ tensorAlgebra A₂ B₂`.
2. Exterior product `dgExtModule M₁ M₂` of right DG modules over `A₁ ⊗_R A₂`, functoriality
   `dgExtMap`, and preservation of `HasFiniteVertexCell` (`hasFiniteVertexCell_dgExtModule`).
3. Bimodule realizations `dgExtLeftBimodule A₁ M₂` and `dgExtRightBimodule M₁ A₂` with strict
   module isomorphisms
   - `tensorObj (dgExtLeftBimodule A₁ M₂) M₁ ≅ dgExtModule M₁ M₂`
   - `tensorObj (dgExtRightBimodule M₁ A₂) M₂ ≅ dgExtModule M₁ M₂`,
   giving triangulated, shift-commuting, coproduct-preserving exterior functors
   `dgExtLeftFunctor M₂ : D(A₁) ⥤ D(A₁ ⊗ A₂)` and `dgExtRightFunctor M₁ : D(A₂) ⥤ D(A₁ ⊗ A₂)`
   with builtin right adjoints `derivedHomFunctor`!
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
open DifferentialGraded.Bimodule
open scoped TensorProduct DirectSum

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

/-! ## Section 1: DGA Tensor Structural Isomorphisms over `CommRing R` -/

section DGATensorStruct

variable {R : Type 0} [CommRing R]

lemma dgaHom_ext {A B : DifferentialGradedAlgebra.{0, 0} R} {f g : A.Hom B}
    (h : ∀ a : A.A, f.toAlgebraHom a = g.toAlgebraHom a) : f = g := by
  cases f; cases g
  congr
  exact AlgHom.ext h

/-- Induction principle on `A ⊗_R B` over any commutative ring `R`. -/
lemma dgaTensor_induction (A B : DifferentialGradedAlgebra.{0, 0} R)
    {P : (tensorProduct A B).A → Prop}
    (hzero : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (htmul : ∀ (m n : ℤ) (a : A.grading m) (b : B.grading n),
      P (GradedTensorProduct.of R A.grading B.grading (a.1 ⊗ₜ[R] b.1)))
    (t : (tensorProduct A B).A) : P t := by
  obtain ⟨u, rfl⟩ := (GradedTensorProduct.of R A.grading B.grading).surjective t
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | tmul a b =>
    induction a using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simpa only [TensorProduct.zero_tmul, map_zero] using hzero
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add]; exact hadd _ _ hx hy
    | @homogeneous m a =>
      induction b using DirectSum.Decomposition.inductionOn B.grading with
      | zero => simpa only [TensorProduct.tmul_zero, map_zero] using hzero
      | add x y hx hy => rw [TensorProduct.tmul_add, map_add]; exact hadd _ _ hx hy
      | @homogeneous n b => exact htmul m n a b

lemma tensorSwap_anticommutes (A B : DifferentialGradedAlgebra.{0, 0} R) :
    AnticommutesAlong A B (tensorProduct B A) (tensorInclRight B A) (tensorInclLeft B A) := by
  intro i j a b
  have h := anticommutesAlong_tensorIncl B A j i b a
  rw [h, smul_smul, mul_comm j i, ← zpow_add, show i * j + i * j = 2 * (i * j) by ring,
    zpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide, one_zpow, one_smul]

/-- Graded tensor swap `A ⊗ B ⟶ B ⊗ A`, `a ⊗ b ↦ (-1)^{|a||b|} b ⊗ a`. -/
def tensorSwap (A B : DifferentialGradedAlgebra.{0, 0} R) :
    (tensorProduct A B).Hom (tensorProduct B A) :=
  tensorLift (tensorSwap_anticommutes A B)

lemma tensorSwap_tmul (A B : DifferentialGradedAlgebra.{0, 0} R) (a : A.A) (b : B.A) :
    (tensorSwap A B).toAlgebraHom (GradedTensorProduct.of R A.grading B.grading (a ⊗ₜ[R] b)) =
      (tensorInclRight B A).toAlgebraHom a * (tensorInclLeft B A).toAlgebraHom b := by
  rw [tensorSwap, tensorLift_toAlgebraHom]
  exact tensorLiftAlgebraHom_tmul (tensorSwap_anticommutes A B) a b

lemma tensorSwap_tmul_hom (A B : DifferentialGradedAlgebra.{0, 0} R)
    {m n : ℤ} (a : A.grading m) (b : B.grading n) :
    (tensorSwap A B).toAlgebraHom (GradedTensorProduct.of R A.grading B.grading (a.1 ⊗ₜ[R] b.1)) =
      ((m * n).negOnePow : ℤ) • GradedTensorProduct.of R B.grading A.grading (b.1 ⊗ₜ[R] a.1) := by
  rw [tensorSwap_tmul]
  have hcomm := anticommutesAlong_tensorIncl B A n m b a
  have hmul : (tensorInclLeft B A).toAlgebraHom b.1 * (tensorInclRight B A).toAlgebraHom a.1 =
      GradedTensorProduct.of R B.grading A.grading (b.1 ⊗ₜ[R] a.1) := by
    change GradedTensorProduct.includeLeft B.grading A.grading b.1 *
        GradedTensorProduct.includeRight B.grading A.grading a.1 = _
    rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
    exact (GradedTensorProduct.tmul_zero_coe_mul_coe_tmul B.grading A.grading b.1
      ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ a.1).trans
      (by rw [mul_one, one_mul])
  have hsq : ((m * n).negOnePow : ℤ) * ((m * n).negOnePow : ℤ) = 1 := by
    rw [← Units.val_mul, ← Int.negOnePow_add, show m * n + m * n = 2 * (m * n) by ring,
      Int.negOnePow_even _ ⟨m * n, by ring⟩, Units.val_one]
  have h1 := congrArg (((m * n).negOnePow : ℤ) • ·) hcomm
  rw [Units.smul_def, smul_smul, show (((-1 : ℤˣ) ^ (m * n) : ℤˣ) : ℤ) = ((m * n).negOnePow : ℤ) from rfl,
    hsq, one_zsmul, hmul] at h1
  exact h1.symm

lemma tensorSwap_comp_self (A B : DifferentialGradedAlgebra.{0, 0} R) :
    (tensorSwap B A).comp (tensorSwap A B) = (tensorProduct A B).idHom := by
  apply dgaHom_ext; intro t
  change (tensorSwap B A).toAlgebraHom ((tensorSwap A B).toAlgebraHom t) = t
  induction t using dgaTensor_induction A B with
  | hzero => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | htmul m n a b =>
    rw [tensorSwap_tmul_hom, map_zsmul, tensorSwap_tmul_hom, smul_smul, mul_comm n m]
    have hsq : ((m * n).negOnePow : ℤ) * ((m * n).negOnePow : ℤ) = 1 := by
      rw [← Units.val_mul, ← Int.negOnePow_add, show m * n + m * n = 2 * (m * n) by ring,
        Int.negOnePow_even _ ⟨m * n, by ring⟩, Units.val_one]
    rw [hsq, one_zsmul]

lemma dgTensorAssoc_h12 (A₁ A₂ A₃ : DifferentialGradedAlgebra.{0, 0} R) :
    AnticommutesAlong A₁ A₂ (tensorProduct A₁ (tensorProduct A₂ A₃))
      (tensorInclLeft A₁ (tensorProduct A₂ A₃))
      ((tensorInclRight A₁ (tensorProduct A₂ A₃)).comp (tensorInclLeft A₂ A₃)) := fun m n a b ↦
  anticommutesAlong_tensorIncl A₁ (tensorProduct A₂ A₃) m n a
    ⟨(tensorInclLeft A₂ A₃).toAlgebraHom b.1, (tensorInclLeft A₂ A₃).map_grading n b.1 b.2⟩

lemma dgTensorAssoc_h12_3 (A₁ A₂ A₃ : DifferentialGradedAlgebra.{0, 0} R) :
    AnticommutesAlong (tensorProduct A₁ A₂) A₃ (tensorProduct A₁ (tensorProduct A₂ A₃))
      (tensorLift (dgTensorAssoc_h12 A₁ A₂ A₃))
      ((tensorInclRight A₁ (tensorProduct A₂ A₃)).comp (tensorInclRight A₂ A₃)) := by
  let i1 := tensorInclLeft A₁ (tensorProduct A₂ A₃)
  let i2 := (tensorInclRight A₁ (tensorProduct A₂ A₃)).comp (tensorInclLeft A₂ A₃)
  let i3 := (tensorInclRight A₁ (tensorProduct A₂ A₃)).comp (tensorInclRight A₂ A₃)
  let f12 := tensorLift (dgTensorAssoc_h12 A₁ A₂ A₃)
  intro m n x c
  have h13 : ∀ (p : ℤ) (a : A₁.grading p),
      i1.toAlgebraHom a.1 * i3.toAlgebraHom c.1 =
        ((-1 : ℤˣ) ^ (n * p)) • (i3.toAlgebraHom c.1 * i1.toAlgebraHom a.1) := fun p a ↦
    anticommutesAlong_tensorIncl A₁ (tensorProduct A₂ A₃) p n a
      ⟨(tensorInclRight A₂ A₃).toAlgebraHom c.1, (tensorInclRight A₂ A₃).map_grading n c.1 c.2⟩
  have h23 : ∀ (q : ℤ) (b : A₂.grading q),
      i2.toAlgebraHom b.1 * i3.toAlgebraHom c.1 =
        ((-1 : ℤˣ) ^ (n * q)) • (i3.toAlgebraHom c.1 * i2.toAlgebraHom b.1) := fun q b ↦ by
    have h := anticommutesAlong_tensorIncl A₂ A₃ q n b c
    have hmap := congrArg (tensorInclRight A₁ (tensorProduct A₂ A₃)).toAlgebraHom h
    rw [map_mul, Units.smul_def, map_zsmul, map_mul, ← Units.smul_def] at hmap
    exact hmap
  have hgen : ∀ (t : (tensorProduct A₁ A₂).A) (r : ℤ), t ∈ (tensorProduct A₁ A₂).grading r →
      f12.toAlgebraHom t * i3.toAlgebraHom c.1 =
        ((-1 : ℤˣ) ^ (n * r)) • (i3.toAlgebraHom c.1 * f12.toAlgebraHom t) := by
    intro t r ht
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add, add_mul, mul_add, smul_add, hu, hv])
      (fun s u _ hu ↦ by rw [map_smul, smul_mul_assoc, mul_smul_comm, hu, smul_comm]) ht
    rintro _ ⟨p, q, a, b, ha, hb, hpq, rfl⟩
    have hf : f12.toAlgebraHom (a ᵍ⊗ₜ[R] b : A₁.grading ᵍ⊗[R] A₂.grading) =
        i1.toAlgebraHom a * i2.toAlgebraHom b := by
      dsimp only [f12]; rw [tensorLift_toAlgebraHom]
      exact tensorLiftAlgebraHom_tmul (dgTensorAssoc_h12 A₁ A₂ A₃) a b
    rw [hf, mul_assoc, h23 q ⟨b, hb⟩, mul_smul_comm, ← mul_assoc, h13 p ⟨a, ha⟩, smul_mul_assoc,
      smul_smul, ← zpow_add, ← mul_add, add_comm q p, hpq, mul_assoc]
  exact hgen x.1 m x.2

/-- Associator `(A₁ ⊗ A₂) ⊗ A₃ ⟶ A₁ ⊗ (A₂ ⊗ A₃)` of DG algebras. -/
def dgTensorAssoc (A₁ A₂ A₃ : DifferentialGradedAlgebra.{0, 0} R) :
    (tensorProduct (tensorProduct A₁ A₂) A₃).Hom (tensorProduct A₁ (tensorProduct A₂ A₃)) :=
  tensorLift (dgTensorAssoc_h12_3 A₁ A₂ A₃)

lemma dgTensorAssocInv_h23 (A₁ A₂ A₃ : DifferentialGradedAlgebra.{0, 0} R) :
    AnticommutesAlong A₂ A₃ (tensorProduct (tensorProduct A₁ A₂) A₃)
      ((tensorInclLeft (tensorProduct A₁ A₂) A₃).comp (tensorInclRight A₁ A₂))
      (tensorInclRight (tensorProduct A₁ A₂) A₃) := fun m n b c ↦
  anticommutesAlong_tensorIncl (tensorProduct A₁ A₂) A₃ m n
    ⟨(tensorInclRight A₁ A₂).toAlgebraHom b.1, (tensorInclRight A₁ A₂).map_grading m b.1 b.2⟩ c

lemma dgTensorAssocInv_h1_23 (A₁ A₂ A₃ : DifferentialGradedAlgebra.{0, 0} R) :
    AnticommutesAlong A₁ (tensorProduct A₂ A₃) (tensorProduct (tensorProduct A₁ A₂) A₃)
      ((tensorInclLeft (tensorProduct A₁ A₂) A₃).comp (tensorInclLeft A₁ A₂))
      (tensorLift (dgTensorAssocInv_h23 A₁ A₂ A₃)) := by
  let j1 := (tensorInclLeft (tensorProduct A₁ A₂) A₃).comp (tensorInclLeft A₁ A₂)
  let j2 := (tensorInclLeft (tensorProduct A₁ A₂) A₃).comp (tensorInclRight A₁ A₂)
  let j3 := tensorInclRight (tensorProduct A₁ A₂) A₃
  let g23 := tensorLift (dgTensorAssocInv_h23 A₁ A₂ A₃)
  intro m n a y
  have h12 : ∀ (q : ℤ) (b : A₂.grading q),
      j1.toAlgebraHom a.1 * j2.toAlgebraHom b.1 =
        ((-1 : ℤˣ) ^ (q * m)) • (j2.toAlgebraHom b.1 * j1.toAlgebraHom a.1) := fun q b ↦ by
    have h := anticommutesAlong_tensorIncl A₁ A₂ m q a b
    have hmap := congrArg (tensorInclLeft (tensorProduct A₁ A₂) A₃).toAlgebraHom h
    rw [map_mul, Units.smul_def, map_zsmul, map_mul, ← Units.smul_def] at hmap
    exact hmap
  have h13 : ∀ (r : ℤ) (c : A₃.grading r),
      j1.toAlgebraHom a.1 * j3.toAlgebraHom c.1 =
        ((-1 : ℤˣ) ^ (r * m)) • (j3.toAlgebraHom c.1 * j1.toAlgebraHom a.1) := fun r c ↦
    anticommutesAlong_tensorIncl (tensorProduct A₁ A₂) A₃ m r
      ⟨(tensorInclLeft A₁ A₂).toAlgebraHom a.1, (tensorInclLeft A₁ A₂).map_grading m a.1 a.2⟩ c
  have hgen : ∀ (t : (tensorProduct A₂ A₃).A) (s : ℤ), t ∈ (tensorProduct A₂ A₃).grading s →
      j1.toAlgebraHom a.1 * g23.toAlgebraHom t =
        ((-1 : ℤˣ) ^ (s * m)) • (g23.toAlgebraHom t * j1.toAlgebraHom a.1) := by
    intro t s ht
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add, mul_add, add_mul, smul_add, hu, hv])
      (fun c u _ hu ↦ by rw [map_smul, mul_smul_comm, smul_mul_assoc, hu, smul_comm]) ht
    rintro _ ⟨q, r, b, c, hb, hc, hqr, rfl⟩
    have hg : g23.toAlgebraHom (b ᵍ⊗ₜ[R] c : A₂.grading ᵍ⊗[R] A₃.grading) =
        j2.toAlgebraHom b * j3.toAlgebraHom c := by
      dsimp only [g23]; rw [tensorLift_toAlgebraHom]
      exact tensorLiftAlgebraHom_tmul (dgTensorAssocInv_h23 A₁ A₂ A₃) b c
    rw [hg, ← mul_assoc, h12 q ⟨b, hb⟩, smul_mul_assoc, mul_assoc, h13 r ⟨c, hc⟩, mul_smul_comm,
      smul_smul, ← zpow_add, ← add_mul, hqr, mul_assoc]
  exact hgen y.1 n y.2

/-- Inverse associator `A₁ ⊗ (A₂ ⊗ A₃) ⟶ (A₁ ⊗ A₂) ⊗ A₃` of DG algebras. -/
def dgTensorAssocInv (A₁ A₂ A₃ : DifferentialGradedAlgebra.{0, 0} R) :
    (tensorProduct A₁ (tensorProduct A₂ A₃)).Hom (tensorProduct (tensorProduct A₁ A₂) A₃) :=
  tensorLift (dgTensorAssocInv_h1_23 A₁ A₂ A₃)

lemma dgTensorAssoc_tmul (A₁ A₂ A₃ : DifferentialGradedAlgebra.{0, 0} R)
    (a : A₁.A) (b : A₂.A) (c : A₃.A) :
    (dgTensorAssoc A₁ A₂ A₃).toAlgebraHom
      (GradedTensorProduct.of R (tensorProduct A₁ A₂).grading A₃.grading
        (GradedTensorProduct.of R A₁.grading A₂.grading (a ⊗ₜ[R] b) ⊗ₜ[R] c)) =
      GradedTensorProduct.of R A₁.grading (tensorProduct A₂ A₃).grading
        (a ⊗ₜ[R] GradedTensorProduct.of R A₂.grading A₃.grading (b ⊗ₜ[R] c)) := by
  unfold dgTensorAssoc
  rw [tensorLift_toAlgebraHom]; erw [tensorLiftAlgebraHom_tmul]
  rw [tensorLift_toAlgebraHom]; erw [tensorLiftAlgebraHom_tmul]
  simp only [DifferentialGradedAlgebra.Hom.comp_toAlgebraHom, AlgHom.comp_apply,
    tensorInclLeft_toAlgebraHom, tensorInclRight_toAlgebraHom]
  change (GradedTensorProduct.includeLeft A₁.grading (tensorProduct A₂ A₃).grading a *
      GradedTensorProduct.includeRight A₁.grading (tensorProduct A₂ A₃).grading
        (GradedTensorProduct.includeLeft A₂.grading A₃.grading b)) *
      GradedTensorProduct.includeRight A₁.grading (tensorProduct A₂ A₃).grading
        (GradedTensorProduct.includeRight A₂.grading A₃.grading c) = _
  rw [mul_assoc, ← map_mul]
  have hbc : GradedTensorProduct.includeLeft A₂.grading A₃.grading b *
      GradedTensorProduct.includeRight A₂.grading A₃.grading c =
      GradedTensorProduct.of R A₂.grading A₃.grading (b ⊗ₜ[R] c) := by
    rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
    exact (GradedTensorProduct.tmul_zero_coe_mul_coe_tmul A₂.grading A₃.grading b
      ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ c).trans
      (by rw [mul_one, one_mul])
  rw [hbc, GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
  exact (GradedTensorProduct.tmul_zero_coe_mul_coe_tmul A₁.grading (tensorProduct A₂ A₃).grading a
    ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ _).trans
    (by rw [mul_one, one_mul])

lemma dgTensorAssocInv_tmul (A₁ A₂ A₃ : DifferentialGradedAlgebra.{0, 0} R)
    (a : A₁.A) (b : A₂.A) (c : A₃.A) :
    (dgTensorAssocInv A₁ A₂ A₃).toAlgebraHom
      (GradedTensorProduct.of R A₁.grading (tensorProduct A₂ A₃).grading
        (a ⊗ₜ[R] GradedTensorProduct.of R A₂.grading A₃.grading (b ⊗ₜ[R] c))) =
      GradedTensorProduct.of R (tensorProduct A₁ A₂).grading A₃.grading
        (GradedTensorProduct.of R A₁.grading A₂.grading (a ⊗ₜ[R] b) ⊗ₜ[R] c) := by
  unfold dgTensorAssocInv
  rw [tensorLift_toAlgebraHom]; erw [tensorLiftAlgebraHom_tmul]
  rw [tensorLift_toAlgebraHom]; erw [tensorLiftAlgebraHom_tmul]
  simp only [DifferentialGradedAlgebra.Hom.comp_toAlgebraHom, AlgHom.comp_apply,
    tensorInclLeft_toAlgebraHom, tensorInclRight_toAlgebraHom]
  change GradedTensorProduct.includeLeft (tensorProduct A₁ A₂).grading A₃.grading
        (GradedTensorProduct.includeLeft A₁.grading A₂.grading a) *
      (GradedTensorProduct.includeLeft (tensorProduct A₁ A₂).grading A₃.grading
          (GradedTensorProduct.includeRight A₁.grading A₂.grading b) *
        GradedTensorProduct.includeRight (tensorProduct A₁ A₂).grading A₃.grading c) = _
  rw [← mul_assoc, ← map_mul]
  have hab : GradedTensorProduct.includeLeft A₁.grading A₂.grading a *
      GradedTensorProduct.includeRight A₁.grading A₂.grading b =
      GradedTensorProduct.of R A₁.grading A₂.grading (a ⊗ₜ[R] b) := by
    rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
    exact (GradedTensorProduct.tmul_zero_coe_mul_coe_tmul A₁.grading A₂.grading a
      ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ b).trans
      (by rw [mul_one, one_mul])
  rw [hab, GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
  exact (GradedTensorProduct.tmul_zero_coe_mul_coe_tmul (tensorProduct A₁ A₂).grading A₃.grading _
    ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ c).trans
    (by rw [mul_one, one_mul])

lemma dgTensorAssoc_comp_inv (A₁ A₂ A₃ : DifferentialGradedAlgebra.{0, 0} R) :
    (dgTensorAssoc A₁ A₂ A₃).comp (dgTensorAssocInv A₁ A₂ A₃) =
      (tensorProduct A₁ (tensorProduct A₂ A₃)).idHom := by
  apply dgaHom_ext; intro x
  change (dgTensorAssoc A₁ A₂ A₃).toAlgebraHom ((dgTensorAssocInv A₁ A₂ A₃).toAlgebraHom x) = x
  induction x using dgaTensor_induction A₁ (tensorProduct A₂ A₃) with
  | hzero => simp only [map_zero]
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | htmul m n a y =>
    rcases y with ⟨y, hy⟩; dsimp only; clear hy
    induction y using dgaTensor_induction A₂ A₃ with
    | hzero =>
      change (dgTensorAssoc A₁ A₂ A₃).toAlgebraHom ((dgTensorAssocInv A₁ A₂ A₃).toAlgebraHom
        (GradedTensorProduct.of R A₁.grading (tensorProduct A₂ A₃).grading (a.1 ⊗ₜ[R] 0))) =
        GradedTensorProduct.of R A₁.grading (tensorProduct A₂ A₃).grading (a.1 ⊗ₜ[R] 0)
      simp only [TensorProduct.tmul_zero, map_zero]
    | hadd u v hu hv =>
      change (dgTensorAssoc A₁ A₂ A₃).toAlgebraHom ((dgTensorAssocInv A₁ A₂ A₃).toAlgebraHom
        (GradedTensorProduct.of R A₁.grading (tensorProduct A₂ A₃).grading (a.1 ⊗ₜ[R] (u + v)))) =
        GradedTensorProduct.of R A₁.grading (tensorProduct A₂ A₃).grading (a.1 ⊗ₜ[R] (u + v))
      simp only [TensorProduct.tmul_add, map_add]
      exact congrArg₂ (· + ·) hu hv
    | htmul p q b c => rw [dgTensorAssocInv_tmul, dgTensorAssoc_tmul]

lemma dgTensorAssocInv_comp (A₁ A₂ A₃ : DifferentialGradedAlgebra.{0, 0} R) :
    (dgTensorAssocInv A₁ A₂ A₃).comp (dgTensorAssoc A₁ A₂ A₃) =
      (tensorProduct (tensorProduct A₁ A₂) A₃).idHom := by
  apply dgaHom_ext; intro x
  change (dgTensorAssocInv A₁ A₂ A₃).toAlgebraHom ((dgTensorAssoc A₁ A₂ A₃).toAlgebraHom x) = x
  induction x using dgaTensor_induction (tensorProduct A₁ A₂) A₃ with
  | hzero => simp only [map_zero]
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | htmul m n y c =>
    rcases y with ⟨y, hy⟩; dsimp only; clear hy
    induction y using dgaTensor_induction A₁ A₂ with
    | hzero =>
      change (dgTensorAssocInv A₁ A₂ A₃).toAlgebraHom ((dgTensorAssoc A₁ A₂ A₃).toAlgebraHom
        (GradedTensorProduct.of R (tensorProduct A₁ A₂).grading A₃.grading (0 ⊗ₜ[R] c.1))) =
        GradedTensorProduct.of R (tensorProduct A₁ A₂).grading A₃.grading (0 ⊗ₜ[R] c.1)
      simp only [TensorProduct.zero_tmul, map_zero]
    | hadd u v hu hv =>
      change (dgTensorAssocInv A₁ A₂ A₃).toAlgebraHom ((dgTensorAssoc A₁ A₂ A₃).toAlgebraHom
        (GradedTensorProduct.of R (tensorProduct A₁ A₂).grading A₃.grading ((u + v) ⊗ₜ[R] c.1))) =
        GradedTensorProduct.of R (tensorProduct A₁ A₂).grading A₃.grading ((u + v) ⊗ₜ[R] c.1)
      simp only [TensorProduct.add_tmul, map_add]
      exact congrArg₂ (· + ·) hu hv
    | htmul p q a b => rw [dgTensorAssoc_tmul, dgTensorAssocInv_tmul]

/-- Functoriality of `oppAlgebra` on DG algebra homomorphisms. -/
def oppMap {A B : DifferentialGradedAlgebra.{0, 0} R} (f : A.Hom B) :
    (oppAlgebra A).Hom (oppAlgebra B) :=
  let toLin : (oppAlgebra A).A →ₗ[R] (oppAlgebra B).A :=
    (opposite R B).equiv.symm.toLinearMap.comp
      (f.toAlgebraHom.toLinearMap.comp (opposite R A).equiv.toLinearMap)
  have hlin : ∀ x, toLin x = (opposite R B).equiv.symm (f.toAlgebraHom ((opposite R A).equiv x)) :=
    fun _ ↦ rfl
  let toAlg : (oppAlgebra A).A →ₐ[R] (oppAlgebra B).A :=
    AlgHom.ofLinearMap toLin
      (by
        rw [hlin, (opposite R A).map_one, map_one, (opposite R B).equiv.symm_apply_eq,
          (opposite R B).map_one])
      (fun x y ↦ by
        apply (opposite R B).equiv.injective
        rw [hlin (x * y), hlin x, hlin y, LinearEquiv.apply_symm_apply]
        induction x using DirectSum.Decomposition.inductionOn (oppAlgebra A).grading with
        | zero => simp only [zero_mul, map_zero]
        | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
        | @homogeneous m x =>
          induction y using DirectSum.Decomposition.inductionOn (oppAlgebra A).grading with
          | zero => simp only [mul_zero, map_zero]
          | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
          | @homogeneous n y =>
            have hxB : (opposite R B).equiv.symm (f.toAlgebraHom ((opposite R A).equiv x.1)) ∈
                (oppAlgebra B).grading m := by
              rw [(opposite R B).mem_grading_iff, LinearEquiv.apply_symm_apply]
              exact f.map_grading m _ (((opposite R A).mem_grading_iff m x.1).1 x.2)
            have hyB : (opposite R B).equiv.symm (f.toAlgebraHom ((opposite R A).equiv y.1)) ∈
                (oppAlgebra B).grading n := by
              rw [(opposite R B).mem_grading_iff, LinearEquiv.apply_symm_apply]
              exact f.map_grading n _ (((opposite R A).mem_grading_iff n y.1).1 y.2)
            rw [(opposite R A).map_mul_of_mem m n x.1 y.1 x.2 y.2,
              (opposite R B).map_mul_of_mem m n _ _ hxB hyB,
              LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
              Units.smul_def, Units.smul_def, map_zsmul, map_mul])
  { toAlgebraHom := toAlg
    map_grading := fun n x hx ↦ by
      rw [(opposite R B).mem_grading_iff]
      change (opposite R B).equiv (toLin x) ∈ B.grading n
      rw [hlin, LinearEquiv.apply_symm_apply]
      exact f.map_grading n _ (((opposite R A).mem_grading_iff n x).1 hx)
    map_d := fun x ↦ by
      apply (opposite R B).equiv.injective
      change (opposite R B).equiv (toLin ((oppAlgebra A).d x)) =
        (opposite R B).equiv ((oppAlgebra B).d (toLin x))
      rw [hlin, hlin, (opposite R A).map_d, (opposite R B).map_d,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, f.map_d] }

lemma oppMap_apply {A B : DifferentialGradedAlgebra.{0, 0} R} (f : A.Hom B)
    (x : (oppAlgebra A).A) :
    (oppMap f).toAlgebraHom x = (opposite R B).equiv.symm (f.toAlgebraHom ((opposite R A).equiv x)) :=
  rfl

lemma oppTensorHom_anticommutes (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    AnticommutesAlong (oppAlgebra A₁) (oppAlgebra A₂) (oppAlgebra (tensorProduct A₁ A₂))
      (oppMap (tensorInclLeft A₁ A₂)) (oppMap (tensorInclRight A₁ A₂)) := by
  let i₁ := oppMap (tensorInclLeft A₁ A₂)
  let i₂ := oppMap (tensorInclRight A₁ A₂)
  intro m n a b
  apply (opposite R (tensorProduct A₁ A₂)).equiv.injective
  have hi₁ : i₁.toAlgebraHom a.1 ∈ (oppAlgebra (tensorProduct A₁ A₂)).grading m :=
    i₁.map_grading m a.1 a.2
  have hi₂ : i₂.toAlgebraHom b.1 ∈ (oppAlgebra (tensorProduct A₁ A₂)).grading n :=
    i₂.map_grading n b.1 b.2
  rw [Units.smul_def, map_zsmul,
    (opposite R (tensorProduct A₁ A₂)).map_mul_of_mem m n _ _ hi₁ hi₂,
    (opposite R (tensorProduct A₁ A₂)).map_mul_of_mem n m _ _ hi₂ hi₁]
  simp only [i₁, i₂, oppMap_apply, LinearEquiv.apply_symm_apply]
  have ha : (opposite R A₁).equiv a.1 ∈ A₁.grading m := ((opposite R A₁).mem_grading_iff m a.1).1 a.2
  have hb : (opposite R A₂).equiv b.1 ∈ A₂.grading n := ((opposite R A₂).mem_grading_iff n b.1).1 b.2
  have hcomm := anticommutesAlong_tensorIncl A₁ A₂ m n ⟨_, ha⟩ ⟨_, hb⟩
  rw [hcomm, Units.smul_def, Units.smul_def, Units.smul_def, smul_smul, smul_smul, mul_comm m n]
  have hsq : ((n * m).negOnePow : ℤ) * ((n * m).negOnePow : ℤ) = 1 := by
    rw [← Units.val_mul, ← Int.negOnePow_add, show n * m + n * m = 2 * (n * m) by ring,
      Int.negOnePow_even _ ⟨n * m, by ring⟩, Units.val_one]
  have hsq' : (((-1 : ℤˣ) ^ (n * m) : ℤˣ) : ℤ) = ((n * m).negOnePow : ℤ) := rfl
  rw [hsq', mul_comm ((n * m).negOnePow : ℤ), mul_assoc, hsq, mul_one]

/-- Canonical DG algebra homomorphism `oppAlgebra A₁ ⊗ oppAlgebra A₂ ⟶ oppAlgebra (A₁ ⊗ A₂)`. -/
def oppTensorHom (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    (tensorProduct (oppAlgebra A₁) (oppAlgebra A₂)).Hom (oppAlgebra (tensorProduct A₁ A₂)) :=
  tensorLift (oppTensorHom_anticommutes A₁ A₂)

lemma oppTensorHom_tmul (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R)
    (a₁ : (oppAlgebra A₁).A) (a₂ : (oppAlgebra A₂).A) :
    (oppTensorHom A₁ A₂).toAlgebraHom
        (GradedTensorProduct.of R (oppAlgebra A₁).grading (oppAlgebra A₂).grading (a₁ ⊗ₜ[R] a₂)) =
      (opposite R (tensorProduct A₁ A₂)).equiv.symm
        (GradedTensorProduct.of R A₁.grading A₂.grading
          ((opposite R A₁).equiv a₁ ⊗ₜ[R] (opposite R A₂).equiv a₂)) := by
  unfold oppTensorHom
  rw [tensorLift_toAlgebraHom]; erw [tensorLiftAlgebraHom_tmul]
  apply (opposite R (tensorProduct A₁ A₂)).equiv.injective
  rw [LinearEquiv.apply_symm_apply]
  induction a₁ using DirectSum.Decomposition.inductionOn (oppAlgebra A₁).grading with
  | zero => simp only [map_zero, zero_mul, TensorProduct.zero_tmul]
  | add x y hx hy => simp only [map_add, add_mul, TensorProduct.add_tmul, hx, hy]
  | @homogeneous m a₁ =>
    induction a₂ using DirectSum.Decomposition.inductionOn (oppAlgebra A₂).grading with
    | zero => simp only [map_zero, mul_zero, TensorProduct.tmul_zero]
    | add x y hx hy => simp only [map_add, mul_add, TensorProduct.tmul_add, hx, hy]
    | @homogeneous n a₂ =>
      have hi₁ : (oppMap (tensorInclLeft A₁ A₂)).toAlgebraHom a₁.1 ∈
          (oppAlgebra (tensorProduct A₁ A₂)).grading m :=
        (oppMap (tensorInclLeft A₁ A₂)).map_grading m a₁.1 a₁.2
      have hi₂ : (oppMap (tensorInclRight A₁ A₂)).toAlgebraHom a₂.1 ∈
          (oppAlgebra (tensorProduct A₁ A₂)).grading n :=
        (oppMap (tensorInclRight A₁ A₂)).map_grading n a₂.1 a₂.2
      rw [(opposite R (tensorProduct A₁ A₂)).map_mul_of_mem m n _ _ hi₁ hi₂]
      simp only [oppMap_apply, LinearEquiv.apply_symm_apply]
      have ha₁ : (opposite R A₁).equiv a₁.1 ∈ A₁.grading m :=
        ((opposite R A₁).mem_grading_iff m a₁.1).1 a₁.2
      have ha₂ : (opposite R A₂).equiv a₂.1 ∈ A₂.grading n :=
        ((opposite R A₂).mem_grading_iff n a₂.1).1 a₂.2
      have hcomm := anticommutesAlong_tensorIncl A₁ A₂ m n ⟨_, ha₁⟩ ⟨_, ha₂⟩
      have hmul : (tensorInclLeft A₁ A₂).toAlgebraHom ((opposite R A₁).equiv a₁.1) *
          (tensorInclRight A₁ A₂).toAlgebraHom ((opposite R A₂).equiv a₂.1) =
          GradedTensorProduct.of R A₁.grading A₂.grading
            ((opposite R A₁).equiv a₁.1 ⊗ₜ[R] (opposite R A₂).equiv a₂.1) := by
        change GradedTensorProduct.includeLeft A₁.grading A₂.grading ((opposite R A₁).equiv a₁.1) *
            GradedTensorProduct.includeRight A₁.grading A₂.grading ((opposite R A₂).equiv a₂.1) = _
        rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
        exact (GradedTensorProduct.tmul_zero_coe_mul_coe_tmul A₁.grading A₂.grading _
          ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ _).trans
          (by rw [mul_one, one_mul])
      rw [← hmul, hcomm, Units.smul_def, Units.smul_def, mul_comm m n]
      rfl

/-- Inverse DG algebra homomorphism `oppAlgebra (A₁ ⊗ A₂) ⟶ oppAlgebra A₁ ⊗ oppAlgebra A₂`. -/
def oppTensorInv (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    (oppAlgebra (tensorProduct A₁ A₂)).Hom (tensorProduct (oppAlgebra A₁) (oppAlgebra A₂)) :=
  let toLin : (oppAlgebra (tensorProduct A₁ A₂)).A →ₗ[R]
      (tensorProduct (oppAlgebra A₁) (oppAlgebra A₂)).A :=
    (GradedTensorProduct.of R (oppAlgebra A₁).grading (oppAlgebra A₂).grading).toLinearMap.comp
      ((TensorProduct.map (opposite R A₁).equiv.symm.toLinearMap (opposite R A₂).equiv.symm.toLinearMap).comp
        ((GradedTensorProduct.of R A₁.grading A₂.grading).symm.toLinearMap.comp
          (opposite R (tensorProduct A₁ A₂)).equiv.toLinearMap))
  have htmul : ∀ (a₁ : A₁.A) (a₂ : A₂.A),
      toLin ((opposite R (tensorProduct A₁ A₂)).equiv.symm
        (GradedTensorProduct.of R A₁.grading A₂.grading (a₁ ⊗ₜ[R] a₂))) =
        GradedTensorProduct.of R (oppAlgebra A₁).grading (oppAlgebra A₂).grading
          ((opposite R A₁).equiv.symm a₁ ⊗ₜ[R] (opposite R A₂).equiv.symm a₂) := fun a₁ a₂ ↦ by
    change GradedTensorProduct.of R (oppAlgebra A₁).grading (oppAlgebra A₂).grading
      (TensorProduct.map _ _ ((GradedTensorProduct.of R A₁.grading A₂.grading).symm
        ((opposite R (tensorProduct A₁ A₂)).equiv
          ((opposite R (tensorProduct A₁ A₂)).equiv.symm
            (GradedTensorProduct.of R A₁.grading A₂.grading (a₁ ⊗ₜ[R] a₂)))))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
    rfl
  have hcomp_l : ∀ x, toLin ((oppTensorHom A₁ A₂).toAlgebraHom x) = x := fun x ↦ by
    induction x using dgaTensor_induction (oppAlgebra A₁) (oppAlgebra A₂) with
    | hzero => simp only [map_zero]
    | hadd u v hu hv => simp only [map_add, hu, hv]
    | htmul m n a₁ a₂ =>
      rw [oppTensorHom_tmul, htmul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have hcomp_r : ∀ y, (oppTensorHom A₁ A₂).toAlgebraHom (toLin y) = y := fun y ↦ by
    obtain ⟨t, rfl⟩ := (opposite R (tensorProduct A₁ A₂)).equiv.symm.surjective y
    induction t using dgaTensor_induction A₁ A₂ with
    | hzero => simp only [map_zero]
    | hadd u v hu hv => simp only [map_add, hu, hv]
    | htmul m n a₁ a₂ =>
      rw [htmul, oppTensorHom_tmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  { toAlgebraHom :=
      AlgHom.ofLinearMap toLin
        (by
          have h1 : (oppTensorHom A₁ A₂).toAlgebraHom 1 = 1 := map_one _
          rw [← h1, hcomp_l])
        (fun x y ↦ by
          have hxy := hcomp_l (toLin x * toLin y)
          rw [map_mul, hcomp_r x, hcomp_r y] at hxy
          exact hxy)
    map_grading := fun n y hy ↦ by
      obtain ⟨t, rfl⟩ := (opposite R (tensorProduct A₁ A₂)).equiv.symm.surjective y
      have ht : t ∈ (tensorProduct A₁ A₂).grading n := by
        have h := ((opposite R (tensorProduct A₁ A₂)).mem_grading_iff n _).1 hy
        rwa [LinearEquiv.apply_symm_apply] at h
      refine Submodule.span_induction
        (p := fun w _ ↦ toLin ((opposite R (tensorProduct A₁ A₂)).equiv.symm w) ∈
          (tensorProduct (oppAlgebra A₁) (oppAlgebra A₂)).grading n)
        ?_ (by simp only [map_zero]; exact zero_mem _)
        (fun u v _ _ hu hv ↦ by simp only [map_add]; exact Submodule.add_mem _ hu hv)
        (fun r u _ hu ↦ by simp only [map_smul]; exact Submodule.smul_mem _ r hu) ht
      rintro _ ⟨p, q, a₁, a₂, ha₁, ha₂, hpq, rfl⟩
      rw [htmul]
      have ha₁' : (opposite R A₁).equiv.symm a₁ ∈ (oppAlgebra A₁).grading p := by
        rw [(opposite R A₁).mem_grading_iff, LinearEquiv.apply_symm_apply]; exact ha₁
      have ha₂' : (opposite R A₂).equiv.symm a₂ ∈ (oppAlgebra A₂).grading q := by
        rw [(opposite R A₂).mem_grading_iff, LinearEquiv.apply_symm_apply]; exact ha₂
      rw [← hpq]
      exact tmul_mem_grading (oppAlgebra A₁) (oppAlgebra A₂) p q _ _ ha₁' ha₂'
    map_d := fun y ↦ by
      have hd := (oppTensorHom A₁ A₂).map_d (toLin y)
      rw [hcomp_r y] at hd
      have h := congrArg toLin hd
      rw [hcomp_l] at h
      exact h.symm }

lemma oppTensorInv_tmul (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) (a₁ : A₁.A) (a₂ : A₂.A) :
    (oppTensorInv A₁ A₂).toAlgebraHom
        ((opposite R (tensorProduct A₁ A₂)).equiv.symm
          (GradedTensorProduct.of R A₁.grading A₂.grading (a₁ ⊗ₜ[R] a₂))) =
      GradedTensorProduct.of R (oppAlgebra A₁).grading (oppAlgebra A₂).grading
        ((opposite R A₁).equiv.symm a₁ ⊗ₜ[R] (opposite R A₂).equiv.symm a₂) := by
  change GradedTensorProduct.of R (oppAlgebra A₁).grading (oppAlgebra A₂).grading
    (TensorProduct.map _ _ ((GradedTensorProduct.of R A₁.grading A₂.grading).symm
      ((opposite R (tensorProduct A₁ A₂)).equiv
        ((opposite R (tensorProduct A₁ A₂)).equiv.symm
          (GradedTensorProduct.of R A₁.grading A₂.grading (a₁ ⊗ₜ[R] a₂)))))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
  rfl

lemma oppTensorInv_comp_hom (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    (oppTensorInv A₁ A₂).comp (oppTensorHom A₁ A₂) =
      (tensorProduct (oppAlgebra A₁) (oppAlgebra A₂)).idHom := by
  apply dgaHom_ext; intro x
  change (oppTensorInv A₁ A₂).toAlgebraHom ((oppTensorHom A₁ A₂).toAlgebraHom x) = x
  induction x using dgaTensor_induction (oppAlgebra A₁) (oppAlgebra A₂) with
  | hzero => simp only [map_zero]
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | htmul m n a₁ a₂ =>
    rw [oppTensorHom_tmul, oppTensorInv_tmul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

lemma oppTensorHom_comp_inv (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    (oppTensorHom A₁ A₂).comp (oppTensorInv A₁ A₂) =
      (oppAlgebra (tensorProduct A₁ A₂)).idHom := by
  apply dgaHom_ext; intro y
  change (oppTensorHom A₁ A₂).toAlgebraHom ((oppTensorInv A₁ A₂).toAlgebraHom y) = y
  obtain ⟨t, rfl⟩ := (opposite R (tensorProduct A₁ A₂)).equiv.symm.surjective y
  induction t using dgaTensor_induction A₁ A₂ with
  | hzero => simp only [map_zero]
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | htmul m n a₁ a₂ =>
    rw [oppTensorInv_tmul, oppTensorHom_tmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Middle-four swap `(X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ⟶ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂)`. -/
def tensorMiddleFour (X₁ X₂ Y₁ Y₂ : DifferentialGradedAlgebra.{0, 0} R) :
    (tensorProduct (tensorProduct X₁ X₂) (tensorProduct Y₁ Y₂)).Hom
      (tensorProduct (tensorProduct X₁ Y₁) (tensorProduct X₂ Y₂)) :=
  (dgTensorAssocInv X₁ Y₁ (tensorProduct X₂ Y₂)).comp
    ((tensorHomPair X₁.idHom
      ((dgTensorAssoc Y₁ X₂ Y₂).comp
        ((tensorHomPair (tensorSwap X₂ Y₁) Y₂.idHom).comp
          (dgTensorAssocInv X₂ Y₁ Y₂)))).comp
      (dgTensorAssoc X₁ X₂ (tensorProduct Y₁ Y₂)))

lemma tensorMiddleFour_tmul (X₁ X₂ Y₁ Y₂ : DifferentialGradedAlgebra.{0, 0} R)
    (x₁ : X₁.A) {p₂ : ℤ} (x₂ : X₂.grading p₂) {q₁ : ℤ} (y₁ : Y₁.grading q₁) (y₂ : Y₂.A) :
    (tensorMiddleFour X₁ X₂ Y₁ Y₂).toAlgebraHom
      (GradedTensorProduct.of R (tensorProduct X₁ X₂).grading (tensorProduct Y₁ Y₂).grading
        (GradedTensorProduct.of R X₁.grading X₂.grading (x₁ ⊗ₜ[R] x₂.1) ⊗ₜ[R]
          GradedTensorProduct.of R Y₁.grading Y₂.grading (y₁.1 ⊗ₜ[R] y₂))) =
      ((p₂ * q₁).negOnePow : ℤ) •
        GradedTensorProduct.of R (tensorProduct X₁ Y₁).grading (tensorProduct X₂ Y₂).grading
          (GradedTensorProduct.of R X₁.grading Y₁.grading (x₁ ⊗ₜ[R] y₁.1) ⊗ₜ[R]
            GradedTensorProduct.of R X₂.grading Y₂.grading (x₂.1 ⊗ₜ[R] y₂)) := by
  unfold tensorMiddleFour
  simp only [DifferentialGradedAlgebra.Hom.comp_toAlgebraHom, AlgHom.comp_apply]
  rw [dgTensorAssoc_tmul, tensorHomPair_tmul]
  simp only [DifferentialGradedAlgebra.Hom.comp_toAlgebraHom, AlgHom.comp_apply,
    DifferentialGradedAlgebra.idHom_toAlgebraHom, AlgHom.id_apply]
  rw [dgTensorAssocInv_tmul, tensorHomPair_tmul, tensorSwap_tmul_hom]
  simp only [DifferentialGradedAlgebra.idHom_toAlgebraHom, AlgHom.id_apply, GradedTensorProduct.tmul]
  rw [← Int.cast_smul_eq_zsmul R, ← TensorProduct.smul_tmul', map_smul, map_smul,
    TensorProduct.tmul_smul, map_smul, map_smul, Int.cast_smul_eq_zsmul,
    dgTensorAssoc_tmul, dgTensorAssocInv_tmul]

lemma tensorMiddleFour_comp_self (X₁ X₂ Y₁ Y₂ : DifferentialGradedAlgebra.{0, 0} R) :
    (tensorMiddleFour X₁ Y₁ X₂ Y₂).comp (tensorMiddleFour X₁ X₂ Y₁ Y₂) =
      (tensorProduct (tensorProduct X₁ X₂) (tensorProduct Y₁ Y₂)).idHom := by
  apply dgaHom_ext; intro t
  change (tensorMiddleFour X₁ Y₁ X₂ Y₂).toAlgebraHom
    ((tensorMiddleFour X₁ X₂ Y₁ Y₂).toAlgebraHom t) = t
  induction t using dgaTensor_induction (tensorProduct X₁ X₂) (tensorProduct Y₁ Y₂) with
  | hzero => simp only [map_zero]
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | htmul _ _ x y =>
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩; dsimp only; clear hx hy
    induction x using dgaTensor_induction X₁ X₂ with
    | hzero =>
      change (tensorMiddleFour X₁ Y₁ X₂ Y₂).toAlgebraHom ((tensorMiddleFour X₁ X₂ Y₁ Y₂).toAlgebraHom
        (GradedTensorProduct.of R (tensorProduct X₁ X₂).grading (tensorProduct Y₁ Y₂).grading (0 ⊗ₜ[R] y))) =
        GradedTensorProduct.of R (tensorProduct X₁ X₂).grading (tensorProduct Y₁ Y₂).grading (0 ⊗ₜ[R] y)
      simp only [TensorProduct.zero_tmul, map_zero]
    | hadd u v hu hv =>
      change (tensorMiddleFour X₁ Y₁ X₂ Y₂).toAlgebraHom ((tensorMiddleFour X₁ X₂ Y₁ Y₂).toAlgebraHom
        (GradedTensorProduct.of R (tensorProduct X₁ X₂).grading (tensorProduct Y₁ Y₂).grading ((u + v) ⊗ₜ[R] y))) =
        GradedTensorProduct.of R (tensorProduct X₁ X₂).grading (tensorProduct Y₁ Y₂).grading ((u + v) ⊗ₜ[R] y)
      simp only [TensorProduct.add_tmul, map_add]
      exact congrArg₂ (· + ·) hu hv
    | htmul p₁ p₂ x₁ x₂ =>
      induction y using dgaTensor_induction Y₁ Y₂ with
      | hzero =>
        change (tensorMiddleFour X₁ Y₁ X₂ Y₂).toAlgebraHom ((tensorMiddleFour X₁ X₂ Y₁ Y₂).toAlgebraHom
          (GradedTensorProduct.of R (tensorProduct X₁ X₂).grading (tensorProduct Y₁ Y₂).grading (_ ⊗ₜ[R] 0))) =
          GradedTensorProduct.of R (tensorProduct X₁ X₂).grading (tensorProduct Y₁ Y₂).grading (_ ⊗ₜ[R] 0)
        simp only [TensorProduct.tmul_zero, map_zero]
      | hadd u v hu hv =>
        change (tensorMiddleFour X₁ Y₁ X₂ Y₂).toAlgebraHom ((tensorMiddleFour X₁ X₂ Y₁ Y₂).toAlgebraHom
          (GradedTensorProduct.of R (tensorProduct X₁ X₂).grading (tensorProduct Y₁ Y₂).grading (_ ⊗ₜ[R] (u + v)))) =
          GradedTensorProduct.of R (tensorProduct X₁ X₂).grading (tensorProduct Y₁ Y₂).grading (_ ⊗ₜ[R] (u + v))
        simp only [TensorProduct.tmul_add, map_add]
        exact congrArg₂ (· + ·) hu hv
      | htmul q₁ q₂ y₁ y₂ =>
        rw [tensorMiddleFour_tmul X₁ X₂ Y₁ Y₂ x₁.1 x₂ y₁ y₂.1, map_zsmul,
          tensorMiddleFour_tmul X₁ Y₁ X₂ Y₂ x₁.1 y₁ x₂ y₂.1, smul_smul, mul_comm q₁ p₂]
        have hsq : ((p₂ * q₁).negOnePow : ℤ) * ((p₂ * q₁).negOnePow : ℤ) = 1 := by
          rw [← Units.val_mul, ← Int.negOnePow_add, show p₂ * q₁ + p₂ * q₁ = 2 * (p₂ * q₁) by ring,
            Int.negOnePow_even _ ⟨p₂ * q₁, by ring⟩, Units.val_one]
        rw [hsq, one_zsmul]

/-- Enveloping middle-four swap
`tensorAlgebra (A₁ ⊗ A₂) (B₁ ⊗ B₂) ⟶ tensorAlgebra A₁ B₁ ⊗ tensorAlgebra A₂ B₂`. -/
def envelopingTensorToProdHom (A₁ A₂ B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R) :
    (tensorAlgebra (tensorProduct A₁ A₂) (tensorProduct B₁ B₂)).Hom
      (tensorProduct (tensorAlgebra A₁ B₁) (tensorAlgebra A₂ B₂)) :=
  (tensorMiddleFour (oppAlgebra A₁) (oppAlgebra A₂) B₁ B₂).comp
    (tensorHomPair (oppTensorInv A₁ A₂) (tensorProduct B₁ B₂).idHom)

/-- Inverse enveloping swap
`tensorAlgebra A₁ B₁ ⊗ tensorAlgebra A₂ B₂ ⟶ tensorAlgebra (A₁ ⊗ A₂) (B₁ ⊗ B₂)`. -/
def envelopingTensorToProdInv (A₁ A₂ B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R) :
    (tensorProduct (tensorAlgebra A₁ B₁) (tensorAlgebra A₂ B₂)).Hom
      (tensorAlgebra (tensorProduct A₁ A₂) (tensorProduct B₁ B₂)) :=
  (tensorHomPair (oppTensorHom A₁ A₂) (tensorProduct B₁ B₂).idHom).comp
    (tensorMiddleFour (oppAlgebra A₁) B₁ (oppAlgebra A₂) B₂)

lemma envelopingTensorToProdInv_comp_hom (A₁ A₂ B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R) :
    (envelopingTensorToProdInv A₁ A₂ B₁ B₂).comp (envelopingTensorToProdHom A₁ A₂ B₁ B₂) =
      (tensorAlgebra (tensorProduct A₁ A₂) (tensorProduct B₁ B₂)).idHom := by
  have hmid : ∀ s, (tensorMiddleFour (oppAlgebra A₁) B₁ (oppAlgebra A₂) B₂).toAlgebraHom
      ((tensorMiddleFour (oppAlgebra A₁) (oppAlgebra A₂) B₁ B₂).toAlgebraHom s) = s := fun s ↦
    congrArg (fun φ : (tensorProduct (tensorProduct (oppAlgebra A₁) (oppAlgebra A₂))
        (tensorProduct B₁ B₂)).Hom _ ↦ φ.toAlgebraHom s)
      (tensorMiddleFour_comp_self (oppAlgebra A₁) (oppAlgebra A₂) B₁ B₂)
  apply dgaHom_ext; intro t
  unfold envelopingTensorToProdInv envelopingTensorToProdHom
  simp only [DifferentialGradedAlgebra.Hom.comp_toAlgebraHom, AlgHom.comp_apply,
    DifferentialGradedAlgebra.idHom_toAlgebraHom, AlgHom.id_apply]
  rw [hmid]
  have hcomp := tensorHomPair_comp_tensorHomPair (oppTensorInv A₁ A₂) (oppTensorHom A₁ A₂)
    (tensorProduct B₁ B₂).idHom (tensorProduct B₁ B₂).idHom
  have hpair : (tensorHomPair (oppTensorHom A₁ A₂) (tensorProduct B₁ B₂).idHom).toAlgebraHom
      ((tensorHomPair (oppTensorInv A₁ A₂) (tensorProduct B₁ B₂).idHom).toAlgebraHom t) =
      (tensorHomPair ((oppTensorHom A₁ A₂).comp (oppTensorInv A₁ A₂))
        ((tensorProduct B₁ B₂).idHom.comp (tensorProduct B₁ B₂).idHom)).toAlgebraHom t :=
    congrArg (fun φ ↦ φ t) hcomp
  rw [hpair, oppTensorHom_comp_inv]
  exact congrArg (fun φ : (tensorAlgebra (tensorProduct A₁ A₂) (tensorProduct B₁ B₂)).A →ₐ[R] _ ↦ φ t)
    (tensorHomPair_eq_id (u := (oppAlgebra (tensorProduct A₁ A₂)).idHom)
      (v := (tensorProduct B₁ B₂).idHom.comp (tensorProduct B₁ B₂).idHom) rfl rfl)

lemma envelopingTensorToProdHom_comp_inv (A₁ A₂ B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R) :
    (envelopingTensorToProdHom A₁ A₂ B₁ B₂).comp (envelopingTensorToProdInv A₁ A₂ B₁ B₂) =
      (tensorProduct (tensorAlgebra A₁ B₁) (tensorAlgebra A₂ B₂)).idHom := by
  apply dgaHom_ext; intro t
  unfold envelopingTensorToProdHom envelopingTensorToProdInv
  simp only [DifferentialGradedAlgebra.Hom.comp_toAlgebraHom, AlgHom.comp_apply,
    DifferentialGradedAlgebra.idHom_toAlgebraHom, AlgHom.id_apply]
  have hcomp := tensorHomPair_comp_tensorHomPair (oppTensorHom A₁ A₂) (oppTensorInv A₁ A₂)
    (tensorProduct B₁ B₂).idHom (tensorProduct B₁ B₂).idHom
  have hpair : ∀ s, (tensorHomPair (oppTensorInv A₁ A₂) (tensorProduct B₁ B₂).idHom).toAlgebraHom
      ((tensorHomPair (oppTensorHom A₁ A₂) (tensorProduct B₁ B₂).idHom).toAlgebraHom s) = s := fun s ↦ by
    have h1 : (tensorHomPair (oppTensorInv A₁ A₂) (tensorProduct B₁ B₂).idHom).toAlgebraHom
        ((tensorHomPair (oppTensorHom A₁ A₂) (tensorProduct B₁ B₂).idHom).toAlgebraHom s) =
        (tensorHomPair ((oppTensorInv A₁ A₂).comp (oppTensorHom A₁ A₂))
          ((tensorProduct B₁ B₂).idHom.comp (tensorProduct B₁ B₂).idHom)).toAlgebraHom s :=
      congrArg (fun φ ↦ φ s) hcomp
    rw [h1, oppTensorInv_comp_hom]
    exact congrArg (fun φ : (tensorProduct (tensorProduct (oppAlgebra A₁) (oppAlgebra A₂))
        (tensorProduct B₁ B₂)).A →ₐ[R] _ ↦ φ s)
      (tensorHomPair_eq_id (u := (tensorProduct (oppAlgebra A₁) (oppAlgebra A₂)).idHom)
        (v := (tensorProduct B₁ B₂).idHom.comp (tensorProduct B₁ B₂).idHom) rfl rfl)
  rw [hpair]
  exact congrArg (fun φ : (tensorProduct (tensorAlgebra A₁ B₁) (tensorAlgebra A₂ B₂)).Hom _ ↦
    φ.toAlgebraHom t) (tensorMiddleFour_comp_self (oppAlgebra A₁) B₁ (oppAlgebra A₂) B₂)

lemma envelopingTensorToProdHom_tmul (A₁ A₂ B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R)
    (a₁ : A₁.A) {p₂ : ℤ} (a₂ : A₂.grading p₂) {q₁ : ℤ} (b₁ : B₁.grading q₁) (b₂ : B₂.A) :
    (envelopingTensorToProdHom A₁ A₂ B₁ B₂).toAlgebraHom
      (GradedTensorProduct.of R (oppAlgebra (tensorProduct A₁ A₂)).grading (tensorProduct B₁ B₂).grading
        ((opposite R (tensorProduct A₁ A₂)).equiv.symm
          (GradedTensorProduct.of R A₁.grading A₂.grading (a₁ ⊗ₜ[R] a₂.1)) ⊗ₜ[R]
          GradedTensorProduct.of R B₁.grading B₂.grading (b₁.1 ⊗ₜ[R] b₂))) =
      ((p₂ * q₁).negOnePow : ℤ) •
        GradedTensorProduct.of R (tensorAlgebra A₁ B₁).grading (tensorAlgebra A₂ B₂).grading
          (GradedTensorProduct.of R (oppAlgebra A₁).grading B₁.grading
            ((opposite R A₁).equiv.symm a₁ ⊗ₜ[R] b₁.1) ⊗ₜ[R]
           GradedTensorProduct.of R (oppAlgebra A₂).grading B₂.grading
            ((opposite R A₂).equiv.symm a₂.1 ⊗ₜ[R] b₂)) := by
  unfold envelopingTensorToProdHom
  simp only [DifferentialGradedAlgebra.Hom.comp_toAlgebraHom, AlgHom.comp_apply]
  rw [tensorHomPair_tmul, oppTensorInv_tmul]
  have ha₂' : (opposite R A₂).equiv.symm a₂.1 ∈ (oppAlgebra A₂).grading p₂ := by
    rw [(opposite R A₂).mem_grading_iff, LinearEquiv.apply_symm_apply]; exact a₂.2
  exact tensorMiddleFour_tmul (oppAlgebra A₁) (oppAlgebra A₂) B₁ B₂
    ((opposite R A₁).equiv.symm a₁) ⟨_, ha₂'⟩ b₁ b₂

end DGATensorStruct

/-! ## Section 2: Exterior Tensor Product `dgExtModule` over `CommRing R` -/

section DGExtModule

variable {R : Type 0} [CommRing R]

/-- Multiplication by `(-1)^{r · deg(m)}` on a DG module `M`. -/
def koszulPower {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (r : ℤ) : M.M →ₗ[R] M.M :=
  (DirectSum.toModule R ℤ M.M fun q ↦
      ((r * q).negOnePow : ℤ) • (M.grading q).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv M.grading).toLinearMap

lemma koszulPower_apply_coe {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (r q : ℤ) (m : M.grading q) :
    koszulPower M r (m : M.M) = ((r * q).negOnePow : ℤ) • (m : M.M) := by
  simp [koszulPower, DirectSum.toModule_lof]

lemma koszulPower_one_apply_coe {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (p : ℤ) (m : M.grading p) :
    koszulPower M 1 (m : M.M) = (p.negOnePow : ℤ) • (m : M.M) := by
  simpa using koszulPower_apply_coe M 1 p m

/-- Total degree-`n` grading submodule of `M₁.M ⊗[R] M₂.M`. -/
def dgExtGrading {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (n : ℤ) : Submodule R (M₁.M ⊗[R] M₂.M) :=
  Submodule.span R {x | ∃ (p q : ℤ) (m₁ : M₁.M) (m₂ : M₂.M),
    m₁ ∈ M₁.grading p ∧ m₂ ∈ M₂.grading q ∧ p + q = n ∧ x = m₁ ⊗ₜ[R] m₂}

lemma dgExtTmul_mem {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    {p q : ℤ} {m₁ : M₁.M} {m₂ : M₂.M} (hm₁ : m₁ ∈ M₁.grading p) (hm₂ : m₂ ∈ M₂.grading q) :
    m₁ ⊗ₜ[R] m₂ ∈ dgExtGrading M₁ M₂ (p + q) :=
  Submodule.subset_span ⟨p, q, m₁, m₂, hm₁, hm₂, rfl, rfl⟩

/-- Signed tensor differential `d₁ ⊗ 1 + (-1)^deg ⊗ d₂` on `M₁.M ⊗[R] M₂.M`. -/
def dgExtDifferential {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    (M₁.M ⊗[R] M₂.M) →ₗ[R] (M₁.M ⊗[R] M₂.M) :=
  TensorProduct.map M₁.d LinearMap.id + TensorProduct.map (koszulPower M₁ 1) M₂.d

lemma dgExtDifferential_tmul {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (p : ℤ) (m₁ : M₁.grading p) (m₂ : M₂.M) :
    dgExtDifferential M₁ M₂ ((m₁ : M₁.M) ⊗ₜ[R] m₂) =
      (M₁.d m₁ ⊗ₜ[R] m₂ : M₁.M ⊗[R] M₂.M) +
        (p.negOnePow : ℤ) • ((m₁ : M₁.M) ⊗ₜ[R] M₂.d m₂) := by
  simp only [dgExtDifferential, LinearMap.add_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, koszulPower_one_apply_coe]
  rw [← Int.cast_smul_eq_zsmul R, TensorProduct.smul_tmul', Int.cast_smul_eq_zsmul]

lemma dgExtDifferential_comp_self {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    (dgExtDifferential M₁ M₂).comp (dgExtDifferential M₁ M₂) = 0 := by
  refine TensorProduct.ext' fun m₁ m₂ ↦ ?_
  induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
  | zero => simp
  | add x y hx hy => simp [TensorProduct.add_tmul, map_add, hx, hy]
  | @homogeneous p m₁ =>
    have hdm₁ : M₁.d m₁ ∈ M₁.grading (p + 1) := M₁.d_mem p m₁ m₁.property
    have hd₁ : M₁.d (M₁.d m₁) = 0 := LinearMap.congr_fun M₁.d_comp_d m₁
    have hd₂ : M₂.d (M₂.d m₂) = 0 := LinearMap.congr_fun M₂.d_comp_d m₂
    change dgExtDifferential M₁ M₂ (dgExtDifferential M₁ M₂ ((m₁ : M₁.M) ⊗ₜ[R] m₂)) = 0
    rw [dgExtDifferential_tmul M₁ M₂ p m₁ m₂, map_add, map_zsmul,
      dgExtDifferential_tmul M₁ M₂ (p + 1) ⟨M₁.d m₁, hdm₁⟩ m₂,
      dgExtDifferential_tmul M₁ M₂ p m₁ (M₂.d m₂), hd₁, hd₂]
    simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero, smul_zero]
    rw [Int.negOnePow_succ, Units.val_neg, neg_smul, neg_add_cancel]

lemma dgExtDifferential_mem {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (n : ℤ) (z : M₁.M ⊗[R] M₂.M) (hz : z ∈ dgExtGrading M₁ M₂ n) :
    dgExtDifferential M₁ M₂ z ∈ dgExtGrading M₁ M₂ (n + 1) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact (dgExtGrading M₁ M₂ _).add_mem hu hv)
    (fun c u _ hu ↦ by rw [map_smul]; exact (dgExtGrading M₁ M₂ _).smul_mem c hu) hz
  rintro _ ⟨p, q, m₁, m₂, hm₁, hm₂, rfl, rfl⟩
  rw [dgExtDifferential_tmul M₁ M₂ p ⟨m₁, hm₁⟩ m₂, ← Int.cast_smul_eq_zsmul R]
  refine (dgExtGrading M₁ M₂ _).add_mem ?_ ((dgExtGrading M₁ M₂ _).smul_mem _ ?_)
  · exact Submodule.subset_span ⟨p + 1, q, M₁.d m₁, m₂, M₁.d_mem p m₁ hm₁, hm₂, by omega, rfl⟩
  · exact Submodule.subset_span ⟨p, q + 1, m₁, M₂.d m₂, hm₁, M₂.d_mem q m₂ hm₂, by omega, rfl⟩

/-- Bigraded pieces of `M₁ ⊗_R M₂` of total degree `n`. -/
abbrev dgExtComponents {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (n : ℤ) : Type 0 :=
  ⨁ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n}, M₁.grading pq.val.1 ⊗[R] M₂.grading pq.val.2

def dgExtFiberEquiv {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    (⨁ pq : ℤ × ℤ, M₁.grading pq.1 ⊗[R] M₂.grading pq.2) ≃ₗ[R]
      (⨁ n : ℤ, dgExtComponents M₁ M₂ n) := by
  let e₁ :
      (⨁ c : (n : ℤ) × {pq : ℤ × ℤ // pq.1 + pq.2 = n},
        M₁.grading c.2.val.1 ⊗[R] M₂.grading c.2.val.2) ≃ₗ[R]
        (⨁ pq : ℤ × ℤ, M₁.grading pq.1 ⊗[R] M₂.grading pq.2) :=
    DirectSum.lequivCongrLeft R (Equiv.sigmaFiberEquiv (fun pq : ℤ × ℤ ↦ pq.1 + pq.2))
  exact e₁.symm.trans (DirectSum.sigmaLcurryEquiv R
    (δ := fun (n : ℤ) (pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n}) ↦
      M₁.grading pq.val.1 ⊗[R] M₂.grading pq.val.2))

def dgExtTotalEquiv {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    (M₁.M ⊗[R] M₂.M) ≃ₗ[R] (⨁ n : ℤ, dgExtComponents M₁ M₂ n) :=
  ((TensorProduct.congr (DirectSum.decomposeLinearEquiv M₁.grading)
    (DirectSum.decomposeLinearEquiv M₂.grading)).trans
    (TensorProduct.directSum R R (fun p ↦ M₁.grading p) (fun q ↦ M₂.grading q))).trans
      (dgExtFiberEquiv M₁ M₂)

private lemma dgExtTotalEquiv_tmul {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (p q : ℤ) (m₁ : M₁.grading p) (m₂ : M₂.grading q) :
    dgExtTotalEquiv M₁ M₂ ((m₁ : M₁.M) ⊗ₜ[R] (m₂ : M₂.M)) =
      DirectSum.lof R ℤ (dgExtComponents M₁ M₂) (p + q)
        (DirectSum.lof R _ (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = p + q} ↦
            M₁.grading pq.val.1 ⊗[R] M₂.grading pq.val.2)
          ⟨(p, q), rfl⟩ (m₁ ⊗ₜ[R] m₂)) := by
  simp only [dgExtTotalEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    DirectSum.decomposeLinearEquiv_apply_coe]
  rw [TensorProduct.directSum_lof_tmul_lof R R
    (M₁ := fun p ↦ M₁.grading p) (M₂ := fun q ↦ M₂.grading q) p m₁ q m₂]
  rw [DirectSum.lof_eq_of (R := R)]
  exact DirectSum.sigmaFiberAddEquiv_of
    (β := fun pq : ℤ × ℤ ↦ M₁.grading pq.1 ⊗[R] M₂.grading pq.2)
    (fun pq : ℤ × ℤ ↦ pq.1 + pq.2) (p, q) (m₁ ⊗ₜ[R] m₂)

def dgExtFiberMap {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (n : ℤ) : dgExtComponents M₁ M₂ n →ₗ[R] (M₁.M ⊗[R] M₂.M) :=
  (dgExtTotalEquiv M₁ M₂).symm.toLinearMap ∘ₗ DirectSum.lof R ℤ (dgExtComponents M₁ M₂) n

private lemma dgExtFiberMap_lof_tmul {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (n : ℤ) (pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n})
    (m₁ : M₁.grading pq.val.1) (m₂ : M₂.grading pq.val.2) :
    dgExtFiberMap M₁ M₂ n (DirectSum.lof R _ _ pq (m₁ ⊗ₜ[R] m₂)) =
      ((m₁ : M₁.M) ⊗ₜ[R] (m₂ : M₂.M)) := by
  apply (dgExtTotalEquiv M₁ M₂).injective
  obtain ⟨⟨p, q⟩, rfl⟩ := pq
  simpa [dgExtFiberMap] using (dgExtTotalEquiv_tmul M₁ M₂ p q m₁ m₂).symm

lemma dgExtFiberMap_range_eq {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (n : ℤ) : LinearMap.range (dgExtFiberMap M₁ M₂ n) = dgExtGrading M₁ M₂ n := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨y, rfl⟩
    induction y using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact (dgExtGrading M₁ M₂ n).add_mem hx hy
    | of pq x =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add]; exact (dgExtGrading M₁ M₂ n).add_mem hx hy
      | tmul m₁ m₂ =>
        rw [← DirectSum.lof_eq_of (R := R), dgExtFiberMap_lof_tmul]
        exact Submodule.subset_span ⟨pq.val.1, pq.val.2, m₁, m₂, m₁.property, m₂.property, pq.property, rfl⟩
  · rintro _ ⟨p, q, m₁, m₂, hm₁, hm₂, hpq, rfl⟩
    exact ⟨_, dgExtFiberMap_lof_tmul M₁ M₂ n ⟨(p, q), hpq⟩ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩⟩

def dgExtComponentEquiv {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (n : ℤ) : dgExtComponents M₁ M₂ n ≃ₗ[R] dgExtGrading M₁ M₂ n := by
  have hinj : Function.Injective (dgExtFiberMap M₁ M₂ n) := fun x y h ↦ by
    apply DirectSum.of_injective n
    simpa [dgExtFiberMap, DirectSum.lof_eq_of] using congrArg (dgExtTotalEquiv M₁ M₂) h
  exact (LinearEquiv.ofInjective (dgExtFiberMap M₁ M₂ n) hinj).trans
    (LinearEquiv.ofEq _ _ (dgExtFiberMap_range_eq M₁ M₂ n))

@[instance_reducible]
def dgExtDecomposition {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    DirectSum.Decomposition (dgExtGrading M₁ M₂) :=
  let e : (M₁.M ⊗[R] M₂.M) ≃ₗ[R] (⨁ n : ℤ, dgExtGrading M₁ M₂ n) :=
    (dgExtTotalEquiv M₁ M₂).trans (DFinsupp.mapRange.linearEquiv (dgExtComponentEquiv M₁ M₂))
  { decompose' := e
    left_inv := fun z ↦ by
      change (DirectSum.coeAddMonoidHom (dgExtGrading M₁ M₂)) (e z) = z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul m₁ m₂ =>
        induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
        | zero => simp
        | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
        | @homogeneous p m₁ =>
          induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
          | zero => simp
          | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
          | @homogeneous q m₂ =>
            let w : dgExtComponents M₁ M₂ (p + q) :=
              DirectSum.lof R {pq : ℤ × ℤ // pq.1 + pq.2 = p + q}
                (fun pq ↦ M₁.grading pq.val.1 ⊗[R] M₂.grading pq.val.2)
                ⟨(p, q), rfl⟩ (m₁ ⊗ₜ[R] m₂)
            have hw : DFinsupp.mapRange.linearEquiv (dgExtComponentEquiv M₁ M₂)
                  (DirectSum.lof R ℤ (dgExtComponents M₁ M₂) (p + q) w) =
                DirectSum.of (fun n ↦ dgExtGrading M₁ M₂ n) (p + q)
                  (dgExtComponentEquiv M₁ M₂ (p + q) w) :=
              DFinsupp.mapRange_single (hf := fun _ ↦ map_zero _)
            change DirectSum.coeAddMonoidHom (dgExtGrading M₁ M₂)
              (DFinsupp.mapRange.linearEquiv (dgExtComponentEquiv M₁ M₂)
                (dgExtTotalEquiv M₁ M₂ ((m₁ : M₁.M) ⊗ₜ[R] (m₂ : M₂.M)))) = _
            rw [dgExtTotalEquiv_tmul M₁ M₂ p q m₁ m₂, hw, DirectSum.coeAddMonoidHom_of]
            exact dgExtFiberMap_lof_tmul M₁ M₂ (p + q) ⟨(p, q), rfl⟩ m₁ m₂
    right_inv := fun x ↦ by
      induction x using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | of n y =>
        rw [DirectSum.coeAddMonoidHom_of]
        obtain ⟨c, rfl⟩ := (dgExtComponentEquiv M₁ M₂ n).surjective y
        change DFinsupp.mapRange.linearEquiv (dgExtComponentEquiv M₁ M₂)
          (dgExtTotalEquiv M₁ M₂ (dgExtFiberMap M₁ M₂ n c)) = _
        have h : dgExtTotalEquiv M₁ M₂ (dgExtFiberMap M₁ M₂ n c) =
            DirectSum.of (dgExtComponents M₁ M₂) n c := by
          simp [dgExtFiberMap, DirectSum.lof_eq_of]
        rw [h, DFinsupp.mapRange.linearEquiv_apply]
        exact DFinsupp.mapRange_single }

/-- Right scalar multiplication by `a : A.A` on `M.M`, as an `R`-linear map. -/
def rightMulLin {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (a : A.A) : M.M →ₗ[R] M.M where
  toFun m := op a • m
  map_add' m₁ m₂ := smul_add _ m₁ m₂
  map_smul' c m := by
    simp only [RingHom.id_apply]
    have h1 : c • m = (c • (1 : A.Aᵐᵒᵖ)) • m := by rw [M.isScalarTower.smul_assoc, one_smul]
    rw [h1, ← mul_smul, mul_smul_comm, mul_one, M.isScalarTower.smul_assoc]

@[simp] lemma rightMulLin_apply {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (a : A.A) (m : M.M) :
    rightMulLin M a m = op a • m := rfl

def dgExtActBilin {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (r : ℤ) : A₁.grading r →ₗ[R] A₂.A →ₗ[R] Module.End R (M₁.M ⊗[R] M₂.M) where
  toFun a₁ :=
    { toFun := fun a₂ ↦
        TensorProduct.map (rightMulLin M₁ (a₁ : A₁.A))
          (rightMulLin M₂ a₂ ∘ₗ koszulPower M₂ r)
      map_add' := fun a₂ b₂ ↦ by
        refine TensorProduct.ext' fun m₁ m₂ ↦ ?_
        simp [TensorProduct.map_tmul, rightMulLin, add_smul, TensorProduct.tmul_add]
      map_smul' := fun c a₂ ↦ by
        refine TensorProduct.ext' fun m₁ m₂ ↦ ?_
        simp [TensorProduct.map_tmul, rightMulLin, MulOpposite.op_smul, M₂.isScalarTower.smul_assoc] }
  map_add' a₁ b₁ := by
    refine LinearMap.ext fun a₂ ↦ TensorProduct.ext' fun m₁ m₂ ↦ ?_
    simp [TensorProduct.map_tmul, rightMulLin, add_smul, TensorProduct.add_tmul]
  map_smul' c a₁ := by
    refine LinearMap.ext fun a₂ ↦ TensorProduct.ext' fun m₁ m₂ ↦ ?_
    simp [TensorProduct.map_tmul, rightMulLin, MulOpposite.op_smul, M₁.isScalarTower.smul_assoc,
      TensorProduct.smul_tmul']

/-- Right `(tensorProduct A₁ A₂).A`-action on `M₁.M ⊗[R] M₂.M`. -/
def dgExtAct {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    (tensorProduct A₁ A₂).A →ₗ[R] Module.End R (M₁.M ⊗[R] M₂.M) :=
  (TensorProduct.lift ((DirectSum.toModule R ℤ (A₂.A →ₗ[R] Module.End R (M₁.M ⊗[R] M₂.M))
      fun r ↦ dgExtActBilin M₁ M₂ r) ∘ₗ (DirectSum.decomposeLinearEquiv A₁.grading).toLinearMap)) ∘ₗ
    (GradedTensorProduct.of R A₁.grading A₂.grading).symm.toLinearMap

lemma dgExtAct_tmul {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    {r q : ℤ} (a₁ : A₁.grading r) (a₂ : A₂.A) (m₁ : M₁.M) (m₂ : M₂.grading q) :
    dgExtAct M₁ M₂ (GradedTensorProduct.of R A₁.grading A₂.grading ((a₁ : A₁.A) ⊗ₜ[R] a₂))
        (m₁ ⊗ₜ[R] (m₂ : M₂.M)) =
      ((r * q).negOnePow : ℤ) • ((op (a₁ : A₁.A) • m₁) ⊗ₜ[R] (op a₂ • (m₂ : M₂.M))) := by
  dsimp only [dgExtAct, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  erw [(GradedTensorProduct.of R A₁.grading A₂.grading).symm_apply_apply]
  rw [TensorProduct.lift.tmul]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof,
    dgExtActBilin, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.map_tmul, rightMulLin_apply,
    koszulPower_apply_coe]
  rw [← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R]
  have hsm : op a₂ • (((r * q).negOnePow : ℤ) : R) • (m₂ : M₂.M) =
      (((r * q).negOnePow : ℤ) : R) • (op a₂ • (m₂ : M₂.M)) :=
    (rightMulLin M₂ a₂).map_smul _ _
  rw [hsm, TensorProduct.tmul_smul]

lemma dgExtAct_one {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    dgExtAct M₁ M₂ 1 = 1 := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul m₁ m₂ =>
    induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
    | zero => simp
    | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
    | @homogeneous q m₂ =>
      have h1 : (1 : (tensorProduct A₁ A₂).A) =
          GradedTensorProduct.of R A₁.grading A₂.grading
            (((⟨(1 : A₁.A), SetLike.GradedOne.one_mem⟩ : A₁.grading 0) : A₁.A) ⊗ₜ[R] (1 : A₂.A)) :=
        rfl
      rw [h1, dgExtAct_tmul]
      simp

lemma dgExtAct_mul {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (x y : (tensorProduct A₁ A₂).A) :
    dgExtAct M₁ M₂ (x * y) = (dgExtAct M₁ M₂ y).comp (dgExtAct M₁ M₂ x) := by
  induction x using dgaTensor_induction A₁ A₂ with
  | hzero => simp
  | hadd x₁ x₂ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂, LinearMap.comp_add]
  | htmul r s a₁ a₂ =>
    induction y using dgaTensor_induction A₁ A₂ with
    | hzero => simp
    | hadd y₁ y₂ hy₁ hy₂ => simp [mul_add, map_add, hy₁, hy₂, LinearMap.add_comp]
    | htmul r' s' b₁ b₂ =>
      refine TensorProduct.ext' fun m₁ m₂ ↦ ?_
      induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
      | zero => simp
      | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
      | @homogeneous q m₂ =>
        have hmul : (GradedTensorProduct.of R A₁.grading A₂.grading ((a₁ : A₁.A) ⊗ₜ[R] (a₂ : A₂.A))) *
            (GradedTensorProduct.of R A₁.grading A₂.grading ((b₁ : A₁.A) ⊗ₜ[R] (b₂ : A₂.A))) =
            ((s * r').negOnePow : ℤ) •
              (GradedTensorProduct.of R A₁.grading A₂.grading
                (((a₁ : A₁.A) * (b₁ : A₁.A)) ⊗ₜ[R] ((a₂ : A₂.A) * (b₂ : A₂.A)))) := by
          have h := GradedTensorProduct.tmul_coe_mul_coe_tmul (R := R) (𝒜 := A₁.grading) (ℬ := A₂.grading)
            a₁ a₂ b₁ b₂
          simpa only [GradedTensorProduct.tmul, ← Int.negOnePow_def, Units.smul_def] using h
        have hab₁ : (a₁ : A₁.A) * (b₁ : A₁.A) ∈ A₁.grading (r + r') :=
          SetLike.GradedMul.mul_mem a₁.property b₁.property
        have hm₂a₂ : op (a₂ : A₂.A) • (m₂ : M₂.M) ∈ M₂.grading (q + s) :=
          M₂.smul_mem q s m₂ a₂ m₂.property a₂.property
        change dgExtAct M₁ M₂ ((GradedTensorProduct.of R A₁.grading A₂.grading ((a₁ : A₁.A) ⊗ₜ[R] (a₂ : A₂.A))) *
            (GradedTensorProduct.of R A₁.grading A₂.grading ((b₁ : A₁.A) ⊗ₜ[R] (b₂ : A₂.A))))
            (m₁ ⊗ₜ[R] (m₂ : M₂.M)) =
          dgExtAct M₁ M₂ (GradedTensorProduct.of R A₁.grading A₂.grading ((b₁ : A₁.A) ⊗ₜ[R] (b₂ : A₂.A)))
            (dgExtAct M₁ M₂ (GradedTensorProduct.of R A₁.grading A₂.grading ((a₁ : A₁.A) ⊗ₜ[R] (a₂ : A₂.A)))
              (m₁ ⊗ₜ[R] (m₂ : M₂.M)))
        rw [hmul, map_zsmul, LinearMap.smul_apply,
          dgExtAct_tmul M₁ M₂ (⟨(a₁ : A₁.A) * (b₁ : A₁.A), hab₁⟩ : A₁.grading (r + r')) ((a₂ : A₂.A) * (b₂ : A₂.A)) m₁ m₂,
          dgExtAct_tmul M₁ M₂ a₁ a₂ m₁ m₂, map_zsmul,
          dgExtAct_tmul M₁ M₂ b₁ b₂ (op (a₁ : A₁.A) • m₁) ⟨op (a₂ : A₂.A) • (m₂ : M₂.M), hm₂a₂⟩]
        simp only [smul_smul, ← MulOpposite.op_mul]
        congr 1
        rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
        congr 2; ring

@[instance_reducible]
def dgExtRightModule {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    Module (tensorProduct A₁ A₂).Aᵐᵒᵖ (M₁.M ⊗[R] M₂.M) :=
  Module.compHom (M₁.M ⊗[R] M₂.M)
    { toFun := fun x ↦ dgExtAct M₁ M₂ (unop x)
      map_one' := dgExtAct_one M₁ M₂
      map_mul' := fun x y ↦ dgExtAct_mul M₁ M₂ (unop y) (unop x)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [map_add] }

/-- **The exterior tensor product `M₁ ⊠_R M₂` of two right DG modules**, as a right DG module
over `tensorProduct A₁ A₂`. -/
def dgExtModule {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂) :=
  letI : Module (tensorProduct A₁ A₂).Aᵐᵒᵖ (M₁.M ⊗[R] M₂.M) := dgExtRightModule M₁ M₂
  letI : IsScalarTower R (tensorProduct A₁ A₂).Aᵐᵒᵖ (M₁.M ⊗[R] M₂.M) := ⟨fun c x z ↦ by
    change dgExtAct M₁ M₂ (unop (c • x)) z = c • dgExtAct M₁ M₂ (unop x) z
    rw [unop_smul, map_smul]; rfl⟩
  letI : DirectSum.Decomposition (dgExtGrading M₁ M₂) := dgExtDecomposition M₁ M₂
  { M := M₁.M ⊗[R] M₂.M
    grading := dgExtGrading M₁ M₂
    decomposition := dgExtDecomposition M₁ M₂
    d := dgExtDifferential M₁ M₂
    d_comp_d := dgExtDifferential_comp_self M₁ M₂
    d_mem := dgExtDifferential_mem M₁ M₂
    smul_mem := fun n m z x hz hx ↦ by
      refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
        rw [smul_add]; exact (dgExtGrading M₁ M₂ _).add_mem hu hv) (fun c u _ hu ↦ by
        have h : op x • (c • u) = c • (op x • u) := map_smul (dgExtAct M₁ M₂ x) c u
        rw [h]; exact (dgExtGrading M₁ M₂ _).smul_mem c hu) hz
      rintro _ ⟨p, q, m₁, m₂, hm₁, hm₂, rfl, rfl⟩
      refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
        rw [MulOpposite.op_add, add_smul]; exact (dgExtGrading M₁ M₂ _).add_mem hu hv) (fun c u _ hu ↦ by
        rw [MulOpposite.op_smul, smul_assoc]; exact (dgExtGrading M₁ M₂ _).smul_mem c hu) hx
      rintro _ ⟨r, s, a₁, a₂, ha₁, ha₂, rfl, rfl⟩
      change dgExtAct M₁ M₂ (GradedTensorProduct.of R A₁.grading A₂.grading
        ((⟨a₁, ha₁⟩ : A₁.grading r).1 ⊗ₜ[R] a₂)) (m₁ ⊗ₜ[R] (⟨m₂, hm₂⟩ : M₂.grading q).1) ∈ _
      rw [dgExtAct_tmul, ← Int.cast_smul_eq_zsmul R]
      refine (dgExtGrading M₁ M₂ _).smul_mem _ (Submodule.subset_span ?_)
      exact ⟨p + r, q + s, op a₁ • m₁, op a₂ • m₂,
        M₁.smul_mem p r m₁ a₁ hm₁ ha₁, M₂.smul_mem q s m₂ a₂ hm₂ ha₂, by ring, rfl⟩
    leibniz := fun n m z x hz hx ↦ by
      refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
        simp only [smul_add, map_add, hu, hv]; abel) (fun c u _ hu ↦ by
        have h1 : ∀ (y : (tensorProduct A₁ A₂).A) (w : M₁.M ⊗[R] M₂.M), op y • (c • w) = c • (op y • w) :=
          fun y w ↦ map_smul (dgExtAct M₁ M₂ y) c w
        rw [h1 x u, map_smul, hu, map_smul, h1 x _, h1 ((tensorProduct A₁ A₂).d x) u, smul_add,
          smul_comm c (n.negOnePow : ℤ)]) hz
      rintro _ ⟨p, q, m₁, m₂, hm₁, hm₂, rfl, rfl⟩
      refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
        rw [MulOpposite.op_add, add_smul, map_add, add_smul, map_add, MulOpposite.op_add,
          add_smul, smul_add, hu, hv]; abel) (fun c u _ hu ↦ by
        rw [MulOpposite.op_smul, smul_assoc, map_smul, hu, smul_assoc, map_smul,
          MulOpposite.op_smul, smul_assoc, smul_add, smul_comm c ((p + q).negOnePow : ℤ)]) hx
      rintro _ ⟨r, s, a₁, a₂, ha₁, ha₂, rfl, rfl⟩
      let m₁' : M₁.grading p := ⟨m₁, hm₁⟩
      let m₂' : M₂.grading q := ⟨m₂, hm₂⟩
      let a₁' : A₁.grading r := ⟨a₁, ha₁⟩
      have hdm₂ : M₂.d m₂ ∈ M₂.grading (q + 1) := M₂.d_mem q m₂ hm₂
      have hda₁ : A₁.d a₁ ∈ A₁.grading (r + 1) := A₁.d_mem r a₁ ha₁
      have hm₁a₁ : op a₁ • m₁ ∈ M₁.grading (p + r) := M₁.smul_mem p r m₁ a₁ hm₁ ha₁
      change dgExtDifferential M₁ M₂ (dgExtAct M₁ M₂
          (GradedTensorProduct.of R A₁.grading A₂.grading ((a₁' : A₁.A) ⊗ₜ[R] a₂))
          (m₁ ⊗ₜ[R] (m₂' : M₂.M))) =
        dgExtAct M₁ M₂ (GradedTensorProduct.of R A₁.grading A₂.grading ((a₁' : A₁.A) ⊗ₜ[R] a₂))
          (dgExtDifferential M₁ M₂ ((m₁' : M₁.M) ⊗ₜ[R] m₂)) +
          ((p + q).negOnePow : ℤ) • dgExtAct M₁ M₂
            (tensorProductDifferential A₁ A₂
              (GradedTensorProduct.of R A₁.grading A₂.grading ((a₁' : A₁.A) ⊗ₜ[R] a₂)))
            (m₁ ⊗ₜ[R] (m₂' : M₂.M))
      rw [dgExtAct_tmul, map_zsmul, dgExtDifferential_tmul M₁ M₂ (p + r) ⟨op a₁ • m₁, hm₁a₁⟩,
        M₁.leibniz p r m₁ a₁ hm₁ ha₁, M₂.leibniz q s m₂ a₂ hm₂ ha₂,
        dgExtDifferential_tmul M₁ M₂ p m₁' m₂,
        show tensorProductDifferential A₁ A₂
            (GradedTensorProduct.of R A₁.grading A₂.grading ((a₁' : A₁.A) ⊗ₜ[R] a₂)) =
          GradedTensorProduct.of R A₁.grading A₂.grading (A₁.d a₁' ⊗ₜ[R] a₂) +
            (r.negOnePow : ℤ) •
              GradedTensorProduct.of R A₁.grading A₂.grading ((a₁' : A₁.A) ⊗ₜ[R] A₂.d a₂) from
          tensorProductDifferential_tmul_aux A₁ A₂ r a₁' a₂,
        map_add, map_zsmul, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
        dgExtAct_tmul M₁ M₂ a₁' a₂ (M₁.d m₁) m₂',
        dgExtAct_tmul M₁ M₂ a₁' a₂ m₁ ⟨M₂.d m₂, hdm₂⟩,
        dgExtAct_tmul M₁ M₂ ⟨A₁.d a₁, hda₁⟩ a₂ m₁ m₂',
        dgExtAct_tmul M₁ M₂ a₁' (A₂.d a₂) m₁ m₂']
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul R, smul_add, smul_smul,
        ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
      have e2 : r * q + (p + r) = p + r * (q + 1) := by ring
      have e3 : r * q + (p + r + q) = p + q + (r + r * q) := by ring
      have h1 : (r * q + p).negOnePow = (p + q + (r + 1) * q).negOnePow := by
        symm
        rw [show p + q + (r + 1) * q = (r * q + p) + 2 * q by ring, Int.negOnePow_add,
          Int.negOnePow_even (2 * q) ⟨q, by ring⟩, mul_one]
      rw [h1, e2, e3]
      abel }

lemma dgExtModule_smul_tmul {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    {r q : ℤ} (a₁ : A₁.grading r) (a₂ : A₂.A) (m₁ : M₁.M) (m₂ : M₂.grading q) :
    letI := (dgExtModule M₁ M₂).rmodule
    (op (GradedTensorProduct.of R A₁.grading A₂.grading ((a₁ : A₁.A) ⊗ₜ[R] a₂)) :
        (tensorProduct A₁ A₂).Aᵐᵒᵖ) •
        (show (dgExtModule M₁ M₂).M from m₁ ⊗ₜ[R] (m₂ : M₂.M)) =
      ((r * q).negOnePow : ℤ) •
        (show (dgExtModule M₁ M₂).M from (op (a₁ : A₁.A) • m₁) ⊗ₜ[R] (op a₂ • (m₂ : M₂.M))) :=
  dgExtAct_tmul M₁ M₂ a₁ a₂ m₁ m₂

/-- Functoriality `f₁ ⊠ f₂ : dgExtModule M₁ M₂ ⟶ dgExtModule N₁ N₂`. -/
def dgExtMap {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {M₁ N₁ : DifferentialGradedModule.{0, 0, 0} A₁}
    {M₂ N₂ : DifferentialGradedModule.{0, 0, 0} A₂}
    (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂) :
    dgExtModule M₁ M₂ ⟶ dgExtModule N₁ N₂ :=
  let φ : (M₁.M ⊗[R] M₂.M) →ₗ[R] (N₁.M ⊗[R] N₂.M) := TensorProduct.map f₁.toFun f₂.toFun
  { toFun := φ
    map_smul := fun z x ↦ by
      suffices h : ∀ w : M₁.M ⊗[R] M₂.M, φ (dgExtAct M₁ M₂ x w) = dgExtAct N₁ N₂ x (φ w) from h z
      intro w
      induction x using dgaTensor_induction A₁ A₂ with
      | hzero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]
      | hadd x₁ x₂ hx₁ hx₂ => rw [map_add, LinearMap.add_apply, map_add, hx₁, hx₂, map_add, LinearMap.add_apply]
      | htmul r s a₁ a₂ =>
        induction w using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul m₁ m₂ =>
          induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
          | zero => simp only [TensorProduct.tmul_zero, map_zero]
          | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
          | @homogeneous q m₂ =>
            have hfm₂ : f₂.toFun m₂.1 ∈ N₂.grading q := f₂.map_grading q m₂.1 m₂.2
            rw [dgExtAct_tmul, map_zsmul]
            change ((r * q).negOnePow : ℤ) •
              TensorProduct.map f₁.toFun f₂.toFun ((op a₁.1 • m₁) ⊗ₜ[R] (op a₂.1 • m₂.1)) =
              dgExtAct N₁ N₂ (GradedTensorProduct.of R A₁.grading A₂.grading (a₁.1 ⊗ₜ[R] a₂.1))
                (TensorProduct.map f₁.toFun f₂.toFun (m₁ ⊗ₜ[R] m₂.1))
            rw [TensorProduct.map_tmul, TensorProduct.map_tmul,
              dgExtAct_tmul N₁ N₂ a₁ a₂.1 (f₁.toFun m₁) ⟨f₂.toFun m₂.1, hfm₂⟩,
              f₁.map_smul, f₂.map_smul]
    map_grading := fun n z hz ↦ by
      change φ z ∈ dgExtGrading N₁ N₂ n
      refine Submodule.span_induction (p := fun w _ ↦ φ w ∈ dgExtGrading N₁ N₂ n)
        ?_ (by simp only [map_zero]; exact zero_mem _)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact (dgExtGrading N₁ N₂ n).add_mem hu hv)
        (fun c u _ hu ↦ by rw [map_smul]; exact (dgExtGrading N₁ N₂ n).smul_mem c hu) hz
      rintro _ ⟨p, q, m₁, m₂, hm₁, hm₂, hpq, rfl⟩
      change TensorProduct.map f₁.toFun f₂.toFun (m₁ ⊗ₜ[R] m₂) ∈ dgExtGrading N₁ N₂ n
      rw [TensorProduct.map_tmul, ← hpq]
      exact dgExtTmul_mem N₁ N₂ (f₁.map_grading p m₁ hm₁) (f₂.map_grading q m₂ hm₂)
    map_d := by
      change φ.comp (dgExtDifferential M₁ M₂) = (dgExtDifferential N₁ N₂).comp φ
      refine TensorProduct.ext' fun m₁ m₂ ↦ ?_
      induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
      | zero => simp only [TensorProduct.zero_tmul, LinearMap.comp_apply, map_zero]
      | add u v hu hv => simp only [TensorProduct.add_tmul, LinearMap.comp_apply, map_add] at hu hv ⊢; rw [hu, hv]
      | @homogeneous p m₁ =>
        have hfm₁ : f₁.toFun m₁.1 ∈ N₁.grading p := f₁.map_grading p m₁.1 m₁.2
        have hd₁ : f₁.toFun (M₁.d m₁.1) = N₁.d (f₁.toFun m₁.1) := LinearMap.congr_fun f₁.map_d m₁.1
        have hd₂ : f₂.toFun (M₂.d m₂) = N₂.d (f₂.toFun m₂) := LinearMap.congr_fun f₂.map_d m₂
        change TensorProduct.map f₁.toFun f₂.toFun (dgExtDifferential M₁ M₂ (m₁.1 ⊗ₜ[R] m₂)) =
          dgExtDifferential N₁ N₂ (TensorProduct.map f₁.toFun f₂.toFun (m₁.1 ⊗ₜ[R] m₂))
        rw [dgExtDifferential_tmul M₁ M₂ p m₁ m₂, map_add, map_zsmul,
          TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
          dgExtDifferential_tmul N₁ N₂ p ⟨f₁.toFun m₁.1, hfm₁⟩ (f₂.toFun m₂), hd₁, hd₂] }

lemma dgExtMap_id {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    dgExtMap (𝟙 M₁) (𝟙 M₂) = 𝟙 (dgExtModule M₁ M₂) :=
  DifferentialGradedModule.Hom.ext (TensorProduct.ext' fun _ _ ↦ rfl)

lemma dgExtMap_comp {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {M₁ N₁ P₁ : DifferentialGradedModule.{0, 0, 0} A₁}
    {M₂ N₂ P₂ : DifferentialGradedModule.{0, 0, 0} A₂}
    (f₁ : M₁ ⟶ N₁) (g₁ : N₁ ⟶ P₁) (f₂ : M₂ ⟶ N₂) (g₂ : N₂ ⟶ P₂) :
    dgExtMap (f₁ ≫ g₁) (f₂ ≫ g₂) = dgExtMap f₁ f₂ ≫ dgExtMap g₁ g₂ :=
  DifferentialGradedModule.Hom.ext (TensorProduct.ext' fun _ _ ↦ rfl)

def dgExtModuleIso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {M₁ N₁ : DifferentialGradedModule.{0, 0, 0} A₁}
    {M₂ N₂ : DifferentialGradedModule.{0, 0, 0} A₂}
    (e₁ : M₁ ≅ N₁) (e₂ : M₂ ≅ N₂) :
    dgExtModule M₁ M₂ ≅ dgExtModule N₁ N₂ where
  hom := dgExtMap e₁.hom e₂.hom
  inv := dgExtMap e₁.inv e₂.inv
  hom_inv_id := by rw [← dgExtMap_comp, e₁.hom_inv_id, e₂.hom_inv_id, dgExtMap_id]
  inv_hom_id := by rw [← dgExtMap_comp, e₁.inv_hom_id, e₂.inv_hom_id, dgExtMap_id]

end DGExtModule

/-! ## Section 3: Bimodule Realizations of Exterior Products & Derived Exterior Functors -/

section DGExtBimoduleFunctors

variable {R : Type 0} [CommRing R]

/-- The `(A₁, A₁ ⊗_R A₂)`-bimodule representing `M₁ ↦ M₁ ⊠_R M₂`:
`restrictScalars (dgTensorAssocInv A₁ᵒᵖ A₁ A₂) ((toTensorModule A₁ A₁ (regular A₁.idHom)) ⊠_R M₂)`. -/
def dgExtLeftBimodule (A₁ : DifferentialGradedAlgebra.{0, 0} R)
    {A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    Bimodule A₁ (tensorProduct A₁ A₂) :=
  ofTensorModule A₁ (tensorProduct A₁ A₂)
    (restrictScalars (dgTensorAssocInv (oppAlgebra A₁) A₁ A₂)
      (dgExtModule (toTensorModule A₁ A₁ (Bimodule.regular A₁.idHom)) M₂))

/-- Canonical swap `A₂ᵒᵖ ⊗ (A₁ ⊗ A₂) ⟶ A₁ ⊗ (A₂ᵒᵖ ⊗ A₂)`. -/
def leftOppSwapHom (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    (tensorAlgebra A₂ (tensorProduct A₁ A₂)).Hom (tensorProduct A₁ (tensorAlgebra A₂ A₂)) :=
  (dgTensorAssoc A₁ (oppAlgebra A₂) A₂).comp
    ((tensorHomPair (tensorSwap (oppAlgebra A₂) A₁) A₂.idHom).comp
      (dgTensorAssocInv (oppAlgebra A₂) A₁ A₂))

/-- The `(A₂, A₁ ⊗_R A₂)`-bimodule representing `M₂ ↦ M₁ ⊠_R M₂`:
`restrictScalars (leftOppSwapHom A₁ A₂) (M₁ ⊠_R (toTensorModule A₂ A₂ (regular A₂.idHom)))`. -/
def dgExtRightBimodule {A₁ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    (A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    Bimodule A₂ (tensorProduct A₁ A₂) :=
  ofTensorModule A₂ (tensorProduct A₁ A₂)
    (restrictScalars (leftOppSwapHom A₁ A₂)
      (dgExtModule M₁ (toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom))))

/-- Derived left exterior product functor `M₁ ↦ M₁ ⊠_R^L M₂ : D(A₁) ⥤ D(A₁ ⊗ A₂)`.
Automatically triangulated, `CommShift ℤ`, preserves coproducts, and has right adjoint
`derivedHomFunctor (dgExtLeftBimodule A₁ M₂)`. -/
abbrev dgExtLeftFunctor (A₁ : DifferentialGradedAlgebra.{0, 0} R)
    {A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    derivedCategory' A₁ ⥤ derivedCategory' (tensorProduct A₁ A₂) :=
  derivedTensorFunctor (dgExtLeftBimodule A₁ M₂)

/-- Derived right exterior product functor `M₂ ↦ M₁ ⊠_R^L M₂ : D(A₂) ⥤ D(A₁ ⊗ A₂)`.
Automatically triangulated, `CommShift ℤ`, preserves coproducts, and has right adjoint
`derivedHomFunctor (dgExtRightBimodule M₁ A₂)`. -/
abbrev dgExtRightFunctor {A₁ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    (A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    derivedCategory' A₂ ⥤ derivedCategory' (tensorProduct A₁ A₂) :=
  derivedTensorFunctor (dgExtRightBimodule M₁ A₂)

/-- Definitional linear equivalence between `(toTensorModule A A (regular A.idHom)).M` and `A.A`. -/
def regToTensorEquiv (A : DifferentialGradedAlgebra.{0, 0} R) :
    (toTensorModule A A (Bimodule.regular A.idHom)).M ≃ₗ[R] A.A :=
  LinearEquiv.refl R A.A

lemma regToTensorEquiv_mem (A : DifferentialGradedAlgebra.{0, 0} R) {q : ℤ}
    {b : (toTensorModule A A (Bimodule.regular A.idHom)).M} :
    b ∈ (toTensorModule A A (Bimodule.regular A.idHom)).grading q ↔
      regToTensorEquiv A b ∈ A.grading q :=
  Iff.rfl

lemma regToTensorEquiv_symm_mem (A : DifferentialGradedAlgebra.{0, 0} R) {q : ℤ} {a : A.A}
    (ha : a ∈ A.grading q) :
    (regToTensorEquiv A).symm a ∈ (toTensorModule A A (Bimodule.regular A.idHom)).grading q :=
  ha

lemma regToTensorEquiv_d (A : DifferentialGradedAlgebra.{0, 0} R)
    (b : (toTensorModule A A (Bimodule.regular A.idHom)).M) :
    regToTensorEquiv A ((toTensorModule A A (Bimodule.regular A.idHom)).d b) =
      A.d (regToTensorEquiv A b) :=
  rfl

private def ofTensorRestrictEquiv {A B C : DifferentialGradedAlgebra.{0, 0} R}
    (f : (tensorAlgebra A B).Hom C) (M : DifferentialGradedModule.{0, 0, 0} C) :
    (ofTensorRightModule A B (restrictScalars f M)).M ≃ₗ[R] M.M :=
  LinearEquiv.refl R M.M

private def restrictScalarsEquiv {A B : DifferentialGradedAlgebra.{0, 0} R}
    (f : A.Hom B) (M : DifferentialGradedModule.{0, 0, 0} B) :
    (restrictScalars f M).M ≃ₗ[R] M.M :=
  LinearEquiv.refl R M.M

private lemma restrictScalars_smul {A B : DifferentialGradedAlgebra.{0, 0} R}
    (f : A.Hom B) (M : DifferentialGradedModule.{0, 0, 0} B) (a : A.A) (m : (restrictScalars f M).M) :
    let _ := (restrictScalars f M).rmodule
    let _ := M.rmodule
    (op a : A.Aᵐᵒᵖ) • m = (restrictScalarsEquiv f M).symm ((op (f.toAlgebraHom a) : B.Aᵐᵒᵖ) • restrictScalarsEquiv f M m) := rfl

private lemma ofTensorRightModule_smul {A B : DifferentialGradedAlgebra.{0, 0} R}
    (N : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A B)) (b : B.A) (x : (ofTensorRightModule A B N).M) :
    let _ := (ofTensorRightModule A B N).rmodule
    let _ := N.rmodule
    (op b : B.Aᵐᵒᵖ) • x =
      (op (GradedTensorProduct.of R (oppAlgebra A).grading B.grading ((1 : (oppAlgebra A).A) ⊗ₜ[R] b)) :
        (tensorAlgebra A B).Aᵐᵒᵖ) • (show N.M from x) := rfl

lemma ofTensorRightModule_restrictScalars_smul {A B C : DifferentialGradedAlgebra.{0, 0} R}
    (f : (tensorAlgebra A B).Hom C) (M : DifferentialGradedModule.{0, 0, 0} C)
    (b : B.A) (x : M.M) :
    rightMulLin (ofTensorRightModule A B (restrictScalars f M)) b x =
      rightMulLin M (f.toAlgebraHom (GradedTensorProduct.of R (oppAlgebra A).grading B.grading
        ((1 : (oppAlgebra A).A) ⊗ₜ[R] b))) x := rfl

private lemma ofTensorModule_restrictScalars_leftAction {A B C : DifferentialGradedAlgebra.{0, 0} R}
    (f : (tensorAlgebra A B).Hom C) (M : DifferentialGradedModule.{0, 0, 0} C)
    {n p : ℤ} (a : A.grading n) (x : M.grading p) :
    leftActionTotal A B (ofTensorModule A B (restrictScalars f M)).rightModule
        (ofTensorModule A B (restrictScalars f M)).leftAction.val a.1 x.1 =
      ((n * p).negOnePow : ℤ) •
        rightMulLin M (f.toAlgebraHom (GradedTensorProduct.of R (oppAlgebra A).grading B.grading
          ((opposite R A).equiv.symm a.1 ⊗ₜ[R] (1 : B.A)))) x.1 := by
  let K := restrictScalars f M
  have hmem : (x.1 : (ofTensorRightModule A B K).M) ∈ (ofTensorRightModule A B K).grading p := x.2
  exact ofTensorModule_leftAction_apply A B K a ⟨x.1, hmem⟩

lemma dgExtModule_rightMulLin_eq {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (c : (tensorProduct A₁ A₂).A) (z : M₁.M ⊗[R] M₂.M) :
    rightMulLin (dgExtModule M₁ M₂) c z = dgExtAct M₁ M₂ c z := rfl

private lemma tensorPure_map_right_rightMulLin {A B : DifferentialGradedAlgebra.{0, 0} R}
    (N : Bimodule A B) (M : DifferentialGradedModule.{0, 0, 0} A)
    (x : M.M) (y : N.rightModule.M) (b : B.A) :
    (tensorPure N M).toLinearMap x (rightMulLin N.rightModule b y) =
      rightMulLin (tensorObj N M) b ((tensorPure N M).toLinearMap x y) :=
  (tensorPure N M).map_right x y b

private lemma dgExtModule_smul_eq {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (c : (tensorProduct A₁ A₂).A) (z : (dgExtModule M₁ M₂).M) :
    let _ := (dgExtModule M₁ M₂).rmodule
    (op c : (tensorProduct A₁ A₂).Aᵐᵒᵖ) • z = dgExtAct M₁ M₂ c z := rfl

lemma regToTensor_left_smul (A : DifferentialGradedAlgebra.{0, 0} R)
    {n p : ℤ} (a : A.grading n) (b : (toTensorModule A A (Bimodule.regular A.idHom)).grading p) :
    let Δ := toTensorModule A A (Bimodule.regular A.idHom)
    let _ := Δ.rmodule
    (op (GradedTensorProduct.of R (oppAlgebra A).grading A.grading
        ((opposite R A).equiv.symm a.1 ⊗ₜ[R] (1 : A.A))) : (tensorAlgebra A A).Aᵐᵒᵖ) • b.1 =
      (n * p).negOnePow • (regToTensorEquiv A).symm (a.1 * regToTensorEquiv A b.1) := by
  have ha_opp : (opposite R A).equiv.symm a.1 ∈ (oppAlgebra A).grading n := by
    rw [(opposite R A).mem_grading_iff, LinearEquiv.apply_symm_apply]; exact a.2
  have h := tensorActionApply_includeLeft A A (Bimodule.regular A.idHom) ⟨_, ha_opp⟩ b
  rw [LinearEquiv.apply_symm_apply] at h
  have hL : leftActionTotal A A (Bimodule.regular A.idHom).rightModule
      (Bimodule.regular A.idHom).leftAction.val a.1 b.1 = a.1 * regToTensorEquiv A b.1 :=
    (leftAction_val A A (Bimodule.regular A.idHom) n p a b).symm
  rw [hL] at h
  exact h

lemma regToTensor_right_smul (A : DifferentialGradedAlgebra.{0, 0} R)
    (c : A.A) (b : (toTensorModule A A (Bimodule.regular A.idHom)).M) :
    let Δ := toTensorModule A A (Bimodule.regular A.idHom)
    let _ := Δ.rmodule
    (op (GradedTensorProduct.of R (oppAlgebra A).grading A.grading
        ((1 : (oppAlgebra A).A) ⊗ₜ[R] c)) : (tensorAlgebra A A).Aᵐᵒᵖ) • b =
      (regToTensorEquiv A).symm (regToTensorEquiv A b * c) :=
  tensorActionApply_includeRight A A (Bimodule.regular A.idHom) c b

/-- Strict isomorphism of right `(A₁ ⊗_R A₂)`-modules
`M₁ ⊗_{A₁} (dgExtLeftBimodule A₁ M₂) ≅ dgExtModule M₁ M₂`. -/
def tensorObj_dgExtLeftBimodule_iso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    tensorObj (dgExtLeftBimodule A₁ M₂) M₁ ≅ dgExtModule M₁ M₂ := by
  let N := dgExtLeftBimodule A₁ M₂
  let Δ₁ := toTensorModule A₁ A₁ (Bimodule.regular A₁.idHom)
  let e := regToTensorEquiv A₁
  letI := (dgExtModule M₁ M₂).rmodule
  letI := (dgExtModule Δ₁ M₂).rmodule
  letI := N.rightModule.rmodule
  letI := (tensorObj N M₁).rmodule
  have hleft_act : ∀ (n p q : ℤ) (a : A₁.grading n) (b : Δ₁.grading p) (m₂ : M₂.grading q),
      leftActionTotal A₁ (tensorProduct A₁ A₂) N.rightModule N.leftAction.val a.1 (b.1 ⊗ₜ[R] m₂.1) =
        (e.symm (a.1 * e b.1) ⊗ₜ[R] m₂.1 : Δ₁.M ⊗[R] M₂.M) := by
    intro n p q a b m₂
    let K := restrictScalars (dgTensorAssocInv (oppAlgebra A₁) A₁ A₂) (dgExtModule Δ₁ M₂)
    have hmem : (b.1 ⊗ₜ[R] m₂.1 : Δ₁.M ⊗[R] M₂.M) ∈ (ofTensorRightModule A₁ (tensorProduct A₁ A₂) K).grading (p + q) :=
      dgExtTmul_mem Δ₁ M₂ b.2 m₂.2
    have h1 := ofTensorModule_leftAction_apply A₁ (tensorProduct A₁ A₂) K a ⟨b.1 ⊗ₜ[R] m₂.1, hmem⟩
    change leftActionTotal A₁ (tensorProduct A₁ A₂) (ofTensorRightModule A₁ (tensorProduct A₁ A₂) K)
      (ofTensorAction A₁ (tensorProduct A₁ A₂) K) a.1 (⟨b.1 ⊗ₜ[R] m₂.1, hmem⟩ : (ofTensorRightModule _ _ K).grading (p + q)).1 = _
    rw [h1]
    change (n * (p + q)).negOnePow • dgExtAct Δ₁ M₂
      ((dgTensorAssocInv (oppAlgebra A₁) A₁ A₂).toAlgebraHom
        (GradedTensorProduct.of R (oppAlgebra A₁).grading (tensorProduct A₁ A₂).grading
          ((opposite R A₁).equiv.symm a.1 ⊗ₜ[R] (1 : (tensorProduct A₁ A₂).A))))
      (b.1 ⊗ₜ[R] m₂.1) = _
    have h1eq : (1 : (tensorProduct A₁ A₂).A) =
        GradedTensorProduct.of R A₁.grading A₂.grading ((1 : A₁.A) ⊗ₜ[R] (1 : A₂.A)) := rfl
    rw [h1eq, dgTensorAssocInv_tmul]
    have ha_opp : (opposite R A₁).equiv.symm a.1 ∈ (oppAlgebra A₁).grading n := by
      rw [(opposite R A₁).mem_grading_iff, LinearEquiv.apply_symm_apply]; exact a.2
    have hta : GradedTensorProduct.of R (oppAlgebra A₁).grading A₁.grading
        ((opposite R A₁).equiv.symm a.1 ⊗ₜ[R] (1 : A₁.A)) ∈ (tensorAlgebra A₁ A₁).grading n := by
      simpa [add_zero] using tmul_mem_grading (oppAlgebra A₁) A₁ n 0 _ _ ha_opp SetLike.GradedOne.one_mem
    rw [dgExtAct_tmul Δ₁ M₂ ⟨_, hta⟩ (1 : A₂.A) b.1 m₂, regToTensor_left_smul A₁ a b,
      MulOpposite.op_one, one_smul, Units.smul_def, Units.smul_def,
      ← Int.cast_smul_eq_zsmul R, ← TensorProduct.smul_tmul', Int.cast_smul_eq_zsmul,
      smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add,
      ← Int.negOnePow_add]
    have hev : Even (n * (p + q) + n * q + n * p) := ⟨n * p + n * q, by ring⟩
    rw [Int.negOnePow_even _ hev, Units.val_one, one_zsmul]
  let actN : (tensorProduct A₁ A₂).A → (Δ₁.M ⊗[R] M₂.M) →ₗ[R] (Δ₁.M ⊗[R] M₂.M) :=
    fun c ↦ rightMulLin N.rightModule c
  have hright_act : ∀ (r : ℤ) (c₁ : A₁.grading r) (c₂ : A₂.A) (b : Δ₁.M) {q : ℤ} (m₂ : M₂.grading q),
      actN (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂)) (b ⊗ₜ[R] m₂.1) =
        ((r * q).negOnePow : ℤ) • (e.symm (e b * c₁.1) ⊗ₜ[R] (op c₂ • m₂.1) : Δ₁.M ⊗[R] M₂.M) := by
    intro r c₁ c₂ b q m₂
    have hstep := ofTensorRightModule_restrictScalars_smul
      (dgTensorAssocInv (oppAlgebra A₁) A₁ A₂) (dgExtModule Δ₁ M₂)
      (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂)) (b ⊗ₜ[R] m₂.1)
    rw [dgExtModule_rightMulLin_eq, dgTensorAssocInv_tmul] at hstep
    have hc₁' : GradedTensorProduct.of R (oppAlgebra A₁).grading A₁.grading ((1 : (oppAlgebra A₁).A) ⊗ₜ[R] c₁.1) ∈
        (tensorAlgebra A₁ A₁).grading r := by
      simpa [zero_add] using tmul_mem_grading (oppAlgebra A₁) A₁ 0 r _ _ SetLike.GradedOne.one_mem c₁.2
    rw [dgExtAct_tmul Δ₁ M₂ ⟨_, hc₁'⟩ c₂ b m₂, regToTensor_right_smul A₁ c₁.1 b] at hstep
    exact hstep
  let mulR : M₁.M →ₗ[R] (Δ₁.M ⊗[R] M₂.M) →ₗ[R] (M₁.M ⊗[R] M₂.M) :=
    { toFun := fun m₁ ↦ TensorProduct.lift
        { toFun := fun b ↦
            { toFun := fun m₂ ↦ (op (e b) • m₁) ⊗ₜ[R] m₂
              map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
              map_smul' := fun _ _ ↦ TensorProduct.tmul_smul _ _ _ }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            change (op (e (_ + _)) • m₁) ⊗ₜ[R] _ = (op (e _) • m₁) ⊗ₜ[R] _ + (op (e _) • m₁) ⊗ₜ[R] _
            rw [map_add, MulOpposite.op_add, add_smul, TensorProduct.add_tmul]
          map_smul' := fun r b ↦ LinearMap.ext fun m₂ ↦ by
            change (op (e (r • b)) • m₁) ⊗ₜ[R] m₂ = r • ((op (e b) • m₁) ⊗ₜ[R] m₂)
            rw [map_smul, MulOpposite.op_smul, M₁.isScalarTower.smul_assoc, TensorProduct.smul_tmul'] }
      map_add' := fun x₁ x₂ ↦ TensorProduct.ext' fun b m₂ ↦ by
        change (op (e b) • (x₁ + x₂)) ⊗ₜ[R] m₂ = (op (e b) • x₁) ⊗ₜ[R] m₂ + (op (e b) • x₂) ⊗ₜ[R] m₂
        rw [smul_add, TensorProduct.add_tmul]
      map_smul' := fun r m₁ ↦ TensorProduct.ext' fun b m₂ ↦ by
        change (op (e b) • (r • m₁)) ⊗ₜ[R] m₂ = r • ((op (e b) • m₁) ⊗ₜ[R] m₂)
        have h : op (e b) • (r • m₁) = r • (op (e b) • m₁) := (rightMulLin M₁ (e b)).map_smul r m₁
        rw [h, TensorProduct.smul_tmul'] }
  have hmulR : ∀ (m₁ : M₁.M) (b : Δ₁.M) (m₂ : M₂.M),
      mulR m₁ (b ⊗ₜ[R] m₂) = (op (e b) • m₁) ⊗ₜ[R] m₂ := fun _ _ _ ↦ rfl
  let bal : BalancedBilinearMap M₁ N (dgExtModule M₁ M₂) :=
    { toLinearMap := mulR
      map_grading := fun p q x y ↦ by
        have hy : (y.1 : Δ₁.M ⊗[R] M₂.M) ∈ dgExtGrading Δ₁ M₂ q := y.2
        refine Submodule.span_induction (p := fun z _ ↦ mulR x.1 z ∈ dgExtGrading M₁ M₂ (p + q))
          ?_ (by simp)
          (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
          (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hy
        rintro _ ⟨q₁, q₂, b, m₂, hb, hm₂, hq, rfl⟩
        rw [hmulR, show p + q = (p + q₁) + q₂ by omega]
        exact dgExtTmul_mem M₁ M₂ (M₁.smul_mem p q₁ x.1 (e b) x.2 ((regToTensorEquiv_mem A₁).mp hb)) hm₂
      map_d := fun p x y ↦ by
        suffices h : ∀ w : Δ₁.M ⊗[R] M₂.M,
            dgExtDifferential M₁ M₂ (mulR x.1 w) =
              mulR (M₁.d x.1) w + (p.negOnePow : ℤ) • mulR x.1 (dgExtDifferential Δ₁ M₂ w) from h y
        intro w
        induction w using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, smul_add, hu, hv]; abel
        | tmul b m₂ =>
          induction b using DirectSum.Decomposition.inductionOn Δ₁.grading with
          | zero => simp only [TensorProduct.zero_tmul, map_zero, smul_zero, add_zero]
          | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, smul_add, hu, hv]; abel
          | @homogeneous q₁ b =>
            have hbA : e b.1 ∈ A₁.grading q₁ := (regToTensorEquiv_mem A₁).mp b.2
            have hxb : op (e b.1) • x.1 ∈ M₁.grading (p + q₁) := M₁.smul_mem p q₁ x.1 (e b.1) x.2 hbA
            rw [hmulR, dgExtDifferential_tmul M₁ M₂ (p + q₁) ⟨_, hxb⟩ m₂,
              M₁.leibniz p q₁ x.1 (e b.1) x.2 hbA, hmulR,
              dgExtDifferential_tmul Δ₁ M₂ q₁ b m₂, map_add, map_zsmul, hmulR, hmulR,
              regToTensorEquiv_d]
            simp only [TensorProduct.add_tmul, TensorProduct.smul_tmul', ← Int.cast_smul_eq_zsmul R,
              smul_add, smul_smul, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
            abel
      balance := fun p q n x y a ↦ by
        have hlv := leftAction_val A₁ (tensorProduct A₁ A₂) N n q a y
        change mulR (op a.1 • x.1) y.1 = _
        rw [hlv]
        let leftA : (Δ₁.M ⊗[R] M₂.M) →ₗ[R] (Δ₁.M ⊗[R] M₂.M) :=
          leftActionTotal A₁ (tensorProduct A₁ A₂) N.rightModule N.leftAction.val a.1
        have hy : (y.1 : Δ₁.M ⊗[R] M₂.M) ∈ dgExtGrading Δ₁ M₂ q := y.2
        refine Submodule.span_induction
          (p := fun (z : Δ₁.M ⊗[R] M₂.M) _ ↦ mulR (op a.1 • x.1) z = mulR x.1 (leftA z))
          ?_ (by rw [map_zero, map_zero, map_zero])
          (fun u v _ _ hu hv ↦ by rw [(mulR _).map_add, leftA.map_add, (mulR _).map_add, hu, hv])
          (fun c u _ hu ↦ by rw [(mulR _).map_smul, leftA.map_smul, (mulR _).map_smul, hu]) hy
        rintro _ ⟨q₁, q₂, b, m₂, hb, hm₂, _, rfl⟩
        rw [show leftA (b ⊗ₜ[R] m₂) = e.symm (a.1 * e b) ⊗ₜ[R] m₂ from hleft_act n q₁ q₂ a ⟨b, hb⟩ ⟨m₂, hm₂⟩,
          hmulR, hmulR, LinearEquiv.apply_symm_apply, MulOpposite.op_mul, mul_smul]
      map_right := fun x y c ↦ by
        suffices h : ∀ w : Δ₁.M ⊗[R] M₂.M, mulR x (actN c w) = dgExtAct M₁ M₂ c (mulR x w) from h y
        intro w
        induction c using dgaTensor_induction A₁ A₂ with
        | hzero =>
          have h0 : actN 0 w = 0 := by
            let wN : N.rightModule.M := w
            change (op (0 : (tensorProduct A₁ A₂).A) : (tensorProduct A₁ A₂).Aᵐᵒᵖ) • wN = 0
            rw [MulOpposite.op_zero, zero_smul]
          rw [h0, map_zero, map_zero, LinearMap.zero_apply]
        | hadd c₁ c₂ h₁ h₂ =>
          have ha : actN (c₁ + c₂) w = actN c₁ w + actN c₂ w := by
            let wN : N.rightModule.M := w
            change (op (c₁ + c₂) : (tensorProduct A₁ A₂).Aᵐᵒᵖ) • wN =
              (op c₁ : (tensorProduct A₁ A₂).Aᵐᵒᵖ) • wN + (op c₂ : (tensorProduct A₁ A₂).Aᵐᵒᵖ) • wN
            rw [MulOpposite.op_add, add_smul]
          rw [ha, map_add, map_add, LinearMap.add_apply, h₁, h₂]
        | htmul r s c₁ c₂ =>
          induction w using TensorProduct.inductionOn with
          | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
          | tmul b m₂ =>
            induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
            | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
            | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hu, hv]
            | @homogeneous q₂ m₂ =>
              rw [hright_act r c₁ c₂.1 b m₂, map_zsmul, hmulR, hmulR, LinearEquiv.apply_symm_apply,
                dgExtAct_tmul M₁ M₂ c₁ c₂.1 (op (e b) • x) m₂, MulOpposite.op_mul, mul_smul] }
  let fwd : tensorObj N M₁ ⟶ dgExtModule M₁ M₂ := ((tensorDGFunctor N).universal M₁ _ bal).choose
  let pureAt : M₁.M →ₗ[R] (Δ₁.M ⊗[R] M₂.M) →ₗ[R] (tensorObj N M₁).M := (tensorPure N M₁).toLinearMap
  have hfwd : ∀ (m₁ : M₁.M) (y : Δ₁.M ⊗[R] M₂.M), fwd.toFun (pureAt m₁ y) = mulR m₁ y :=
    ((tensorDGFunctor N).universal M₁ _ bal).choose_spec.1
  let oneΔ : Δ₁.M := e.symm (1 : A₁.A)
  have honeΔ_mem : oneΔ ∈ Δ₁.grading 0 := regToTensorEquiv_symm_mem A₁ SetLike.GradedOne.one_mem
  let bwdLin : (M₁.M ⊗[R] M₂.M) →ₗ[R] (tensorObj N M₁).M :=
    TensorProduct.lift
      { toFun := fun m₁ ↦
          { toFun := fun m₂ ↦ pureAt m₁ (oneΔ ⊗ₜ[R] m₂)
            map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add, map_add]
            map_smul' := fun r _ ↦ by rw [TensorProduct.tmul_smul, map_smul]; rfl }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
          change pureAt (_ + _) (oneΔ ⊗ₜ[R] _) = pureAt _ (oneΔ ⊗ₜ[R] _) + pureAt _ (oneΔ ⊗ₜ[R] _)
          rw [map_add, LinearMap.add_apply]
        map_smul' := fun r _ ↦ LinearMap.ext fun _ ↦ by
          change pureAt (r • _) (oneΔ ⊗ₜ[R] _) = r • pureAt _ (oneΔ ⊗ₜ[R] _)
          rw [map_smul, LinearMap.smul_apply] }
  have hbwd_tmul : ∀ (m₁ : M₁.M) (m₂ : M₂.M), bwdLin (m₁ ⊗ₜ[R] m₂) = pureAt m₁ (oneΔ ⊗ₜ[R] m₂) := fun _ _ ↦ rfl
  let bwd : dgExtModule M₁ M₂ ⟶ tensorObj N M₁ :=
    { toFun := bwdLin
      map_smul := fun z c ↦ by
        suffices h : ∀ w : M₁.M ⊗[R] M₂.M,
            bwdLin (dgExtAct M₁ M₂ c w) = (op c : (tensorProduct A₁ A₂).Aᵐᵒᵖ) • bwdLin w from h z
        intro w
        induction c using dgaTensor_induction A₁ A₂ with
        | hzero => rw [map_zero, LinearMap.zero_apply, map_zero, MulOpposite.op_zero, zero_smul]
        | hadd c₁ c₂ h₁ h₂ =>
          rw [map_add, LinearMap.add_apply, map_add, MulOpposite.op_add, add_smul, h₁, h₂]
        | htmul r s c₁ c₂ =>
          induction w using TensorProduct.inductionOn with
          | add u v hu hv => rw [map_add, map_add, map_add, smul_add, hu, hv]
          | tmul m₁ m₂ =>
            induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
            | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, smul_zero]
            | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, map_add, smul_add, hu, hv]
            | @homogeneous p m₁ =>
              induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
              | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, smul_zero]
              | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, map_add, smul_add, hu, hv]
              | @homogeneous q m₂ =>
                rw [dgExtAct_tmul M₁ M₂ c₁ c₂.1 m₁.1 m₂, map_zsmul, hbwd_tmul, hbwd_tmul]
                have hR : pureAt m₁.1 (actN (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)) (oneΔ ⊗ₜ[R] m₂.1)) =
                    (op (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)) :
                      (tensorProduct A₁ A₂).Aᵐᵒᵖ) • pureAt m₁.1 (oneΔ ⊗ₜ[R] m₂.1) :=
                  (tensorPure N M₁).map_right m₁.1 (oneΔ ⊗ₜ[R] m₂.1)
                    (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1))
                rw [← hR, hright_act r c₁ c₂.1 oneΔ m₂, map_zsmul]
                congr 1
                have hm₂c : op c₂.1 • m₂.1 ∈ M₂.grading (q + s) := M₂.smul_mem q s m₂.1 c₂.1 m₂.2 c₂.2
                have h1m : (oneΔ ⊗ₜ[R] (op c₂.1 • m₂.1) : N.rightModule.M) ∈
                    N.rightModule.grading (0 + (q + s)) :=
                  dgExtTmul_mem Δ₁ M₂ honeΔ_mem hm₂c
                have hbal : pureAt (op c₁.1 • m₁.1) (oneΔ ⊗ₜ[R] (op c₂.1 • m₂.1)) =
                    pureAt m₁.1 (leftActionTotal A₁ (tensorProduct A₁ A₂) N.rightModule N.leftAction.val c₁.1
                      (oneΔ ⊗ₜ[R] (op c₂.1 • m₂.1))) := by
                  have hb := (tensorPure N M₁).balance p (0 + (q + s)) r m₁ ⟨_, h1m⟩ c₁
                  have hlv := leftAction_val A₁ (tensorProduct A₁ A₂) N r (0 + (q + s)) c₁ ⟨_, h1m⟩
                  rw [hlv] at hb
                  exact hb
                rw [hbal, hleft_act r 0 (q + s) c₁ ⟨oneΔ, honeΔ_mem⟩ ⟨_, hm₂c⟩,
                  LinearEquiv.apply_symm_apply, mul_one, one_mul]
      map_grading := fun n z hz ↦ by
        have hz' : (z : M₁.M ⊗[R] M₂.M) ∈ dgExtGrading M₁ M₂ n := hz
        refine Submodule.span_induction (p := fun w _ ↦ bwdLin w ∈ (tensorObj N M₁).grading n)
          ?_ (by simp)
          (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
          (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz'
        rintro _ ⟨p, q, m₁, m₂, hm₁, hm₂, hpq, rfl⟩
        rw [hbwd_tmul, ← hpq]
        have h1m : (oneΔ ⊗ₜ[R] m₂ : N.rightModule.M) ∈ N.rightModule.grading q := by
          have h := dgExtTmul_mem Δ₁ M₂ honeΔ_mem hm₂
          rwa [zero_add] at h
        exact (tensorPure N M₁).map_grading p q ⟨m₁, hm₁⟩ ⟨_, h1m⟩
      map_d := by
        change bwdLin.comp (dgExtDifferential M₁ M₂) = (tensorObj N M₁).d.comp bwdLin
        refine TensorProduct.ext' fun m₁ m₂ ↦ ?_
        induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
        | zero => simp only [TensorProduct.zero_tmul, map_zero]
        | add u v hu hv =>
          simp only [TensorProduct.add_tmul, LinearMap.comp_apply, map_add] at hu hv ⊢
          rw [hu, hv]
        | @homogeneous p m₁ =>
          change bwdLin (dgExtDifferential M₁ M₂ (m₁.1 ⊗ₜ[R] m₂)) =
            (tensorObj N M₁).d (bwdLin (m₁.1 ⊗ₜ[R] m₂))
          have hdP : (tensorObj N M₁).d (pureAt m₁.1 (oneΔ ⊗ₜ[R] m₂)) =
              pureAt (M₁.d m₁.1) (oneΔ ⊗ₜ[R] m₂) +
                (p.negOnePow : ℤ) • pureAt m₁.1 (dgExtDifferential Δ₁ M₂ (oneΔ ⊗ₜ[R] m₂)) :=
            (tensorPure N M₁).map_d p m₁ (oneΔ ⊗ₜ[R] m₂)
          rw [dgExtDifferential_tmul M₁ M₂ p m₁ m₂, map_add, map_zsmul, hbwd_tmul, hbwd_tmul,
            hbwd_tmul, hdP]
          congr 1; congr 1
          have hd1 : Δ₁.d oneΔ = 0 := e.injective (by rw [regToTensorEquiv_d, LinearEquiv.apply_symm_apply, map_zero]; exact dga_d_one A₁)
          rw [dgExtDifferential_tmul Δ₁ M₂ 0 ⟨oneΔ, honeΔ_mem⟩ m₂, hd1,
            TensorProduct.zero_tmul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul] }
  have hcomp_l : fwd ≫ bwd = 𝟙 (tensorObj N M₁) := by
    have hun := ((tensorDGFunctor N).universal M₁ (tensorObj N M₁) (tensorPure N M₁)).choose_spec.2
    have h1 : fwd ≫ bwd = ((tensorDGFunctor N).universal M₁ (tensorObj N M₁) (tensorPure N M₁)).choose := by
      refine hun (fwd ≫ bwd) fun m₁ y ↦ ?_
      suffices h : ∀ w : Δ₁.M ⊗[R] M₂.M, bwdLin (fwd.toFun (pureAt m₁ w)) = pureAt m₁ w from h y
      intro w
      rw [hfwd]
      induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
      | zero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]
      | add u v hu hv =>
        rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, hu, hv]
      | @homogeneous p m₁ =>
        induction w using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
        | tmul b m₂ =>
          induction b using DirectSum.Decomposition.inductionOn Δ₁.grading with
          | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
          | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, map_add, hu, hv]
          | @homogeneous r b =>
            induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
            | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
            | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, map_add, hu, hv]
            | @homogeneous q m₂ =>
              rw [hmulR, hbwd_tmul]
              have h1m : (oneΔ ⊗ₜ[R] m₂.1 : N.rightModule.M) ∈ N.rightModule.grading (0 + q) :=
                dgExtTmul_mem Δ₁ M₂ honeΔ_mem m₂.2
              have hbal : pureAt (op (e b.1) • m₁.1) (oneΔ ⊗ₜ[R] m₂.1) =
                  pureAt m₁.1 (leftActionTotal A₁ (tensorProduct A₁ A₂) N.rightModule N.leftAction.val (e b.1)
                    (oneΔ ⊗ₜ[R] m₂.1)) := by
                have hb := (tensorPure N M₁).balance p (0 + q) r m₁ ⟨_, h1m⟩ ⟨e b.1, (regToTensorEquiv_mem A₁).mp b.2⟩
                have hlv := leftAction_val A₁ (tensorProduct A₁ A₂) N r (0 + q)
                  ⟨e b.1, (regToTensorEquiv_mem A₁).mp b.2⟩ ⟨_, h1m⟩
                rw [hlv] at hb
                exact hb
              rw [hbal, hleft_act r 0 q ⟨e b.1, (regToTensorEquiv_mem A₁).mp b.2⟩ ⟨oneΔ, honeΔ_mem⟩ m₂,
                LinearEquiv.apply_symm_apply, mul_one, LinearEquiv.symm_apply_apply]
    have h2 : 𝟙 (tensorObj N M₁) =
        ((tensorDGFunctor N).universal M₁ (tensorObj N M₁) (tensorPure N M₁)).choose :=
      hun (𝟙 (tensorObj N M₁)) fun _ _ ↦ rfl
    exact h1.trans h2.symm
  have hcomp_r : bwd ≫ fwd = 𝟙 (dgExtModule M₁ M₂) := by
    apply DifferentialGradedModule.Hom.ext
    change fwd.toFun.comp bwdLin = LinearMap.id
    refine TensorProduct.ext' fun m₁ m₂ ↦ ?_
    change fwd.toFun (bwdLin (m₁ ⊗ₜ[R] m₂)) = m₁ ⊗ₜ[R] m₂
    rw [hbwd_tmul, hfwd, hmulR, LinearEquiv.apply_symm_apply, MulOpposite.op_one, one_smul]
  exact ⟨fwd, bwd, hcomp_l, hcomp_r⟩

lemma dgExtRightBimodule_left_act {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    {n p q : ℤ} (a : A₂.grading n) (m₁ : M₁.grading p)
    (b : (toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)).grading q) :
    leftActionTotal A₂ (tensorProduct A₁ A₂) (dgExtRightBimodule M₁ A₂).rightModule
        (dgExtRightBimodule M₁ A₂).leftAction.val a.1 (m₁.1 ⊗ₜ[R] b.1) =
      ((n * p).negOnePow : ℤ) • (m₁.1 ⊗ₜ[R] (regToTensorEquiv A₂).symm (a.1 * regToTensorEquiv A₂ b.1) :
        M₁.M ⊗[R] (toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)).M) := by
  let Δ₂ := toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)
  have hmem : (m₁.1 ⊗ₜ[R] b.1 : (dgExtModule M₁ Δ₂).M) ∈ (dgExtModule M₁ Δ₂).grading (p + q) :=
    dgExtTmul_mem M₁ Δ₂ m₁.2 b.2
  have hstep := ofTensorModule_restrictScalars_leftAction
    (leftOppSwapHom A₁ A₂) (dgExtModule M₁ Δ₂) a ⟨m₁.1 ⊗ₜ[R] b.1, hmem⟩
  rw [dgExtModule_rightMulLin_eq] at hstep
  have h1eq : (1 : (tensorProduct A₁ A₂).A) =
      GradedTensorProduct.of R A₁.grading A₂.grading ((1 : A₁.A) ⊗ₜ[R] (1 : A₂.A)) := rfl
  have ha_opp : (opposite R A₂).equiv.symm a.1 ∈ (oppAlgebra A₂).grading n := by
    rw [(opposite R A₂).mem_grading_iff, LinearEquiv.apply_symm_apply]; exact a.2
  have hsw : (leftOppSwapHom A₁ A₂).toAlgebraHom
      (GradedTensorProduct.of R (oppAlgebra A₂).grading (tensorProduct A₁ A₂).grading
        ((opposite R A₂).equiv.symm a.1 ⊗ₜ[R] (1 : (tensorProduct A₁ A₂).A))) =
      GradedTensorProduct.of R A₁.grading (tensorAlgebra A₂ A₂).grading
        ((1 : A₁.A) ⊗ₜ[R] GradedTensorProduct.of R (oppAlgebra A₂).grading A₂.grading
          ((opposite R A₂).equiv.symm a.1 ⊗ₜ[R] (1 : A₂.A))) := by
    unfold leftOppSwapHom
    simp only [DifferentialGradedAlgebra.Hom.comp_toAlgebraHom, AlgHom.comp_apply]
    rw [h1eq, dgTensorAssocInv_tmul, tensorHomPair_tmul,
      tensorSwap_tmul_hom (oppAlgebra A₂) A₁ ⟨_, ha_opp⟩ ⟨1, SetLike.GradedOne.one_mem⟩,
      mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, dgTensorAssoc_tmul]
    rfl
  rw [hsw, dgExtAct_tmul M₁ Δ₂ ⟨1, SetLike.GradedOne.one_mem⟩ _ m₁.1 b,
    regToTensor_left_smul A₂ a b, MulOpposite.op_one, one_smul, zero_mul, Int.negOnePow_zero,
    Units.val_one, one_zsmul, Units.smul_def] at hstep
  have hpull : (m₁.1 ⊗ₜ[R] (((n * q).negOnePow : ℤ) • (regToTensorEquiv A₂).symm (a.1 * regToTensorEquiv A₂ b.1)) :
      M₁.M ⊗[R] Δ₂.M) =
      ((n * q).negOnePow : ℤ) • (m₁.1 ⊗ₜ[R] (regToTensorEquiv A₂).symm (a.1 * regToTensorEquiv A₂ b.1)) := by
    rw [← Int.cast_smul_eq_zsmul R, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]
  have hsign : (n * (p + q) + n * q).negOnePow = (n * p).negOnePow := by
    rw [show n * (p + q) + n * q = n * p + 2 * (n * q) by ring, Int.negOnePow_add,
      Int.negOnePow_even (2 * (n * q)) ⟨n * q, by ring⟩, mul_one]
  refine hstep.trans ?_
  rw [hpull]
  change ((n * (p + q)).negOnePow : ℤ) • ((n * q).negOnePow : ℤ) •
      (m₁.1 ⊗ₜ[R] (regToTensorEquiv A₂).symm (a.1 * regToTensorEquiv A₂ b.1) : M₁.M ⊗[R] Δ₂.M) = _
  rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, hsign]

set_option maxRecDepth 2000 in
lemma dgExtRightBimodule_right_act {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    (r : ℤ) (c₁ : A₁.grading r) (c₂ : A₂.A) (m₁ : M₁.M) {q : ℤ}
    (b : (toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)).grading q) :
    rightMulLin (dgExtRightBimodule M₁ A₂).rightModule
        (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂))
        (m₁ ⊗ₜ[R] b.1) =
      ((r * q).negOnePow : ℤ) • ((op c₁.1 • m₁) ⊗ₜ[R] (regToTensorEquiv A₂).symm (regToTensorEquiv A₂ b.1 * c₂) :
        M₁.M ⊗[R] (toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)).M) := by
  let Δ₂ := toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)
  have hstep := ofTensorRightModule_restrictScalars_smul
    (leftOppSwapHom A₁ A₂) (dgExtModule M₁ Δ₂)
    (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂)) (m₁ ⊗ₜ[R] b.1)
  rw [dgExtModule_rightMulLin_eq] at hstep
  have hsw : (leftOppSwapHom A₁ A₂).toAlgebraHom
      (GradedTensorProduct.of R (oppAlgebra A₂).grading (tensorProduct A₁ A₂).grading
        ((1 : (oppAlgebra A₂).A) ⊗ₜ[R] GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂))) =
      GradedTensorProduct.of R A₁.grading (tensorAlgebra A₂ A₂).grading
        (c₁.1 ⊗ₜ[R] GradedTensorProduct.of R (oppAlgebra A₂).grading A₂.grading ((1 : (oppAlgebra A₂).A) ⊗ₜ[R] c₂)) := by
    unfold leftOppSwapHom
    simp only [DifferentialGradedAlgebra.Hom.comp_toAlgebraHom, AlgHom.comp_apply]
    rw [dgTensorAssocInv_tmul, tensorHomPair_tmul,
      tensorSwap_tmul_hom (oppAlgebra A₂) A₁ ⟨1, SetLike.GradedOne.one_mem⟩ c₁,
      zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, dgTensorAssoc_tmul]
    rfl
  rw [hsw, dgExtAct_tmul M₁ Δ₂ c₁ _ m₁ b, regToTensor_right_smul A₂ c₂ b.1] at hstep
  exact hstep

set_option maxRecDepth 2000 in
/-- Strict isomorphism of right `(A₁ ⊗_R A₂)`-modules
`M₂ ⊗_{A₂} (dgExtRightBimodule M₁ A₂) ≅ dgExtModule M₁ M₂`. -/
def tensorObj_dgExtRightBimodule_iso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    tensorObj (dgExtRightBimodule M₁ A₂) M₂ ≅ dgExtModule M₁ M₂ := by
  let N := dgExtRightBimodule M₁ A₂
  let Δ₂ := toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)
  let e := regToTensorEquiv A₂
  letI := (dgExtModule M₁ M₂).rmodule
  letI := (dgExtModule M₁ Δ₂).rmodule
  letI := N.rightModule.rmodule
  letI := (tensorObj N M₂).rmodule
  let actN : (tensorProduct A₁ A₂).A → (M₁.M ⊗[R] Δ₂.M) → (M₁.M ⊗[R] Δ₂.M) :=
    fun c w ↦ rightMulLin N.rightModule c w
  let mulAt (p : ℤ) : M₂.grading p →ₗ[R] (M₁.M ⊗[R] Δ₂.M) →ₗ[R] (M₁.M ⊗[R] M₂.M) :=
    { toFun := fun m₂ ↦ TensorProduct.lift
        { toFun := fun m₁ ↦
            { toFun := fun b ↦ (koszulPower M₁ p m₁) ⊗ₜ[R] (op (e b) • m₂.1)
              map_add' := fun _ _ ↦ by rw [map_add, MulOpposite.op_add, add_smul, TensorProduct.tmul_add]
              map_smul' := fun r b ↦ by
                simp only [RingHom.id_apply, map_smul, MulOpposite.op_smul, M₂.isScalarTower.smul_assoc,
                  TensorProduct.tmul_smul] }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun b ↦ by
            change (koszulPower M₁ p (x₁ + x₂)) ⊗ₜ[R] (op (e b) • m₂.1) =
              (koszulPower M₁ p x₁) ⊗ₜ[R] (op (e b) • m₂.1) + (koszulPower M₁ p x₂) ⊗ₜ[R] (op (e b) • m₂.1)
            rw [map_add, TensorProduct.add_tmul]
          map_smul' := fun r x ↦ LinearMap.ext fun b ↦ by
            change (koszulPower M₁ p (r • x)) ⊗ₜ[R] (op (e b) • m₂.1) =
              r • ((koszulPower M₁ p x) ⊗ₜ[R] (op (e b) • m₂.1))
            rw [map_smul, ← TensorProduct.smul_tmul'] }
      map_add' := fun x₁ x₂ ↦ TensorProduct.ext' fun m₁ b ↦ by
        change (koszulPower M₁ p m₁) ⊗ₜ[R] (op (e b) • (x₁.1 + x₂.1)) =
          (koszulPower M₁ p m₁) ⊗ₜ[R] (op (e b) • x₁.1) + (koszulPower M₁ p m₁) ⊗ₜ[R] (op (e b) • x₂.1)
        rw [smul_add, TensorProduct.tmul_add]
      map_smul' := fun r x ↦ TensorProduct.ext' fun m₁ b ↦ by
        change (koszulPower M₁ p m₁) ⊗ₜ[R] (op (e b) • (r • x.1)) =
          r • ((koszulPower M₁ p m₁) ⊗ₜ[R] (op (e b) • x.1))
        have h : op (e b) • (r • x.1) = r • (op (e b) • x.1) := (rightMulLin M₂ (e b)).map_smul r x.1
        rw [h, TensorProduct.tmul_smul] }
  let mulR : M₂.M →ₗ[R] (M₁.M ⊗[R] Δ₂.M) →ₗ[R] (M₁.M ⊗[R] M₂.M) :=
    (DirectSum.toModule R ℤ _ mulAt) ∘ₗ (DirectSum.decomposeLinearEquiv M₂.grading).toLinearMap
  have hmulR : ∀ {p s : ℤ} (m₂ : M₂.grading p) (m₁ : M₁.grading s) (b : Δ₂.M),
      mulR m₂.1 (m₁.1 ⊗ₜ[R] b) = ((p * s).negOnePow : ℤ) • (m₁.1 ⊗ₜ[R] (op (e b) • m₂.1)) := by
    intro p s m₂ m₁ b
    simp only [mulR, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof, mulAt, LinearMap.coe_mk,
      AddHom.coe_mk, TensorProduct.lift.tmul, koszulPower_apply_coe,
      ← Int.cast_smul_eq_zsmul R, ← TensorProduct.smul_tmul']
  let bal : BalancedBilinearMap M₂ N (dgExtModule M₁ M₂) :=
    { toLinearMap := mulR
      map_grading := fun p q x y ↦ by
        have hy : (y.1 : M₁.M ⊗[R] Δ₂.M) ∈ dgExtGrading M₁ Δ₂ q := y.2
        refine Submodule.span_induction (p := fun z _ ↦ mulR x.1 z ∈ dgExtGrading M₁ M₂ (p + q))
          ?_ (by simp)
          (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
          (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hy
        rintro _ ⟨q₁, q₂, m₁, b, hm₁, hb, hq, rfl⟩
        rw [hmulR x ⟨m₁, hm₁⟩ b, ← Int.cast_smul_eq_zsmul R, show p + q = q₁ + (p + q₂) by omega]
        exact Submodule.smul_mem _ _ (dgExtTmul_mem M₁ M₂ hm₁ (M₂.smul_mem p q₂ x.1 (e b) x.2 ((regToTensorEquiv_mem A₂).mp hb)))
      map_d := fun p x y ↦ by
        suffices h : ∀ w : M₁.M ⊗[R] Δ₂.M,
            dgExtDifferential M₁ M₂ (mulR x.1 w) =
              mulR (M₂.d x.1) w + (p.negOnePow : ℤ) • mulR x.1 (dgExtDifferential M₁ Δ₂ w) from h y
        intro w
        induction w using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, smul_add, hu, hv]; abel
        | tmul m₁ b =>
          induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
          | zero => simp only [TensorProduct.zero_tmul, map_zero, smul_zero, add_zero]
          | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, smul_add, hu, hv]; abel
          | @homogeneous q₁ m₁ =>
            induction b using DirectSum.Decomposition.inductionOn Δ₂.grading with
            | zero => simp only [TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]
            | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, smul_add, hu, hv]; abel
            | @homogeneous q₂ b =>
              have hdx : M₂.d x.1 ∈ M₂.grading (p + 1) := M₂.d_mem p x.1 x.2
              have hdm₁ : M₁.d m₁.1 ∈ M₁.grading (q₁ + 1) := M₁.d_mem q₁ m₁.1 m₁.2
              have hbA : e b.1 ∈ A₂.grading q₂ := (regToTensorEquiv_mem A₂).mp b.2
              rw [hmulR x m₁ b.1, map_zsmul, dgExtDifferential_tmul M₁ M₂ q₁ m₁ (op (e b.1) • x.1),
                M₂.leibniz p q₂ x.1 (e b.1) x.2 hbA, hmulR ⟨_, hdx⟩ m₁ b.1,
                dgExtDifferential_tmul M₁ Δ₂ q₁ m₁ b.1, map_add, map_zsmul,
                hmulR x ⟨_, hdm₁⟩ b.1, hmulR x m₁ (Δ₂.d b.1), regToTensorEquiv_d]
              simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul R,
                smul_add, smul_smul, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
              have h1 : (p * q₁).negOnePow = (p + p * (q₁ + 1)).negOnePow := by
                symm; rw [show p + p * (q₁ + 1) = p * q₁ + 2 * p by ring, Int.negOnePow_add,
                  Int.negOnePow_even (2 * p) ⟨p, by ring⟩, mul_one]
              have h2 : (p * q₁ + q₁).negOnePow = ((p + 1) * q₁).negOnePow := by
                congr 1; ring
              have h3 : (p * q₁ + q₁ + p).negOnePow = (p + (q₁ + p * q₁)).negOnePow := by
                congr 1; ring
              rw [h1, h2]
              have h3' : (p * q₁ + (q₁ + p)).negOnePow = (p + (q₁ + p * q₁)).negOnePow := by congr 1; ring
              rw [h3']; abel
      balance := fun p q n x y a ↦ by
        have hlv := leftAction_val A₂ (tensorProduct A₁ A₂) N n q a y
        have hxa : op a.1 • x.1 ∈ M₂.grading (p + n) := M₂.smul_mem p n x.1 a.1 x.2 a.2
        change mulR (op a.1 • x.1) y.1 = _
        rw [hlv]
        let leftA : (M₁.M ⊗[R] Δ₂.M) →ₗ[R] (M₁.M ⊗[R] Δ₂.M) :=
          leftActionTotal A₂ (tensorProduct A₁ A₂) N.rightModule N.leftAction.val a.1
        have hy : (y.1 : M₁.M ⊗[R] Δ₂.M) ∈ dgExtGrading M₁ Δ₂ q := y.2
        refine Submodule.span_induction
          (p := fun (z : M₁.M ⊗[R] Δ₂.M) _ ↦ mulR (op a.1 • x.1) z = mulR x.1 (leftA z))
          ?_ (by rw [map_zero, map_zero, map_zero])
          (fun u v _ _ hu hv ↦ by rw [(mulR _).map_add, leftA.map_add, (mulR _).map_add, hu, hv])
          (fun c u _ hu ↦ by rw [(mulR _).map_smul, leftA.map_smul, (mulR _).map_smul, hu]) hy
        rintro _ ⟨q₁, q₂, m₁, b, hm₁, hb, _, rfl⟩
        rw [show leftA (m₁ ⊗ₜ[R] b) = ((n * q₁).negOnePow : ℤ) • (m₁ ⊗ₜ[R] e.symm (a.1 * e b)) from
            dgExtRightBimodule_left_act M₁ a ⟨m₁, hm₁⟩ ⟨b, hb⟩,
          map_zsmul, hmulR ⟨_, hxa⟩ ⟨m₁, hm₁⟩ b, hmulR x ⟨m₁, hm₁⟩ (e.symm (a.1 * e b)),
          LinearEquiv.apply_symm_apply, smul_smul, ← MulOpposite.op_mul, smul_smul,
          ← Units.val_mul, ← Int.negOnePow_add,
          show (p + n) * q₁ = n * q₁ + p * q₁ by ring]
      map_right := fun x y c ↦ by
        suffices h : ∀ w : M₁.M ⊗[R] Δ₂.M, mulR x (actN c w) = dgExtAct M₁ M₂ c (mulR x w) from h y
        intro w
        induction c using dgaTensor_induction A₁ A₂ with
        | hzero =>
          have h0 : actN 0 w = 0 := by
            let wN : N.rightModule.M := w
            change (op (0 : (tensorProduct A₁ A₂).A) : (tensorProduct A₁ A₂).Aᵐᵒᵖ) • wN = 0
            rw [MulOpposite.op_zero, zero_smul]
          rw [h0, map_zero, map_zero, LinearMap.zero_apply]
        | hadd c₁ c₂ h₁ h₂ =>
          have ha : actN (c₁ + c₂) w = actN c₁ w + actN c₂ w := by
            let wN : N.rightModule.M := w
            change (op (c₁ + c₂) : (tensorProduct A₁ A₂).Aᵐᵒᵖ) • wN =
              (op c₁ : (tensorProduct A₁ A₂).Aᵐᵒᵖ) • wN + (op c₂ : (tensorProduct A₁ A₂).Aᵐᵒᵖ) • wN
            rw [MulOpposite.op_add, add_smul]
          rw [ha, map_add, map_add, LinearMap.add_apply, h₁, h₂]
        | htmul r s c₁ c₂ =>
          induction x using DirectSum.Decomposition.inductionOn M₂.grading with
          | zero => rw [map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
          | add u v hu hv =>
            rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hu, hv]
          | @homogeneous p x =>
            induction w using TensorProduct.inductionOn with
            | add u v hu hv =>
              have hadd_act : actN (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)) (u + v) =
                  actN (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)) u +
                  actN (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)) v :=
                (rightMulLin N.rightModule _).map_add u v
              rw [hadd_act, map_add, map_add, map_add, hu, hv]
            | tmul m₁ b =>
              induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
              | zero =>
                have hz_act : actN (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)) (0 : M₁.M ⊗[R] Δ₂.M) = 0 :=
                  (rightMulLin N.rightModule _).map_zero
                rw [TensorProduct.zero_tmul, hz_act, map_zero, map_zero]
              | add u v hu hv =>
                have hadd_act : actN (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)) (u ⊗ₜ[R] b + v ⊗ₜ[R] b) =
                    actN (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)) (u ⊗ₜ[R] b) +
                    actN (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)) (v ⊗ₜ[R] b) :=
                  (rightMulLin N.rightModule _).map_add (u ⊗ₜ[R] b) (v ⊗ₜ[R] b)
                rw [TensorProduct.add_tmul, hadd_act, map_add, map_add, map_add, hu, hv]
              | @homogeneous q₁ m₁ =>
                induction b using DirectSum.Decomposition.inductionOn Δ₂.grading with
                | zero =>
                  have hz_act : actN (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)) (0 : M₁.M ⊗[R] Δ₂.M) = 0 :=
                    (rightMulLin N.rightModule _).map_zero
                  rw [TensorProduct.tmul_zero, hz_act, map_zero, map_zero]
                | add u v hu hv =>
                  have hadd_act : actN (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)) (m₁.1 ⊗ₜ[R] u + m₁.1 ⊗ₜ[R] v) =
                      actN (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)) (m₁.1 ⊗ₜ[R] u) +
                      actN (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)) (m₁.1 ⊗ₜ[R] v) :=
                    (rightMulLin N.rightModule _).map_add (m₁.1 ⊗ₜ[R] u) (m₁.1 ⊗ₜ[R] v)
                  rw [TensorProduct.tmul_add, hadd_act, map_add, map_add, map_add, hu, hv]
                | @homogeneous q₂ b =>
                  have hm₁c : op c₁.1 • m₁.1 ∈ M₁.grading (q₁ + r) := M₁.smul_mem q₁ r m₁.1 c₁.1 m₁.2 c₁.2
                  have hxb : op (e b.1) • x.1 ∈ M₂.grading (p + q₂) :=
                    M₂.smul_mem p q₂ x.1 (e b.1) x.2 ((regToTensorEquiv_mem A₂).mp b.2)
                  dsimp only [actN]
                  rw [dgExtRightBimodule_right_act M₁ r c₁ c₂.1 m₁.1 b,
                    map_zsmul, hmulR x ⟨_, hm₁c⟩ (e.symm (e b.1 * c₂.1)), LinearEquiv.apply_symm_apply,
                    hmulR x m₁ b.1, map_zsmul, dgExtAct_tmul M₁ M₂ c₁ c₂.1 m₁.1 ⟨_, hxb⟩,
                    smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add,
                    ← Int.negOnePow_add, MulOpposite.op_mul, mul_smul,
                    show r * q₂ + p * (q₁ + r) = p * q₁ + r * (p + q₂) by ring] }
  let fwd : tensorObj N M₂ ⟶ dgExtModule M₁ M₂ := ((tensorDGFunctor N).universal M₂ _ bal).choose
  let pureAt : M₂.M →ₗ[R] (M₁.M ⊗[R] Δ₂.M) →ₗ[R] (tensorObj N M₂).M := (tensorPure N M₂).toLinearMap
  have hfwd : ∀ (m₂ : M₂.M) (y : M₁.M ⊗[R] Δ₂.M), fwd.toFun (pureAt m₂ y) = mulR m₂ y :=
    ((tensorDGFunctor N).universal M₂ _ bal).choose_spec.1
  let oneΔ : Δ₂.M := e.symm (1 : A₂.A)
  have honeΔ_mem : oneΔ ∈ Δ₂.grading 0 := regToTensorEquiv_symm_mem A₂ SetLike.GradedOne.one_mem
  let bwdAt (q₁ : ℤ) : M₁.grading q₁ →ₗ[R] M₂.M →ₗ[R] (tensorObj N M₂).M :=
    { toFun := fun m₁ ↦
        { toFun := fun m₂ ↦ pureAt (koszulPower M₂ q₁ m₂) (m₁.1 ⊗ₜ[R] oneΔ)
          map_add' := fun _ _ ↦ by
            change pureAt (koszulPower M₂ q₁ (_ + _)) _ =
              pureAt (koszulPower M₂ q₁ _) _ + pureAt (koszulPower M₂ q₁ _) _
            rw [map_add, map_add, LinearMap.add_apply]
          map_smul' := fun r _ ↦ by
            change pureAt (koszulPower M₂ q₁ (r • _)) _ = r • pureAt (koszulPower M₂ q₁ _) _
            rw [map_smul, map_smul, LinearMap.smul_apply] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun m₂ ↦ by
        change pureAt (koszulPower M₂ q₁ m₂) ((x₁.1 + x₂.1) ⊗ₜ[R] oneΔ) =
          pureAt (koszulPower M₂ q₁ m₂) (x₁.1 ⊗ₜ[R] oneΔ) + pureAt (koszulPower M₂ q₁ m₂) (x₂.1 ⊗ₜ[R] oneΔ)
        rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun r x ↦ LinearMap.ext fun m₂ ↦ by
        change pureAt (koszulPower M₂ q₁ m₂) ((r • x.1) ⊗ₜ[R] oneΔ) =
          r • pureAt (koszulPower M₂ q₁ m₂) (x.1 ⊗ₜ[R] oneΔ)
        rw [← TensorProduct.smul_tmul', map_smul] }
  let bwdLin : (M₁.M ⊗[R] M₂.M) →ₗ[R] (tensorObj N M₂).M :=
    TensorProduct.lift ((DirectSum.toModule R ℤ _ bwdAt) ∘ₗ (DirectSum.decomposeLinearEquiv M₁.grading).toLinearMap)
  have hbwd_tmul : ∀ {q₁ p : ℤ} (m₁ : M₁.grading q₁) (m₂ : M₂.grading p),
      bwdLin (m₁.1 ⊗ₜ[R] m₂.1) = ((p * q₁).negOnePow : ℤ) • pureAt m₂.1 (m₁.1 ⊗ₜ[R] oneΔ) := by
    intro q₁ p m₁ m₂
    simp only [bwdLin, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof, bwdAt, LinearMap.coe_mk,
      AddHom.coe_mk, koszulPower_apply_coe, mul_comm q₁ p, map_zsmul, LinearMap.smul_apply]
  let bwd : dgExtModule M₁ M₂ ⟶ tensorObj N M₂ :=
    { toFun := bwdLin
      map_smul := fun z c ↦ by
        suffices h : ∀ w : M₁.M ⊗[R] M₂.M,
            bwdLin (dgExtAct M₁ M₂ c w) = (op c : (tensorProduct A₁ A₂).Aᵐᵒᵖ) • bwdLin w from h z
        intro w
        induction c using dgaTensor_induction A₁ A₂ with
        | hzero => rw [map_zero, LinearMap.zero_apply, map_zero, MulOpposite.op_zero, zero_smul]
        | hadd c₁ c₂ h₁ h₂ =>
          rw [map_add, LinearMap.add_apply, map_add, MulOpposite.op_add, add_smul, h₁, h₂]
        | htmul r s c₁ c₂ =>
          induction w using TensorProduct.inductionOn with
          | add u v hu hv => rw [map_add, map_add, map_add, smul_add, hu, hv]
          | tmul m₁ m₂ =>
            induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
            | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, smul_zero]
            | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, map_add, smul_add, hu, hv]
            | @homogeneous q₁ m₁ =>
              induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
              | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, smul_zero]
              | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, map_add, smul_add, hu, hv]
              | @homogeneous p m₂ =>
                have hm₁c : op c₁.1 • m₁.1 ∈ M₁.grading (q₁ + r) := M₁.smul_mem q₁ r m₁.1 c₁.1 m₁.2 c₁.2
                have hm₂c : op c₂.1 • m₂.1 ∈ M₂.grading (p + s) := M₂.smul_mem p s m₂.1 c₂.1 m₂.2 c₂.2
                rw [dgExtAct_tmul M₁ M₂ c₁ c₂.1 m₁.1 m₂, map_zsmul,
                  hbwd_tmul ⟨_, hm₁c⟩ ⟨_, hm₂c⟩, hbwd_tmul m₁ m₂, smul_comm _ ((p * q₁).negOnePow : ℤ) _]
                have hR := tensorPure_map_right_rightMulLin N M₂ m₂.1 (m₁.1 ⊗ₜ[R] oneΔ)
                  (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1))
                have hact_r := dgExtRightBimodule_right_act M₁ r c₁ c₂.1 m₁.1 ⟨oneΔ, honeΔ_mem⟩
                change ((r * p).negOnePow : ℤ) • (((p + s) * (q₁ + r)).negOnePow : ℤ) •
                    pureAt (op c₂.1 • m₂.1) ((op c₁.1 • m₁.1) ⊗ₜ[R] oneΔ) =
                  ((p * q₁).negOnePow : ℤ) • rightMulLin (tensorObj N M₂)
                    (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1))
                    ((tensorPure N M₂).toLinearMap m₂.1 (m₁.1 ⊗ₜ[R] oneΔ))
                rw [← hR, hact_r,
                  mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, LinearEquiv.apply_symm_apply, one_mul]
                have hm1_1 : (op c₁.1 • m₁.1 ⊗ₜ[R] oneΔ : N.rightModule.M) ∈
                    N.rightModule.grading ((q₁ + r) + 0) :=
                  dgExtTmul_mem M₁ Δ₂ hm₁c honeΔ_mem
                have hbal : pureAt (op c₂.1 • m₂.1) ((op c₁.1 • m₁.1) ⊗ₜ[R] oneΔ) =
                    pureAt m₂.1 (leftActionTotal A₂ (tensorProduct A₁ A₂) N.rightModule N.leftAction.val c₂.1
                      ((op c₁.1 • m₁.1) ⊗ₜ[R] oneΔ)) := by
                  have hb := (tensorPure N M₂).balance p ((q₁ + r) + 0) s m₂ ⟨_, hm1_1⟩ c₂
                  have hlv := leftAction_val A₂ (tensorProduct A₁ A₂) N s ((q₁ + r) + 0) c₂ ⟨_, hm1_1⟩
                  rw [hlv] at hb
                  exact hb
                rw [hbal, dgExtRightBimodule_left_act M₁ c₂ ⟨_, hm₁c⟩ ⟨oneΔ, honeΔ_mem⟩,
                  LinearEquiv.apply_symm_apply, mul_one, map_zsmul, smul_smul, smul_smul,
                  ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
                have hsign : (r * p + (p + s) * (q₁ + r) + s * (q₁ + r)).negOnePow = (p * q₁).negOnePow := by
                  rw [show r * p + (p + s) * (q₁ + r) + s * (q₁ + r) = p * q₁ + 2 * (p * r + s * (q₁ + r)) by ring,
                    Int.negOnePow_add, Int.negOnePow_even (2 * (p * r + s * (q₁ + r))) ⟨p * r + s * (q₁ + r), by ring⟩,
                    mul_one]
                exact congrArg (fun k : ℤ ↦ k • pureAt m₂.1 ((op c₁.1 • m₁.1) ⊗ₜ[R] e.symm c₂.1))
                  (congrArg Units.val hsign)
      map_grading := fun n z hz ↦ by
        have hz' : (z : M₁.M ⊗[R] M₂.M) ∈ dgExtGrading M₁ M₂ n := hz
        refine Submodule.span_induction (p := fun w _ ↦ bwdLin w ∈ (tensorObj N M₂).grading n)
          ?_ (by simp)
          (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
          (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz'
        rintro _ ⟨q₁, p, m₁, m₂, hm₁, hm₂, hpq, rfl⟩
        rw [hbwd_tmul ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩, ← Int.cast_smul_eq_zsmul R, show n = p + q₁ by omega]
        have hm1 : (m₁ ⊗ₜ[R] oneΔ : N.rightModule.M) ∈ N.rightModule.grading q₁ := by
          have h := dgExtTmul_mem M₁ Δ₂ hm₁ honeΔ_mem
          rwa [add_zero] at h
        exact Submodule.smul_mem _ _ ((tensorPure N M₂).map_grading p q₁ ⟨m₂, hm₂⟩ ⟨_, hm1⟩)
      map_d := by
        change bwdLin.comp (dgExtDifferential M₁ M₂) = (tensorObj N M₂).d.comp bwdLin
        refine TensorProduct.ext' fun m₁ m₂ ↦ ?_
        induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
        | zero => simp only [TensorProduct.zero_tmul, map_zero]
        | add u v hu hv =>
          simp only [TensorProduct.add_tmul, LinearMap.comp_apply, map_add] at hu hv ⊢
          rw [hu, hv]
        | @homogeneous q₁ m₁ =>
          induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
          | zero => simp only [TensorProduct.tmul_zero, map_zero]
          | add u v hu hv =>
            simp only [TensorProduct.tmul_add, LinearMap.comp_apply, map_add] at hu hv ⊢
            rw [hu, hv]
          | @homogeneous p m₂ =>
            have hdm₁ : M₁.d m₁.1 ∈ M₁.grading (q₁ + 1) := M₁.d_mem q₁ m₁.1 m₁.2
            have hdm₂ : M₂.d m₂.1 ∈ M₂.grading (p + 1) := M₂.d_mem p m₂.1 m₂.2
            change bwdLin (dgExtDifferential M₁ M₂ (m₁.1 ⊗ₜ[R] m₂.1)) =
              (tensorObj N M₂).d (bwdLin (m₁.1 ⊗ₜ[R] m₂.1))
            have hdP : (tensorObj N M₂).d (pureAt m₂.1 (m₁.1 ⊗ₜ[R] oneΔ)) =
                pureAt (M₂.d m₂.1) (m₁.1 ⊗ₜ[R] oneΔ) +
                  (p.negOnePow : ℤ) • pureAt m₂.1 (dgExtDifferential M₁ Δ₂ (m₁.1 ⊗ₜ[R] oneΔ)) :=
              (tensorPure N M₂).map_d p m₂ (m₁.1 ⊗ₜ[R] oneΔ)
            rw [dgExtDifferential_tmul M₁ M₂ q₁ m₁ m₂.1, map_add, map_zsmul,
              hbwd_tmul ⟨_, hdm₁⟩ m₂, hbwd_tmul m₁ ⟨_, hdm₂⟩, hbwd_tmul m₁ m₂, map_zsmul, hdP]
            have hd1 : Δ₂.d oneΔ = 0 := e.injective (by rw [regToTensorEquiv_d, LinearEquiv.apply_symm_apply, map_zero]; exact dga_d_one A₂)
            have hdN : dgExtDifferential M₁ Δ₂ (m₁.1 ⊗ₜ[R] oneΔ) = M₁.d m₁.1 ⊗ₜ[R] oneΔ := by
              rw [dgExtDifferential_tmul M₁ Δ₂ q₁ m₁ oneΔ, hd1,
                TensorProduct.tmul_zero, smul_zero, add_zero]
            rw [hdN, smul_add, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
              ← Int.negOnePow_add, ← Int.negOnePow_add]
            have h1 : (p * (q₁ + 1)).negOnePow = (p * q₁ + p).negOnePow := by congr 1; ring
            have h2 : (q₁ + (p + 1) * q₁).negOnePow = (p * q₁).negOnePow := by
              rw [show q₁ + (p + 1) * q₁ = p * q₁ + 2 * q₁ by ring, Int.negOnePow_add,
                Int.negOnePow_even (2 * q₁) ⟨q₁, by ring⟩, mul_one]
            rw [h1, h2]; abel }
  have hcomp_l : fwd ≫ bwd = 𝟙 (tensorObj N M₂) := by
    have hun := ((tensorDGFunctor N).universal M₂ (tensorObj N M₂) (tensorPure N M₂)).choose_spec.2
    have h1 : fwd ≫ bwd = ((tensorDGFunctor N).universal M₂ (tensorObj N M₂) (tensorPure N M₂)).choose := by
      refine hun (fwd ≫ bwd) fun m₂ y ↦ ?_
      suffices h : ∀ w : M₁.M ⊗[R] Δ₂.M, bwdLin (fwd.toFun (pureAt m₂ w)) = pureAt m₂ w from h y
      intro w
      rw [hfwd]
      induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
      | zero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]
      | add u v hu hv =>
        rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, hu, hv]
      | @homogeneous p m₂ =>
        induction w using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
        | tmul m₁ b =>
          induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
          | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
          | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, map_add, hu, hv]
          | @homogeneous q₁ m₁ =>
            induction b using DirectSum.Decomposition.inductionOn Δ₂.grading with
            | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
            | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, map_add, hu, hv]
            | @homogeneous r b =>
              have hbA : e b.1 ∈ A₂.grading r := (regToTensorEquiv_mem A₂).mp b.2
              have hm₂b : op (e b.1) • m₂.1 ∈ M₂.grading (p + r) := M₂.smul_mem p r m₂.1 (e b.1) m₂.2 hbA
              rw [hmulR m₂ m₁ b.1, map_zsmul, hbwd_tmul m₁ ⟨_, hm₂b⟩]
              have hm1_1 : (m₁.1 ⊗ₜ[R] oneΔ : N.rightModule.M) ∈ N.rightModule.grading (q₁ + 0) :=
                dgExtTmul_mem M₁ Δ₂ m₁.2 honeΔ_mem
              have hbal : pureAt (op (e b.1) • m₂.1) (m₁.1 ⊗ₜ[R] oneΔ) =
                  pureAt m₂.1 (leftActionTotal A₂ (tensorProduct A₁ A₂) N.rightModule N.leftAction.val (e b.1)
                    (m₁.1 ⊗ₜ[R] oneΔ)) := by
                have hb := (tensorPure N M₂).balance p (q₁ + 0) r m₂ ⟨_, hm1_1⟩ ⟨e b.1, hbA⟩
                have hlv := leftAction_val A₂ (tensorProduct A₁ A₂) N r (q₁ + 0) ⟨e b.1, hbA⟩ ⟨_, hm1_1⟩
                rw [hlv] at hb
                exact hb
              rw [hbal, dgExtRightBimodule_left_act M₁ ⟨e b.1, hbA⟩ m₁ ⟨oneΔ, honeΔ_mem⟩,
                LinearEquiv.apply_symm_apply, mul_one, LinearEquiv.symm_apply_apply, map_zsmul,
                smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
                ← Int.negOnePow_add, ← Int.negOnePow_add]
              have hev : Even (p * q₁ + (p + r) * q₁ + r * q₁) := ⟨(p + r) * q₁, by ring⟩
              rw [Int.negOnePow_even _ hev, Units.val_one, one_zsmul]
    have h2 : 𝟙 (tensorObj N M₂) =
        ((tensorDGFunctor N).universal M₂ (tensorObj N M₂) (tensorPure N M₂)).choose :=
      hun (𝟙 (tensorObj N M₂)) fun _ _ ↦ rfl
    exact h1.trans h2.symm
  have hcomp_r : bwd ≫ fwd = 𝟙 (dgExtModule M₁ M₂) := by
    apply DifferentialGradedModule.Hom.ext
    let fwdL : (tensorObj N M₂).M →ₗ[R] (M₁.M ⊗[R] M₂.M) := fwd.toFun
    change fwdL.comp bwdLin = LinearMap.id
    refine TensorProduct.ext' fun m₁ m₂ ↦ ?_
    change fwdL (bwdLin (m₁ ⊗ₜ[R] m₂)) = m₁ ⊗ₜ[R] m₂
    induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
    | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
    | @homogeneous q₁ m₁ =>
      induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
      | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
      | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
      | @homogeneous p m₂ =>
        rw [hbwd_tmul m₁ m₂, map_zsmul, show fwdL (pureAt m₂.1 (m₁.1 ⊗ₜ[R] oneΔ)) = _ from hfwd m₂.1 _,
          hmulR m₂ m₁ oneΔ, LinearEquiv.apply_symm_apply, MulOpposite.op_one, one_smul, smul_smul,
          ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _),
          Units.val_one, one_zsmul]
  exact ⟨fwd, bwd, hcomp_l, hcomp_r⟩

/-- On any left-orthogonal (K-projective) `M₁`, `(dgExtLeftFunctor A₁ M₂).obj (QD M₁) ≅ QD (M₁ ⊠ M₂)`. -/
def derivedTensor_dgExtLeftBimodule_iso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {M₁ : DifferentialGradedModule.{0, 0, 0} A₁}
    (hM₁ : (acyclic' A₁).leftOrthogonal ((toHomotopyCategory A₁).obj M₁))
    (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    (dgExtLeftFunctor A₁ M₂).obj ((toDerivedCategory' A₁).obj M₁) ≅
      (toDerivedCategory' (tensorProduct A₁ A₂)).obj (dgExtModule M₁ M₂) :=
  let N := dgExtLeftBimodule A₁ M₂
  haveI : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A₁).obj M₁)) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N _ hM₁
  asIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A₁).obj M₁)) ≪≫
    (quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.mapIso
      ((tensorCompFunctor_quotient N).symm.app M₁) ≪≫
    (toDerivedCategory' (tensorProduct A₁ A₂)).mapIso (tensorObj_dgExtLeftBimodule_iso M₁ M₂)

/-- On any left-orthogonal (K-projective) `M₂`, `(dgExtRightFunctor M₁ A₂).obj (QD M₂) ≅ QD (M₁ ⊠ M₂)`. -/
def derivedTensor_dgExtRightBimodule_iso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    {M₂ : DifferentialGradedModule.{0, 0, 0} A₂}
    (hM₂ : (acyclic' A₂).leftOrthogonal ((toHomotopyCategory A₂).obj M₂)) :
    (dgExtRightFunctor M₁ A₂).obj ((toDerivedCategory' A₂).obj M₂) ≅
      (toDerivedCategory' (tensorProduct A₁ A₂)).obj (dgExtModule M₁ M₂) :=
  let N := dgExtRightBimodule M₁ A₂
  haveI : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A₂).obj M₂)) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N _ hM₂
  asIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A₂).obj M₂)) ≪≫
    (quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.mapIso
      ((tensorCompFunctor_quotient N).symm.app M₂) ≪≫
    (toDerivedCategory' (tensorProduct A₁ A₂)).mapIso (tensorObj_dgExtRightBimodule_iso M₁ M₂)

end DGExtBimoduleFunctors

/-! ## Section 4: Preservation of `HasFiniteVertexCell` under Exterior Product -/

section DGExtFiniteVertexCell

open FiniteDirectedDGA

variable {R : Type 0} [CommRing R]

/-- `dgExtModule (A₁.vertexProj i) (A₂.vertexProj j) ≅ (A₁.tensorFD A₂).vertexProj (i, j)`. -/
def dgExtModule_vertexProj_iso (A₁ A₂ : FiniteDirectedDGA R)
    (i : Fin A₁.numVertices) (j : Fin A₂.numVertices) :
    dgExtModule (A₁.vertexProj i) (A₂.vertexProj j) ≅
      (A₁.tensorFD A₂).vertexProj (finProdFinEquiv (i, j)) := by
  let P₁ := A₁.vertexProj i
  let P₂ := A₂.vertexProj j
  let P₁₂ := (A₁.tensorFD A₂).vertexProj (finProdFinEquiv (i, j))
  let eOf : (A₁.toDGA.A ⊗[R] A₂.toDGA.A) ≃ₗ[R] (A₁.tensorFD A₂).toDGA.A :=
    GradedTensorProduct.of R A₁.toDGA.grading A₂.toDGA.grading
  have hidem : (A₁.tensorFD A₂).idem (finProdFinEquiv (i, j)) = eOf (A₁.idem i ⊗ₜ[R] A₂.idem j) := by
    change (A₁.idem (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 ᵍ⊗ₜ[R]
      A₂.idem (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 :
      A₁.toDGA.grading ᵍ⊗[R] A₂.toDGA.grading) = _
    rw [Equiv.symm_apply_apply]; rfl
  have hmul0 : ∀ (a₁ a₂ : A₁.toDGA.A) (b₁ b₂ : A₂.toDGA.A), b₁ ∈ A₂.toDGA.grading 0 →
      (eOf (a₁ ⊗ₜ[R] b₁) * eOf (a₂ ⊗ₜ[R] b₂) : (A₁.tensorFD A₂).toDGA.A) =
        eOf ((a₁ * a₂) ⊗ₜ[R] (b₁ * b₂)) := by
    intro a₁ a₂ b₁ b₂ hb₁
    induction a₂ using DirectSum.Decomposition.inductionOn A₁.toDGA.grading with
    | zero => simp [TensorProduct.zero_tmul, map_zero]
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add, mul_add] at hx hy ⊢
      rw [hx, hy]
    | @homogeneous p a₂ =>
      have hm := GradedTensorProduct.tmul_coe_mul_coe_tmul A₁.toDGA.grading A₂.toDGA.grading a₁ ⟨b₁, hb₁⟩ a₂ b₂
      have hm' : GradedTensorProduct.of R A₁.toDGA.grading A₂.toDGA.grading (a₁ ⊗ₜ[R] b₁) *
          GradedTensorProduct.of R A₁.toDGA.grading A₂.toDGA.grading (a₂.1 ⊗ₜ[R] b₂) =
          GradedTensorProduct.of R A₁.toDGA.grading A₂.toDGA.grading ((a₁ * a₂.1) ⊗ₜ[R] (b₁ * b₂)) := by
        simpa only [GradedTensorProduct.tmul, zero_mul, zpow_zero, one_smul] using hm
      exact hm'
  let fwdLin : (P₁.M ⊗[R] P₂.M) →ₗ[R] P₁₂.M :=
    TensorProduct.lift
      { toFun := fun x ↦
          { toFun := fun y ↦ ⟨eOf (x.1 ⊗ₜ[R] y.1), by
              change (A₁.tensorFD A₂).idem (finProdFinEquiv (i, j)) * eOf (x.1 ⊗ₜ[R] y.1) = _
              rw [hidem, hmul0 _ _ _ _ (A₂.idem_deg0 j), x.2, y.2]⟩
            map_add' := fun y₁ y₂ ↦ Subtype.ext (by
              change eOf (x.1 ⊗ₜ[R] (y₁.1 + y₂.1)) = eOf (x.1 ⊗ₜ[R] y₁.1) + eOf (x.1 ⊗ₜ[R] y₂.1)
              rw [TensorProduct.tmul_add, map_add])
            map_smul' := fun r y ↦ Subtype.ext (by
              change eOf (x.1 ⊗ₜ[R] (r • y.1)) = r • eOf (x.1 ⊗ₜ[R] y.1)
              rw [TensorProduct.tmul_smul, map_smul]) }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Subtype.ext (by
          change eOf ((x₁.1 + x₂.1) ⊗ₜ[R] y.1) = eOf (x₁.1 ⊗ₜ[R] y.1) + eOf (x₂.1 ⊗ₜ[R] y.1)
          rw [TensorProduct.add_tmul, map_add])
        map_smul' := fun r x ↦ LinearMap.ext fun y ↦ Subtype.ext (by
          change eOf ((r • x.1) ⊗ₜ[R] y.1) = r • eOf (x.1 ⊗ₜ[R] y.1)
          rw [← TensorProduct.smul_tmul', map_smul]) }
  let proj₁ : A₁.toDGA.A →ₗ[R] P₁.M :=
    { toFun := fun a ↦ ⟨A₁.idem i * a, by change A₁.idem i * (A₁.idem i * a) = _; rw [← mul_assoc, A₁.idem_self]⟩
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (mul_smul_comm _ _ _) }
  let proj₂ : A₂.toDGA.A →ₗ[R] P₂.M :=
    { toFun := fun b ↦ ⟨A₂.idem j * b, by change A₂.idem j * (A₂.idem j * b) = _; rw [← mul_assoc, A₂.idem_self]⟩
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (mul_smul_comm _ _ _) }
  let sub₁₂ : P₁₂.M →ₗ[R] (tensorProduct A₁.toDGA A₂.toDGA).A :=
    ((A₁.tensorFD A₂).vertexProjSubmodule (finProdFinEquiv (i, j))).subtype
  let bwdLin' : P₁₂.M →ₗ[R] (P₁.M ⊗[R] P₂.M) :=
    (TensorProduct.map proj₁ proj₂).comp (eOf.symm.toLinearMap.comp sub₁₂)
  have hleft : ∀ z : P₁.M ⊗[R] P₂.M, bwdLin' (fwdLin z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul x y =>
      change TensorProduct.map proj₁ proj₂ (eOf.symm (eOf (x.1 ⊗ₜ[R] y.1))) = x ⊗ₜ[R] y
      rw [eOf.symm_apply_apply, TensorProduct.map_tmul]
      congr 1 <;> apply Subtype.ext
      · exact x.2
      · exact y.2
  have hright : ∀ w : P₁₂.M, fwdLin (bwdLin' w) = w := fun w ↦ by
    apply Subtype.ext
    obtain ⟨t, ht⟩ := eOf.surjective w.1
    have hproj : ∀ u : A₁.toDGA.A ⊗[R] A₂.toDGA.A,
        (fwdLin (TensorProduct.map proj₁ proj₂ u)).1 =
          (A₁.tensorFD A₂).idem (finProdFinEquiv (i, j)) * eOf u := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ =>
        rw [map_add, map_add]
        change (fwdLin (TensorProduct.map proj₁ proj₂ u₁)).1 + (fwdLin (TensorProduct.map proj₁ proj₂ u₂)).1 = _
        rw [h₁, h₂, map_add, mul_add]
      | tmul a b =>
        change eOf ((A₁.idem i * a) ⊗ₜ[R] (A₂.idem j * b)) = _
        rw [hidem, hmul0 _ _ _ _ (A₂.idem_deg0 j)]
    change (fwdLin (TensorProduct.map proj₁ proj₂ (eOf.symm w.1))).1 = w.1
    rw [hproj, eOf.apply_symm_apply]
    exact w.2
  let fwd : dgExtModule P₁ P₂ ⟶ P₁₂ :=
    { toFun := fwdLin
      map_smul := fun z c ↦ by
        let _ := (dgExtModule P₁ P₂).rmodule
        let _ : Module (A₁.toDGA.tensorProduct A₂.toDGA).Aᵐᵒᵖ P₁₂.M := P₁₂.rmodule
        suffices h : ∀ w : P₁.M ⊗[R] P₂.M, fwdLin (dgExtAct P₁ P₂ c w) = (op c : (A₁.toDGA.tensorProduct A₂.toDGA).Aᵐᵒᵖ) • fwdLin w from h z
        intro w
        induction c using dgaTensor_induction A₁.toDGA A₂.toDGA with
        | hzero =>
          rw [map_zero, LinearMap.zero_apply, map_zero, MulOpposite.op_zero, zero_smul]
        | hadd c₁ c₂ h₁ h₂ =>
          rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, MulOpposite.op_add, add_smul]
        | htmul r s c₁ c₂ =>
          induction w using TensorProduct.inductionOn with
          | add u v hu hv => rw [map_add, map_add, map_add, smul_add, hu, hv]
          | tmul x y =>
            induction y using DirectSum.Decomposition.inductionOn P₂.grading with
            | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, smul_zero]
            | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, map_add, smul_add, hu, hv]
            | @homogeneous q y =>
              apply Subtype.ext
              rw [dgExtAct_tmul P₁ P₂ c₁ c₂.1 x y, map_zsmul]
              change ((r * q).negOnePow : ℤ) • GradedTensorProduct.of R A₁.toDGA.grading A₂.toDGA.grading ((x.1 * c₁.1) ⊗ₜ[R] (y.1.1 * c₂.1)) =
                GradedTensorProduct.of R A₁.toDGA.grading A₂.toDGA.grading (x.1 ⊗ₜ[R] y.1.1) *
                  GradedTensorProduct.of R A₁.toDGA.grading A₂.toDGA.grading (c₁.1 ⊗ₜ[R] c₂.1)
              have hm := GradedTensorProduct.tmul_coe_mul_coe_tmul A₁.toDGA.grading A₂.toDGA.grading
                x.1 ⟨y.1.1, y.2⟩ c₁ c₂.1
              simpa only [GradedTensorProduct.tmul, ← Int.negOnePow_def, Units.smul_def,
                mul_comm q r] using hm.symm
      map_grading := fun n z hz ↦ by
        have hz' : (z : P₁.M ⊗[R] P₂.M) ∈ dgExtGrading P₁ P₂ n := hz
        refine Submodule.span_induction (p := fun w _ ↦ fwdLin w ∈ P₁₂.grading n)
          ?_ (by simp)
          (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
          (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz'
        rintro _ ⟨p, q, x, y, hx, hy, hpq, rfl⟩
        rw [← hpq]
        exact tmul_mem_grading A₁.toDGA A₂.toDGA p q x.1 y.1 hx hy
      map_d := by
        change fwdLin.comp (dgExtDifferential P₁ P₂) = P₁₂.d.comp fwdLin
        refine TensorProduct.ext' fun x y ↦ ?_
        induction x using DirectSum.Decomposition.inductionOn P₁.grading with
        | zero => simp only [TensorProduct.zero_tmul, map_zero]
        | add u v hu hv =>
          simp only [TensorProduct.add_tmul, LinearMap.comp_apply, map_add] at hu hv ⊢
          rw [hu, hv]
        | @homogeneous p x =>
          apply Subtype.ext
          change (fwdLin (dgExtDifferential P₁ P₂ (x.1 ⊗ₜ[R] y))).1 =
            tensorProductDifferential A₁.toDGA A₂.toDGA (eOf (x.1.1 ⊗ₜ[R] y.1))
          rw [dgExtDifferential_tmul P₁ P₂ p x y, map_add, map_zsmul]
          exact (tensorProductDifferential_tmul_aux A₁.toDGA A₂.toDGA p ⟨x.1.1, x.2⟩ y.1).symm }
  let bwd : P₁₂ ⟶ dgExtModule P₁ P₂ :=
    { toFun := bwdLin'
      map_smul := fun w c ↦ by
        let _ := (dgExtModule P₁ P₂).rmodule
        let _ := P₁₂.rmodule
        have h1 := fwd.map_smul (bwdLin' w) c
        change fwdLin (dgExtAct P₁ P₂ c (bwdLin' w)) =
          (op (c : (A₁.tensorFD A₂).toDGA.A) : (A₁.tensorFD A₂).toDGA.Aᵐᵒᵖ) • fwdLin (bwdLin' w) at h1
        rw [hright w] at h1
        have h2 := congrArg bwdLin' h1
        rw [hleft] at h2; exact h2.symm
      map_grading := fun n w hw ↦ by
        have hmem : w.1 ∈ (tensorProduct A₁.toDGA A₂.toDGA).grading n := hw
        have hsub : ∀ u : (tensorProduct A₁.toDGA A₂.toDGA).A,
            u ∈ (tensorProduct A₁.toDGA A₂.toDGA).grading n →
              TensorProduct.map proj₁ proj₂ (eOf.symm u) ∈ dgExtGrading P₁ P₂ n := by
          intro u hu
          refine Submodule.span_induction (p := fun v _ ↦ TensorProduct.map proj₁ proj₂ (eOf.symm v) ∈ dgExtGrading P₁ P₂ n)
            ?_ (by simp)
            (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂)
            (fun c v _ hv ↦ by rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hv) hu
          rintro _ ⟨p, q, a, b, ha, hb, hpq, rfl⟩
          change TensorProduct.map proj₁ proj₂ (eOf.symm (eOf (a ⊗ₜ[R] b))) ∈ dgExtGrading P₁ P₂ n
          rw [eOf.symm_apply_apply, TensorProduct.map_tmul, ← hpq]
          exact dgExtTmul_mem P₁ P₂ (A₁.mul_idem_mem_grading i p ha) (A₂.mul_idem_mem_grading j q hb)
        exact hsub w.1 hmem
      map_d := LinearMap.ext fun w ↦ by
        have h1 := LinearMap.congr_fun fwd.map_d (bwdLin' w)
        change fwdLin (dgExtDifferential P₁ P₂ (bwdLin' w)) = P₁₂.d (fwdLin (bwdLin' w)) at h1
        rw [hright w] at h1
        have h2 := congrArg bwdLin' h1
        rw [hleft] at h2; exact h2.symm }
  exact ⟨fwd, bwd, DifferentialGradedModule.Hom.ext (LinearMap.ext hleft),
    DifferentialGradedModule.Hom.ext (LinearMap.ext hright)⟩

/-- `dgExtModule (shift M₁ k) M₂ ≅ shift (dgExtModule M₁ M₂) k` (identity on carriers!). -/
def dgExtModule_shift_left_iso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (k : ℤ) :
    dgExtModule (DifferentialGradedModule.shift M₁ k) M₂ ≅
      DifferentialGradedModule.shift (dgExtModule M₁ M₂) k := by
  letI := (dgExtModule (DifferentialGradedModule.shift M₁ k) M₂).rmodule
  letI := (DifferentialGradedModule.shift (dgExtModule M₁ M₂) k).rmodule
  have hgr : ∀ n, dgExtGrading (DifferentialGradedModule.shift M₁ k) M₂ n =
      dgExtGrading M₁ M₂ (n + k) := fun n ↦ by
    apply le_antisymm <;> refine Submodule.span_le.mpr ?_
    · rintro _ ⟨p, q, m₁, m₂, hm₁, hm₂, hpq, rfl⟩
      exact Submodule.subset_span ⟨p + k, q, m₁, m₂, hm₁, hm₂, by omega, rfl⟩
    · rintro _ ⟨p, q, m₁, m₂, hm₁, hm₂, hpq, rfl⟩
      have hm₁' : m₁ ∈ (DifferentialGradedModule.shift M₁ k).grading (p - k) := by
        change m₁ ∈ M₁.grading ((p - k) + k); rwa [sub_add_cancel]
      exact Submodule.subset_span ⟨p - k, q, m₁, m₂, hm₁', hm₂, by omega, rfl⟩
  have hact : ∀ (c : (tensorProduct A₁ A₂).A) (z : M₁.M ⊗[R] M₂.M),
      dgExtAct (DifferentialGradedModule.shift M₁ k) M₂ c z = dgExtAct M₁ M₂ c z := fun c z ↦ by
    induction c using dgaTensor_induction A₁ A₂ with
    | hzero => simp
    | hadd c₁ c₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | htmul r s c₁ c₂ =>
      induction z using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul m₁ m₂ =>
        induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
        | zero => simp
        | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
        | @homogeneous q m₂ =>
          rw [dgExtAct_tmul, dgExtAct_tmul]
  have hd : dgExtDifferential (DifferentialGradedModule.shift M₁ k) M₂ =
      (DifferentialGradedModule.shift (dgExtModule M₁ M₂) k).d := by
    refine TensorProduct.ext' fun m₁ m₂ ↦ ?_
    change dgExtDifferential (DifferentialGradedModule.shift M₁ k) M₂ (m₁ ⊗ₜ[R] m₂) =
      (k.negOnePow : ℤ) • dgExtDifferential M₁ M₂ (m₁ ⊗ₜ[R] m₂)
    induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
    | zero => simp only [TensorProduct.zero_tmul, map_zero, smul_zero]
    | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, smul_add, hu, hv]
    | @homogeneous p m₁ =>
      have hm₁' : m₁.1 ∈ (DifferentialGradedModule.shift M₁ k).grading (p - k) := by
        change m₁.1 ∈ M₁.grading ((p - k) + k); rw [sub_add_cancel]; exact m₁.2
      rw [dgExtDifferential_tmul (DifferentialGradedModule.shift M₁ k) M₂ (p - k) ⟨m₁.1, hm₁'⟩ m₂,
        dgExtDifferential_tmul M₁ M₂ p m₁ m₂]
      change (((k.negOnePow : ℤ) • M₁.d m₁.1) ⊗ₜ[R] m₂) + ((p - k).negOnePow : ℤ) • (m₁.1 ⊗ₜ[R] M₂.d m₂) = _
      rw [← Int.cast_smul_eq_zsmul R (k.negOnePow : ℤ), ← TensorProduct.smul_tmul',
        Int.cast_smul_eq_zsmul, smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
      have hsign : (p - k).negOnePow = (k + p).negOnePow := by
        rw [show k + p = (p - k) + 2 * k by ring, Int.negOnePow_add,
          Int.negOnePow_even (2 * k) ⟨k, by ring⟩, mul_one]
      rw [hsign]
  exact
    { hom :=
        { toFun := LinearMap.id
          map_smul := fun z c ↦ hact c z
          map_grading := fun n z hz ↦ by
            change z ∈ dgExtGrading M₁ M₂ (n + k)
            rw [← hgr n]; exact hz
          map_d := hd }
      inv :=
        { toFun := LinearMap.id
          map_smul := fun z c ↦ (hact c z).symm
          map_grading := fun n z hz ↦ by
            change z ∈ dgExtGrading (DifferentialGradedModule.shift M₁ k) M₂ n
            rw [hgr n]; exact hz
          map_d := hd.symm }
      hom_inv_id := rfl
      inv_hom_id := rfl }

/-- `dgExtModule M₁ (shift M₂ k) ≅ shift (dgExtModule M₁ M₂) k` via `m₁ ⊗ m₂ ↦ (-1)^{k|m₁|} m₁ ⊗ m₂`. -/
def dgExtModule_shift_right_iso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (k : ℤ) :
    dgExtModule M₁ (DifferentialGradedModule.shift M₂ k) ≅
      DifferentialGradedModule.shift (dgExtModule M₁ M₂) k := by
  let φ : (M₁.M ⊗[R] M₂.M) →ₗ[R] (M₁.M ⊗[R] M₂.M) := TensorProduct.map (koszulPower M₁ k) LinearMap.id
  have hφ_tmul : ∀ {p : ℤ} (m₁ : M₁.grading p) (m₂ : M₂.M),
      φ (m₁.1 ⊗ₜ[R] m₂) = ((k * p).negOnePow : ℤ) • (m₁.1 ⊗ₜ[R] m₂) := fun m₁ m₂ ↦ by
    simp only [φ, TensorProduct.map_tmul, LinearMap.id_apply, koszulPower_apply_coe,
      ← Int.cast_smul_eq_zsmul R, ← TensorProduct.smul_tmul']
  have hφ_sq : ∀ z, φ (φ z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul m₁ m₂ =>
      induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
      | @homogeneous p m₁ =>
        rw [hφ_tmul m₁ m₂, map_zsmul, hφ_tmul m₁ m₂, smul_smul, ← Units.val_mul,
          ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _), Units.val_one, one_zsmul]
  have hφ_smul : ∀ (z : M₁.M ⊗[R] M₂.M) c,
      φ (dgExtAct M₁ (DifferentialGradedModule.shift M₂ k) c z) = dgExtAct M₁ M₂ c (φ z) := fun z c ↦ by
    induction c using dgaTensor_induction A₁ A₂ with
    | hzero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]
    | hadd c₁ c₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, h₁, h₂]
    | htmul r s c₁ c₂ =>
      induction z using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
      | tmul m₁ m₂ =>
        induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
        | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
        | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hu, hv]
        | @homogeneous p m₁ =>
          induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
          | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
          | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hu, hv]
          | @homogeneous q m₂ =>
            have hm₂' : m₂.1 ∈ (DifferentialGradedModule.shift M₂ k).grading (q - k) := by
              change m₂.1 ∈ M₂.grading ((q - k) + k); rw [sub_add_cancel]; exact m₂.2
            have hm₁c : op c₁.1 • m₁.1 ∈ M₁.grading (p + r) := M₁.smul_mem p r m₁.1 c₁.1 m₁.2 c₁.2
            rw [dgExtAct_tmul M₁ (DifferentialGradedModule.shift M₂ k) c₁ c₂.1 m₁.1 ⟨m₂.1, hm₂'⟩,
              map_zsmul, hφ_tmul ⟨_, hm₁c⟩, hφ_tmul m₁ m₂.1, map_zsmul,
              dgExtAct_tmul M₁ M₂ c₁ c₂.1 m₁.1 m₂, smul_smul, smul_smul,
              ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
            congr 2; ring
  have hφ_gr : ∀ n z, z ∈ dgExtGrading M₁ (DifferentialGradedModule.shift M₂ k) n →
      φ z ∈ dgExtGrading M₁ M₂ (n + k) := fun n z hz ↦ by
    refine Submodule.span_induction (p := fun w _ ↦ φ w ∈ dgExtGrading M₁ M₂ (n + k))
      ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz
    rintro _ ⟨p, q, m₁, m₂, hm₁, hm₂, hpq, rfl⟩
    rw [hφ_tmul ⟨m₁, hm₁⟩ m₂, ← Int.cast_smul_eq_zsmul R, show n + k = p + (q + k) by omega]
    exact Submodule.smul_mem _ _ (dgExtTmul_mem M₁ M₂ hm₁ hm₂)
  have hφ_gr_inv : ∀ n z, z ∈ dgExtGrading M₁ M₂ (n + k) →
      φ z ∈ dgExtGrading M₁ (DifferentialGradedModule.shift M₂ k) n := fun n z hz ↦ by
    refine Submodule.span_induction
      (p := fun w _ ↦ φ w ∈ dgExtGrading M₁ (DifferentialGradedModule.shift M₂ k) n)
      ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz
    rintro _ ⟨p, q, m₁, m₂, hm₁, hm₂, hpq, rfl⟩
    have hm₂' : m₂ ∈ (DifferentialGradedModule.shift M₂ k).grading (q - k) := by
      change m₂ ∈ M₂.grading ((q - k) + k); rw [sub_add_cancel]; exact hm₂
    rw [hφ_tmul ⟨m₁, hm₁⟩ m₂, ← Int.cast_smul_eq_zsmul R, show n = p + (q - k) by omega]
    exact Submodule.smul_mem _ _ (dgExtTmul_mem M₁ (DifferentialGradedModule.shift M₂ k) hm₁ hm₂')
  have hφ_d : φ.comp (dgExtDifferential M₁ (DifferentialGradedModule.shift M₂ k)) =
      ((k.negOnePow : ℤ) • dgExtDifferential M₁ M₂).comp φ := by
    refine TensorProduct.ext' fun m₁ m₂ ↦ ?_
    change φ (dgExtDifferential M₁ (DifferentialGradedModule.shift M₂ k) (m₁ ⊗ₜ[R] m₂)) =
      (k.negOnePow : ℤ) • dgExtDifferential M₁ M₂ (φ (m₁ ⊗ₜ[R] m₂))
    induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
    | zero => simp only [TensorProduct.zero_tmul, map_zero, smul_zero]
    | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, smul_add, hu, hv]
    | @homogeneous p m₁ =>
      have hdm₁ : M₁.d m₁.1 ∈ M₁.grading (p + 1) := M₁.d_mem p m₁.1 m₁.2
      rw [dgExtDifferential_tmul M₁ (DifferentialGradedModule.shift M₂ k) p m₁ m₂, map_add,
        map_zsmul, hφ_tmul ⟨_, hdm₁⟩ m₂, hφ_tmul m₁ m₂, map_zsmul, dgExtDifferential_tmul M₁ M₂ p m₁ m₂]
      change _ + (p.negOnePow : ℤ) • φ (m₁.1 ⊗ₜ[R] ((k.negOnePow : ℤ) • M₂.d m₂)) = _
      rw [← Int.cast_smul_eq_zsmul R (k.negOnePow : ℤ), TensorProduct.tmul_smul, map_smul,
        Int.cast_smul_eq_zsmul, hφ_tmul m₁ (M₂.d m₂)]
      simp only [smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
      have h1 : k * (p + 1) = k + k * p := by ring
      have h2 : p + (k + k * p) = k + (k * p + p) := by ring
      rw [h1, h2]
  exact
    { hom := { toFun := φ, map_smul := hφ_smul, map_grading := hφ_gr, map_d := hφ_d }
      inv :=
        { toFun := φ
          map_smul := fun z c ↦ by
            suffices h : ∀ w : M₁.M ⊗[R] M₂.M,
                φ (dgExtAct M₁ M₂ c w) = dgExtAct M₁ (DifferentialGradedModule.shift M₂ k) c (φ w) from h z
            intro w
            have h1 := congrArg φ (hφ_smul (φ w) c); rw [hφ_sq, hφ_sq] at h1; exact h1.symm
          map_grading := hφ_gr_inv
          map_d := LinearMap.ext fun z ↦ by
            suffices h : ∀ w : M₁.M ⊗[R] M₂.M,
                φ ((k.negOnePow : ℤ) • dgExtDifferential M₁ M₂ w) =
                  dgExtDifferential M₁ (DifferentialGradedModule.shift M₂ k) (φ w) from h z
            intro w
            have h1 := congrArg φ (LinearMap.congr_fun hφ_d (φ w))
            change φ (φ (dgExtDifferential M₁ (DifferentialGradedModule.shift M₂ k) (φ w))) =
              φ ((k.negOnePow : ℤ) • dgExtDifferential M₁ M₂ (φ (φ w))) at h1
            rw [hφ_sq, hφ_sq] at h1; exact h1.symm }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hφ_sq)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hφ_sq) }

/-- `dgExtModule (directSumObj F) M₂ ≅ directSumObj (fun s ↦ dgExtModule (F s) M₂)` for finite `Fin m`. -/
def dgExtModule_directSum_left_iso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R} {m : ℕ}
    (F : Fin m → DifferentialGradedModule.{0, 0, 0} A₁)
    (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    dgExtModule (directSumObj F) M₂ ≅ directSumObj (fun s ↦ dgExtModule (F s) M₂) := by
  let L := dgExtModule (directSumObj F) M₂
  let Robj := directSumObj (fun s ↦ dgExtModule (F s) M₂)
  let mk (t : Fin m) (z : (F t).M ⊗[R] M₂.M) : (dgExtModule (F t) M₂).M := z
  let eqv : ((directSumObj F).M ⊗[R] M₂.M) ≃ₗ[R] Robj.M :=
    TensorProduct.directSumLeft R R (fun s : Fin m ↦ (F s).M) M₂.M
  have heqv_of : ∀ (s : Fin m) (x : (F s).M) (y : M₂.M),
      eqv ((DirectSum.of (fun t : Fin m ↦ (F t).M) s x) ⊗ₜ[R] y) =
        DirectSum.of (fun t : Fin m ↦ (dgExtModule (F t) M₂).M) s (mk s (x ⊗ₜ[R] y)) := fun s x y ↦ by
    change TensorProduct.directSumLeft R R (fun t : Fin m ↦ (F t).M) M₂.M
      ((DirectSum.lof R (Fin m) (fun t : Fin m ↦ (F t).M) s x) ⊗ₜ[R] y) = _
    rw [TensorProduct.directSumLeft_tmul_lof]; rfl
  letI := L.rmodule
  letI := Robj.rmodule
  have hsmul : ∀ (z : (directSumObj F).M ⊗[R] M₂.M) c,
      eqv (dgExtAct (directSumObj F) M₂ c z) = (op c : (tensorProduct A₁ A₂).Aᵐᵒᵖ) • eqv z := fun z c ↦ by
    induction c using dgaTensor_induction A₁ A₂ with
    | hzero => rw [map_zero, LinearMap.zero_apply, map_zero, MulOpposite.op_zero, zero_smul]
    | hadd c₁ c₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, map_add, MulOpposite.op_add, add_smul, h₁, h₂]
    | htmul r s c₁ c₂ =>
      induction z using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add, map_add, map_add, smul_add, hu, hv]
      | tmul x y =>
        induction y using DirectSum.Decomposition.inductionOn M₂.grading with
        | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, smul_zero]
        | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, map_add, smul_add, hu, hv]
        | @homogeneous q y =>
          induction x using DirectSum.induction_on with
          | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, smul_zero]
          | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, map_add, smul_add, hu, hv]
          | of t x =>
            rw [dgExtAct_tmul (directSumObj F) M₂ c₁ c₂.1 _ y, map_zsmul]
            have hof_smul : (op c₁.1 : A₁.Aᵐᵒᵖ) •
                (DirectSum.of (fun l : Fin m ↦ (F l).M) t x : (directSumObj F).M) =
                DirectSum.of (fun l : Fin m ↦ (F l).M) t (op c₁.1 • x) := by
              apply DirectSum.ext; intro l
              rw [DirectSum.smul_apply]
              by_cases hlt : l = t
              · subst hlt; simp [DirectSum.of_eq_same]
              · simp [DirectSum.of_eq_of_ne _ _ _ hlt]
            rw [hof_smul, heqv_of, heqv_of]
            apply DirectSum.ext; intro l
            rw [← Int.cast_smul_eq_zsmul R, DirectSum.smul_apply, DirectSum.smul_apply, Int.cast_smul_eq_zsmul]
            by_cases hlt : l = t
            · subst hlt
              simp only [DirectSum.of_eq_same]
              exact (dgExtModule_smul_tmul (F l) M₂ c₁ c₂.1 x y).symm
            · simp only [DirectSum.of_eq_of_ne _ _ _ hlt, smul_zero]
  have hgr : ∀ n z, z ∈ dgExtGrading (directSumObj F) M₂ n → eqv z ∈ Robj.grading n := fun n z hz ↦ by
    refine Submodule.span_induction (p := fun w _ ↦ eqv w ∈ Robj.grading n)
      ?_ (by rw [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz
    rintro _ ⟨p, q, x, y, hx, hy, hpq, rfl⟩
    let x' : ⨁ l : Fin m, (F l).M := x
    have hx' : x' = ∑ t : Fin m, DirectSum.of (fun l : Fin m ↦ (F l).M) t (x' t) := by
      apply DirectSum.ext; intro l
      rw [DirectSum.sum_apply, Finset.sum_eq_single l]
      · exact (@DirectSum.of_eq_same _ (fun l : Fin m ↦ (F l).M) _ _ l (x' l)).symm
      · intro t _ htl; exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm htl)
      · intro hnot; exact absurd (Finset.mem_univ l) hnot
    change eqv (x' ⊗ₜ[R] y) ∈ Robj.grading n
    rw [hx', TensorProduct.sum_tmul, map_sum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    rw [heqv_of]; intro l
    by_cases hlt : l = t
    · subst hlt; rw [DirectSum.of_eq_same, ← hpq]; exact dgExtTmul_mem (F l) M₂ (hx l) hy
    · rw [DirectSum.of_eq_of_ne _ _ _ hlt]; exact zero_mem _
  have hgr_inv : ∀ n w, w ∈ Robj.grading n → eqv.symm w ∈ dgExtGrading (directSumObj F) M₂ n := fun n w hw ↦ by
    let w' : ⨁ l : Fin m, (dgExtModule (F l) M₂).M := w
    have hw' : w' = ∑ t : Fin m, DirectSum.of (fun l : Fin m ↦ (dgExtModule (F l) M₂).M) t (w' t) := by
      apply DirectSum.ext; intro l
      rw [DirectSum.sum_apply, Finset.sum_eq_single l]
      · exact (@DirectSum.of_eq_same _ (fun l : Fin m ↦ (dgExtModule (F l) M₂).M) _ _ l (w' l)).symm
      · intro t _ htl; exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm htl)
      · intro hnot; exact absurd (Finset.mem_univ l) hnot
    change eqv.symm w' ∈ _
    rw [hw', map_sum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    have hwt : (w' t : (F t).M ⊗[R] M₂.M) ∈ dgExtGrading (F t) M₂ n := hw t
    refine Submodule.span_induction
      (p := fun (v : (F t).M ⊗[R] M₂.M) _ ↦
        eqv.symm (DirectSum.of (fun l : Fin m ↦ (dgExtModule (F l) M₂).M) t (mk t v)) ∈
          dgExtGrading (directSumObj F) M₂ n)
      ?_ (by rw [show mk t 0 = 0 from rfl, map_zero, map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [show mk t (u + v) = mk t u + mk t v from rfl, map_add, map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by
        have hsm : DirectSum.of (fun l : Fin m ↦ (dgExtModule (F l) M₂).M) t (mk t (c • u)) =
            c • DirectSum.of (fun l : Fin m ↦ (dgExtModule (F l) M₂).M) t (mk t u) :=
          (DirectSum.lof R (Fin m) (fun l : Fin m ↦ (dgExtModule (F l) M₂).M) t).map_smul c (mk t u)
        rw [hsm, map_smul]; exact Submodule.smul_mem _ c hu) hwt
    rintro _ ⟨p, q, x, y, hx, hy, hpq, rfl⟩
    rw [← heqv_of t x y, eqv.symm_apply_apply, ← hpq]
    refine dgExtTmul_mem (directSumObj F) M₂ ?_ hy
    intro l
    by_cases hlt : l = t
    · subst hlt; rw [DirectSum.of_eq_same]; exact hx
    · rw [DirectSum.of_eq_of_ne _ _ _ hlt]; exact zero_mem _
  have hd : eqv.toLinearMap.comp (dgExtDifferential (directSumObj F) M₂) =
      (directSumD (fun l ↦ dgExtModule (F l) M₂)).comp eqv.toLinearMap := by
    refine TensorProduct.ext' fun x y ↦ ?_
    change eqv (dgExtDifferential (directSumObj F) M₂ (x ⊗ₜ[R] y)) =
      directSumD (fun l ↦ dgExtModule (F l) M₂) (eqv (x ⊗ₜ[R] y))
    induction x using DirectSum.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hu, hv]
    | of t x =>
      induction x using DirectSum.Decomposition.inductionOn (F t).grading with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | add u v hu hv => rw [map_add, TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hu, hv]
      | @homogeneous p x =>
        have hx_mem : (DirectSum.of (fun l : Fin m ↦ (F l).M) t x.1 : (directSumObj F).M) ∈
            (directSumObj F).grading p := fun l ↦ by
          by_cases hlt : l = t
          · subst hlt; rw [DirectSum.of_eq_same]; exact x.2
          · rw [DirectSum.of_eq_of_ne _ _ _ hlt]; exact zero_mem _
        rw [dgExtDifferential_tmul (directSumObj F) M₂ p ⟨_, hx_mem⟩ y, map_add, map_zsmul,
          heqv_of, heqv_of, directSumD_of]
        have hd_t : (dgExtModule (F t) M₂).d (mk t (x.1 ⊗ₜ[R] y)) =
            mk t ((F t).d x.1 ⊗ₜ[R] y) + (p.negOnePow : ℤ) • mk t (x.1 ⊗ₜ[R] M₂.d y) :=
          dgExtDifferential_tmul (F t) M₂ p x y
        rw [hd_t, map_add, map_zsmul]
        congr 1
        change eqv ((directSumD F (DirectSum.of (fun l : Fin m ↦ (F l).M) t x.1)) ⊗ₜ[R] y) = _
        rw [directSumD_of, heqv_of]
  exact
    { hom := { toFun := eqv.toLinearMap, map_smul := hsmul, map_grading := hgr, map_d := hd }
      inv :=
        { toFun := eqv.symm.toLinearMap
          map_smul := fun w c ↦ by
            have h1 := congrArg eqv.symm (hsmul (eqv.symm w) c)
            rw [eqv.apply_symm_apply, eqv.symm_apply_apply] at h1
            exact h1.symm
          map_grading := hgr_inv
          map_d := LinearMap.ext fun w ↦ by
            have h1 := congrArg eqv.symm (LinearMap.congr_fun hd (eqv.symm w))
            change eqv.symm (eqv (dgExtDifferential (directSumObj F) M₂ (eqv.symm w))) =
              eqv.symm (directSumD (fun l ↦ dgExtModule (F l) M₂) (eqv (eqv.symm w))) at h1
            rw [eqv.apply_symm_apply, eqv.symm_apply_apply] at h1
            exact h1.symm }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext eqv.symm_apply_apply)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext eqv.apply_symm_apply) }

/-- `dgExtModule (coneModule f) M₂ ≅ coneModule (dgExtMap f (𝟙 M₂))`. -/
def dgExtModule_cone_left_iso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {K L : DifferentialGradedModule.{0, 0, 0} A₁} (f : K ⟶ L)
    (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    dgExtModule (coneModule f) M₂ ≅ coneModule (dgExtMap f (𝟙 M₂)) := by
  let cF := DifferentialGradedModule.cone f
  let cG := DifferentialGradedModule.cone (dgExtMap f (𝟙 M₂))
  let cGcoord : (coneModule (dgExtMap f (𝟙 M₂))).M ≃ₗ[R] (L.M ⊗[R] M₂.M) × (K.M ⊗[R] M₂.M) :=
    cG.coordinates
  let eqProd : (coneModule f).M ⊗[R] M₂.M ≃ₗ[R] (L.M ⊗[R] M₂.M) × (K.M ⊗[R] M₂.M) :=
    (TensorProduct.congr cF.coordinates (LinearEquiv.refl R M₂.M)).trans
      (TensorProduct.prodLeft R R L.M (DifferentialGradedModule.shift K 1).M M₂.M)
  let eqv : ((coneModule f).M ⊗[R] M₂.M) ≃ₗ[R] (coneModule (dgExtMap f (𝟙 M₂))).M :=
    eqProd.trans cGcoord.symm
  have heqv_tmul : ∀ (z : (coneModule f).M) (m₂ : M₂.M),
      cGcoord (eqv (z ⊗ₜ[R] m₂)) = ((cF.coordinates z).1 ⊗ₜ[R] m₂, (cF.coordinates z).2 ⊗ₜ[R] m₂) := by
    intro z m₂
    change cGcoord (cGcoord.symm (eqProd (z ⊗ₜ[R] m₂))) = _
    rw [cGcoord.apply_symm_apply]
    rfl
  let _ := (dgExtModule (coneModule f) M₂).rmodule
  let _ := (coneModule (dgExtMap f (𝟙 M₂))).rmodule
  let _ := (dgExtModule L M₂).rmodule
  let _ := (dgExtModule K M₂).rmodule
  let _ := (dgExtModule (DifferentialGradedModule.shift K 1) M₂).rmodule
  let _ := (DifferentialGradedModule.shift (dgExtModule K M₂) 1).rmodule
  let _ := (coneModule f).rmodule
  have hsmul : ∀ (z : (coneModule f).M ⊗[R] M₂.M) c,
      eqv (dgExtAct (coneModule f) M₂ c z) =
        (op c : (tensorProduct A₁ A₂).Aᵐᵒᵖ) • eqv z := fun z c ↦ by
    induction c using dgaTensor_induction A₁ A₂ with
    | hzero => rw [map_zero, LinearMap.zero_apply, map_zero, MulOpposite.op_zero, zero_smul]
    | hadd c₁ c₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, map_add, MulOpposite.op_add, add_smul, h₁, h₂]
    | htmul r s c₁ c₂ =>
      induction z using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add, map_add, map_add, smul_add, hu, hv]
      | tmul u m₂ =>
        induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
        | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, smul_zero]
        | add v₁ v₂ h₁ h₂ => rw [TensorProduct.tmul_add, map_add, map_add, map_add, smul_add, h₁, h₂]
        | @homogeneous q m₂ =>
          apply cGcoord.injective
          rw [dgExtAct_tmul (coneModule f) M₂ c₁ c₂.1 u m₂, map_zsmul, map_zsmul, heqv_tmul]
          have hcoord_smul : cF.coordinates (op c₁.1 • u) =
              (op c₁.1 • (cF.coordinates u).1, op c₁.1 • (cF.coordinates u).2) := rfl
          have hG_smul : cGcoord
              ((op (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)) :
                (tensorProduct A₁ A₂).Aᵐᵒᵖ) • eqv (u ⊗ₜ[R] m₂.1)) =
              (dgExtAct L M₂ (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1))
                  (cGcoord (eqv (u ⊗ₜ[R] m₂.1))).1,
               dgExtAct K M₂ (GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1))
                  (cGcoord (eqv (u ⊗ₜ[R] m₂.1))).2) := rfl
          rw [hcoord_smul, hG_smul, heqv_tmul]
          apply Prod.ext
          · exact (dgExtAct_tmul L M₂ c₁ c₂.1 (cF.coordinates u).1 m₂).symm
          · exact (dgExtAct_tmul K M₂ c₁ c₂.1 (cF.coordinates u).2 m₂).symm
  have hgr : ∀ n z, z ∈ dgExtGrading (coneModule f) M₂ n →
      eqv z ∈ (coneModule (dgExtMap f (𝟙 M₂))).grading n := fun n z hz ↦ by
    refine Submodule.span_induction (p := fun w _ ↦ eqv w ∈ (coneModule (dgExtMap f (𝟙 M₂))).grading n)
      ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz
    rintro _ ⟨p, q, u, m₂, hu, hm₂, hpq, rfl⟩
    rw [cG.grading_iff]
    change (cGcoord (eqv (u ⊗ₜ[R] m₂))).1 ∈ dgExtGrading L M₂ n ∧
      (cGcoord (eqv (u ⊗ₜ[R] m₂))).2 ∈ dgExtGrading K M₂ (n + 1)
    rw [heqv_tmul]
    have hcu := (cF.grading_iff p u).mp hu
    refine ⟨?_, ?_⟩
    · rw [← hpq]; exact dgExtTmul_mem L M₂ hcu.1 hm₂
    · rw [show n + 1 = (p + 1) + q by omega]
      exact dgExtTmul_mem K M₂ hcu.2 hm₂
  have hgr_inv : ∀ n w, w ∈ (coneModule (dgExtMap f (𝟙 M₂))).grading n →
      eqv.symm w ∈ dgExtGrading (coneModule f) M₂ n := fun n w hw ↦ by
    have hcw := (cG.grading_iff n w).mp hw
    have hw_eq : w = cGcoord.symm ((cGcoord w).1, 0) + cGcoord.symm (0, (cGcoord w).2) := by
      apply cGcoord.injective
      rw [map_add, cGcoord.apply_symm_apply, cGcoord.apply_symm_apply]
      ext <;> simp
    rw [hw_eq, map_add]
    refine Submodule.add_mem _ ?_ ?_
    · have hcw1 : (cGcoord w).1 ∈ dgExtGrading L M₂ n := hcw.1
      refine Submodule.span_induction
        (p := fun (v : L.M ⊗[R] M₂.M) _ ↦ eqv.symm (cGcoord.symm (v, 0)) ∈ dgExtGrading (coneModule f) M₂ n)
        ?_ (by rw [show ((0 : L.M ⊗[R] M₂.M), (0 : K.M ⊗[R] M₂.M)) = 0 from rfl, map_zero, map_zero]; exact zero_mem _)
        (fun u v _ _ hu hv ↦ by
          have : (u + v, (0 : K.M ⊗[R] M₂.M)) = (u, 0) + (v, 0) := by ext <;> simp
          rw [this, map_add, map_add]; exact Submodule.add_mem _ hu hv)
        (fun c u _ hu ↦ by
          have : (c • u, (0 : K.M ⊗[R] M₂.M)) = c • (u, 0) := by ext <;> simp
          rw [this, map_smul, map_smul]; exact Submodule.smul_mem _ c hu) hcw1
      rintro _ ⟨p, q, l, m₂, hl, hm₂, hpq, rfl⟩
      have hpre : eqv ((cF.coordinates.symm (l, 0)) ⊗ₜ[R] m₂) = cGcoord.symm (l ⊗ₜ[R] m₂, 0) := by
        apply cGcoord.injective
        rw [heqv_tmul, cGcoord.apply_symm_apply, cF.coordinates.apply_symm_apply]
        simp only [TensorProduct.zero_tmul]
      rw [← hpre, eqv.symm_apply_apply, ← hpq]
      refine dgExtTmul_mem (coneModule f) M₂ ?_ hm₂
      rw [cF.grading_iff, LinearEquiv.apply_symm_apply]
      exact ⟨hl, zero_mem _⟩
    · have hcw2 : (cGcoord w).2 ∈ dgExtGrading K M₂ (n + 1) := hcw.2
      refine Submodule.span_induction
        (p := fun (v : K.M ⊗[R] M₂.M) _ ↦ eqv.symm (cGcoord.symm (0, v)) ∈ dgExtGrading (coneModule f) M₂ n)
        ?_ (by rw [show ((0 : L.M ⊗[R] M₂.M), (0 : K.M ⊗[R] M₂.M)) = 0 from rfl, map_zero, map_zero]; exact zero_mem _)
        (fun u v _ _ hu hv ↦ by
          have : ((0 : L.M ⊗[R] M₂.M), u + v) = (0, u) + (0, v) := by ext <;> simp
          rw [this, map_add, map_add]; exact Submodule.add_mem _ hu hv)
        (fun c u _ hu ↦ by
          have : ((0 : L.M ⊗[R] M₂.M), c • u) = c • (0, u) := by ext <;> simp
          rw [this, map_smul, map_smul]; exact Submodule.smul_mem _ c hu) hcw2
      rintro _ ⟨p, q, k, m₂, hk, hm₂, hpq, rfl⟩
      have hpre : eqv ((cF.coordinates.symm (0, k)) ⊗ₜ[R] m₂) = cGcoord.symm (0, k ⊗ₜ[R] m₂) := by
        apply cGcoord.injective
        rw [heqv_tmul, cGcoord.apply_symm_apply, cF.coordinates.apply_symm_apply]
        simp only [TensorProduct.zero_tmul]
      rw [← hpre, eqv.symm_apply_apply, show n = (p - 1) + q by omega]
      refine dgExtTmul_mem (coneModule f) M₂ ?_ hm₂
      rw [cF.grading_iff, LinearEquiv.apply_symm_apply]
      refine ⟨zero_mem _, ?_⟩
      change k ∈ K.grading ((p - 1) + 1); rwa [sub_add_cancel]
  have hd : eqv.toLinearMap.comp (dgExtDifferential (coneModule f) M₂) =
      (coneModule (dgExtMap f (𝟙 M₂))).d.comp eqv.toLinearMap := by
    refine TensorProduct.ext' fun u m₂ ↦ ?_
    induction u using DirectSum.Decomposition.inductionOn (coneModule f).grading with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add v₁ v₂ h₁ h₂ =>
      simp only [TensorProduct.add_tmul, LinearMap.comp_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | @homogeneous p u =>
      apply cGcoord.injective
      change cGcoord (eqv (dgExtDifferential (coneModule f) M₂ (u.1 ⊗ₜ[R] m₂))) =
        cGcoord ((coneModule (dgExtMap f (𝟙 M₂))).d (eqv (u.1 ⊗ₜ[R] m₂)))
      have hcGd : cGcoord ((coneModule (dgExtMap f (𝟙 M₂))).d (eqv (u.1 ⊗ₜ[R] m₂))) =
          (dgExtDifferential L M₂ (cGcoord (eqv (u.1 ⊗ₜ[R] m₂))).1 +
              TensorProduct.map f.toFun LinearMap.id (cGcoord (eqv (u.1 ⊗ₜ[R] m₂))).2,
            -(dgExtDifferential K M₂ (cGcoord (eqv (u.1 ⊗ₜ[R] m₂))).2)) :=
        cG.differential (eqv (u.1 ⊗ₜ[R] m₂))
      rw [dgExtDifferential_tmul (coneModule f) M₂ p u m₂, map_add, map_zsmul, map_add, map_zsmul,
        heqv_tmul, heqv_tmul, hcGd, heqv_tmul, cF.differential]
      have hcu := (cF.grading_iff p u.1).mp u.2
      apply Prod.ext
      · change (L.d (cF.coordinates u.1).1 + f.toFun (cF.coordinates u.1).2) ⊗ₜ[R] m₂ +
            (p.negOnePow : ℤ) • ((cF.coordinates u.1).1 ⊗ₜ[R] M₂.d m₂) =
          dgExtDifferential L M₂ ((cF.coordinates u.1).1 ⊗ₜ[R] m₂) +
            TensorProduct.map f.toFun LinearMap.id ((cF.coordinates u.1).2 ⊗ₜ[R] m₂)
        rw [dgExtDifferential_tmul L M₂ p ⟨_, hcu.1⟩ m₂, TensorProduct.add_tmul,
          TensorProduct.map_tmul, LinearMap.id_apply]; abel
      · change (-(K.d (cF.coordinates u.1).2)) ⊗ₜ[R] m₂ +
            (p.negOnePow : ℤ) • ((cF.coordinates u.1).2 ⊗ₜ[R] M₂.d m₂) =
          -(dgExtDifferential K M₂ ((cF.coordinates u.1).2 ⊗ₜ[R] m₂))
        rw [dgExtDifferential_tmul K M₂ (p + 1) ⟨_, hcu.2⟩ m₂, Int.negOnePow_succ,
          Units.val_neg, neg_smul, TensorProduct.neg_tmul, neg_add, neg_neg]
  exact
    { hom := { toFun := eqv.toLinearMap, map_smul := hsmul, map_grading := hgr, map_d := hd }
      inv :=
        { toFun := eqv.symm.toLinearMap
          map_smul := fun w c ↦ by
            have h1 := congrArg eqv.symm (hsmul (eqv.symm w) c)
            simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] at h1
            exact h1.symm
          map_grading := hgr_inv
          map_d := LinearMap.ext fun w ↦ by
            have h1 := congrArg eqv.symm (LinearMap.congr_fun hd (eqv.symm w))
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] at h1
            exact h1.symm }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext eqv.symm_apply_apply)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext eqv.apply_symm_apply) }

/-- Symmetric swap isomorphism `dgExtModule M₁ M₂ ≅ restrictScalars (tensorSwap A₁ A₂) (dgExtModule M₂ M₁)`. -/
def dgExtModule_swap_iso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    dgExtModule M₁ M₂ ≅ restrictScalars (tensorSwap A₁ A₂) (dgExtModule M₂ M₁) := by
  let swLin (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R)
      (N₁ : DifferentialGradedModule.{0, 0, 0} A₁) (N₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
      (N₁.M ⊗[R] N₂.M) →ₗ[R] (N₂.M ⊗[R] N₁.M) :=
    TensorProduct.lift
      ((DirectSum.toModule R ℤ _ fun p ↦
        { toFun := fun (m₁ : N₁.grading p) ↦
            { toFun := fun m₂ ↦ (koszulPower N₂ p m₂) ⊗ₜ[R] m₁.1
              map_add' := fun _ _ ↦ by rw [map_add, TensorProduct.add_tmul]
              map_smul' := fun r _ ↦ by rw [map_smul, ← TensorProduct.smul_tmul']; rfl }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun m₂ ↦ by
            change (koszulPower N₂ p m₂) ⊗ₜ[R] (x₁.1 + x₂.1) =
              (koszulPower N₂ p m₂) ⊗ₜ[R] x₁.1 + (koszulPower N₂ p m₂) ⊗ₜ[R] x₂.1
            rw [TensorProduct.tmul_add]
          map_smul' := fun r x ↦ LinearMap.ext fun m₂ ↦ by
            change (koszulPower N₂ p m₂) ⊗ₜ[R] (r • x.1) = r • ((koszulPower N₂ p m₂) ⊗ₜ[R] x.1)
            rw [TensorProduct.tmul_smul] }) ∘ₗ
        (DirectSum.decomposeLinearEquiv N₁.grading).toLinearMap)
  have hsw_tmul : ∀ {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
      {N₁ : DifferentialGradedModule.{0, 0, 0} A₁} {N₂ : DifferentialGradedModule.{0, 0, 0} A₂}
      {p q : ℤ} (m₁ : N₁.grading p) (m₂ : N₂.grading q),
      swLin A₁ A₂ N₁ N₂ (m₁.1 ⊗ₜ[R] m₂.1) = ((p * q).negOnePow : ℤ) • (m₂.1 ⊗ₜ[R] m₁.1) := by
    intro _ _ _ _ p q m₁ m₂
    simp only [swLin, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof, LinearMap.coe_mk,
      AddHom.coe_mk, koszulPower_apply_coe, ← Int.cast_smul_eq_zsmul R, ← TensorProduct.smul_tmul']
  let fwdLin := swLin A₁ A₂ M₁ M₂
  let bwdLin := swLin A₂ A₁ M₂ M₁
  have hleft : ∀ z, bwdLin (fwdLin z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul m₁ m₂ =>
      induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
      | @homogeneous p m₁ =>
        induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
        | zero => simp
        | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
        | @homogeneous q m₂ =>
          rw [hsw_tmul m₁ m₂, map_zsmul, hsw_tmul m₂ m₁, smul_smul, mul_comm q p,
            ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _),
            Units.val_one, one_zsmul]
  have hright : ∀ z, fwdLin (bwdLin z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul m₂ m₁ =>
      induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
      | @homogeneous q m₂ =>
        induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
        | zero => simp
        | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
        | @homogeneous p m₁ =>
          rw [hsw_tmul m₂ m₁, map_zsmul, hsw_tmul m₁ m₂, smul_smul, mul_comm p q,
            ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _),
            Units.val_one, one_zsmul]
  have hsmul : ∀ (z : M₁.M ⊗[R] M₂.M) c,
      fwdLin (dgExtAct M₁ M₂ c z) = dgExtAct M₂ M₁ ((tensorSwap A₁ A₂).toAlgebraHom c) (fwdLin z) := fun z c ↦ by
    induction c using dgaTensor_induction A₁ A₂ with
    | hzero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, map_zero, LinearMap.zero_apply]
    | hadd c₁ c₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply, h₁, h₂]
    | htmul r s c₁ c₂ =>
      induction z using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
      | tmul m₁ m₂ =>
        induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
        | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
        | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hu, hv]
        | @homogeneous p m₁ =>
          induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
          | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
          | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hu, hv]
          | @homogeneous q m₂ =>
            have hm₁c : op c₁.1 • m₁.1 ∈ M₁.grading (p + r) := M₁.smul_mem p r m₁.1 c₁.1 m₁.2 c₁.2
            have hm₂c : op c₂.1 • m₂.1 ∈ M₂.grading (q + s) := M₂.smul_mem q s m₂.1 c₂.1 m₂.2 c₂.2
            rw [dgExtAct_tmul M₁ M₂ c₁ c₂.1 m₁.1 m₂, map_zsmul, hsw_tmul ⟨_, hm₁c⟩ ⟨_, hm₂c⟩,
              hsw_tmul m₁ m₂, tensorSwap_tmul_hom A₁ A₂ c₁ c₂, map_zsmul,
              ← Int.cast_smul_eq_zsmul R ((r * s).negOnePow : ℤ), (dgExtAct M₂ M₁).map_smul,
              LinearMap.smul_apply, Int.cast_smul_eq_zsmul, dgExtAct_tmul M₂ M₁ c₂ c₁.1 m₂.1 m₁]
            simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
            congr 2
            rw [show r * q + (p + r) * (q + s) = (p * q + (r * s + s * p)) + 2 * (r * q) by ring,
              Int.negOnePow_add, Int.negOnePow_even (2 * (r * q)) ⟨r * q, by ring⟩, mul_one]
  have hgr : ∀ n z, z ∈ dgExtGrading M₁ M₂ n → fwdLin z ∈ dgExtGrading M₂ M₁ n :=
    fun n z hz ↦ by
      refine Submodule.span_induction (p := fun w _ ↦ fwdLin w ∈ dgExtGrading M₂ M₁ n)
        ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
        (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz
      rintro _ ⟨p, q, m₁, m₂, hm₁, hm₂, hpq, rfl⟩
      rw [hsw_tmul ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩, ← Int.cast_smul_eq_zsmul R, show n = q + p by omega]
      exact Submodule.smul_mem _ _ (dgExtTmul_mem M₂ M₁ hm₂ hm₁)
  have hgr_inv : ∀ n z, z ∈ dgExtGrading M₂ M₁ n → bwdLin z ∈ dgExtGrading M₁ M₂ n :=
    fun n z hz ↦ by
      refine Submodule.span_induction (p := fun w _ ↦ bwdLin w ∈ dgExtGrading M₁ M₂ n)
        ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
        (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz
      rintro _ ⟨q, p, m₂, m₁, hm₂, hm₁, hpq, rfl⟩
      rw [hsw_tmul ⟨m₂, hm₂⟩ ⟨m₁, hm₁⟩, ← Int.cast_smul_eq_zsmul R, show n = p + q by omega]
      exact Submodule.smul_mem _ _ (dgExtTmul_mem M₁ M₂ hm₁ hm₂)
  have hd : fwdLin.comp (dgExtDifferential M₁ M₂) = (dgExtDifferential M₂ M₁).comp fwdLin := by
    refine TensorProduct.ext' fun m₁ m₂ ↦ ?_
    induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add u v hu hv =>
      simp only [TensorProduct.add_tmul, LinearMap.comp_apply, map_add] at hu hv ⊢
      rw [hu, hv]
    | @homogeneous p m₁ =>
      induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add u v hu hv =>
        simp only [TensorProduct.tmul_add, LinearMap.comp_apply, map_add] at hu hv ⊢
        rw [hu, hv]
      | @homogeneous q m₂ =>
        have hdm₁ : M₁.d m₁.1 ∈ M₁.grading (p + 1) := M₁.d_mem p m₁.1 m₁.2
        have hdm₂ : M₂.d m₂.1 ∈ M₂.grading (q + 1) := M₂.d_mem q m₂.1 m₂.2
        change fwdLin (dgExtDifferential M₁ M₂ (m₁.1 ⊗ₜ[R] m₂.1)) =
          dgExtDifferential M₂ M₁ (fwdLin (m₁.1 ⊗ₜ[R] m₂.1))
        rw [dgExtDifferential_tmul M₁ M₂ p m₁ m₂.1, map_add, map_zsmul,
          hsw_tmul ⟨_, hdm₁⟩ m₂, hsw_tmul m₁ ⟨_, hdm₂⟩, hsw_tmul m₁ m₂, map_zsmul,
          dgExtDifferential_tmul M₂ M₁ q m₂ m₁.1]
        simp only [smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
        have h1 : (p + 1) * q = p * q + q := by ring
        have h2 : (p + p * (q + 1)).negOnePow = (p * q).negOnePow := by
          rw [show p + p * (q + 1) = p * q + 2 * p by ring, Int.negOnePow_add,
            Int.negOnePow_even (2 * p) ⟨p, by ring⟩, mul_one]
        rw [h1, h2]; abel
  exact
    { hom := { toFun := fwdLin, map_smul := hsmul, map_grading := hgr, map_d := hd }
      inv :=
        { toFun := bwdLin
          map_smul := fun w c ↦ by
            suffices h : ∀ u : M₂.M ⊗[R] M₁.M,
                bwdLin (dgExtAct M₂ M₁ ((tensorSwap A₁ A₂).toAlgebraHom c) u) =
                  dgExtAct M₁ M₂ c (bwdLin u) from h w
            intro u
            have h1 := congrArg bwdLin (hsmul (bwdLin u) c)
            rw [hleft, hright] at h1; exact h1.symm
          map_grading := hgr_inv
          map_d := LinearMap.ext fun w ↦ by
            suffices h : ∀ u : M₂.M ⊗[R] M₁.M,
                bwdLin (dgExtDifferential M₂ M₁ u) = dgExtDifferential M₁ M₂ (bwdLin u) from h w
            intro u
            have h1 := congrArg bwdLin (LinearMap.congr_fun hd (bwdLin u))
            change bwdLin (fwdLin (dgExtDifferential M₁ M₂ (bwdLin u))) =
              bwdLin (dgExtDifferential M₂ M₁ (fwdLin (bwdLin u))) at h1
            rw [hleft, hright] at h1; exact h1.symm }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hleft)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hright) }

/-- If a DGA isomorphism `φ : A ≃ B` (with inverse `ψ`) sends `A.idem i` to `B.idem (σ i)` for a
vertex equivalence `σ`, then `restrictScalars φ` preserves `HasFiniteVertexCell`! -/
theorem hasFiniteVertexCell_restrictScalars_of_idemEquiv
    {A B : FiniteDirectedDGA R} (φ : A.toDGA.Hom B.toDGA) (ψ : B.toDGA.Hom A.toDGA)
    (hψφ : ψ.comp φ = A.toDGA.idHom) (hφψ : φ.comp ψ = B.toDGA.idHom)
    (σ : Fin A.numVertices ≃ Fin B.numVertices)
    (hidem : ∀ i, φ.toAlgebraHom (A.idem i) = B.idem (σ i))
    {M : DifferentialGradedModule.{0, 0, 0} B.toDGA} (hM : B.HasFiniteVertexCell M) :
    A.HasFiniteVertexCell (restrictScalars φ M) := by
  have hψφ_app : ∀ a, ψ.toAlgebraHom (φ.toAlgebraHom a) = a := fun a ↦
    congrArg (fun u : A.toDGA.Hom A.toDGA ↦ u.toAlgebraHom a) hψφ
  have hφψ_app : ∀ b, φ.toAlgebraHom (ψ.toAlgebraHom b) = b := fun b ↦
    congrArg (fun u : B.toDGA.Hom B.toDGA ↦ u.toAlgebraHom b) hφψ
  have hψ_idem : ∀ j, ψ.toAlgebraHom (B.idem j) = A.idem (σ.symm j) := fun j ↦ by
    calc ψ.toAlgebraHom (B.idem j)
        = ψ.toAlgebraHom (B.idem (σ (σ.symm j))) := by rw [Equiv.apply_symm_apply]
      _ = ψ.toAlgebraHom (φ.toAlgebraHom (A.idem (σ.symm j))) := by rw [hidem]
      _ = A.idem (σ.symm j) := hψφ_app _
  induction hM with
  | of_subsingleton h => exact HasFiniteVertexCell.of_subsingleton h
  | vertexProj j =>
    let i := σ.symm j
    let fwd : A.vertexProj i ⟶ restrictScalars φ (B.vertexProj j) :=
      { toFun :=
          { toFun := fun x ↦ ⟨φ.toAlgebraHom x.1, by
              change B.idem j * φ.toAlgebraHom x.1 = φ.toAlgebraHom x.1
              have h1 : B.idem j = φ.toAlgebraHom (A.idem i) := by rw [hidem, Equiv.apply_symm_apply]
              rw [h1, ← map_mul, x.2]⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
        map_smul := fun x a ↦ Subtype.ext (map_mul _ x.1 a)
        map_grading := fun n x hx ↦ φ.map_grading n x.1 hx
        map_d := LinearMap.ext fun x ↦ Subtype.ext (φ.map_d x.1) }
    let bwd : restrictScalars φ (B.vertexProj j) ⟶ A.vertexProj i :=
      { toFun :=
          { toFun := fun y ↦ ⟨ψ.toAlgebraHom y.1, by
              change A.idem i * ψ.toAlgebraHom y.1 = ψ.toAlgebraHom y.1
              rw [← hψ_idem j, ← map_mul, y.2]⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
        map_smul := fun y a ↦ Subtype.ext (by
          change ψ.toAlgebraHom (y.1 * φ.toAlgebraHom a) = ψ.toAlgebraHom y.1 * a
          rw [map_mul, hψφ_app])
        map_grading := fun n y hy ↦ ψ.map_grading n y.1 hy
        map_d := LinearMap.ext fun y ↦ Subtype.ext (ψ.map_d y.1) }
    have e : A.vertexProj i ≅ restrictScalars φ (B.vertexProj j) :=
      { hom := fwd, inv := bwd
        hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext (hψφ_app x.1))
        inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ Subtype.ext (hφψ_app y.1)) }
    exact HasFiniteVertexCell.iso e (HasFiniteVertexCell.vertexProj i)
  | shift hK k ih =>
    -- `restrictScalars φ (shift K k)` is definitionally equal to `shift (restrictScalars φ K) k`!
    exact HasFiniteVertexCell.iso (Iso.refl _) (ih.shift k)
  | directSumFin hF ih =>
    exact HasFiniteVertexCell.iso
      { hom := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
        inv := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
        hom_inv_id := rfl, inv_hom_id := rfl }
      (HasFiniteVertexCell.directSumFin ih)
  | cone f hK hL ihK ihL =>
    let f' : restrictScalars φ _ ⟶ restrictScalars φ _ := (restrictScalarsFunctor φ).map f
    let fwd : coneModule f' ⟶ restrictScalars φ (coneModule f) :=
      { toFun := LinearMap.id
        map_smul := fun _ _ ↦ rfl
        map_grading := fun _ _ hz ↦ hz
        map_d := rfl }
    let bwd : restrictScalars φ (coneModule f) ⟶ coneModule f' :=
      { toFun := LinearMap.id
        map_smul := fun _ _ ↦ rfl
        map_grading := fun _ _ hz ↦ hz
        map_d := rfl }
    exact HasFiniteVertexCell.iso ⟨fwd, bwd, rfl, rfl⟩
      (HasFiniteVertexCell.cone f' ihK ihL)
  | iso e hK ih =>
    exact HasFiniteVertexCell.iso ((restrictScalarsFunctor φ).mapIso e) ih

private theorem hasFiniteVertexCell_dgExtModule_left_base (B₁ B₂ : FiniteDirectedDGA R)
    {N₁ : DifferentialGradedModule.{0, 0, 0} B₁.toDGA} (hN₁ : B₁.HasFiniteVertexCell N₁)
    (j : Fin B₂.numVertices) :
    (B₁.tensorFD B₂).HasFiniteVertexCell (dgExtModule N₁ (B₂.vertexProj j)) := by
  induction hN₁ with
  | @of_subsingleton K hsub =>
    have := hsub
    refine HasFiniteVertexCell.of_subsingleton ⟨fun x y ↦ ?_⟩
    have hz : ∀ u : K.M ⊗[R] (B₂.vertexProj j).M, u = 0 := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | add a b ha hb => rw [ha, hb, add_zero]
      | tmul m₁ m₂ => rw [Subsingleton.elim m₁ 0, TensorProduct.zero_tmul]
    exact (hz x).trans (hz y).symm
  | vertexProj i =>
    exact HasFiniteVertexCell.iso (dgExtModule_vertexProj_iso B₁ B₂ i j).symm
      (HasFiniteVertexCell.vertexProj _)
  | shift hK k ih =>
    exact HasFiniteVertexCell.iso (dgExtModule_shift_left_iso _ (B₂.vertexProj j) k).symm
      (ih.shift k)
  | directSumFin hF ih =>
    exact HasFiniteVertexCell.iso (dgExtModule_directSum_left_iso _ (B₂.vertexProj j)).symm
      (HasFiniteVertexCell.directSumFin ih)
  | cone f hK hL ihK ihL =>
    exact HasFiniteVertexCell.iso (dgExtModule_cone_left_iso f (B₂.vertexProj j)).symm
      (HasFiniteVertexCell.cone (dgExtMap f (𝟙 _)) ihK ihL)
  | iso e hK ih =>
    exact HasFiniteVertexCell.iso (dgExtModuleIso e (Iso.refl _)) ih

/-- `HasFiniteVertexCell` is preserved by exterior tensor product `dgExtModule`! -/
theorem hasFiniteVertexCell_dgExtModule (A₁ A₂ : FiniteDirectedDGA R)
    {M₁ : DifferentialGradedModule.{0, 0, 0} A₁.toDGA}
    {M₂ : DifferentialGradedModule.{0, 0, 0} A₂.toDGA}
    (h₁ : A₁.HasFiniteVertexCell M₁) (h₂ : A₂.HasFiniteVertexCell M₂) :
    (A₁.tensorFD A₂).HasFiniteVertexCell (dgExtModule M₁ M₂) := by
  induction h₁ with
  | @of_subsingleton K hsub =>
    have := hsub
    refine HasFiniteVertexCell.of_subsingleton ⟨fun x y ↦ ?_⟩
    have hz : ∀ u : K.M ⊗[R] M₂.M, u = 0 := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | add a b ha hb => rw [ha, hb, add_zero]
      | tmul m₁ m₂ => rw [Subsingleton.elim m₁ 0, TensorProduct.zero_tmul]
    exact (hz x).trans (hz y).symm
  | shift hK k ih =>
    exact HasFiniteVertexCell.iso (dgExtModule_shift_left_iso _ M₂ k).symm (ih.shift k)
  | directSumFin hF ih =>
    exact HasFiniteVertexCell.iso (dgExtModule_directSum_left_iso _ M₂).symm
      (HasFiniteVertexCell.directSumFin ih)
  | cone f hK hL ihK ihL =>
    exact HasFiniteVertexCell.iso (dgExtModule_cone_left_iso f M₂).symm
      (HasFiniteVertexCell.cone (dgExtMap f (𝟙 M₂)) ihK ihL)
  | iso e hK ih =>
    exact HasFiniteVertexCell.iso (dgExtModuleIso e (Iso.refl M₂)) ih
  | vertexProj i =>
    have hsw : (A₂.tensorFD A₁).HasFiniteVertexCell (dgExtModule M₂ (A₁.vertexProj i)) :=
      hasFiniteVertexCell_dgExtModule_left_base A₂ A₁ h₂ i
    let σ : Fin (A₁.numVertices * A₂.numVertices) ≃ Fin (A₂.numVertices * A₁.numVertices) :=
      finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
    have hσ_symm : ∀ k, finProdFinEquiv.symm (σ k) = Prod.swap (finProdFinEquiv.symm k) := fun k ↦ by
      simp [σ]
    have hidem : ∀ k, (tensorSwap A₁.toDGA A₂.toDGA).toAlgebraHom ((A₁.tensorFD A₂).idem k) =
        (A₂.tensorFD A₁).idem (σ k) := fun k ↦ by
      let k' : Fin (A₁.numVertices * A₂.numVertices) := k
      change (tensorSwap A₁.toDGA A₂.toDGA).toAlgebraHom
        (GradedTensorProduct.of R A₁.toDGA.grading A₂.toDGA.grading
          (A₁.idem (finProdFinEquiv.symm k').1 ⊗ₜ[R] A₂.idem (finProdFinEquiv.symm k').2)) =
        GradedTensorProduct.of R A₂.toDGA.grading A₁.toDGA.grading
          (A₂.idem (finProdFinEquiv.symm (σ k')).1 ⊗ₜ[R] A₁.idem (finProdFinEquiv.symm (σ k')).2)
      rw [tensorSwap_tmul_hom A₁.toDGA A₂.toDGA ⟨_, A₁.idem_deg0 _⟩ ⟨_, A₂.idem_deg0 _⟩,
        mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, hσ_symm k']
      rfl
    have hres : (A₁.tensorFD A₂).HasFiniteVertexCell
        (restrictScalars (tensorSwap A₁.toDGA A₂.toDGA) (dgExtModule M₂ (A₁.vertexProj i))) :=
      hasFiniteVertexCell_restrictScalars_of_idemEquiv
        (A := A₁.tensorFD A₂) (B := A₂.tensorFD A₁)
        (tensorSwap A₁.toDGA A₂.toDGA) (tensorSwap A₂.toDGA A₁.toDGA)
        (tensorSwap_comp_self A₁.toDGA A₂.toDGA) (tensorSwap_comp_self A₂.toDGA A₁.toDGA)
        σ hidem hsw
    exact HasFiniteVertexCell.iso (dgExtModule_swap_iso (A₁.vertexProj i) M₂).symm hres

end DGExtFiniteVertexCell

end IntegralARC.Lift
