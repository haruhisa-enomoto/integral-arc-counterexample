module

public import IntegralARC.BaseChange.Grading
public import IntegralARC.Line.LineAlgModules
public import Mathlib.Algebra.Ring.TransferInstance

/-! # Scalar extension of an integral DG algebra

Both the algebra and its modules acquire their grading from the same
direct-sum comparison. The wrappers separate the given integer actions
from the canonical actions on the tensor factors.
-/

@[expose] public noncomputable section

namespace IntegralARC.Line

open TensorProduct
open IntegralARC.BaseChange

universe u

/-- Wrapper exposing only the `AddCommGroup` (and canonical `ℤ`-module) structure of `X`,
eliminating any definitional mismatch with a custom `Algebra ℤ` / `Module ℤ` instance. -/
@[ext]
structure AsAb (X : Type 0) [AddCommGroup X] : Type 0 where
  val : X

namespace AsAb

variable {X : Type 0} [AddCommGroup X]

instance : AddCommGroup (AsAb X) :=
  Equiv.addCommGroup
    { toFun := AsAb.val
      invFun := AsAb.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp] lemma val_zero : (0 : AsAb X).val = 0 := rfl
@[simp] lemma val_add (x y : AsAb X) : (x + y).val = x.val + y.val := rfl
@[simp] lemma val_neg (x : AsAb X) : (-x).val = -x.val := rfl
@[simp] lemma val_sub (x y : AsAb X) : (x - y).val = x.val - y.val := rfl
@[simp] lemma val_zsmul (n : ℤ) (x : AsAb X) : (n • x).val = n • x.val := rfl

/-- Use the canonical integer action on the target. -/
def wrap [Module ℤ X] : X ≃ₗ[ℤ] AsAb X where
  toFun := AsAb.mk
  invFun := AsAb.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' n x := by
    apply AsAb.ext
    rw [val_zsmul]
    simpa only [Int.cast_id, RingHom.id_apply] using Int.cast_smul_eq_zsmul ℤ n x

end AsAb

/-- Wrapper exposing only the `Ring` (and canonical `Ring.toIntAlgebra`) structure of `A`,
eliminating any definitional mismatch with `T.algebra : Algebra ℤ T.A`. -/
@[ext]
structure AsRing (A : Type 0) [Ring A] : Type 0 where
  val : A

namespace AsRing

variable {A : Type 0} [Ring A]

instance : Ring (AsRing A) :=
  Equiv.ring
    { toFun := AsRing.val
      invFun := AsRing.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp] lemma val_zero : (0 : AsRing A).val = 0 := rfl
@[simp] lemma val_one : (1 : AsRing A).val = 1 := rfl
@[simp] lemma val_add (x y : AsRing A) : (x + y).val = x.val + y.val := rfl
@[simp] lemma val_mul (x y : AsRing A) : (x * y).val = x.val * y.val := rfl
@[simp] lemma val_neg (x : AsRing A) : (-x).val = -x.val := rfl
@[simp] lemma val_sub (x y : AsRing A) : (x - y).val = x.val - y.val := rfl
@[simp] lemma val_zsmul (n : ℤ) (x : AsRing A) : (n • x).val = n • x.val := rfl

/-- Use the canonical integer action on the target. -/
def wrap [Module ℤ A] : A ≃ₗ[ℤ] AsRing A where
  toFun := AsRing.mk
  invFun := AsRing.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' n x := by
    apply AsRing.ext
    rw [val_zsmul]
    simpa only [Int.cast_id, RingHom.id_apply] using Int.cast_smul_eq_zsmul ℤ n x

end AsRing

section BaseChangeDGA

/-- Underlying `R`-algebra carrier `R ⊗[ℤ] AsRing T.A` for `baseChangeDGA R T`. -/
abbrev BaseDGACarrier (R : Type u) [CommRing R] (T : DifferentialGradedAlgebra.{0, 0} ℤ) :
    Type u :=
  R ⊗[ℤ] AsRing T.A

namespace BaseDGACarrier

variable {R : Type u} [CommRing R] {T : DifferentialGradedAlgebra.{0, 0} ℤ}

/-- `ℤ`-linear subtype inclusion `AsAb (T.grading n) →ₗ[ℤ] AsRing T.A`. -/
def subtypeZ (T : DifferentialGradedAlgebra.{0, 0} ℤ) (n : ℤ) :
    AsAb (T.grading n) →ₗ[ℤ] AsRing T.A :=
  ({ toFun := fun x ↦ ⟨x.val.1⟩
     map_zero' := rfl
     map_add' := fun _ _ ↦ rfl } : AsAb (T.grading n) →+ AsRing T.A).toIntLinearMap

/-- `ℤ`-linear projection `AsRing T.A →ₗ[ℤ] AsAb (T.grading n)`. -/
def projZ (T : DifferentialGradedAlgebra.{0, 0} ℤ) (n : ℤ) :
    AsRing T.A →ₗ[ℤ] AsAb (T.grading n) :=
  ({ toFun := fun a ↦ ⟨DirectSum.decompose T.grading a.val n⟩
     map_zero' := by apply AsAb.ext; simp
     map_add' := fun a b ↦ by apply AsAb.ext; simp } :
    AsRing T.A →+ AsAb (T.grading n)).toIntLinearMap

/-- `ℤ`-linear differential `AsRing T.A →ₗ[ℤ] AsRing T.A`. -/
def diffZ (T : DifferentialGradedAlgebra.{0, 0} ℤ) :
    AsRing T.A →ₗ[ℤ] AsRing T.A :=
  ({ toFun := fun a ↦ ⟨T.d a.val⟩
     map_zero' := by apply AsRing.ext; exact map_zero T.d
     map_add' := fun a b ↦ by apply AsRing.ext; exact map_add T.d a.val b.val } :
    AsRing T.A →+ AsRing T.A).toIntLinearMap

lemma projZ_comp_subtypeZ (T : DifferentialGradedAlgebra.{0, 0} ℤ) (n : ℤ) :
    (projZ T n).comp (subtypeZ T n) = LinearMap.id := by
  ext x
  change (DirectSum.decompose T.grading x.val.1 n : T.A) = x.val.1
  exact DirectSum.decompose_of_mem_same T.grading x.val.2

/-- Inclusion `R ⊗[ℤ] AsAb (T.grading n) →ₗ[R] BaseDGACarrier R T`. -/
def inclR (R : Type u) [CommRing R] (T : DifferentialGradedAlgebra.{0, 0} ℤ) (n : ℤ) :
    (R ⊗[ℤ] AsAb (T.grading n)) →ₗ[R] BaseDGACarrier R T :=
  (subtypeZ T n).baseChange R

/-- Projection `BaseDGACarrier R T →ₗ[R] R ⊗[ℤ] AsAb (T.grading n)`. -/
def projR (R : Type u) [CommRing R] (T : DifferentialGradedAlgebra.{0, 0} ℤ) (n : ℤ) :
    BaseDGACarrier R T →ₗ[R] (R ⊗[ℤ] AsAb (T.grading n)) :=
  (projZ T n).baseChange R

lemma projR_comp_inclR (R : Type u) [CommRing R] (T : DifferentialGradedAlgebra.{0, 0} ℤ) (n : ℤ) :
    (projR R T n).comp (inclR R T n) = LinearMap.id := by
  rw [projR, inclR, ← LinearMap.baseChange_comp, projZ_comp_subtypeZ, LinearMap.baseChange_id]

lemma inclR_injective (R : Type u) [CommRing R] (T : DifferentialGradedAlgebra.{0, 0} ℤ) (n : ℤ) :
    Function.Injective (inclR R T n) :=
  Function.LeftInverse.injective fun x ↦ by
    have h := LinearMap.congr_fun (projR_comp_inclR R T n) x
    simpa using h

/-- Degree-`n` graded piece of `BaseDGACarrier R T`. -/
def grading (R : Type u) [CommRing R] (T : DifferentialGradedAlgebra.{0, 0} ℤ) (n : ℤ) :
    Submodule R (BaseDGACarrier R T) :=
  LinearMap.range (inclR R T n)

/-- Canonical `R`-linear equivalence `(R ⊗[ℤ] AsAb (T.grading n)) ≃ₗ[R] grading R T n`. -/
def gradingEquiv (R : Type u) [CommRing R] (T : DifferentialGradedAlgebra.{0, 0} ℤ) (n : ℤ) :
    (R ⊗[ℤ] AsAb (T.grading n)) ≃ₗ[R] grading R T n :=
  LinearEquiv.ofInjective (inclR R T n) (inclR_injective R T n)

lemma tmul_mem_grading {n : ℤ} (r : R) {x : T.A} (hx : x ∈ T.grading n) :
    (r ⊗ₜ[ℤ] (⟨x⟩ : AsRing T.A) : BaseDGACarrier R T) ∈ grading R T n :=
  ⟨r ⊗ₜ[ℤ] ⟨⟨x, hx⟩⟩, rfl⟩

/-- Distribute scalar extension over the homogeneous pieces of the algebra. -/
@[instance_reducible] def decomposition (R : Type u) [CommRing R]
    (T : DifferentialGradedAlgebra.{0, 0} ℤ) : DirectSum.Decomposition (grading R T) :=
  letI : Module ℤ T.A := T.isAlg.toModule
  letI (i : ℤ) : Module ℤ (T.grading i) := (T.grading i).module
  Grading.decomposition T.grading (grading R T)
    (LinearEquiv.baseChange ℤ R _ _ AsRing.wrap)
    (fun n ↦ LinearEquiv.baseChange ℤ R _ _ AsAb.wrap ≪≫ₗ gradingEquiv R T n)
    (fun _ _ _ ↦ rfl)

instance instGradedMonoid : SetLike.GradedMonoid (grading R T) where
  one_mem := by
    have h1 : (1 : BaseDGACarrier R T) = (1 : R) ⊗ₜ[ℤ] (⟨1⟩ : AsRing T.A) :=
      Algebra.TensorProduct.one_def
    rw [h1]
    exact tmul_mem_grading 1 (SetLike.one_mem_graded T.grading)
  mul_mem i j x y hx hy := by
    rcases hx with ⟨u, rfl⟩
    rcases hy with ⟨v, rfl⟩
    induction u using TensorProduct.inductionOn with
    | tmul r a =>
      induction v using TensorProduct.inductionOn with
      | tmul s b =>
        change (r ⊗ₜ[ℤ] (⟨a.val.1⟩ : AsRing T.A)) * (s ⊗ₜ[ℤ] (⟨b.val.1⟩ : AsRing T.A)) ∈
          grading R T (i + j)
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact tmul_mem_grading (r * s) (SetLike.mul_mem_graded a.val.2 b.val.2)
      | add v₁ v₂ h₁ h₂ =>
        rw [map_add, mul_add]
        exact add_mem h₁ h₂
    | add u₁ u₂ h₁ h₂ =>
      rw [map_add, add_mul]
      exact add_mem h₁ h₂

instance instGradedAlgebra (R : Type u) [CommRing R] (T : DifferentialGradedAlgebra.{0, 0} ℤ) :
    GradedAlgebra (grading R T) :=
  { (instGradedMonoid : SetLike.GradedMonoid (grading R T)), decomposition R T with }

/-- Differential on `BaseDGACarrier R T`. -/
def diff (R : Type u) [CommRing R] (T : DifferentialGradedAlgebra.{0, 0} ℤ) :
    BaseDGACarrier R T →ₗ[R] BaseDGACarrier R T :=
  (diffZ T).baseChange R

lemma diff_tmul (r : R) (a : T.A) :
    diff R T (r ⊗ₜ[ℤ] ⟨a⟩) = r ⊗ₜ[ℤ] ⟨T.d a⟩ :=
  LinearMap.baseChange_tmul (diffZ T) r ⟨a⟩

end BaseDGACarrier

/-- Base change of a differential graded `ℤ`-algebra `T` to a commutative ring `R`. -/
abbrev baseChangeDGA (R : Type u) [CommRing R] (T : DifferentialGradedAlgebra.{0, 0} ℤ) :
    DifferentialGradedAlgebra.{u, u} R where
  A := BaseDGACarrier R T
  grading := BaseDGACarrier.grading R T
  d := BaseDGACarrier.diff R T
  d_comp_d := by
    rw [BaseDGACarrier.diff, ← LinearMap.baseChange_comp]
    have h0 : (BaseDGACarrier.diffZ T).comp (BaseDGACarrier.diffZ T) = 0 :=
      LinearMap.ext fun a ↦ AsRing.ext (congrArg (fun f ↦ f a.val) T.d_comp_d)
    rw [h0, LinearMap.baseChange_zero]
  d_mem n x hx := by
    rcases hx with ⟨u, rfl⟩
    induction u using TensorProduct.inductionOn with
    | tmul r a =>
      change BaseDGACarrier.diff R T (r ⊗ₜ[ℤ] ⟨a.val.1⟩) ∈ BaseDGACarrier.grading R T (n + 1)
      rw [BaseDGACarrier.diff_tmul]
      exact BaseDGACarrier.tmul_mem_grading r (T.d_mem n a.val.1 a.val.2)
    | add u₁ u₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact add_mem h₁ h₂
  leibniz n m x y hx hy := by
    rcases hx with ⟨u, rfl⟩
    rcases hy with ⟨v, rfl⟩
    induction u using TensorProduct.inductionOn with
    | tmul r a =>
      induction v using TensorProduct.inductionOn with
      | tmul s b =>
        change BaseDGACarrier.diff R T ((r ⊗ₜ[ℤ] ⟨a.val.1⟩) * (s ⊗ₜ[ℤ] ⟨b.val.1⟩)) =
          BaseDGACarrier.diff R T (r ⊗ₜ[ℤ] ⟨a.val.1⟩) * (s ⊗ₜ[ℤ] ⟨b.val.1⟩) +
            (n.negOnePow : ℤ) • ((r ⊗ₜ[ℤ] ⟨a.val.1⟩) * BaseDGACarrier.diff R T (s ⊗ₜ[ℤ] ⟨b.val.1⟩))
        rw [Algebra.TensorProduct.tmul_mul_tmul, BaseDGACarrier.diff_tmul,
          BaseDGACarrier.diff_tmul, BaseDGACarrier.diff_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        change (r * s) ⊗ₜ[ℤ] (⟨T.d (a.val.1 * b.val.1)⟩ : AsRing T.A) =
          (r * s) ⊗ₜ[ℤ] (⟨T.d a.val.1 * b.val.1⟩ : AsRing T.A) +
            (n.negOnePow : ℤ) • ((r * s) ⊗ₜ[ℤ] (⟨a.val.1 * T.d b.val.1⟩ : AsRing T.A))
        have hleib : T.d (a.val.1 * b.val.1) =
            T.d a.val.1 * b.val.1 + (n.negOnePow : ℤ) • (a.val.1 * T.d b.val.1) := by
          have h := T.leibniz n m a.val.1 b.val.1 a.val.2 b.val.2
          have hmod : (Algebra.toModule : Module ℤ T.A) = AddCommGroup.toIntModule T.A :=
            Subsingleton.elim _ _
          have hsmul : ∀ (k : ℤ) (z : T.A),
              @HSMul.hSMul ℤ T.A T.A (@instHSMul _ _ (Algebra.toModule : Module ℤ T.A).toSMul) k z =
                k • z := fun k z ↦ by rw [hmod]
          simpa [hsmul] using h
        rw [hleib]
        have h1 : (⟨T.d a.val.1 * b.val.1 + (n.negOnePow : ℤ) • (a.val.1 * T.d b.val.1)⟩ : AsRing T.A) =
            ⟨T.d a.val.1 * b.val.1⟩ + (n.negOnePow : ℤ) • ⟨a.val.1 * T.d b.val.1⟩ := rfl
        rw [h1, TensorProduct.tmul_add, TensorProduct.tmul_smul]
      | add v₁ v₂ h₁ h₂ =>
        simp only [map_add, mul_add, smul_add, h₁, h₂]
        abel
    | add u₁ u₂ h₁ h₂ =>
      simp only [map_add, add_mul, smul_add, h₁, h₂]
      abel

instance instIsSupportedInBaseChangeDGA (R : Type u) [CommRing R]
    (T : DifferentialGradedAlgebra.{0, 0} ℤ) {d : ℕ} [IsSupportedIn T d] :
    IsSupportedIn (baseChangeDGA R T) d where
  grading_eq_bot n hn := by
    ext x
    simp only [Submodule.mem_bot]
    constructor
    · rintro ⟨u, rfl⟩
      have hbot : T.grading n = ⊥ := IsSupportedIn.grading_eq_bot n hn
      induction u using TensorProduct.inductionOn with
      | tmul r a =>
        have ha : a.val.1 = 0 := (SetLike.ext_iff.mp hbot a.val.1).mp a.val.2
        change r ⊗ₜ[ℤ] (⟨a.val.1⟩ : AsRing T.A) = 0
        rw [ha]; exact TensorProduct.tmul_zero (AsRing T.A) r
      | add u₁ u₂ h₁ h₂ =>
        change BaseDGACarrier.inclR R T n (u₁ + u₂) = 0
        rw [map_add, h₁, h₂, add_zero]
    · rintro rfl; exact zero_mem _

end BaseChangeDGA

end IntegralARC.Line
