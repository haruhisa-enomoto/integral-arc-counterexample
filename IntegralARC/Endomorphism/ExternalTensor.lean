/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Endomorphism.TriangularAlgebra
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # External tensor products of modules

The actions of S₁ and S₂ on the two factors of X₁ ⊗ X₂ commute. The type
`BoxMod` carries the induced action of S₁ ⊗ S₂. Tensoring with a free
module in the second variable gives an exact functor in the first.
-/

@[expose] public section

universe u

open CategoryTheory Abelian Limits IntegralARC.Endomorphism
open scoped TensorProduct

namespace IntegralARC

section BoxMod

variable (R : Type u) [CommRing R]
  (S₁ : Type u) [Ring S₁] [Algebra R S₁]
  (S₂ : Type u) [Ring S₂] [Algebra R S₂]

/-- Diamond-free wrapper around `X₁ ⊗[R] X₂` carrying the left `(S₁ ⊗[R] S₂)`-module structure. -/
structure BoxMod
    (X₁ : Type u) [AddCommGroup X₁] [Module R X₁] [Module S₁ X₁] [IsScalarTower R S₁ X₁]
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂] where
  val : X₁ ⊗[R] X₂

namespace BoxMod

variable {R S₁ S₂}
  {X₁ : Type u} [AddCommGroup X₁] [Module R X₁] [Module S₁ X₁] [IsScalarTower R S₁ X₁]
  {X₂ : Type u} [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂]

@[ext]
lemma ext {x y : BoxMod R S₁ S₂ X₁ X₂} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Underlying equivalence `BoxMod R S₁ S₂ X₁ X₂ ≃ X₁ ⊗[R] X₂`. -/
def valEquiv : BoxMod R S₁ S₂ X₁ X₂ ≃ (X₁ ⊗[R] X₂) where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (BoxMod R S₁ S₂ X₁ X₂) :=
  valEquiv.addCommGroup

instance instModuleR : Module R (BoxMod R S₁ S₂ X₁ X₂) where
  smul r x := ⟨r • x.val⟩
  one_smul x := ext (one_smul R x.val)
  mul_smul r₁ r₂ x := ext (mul_smul r₁ r₂ x.val)
  smul_zero r := ext (smul_zero r)
  smul_add r x y := ext (smul_add r x.val y.val)
  add_smul r₁ r₂ x := ext (add_smul r₁ r₂ x.val)
  zero_smul x := ext (zero_smul R x.val)

/-- `R`-linear equivalence `BoxMod R S₁ S₂ X₁ X₂ ≃ₗ[R] X₁ ⊗[R] X₂`. -/
def valLinearEquiv : BoxMod R S₁ S₂ X₁ X₂ ≃ₗ[R] (X₁ ⊗[R] X₂) where
  toEquiv := valEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFree [Module.Free R X₁] [Module.Free R X₂] :
    Module.Free R (BoxMod R S₁ S₂ X₁ X₂) :=
  Module.Free.of_equiv valLinearEquiv.symm

instance instFinite [Module.Finite R X₁] [Module.Finite R X₂] :
    Module.Finite R (BoxMod R S₁ S₂ X₁ X₂) :=
  Module.Finite.equiv valLinearEquiv.symm

/-- Algebra homomorphism `S₁ ⊗[R] S₂ →ₐ[R] Module.End R (X₁ ⊗[R] X₂)`. -/
noncomputable def actionAlgHom : S₁ ⊗[R] S₂ →ₐ[R] Module.End R (X₁ ⊗[R] X₂) :=
  Algebra.TensorProduct.lift
    { toFun := fun s₁ ↦
        ({ toFun := fun x₁ ↦ s₁ • x₁
           map_add' := smul_add s₁
           map_smul' := fun r x₁ ↦ by
             change s₁ • (r • x₁) = r • (s₁ • x₁)
             rw [← smul_one_smul S₁ r x₁, ← mul_smul, ← smul_one_smul S₁ r (s₁ • x₁), ← mul_smul]
             congr 1; rw [← Algebra.algebraMap_eq_smul_one, Algebra.commutes] } :
          X₁ →ₗ[R] X₁).rTensor X₂
      map_one' := by
        apply TensorProduct.ext'; intro x₁ x₂
        change ((1 : S₁) • x₁) ⊗ₜ[R] x₂ = x₁ ⊗ₜ[R] x₂; rw [one_smul]
      map_mul' := fun s₁ s₁' ↦ by
        apply TensorProduct.ext'; intro x₁ x₂
        change ((s₁ * s₁') • x₁) ⊗ₜ[R] x₂ = (s₁ • (s₁' • x₁)) ⊗ₜ[R] x₂; rw [mul_smul]
      map_zero' := by
        apply TensorProduct.ext'; intro x₁ x₂
        change ((0 : S₁) • x₁) ⊗ₜ[R] x₂ = 0; rw [zero_smul, TensorProduct.zero_tmul]
      map_add' := fun s₁ s₁' ↦ by
        apply TensorProduct.ext'; intro x₁ x₂
        change ((s₁ + s₁') • x₁) ⊗ₜ[R] x₂ = (s₁ • x₁) ⊗ₜ[R] x₂ + (s₁' • x₁) ⊗ₜ[R] x₂
        rw [add_smul, TensorProduct.add_tmul]
      commutes' := fun r ↦ by
        apply TensorProduct.ext'; intro x₁ x₂
        change (algebraMap R S₁ r • x₁) ⊗ₜ[R] x₂ = r • (x₁ ⊗ₜ[R] x₂)
        rw [algebraMap_smul, TensorProduct.smul_tmul'] }
    { toFun := fun s₂ ↦
        ({ toFun := fun x₂ ↦ s₂ • x₂
           map_add' := smul_add s₂
           map_smul' := fun r x₂ ↦ by
             change s₂ • (r • x₂) = r • (s₂ • x₂)
             rw [← smul_one_smul S₂ r x₂, ← mul_smul, ← smul_one_smul S₂ r (s₂ • x₂), ← mul_smul]
             congr 1; rw [← Algebra.algebraMap_eq_smul_one, Algebra.commutes] } :
          X₂ →ₗ[R] X₂).lTensor X₁
      map_one' := by
        apply TensorProduct.ext'; intro x₁ x₂
        change x₁ ⊗ₜ[R] ((1 : S₂) • x₂) = x₁ ⊗ₜ[R] x₂; rw [one_smul]
      map_mul' := fun s₂ s₂' ↦ by
        apply TensorProduct.ext'; intro x₁ x₂
        change x₁ ⊗ₜ[R] ((s₂ * s₂') • x₂) = x₁ ⊗ₜ[R] (s₂ • (s₂' • x₂)); rw [mul_smul]
      map_zero' := by
        apply TensorProduct.ext'; intro x₁ x₂
        change x₁ ⊗ₜ[R] ((0 : S₂) • x₂) = 0; rw [zero_smul, TensorProduct.tmul_zero]
      map_add' := fun s₂ s₂' ↦ by
        apply TensorProduct.ext'; intro x₁ x₂
        change x₁ ⊗ₜ[R] ((s₂ + s₂') • x₂) = x₁ ⊗ₜ[R] (s₂ • x₂) + x₁ ⊗ₜ[R] (s₂' • x₂)
        rw [add_smul, TensorProduct.tmul_add]
      commutes' := fun r ↦ by
        apply TensorProduct.ext'; intro x₁ x₂
        change x₁ ⊗ₜ[R] (algebraMap R S₂ r • x₂) = r • (x₁ ⊗ₜ[R] x₂)
        rw [algebraMap_smul, TensorProduct.tmul_smul] }
    fun s₁ s₂ ↦ by
      apply TensorProduct.ext'; intro x₁ x₂
      rfl

noncomputable instance instModuleTensor : Module (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ X₂) where
  smul a x := ⟨actionAlgHom a x.val⟩
  one_smul x := ext (by change actionAlgHom 1 x.val = x.val; rw [map_one]; rfl)
  mul_smul a b x := ext (by change actionAlgHom (a * b) x.val = _; rw [map_mul]; rfl)
  smul_zero a := ext (by change actionAlgHom a 0 = 0; exact map_zero _)
  smul_add a x y := ext (by change actionAlgHom a (x.val + y.val) = _; exact map_add _ x.val y.val)
  add_smul a b x := ext (by change actionAlgHom (a + b) x.val = _; rw [map_add]; rfl)
  zero_smul x := ext (by change actionAlgHom 0 x.val = 0; rw [map_zero]; rfl)

@[simp]
lemma smul_tmul (s₁ : S₁) (s₂ : S₂) (x₁ : X₁) (x₂ : X₂) :
    ((s₁ ⊗ₜ[R] s₂) • (⟨x₁ ⊗ₜ[R] x₂⟩ : BoxMod R S₁ S₂ X₁ X₂)) =
      ⟨(s₁ • x₁) ⊗ₜ[R] (s₂ • x₂)⟩ := by
  ext
  change actionAlgHom (s₁ ⊗ₜ[R] s₂) (x₁ ⊗ₜ[R] x₂) = (s₁ • x₁) ⊗ₜ[R] (s₂ • x₂)
  simp [actionAlgHom]

instance instIsScalarTower : IsScalarTower R (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ X₂) where
  smul_assoc r a x := by
    ext
    change actionAlgHom (r • a) x.val = r • actionAlgHom a x.val
    rw [map_smul]; rfl

/-- Tensor product of an `S₁`-linear map and an `S₂`-linear map as an `(S₁ ⊗[R] S₂)`-linear map. -/
noncomputable def map {Y₁ : Type u} [AddCommGroup Y₁] [Module R Y₁] [Module S₁ Y₁]
    [IsScalarTower R S₁ Y₁]
    {Y₂ : Type u} [AddCommGroup Y₂] [Module R Y₂] [Module S₂ Y₂] [IsScalarTower R S₂ Y₂]
    (f₁ : X₁ →ₗ[S₁] Y₁) (f₂ : X₂ →ₗ[S₂] Y₂) :
    BoxMod R S₁ S₂ X₁ X₂ →ₗ[S₁ ⊗[R] S₂] BoxMod R S₁ S₂ Y₁ Y₂ where
  toFun x := ⟨TensorProduct.map (f₁.restrictScalars R) (f₂.restrictScalars R) x.val⟩
  map_add' x y := ext (map_add _ x.val y.val)
  map_smul' a x := by
    induction a using TensorProduct.inductionOn with
    | add a₁ a₂ ha₁ ha₂ =>
      apply ext
      have h1 := congrArg val ha₁
      have h2 := congrArg val ha₂
      change (TensorProduct.map (f₁.restrictScalars R) (f₂.restrictScalars R))
        (actionAlgHom (a₁ + a₂) x.val) =
        actionAlgHom (a₁ + a₂)
          (TensorProduct.map (f₁.restrictScalars R) (f₂.restrictScalars R) x.val)
      rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply]
      exact congrArg₂ (· + ·) h1 h2
    | tmul s₁ s₂ =>
      rcases x with ⟨v⟩
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ hv₁ hv₂ =>
        apply ext
        have h1 := congrArg val hv₁
        have h2 := congrArg val hv₂
        change TensorProduct.map (f₁.restrictScalars R) (f₂.restrictScalars R)
          (actionAlgHom (s₁ ⊗ₜ[R] s₂) (v₁ + v₂)) =
          actionAlgHom (s₁ ⊗ₜ[R] s₂)
            (TensorProduct.map (f₁.restrictScalars R) (f₂.restrictScalars R) (v₁ + v₂))
        rw [map_add, map_add, map_add, map_add]
        exact congrArg₂ (· + ·) h1 h2
      | tmul x₁ x₂ =>
        change (⟨(f₁ (s₁ • x₁)) ⊗ₜ[R] (f₂ (s₂ • x₂))⟩ : BoxMod R S₁ S₂ Y₁ Y₂) =
          (s₁ ⊗ₜ[R] s₂) • ⟨f₁ x₁ ⊗ₜ[R] f₂ x₂⟩
        rw [smul_tmul, map_smul, map_smul]

@[simp]
lemma map_tmul {Y₁ : Type u} [AddCommGroup Y₁] [Module R Y₁] [Module S₁ Y₁]
    [IsScalarTower R S₁ Y₁]
    {Y₂ : Type u} [AddCommGroup Y₂] [Module R Y₂] [Module S₂ Y₂] [IsScalarTower R S₂ Y₂]
    (f₁ : X₁ →ₗ[S₁] Y₁) (f₂ : X₂ →ₗ[S₂] Y₂) (x₁ : X₁) (x₂ : X₂) :
    map f₁ f₂ ⟨x₁ ⊗ₜ[R] x₂⟩ = ⟨f₁ x₁ ⊗ₜ[R] f₂ x₂⟩ := rfl

/-- Regular module isomorphism `BoxMod R S₁ S₂ S₁ S₂ ≃ₗ[S₁ ⊗[R] S₂] S₁ ⊗[R] S₂`. -/
noncomputable def regularEquiv :
    BoxMod R S₁ S₂ S₁ S₂ ≃ₗ[S₁ ⊗[R] S₂] (S₁ ⊗[R] S₂) where
  toEquiv := valEquiv
  map_add' _ _ := rfl
  map_smul' a x := by
    induction a using TensorProduct.inductionOn with
    | add a₁ a₂ ha₁ ha₂ =>
      change actionAlgHom (a₁ + a₂) x.val = (a₁ + a₂) * x.val
      rw [map_add, LinearMap.add_apply, add_mul]
      exact congrArg₂ (· + ·) ha₁ ha₂
    | tmul s₁ s₂ =>
      rcases x with ⟨v⟩
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ hv₁ hv₂ =>
        change actionAlgHom (s₁ ⊗ₜ[R] s₂) (v₁ + v₂) = (s₁ ⊗ₜ[R] s₂) * (v₁ + v₂)
        rw [map_add, mul_add]
        exact congrArg₂ (· + ·) hv₁ hv₂
      | tmul t₁ t₂ =>
        change (s₁ * t₁) ⊗ₜ[R] (s₂ * t₂) = (s₁ ⊗ₜ[R] s₂) * (t₁ ⊗ₜ[R] t₂)
        rw [Algebra.TensorProduct.tmul_mul_tmul]

/-- Exactness helper: tensoring an exact sequence with a finite-free `R`-module stays exact. -/
lemma rTensor_exact_of_free
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {X Y Z : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z]
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (hfg : ∀ y, g y = 0 → ∃ x, f x = y) :
    ∀ y : Y ⊗[R] M, g.rTensor M y = 0 → ∃ x : X ⊗[R] M, f.rTensor M x = y := by
  let b := Module.Free.chooseBasis R M
  let ι := Module.Free.ChooseBasisIndex R M
  let eX : X ⊗[R] M ≃ₗ[R] (ι → X) :=
    (TensorProduct.congr (LinearEquiv.refl R X) b.equivFun).trans
      (TensorProduct.piScalarRight R R X ι)
  let eY : Y ⊗[R] M ≃ₗ[R] (ι → Y) :=
    (TensorProduct.congr (LinearEquiv.refl R Y) b.equivFun).trans
      (TensorProduct.piScalarRight R R Y ι)
  let eZ : Z ⊗[R] M ≃ₗ[R] (ι → Z) :=
    (TensorProduct.congr (LinearEquiv.refl R Z) b.equivFun).trans
      (TensorProduct.piScalarRight R R Z ι)
  have hf : ∀ x i, eY (f.rTensor M x) i = f (eX x i) := by
    intro x i
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
    | tmul x₁ m =>
      change (b.equivFun m i) • f x₁ = f ((b.equivFun m i) • x₁)
      exact (map_smul f _ x₁).symm
  have hg : ∀ y i, eZ (g.rTensor M y) i = g (eY y i) := by
    intro y i
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | tmul y₁ m =>
      change (b.equivFun m i) • g y₁ = g ((b.equivFun m i) • y₁)
      exact (map_smul g _ y₁).symm
  intro y hy
  have hcoord : ∀ i, ∃ x_i, f x_i = eY y i := fun i ↦ by
    apply hfg
    rw [← hg y i, hy, map_zero]; rfl
  choose xfun hxfun using hcoord
  refine ⟨eX.symm xfun, eY.injective ?_⟩
  ext i
  rw [hf, eX.apply_symm_apply, hxfun i]

/-- Exact functor `X₁ ↦ BoxMod R S₁ S₂ X₁ X₂` from `ModuleCat S₁` to `ModuleCat (S₁ ⊗[R] S₂)`
for a fixed `S₂`-module `X₂` that is finite free over `R`. -/
noncomputable def rightFunctor (R : Type u) [CommRing R]
    (S₁ : Type u) [Ring S₁] [Algebra R S₁]
    (S₂ : Type u) [Ring S₂] [Algebra R S₂]
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂] :
    ModuleCat.{u} S₁ ⥤ ModuleCat.{u} (S₁ ⊗[R] S₂) where
  obj X₁ :=
    letI : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
    letI : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ X₂)
  map {X₁ Y₁} f :=
    letI : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
    letI : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
    letI : IsScalarTower R S₁ Y₁ := ⟨fun r s y ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    ModuleCat.ofHom (BoxMod.map f.hom LinearMap.id)
  map_id X₁ := by
    let : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
    let : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro ⟨v⟩
    apply BoxMod.ext
    change TensorProduct.map LinearMap.id LinearMap.id v = v
    simp
  map_comp {X₁ Y₁ Z₁} f g := by
    let : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
    let : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    let : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
    let : IsScalarTower R S₁ Y₁ := ⟨fun r s y ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    let : Module R Z₁ := Module.compHom Z₁ (algebraMap R S₁)
    let : IsScalarTower R S₁ Z₁ := ⟨fun r s z ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro ⟨v⟩
    apply BoxMod.ext
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ =>
      change (TensorProduct.map _ _) (v₁ + v₂) = (TensorProduct.map _ _) ((TensorProduct.map _ _) (v₁ + v₂))
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | tmul x₁ x₂ => rfl

instance instRightFunctorAdditive (X₂ : Type u) [AddCommGroup X₂] [Module R X₂]
    [Module S₂ X₂] [IsScalarTower R S₂ X₂] :
    (rightFunctor R S₁ S₂ X₂).Additive where
  map_add {X₁ Y₁ f g} := by
    let : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
    let : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    let : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
    let : IsScalarTower R S₁ Y₁ := ⟨fun r s y ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro ⟨v⟩
    apply BoxMod.ext
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ =>
      change (TensorProduct.map _ _) (v₁ + v₂) = (TensorProduct.map _ _) (v₁ + v₂) + (TensorProduct.map _ _) (v₁ + v₂)
      rw [map_add, map_add, map_add]
      have hsum : ∀ (a b c d : Y₁ ⊗[R] X₂), a + b + (c + d) = (a + c) + (b + d) := fun _ _ _ _ ↦ by abel
      rw [hsum]
      exact congrArg₂ (· + ·) h₁ h₂
    | tmul x₁ x₂ =>
      change (f.hom x₁ + g.hom x₁) ⊗ₜ[R] x₂ = f.hom x₁ ⊗ₜ[R] x₂ + g.hom x₁ ⊗ₜ[R] x₂
      exact TensorProduct.add_tmul _ _ _

lemma rightFunctor_map_exact (X₂ : Type u) [AddCommGroup X₂] [Module R X₂]
    [Module S₂ X₂] [IsScalarTower R S₂ X₂] [Module.Free R X₂] [Module.Finite R X₂]
    (K : ShortComplex (ModuleCat.{u} S₁)) (hK : K.Exact) :
    (K.map (rightFunctor R S₁ S₂ X₂)).Exact := by
  let : Module R K.X₁ := Module.compHom K.X₁ (algebraMap R S₁)
  let : IsScalarTower R S₁ K.X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let : Module R K.X₂ := Module.compHom K.X₂ (algebraMap R S₁)
  let : IsScalarTower R S₁ K.X₂ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let : Module R K.X₃ := Module.compHom K.X₃ (algebraMap R S₁)
  let : IsScalarTower R S₁ K.X₃ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  rw [ShortComplex.moduleCat_exact_iff] at hK ⊢
  intro ⟨y⟩ hy
  have hy' : (K.g.hom.restrictScalars R).rTensor X₂ y = 0 := by
    have := congrArg BoxMod.val hy
    exact this
  obtain ⟨x, hx⟩ := rTensor_exact_of_free X₂ (K.f.hom.restrictScalars R)
    (K.g.hom.restrictScalars R) hK y hy'
  exact ⟨⟨x⟩, BoxMod.ext hx⟩

instance instRightFunctorPreservesFiniteLimits (X₂ : Type u) [AddCommGroup X₂] [Module R X₂]
    [Module S₂ X₂] [IsScalarTower R S₂ X₂] [Module.Free R X₂] [Module.Finite R X₂] :
    PreservesFiniteLimits (rightFunctor R S₁ S₂ X₂) := by
  have h := ((Functor.exact_tfae (rightFunctor R S₁ S₂ X₂)).out 2 4).mp (rightFunctor_map_exact X₂)
  exact h.1

instance instRightFunctorPreservesFiniteColimits (X₂ : Type u) [AddCommGroup X₂] [Module R X₂]
    [Module S₂ X₂] [IsScalarTower R S₂ X₂] [Module.Free R X₂] [Module.Finite R X₂] :
    PreservesFiniteColimits (rightFunctor R S₁ S₂ X₂) := by
  have h := ((Functor.exact_tfae (rightFunctor R S₁ S₂ X₂)).out 2 4).mp (rightFunctor_map_exact X₂)
  exact h.2

/-- Natural transformation `rightFunctor X₂ ⟶ rightFunctor Y₂` induced by `f₂ : X₂ →ₗ[S₂] Y₂`. -/
noncomputable def rightNatTrans {Y₂ : Type u} [AddCommGroup Y₂] [Module R Y₂]
    [Module S₂ Y₂] [IsScalarTower R S₂ Y₂] (f₂ : X₂ →ₗ[S₂] Y₂) :
    rightFunctor R S₁ S₂ X₂ ⟶ rightFunctor R S₁ S₂ Y₂ where
  app X₁ :=
    letI : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
    letI : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    ModuleCat.ofHom (BoxMod.map LinearMap.id f₂)
  naturality {X₁ Y₁} f₁ := by
    let : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
    let : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    let : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
    let : IsScalarTower R S₁ Y₁ := ⟨fun r s y ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro ⟨v⟩
    apply BoxMod.ext
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ =>
      change (TensorProduct.map _ _) ((TensorProduct.map _ _) (v₁ + v₂)) =
        (TensorProduct.map _ _) ((TensorProduct.map _ _) (v₁ + v₂))
      rw [map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | tmul x₁ x₂ => rfl

/-- Swap isomorphism `BoxMod R S₁ S₂ X₁ X₂ ≃ₗ[R] BoxMod R S₂ S₁ X₂ X₁` compatible with
`Algebra.TensorProduct.comm`. -/
noncomputable def swapEquiv :
    BoxMod R S₁ S₂ X₁ X₂ ≃ₗ[R] BoxMod R S₂ S₁ X₂ X₁ :=
  valLinearEquiv.trans ((TensorProduct.comm R X₁ X₂).trans valLinearEquiv.symm)

lemma swapEquiv_smul (a : S₁ ⊗[R] S₂) (x : BoxMod R S₁ S₂ X₁ X₂) :
    swapEquiv (a • x) = (Algebra.TensorProduct.comm R S₁ S₂ a) • swapEquiv x := by
  induction a using TensorProduct.inductionOn with
  | add a₁ a₂ h₁ h₂ => rw [add_smul, map_add, map_add, add_smul, h₁, h₂]
  | tmul s₁ s₂ =>
    rcases x with ⟨v⟩
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ =>
      have h1 : swapEquiv ((s₁ ⊗ₜ[R] s₂) • (⟨v₁ + v₂⟩ : BoxMod R S₁ S₂ X₁ X₂)) =
          swapEquiv ((s₁ ⊗ₜ[R] s₂) • ⟨v₁⟩) + swapEquiv ((s₁ ⊗ₜ[R] s₂) • ⟨v₂⟩) := by
        rw [← map_add, ← smul_add]; rfl
      rw [h1, h₁, h₂, ← smul_add, ← map_add]; rfl
    | tmul x₁ x₂ =>
      change (⟨(s₂ • x₂) ⊗ₜ[R] (s₁ • x₁)⟩ : BoxMod R S₂ S₁ X₂ X₁) =
        (s₂ ⊗ₜ[R] s₁) • ⟨x₂ ⊗ₜ[R] x₁⟩
      rw [smul_tmul]

end BoxMod

end BoxMod

end IntegralARC
