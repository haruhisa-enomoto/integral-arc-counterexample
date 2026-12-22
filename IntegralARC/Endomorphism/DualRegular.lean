module

public import IntegralARC.Statement
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The dual regular module

A linear form on an `A`-module `X` gives an `A`-linear map to the dual regular
module. Evaluation at one recovers the form. Over a field this proves injectivity
by extending a single linear form.
-/

@[expose] public noncomputable section

namespace IntegralARC.Endomorphism

universe u

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A]
  {X : Type u} [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]

/-- Forget the left action on the dual of the regular module. -/
def asForm (f : DualRegular k A) : Module.Dual k A := f

/-- Coinduce a linear form by precomposing with the action. -/
def dualLift (f : Module.Dual k X) : X →ₗ[A] DualRegular k A where
  toFun x := (f.comp ((LinearMap.toSpanSingleton A X x).restrictScalars k) : Module.Dual k A)
  map_add' x y := LinearMap.ext fun a ↦ by
    change f (a • (x + y)) = f (a • x) + f (a • y)
    rw [smul_add, map_add]
  map_smul' a x := LinearMap.ext fun b ↦ congrArg f (mul_smul b a x).symm

/-- The correspondence between linear forms and maps to the dual regular module. -/
def dualHomEquiv : (X →ₗ[A] DualRegular k A) ≃ Module.Dual k X where
  toFun g :=
    { toFun x := asForm (g x) 1
      map_add' x y := by rw [map_add]; rfl
      map_smul' c x := by
        rw [← algebraMap_smul A c x, map_smul]
        change asForm (g x) (1 * algebraMap k A c) = c * asForm (g x) 1
        rw [one_mul, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] }
  invFun := dualLift
  left_inv g := LinearMap.ext fun x ↦ LinearMap.ext fun a ↦ by
    change asForm (g (a • x)) 1 = asForm (g x) a
    rw [map_smul]
    exact congrArg (asForm (g x)) (one_mul a)
  right_inv f := LinearMap.ext fun x ↦ congrArg f (one_smul A x)

/-- The dual regular module of an arbitrary algebra over a field is injective. -/
lemma injective_dualRegular (A : Type u) [Ring A] [Algebra k A] :
    Module.Injective A (DualRegular k A) := by
  refine ⟨fun {X Y} _ _ _ _ f hf g ↦ ?_⟩
  let _ : Module k X := Module.compHom X (algebraMap k A)
  let _ : Module k Y := Module.compHom Y (algebraMap k A)
  let _ : IsScalarTower k A X := ⟨fun c a x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let _ : IsScalarTower k A Y := ⟨fun c a y ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective
    (f.restrictScalars k) (LinearMap.ker_eq_bot.mpr hf)
  let h : Y →ₗ[A] DualRegular k A := dualLift ((dualHomEquiv g).comp r)
  suffices h' : h.comp f = g from ⟨h, fun x ↦ LinearMap.congr_fun h' x⟩
  apply dualHomEquiv.injective
  change (dualHomEquiv h).comp (f.restrictScalars k) = dualHomEquiv g
  rw [show dualHomEquiv h = _ from dualHomEquiv.apply_symm_apply ((dualHomEquiv g).comp r),
    LinearMap.comp_assoc, hr, LinearMap.comp_id]

end IntegralARC.Endomorphism
