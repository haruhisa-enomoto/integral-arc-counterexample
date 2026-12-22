module

public import IntegralARC.Applications.SymmetricDuality
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! # The symmetric trivial extension and its trace

Use the two commuting actions on the integral dual to form the trivial
square-zero extension. The trace pairing is evaluation in the two cross terms.
-/

@[expose] public noncomputable section

namespace IntegralARC.Applications

open MulOpposite IntegralARC.BaseChange IntegralARC.Endomorphism
open scoped TensorProduct

universe u

/-- The trivial extension of an integral algebra by its integral dual. -/
def SymTrivExt (Δ : Type) [Ring Δ] := TrivSqZeroExt Δ (Module.Dual ℤ Δ)

namespace SymTrivExt

variable {Δ : Type} [Ring Δ]

section Actions

local instance : Module Δ (Module.Dual ℤ Δ) :=
  inferInstanceAs (Module Δ (DualRegular ℤ Δ))

local instance : Module Δᵐᵒᵖ (Module.Dual ℤ Δ) where
  smul a φ := φ.comp (LinearMap.mulLeft ℤ a.unop)
  one_smul φ := LinearMap.ext fun x ↦ congrArg φ (one_mul x)
  mul_smul a b φ := LinearMap.ext fun x ↦ congrArg φ (mul_assoc b.unop a.unop x)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul a b φ := LinearMap.ext fun x ↦ by
    change φ ((a.unop + b.unop) * x) = φ (a.unop * x) + φ (b.unop * x)
    rw [add_mul, map_add]
  zero_smul φ := LinearMap.ext fun x ↦ by
    change φ (0 * x) = 0
    rw [zero_mul, map_zero]

local instance : SMulCommClass Δ Δᵐᵒᵖ (Module.Dual ℤ Δ) :=
  ⟨fun a b φ ↦ LinearMap.ext fun x ↦ congrArg φ (mul_assoc b.unop x a).symm⟩

instance : Ring (SymTrivExt Δ) :=
  inferInstanceAs (Ring (TrivSqZeroExt Δ (Module.Dual ℤ Δ)))

end Actions

/-- Algebra component. -/
def a (x : SymTrivExt Δ) : Δ := TrivSqZeroExt.fst x

/-- Dual component. -/
def f (x : SymTrivExt Δ) : Module.Dual ℤ Δ := TrivSqZeroExt.snd x

@[ext] lemma ext {x y : SymTrivExt Δ} (ha : x.a = y.a) (hf : x.f = y.f) : x = y :=
  Prod.ext ha hf

/-- `ℤ`-linear equivalence `SymTrivExt Δ ≃ₗ[ℤ] Δ × Module.Dual ℤ Δ`. -/
def toProdEquiv : SymTrivExt Δ ≃ₗ[ℤ] Δ × Module.Dual ℤ Δ where
  toFun x := (x.a, x.f)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFree [Module.Free ℤ Δ] [Module.Finite ℤ Δ] : Module.Free ℤ (SymTrivExt Δ) :=
  Module.Free.of_equiv toProdEquiv.symm

instance instFinite [Module.Free ℤ Δ] [Module.Finite ℤ Δ] : Module.Finite ℤ (SymTrivExt Δ) :=
  Module.Finite.equiv toProdEquiv.symm

/-- Canonical ring projection `SymTrivExt Δ →+* Δ`. -/
def proj : SymTrivExt Δ →+* Δ where
  toFun x := x.a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Canonical trace form `tr (a, f) = f 1` making `SymTrivExt Δ` a symmetric `ℤ`-algebra. -/
def trace : SymTrivExt Δ →ₗ[ℤ] ℤ where
  toFun x := x.f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma trace_mul (x y : SymTrivExt Δ) : trace (x * y) = x.f y.a + y.f x.a := by
  change y.f (1 * x.a) + x.f (y.a * 1) = _
  rw [one_mul, mul_one, add_comm]

/-- The pairing exchanges the two summands, using biduality on the first. -/
lemma isSymmetricIntAlgebra [Module.Free ℤ Δ] [Module.Finite ℤ Δ] :
    IsSymmetricIntAlgebra (SymTrivExt Δ) := by
  refine ⟨trace, fun x y ↦ by rw [trace_mul, trace_mul, add_comm], ?_⟩
  let e : SymTrivExt Δ ≃ₗ[ℤ] Module.Dual ℤ (SymTrivExt Δ) :=
    toProdEquiv.trans <| (LinearEquiv.prodComm ℤ Δ (Module.Dual ℤ Δ)).trans <|
      ((LinearEquiv.refl ℤ _).prodCongr (Module.evalEquiv ℤ Δ)).trans <|
        (Module.dualProdDualEquivDual ℤ Δ (Module.Dual ℤ Δ)).trans toProdEquiv.dualMap
  have h : (fun x : SymTrivExt Δ ↦ trace.comp (LinearMap.mulLeft ℤ x)) = e :=
    funext fun x ↦ LinearMap.ext fun y ↦ trace_mul x y
  rw [h]
  exact e.bijective

end SymTrivExt

/-- Base change of the integral trace remains a symmetric perfect pairing. -/
theorem symmetricTraceBaseChange {S : Type} [Ring S] [Module.Free ℤ S] [Module.Finite ℤ S]
    (hS : IsSymmetricIntAlgebra S) (R : Type u) [CommRing R] :
    ∃ (tr : BaseAlg R S →ₗ[R] R),
      (∀ x y : BaseAlg R S, tr (x * y) = tr (y * x)) ∧
      Function.Bijective (fun x : BaseAlg R S ↦ tr.comp (LinearMap.mulLeft R x)) := by
  rcases hS with ⟨trZ, hsym, hbij⟩
  let bc := TensorProduct.isBaseChange ℤ S R
  let tr := Module.Dual.baseChange R trZ
  let b := (LinearMap.mul R (BaseAlg R S)).compr₂ tr
  have symm : b = b.flip := by
    apply bc.algHom_ext
    intro x
    apply bc.algHom_ext
    intro y
    change tr ((1 ⊗ₜ[ℤ] x) * (1 ⊗ₜ[ℤ] y)) = tr ((1 ⊗ₜ[ℤ] y) * (1 ⊗ₜ[ℤ] x))
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Module.Dual.baseChange_apply_tmul, Module.Dual.baseChange_apply_tmul, hsym]
  refine ⟨tr, fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun symm x) y, ?_⟩
  let e := LinearEquiv.ofBijective ((LinearMap.mul ℤ S).compr₂ trZ) hbij
  let eR := (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) e).trans
    bc.toDualBaseChange
  have he : b = eR.toLinearMap := by
    apply bc.algHom_ext
    intro x
    apply bc.algHom_ext
    intro y
    change tr ((1 ⊗ₜ[ℤ] x) * (1 ⊗ₜ[ℤ] y)) =
      bc.toDualBaseChange (1 ⊗ₜ[ℤ] e x) (TensorProduct.mk ℤ R S 1 y)
    rw [Algebra.TensorProduct.tmul_mul_tmul, Module.Dual.baseChange_apply_tmul,
      bc.toDualBaseChange_tmul]
    change trZ (x * y) • ((1 : R) * 1) = 1 * algebraMap ℤ R (trZ (x * y))
    simp [zsmul_eq_mul]
  change Function.Bijective b
  rw [he]
  exact eR.bijective

/-- Over a field `k`, the base change `BaseAlg k S` of any finite-free symmetric `ℤ`-algebra `S`
is self-injective. -/
lemma selfInjective_of_isSymmetricIntAlgebra {S : Type} [Ring S] [Module.Free ℤ S]
    [Module.Finite ℤ S] (hS : IsSymmetricIntAlgebra S) (k : Type u) [Field k] :
    Module.Injective (BaseAlg k S) (BaseAlg k S) := by
  obtain ⟨tr, hsym, hbij⟩ := symmetricTraceBaseChange hS k
  exact selfInjective_of_trace tr hsym hbij


end IntegralARC.Applications
