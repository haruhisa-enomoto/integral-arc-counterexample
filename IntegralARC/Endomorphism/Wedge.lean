/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Endomorphism.ScalarCorner
public import IntegralARC.Endomorphism.WedgeExt

/-! # From the wedge to the integral augmentation

The pushout produces a module C of infinite grade whose derived
endomorphisms are the base ring in degree zero. Over the integers,
apply the corner theorem to Ξ ⊕ C. Its opposite endomorphism ring is
the one-point extension of Ξ by C, since Hom(C,Ξ) vanishes.
-/

@[expose] public section

namespace IntegralARC.Endomorphism.Wedge

open CategoryTheory CategoryTheory.Abelian IntegralARC.BaseChange

universe u

/-- A finite free algebra with a finite free exceptional module of
infinite grade. Freeness is over the commutative base ring. -/
def HasExceptionalModule (R : Type u) [CommRing R] : Prop :=
  ∃ (Ξ : Type u) (_ : Ring Ξ) (_ : Algebra R Ξ) (_ : Module.Free R Ξ) (_ : Module.Finite R Ξ)
    (C : Type u) (_ : AddCommGroup C) (_ : Module R C) (_ : Module Ξ C)
    (_ : IsScalarTower R Ξ C) (_ : Module.Free R C) (_ : Module.Finite R C),
    Function.Bijective (Module.toModuleEnd Ξ (S := R) C) ∧
    (∀ n, Subsingleton (Ext (ModuleCat.of Ξ C) (ModuleCat.of Ξ C) (n + 1))) ∧
    InfiniteGrade Ξ (ModuleCat.of Ξ C)

/-- The three calculations of Theorem 5.3 applied to the augmentation line. -/
theorem hasExceptionalModule_of_infiniteGrade
    (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    [Module.Free R A] [Module.Finite R A] (ε : A →ₐ[R] R)
    (h : InfiniteGrade A (ModuleCat.of A (AugModR R A ε))) :
    HasExceptionalModule R := by
  refine ⟨AlgΞ R A ε, inferInstance, inferInstance, inferInstance, inferInstance,
    ModC R A ε, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, ext_C_succ_zero R A ε, infiniteGrade_C R A ε h⟩
  exact ModuleCat.homEquiv.bijective.comp (smulIdC_bijective R A ε)

/-- Apply the scalar corner construction over the integers. -/
theorem HasExceptionalModule.integralAugmentedRefutation (h : HasExceptionalModule ℤ) :
    IntegralAugmentedRefutation.{u} := by
  obtain ⟨Ξ, _, α, hΞ, hΞ', C, _, β, _, _, hC, hC', hs, he, hg⟩ := h
  obtain rfl : α = Ring.toIntAlgebra Ξ := Subsingleton.elim _ _
  obtain rfl : β = AddCommGroup.toIntModule C := Subsingleton.elim _ _
  exact integralAugmentedRefutation_of_scalar_module hs he hg

/-- **Theorem 5.6 (Theorem A)** from the augmentation of infinite grade. -/
theorem integralAugmentedRefutation_of_integral_infiniteGrade
    (A : Type) [Ring A] [Module.Free ℤ A] [Module.Finite ℤ A] (ε : A →+* ℤ)
    (h : InfiniteGrade (BaseAlg ℤ A) (ModuleCat.of (BaseAlg ℤ A) (AugMod ε ℤ))) :
    IntegralAugmentedRefutation.{u} :=
  (hasExceptionalModule_of_infiniteGrade ℤ A ε.toIntAlgHom
    ((augGrade_int_iff ε).mpr h)).integralAugmentedRefutation

end IntegralARC.Endomorphism.Wedge
