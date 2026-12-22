/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Statement
public import IntegralARC.Applications.Symmetric
public import IntegralARC.Endomorphism.Wedge
public import IntegralARC.Line.StableEndBridge
public import IntegralARC.Crossing.SuccEquiv

/-! # Main theorems

The statements are those of `IntegralARC.Statement`.
-/

@[expose] public section

universe u

namespace IntegralARC

/-- A strict returning orbit over `ℤ`. -/
theorem exists_strictIntegralReturningOrbit : Nonempty Line.StrictIntegralReturningOrbit :=
  (Crossing.p1SuccEquiv ℤ).exists_strictOrbit

/-- **Theorem A.** One finite-free augmented `ℤ`-algebra gives a counterexample to the
Auslander–Reiten conjecture after base change to every nontrivial commutative ring. -/
theorem integralAugmentedRefutation : IntegralAugmentedRefutation.{u} := by
  obtain ⟨S⟩ := exists_strictIntegralReturningOrbit
  obtain ⟨A, _, _, _, ε, h⟩ := S.exists_integral_infiniteGrade
  exact Endomorphism.Wedge.integralAugmentedRefutation_of_integral_infiniteGrade A ε h

/-- Over every nontrivial commutative base there is an algebra violating the Auslander–Reiten conjecture. -/
theorem commRingRefutation : CommRingRefutation.{u} :=
  commRingRefutation_of_integralAugmented integralAugmentedRefutation

/-- The Auslander–Reiten conjecture fails over every finite field. -/
theorem finiteFieldRefutation : FiniteFieldRefutation.{u} :=
  finiteFieldRefutation_of_commRingRefutation commRingRefutation

/-- **Corollary B.** Integral counterexamples to the two Tachikawa conjectures. -/
theorem symmetricTachikawaRefutation : SymmetricTachikawaRefutation.{u} :=
  Applications.symmetricTachikawaRefutation_of_integralAugmented integralAugmentedRefutation

end IntegralARC
