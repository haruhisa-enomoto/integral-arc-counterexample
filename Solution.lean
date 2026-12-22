/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC

/-!
# Solutions to the challenge statements

Each theorem of `Challenge.lean` is proved here from the library.
-/

@[expose] public section

universe u

/-- **Theorem A.** There exists a single finite-free augmented `ℤ`-algebra `Δ →+* ℤ`
whose rank-one augmentation module `S_R` over every nontrivial commutative ring `R`
has endomorphism ring `R`, infinite projective dimension, vanishing positive self-Ext, and
vanishing Ext into the regular module in all degrees `n ≥ 0`, and is injective simple over
every field. -/
theorem IntegralARC.Challenge.integralAugmentedRefutation :
    IntegralARC.IntegralAugmentedRefutation.{u} :=
  IntegralARC.integralAugmentedRefutation

/-- Over every nontrivial commutative ring, there is an associative algebra and a left
module, both finite free over the base, such that the module is nonprojective and has
zero positive Ext into itself and into the regular left module. -/
theorem IntegralARC.Challenge.commRingRefutation :
    IntegralARC.CommRingRefutation.{u} :=
  IntegralARC.commRingRefutation

/-- Over every finite field, there is a finite-dimensional associative algebra and a
finitely generated nonprojective left module with zero positive Ext into itself and into
the regular left module. -/
theorem IntegralARC.Challenge.finiteFieldRefutation :
    IntegralARC.FiniteFieldRefutation.{u} :=
  IntegralARC.finiteFieldRefutation

/-- **Corollary B.** There exist a finite-free symmetric `ℤ`-algebra `Σ` with a
self-orthogonal nonprojective rank-one augmentation module of infinite projective
dimension (simple over every field). The opposite `Γ` of the endomorphism algebra of the sum
of `Σ` and the augmentation module is finite free over `ℤ` and its field fibres have infinite
dominant dimension and are non-self-injective yet satisfy `Ext^{n+1}(D_k Γ_k, Γ_k) = 0`. -/
theorem IntegralARC.Challenge.symmetricTachikawaRefutation :
    IntegralARC.SymmetricTachikawaRefutation.{u} :=
  IntegralARC.symmetricTachikawaRefutation
