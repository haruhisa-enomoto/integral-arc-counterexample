module

public import IntegralARC.Endomorphism.Augmentation
public import IntegralARC.BaseChange.ExtDescent
public import Mathlib.Algebra.Category.ModuleCat.Injective

/-! # From an augmentation lattice to all base rings

A right splitting of the augmentation makes the line injective over every
field. Consequently its positive self-Ext groups vanish modulo all primes
and hence over the integers. Only infinite grade has to be checked separately.
-/

@[expose] public noncomputable section

namespace IntegralARC.Endomorphism

open CategoryTheory CategoryTheory.Abelian IntegralARC.BaseChange

universe u

section Descent

variable {Δ : Type} [Ring Δ] [Module.Free ℤ Δ] [Module.Finite ℤ Δ] (ε : Δ →+* ℤ)

local notation "L" => AugModR ℤ Δ ε.toIntAlgHom
local notation "S" => ModuleCat.of Δ L

/-- Positive self-Ext vanishing for the augmentation survives any base change. -/
theorem augSelf_baseChange (h : ∀ n, Subsingleton (Ext S S (n + 1)))
    (R : Type u) [CommRing R] (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of (BaseAlg R Δ) (AugMod ε R))
      (ModuleCat.of (BaseAlg R Δ) (AugMod ε R)) (n + 1)) := by
  let e := (baseModAugEquiv ε R).symm.toModuleIso
  exact ext_subsingleton_of_iso e e (n + 1) (ext_succ_baseMod_of_int R n (h n) (h (n + 1)))

/-- Infinite grade for the augmentation survives any base change. -/
theorem augGrade_baseChange (h : InfiniteGrade Δ S)
    (R : Type u) [CommRing R] :
    InfiniteGrade (BaseAlg R Δ) (ModuleCat.of (BaseAlg R Δ) (AugMod ε R)) := by
  intro n
  exact ext_subsingleton_of_iso (baseModAugEquiv ε R).symm.toModuleIso
    BaseMod.regularEquiv.symm.toModuleIso n (ext_baseMod_of_int R n (h n) (h (n + 1)))

/-- Infinite projective dimension follows from infinite grade and nonvanishing. -/
theorem augPd_baseChange (h : InfiniteGrade Δ S) (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ Module.Projective (BaseAlg R Δ) (AugMod ε R) ∧
    projectiveDimension (ModuleCat.of (BaseAlg R Δ) (AugMod ε R)) = ⊤ := by
  have : Nontrivial (AugMod ε R) := inferInstanceAs (Nontrivial R)
  have hg := augGrade_baseChange ε h R
  have hn := not_projective_of_infiniteGrade hg
  exact ⟨hn, projectiveDimension_eq_top_of_not_projective (R := R) hn (fun n ↦ hg (n + 1))⟩

/-- Field injectivity alone gives integral self-orthogonality. -/
theorem augSelf_of_right_splitting (e : Δ) (he : ε e = 1) (hmul : ∀ a : Δ, e * a = ε a • e)
    (n : ℕ) : Subsingleton (Ext S S (n + 1)) := by
  refine ext_int_of_zmod n fun p _ ↦ ?_
  let j := (baseModAugEquiv ε (ZMod p)).toModuleIso
  have := Module.injective_object_of_injective_module _ _
    (inj := injective_augMod_of_right_idem ε (ZMod p) e he hmul)
  exact ext_subsingleton_of_iso j j (n + 1) (Ext.subsingleton_of_injective _ _ n)

/-- An infinite-grade augmentation split on the right gives the universal
rank-one counterexample. -/
theorem integralAugmentedRefutation_of_split_augmentation
    (h : InfiniteGrade Δ S) (e : Δ) (he : ε e = 1) (hmul : ∀ a : Δ, e * a = ε a • e) :
    IntegralAugmentedRefutation.{u} := by
  refine ⟨Δ, inferInstance, inferInstance, inferInstance, ε, fun R _ _ ↦ ?_, fun k _ ↦ ?_⟩
  · obtain ⟨hn, hp⟩ := augPd_baseChange ε h R
    exact ⟨⟨endAugEquiv ε R⟩, hn, hp, augSelf_baseChange ε
      (augSelf_of_right_splitting ε e he hmul) R, augGrade_baseChange ε h R⟩
  · exact ⟨isSimpleModule_augMod ε k, injective_augMod_of_right_idem ε k e he hmul⟩

end Descent

end IntegralARC.Endomorphism
