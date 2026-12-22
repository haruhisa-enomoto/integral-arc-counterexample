module

public import IntegralARC.BaseChange.ExtTransport
public import IntegralARC.BaseChange.ProjectiveStep
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-! # Vanishing of Ext under isomorphism, direct sum and dimension shift

The generator `A ⊕ M` enters both endomorphism-ring constructions. Its positive
self-Ext vanishes as soon as the two groups with source `M` vanish.
-/

@[expose] public noncomputable section

namespace IntegralARC.Endomorphism

open CategoryTheory CategoryTheory.Abelian

universe u

variable {A : Type u} [Ring A]

/-- Vanishing into the regular module passes to every finite free module. -/
lemma ext_subsingleton_fin_pi (M : ModuleCat.{u} A) (n : ℕ)
    (h : Subsingleton (Ext M (ModuleCat.of A A) n)) (r : ℕ) :
    Subsingleton (Ext M (ModuleCat.of A (Fin r → A)) n) := by
  let V (_ : Fin r) := ModuleCat.of A A
  exact ext_subsingleton_of_iso (Iso.refl M) (ModuleCat.biproductIsoPi V).symm n
    ((Ext.addEquivBiproduct M (Limits.biproduct.isBilimit V) n).subsingleton_congr.mpr
      (by change Subsingleton (Fin r → Ext M (ModuleCat.of A A) n); infer_instance))

/-- Vanishing into the regular module passes to every finite projective summand. -/
lemma ext_subsingleton_of_fg_projective (M : ModuleCat.{u} A)
    {K : Type u} [AddCommGroup K] [Module A K] [Module.Finite A K] [Module.Projective A K]
    (n : ℕ) (h : Subsingleton (Ext M (ModuleCat.of A A) n)) :
    Subsingleton (Ext M (ModuleCat.of A K) n) := by
  obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' A K
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hcomp : ModuleCat.ofHom s ≫ ModuleCat.ofHom π = 𝟙 (ModuleCat.of A K) := by
    rw [← ModuleCat.ofHom_comp, hs, ModuleCat.ofHom_id]
  refine subsingleton_of_forall_eq 0 fun e ↦ ?_
  have h0 : e.comp (Ext.mk₀ (ModuleCat.ofHom s)) (add_zero n) = 0 :=
    (ext_subsingleton_fin_pi M n h r).elim _ _
  rw [← Ext.comp_mk₀_id e, ← hcomp, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
    h0, Ext.zero_comp]

/-- Vanishing into a binary product can be checked on its two factors. -/
lemma ext_subsingleton_prod_right (X : ModuleCat.{u} A) (Y₁ Y₂ : Type u)
    [AddCommGroup Y₁] [Module A Y₁] [AddCommGroup Y₂] [Module A Y₂] (n : ℕ)
    (h₁ : Subsingleton (Ext X (ModuleCat.of A Y₁) n))
    (h₂ : Subsingleton (Ext X (ModuleCat.of A Y₂) n)) :
    Subsingleton (Ext X (ModuleCat.of A (Y₁ × Y₂)) n) :=
  ext_subsingleton_of_iso (Iso.refl X)
    (ModuleCat.biprodIsoProd (ModuleCat.of A Y₁) (ModuleCat.of A Y₂)).symm n
    (Ext.addEquivBiprod.subsingleton_congr.mpr inferInstance)

/-- Adjoining the regular summand preserves self-orthogonality when the module
is also left orthogonal to the regular module in positive degrees. -/
lemma ext_prod_subsingleton {M : Type u} [AddCommGroup M] [Module A M] (m : ℕ)
    (hMM : Subsingleton (Ext (ModuleCat.of A M) (ModuleCat.of A M) (m + 1)))
    (hMA : Subsingleton (Ext (ModuleCat.of A M) (ModuleCat.of A A) (m + 1))) :
    Subsingleton (Ext (ModuleCat.of A (A × M)) (ModuleCat.of A (A × M)) (m + 1)) := by
  let V := ModuleCat.of A (A × M)
  have := Ext.subsingleton_of_projective (ModuleCat.of A A) V m
  have := ext_subsingleton_prod_right (ModuleCat.of A M) A M (m + 1) hMA hMM
  exact ext_subsingleton_of_iso
    (ModuleCat.biprodIsoProd (ModuleCat.of A A) (ModuleCat.of A M)).symm (Iso.refl V) (m + 1)
    (Ext.biprodAddEquiv.subsingleton_congr.mpr inferInstance)

variable {S : ShortComplex (ModuleCat.{u} A)}

/-- A morphism to the quotient lifts when its obstruction group vanishes. -/
lemma lift_of_ext_one (hS : S.ShortExact) {X : ModuleCat.{u} A}
    (h : Subsingleton (Ext X S.X₁ 1)) (f : X ⟶ S.X₃) : ∃ g, g ≫ S.g = f := by
  obtain ⟨c, hc⟩ := Ext.covariant_sequence_exact₃ X hS (Ext.mk₀ f) (zero_add 1) (h.elim _ _)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 c
  rw [Ext.mk₀_comp_mk₀] at hc
  exact ⟨g, (Ext.mk₀_bijective _ _).1 hc⟩

/-- Positive orthogonality passes to a cosyzygy. -/
lemma ext_cosyzygy (hS : S.ShortExact) [Injective S.X₂] {X : ModuleCat.{u} A}
    (h : ∀ m, Subsingleton (Ext X S.X₁ (m + 1))) (n : ℕ) :
    Subsingleton (Ext X S.X₃ (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨d, hd⟩ := Ext.covariant_sequence_exact₃ X hS c rfl ((h (n + 1)).elim _ _)
  rw [← hd, Ext.eq_zero_of_injective d, Ext.zero_comp]

end IntegralARC.Endomorphism
