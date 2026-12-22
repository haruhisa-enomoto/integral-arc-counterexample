module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-! # A single projective step

For a presentation `0 → K → P → M → 0` with projective middle term,
vanishing in degree one is an extension problem. In higher degrees it
is equivalent to vanishing for the kernel one degree lower.
-/

@[expose] public noncomputable section

namespace IntegralARC

open CategoryTheory CategoryTheory.Abelian

universe u

variable {C : Type (u + 1)} [Category.{u} C] [Abelian C] [HasExt.{u} C] {S : ShortComplex C}
  (hS : S.ShortExact) (W : C)

include hS in
/-- A map on the submodule extends when the obstruction group vanishes. -/
lemma extend_of_ext_one (h : Subsingleton (Ext S.X₃ W 1)) (f : S.X₁ ⟶ W) :
    ∃ g : S.X₂ ⟶ W, S.f ≫ g = f := by
  obtain ⟨c, hc⟩ := Ext.contravariant_sequence_exact₁ hS W (Ext.mk₀ f)
    (add_zero 1) (h.elim _ _)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 c
  rw [Ext.mk₀_comp_mk₀] at hc
  exact ⟨g, (Ext.mk₀_bijective _ _).1 hc⟩

variable [Projective S.X₂]

include hS in
/-- Degree one is precisely the obstruction to extending all maps. -/
lemma ext_one_iff_extend :
    Subsingleton (Ext S.X₃ W 1) ↔ ∀ f : S.X₁ ⟶ W, ∃ g : S.X₂ ⟶ W, S.f ≫ g = f := by
  refine ⟨extend_of_ext_one hS W, fun h ↦ subsingleton_of_forall_eq 0 fun c ↦ ?_⟩
  obtain ⟨d, hd⟩ := Ext.contravariant_sequence_exact₃ hS W c
    (Ext.eq_zero_of_projective _) (add_zero 1)
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 d
  obtain ⟨g, hg⟩ := h f
  rw [← hd, ← hg, ← Ext.mk₀_comp_mk₀]
  exact hS.extClass_comp_assoc (Ext.mk₀ g)

include hS in
/-- Vanishing on the kernel implies vanishing one degree higher on the quotient.
This implication also holds in degree zero. -/
lemma ext_succ_of_syzygy (m : ℕ) (h : Subsingleton (Ext S.X₁ W m)) :
    Subsingleton (Ext S.X₃ W (m + 1)) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨d, hd⟩ := Ext.contravariant_sequence_exact₃ hS W c (Ext.eq_zero_of_projective _)
    (Nat.add_comm 1 m)
  rw [← hd, h.elim d 0, Ext.comp_zero]

include hS in
/-- Dimension shifting in the first variable. -/
lemma ext_syzygy_iff (m : ℕ) :
    Subsingleton (Ext S.X₃ W (m + 2)) ↔ Subsingleton (Ext S.X₁ W (m + 1)) := by
  have e : 1 + (m + 1) = m + 2 := by omega
  refine ⟨fun h ↦ subsingleton_of_forall_eq 0 fun c ↦ ?_, ext_succ_of_syzygy hS W (m + 1)⟩
  obtain ⟨d, hd⟩ := Ext.contravariant_sequence_exact₁ hS W c e (h.elim _ _)
  rw [← hd, Ext.eq_zero_of_projective d, Ext.comp_zero]

end IntegralARC
