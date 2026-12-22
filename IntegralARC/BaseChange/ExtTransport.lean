module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective

/-! # Transport of Ext vanishing

Restriction along a ring isomorphism is an exact equivalence. We use it for
the finite line, the augmentation lattice, and the two endomorphism rings.
-/

@[expose] public noncomputable section

namespace IntegralARC

open CategoryTheory CategoryTheory.Abelian

universe u

variable {A B : Type u} [Ring A] [Ring B]

/-- Transport vanishing along isomorphisms in both variables. -/
lemma ext_subsingleton_of_iso {X X' Y Y' : ModuleCat.{u} A} (eX : X ≅ X') (eY : Y ≅ Y')
    (n : ℕ) (h : Subsingleton (Ext X' Y' n)) : Subsingleton (Ext X Y n) :=
  (((extFunctor n).mapIso eX.symm.op).app Y ≪≫
    ((extFunctor n).obj (Opposite.op X')).mapIso eY).addCommGroupIsoToAddEquiv.subsingleton_congr.mpr h

/-- A semilinear isomorphism identifies the source with the restricted target. -/
def restrictIso (e : A ≃+* B) {X Y : Type u} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module B Y] (f : X ≃+ Y) (hf : ∀ a x, f (a • x) = e a • f x) :
    ModuleCat.of A X ≅ (ModuleCat.restrictScalars e.toRingHom).obj (ModuleCat.of B Y) :=
  ModuleCat.isoMk f.toAddCommGrpIso fun a ↦ by ext x; exact (hf a x).symm

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- A semilinear isomorphism preserves projectivity in both directions. -/
lemma projective_iff_of_ringEquiv (e : A ≃+* B) {X Y : Type u}
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module B Y]
    (f : X ≃+ Y) (hf : ∀ a x, f (a • x) = e a • f x) :
    Module.Projective A X ↔ Module.Projective B Y := by
  let i : X ≃ₛₗ[RingHomClass.toRingHom e] Y := { f with map_smul' := hf }
  exact ⟨fun _ ↦ Module.Projective.of_equiv i, fun _ ↦ Module.Projective.of_equiv i.symm⟩

/-- Transport vanishing along compatible identifications of the ring and both modules. -/
lemma ext_subsingleton_iff_of_ringEquiv (e : A ≃+* B)
    {X₁ Y₁ X₂ Y₂ : Type u} [AddCommGroup X₁] [Module A X₁] [AddCommGroup Y₁] [Module B Y₁]
    [AddCommGroup X₂] [Module A X₂] [AddCommGroup Y₂] [Module B Y₂]
    (f₁ : X₁ ≃+ Y₁) (hf₁ : ∀ a x, f₁ (a • x) = e a • f₁ x)
    (f₂ : X₂ ≃+ Y₂) (hf₂ : ∀ a x, f₂ (a • x) = e a • f₂ x) (n : ℕ) :
    Subsingleton (Ext.{u} (ModuleCat.of A X₁) (ModuleCat.of A X₂) n) ↔
      Subsingleton (Ext.{u} (ModuleCat.of B Y₁) (ModuleCat.of B Y₂) n) := by
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u} e
  let i := restrictIso e f₁ hf₁
  let j := restrictIso e f₂ hf₂
  let t := Equiv.ofBijective _
    (E.functor.mapExt_bijective_of_preservesProjectiveObjects (ModuleCat.of B Y₁) (ModuleCat.of B Y₂) n)
  exact ⟨fun h ↦ t.subsingleton_congr.mpr (ext_subsingleton_of_iso i.symm j.symm n h),
    fun h ↦ ext_subsingleton_of_iso i j n (t.subsingleton_congr.mp h)⟩

end IntegralARC
