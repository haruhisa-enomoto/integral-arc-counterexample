module

public import StacksFrontier.CategoryTheory.Adjunction.Quotient
import all StacksFrontier.CategoryTheory.Adjunction.Quotient

/-! # The hom bijection of a descended adjunction on images of maps -/

@[expose] public section

namespace CategoryTheory.Quotient

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable (r : HomRel C) (s : HomRel D) {L : C ⥤ D} {R : D ⥤ C}

/-- The inverse hom bijection of a descended adjunction, on the image of a map downstairs
followed by the comparison. -/
theorem adjunctionOfSquares_homEquiv_symm {L' : Quotient r ⥤ Quotient s}
    {R' : Quotient s ⥤ Quotient r} (adj : L ⊣ R) (α : L ⋙ functor s ≅ functor r ⋙ L')
    (β : R ⋙ functor r ≅ functor s ⋙ R') {X : C} {Y : D} (φ : X ⟶ R.obj Y) :
    ((adjunctionOfSquares r s adj α β).homEquiv ((functor r).obj X) ((functor s).obj Y)).symm
        ((functor r).map φ ≫ β.hom.app Y) =
      α.inv.app X ≫ (functor s).map ((adj.homEquiv X Y).symm φ) := by
  unfold adjunctionOfSquares
  simp only [Adjunction.homEquiv_counit, Adjunction.ofNatIsoRight_counit,
    Adjunction.ofNatIsoLeft_counit, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app]
  erw [natTransLift_app, natTransLift_app, natTransLift_app]
  simp only [Iso.trans_inv, eqToIso.inv, eqToHom_refl, Category.comp_id]
  rw [← Functor.map_comp_assoc (f := β.hom.app Y), Iso.hom_inv_id_app, Functor.map_id,
    Category.id_comp]
  have h := α.inv.naturality φ
  simp only [Functor.comp_map] at h
  exact (reassoc_of% h) _

end CategoryTheory.Quotient
