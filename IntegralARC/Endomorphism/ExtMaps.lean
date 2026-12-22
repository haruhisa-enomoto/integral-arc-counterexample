module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! # Naturality of Ext with maps at both ends

Use precomposition and postcomposition in degree zero to compare the effect
of two naturally isomorphic exact functors. This avoids choosing a presentation
of an extension or unrolling its representatives in the derived category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace IntegralARC.Endomorphism.ExtMaps

universe u

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasExt.{u} A] [HasExt.{u} B] {n : ℕ}

section

variable {W X Y Z L R : A}

/-- Transport both ends of an extension. -/
def transport (f : W ⟶ X) (g : Y ⟶ Z) (α : Ext X Y n) : Ext W Z n :=
  (Ext.mk₀ f).comp (α.comp (Ext.mk₀ g) (add_zero n)) (zero_add n)

lemma transport_eq (f : W ⟶ X) (g : Y ⟶ Z) (α : Ext X Y n) :
    transport f g α =
    ((Ext.mk₀ f).comp α (zero_add n)).comp (Ext.mk₀ g) (add_zero n) :=
  (Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add n)).symm

lemma transport_transport (f : W ⟶ X) (g : Y ⟶ Z) (i : L ⟶ W) (j : Z ⟶ R)
    (α : Ext X Y n) :
    transport i j (transport f g α) = transport (i ≫ f) (g ≫ j) α := by
  unfold transport
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

lemma transport_post (i : W ⟶ X) (g : Y ⟶ Z) (j : Z ⟶ R) (α : Ext X Y n) :
    transport i j (α.comp (Ext.mk₀ g) (add_zero n)) = transport i (g ≫ j) α := by
  unfold transport
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

lemma transport_left_id (g : Y ⟶ Z) (α : Ext X Y n) :
    transport (𝟙 _) g α = α.comp (Ext.mk₀ g) (add_zero n) :=
  Ext.mk₀_id_comp _

@[simp] lemma transport_id (α : Ext X Y n) :
    transport (𝟙 _) (𝟙 _) α = α := by simp [transport]

/-- Changing both arguments of Ext along isomorphisms. -/
def iso (e : W ≅ X) (d : Y ≅ Z) (n : ℕ) : Ext W Y n ≃+ Ext X Z n where
  toFun := transport e.inv d.hom
  invFun := transport e.hom d.inv
  left_inv _ := by simp only [transport_transport, Iso.hom_inv_id, transport_id]
  right_inv _ := by simp only [transport_transport, Iso.inv_hom_id, transport_id]
  map_add' _ _ := by simp only [transport, Ext.add_comp, Ext.comp_add]

lemma iso_refl_left (d : Y ≅ Z) (α : Ext X Y n) :
    iso (Iso.refl X) d n α = α.comp (Ext.mk₀ d.hom) (add_zero n) :=
  Ext.mk₀_id_comp _

end

variable {F G : A ⥤ B} [F.Additive] [G.Additive]
  [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
  [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
  {X Y : A} {W Z : B}

/-- If the outer morphisms factor across a natural transformation,
one may apply either functor in the middle. -/
lemma naturality (η : F ⟶ G) (α : Ext X Y n) (f : W ⟶ F.obj X) (g : F.obj Y ⟶ Z)
    (i : W ⟶ G.obj X) (j : G.obj Y ⟶ Z)
    (hf : f ≫ η.app X = i) (hg : g = η.app Y ≫ j) :
    transport f g (α.mapExactFunctor F) = transport i j (α.mapExactFunctor G) := by
  subst i g
  unfold transport
  rw [← Ext.mk₀_comp_mk₀ (η.app Y) j, ← Ext.comp_assoc_of_third_deg_zero (α.mapExactFunctor F),
    Ext.mapExactFunctor_comp_mk₀_natTransApp α η,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc]

lemma map_transport (F : A ⥤ B) [F.Additive]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    {U V : A} (f : U ⟶ X) (g : Y ⟶ V) (α : Ext X Y n) :
    (transport f g α).mapExactFunctor F =
      transport (F.map f) (F.map g) (α.mapExactFunctor F) := by
  simp only [transport, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

/-- The homomorphism on self-extensions with a chosen identification of the image. -/
def onSelfExt (F : A ⥤ B) [F.Additive]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    (e : F.obj X ≅ W) (n : ℕ) : Ext X X n →+ Ext W W n where
  toFun x := ((Ext.mk₀ e.inv).comp (x.mapExactFunctor F) (zero_add n)).comp
    (Ext.mk₀ e.hom) (add_zero n)
  map_zero' := by rw [Ext.mapExactFunctor_zero, Ext.comp_zero, Ext.zero_comp]
  map_add' x y := by rw [Ext.mapExactFunctor_add, Ext.comp_add, Ext.add_comp]

lemma onSelfExt_apply (e : F.obj X ≅ W) (x : Ext X X n) :
    onSelfExt F e n x = transport e.inv e.hom (x.mapExactFunctor F) :=
  (transport_eq _ _ _).symm

lemma onSelfExt_eq_zero_iff (e : F.obj X ≅ W) (x : Ext X X n) :
    onSelfExt F e n x = 0 ↔ x.mapExactFunctor F = 0 := by
  rw [onSelfExt_apply]
  exact (iso e e n).map_eq_zero_iff

/-- A natural isomorphism identifies the image of an extension with its transport. -/
lemma of_natIso (e : F ≅ G) (x : Ext X Y n) :
    transport (e.inv.app X) (e.hom.app Y) (x.mapExactFunctor F) = x.mapExactFunctor G := by
  rw [naturality e.hom x _ _ (𝟙 _) (𝟙 _) (Iso.inv_hom_id_app e X) (Category.comp_id _).symm,
    transport_id]

lemma map_eq_zero_of_natIso (e : F ≅ G) (x : Ext X Y n) (h : x.mapExactFunctor G = 0) :
    x.mapExactFunctor F = 0 := by
  rw [← of_natIso e.symm x, h]
  simp [transport]

end IntegralARC.Endomorphism.ExtMaps
