module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.HomCongr

/-! # The returning and advancing identities from two fully faithful restrictions

Let `L_I ⊣ G_I` with `G_I` fully faithful, let `G_F` be fully faithful, and let `T ⊣ T'` with
`T ≅ L_I ⋙ G_F`. Then `T (G_I X) ≅ G_F X` (`backIso`) and `T' (G_F X) ≅ G_I X` (`advIso`) for
every `X`. In the application `G_I`, `G_F` are restriction along the insertion and folding
substitutions and `T` is tensoring with `P_I ⊗ P_F^∨`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.ListKernel

open CategoryTheory

variable {C D : Type*} [Category C] [Category D]
variable {LI : C ⥤ D} {GI : D ⥤ C} (adjI : LI ⊣ GI)
variable {GF : D ⥤ C} (hGF : GF.FullyFaithful)
variable {T T' : C ⥤ C} (adjT : T ⊣ T') (eT : T ≅ LI ⋙ GF)

include adjI eT in
/-- **Returning.** `T (G_I X) ≅ G_F X`. -/
def backIso [IsIso adjI.counit] (X : D) : T.obj (GI.obj X) ≅ GF.obj X :=
  eT.app _ ≪≫ GF.mapIso (asIso (adjI.counit.app X))

/-- The natural bijection `(Y ⟶ T' (G_F X)) ≃ (Y ⟶ G_I X)`. -/
def advEquiv (X : D) (Y : C) : (Y ⟶ T'.obj (GF.obj X)) ≃ (Y ⟶ GI.obj X) :=
  (adjT.homEquiv Y (GF.obj X)).symm.trans <|
    ((eT.app Y).homCongr (Iso.refl _)).trans <|
      hGF.homEquiv.symm.trans (adjI.homEquiv Y X)

theorem advEquiv_naturality (X : D) {Y Y' : C} (g : Y' ⟶ Y) (f : Y ⟶ T'.obj (GF.obj X)) :
    advEquiv adjI hGF adjT eT X Y' (g ≫ f) = g ≫ advEquiv adjI hGF adjT eT X Y f := by
  simp only [advEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
    Iso.app_inv]
  rw [adjT.homEquiv_naturality_left_symm, ← adjI.homEquiv_naturality_left]
  congr 1
  apply hGF.map_injective
  simp only [Functor.FullyFaithful.homEquiv_symm_apply, Functor.map_comp,
    Functor.FullyFaithful.map_preimage]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  exact (eT.inv.naturality g).symm

/-- **Advancing.** `T' (G_F X) ≅ G_I X`. -/
def advIso (X : D) : T'.obj (GF.obj X) ≅ GI.obj X :=
  Yoneda.fullyFaithful.preimageIso <| NatIso.ofComponents
    (fun Y ↦ (advEquiv adjI hGF adjT eT X Y.unop).toIso)
    (fun {Y Y'} g ↦ by
      ext f
      exact advEquiv_naturality adjI hGF adjT eT X g.unop f)

end IntegralARC.Kernel.ListKernel
