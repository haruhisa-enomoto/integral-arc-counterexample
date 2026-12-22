module

public import IntegralARC.Lift.Triangulated.LocalizeTransport

/-! # Localizations by their universal property

A map `u : X ⟶ E` to a local object such that every map from `X` to a local object factors
uniquely through `u` identifies `E` with the localization of `X`
(`localizeIsoOfBijective`). For an adjunction `F ⊣ G` with invertible counit whose right adjoint
has exactly the local objects as essential image, the localization of `X` is `G (F X)`
(`localizeIsoOfAdjunction`). -/

@[expose] public noncomputable section

namespace IntegralARC.WindowLift

open CategoryTheory CategoryTheory.Limits ObjectProperty

universe w v u v' u'

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] [LocallySmall.{w} D]
  [HasCoproducts.{w} D]

variable {ι : Type w} (K : ι → D) [∀ i, IsCompactObject.{w} (K i)]

/-- **A universal map to a local object is the localization.** -/
def localizeIsoOfBijective {X E : D} (u : X ⟶ E) (hE : localObjects K E)
    (hu : ∀ Y, localObjects K Y → Function.Bijective (fun f : E ⟶ Y ↦ u ≫ f)) :
    ((localize K).obj X).obj ≅ E := by
  let adj := Adjunction.ofIsRightAdjoint (localObjects K).ι
  let L := (localize K).obj X
  let η : X ⟶ L.obj := adj.unit.app X
  -- `u` through the unit
  let ub : L ⟶ ⟨E, hE⟩ := (adj.homEquiv X ⟨E, hE⟩).symm u
  have hub : η ≫ ub.hom = u := by
    have := (adj.homEquiv X ⟨E, hE⟩).apply_symm_apply u
    rw [Adjunction.homEquiv_unit] at this
    exact this
  -- the unit through `u`
  let v : E ⟶ L.obj := Function.surjInv (hu L.obj L.property).2 η
  have hv' : u ≫ v = η := Function.surjInv_eq (hu L.obj L.property).2 η
  refine ⟨ub.hom, v, ?_, ?_⟩
  · have key : (adj.homEquiv X L) (ub ≫ ObjectProperty.homMk v) =
        (adj.homEquiv X L) (𝟙 L) := by
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      change η ≫ ub.hom ≫ v = η ≫ 𝟙 L.obj
      rw [← Category.assoc, hub, hv', Category.comp_id]
    have := congrArg (fun f : L ⟶ L ↦ f.hom) ((adj.homEquiv X L).injective key)
    exact this
  · apply (hu E hE).1
    change u ≫ v ≫ ub.hom = u ≫ 𝟙 E
    rw [← Category.assoc, hv', hub, Category.comp_id]

variable {E' : Type u'} [Category.{v'} E']

/-- **Localization through an adjunction.** If `F ⊣ G` has invertible counit, every `G Z` is
local and every local object is some `G Z`, then the localization of `X` is `G (F X)`. -/
def localizeIsoOfAdjunction {F : D ⥤ E'} {G : E' ⥤ D} (adj : F ⊣ G) [IsIso adj.counit]
    (hG : ∀ Z, localObjects K (G.obj Z))
    (hL : ∀ Y, localObjects K Y → ∃ Z, Nonempty (G.obj Z ≅ Y)) (X : D) :
    ((localize K).obj X).obj ≅ G.obj (F.obj X) :=
  localizeIsoOfBijective K (adj.unit.app X) (hG _) fun Y hY ↦ by
    obtain ⟨Z, ⟨e⟩⟩ := hL Y hY
    let hff := adj.fullyFaithfulROfIsIsoCounit
    let eqv : (G.obj (F.obj X) ⟶ Y) ≃ (X ⟶ Y) :=
      ((Iso.refl _).homCongr e.symm).trans (hff.homEquiv.symm.trans
        ((adj.homEquiv X Z).trans ((Iso.refl _).homCongr e)))
    have heq : (fun f : G.obj (F.obj X) ⟶ Y ↦ adj.unit.app X ≫ f) = eqv := by
      funext f
      simp only [eqv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.symm_hom,
        Category.id_comp, Adjunction.homEquiv_unit, Functor.FullyFaithful.homEquiv_symm_apply,
        Functor.FullyFaithful.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [heq]
    exact eqv.bijective

end IntegralARC.WindowLift
