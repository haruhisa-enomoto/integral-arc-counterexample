module

public import IntegralARC.Lift.Triangulated.JointLocalCompact

/-! # What an isomorphism of localizations transports

Let `N₁` and `N₂` be objects of `D` with isomorphic localizations at a family of compact tests.
Maps from `N₁` and from `N₂` into local objects then agree, naturally in the target. Two
consequences are recorded for use with bimodules.

* A functor `Θ` out of `D` whose right adjoint takes values in local objects has isomorphic
  values at `N₁` and `N₂`. With `Θ` the tensor product of a fixed module with a bimodule, this is
  the returning condition.
* Two objects `R₁`, `R₂` representing `Z ↦ Hom(N₁, H Z)` and `Z ↦ Hom(N₂, H Z)` for a functor `H`
  with local values are isomorphic. With `H Z` the bimodule of linear maps from `Z` to a fixed
  module, `R_i` is derived Hom out of `N_i`, and this is the advancing condition. -/

@[expose] public noncomputable section
namespace IntegralARC.WindowLift
open CategoryTheory CategoryTheory.Limits ObjectProperty Opposite
universe w v u u'

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] [LocallySmall.{w} D] [HasCoproducts.{w} D]
  {ι : Type w} (K : ι → D) [∀ i, IsCompactObject.{w} (K i)]

/-- Maps into local objects see only the localization. -/
def localHomIso {N₁ N₂ : D} (e : (localize K).obj N₁ ≅ (localize K).obj N₂) :
    (localObjects K).ι ⋙ coyoneda.obj (op N₁) ≅ (localObjects K).ι ⋙ coyoneda.obj (op N₂) :=
  let adj := Adjunction.ofIsRightAdjoint (localObjects K).ι
  (adj.compCoyonedaIso.app (op N₁)).symm ≪≫ coyoneda.mapIso e.symm.op ≪≫ adj.compCoyonedaIso.app (op N₂)

variable {K}

/-- **Returning condition.** A functor whose right adjoint has local values takes isomorphic
values on objects with isomorphic localizations. -/
def isoOfLocalizeIso {E : Type u'} [Category.{v} E] {Θ : D ⥤ E} {R : E ⥤ D} (adj : Θ ⊣ R)
    (hR : ∀ W, localObjects K (R.obj W)) {N₁ N₂ : D} (e : (localize K).obj N₁ ≅ (localize K).obj N₂) :
    Θ.obj N₁ ≅ Θ.obj N₂ := by
  let R' := (localObjects K).lift R hR
  let i : coyoneda.obj (op (Θ.obj N₁)) ≅ coyoneda.obj (op (Θ.obj N₂)) :=
    adj.compCoyonedaIso.app (op N₁) ≪≫ Functor.isoWhiskerLeft R' (localHomIso K e) ≪≫
      (adj.compCoyonedaIso.app (op N₂)).symm
  exact (Coyoneda.fullyFaithful.preimageIso i).unop.symm

/-- **Advancing condition.** Objects representing maps from `N₁` and from `N₂` into a functor
with local values are isomorphic. -/
def isoOfLocalizeIsoRep {E : Type u'} [Category.{v} E] (H : Eᵒᵖ ⥤ D)
    (hH : ∀ Z, localObjects K (H.obj Z)) {N₁ N₂ : D} (e : (localize K).obj N₁ ≅ (localize K).obj N₂)
    {R₁ R₂ : E} (h₁ : yoneda.obj R₁ ≅ H ⋙ coyoneda.obj (op N₁))
    (h₂ : yoneda.obj R₂ ≅ H ⋙ coyoneda.obj (op N₂)) : R₁ ≅ R₂ :=
  let H' := (localObjects K).lift H hH
  Yoneda.fullyFaithful.preimageIso (h₁ ≪≫ Functor.isoWhiskerLeft H' (localHomIso K e) ≪≫ h₂.symm)

end IntegralARC.WindowLift
end
