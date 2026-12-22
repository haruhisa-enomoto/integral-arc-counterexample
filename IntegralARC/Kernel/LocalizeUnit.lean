module

public import IntegralARC.Kernel.LocalizeUniversal
public import IntegralARC.Kernel.ColumnRestrict
public import IntegralARC.Kernel.RegularUnit

/-! # Detecting a localized unit by derived restriction -/

@[expose] public noncomputable section

namespace IntegralARC.WindowLift

open CategoryTheory CategoryTheory.Limits ObjectProperty

universe w v u v' u'

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] [LocallySmall.{w} D]
  [HasCoproducts.{w} D] {ι : Type w} (K : ι → D) [∀ i, IsCompactObject.{w} (K i)]

theorem isIso_localize_map {X E : D} (u : X ⟶ E)
    (hu : ∀ Y, localObjects K Y → Function.Bijective (fun f : E ⟶ Y ↦ u ≫ f)) :
    IsIso ((localize K).map u) := by
  let adj := Adjunction.ofIsRightAdjoint (localObjects K).ι
  refine isIso_of_coyoneda_map_bijective _ fun Y ↦ ?_
  have heq : (fun f : (localize K).obj E ⟶ Y ↦ (localize K).map u ≫ f) =
      (adj.homEquiv X Y).symm ∘ (fun f : E ⟶ Y.obj ↦ u ≫ f) ∘ (adj.homEquiv E Y) := by
    funext f
    apply (adj.homEquiv X Y).injective
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    exact adj.homEquiv_naturality_left u f
  rw [heq]
  exact (adj.homEquiv X Y).symm.bijective.comp
    ((hu Y.obj Y.property).comp (adj.homEquiv E Y).bijective)

variable {E' : Type u'} [Category.{v'} E']

theorem isIso_localize_unit {F : D ⥤ E'} {G : E' ⥤ D} (adj : F ⊣ G) [IsIso adj.counit]
    (hL : ∀ Y, localObjects K Y → ∃ Z, Nonempty (G.obj Z ≅ Y)) (X : D) :
    IsIso ((localize K).map (adj.unit.app X)) := by
  refine isIso_localize_map K _ fun Y hY ↦ ?_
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
  erw [heq]
  exact eqv.bijective

end IntegralARC.WindowLift

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule
  DifferentialGraded.Bimodule IntegralARC.Line WindowLift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {R : Type} [CommRing R] {A B : DifferentialGradedAlgebra.{0,0} R}
  {ι : Type} (K : ι → derivedCategory' A) [∀ i, IsCompactObject.{0} (K i)]

set_option quotPrecheck false
local notation "QA" => (quasiIsomorphisms' A).Q
local notation "QB" => (quasiIsomorphisms' B).Q
local notation "HA" => toHomotopyCategory A

theorem localize_regularUnit (P : Bimodule A B) [IsIso (adjD P).counit]
    (hp : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj P.rightModule))
    (hl : ∀ Y, localObjects K Y → ∃ Z, Nonempty ((rHomD P).obj Z ≅ Y))
    {Z : DifferentialGradedModule.{0,0,0} A}
    (e : Z ≅ (homPresentation P P.rightModule).module) :
    IsIso ((localize K).map ((toDerivedCategory' A).map (regularUnit P ≫ e.inv))) := by
  let u := regularUnit P ≫ e.inv
  let Y := (toHomotopyCategory B).obj P.rightModule
  let i := unitDescent P e
  let β : homK P ⋙ (QA) ≅ (QB) ⋙ rHomD P :=
    DerivedHomData.comparisonNatIso A B P.rightModule P.leftAction
      (derivedHomData A B P.rightModule P.leftAction)
      (fun X ↦ bijective_q_map_of_leftOrthogonal hp X)
  let t := ((adjK P).homEquiv (regK A) Y).symm ((HA).map u ≫ i.hom)
  have : IsIso t := by
    dsimp only [t, u, i, Y]
    rw [unitDescent_adj]
    exact ((tensorCompFunctor_quotient P).symm.app (regularModule A) ≪≫
      (toHomotopyCategory B).mapIso (tensorRegularIso P).val).isIso_hom
  have : IsIso ((derivedTensorFunctorCounit P).app (regK A)) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal P _
      (leftOrthogonal_acyclic_toHomotopyCategory_regularModule (A := A))
  let l : (derivedTensorFunctor P).obj ((QA).obj (regK A)) ≅ (QB).obj Y :=
    asIso ((derivedTensorFunctorCounit P).app (regK A)) ≪≫ (QB).mapIso (asIso t)
  let e' : (QA).obj ((HA).obj Z) ≅
      (rHomD P).obj ((derivedTensorFunctor P).obj ((QA).obj (regK A))) :=
    (QA).mapIso i ≪≫ β.app Y ≪≫ (rHomD P).mapIso l.symm
  have hu : (QA).map ((HA).map u) ≫ e'.hom = (adjD P).unit.app ((QA).obj (regK A)) := by
    rw [← cancel_mono ((rHomD P).mapIso l).hom]
    have key := derived_adj_fac P (regK A) Y ((HA).map u ≫ i.hom)
    change (adjD P).unit.app _ ≫ ((rHomD P).mapIso l).hom =
      (QA).map ((HA).map u ≫ i.hom) ≫ (β.app Y).hom at key
    rw [key, (QA).map_comp]
    change ((QA).map ((HA).map u) ≫ (QA).map i.hom ≫ (β.app Y).hom ≫
      ((rHomD P).mapIso l).inv) ≫ ((rHomD P).mapIso l).hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have ht := isIso_localize_unit K (adjD P) hl ((QA).obj (regK A))
  rw [← hu, (localize K).map_comp] at ht
  change IsIso ((localize K).map ((QA).map ((HA).map u)))
  exact IsIso.of_isIso_comp_right _ ((localize K).map e'.hom)

variable (φ : A.Hom B)

def regMap : regularModule A ⟶ restrictScalars φ (regularModule B) :=
  regularUnit (regular φ) ≫ (homModuleRegularIso φ (regularModule B)).hom

theorem regMap_apply (a : A.A) : (regMap φ).toFun a = φ.toAlgebraHom a := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | @homogeneous n a =>
    refine (homModuleRegularIso_hom_apply φ (regularModule B) n
      ⟨(regularUnit (regular φ)).toFun a.val, (regularUnit (regular φ)).map_grading n _ a.property⟩).symm.trans ?_
    exact (regularUnit_apply (regular φ) n a (1 : B.A)).trans ((lact_regular φ a (1 : B.A)).trans (mul_one (φ.toAlgebraHom a.val)))

def PathLocal : Prop := IsIso ((localize K).map ((toDerivedCategory' A).map (regMap φ)))

theorem pathLocal_of_restriction (he : IsHomologicalEpi φ)
    (hl : ∀ Y, localObjects K Y → ∃ Z, Nonempty ((derivedRestriction φ).obj Z ≅ Y)) :
    PathLocal K φ := by
  let adj := derivedTensorFunctor_adj_derivedRestriction φ
  have : IsIso adj.counit := he
  let i := (adjD (regular φ)).rightAdjointUniq adj
  let t := adj.fullyFaithfulROfIsIsoCounit.ofIso i.symm
  have := t.full
  have := t.faithful
  have : IsIso (adjD (regular φ)).counit := (adjD (regular φ)).counit_isIso_of_R_fully_faithful
  refine localize_regularUnit K (regular φ)
    (leftOrthogonal_acyclic_toHomotopyCategory_regularModule B) ?_
    (homModuleRegularIso φ (regularModule B)).symm
  intro Y hY
  obtain ⟨Z, ⟨e⟩⟩ := hl Y hY
  exact ⟨Z, ⟨i.app Z ≪≫ e⟩⟩

end IntegralARC.Kernel
