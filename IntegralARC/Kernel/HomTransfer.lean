module

public import IntegralARC.Kernel.EvaluationBimodule

/-! # Derived Hom out of a bimodule as a function of its localization

For a right DG `D`-module `Y` and a K-projective right `Dᵉ`-module `K`, maps from a K-projective
`D`-module `Z` into `RHom_D(K, Y)` are maps `Θ_Z(K) ⟶ Y`, where `Θ_Z` is the derived tensor with
the evaluation bimodule `Z ⊠ D`. When every `Θ_Z` sends the shifted tests into maps that vanish
in `Y`, these depend only on the localization of `K`. A Yoneda argument over the K-projective
modules then shows that `RHom_D(K, Y)` depends only on that localization. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits Opposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGraded.Bimodule

universe u₁ u₂ v₁ v₂

section General

variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E]

/-- **Restricted Yoneda.** Along a full and essentially surjective functor `ι`, a natural
isomorphism of the restricted representable functors of `X₁` and `X₂` gives `X₁ ≅ X₂`. -/
def isoOfRestrictedYoneda (ι : E ⥤ C) [ι.Full] [ι.EssSurj] {X₁ X₂ : C}
    (α : ι.op ⋙ yoneda.obj X₁ ≅ ι.op ⋙ yoneda.obj X₂) : X₁ ≅ X₂ := by
  let e₁ := ι.objObjPreimageIso X₁
  let e₂ := ι.objObjPreimageIso X₂
  let f := e₁.inv ≫ α.hom.app (op (ι.objPreimage X₁)) e₁.hom
  let g := e₂.inv ≫ α.inv.app (op (ι.objPreimage X₂)) e₂.hom
  have key₁ : ∀ (Z : E) (h : ι.obj Z ⟶ X₁), α.hom.app (op Z) h = h ≫ f := fun Z h ↦ by
    have hh : h = ι.map (ι.preimage (h ≫ e₁.inv)) ≫ e₁.hom := by simp
    have hn := NatTrans.naturality_apply α.hom (ι.preimage (h ≫ e₁.inv)).op e₁.hom
    simp only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, yoneda_obj_map] at hn
    rw [hh]
    refine hn.trans ?_
    simp [f]
  have key₂ : ∀ (Z : E) (h : ι.obj Z ⟶ X₂), α.inv.app (op Z) h = h ≫ g := fun Z h ↦ by
    have hh : h = ι.map (ι.preimage (h ≫ e₂.inv)) ≫ e₂.hom := by simp
    have hn := NatTrans.naturality_apply α.inv (ι.preimage (h ≫ e₂.inv)).op e₂.hom
    simp only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, yoneda_obj_map] at hn
    rw [hh]
    refine hn.trans ?_
    simp [g]
  refine ⟨f, g, ?_, ?_⟩
  · have h1 := Iso.hom_inv_id_app_apply α (op (ι.objPreimage X₁)) e₁.hom
    rw [key₁, key₂] at h1
    rw [← cancel_epi e₁.hom, Category.comp_id]
    simpa only [Category.assoc] using h1
  · have h1 := Iso.inv_hom_id_app_apply α (op (ι.objPreimage X₂)) e₂.hom
    rw [key₂, key₁] at h1
    rw [← cancel_epi e₂.hom, Category.comp_id]
    simpa only [Category.assoc] using h1

/-- Transposition along two adjunctions intertwines precomposition with a transformation of the
left adjoints and postcomposition with its conjugate. -/
theorem homEquiv_comp_conjugateEquiv {D' : Type u₂} [Category.{v₂} D'] {L₁ L₂ : C ⥤ D'}
    {R₁ R₂ : D' ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁) {X : C} {Y : D'}
    (h : L₁.obj X ⟶ Y) :
    adj₂.homEquiv X Y (α.app X ≫ h) =
      adj₁.homEquiv X Y h ≫ (conjugateEquiv adj₁ adj₂ α).app Y := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    ← unit_conjugateEquiv, Category.assoc, Category.assoc]
  exact congrArg _ ((conjugateEquiv adj₁ adj₂ α).naturality h).symm

end General

section KProjective

variable {R : Type} [CommRing R] (D : DifferentialGradedAlgebra.{0, 0} R)

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

/-- The K-projective DG modules. -/
abbrev kProj : ObjectProperty (DifferentialGradedModule.{0, 0, 0} D) :=
  fun Z ↦ (acyclic' D).leftOrthogonal ((toHomotopyCategory D).obj Z)

/-- K-projective DG modules in the derived category. -/
abbrev kProjQ : (kProj D).FullSubcategory ⥤ derivedCategory' D :=
  (kProj D).ι ⋙ toDerivedCategory' D

instance : (kProjQ D).Full where
  map_surjective {Z Z'} g := by
    obtain ⟨g', hg'⟩ := (bijective_q_map_of_leftOrthogonal Z.property
      ((toHomotopyCategory D).obj Z'.obj)).2 g
    obtain ⟨g'', rfl⟩ := (toHomotopyCategory D).map_surjective g'
    exact ⟨ObjectProperty.homMk g'', hg'⟩

instance : (kProjQ D).EssSurj where
  mem_essImage X := by
    obtain ⟨⟨M⟩, ⟨e⟩⟩ := Localization.essSurj (quasiIsomorphisms' D).Q (quasiIsomorphisms' D)
      |>.mem_essImage X
    obtain ⟨P, f, hf, hP⟩ := exists_quasiIso_leftOrthogonal_acyclic D M
    have : IsIso ((toDerivedCategory' D).map f) :=
      (isIso_q_map_toHomotopyCategory_map_iff D f).mpr hf
    exact ⟨⟨P, hP⟩, ⟨asIso ((toDerivedCategory' D).map f) ≪≫ e⟩⟩

end KProjective

section DerivedNaturality

variable {R : Type} [CommRing R]

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

/-- The derived tensor product at a K-projective module is the plain tensor product. -/
def tensorDerivedIso {A B : DifferentialGradedAlgebra.{0, 0} R} (N : Bimodule A B)
    {Z : DifferentialGradedModule.{0, 0, 0} A} (hZ : kProj A Z) :
    (derivedTensorFunctor N).obj ((toDerivedCategory' A).obj Z) ≅
      (toDerivedCategory' B).obj (tensorObj N Z) :=
  haveI := isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N _ hZ
  asIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj Z)) ≪≫
    (quasiIsomorphisms' B).Q.mapIso ((tensorCompFunctor_quotient N).symm.app Z)

theorem tensorDerivedIso_natural {A B : DifferentialGradedAlgebra.{0, 0} R} (N : Bimodule A B)
    {Z Z' : DifferentialGradedModule.{0, 0, 0} A} (hZ : kProj A Z) (hZ' : kProj A Z')
    (f : Z ⟶ Z') :
    (derivedTensorFunctor N).map ((toDerivedCategory' A).map f) ≫ (tensorDerivedIso N hZ').hom =
      (tensorDerivedIso N hZ).hom ≫ (toDerivedCategory' B).map (tensorModuleHom A B N f) := by
  have h1 := (derivedTensorFunctorCounit N).naturality ((toHomotopyCategory A).map f)
  have h2 := (tensorCompFunctor_quotient N).inv.naturality f
  dsimp only [tensorDerivedIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.symm_hom]
  rw [← Category.assoc]
  erw [h1]
  simp only [Category.assoc]
  refine congrArg (fun x ↦ (derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj Z) ≫ x) ?_
  change (quasiIsomorphisms' B).Q.map ((tensorHomotopyFunctor N).map ((toHomotopyCategory A).map f)) ≫
      (quasiIsomorphisms' B).Q.map _ =
    (quasiIsomorphisms' B).Q.map _ ≫ (quasiIsomorphisms' B).Q.map
      ((toHomotopyCategory B).map ((tensorCompFunctor N).map f))
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ h2

variable {D : DifferentialGradedAlgebra.{0, 0} R}

theorem evalDerivedIso_natural {Y Y' : DifferentialGradedModule.{0, 0, 0} D} (f : Y ⟶ Y')
    {K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra D D)} (hK : kProj _ K) :
    (derivedTensorNatTrans (evalBimoduleMap f)).app ((toDerivedCategory' _).obj K) ≫
        (evalDerivedIso Y' hK).hom =
      (evalDerivedIso Y hK).hom ≫ (toDerivedCategory' D).map (tensorModuleHom D D (bimOf K) f) := by
  have h1 := derivedTensorNatTrans_app_comp_counit (evalBimoduleMap f) ((toHomotopyCategory _).obj K)
  rw [ordinaryTensorNatTrans_app, tensorHomotopyNatTrans_app] at h1
  dsimp only [evalDerivedIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.symm_hom]
  rw [← Category.assoc]
  erw [h1]
  simp only [Category.assoc]
  refine congrArg (fun x ↦ (derivedTensorFunctorCounit (evalBimodule Y)).app
    ((toHomotopyCategory _).obj K) ≫ x) ?_
  change (quasiIsomorphisms' D).Q.map _ ≫ (quasiIsomorphisms' D).Q.map _ ≫
      (quasiIsomorphisms' D).Q.map ((toHomotopyCategory D).map (fwdHom Y' K)) =
    (quasiIsomorphisms' D).Q.map _ ≫
      (quasiIsomorphisms' D).Q.map ((toHomotopyCategory D).map (fwdHom Y K)) ≫
      (quasiIsomorphisms' D).Q.map ((toHomotopyCategory D).map (tensorModuleHom D D (bimOf K) f))
  have key : (tensorCompFunctor_quotient (evalBimodule Y)).inv.app K ≫
      (toHomotopyCategory D).map ((tensorModuleNatTrans (evalBimoduleMap f)).app K) ≫
      (tensorCompFunctor_quotient (evalBimodule Y')).hom.app K ≫
      (tensorCompFunctor_quotient (evalBimodule Y')).inv.app K ≫
      (toHomotopyCategory D).map (fwdHom Y' K) =
    (tensorCompFunctor_quotient (evalBimodule Y)).inv.app K ≫
      (toHomotopyCategory D).map (fwdHom Y K) ≫
        (toHomotopyCategory D).map (tensorModuleHom D D (bimOf K) f) := by
    rw [Iso.hom_inv_id_app_assoc]
    refine congrArg (fun x ↦ (tensorCompFunctor_quotient (evalBimodule Y)).inv.app K ≫ x) ?_
    exact ((toHomotopyCategory D).map_comp _ _).symm.trans
      ((congrArg _ (fwdHom_natural K f)).trans ((toHomotopyCategory D).map_comp _ _))
  have := congrArg (quasiIsomorphisms' D).Q.map key
  simp only [Functor.map_comp] at this ⊢
  simp only [Category.assoc]
  exact this

end DerivedNaturality

section Transfer

variable {R : Type} [CommRing R] {D : DifferentialGradedAlgebra.{0, 0} R}

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

/-- Derived Hom out of the bimodule read from a right `Dᵉ`-module. -/
abbrev rHomOf (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra D D)) :
    derivedCategory' D ⥤ derivedCategory' D :=
  (derivedHomData D D (bimOf K).rightModule (bimOf K).leftAction).functor

/-- The adjunction of the evaluation bimodule. -/
abbrev evalAdj (Z : DifferentialGradedModule.{0, 0, 0} D) :=
  derivedTensorFunctor_adj_derivedHomFunctor (evalBimodule Z)

/-- The transformation of evaluation tensors induced by a map of modules. -/
abbrev evalNat {Z Z' : DifferentialGradedModule.{0, 0, 0} D} (g : Z ⟶ Z') :=
  derivedTensorNatTrans (evalBimoduleMap g)

variable {K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra D D)} (hK : kProj _ K)

/-- `Z ⊗ᴸ K ≅ Θ_Z(K)` for K-projective `Z` and `K`. -/
def swapIso {Z : DifferentialGradedModule.{0, 0, 0} D} (hZ : kProj D Z) :
    (derivedTensorFunctor (bimOf K)).obj ((toDerivedCategory' D).obj Z) ≅
      (derivedTensorFunctor (evalBimodule Z)).obj ((toDerivedCategory' _).obj K) :=
  tensorDerivedIso (bimOf K) hZ ≪≫ (evalDerivedIso Z hK).symm

theorem swapIso_natural {Z Z' : DifferentialGradedModule.{0, 0, 0} D} (hZ : kProj D Z)
    (hZ' : kProj D Z') (g : Z ⟶ Z') :
    (derivedTensorFunctor (bimOf K)).map ((toDerivedCategory' D).map g) ≫ (swapIso hK hZ').hom =
      (swapIso hK hZ).hom ≫ (evalNat g).app ((toDerivedCategory' _).obj K) := by
  have h1 := tensorDerivedIso_natural (bimOf K) hZ hZ' g
  have h2 := evalDerivedIso_natural g hK
  simp only [swapIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, h1, Category.assoc, Category.assoc]
  refine congrArg (fun x ↦ (tensorDerivedIso (bimOf K) hZ).hom ≫ x) ?_
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h2, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Maps from a K-projective `Z` into `RHom(K, Y)` are maps `Θ_Z(K) ⟶ Y`. -/
def homSwap (Y : derivedCategory' D) (W : (kProj D).FullSubcategory) :
    ((kProjQ D).obj W ⟶ (rHomOf K).obj Y) ≃
      ((derivedTensorFunctor (evalBimodule W.obj)).obj ((toDerivedCategory' _).obj K) ⟶ Y) :=
  ((derivedTensorFunctor_adj_derivedHomFunctor (bimOf K)).homEquiv _ _).symm.trans
    ((swapIso hK W.property).homCongr (Iso.refl Y))

theorem homSwap_natural (Y : derivedCategory' D) {W W' : (kProj D).FullSubcategory} (g : W ⟶ W')
    (h : (kProjQ D).obj W' ⟶ (rHomOf K).obj Y) :
    homSwap hK Y W ((kProjQ D).map g ≫ h) =
      (evalNat g.hom).app ((toDerivedCategory' _).obj K) ≫ homSwap hK Y W' h := by
  simp only [homSwap, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
    Adjunction.homEquiv_naturality_left_symm]
  have hn := swapIso_natural hK W.property W'.property g.hom
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [Iso.inv_comp_eq, ← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

end Transfer

section Localized

variable {R : Type} [CommRing R] {D : DifferentialGradedAlgebra.{0, 0} R}

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {ι : Type} (T : ι → derivedCategory' (tensorAlgebra D D)) [∀ i, IsCompactObject.{0} (T i)]
  (Y : derivedCategory' D)
  (hY : ∀ (Z : DifferentialGradedModule.{0, 0, 0} D), kProj D Z → ∀ i (n : ℤ)
    (f : (derivedTensorFunctor (evalBimodule Z)).obj ((T i)⟦n⟧) ⟶ Y), f = 0)

include hY in
theorem evalHom_local (Z : DifferentialGradedModule.{0, 0, 0} D) (hZ : kProj D Z) :
    IntegralARC.WindowLift.localObjects T
      ((derivedHomData (tensorAlgebra D D) D (evalBimodule Z).rightModule
        (evalBimodule Z).leftAction).functor.obj Y) := by
  refine (IntegralARC.WindowLift.localObjects_iff T _).mpr fun i n f ↦ ?_
  apply ((evalAdj Z).homEquiv _ _).symm.injective
  rw [hY Z hZ i n (((evalAdj Z).homEquiv _ _).symm f), Adjunction.homEquiv_counit,
    Functor.map_zero, Limits.zero_comp]

variable {K₁ K₂ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra D D)}
  (e : (IntegralARC.WindowLift.localize T).obj ((toDerivedCategory' _).obj K₁) ≅
    (IntegralARC.WindowLift.localize T).obj ((toDerivedCategory' _).obj K₂))

/-- Maps `Θ_Z(K₁) ⟶ Y` and `Θ_Z(K₂) ⟶ Y` correspond when `K₁` and `K₂` have isomorphic
localizations. -/
def evalHomLocal (W : (kProj D).FullSubcategory) :
    ((derivedTensorFunctor (evalBimodule W.obj)).obj ((toDerivedCategory' _).obj K₁) ⟶ Y) ≃
      ((derivedTensorFunctor (evalBimodule W.obj)).obj ((toDerivedCategory' _).obj K₂) ⟶ Y) :=
  ((evalAdj W.obj).homEquiv _ _).trans
    ((((IntegralARC.WindowLift.localHomIso T e).app
      ⟨_, evalHom_local T Y hY W.obj W.property⟩).toEquiv).trans
      ((evalAdj W.obj).homEquiv _ _).symm)

theorem evalHomLocal_natural {W W' : (kProj D).FullSubcategory} (g : W ⟶ W')
    (h : (derivedTensorFunctor (evalBimodule W'.obj)).obj ((toDerivedCategory' _).obj K₁) ⟶ Y) :
    evalHomLocal T Y hY e W ((evalNat g.hom).app _ ≫ h) =
      (evalNat g.hom).app _ ≫ evalHomLocal T Y hY e W' h := by
  let c := conjugateEquiv (evalAdj W'.obj) (evalAdj W.obj) (evalNat g.hom)
  simp only [evalHomLocal, Equiv.trans_apply, Iso.toEquiv_fun]
  rw [homEquiv_comp_conjugateEquiv (evalAdj W'.obj) (evalAdj W.obj) (evalNat g.hom)]
  have hn : ((IntegralARC.WindowLift.localHomIso T e).app
        ⟨_, evalHom_local T Y hY W.obj W.property⟩).hom
        ((evalAdj W'.obj).homEquiv _ _ h ≫ c.app Y) =
      ((IntegralARC.WindowLift.localHomIso T e).app
        ⟨_, evalHom_local T Y hY W'.obj W'.property⟩).hom ((evalAdj W'.obj).homEquiv _ _ h) ≫
        c.app Y := by
    have := (NatTrans.naturality_apply (IntegralARC.WindowLift.localHomIso T e).hom
      (ObjectProperty.homMk (c.app Y) :
        (⟨_, evalHom_local T Y hY W'.obj W'.property⟩ :
          (IntegralARC.WindowLift.localObjects T).FullSubcategory) ⟶
          ⟨_, evalHom_local T Y hY W.obj W.property⟩)
      ((evalAdj W'.obj).homEquiv _ _ h))
    simp at this
    rw [Iso.app_hom, Iso.app_hom]
    exact this
  rw [hn]
  apply ((evalAdj W.obj).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply, homEquiv_comp_conjugateEquiv (evalAdj W'.obj) (evalAdj W.obj)
    (evalNat g.hom), Equiv.apply_symm_apply]

include hY e in
/-- **Advancing transfer.** If, for every K-projective `Z`, maps from `Θ_Z` of the shifted tests
to `Y` vanish, then K-projective bimodules with isomorphic localizations have isomorphic derived
Hom into `Y`. -/
theorem nonempty_rHom_iso_of_localize_iso (h₁ : kProj _ K₁) (h₂ : kProj _ K₂) :
    Nonempty ((rHomOf K₁).obj Y ≅ (rHomOf K₂).obj Y) := by
  let α : (kProjQ D).op ⋙ yoneda.obj ((rHomOf K₁).obj Y) ≅
      (kProjQ D).op ⋙ yoneda.obj ((rHomOf K₂).obj Y) :=
    NatIso.ofComponents (fun W ↦ Equiv.toIso ((homSwap h₁ Y W.unop).trans
      ((evalHomLocal T Y hY e W.unop).trans (homSwap h₂ Y W.unop).symm))) (by
      intro W₁ W₂ g
      ext h
      change (homSwap h₂ Y W₂.unop).symm (evalHomLocal T Y hY e W₂.unop
          (homSwap h₁ Y W₂.unop ((kProjQ D).map g.unop ≫ h))) =
        (kProjQ D).map g.unop ≫ (homSwap h₂ Y W₁.unop).symm (evalHomLocal T Y hY e W₁.unop
          (homSwap h₁ Y W₁.unop h))
      rw [homSwap_natural, evalHomLocal_natural]
      apply (homSwap h₂ Y W₂.unop).injective
      rw [Equiv.apply_symm_apply, homSwap_natural, Equiv.apply_symm_apply])
  exact ⟨isoOfRestrictedYoneda (kProjQ D) α⟩

end Localized

end IntegralARC.Kernel
