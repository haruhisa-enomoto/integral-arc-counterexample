module

public import IntegralARC.Kernel.CounitCriterion
public import IntegralARC.Kernel.HomTransfer
public import IntegralARC.Kernel.ListKernel

/-! # Derived tensor with a composite through a homotopically projective bimodule

Compute on homotopically projective inputs. The first tensor product remains
homotopically projective, so strict associativity gives the required comparison.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule

/-- Descend an isomorphism of functors along a full essentially surjective functor. -/
def descendIso {C D E : Type*} [Category* C] [Category* D] [Category* E] (q : C ⥤ D)
    [q.Full] [q.EssSurj] {F G : D ⥤ E} (e : q ⋙ F ≅ q ⋙ G) : F ≅ G :=
  NatIso.ofComponents (fun X ↦
    (F.mapIso (q.objObjPreimageIso X)).symm ≪≫ e.app (q.objPreimage X) ≪≫
      G.mapIso (q.objObjPreimageIso X)) fun {X Y} f ↦ by
    let a := q.objObjPreimageIso X
    let b := q.objObjPreimageIso Y
    have h := e.hom.naturality (q.preimage (a.hom ≫ f ≫ b.inv))
    simp only [Functor.comp_map, Functor.map_preimage] at h
    have hf : f ≫ b.inv = a.inv ≫ (a.hom ≫ f ≫ b.inv) := by simp
    have hg : a.hom ≫ f = (a.hom ≫ f ≫ b.inv) ≫ b.hom := by simp
    change F.map f ≫ F.map b.inv ≫ _ ≫ G.map b.hom =
      (F.map a.inv ≫ _ ≫ G.map a.hom) ≫ G.map f
    rw [← Category.assoc, ← Functor.map_comp, hf, Functor.map_comp, Category.assoc,
      Category.assoc, Category.assoc, ← Functor.map_comp, hg, G.map_comp,
      ← Category.assoc (F.map (a.hom ≫ f ≫ b.inv))]
    erw [h, Category.assoc]
    rfl

variable {R : Type} [CommRing R] {A B C : DifferentialGradedAlgebra.{0,0} R}

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

theorem kProj_tensor (P : Bimodule A B) (hP : kProj B P.rightModule)
    {X : DifferentialGradedModule.{0,0,0} A} (hX : kProj A X) :
    kProj B (tensorObj P X) := by
  exact (acyclic' B).leftOrthogonal.prop_of_iso ((tensorCompFunctor_quotient P).symm.app X)
    (tensorHomotopy_leftOrthogonal P hP hX)

/-- Associativity on projective resolutions. -/
def compAtProj (P : Bimodule A B) (Q : Bimodule B C) (hP : kProj B P.rightModule)
    {X : DifferentialGradedModule.{0,0,0} A} (hX : kProj A X) :
    (derivedTensorFunctor (compTensor P Q)).obj ((toDerivedCategory' A).obj X) ≅
      (derivedTensorFunctor Q).obj ((derivedTensorFunctor P).obj ((toDerivedCategory' A).obj X)) :=
  tensorDerivedIso _ hX ≪≫ (toDerivedCategory' C).mapIso (assocIso P Q X) ≪≫
    (tensorDerivedIso Q (kProj_tensor P hP hX)).symm ≪≫
    (derivedTensorFunctor Q).mapIso (tensorDerivedIso P hX).symm

theorem compAtProj_natural (P : Bimodule A B) (Q : Bimodule B C) (hP : kProj B P.rightModule)
    {X Y : DifferentialGradedModule.{0,0,0} A} (hX : kProj A X) (hY : kProj A Y) (f : X ⟶ Y) :
    (derivedTensorFunctor (compTensor P Q)).map ((toDerivedCategory' A).map f) ≫
      (compAtProj P Q hP hY).hom =
    (compAtProj P Q hP hX).hom ≫
      (derivedTensorFunctor Q).map ((derivedTensorFunctor P).map ((toDerivedCategory' A).map f)) := by
  have hinv (T : Bimodule B C) {U V : DifferentialGradedModule.{0,0,0} B}
      (hU : kProj B U) (hV : kProj B V) (g : U ⟶ V) :
      (toDerivedCategory' C).map (tensorModuleHom B C T g) ≫ (tensorDerivedIso T hV).inv =
        (tensorDerivedIso T hU).inv ≫ (derivedTensorFunctor T).map ((toDerivedCategory' B).map g) := by
    rw [← cancel_epi (tensorDerivedIso T hU).hom, Iso.hom_inv_id_assoc,
      ← Category.assoc, ← tensorDerivedIso_natural _ hU hV, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hPf :
      (toDerivedCategory' B).map (tensorModuleHom A B P f) ≫ (tensorDerivedIso P hY).inv =
        (tensorDerivedIso P hX).inv ≫ (derivedTensorFunctor P).map ((toDerivedCategory' A).map f) := by
    rw [← cancel_epi (tensorDerivedIso P hX).hom, Iso.hom_inv_id_assoc,
      ← Category.assoc, ← tensorDerivedIso_natural _ hX hY, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have ha : tensorModuleHom A C (compTensor P Q) f ≫ (assocIso P Q Y).hom =
      (assocIso P Q X).hom ≫ tensorModuleHom B C Q (tensorModuleHom A B P f) :=
    assocForward_naturality P Q f
  simp only [compAtProj, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc, tensorDerivedIso_natural, Category.assoc, ← Category.assoc
    ((toDerivedCategory' C).map _), ← Functor.map_comp, ha, Functor.map_comp, Category.assoc,
    ← Category.assoc ((toDerivedCategory' C).map (tensorModuleHom B C Q _)),
    hinv, Category.assoc, ← Functor.map_comp, hPf, Functor.map_comp]

/-- **Tensoring with a composite is the composite of the derived tensors** when the first
bimodule is homotopically projective on the right. -/
def projectiveCompIso (P : Bimodule A B) (Q : Bimodule B C) (hP : kProj B P.rightModule) :
    derivedTensorFunctor (compTensor P Q) ≅ derivedTensorFunctor P ⋙ derivedTensorFunctor Q :=
  descendIso (kProjQ A) <| NatIso.ofComponents
    (fun X ↦ compAtProj P Q hP X.property)
    (fun {X Y} f ↦ compAtProj_natural P Q hP X.property Y.property f.hom)

end IntegralARC.Kernel
