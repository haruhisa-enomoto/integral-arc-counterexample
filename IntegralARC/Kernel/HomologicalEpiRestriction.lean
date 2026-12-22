module

public import IntegralARC.Kernel.HomologicalEpiRegular

/-! # Homological epimorphisms from homotopies of restricted maps

Let `φ : B → C` be a DG map. Suppose the regular module `C`, restricted to `B`, is
homotopically projective, and suppose two `B`-linear chain maps `C → N` (for a DG `C`-module `N`)
are homotopic as soon as they agree at `1`. Then `φ` is a homological epimorphism.

Indeed both hypotheses let morphisms out of `C` and out of `C|_B` be computed in the homotopy
categories, where restriction is bijective on homotopy classes: a class is lifted by right
multiplication by its value at `1`, and a `B`-linear homotopy `H` between restricted `C`-linear
maps gives the `C`-linear homotopy `x ↦ H(1)·x`. Bijectivity of restriction out of `C` for every
target makes the counit invertible at `C`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits
open DifferentialGraded DifferentialGradedModule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

section Adjunction

variable {C D : Type*} [Category C] [Category D] {F : D ⥤ C} {G : C ⥤ D}

/-- The counit of an adjunction is invertible at `X` when the right adjoint is bijective on the
morphisms out of `X`. -/
theorem isIso_counit_app_of_bijective (adj : F ⊣ G) (X : C)
    (h : ∀ Y, Function.Bijective (G.map : (X ⟶ Y) → (G.obj X ⟶ G.obj Y))) :
    IsIso (adj.counit.app X) := by
  have hpre : ∀ Y, Function.Bijective (fun f : X ⟶ Y ↦ adj.counit.app X ≫ f) := by
    intro Y
    have : (fun f : X ⟶ Y ↦ adj.counit.app X ≫ f) = (adj.homEquiv _ _).symm ∘ G.map := by
      funext f
      apply (adj.homEquiv _ _).injective
      simp only [Function.comp_apply, Equiv.apply_symm_apply, Adjunction.homEquiv_unit,
        Functor.map_comp, Adjunction.right_triangle_components_assoc]
    rw [this]
    exact (adj.homEquiv _ _).symm.bijective.comp (h Y)
  obtain ⟨g, hg⟩ := (hpre _).2 (𝟙 (F.obj (G.obj X)))
  replace hg : adj.counit.app X ≫ g = 𝟙 _ := hg
  refine ⟨g, hg, (hpre X).1 ?_⟩
  change adj.counit.app X ≫ g ≫ adj.counit.app X = adj.counit.app X ≫ 𝟙 X
  rw [← Category.assoc, hg]
  simp

/-- Bijectivity of a functor on morphisms out of `X` does not depend on the target up to
isomorphism. -/
theorem bijective_map_of_iso (X : C) {Y Y' : C} (i : Y ≅ Y')
    (h : Function.Bijective (G.map : (X ⟶ Y) → (G.obj X ⟶ G.obj Y))) :
    Function.Bijective (G.map : (X ⟶ Y') → (G.obj X ⟶ G.obj Y')) := by
  have : (G.map : (X ⟶ Y') → (G.obj X ⟶ G.obj Y')) =
      (fun g ↦ g ≫ G.map i.hom) ∘ G.map ∘ (fun f ↦ f ≫ i.inv) := by
    funext f
    simp only [Function.comp_apply, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [this]
  exact ((G.mapIso i).homToEquiv).bijective.comp (h.comp i.symm.homToEquiv.bijective)

end Adjunction

variable {R : Type} [CommRing R] {B C : DifferentialGradedAlgebra.{0, 0} R}

theorem d_one (C : DifferentialGradedAlgebra.{0, 0} R) : C.d 1 = 0 := by
  simpa using C.leibniz 0 0 1 1 (SetLike.one_mem_graded C.grading)
    (SetLike.one_mem_graded C.grading)

/-- A `B`-linear homotopy between restrictions of two maps out of the regular module gives a
`C`-linear homotopy between the maps. -/
theorem homotopic_of_homotopic_restrictScalarsHom (φ : B.Hom C) {N : DifferentialGradedModule C}
    {f₁ f₂ : regularModule C ⟶ N}
    (h : Homotopic (restrictScalarsHom φ f₁) (restrictScalarsHom φ f₂)) : Homotopic f₁ f₂ := by
  obtain ⟨H⟩ := h
  let y : N.M := H.toLinearMap (1 : C.A)
  have hy : y ∈ N.grading (-1) :=
    N.mem_grading_congr (by norm_num) (H.map_grading 0 (1 : C.A) (SetLike.one_mem_graded C.grading))
  have hdy : N.d y = f₁.toFun 1 - f₂.toFun 1 := by
    have := H.homotopy_eq (1 : C.A)
    erw [d_one, map_zero, add_zero] at this
    exact this.symm
  let L : C.A →ₗ[MulOpposite C.A] N.M :=
    { toFun := fun x ↦ MulOpposite.op x • y
      map_add' := fun x x' ↦ by rw [MulOpposite.op_add, add_smul]
      map_smul' := fun c x ↦ by
        change MulOpposite.op (x * c.unop) • y = c • MulOpposite.op x • y
        rw [MulOpposite.op_mul, MulOpposite.op_unop, mul_smul] }
  refine ⟨{ toLinearMap := L
            map_grading := fun n x hx ↦ N.mem_grading_congr (by ring) (N.smul_mem (-1) n y x hy hx)
            homotopy_eq := fun x ↦ ?_ }⟩
  change f₁.toFun x - f₂.toFun x = N.d (MulOpposite.op x • y) + MulOpposite.op (C.d x) • y
  induction x using DirectSum.Decomposition.inductionOn C.grading with
  | zero => simp only [map_zero, sub_zero, MulOpposite.op_zero, zero_smul, add_zero]
  | @homogeneous n x =>
    have hx1 : (x : C.A) = MulOpposite.op (x : C.A) • (1 : C.A) := by
      change (x : C.A) = 1 * (x : C.A); rw [one_mul]
    rw [N.leibniz (-1) n y x hy x.2, hdy]
    conv_lhs => rw [hx1, f₁.map_smul, f₂.map_smul, ← smul_sub]
    simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul,
      one_smul, neg_add_cancel_right]
  | add x x' hx hx' =>
    rw [map_add, map_add, add_sub_add_comm, hx, hx']
    simp only [MulOpposite.op_add, add_smul, map_add]
    abel

/-- Restriction of scalars is bijective on homotopy classes of maps out of the regular module,
when restricted maps agreeing at `1` are homotopic. -/
theorem bijective_restrictScalarsHomotopyFunctor_map (φ : B.Hom C) (N : DifferentialGradedModule C)
    (hnull : ∀ g g' : restrictScalars φ (regularModule C) ⟶ restrictScalars φ N,
      g.toFun (1 : C.A) = g'.toFun (1 : C.A) → Homotopic g g') :
    Function.Bijective ((restrictScalarsHomotopyFunctor φ).map :
      ((toHomotopyCategory C).obj (regularModule C) ⟶ (toHomotopyCategory C).obj N) → _) := by
  constructor
  · intro a b hab
    obtain ⟨f₁, rfl⟩ := (toHomotopyCategory C).map_surjective a
    obtain ⟨f₂, rfl⟩ := (toHomotopyCategory C).map_surjective b
    rw [restrictScalarsHomotopyFunctor_map_toHomotopyCategory_map,
      restrictScalarsHomotopyFunctor_map_toHomotopyCategory_map] at hab
    replace hab := (Quotient.functor_map_eq_iff (homotopyRel B) _ _).1 hab
    exact (Quotient.functor_map_eq_iff _ _ _).2 (homotopic_of_homotopic_restrictScalarsHom φ hab)
  · intro b
    obtain ⟨g, rfl⟩ := (toHomotopyCategory B).map_surjective b
    let y : N.M := g.toFun (1 : C.A)
    have h1 : y ∈ N.grading 0 :=
      g.map_grading 0 (1 : C.A) (SetLike.one_mem_graded C.grading)
    have hd1 : N.d y = 0 := by
      have := LinearMap.congr_fun g.map_d (1 : C.A)
      change g.toFun (C.d 1) = N.d y at this
      rw [← this, d_one]
      exact g.toFun.map_zero
    refine ⟨(toHomotopyCategory C).map (rightMulHom y h1 hd1), ?_⟩
    rw [restrictScalarsHomotopyFunctor_map_toHomotopyCategory_map]
    refine CategoryTheory.Quotient.sound _ (hnull _ _ ?_)
    change MulOpposite.op (1 : C.A) • y = y
    rw [MulOpposite.op_one, one_smul]

/-- Derived restriction is bijective on morphisms out of the regular module when restriction is
bijective on homotopy classes and both the regular module and its restriction are homotopically
projective. -/
theorem bijective_derivedRestriction_map (φ : B.Hom C) (N : DifferentialGradedModule C)
    (hproj : (acyclic' B).leftOrthogonal
      ((toHomotopyCategory B).obj (restrictScalars φ (regularModule C))))
    (hK : Function.Bijective ((restrictScalarsHomotopyFunctor φ).map :
      ((toHomotopyCategory C).obj (regularModule C) ⟶ (toHomotopyCategory C).obj N) → _)) :
    Function.Bijective ((derivedRestriction φ).map :
      ((quasiIsomorphisms' C).Q.obj ((toHomotopyCategory C).obj (regularModule C)) ⟶
        (quasiIsomorphisms' C).Q.obj ((toHomotopyCategory C).obj N)) → _) := by
  set X := (toHomotopyCategory C).obj (regularModule C)
  set Y := (toHomotopyCategory C).obj N
  let e := derivedRestrictionFactorization φ
  have hQC := bijective_q_map_of_leftOrthogonal
    (leftOrthogonal_acyclic_toHomotopyCategory_regularModule (A := C)) Y
  have hQB := bijective_q_map_of_leftOrthogonal hproj
    ((restrictScalarsHomotopyFunctor φ).obj Y)
  have hcomp : (derivedRestriction φ).map ∘ ((quasiIsomorphisms' C).Q.map : (X ⟶ Y) → _) =
      ((e.app X).symm.homCongr (e.app Y).symm) ∘ (quasiIsomorphisms' B).Q.map ∘
        (restrictScalarsHomotopyFunctor φ).map := by
    funext u
    simp only [Function.comp_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.symm_hom, Iso.app_hom,
      Iso.app_inv]
    rw [← Functor.comp_map, ← Functor.comp_map, ← e.hom.naturality_assoc, Iso.hom_inv_id_app,
      Category.comp_id]
  refine (Function.Bijective.of_comp_iff _ hQC).1 ?_
  rw [hcomp]
  exact ((e.app X).symm.homCongr (e.app Y).symm).bijective.comp (hQB.comp hK)

/-- **A DG map is a homological epimorphism** when the restricted regular module is
homotopically projective and restricted maps out of the regular module that agree at `1` are
homotopic. -/
theorem isHomologicalEpi_of_restriction (φ : B.Hom C)
    (hproj : (acyclic' B).leftOrthogonal
      ((toHomotopyCategory B).obj (restrictScalars φ (regularModule C))))
    (hnull : ∀ (N : DifferentialGradedModule C)
      (g g' : restrictScalars φ (regularModule C) ⟶ restrictScalars φ N),
      g.toFun (1 : C.A) = g'.toFun (1 : C.A) → Homotopic g g') :
    IsHomologicalEpi φ := by
  refine isHomologicalEpi_of_regular φ (isIso_counit_app_of_bijective _ _ fun Y ↦ ?_)
  let Q := (quasiIsomorphisms' C).Q
  let K := Q.objPreimage Y
  refine bijective_map_of_iso _ (Q.objObjPreimageIso Y) ?_
  exact bijective_derivedRestriction_map φ K.as hproj
    (bijective_restrictScalarsHomotopyFunctor_map φ K.as (hnull K.as))

end IntegralARC.Kernel
