module

public import IntegralARC.Kernel.HomologicalEpiRestriction
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomLeftOrthogonal

/-! # The counit of tensor and derived Hom out of a bimodule

Let `N` be a DG `(A, C)`-bimodule whose right module is homotopically projective. The counit of
`- ⊗ᴸ_A N ⊣ RHom_C(N, -)` is invertible at the regular module `C` once there is a homotopically
projective resolution `s : S → Hom_C(N, C)` over `A` whose adjoint `S ⊗_A N → C` is a
quasi-isomorphism between homotopically projective modules. If moreover `A ⊗ᴸ_A N` is compact,
the counit is invertible everywhere, so `RHom_C(N, -)` is fully faithful.

The proof compares morphisms out of `C` in `D(C)` with their images in `D(A)` through the
homotopy categories, where Hom out of `N` computes derived Hom (Stacks 0BYW) and the tensor–Hom
adjunction holds (Stacks 09LN).
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
open ZeroObject

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

variable {R : Type} [CommRing R] {A C : DifferentialGradedAlgebra.{0, 0} R}

/-- The regular module `C` in its homotopy category. -/
abbrev regK (C : DifferentialGradedAlgebra.{0, 0} R) : HomotopyCategory C :=
  (toHomotopyCategory C).obj (regularModule C)

/-- Hom out of the bimodule on homotopy categories. -/
abbrev homK (N : Bimodule A C) : HomotopyCategory C ⥤ HomotopyCategory A :=
  homHomotopyCategoryFunctor A C N.rightModule N.leftAction

/-- Derived Hom out of the bimodule. -/
abbrev rHomD (N : Bimodule A C) : derivedCategory' C ⥤ derivedCategory' A :=
  (derivedHomData A C N.rightModule N.leftAction).functor

/-- The tensor–Hom adjunction on homotopy categories. -/
abbrev adjK (N : Bimodule A C) : tensorHomotopyFunctor N ⊣ homK N :=
  tensorHomotopyFunctor_adj_homHomotopyCategoryFunctor N

/-- The derived tensor–Hom adjunction. -/
abbrev adjD (N : Bimodule A C) : derivedTensorFunctor N ⊣ rHomD N :=
  derivedTensorFunctor_adj_derivedHomFunctor N

section Projective

variable (N : Bimodule A C)
  (hN : (acyclic' C).leftOrthogonal ((toHomotopyCategory C).obj N.rightModule))

/-- A map to a zero object out of an acyclic module is a quasi-isomorphism. -/
theorem quasiIso_toZero {Y : HomotopyCategory C} (hY : acyclic' C Y) :
    quasiIsomorphisms' C (0 : Y ⟶ 0) := by
  rw [← acyclic_trW_eq_quasiIsomorphisms']
  have h1 : acyclic' C (Y⟦(1 : ℤ)⟧) := (acyclic' C).le_shift 1 Y hY
  exact ObjectProperty.trW.mk _ (Pretriangulated.contractible_distinguished₂ Y) h1

include hN in
/-- **Tensoring with `N` keeps homotopically projective modules homotopically projective**, when
the right module of `N` is homotopically projective. -/
theorem tensorHomotopy_leftOrthogonal {S : HomotopyCategory A}
    (hS : (acyclic' A).leftOrthogonal S) :
    (acyclic' C).leftOrthogonal ((tensorHomotopyFunctor N).obj S) := by
  intro Y f hY
  let QA := (quasiIsomorphisms' A).Q
  set g := (adjK N).homEquiv _ _ f
  have hinv := isInvertedBy_homToDerivedCategory_of_bijective_q_map A C N.rightModule
    N.leftAction (fun P ↦ bijective_q_map_of_leftOrthogonal hN P)
  have hiso : IsIso (QA.map ((homK N).map (0 : Y ⟶ 0))) := hinv _ (quasiIso_toZero hY)
  have : (homK N).Additive := (adjK N).right_adjoint_additive
  have hz : IsZero (QA.obj ((homK N).obj 0)) :=
    QA.map_isZero ((homK N).map_isZero (isZero_zero _))
  have hzY : IsZero (QA.obj ((homK N).obj Y)) := hz.of_iso (asIso (QA.map ((homK N).map 0)))
  have hg : QA.map g = 0 := hzY.eq_of_tgt _ _
  have hg0 : g = 0 := (bijective_q_map_of_leftOrthogonal hS _).1 (by rw [hg, Functor.map_zero])
  have : f = ((adjK N).homEquiv _ _).symm g := by simp [g]
  rw [this, hg0]
  simp

end Projective

section Regular

variable (N : Bimodule A C)
  (hN : (acyclic' C).leftOrthogonal ((toHomotopyCategory C).obj N.rightModule))
  {S : HomotopyCategory A} (hS : (acyclic' A).leftOrthogonal S)
  (s : S ⟶ (homK N).obj (regK C)) [IsIso ((quasiIsomorphisms' A).Q.map s)]
  (hT : (acyclic' C).leftOrthogonal ((tensorHomotopyFunctor N).obj S))
  [IsIso ((quasiIsomorphisms' C).Q.map (((adjK N).homEquiv _ _).symm s))]

omit [IsIso ((quasiIsomorphisms' A).Q.map s)] in
include hT in
/-- In the homotopy categories, `f ↦ s ≫ Hom(N, f)` is bijective on maps out of `C`. -/
theorem bijective_comp_homK_map (Y : HomotopyCategory C) :
    Function.Bijective (fun f : regK C ⟶ Y ↦ s ≫ (homK N).map f) := by
  set c := ((adjK N).homEquiv _ _).symm s
  have hc : (fun f : regK C ⟶ Y ↦ s ≫ (homK N).map f) =
      ((adjK N).homEquiv _ _) ∘ (fun f ↦ c ≫ f) := by
    funext f
    simp only [Function.comp_apply, c, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply]
  rw [hc]
  refine ((adjK N).homEquiv _ _).bijective.comp ?_
  have hQ1 := bijective_q_map_of_leftOrthogonal
    (leftOrthogonal_acyclic_toHomotopyCategory_regularModule (A := C)) Y
  have hQ2 := bijective_q_map_of_leftOrthogonal hT Y
  have key : (quasiIsomorphisms' C).Q.map ∘ (fun f : regK C ⟶ Y ↦ c ≫ f) =
      (fun g ↦ (quasiIsomorphisms' C).Q.map c ≫ g) ∘ (quasiIsomorphisms' C).Q.map := by
    funext f; simp
  refine (Function.Bijective.of_comp_iff' hQ2 _).1 ?_
  rw [key]
  have hpre : Function.Bijective (fun g : (quasiIsomorphisms' C).Q.obj (regK C) ⟶
      (quasiIsomorphisms' C).Q.obj Y ↦
      (quasiIsomorphisms' C).Q.map c ≫ g) :=
    ⟨fun g g' h ↦ (cancel_epi _).1 h, fun g ↦ ⟨inv ((quasiIsomorphisms' C).Q.map c) ≫ g, by simp⟩⟩
  exact hpre.comp hQ1

include hN hS s hT in
/-- Derived Hom out of `N` is bijective on maps out of `C` into the class of a module. -/
theorem bijective_rHomD_map (Y : HomotopyCategory C) :
    Function.Bijective ((rHomD N).map : ((quasiIsomorphisms' C).Q.obj (regK C) ⟶
      (quasiIsomorphisms' C).Q.obj Y) → _) := by
  let QA := (quasiIsomorphisms' A).Q
  let QC := (quasiIsomorphisms' C).Q
  let e : homK N ⋙ QA ≅ QC ⋙ rHomD N :=
    DerivedHomData.comparisonNatIso A C N.rightModule N.leftAction
      (derivedHomData A C N.rightModule N.leftAction)
      (fun P ↦ bijective_q_map_of_leftOrthogonal hN P)
  have hQC := bijective_q_map_of_leftOrthogonal
    (leftOrthogonal_acyclic_toHomotopyCategory_regularModule (A := C)) Y
  have hQA := bijective_q_map_of_leftOrthogonal hS ((homK N).obj Y)
  -- the composite with `QC.map` is conjugate to `QA.map ∘ homK.map`
  have hconj : (rHomD N).map ∘ (QC.map : (regK C ⟶ Y) → _) =
      (fun g ↦ e.inv.app (regK C) ≫ g ≫ e.hom.app Y) ∘ QA.map ∘ (homK N).map := by
    funext f
    have := e.hom.naturality f
    rw [Functor.comp_map, Functor.comp_map] at this
    simp only [Function.comp_apply]
    rw [this, Iso.inv_hom_id_app_assoc]
  have hconjB : Function.Bijective (fun g : QA.obj ((homK N).obj (regK C)) ⟶
      QA.obj ((homK N).obj Y) ↦ e.inv.app (regK C) ≫ g ≫ e.hom.app Y) :=
    ((e.app (regK C)).symm.homCongr (e.app Y).symm).symm.bijective
  -- precomposing with the invertible `QA.map s`
  have hpre : Function.Bijective (fun g : QA.obj ((homK N).obj (regK C)) ⟶
      QA.obj ((homK N).obj Y) ↦ QA.map s ≫ g) :=
    ⟨fun g g' h ↦ (cancel_epi _).1 h, fun g ↦ ⟨inv (QA.map s) ≫ g, by simp⟩⟩
  have hmid : Function.Bijective (QA.map ∘ ((homK N).map : (regK C ⟶ Y) → _)) := by
    refine (Function.Bijective.of_comp_iff' hpre _).1 ?_
    have : (fun g ↦ QA.map s ≫ g) ∘ QA.map ∘ ((homK N).map : (regK C ⟶ Y) → _) =
        QA.map ∘ (fun f ↦ s ≫ (homK N).map f) := by
      funext f; simp
    rw [this]
    exact hQA.comp (bijective_comp_homK_map N s hT Y)
  refine (Function.Bijective.of_comp_iff _ hQC).1 ?_
  rw [hconj]
  exact hconjB.comp hmid

include hN hS s hT in
/-- **The counit at the regular module.** -/
theorem isIso_counit_app_regK :
    IsIso ((adjD N).counit.app ((quasiIsomorphisms' C).Q.obj (regK C))) := by
  refine isIso_counit_app_of_bijective _ _ fun Y ↦ ?_
  let QC := (quasiIsomorphisms' C).Q
  refine bijective_map_of_iso _ (QC.objObjPreimageIso Y) ?_
  exact bijective_rHomD_map N hN hS s hT _

end Regular

section Everywhere

variable (N : Bimodule A C)

/-- **The counit is invertible everywhere** once it is at the regular module, when `A ⊗ᴸ_A N` is
compact. -/
theorem isIso_counit_of_regular
    [IsCompactObject.{0} ((derivedTensorFunctor N).obj
      ((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A)))]
    (h : IsIso ((adjD N).counit.app ((quasiIsomorphisms' C).Q.obj (regK C)))) :
    IsIso (adjD N).counit := by
  let adj := adjD N
  have : (rHomD N).Additive := adj.right_adjoint_additive
  let _ : (rHomD N).CommShift ℤ := adj.rightAdjointCommShift ℤ
  have : adj.CommShift ℤ := adj.commShift_of_leftAdjoint ℤ
  have : (rHomD N).IsTriangulated := adj.isTriangulated_rightAdjoint
  have : IsCompactObject.{0}
      ((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A)) :=
    isCompactObject_q_regularModule A
  have hcop := preservesColimitsOfShape_discrete_derivedHomFunctor N
  have key : ∀ X, IsIso (adj.counit.app X) := by
    refine property_of_coproducts_of_two_out_of_three_of_shifts C
      (fun X => IsIso (adj.counit.app X)) (fun {ι} K hK => ?_) (fun Δ hΔ => ?_) (fun k => ?_)
    · have := hcop ι
      exact isIso_counit_app_sigma adj K hK
    · exact isIso_counit_app_of_mem_distTriang adj Δ hΔ
    · exact isIso_counit_app_shift adj _ h k
  exact NatIso.isIso_of_isIso_app _

/-- **The counit criterion.** For a bimodule whose right module is homotopically projective and
compact, the counit of `- ⊗ᴸ_A N ⊣ RHom_C(N, -)` is invertible once a homotopically projective
resolution `s : S → Hom_C(N, C)` has an adjoint `S ⊗_A N → C` inverted by localization. -/
theorem isIso_counit_of_resolution
    (hN : (acyclic' C).leftOrthogonal ((toHomotopyCategory C).obj N.rightModule))
    (hNc : IsCompactObject.{0}
      ((toHomotopyCategory C ⋙ (quasiIsomorphisms' C).Q).obj N.rightModule))
    {S : HomotopyCategory A} (hS : (acyclic' A).leftOrthogonal S)
    (s : S ⟶ (homK N).obj (regK C)) [IsIso ((quasiIsomorphisms' A).Q.map s)]
    [IsIso ((quasiIsomorphisms' C).Q.map (((adjK N).homEquiv _ _).symm s))] :
    IsIso (adjD N).counit := by
  have : IsCompactObject.{0} ((derivedTensorFunctor N).obj
      ((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A))) :=
    isCompactObject_of_iso (derivedTensorRegularIso N) hNc
  exact isIso_counit_of_regular N (isIso_counit_app_regK N hN hS s
    (tensorHomotopy_leftOrthogonal N hN hS))

end Everywhere

end IntegralARC.Kernel
