module

public import StacksFrontier.Algebra.DifferentialGraded.Module.LeftOrthogonalAcyclic
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorFunctor
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryCoproducts
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorCounitDevissage
public import StacksFrontier.CategoryTheory.Triangulated.LocalizingReflector
public import StacksFrontier.CategoryTheory.Triangulated.LocalizingReflectorKernel
public import StacksFrontier.CategoryTheory.Triangulated.LocallySmallTransport

/-! # Identifying the kernel from the compact tests for local objects -/

@[expose] public noncomputable section
namespace IntegralARC
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DifferentialGradedModule
attribute [local instance 10000] instPretriangulatedHomotopyCategory'
universe u v w
set_option quotPrecheck false

namespace DGUtil
variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra.{u, u} R)

/-- The unbounded derived category of DG modules over a DG `R`-algebra is locally `u`-small. -/
theorem dgDerivedLocallySmall : LocallySmall.{u} (derivedCategory' A) where
  hom_small X Y := by
    obtain ⟨M, rfl⟩ := (Localization.Construction.objEquiv (quasiIsomorphisms' A)).surjective X
    obtain ⟨N, rfl⟩ := (Localization.Construction.objEquiv (quasiIsomorphisms' A)).surjective Y
    rw [Localization.Construction.objEquiv_apply, Localization.Construction.objEquiv_apply]
    obtain ⟨P, f, hf, hP⟩ := exists_quasiIso_leftOrthogonal_acyclic A M.as
    let J := toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q
    have : IsIso (J.map f) := (isIso_q_map_toHomotopyCategory_map_iff A f).mpr hf
    let e := (asIso (J.map f)).homCongr (Iso.refl (J.obj N.as))
    let g (z : P ⟶ N.as) := e (J.map z)
    have hs : Small.{u} (P ⟶ N.as) := small_of_injective (f := fun t : P ⟶ N.as ↦ t.toFun)
      (fun _ _ h ↦ DifferentialGradedModule.Hom.ext h)
    apply small_of_surjective (f := g)
    exact e.surjective.comp ((map_q_bijective_of_leftOrthogonal hP N).surjective.comp
      (show Function.Surjective ((toHomotopyCategory A).map : (P ⟶ N.as) → _) from
        (toHomotopyCategory A).map_surjective))

end DGUtil

section
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [LocallySmall.{w} C] [HasCoproducts.{w} C] {ι : Type w} (K : ι → C)
  {D : Type*} [Category* D] [HasZeroMorphisms D] {L : C ⥤ D} {F : D ⥤ C} (l : L ⊣ F)

include l in
theorem kernel_iff_localizingClosure (hk : ∀ i, IsCompactObject.{w} (K i))
    (him : F.essImage = ((ObjectProperty.ofObj K).localizingClosure.{w}).rightOrthogonal) (X : C) :
    IsZero (L.obj X) ↔ ((ObjectProperty.ofObj K).localizingClosure.{w}) X := by
  have vanish (hx : IsZero (L.obj X)) {Y : C}
      (hy : ((ObjectProperty.ofObj K).localizingClosure.{w}).rightOrthogonal Y) :
      Subsingleton (X ⟶ Y) := by
    rw [← him] at hy
    obtain ⟨V, ⟨e⟩⟩ := hy
    exact ((l.homEquiv X V).trans ((Iso.refl X).homCongr e)).subsingleton_congr.mp
      ⟨fun f g ↦ hx.eq_of_src f g⟩
  constructor
  · intro hx
    obtain ⟨B, Y, i, g, v, ht, hB, hY⟩ := exists_distTriang_localizingClosure_rightOrthogonal K hk X
    have hy : ((ObjectProperty.ofObj K).localizingClosure.{w}).rightOrthogonal Y := by
      rwa [ObjectProperty.rightOrthogonal_localizingClosure]
    let T := Triangle.mk i g v
    obtain ⟨r, hr⟩ := T.coyoneda_exact₂ ht (𝟙 X) ((vanish hx hy).elim _ _)
    exact ((ObjectProperty.ofObj K).localizingClosure.{w}).prop_of_retract
      (show Retract X B from ⟨r, i, hr.symm⟩) hB
  · intro hx
    have hy : ((ObjectProperty.ofObj K).localizingClosure.{w}).rightOrthogonal (F.obj (L.obj X)) :=
      him ▸ (show F.essImage _ from ⟨_, ⟨Iso.refl _⟩⟩)
    have hs : Subsingleton (X ⟶ F.obj (L.obj X)) := subsingleton_of_forall_eq 0 (fun f ↦ hy f hx)
    exact (IsZero.iff_id_eq_zero _).mpr (((l.homEquiv _ _).subsingleton_congr.mpr hs).elim _ _)

end
end IntegralARC
end
