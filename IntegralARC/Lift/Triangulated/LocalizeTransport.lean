module

public import IntegralARC.Lift.Triangulated.JointLocalCompact
public import IntegralARC.Lift.Triangulated.KernelCondition

/-! # Transporting equal localizations along a functor

Let `F : D' ⥤ D` be triangulated and preserve coproducts, and suppose `F` sends every test of a
family `K'` in `D'` into the localizing closure of a family `K` in `D`. If two objects of `D'`
have isomorphic `K'`-localizations, their images have isomorphic `K`-localizations.

In the stabilized lift this is applied to `- ⊠ N` for a fixed auxiliary bimodule `N`: a
bimodule `M` and a compact bimodule with the same one-sided localization give exterior products
with the same localization. -/

@[expose] public noncomputable section
namespace IntegralARC.WindowLift
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ObjectProperty
universe w v u v' u'

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] [LocallySmall.{w} D]
  [HasCoproducts.{w} D]

variable {ι : Type w} (K : ι → D) [∀ i, IsCompactObject.{w} (K i)]

/-- An object and the local part of a test triangle have the same localization. -/
theorem exists_local_part (X : D) :
    ∃ (E : D) (g : X ⟶ E) (Z : D) (h : E ⟶ Z) (b : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk g h b ∈ distTriang D ∧ (ofObj K).localizingClosure.{w} Z ∧ localObjects K E := by
  obtain ⟨E', E'', f, g, h, hT, hE', hE''⟩ :=
    exists_distTriang_localizingClosure_rightOrthogonal K (fun i ↦ inferInstance) X
  have hl : localObjects K E'' :=
    (localObjects_iff K E'').mpr fun i n φ ↦ hE'' φ ⟨K i, n, Iso.refl _, ofObj_apply K i⟩
  refine ⟨E'', g, E'⟦(1 : ℤ)⟧, h, -f⟦(1 : ℤ)⟧', rot_of_distTriang _ hT,
    (ofObj K).localizingClosure.le_shift 1 _ hE', hl⟩

/-- The localization of a local object is the object itself. -/
def localizeLocalIso {E : D} (hE : localObjects K E) :
    ((localize K).obj E).obj ≅ E :=
  have adj := Adjunction.ofIsRightAdjoint (localObjects K).ι
  have : IsIso (adj.unit.app E) := adj.isIso_unit_app_of_iso (Iso.refl ((localObjects K).ι.obj ⟨E, hE⟩))
  (asIso (adj.unit.app E)).symm

/-- The localization of an object, read in `D`, is the local part of a test triangle. -/
def localizeLocalPartIso {X E Z : D} (g : X ⟶ E) (h : E ⟶ Z) (b : Z ⟶ X⟦(1 : ℤ)⟧)
    (hT : Triangle.mk g h b ∈ distTriang D) (hZ : (ofObj K).localizingClosure.{w} Z)
    (hE : localObjects K E) : ((localize K).obj X).obj ≅ E :=
  have : IsIso ((localize K).map g) := localize_map_isIso K _ hT hZ
  (localObjects K).ι.mapIso (asIso ((localize K).map g)) ≪≫ localizeLocalIso K hE

variable {D' : Type u'} [Category.{v'} D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] [IsTriangulated D']
  [LocallySmall.{w} D'] [HasCoproducts.{w} D']
  {ι' : Type w} (K' : ι' → D') [∀ i, IsCompactObject.{w} (K' i)]

/-- **Equal localizations are transported** by a triangulated coproduct-preserving functor that
sends the source tests into the localizing closure of the target tests. -/
theorem nonempty_localize_functor_iso (F : D' ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
    (hF : ∀ i, (ofObj K).localizingClosure.{w} (F.obj (K' i)))
    {X Y : D'} (e : (localize K').obj X ≅ (localize K').obj Y) :
    Nonempty ((localize K).obj (F.obj X) ≅ (localize K).obj (F.obj Y)) := by
  have hle := localizingClosure_le_inverseImage F (ofObj K') (ofObj K)
    (fun _ hX ↦ by obtain ⟨i⟩ := hX; exact hF i)
  have side (X : D') : ∃ E : D', localObjects K' E ∧
      Nonempty (((localize K').obj X).obj ≅ E) ∧
      Nonempty ((localize K).obj (F.obj X) ≅ (localize K).obj (F.obj E)) := by
    obtain ⟨E, g, Z, h, b, hT, hZ, hE⟩ := exists_local_part K' X
    refine ⟨E, hE, ⟨localizeLocalPartIso K' g h b hT hZ hE⟩, ?_⟩
    have hT' := F.map_distinguished _ hT
    have : IsIso ((localize K).map (F.map g)) :=
      localize_map_isIso K _ hT' (hle _ hZ)
    exact ⟨asIso ((localize K).map (F.map g))⟩
  obtain ⟨E₁, -, ⟨e₁⟩, ⟨f₁⟩⟩ := side X
  obtain ⟨E₂, -, ⟨e₂⟩, ⟨f₂⟩⟩ := side Y
  let u : E₁ ≅ E₂ := e₁.symm ≪≫ (localObjects K').ι.mapIso e ≪≫ e₂
  exact ⟨f₁ ≪≫ (localize K).mapIso (F.mapIso u) ≪≫ f₂.symm⟩

/-- **Functors commute with localization** when they send the source tests into the localizing
closure of the target tests and source local objects to target local objects. -/
theorem nonempty_localize_obj_functor_iso (F : D' ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
    (hF : ∀ i, (ofObj K).localizingClosure.{w} (F.obj (K' i)))
    (hloc : ∀ E, localObjects K' E → localObjects K (F.obj E)) (X : D') :
    Nonempty (((localize K).obj (F.obj X)).obj ≅ F.obj ((localize K').obj X).obj) := by
  have hle := localizingClosure_le_inverseImage F (ofObj K') (ofObj K)
    (fun _ hX ↦ by obtain ⟨i⟩ := hX; exact hF i)
  obtain ⟨E, g, Z, h, b, hT, hZ, hE⟩ := exists_local_part K' X
  have hT' := F.map_distinguished _ hT
  exact ⟨localizeLocalPartIso K (F.map g) (F.map h) _ hT' (hle _ hZ) (hloc E hE) ≪≫
    F.mapIso (localizeLocalPartIso K' g h b hT hZ hE).symm⟩

end IntegralARC.WindowLift
end
