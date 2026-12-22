module

public import IntegralARC.Lift.Triangulated.EvenArrowLift
public import StacksFrontier.CategoryTheory.Triangulated.LocalizingReflector
public import StacksFrontier.CategoryTheory.Triangulated.LocalizingReflectorKernel
public import StacksFrontier.CategoryTheory.Triangulated.LocalObjects
public import Mathlib.CategoryTheory.Adjunction.Unique
public import StacksFrontier.CategoryTheory.Triangulated.LocallySmallTransport
public import StacksFrontier.CategoryTheory.Triangulated.AdmissibleSubcategories

/-! # Local objects at a family of compact tests

Let `K` be a family of compact objects of a triangulated category `D` with coproducts. The
objects right orthogonal to all shifts of the tests form a full triangulated subcategory `C`
closed under coproducts, with an exact left adjoint of the inclusion. This file checks the
hypotheses of `exists_compact_diagonal` for this localization, so that the diagonal lift can
be stated with objects and triangles of `D` alone. -/

@[expose] public noncomputable section
namespace IntegralARC.WindowLift
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ObjectProperty
universe w v u

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] [LocallySmall.{w} D] [HasCoproducts.{w} D]
  {ι : Type w} (K : ι → D) [hK : ∀ i, IsCompactObject.{w} (K i)]

/-- The objects with no maps from shifts of the tests. -/
abbrev localObjects : ObjectProperty D := (ofObj K).localizingClosure.{w}.rightOrthogonal

theorem localObjects_iff (Y : D) :
    localObjects K Y ↔ ∀ i (n : ℤ) (f : (K i)⟦n⟧ ⟶ Y), f = 0 := by
  refine (rightOrthogonal_localizingClosure_iff (ofObj K) Y).trans ?_
  exact ⟨fun h i n f ↦ h _ (ofObj_apply K i) n f, fun h X hX n f ↦ by obtain ⟨i⟩ := hX; exact h i n f⟩

theorem localizingClosure_leftOrthogonal_localObjects {X : D}
    (hX : (ofObj K).localizingClosure.{w} X) : (localObjects K).leftOrthogonal X :=
  fun _ f hY ↦ hY f hX

instance : (localObjects K).IsLeftAdmissible := by
  have htop : (localObjects K).leftOrthogonal.extensionProduct (localObjects K) = ⊤ := by
    rw [eq_top_iff]
    intro X _
    obtain ⟨E', E'', f, g, h, hT, hE', hE''⟩ :=
      exists_distTriang_localizingClosure_rightOrthogonal K hK X
    refine ⟨E', E'', f, g, h, hT, localizingClosure_leftOrthogonal_localObjects K hE', ?_⟩
    rw [localObjects_iff]
    intro i n φ
    exact hE'' φ ⟨K i, n, Iso.refl _, ofObj_apply K i⟩
  have : (localObjects K).ι.IsRightAdjoint :=
    ((isRightAdjoint_ι_iff_extensionProduct_leftOrthogonal_self_eq_top_and_isSaturated
      (localObjects K)).1).2 htop
  exact ⟨⟩

/-- A map from a compact object into a coproduct is a finite sum of its components. -/
theorem compact_hom_sigma_eq_zero {X : D} (hX : IsCompactObject.{w} X) {J : Type w} (E : J → D)
    (h : ∀ j (g : X ⟶ E j), g = 0) (f : X ⟶ ∐ E) : f = 0 := by
  classical
  obtain ⟨a, rfl⟩ := hX.bijective_toAddMonoid_rightComp_sigmaι E |>.2 f
  induction a using DirectSum.induction_on with
  | zero => simp
  | of j g => simp [h j g]
  | add x y hx hy => simp [map_add, hx, hy]

instance (J : Type w) : (localObjects K).IsClosedUnderColimitsOfShape (Discrete J) := by
  refine IsClosedUnderColimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  let E : J → D := fun j ↦ F.obj ⟨j⟩
  let e : colimit F ≅ ∐ E := HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F := F))
  refine (localObjects K).prop_of_iso e.symm ?_
  rw [localObjects_iff]
  intro i n f
  exact compact_hom_sigma_eq_zero (isCompactObject_shift (hK i) n) E
    (fun j g ↦ ((localObjects_iff K _).mp (hF ⟨j⟩)) i n g) f

/-- The localization at the tests, a left adjoint of the inclusion of local objects. -/
abbrev localize : D ⥤ (localObjects K).FullSubcategory := (localObjects K).ι.leftAdjoint

theorem localize_test_isZero {F : D ⥤ (localObjects K).FullSubcategory} (adj : F ⊣ (localObjects K).ι)
    (i : ι) : IsZero (F.obj (K i)) := by
  rw [IsZero.iff_id_eq_zero]
  apply (adj.homEquiv _ _).injective
  have h0 : adj.homEquiv _ _ (0 : F.obj (K i) ⟶ F.obj (K i)) = 0 := by
    rw [Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
  rw [h0]
  exact (F.obj (K i)).2 _ ((ofObj K).le_localizingClosure _ (ofObj_apply K i))

/-- **Diagonal lift for local objects.** If a triangle `X ⊕ X[-2] → Y → Z` and a triangle
`X ⊕ X → Y' → Z'` with `Y ≅ Y'` are given, the localizations of `X` and `Y'` are compact,
and the localization of `Z'` is the sum of localizations of two compact objects, then the
localization of `Z` is the localization of a compact object. -/
theorem exists_compact_local_diagonal
    {κ : Type w} [Nonempty κ] (gen : κ → D) (hc : ∀ j, IsCompactObject.{w} (gen j))
    (hg : (ofObj gen).IsWeakTriangulatedGenerator)
    (T S : Triangle D) (ht : T ∈ distTriang D) (hs : S ∈ distTriang D) {X : D}
    (hX : IsCompactObject.{w} ((localize K).obj X))
    (et : T.obj₁ ≅ X ⊞ X⟦(-2 : ℤ)⟧) (es : S.obj₁ ≅ X ⊞ X) (e : T.obj₂ ≅ S.obj₂)
    (hy : IsCompactObject.{w} ((localize K).obj S.obj₂))
    {U V : D} (hu : IsCompactObject.{w} U) (hv : IsCompactObject.{w} V)
    (corr : (localize K).obj U ⊞ (localize K).obj V ≅ (localize K).obj S.obj₃) :
    ∃ W : D, IsCompactObject.{w} W ∧ Nonempty ((localize K).obj W ≅ (localize K).obj T.obj₃) := by
  have : HasCoproducts.{w} (localObjects K).FullSubcategory := ⟨fun (J : Type w) ↦
    hasColimitsOfShape_of_closedUnderColimits (P := localObjects K) (J := Discrete J)⟩
  obtain ⟨F, adj, _, _⟩ := (localObjects K).exists_isTriangulated_leftAdjoint_ι
  let u : F ≅ localize K := Adjunction.leftAdjointUniq adj (Adjunction.ofIsRightAdjoint _)
  have hT : KernelTests adj K := by
    refine ⟨hK, localize_test_isZero K adj, fun E hE ↦ ?_⟩
    have hl : localObjects K E := (localObjects_iff K E).mpr hE
    exact adj.isIso_unit_app_of_iso (Iso.refl ((localObjects K).ι.obj ⟨E, hl⟩))
  have : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) (localObjects K).ι := fun J ↦ inferInstance
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  let fX := F.obj X
  have hfX : IsCompactObject.{w} fX := isCompactObject_of_iso (u.app X) hX
  let eT : (F.mapTriangle.obj T).obj₁ ≅ fX ⊞ fX⟦(-2 : ℤ)⟧ :=
    F.mapIso et ≪≫ F.mapBiprod _ _ ≪≫ biprod.mapIso (Iso.refl _) ((F.commShiftIso (-2 : ℤ)).app X)
  let eS : (F.mapTriangle.obj S).obj₁ ≅ fX ⊞ fX := F.mapIso es ≪≫ F.mapBiprod _ _
  obtain ⟨W, hW, ⟨w⟩⟩ := exists_compact_diagonal adj hT gen hc hg hfX
    (F.mapTriangle.obj T) (F.mapTriangle.obj S) (F.map_distinguished _ ht) (F.map_distinguished _ hs)
    eT eS (F.mapIso e) (isCompactObject_of_iso (u.app S.obj₂) hy) hu hv
    (biprod.mapIso (u.app U) (u.app V) ≪≫ corr ≪≫ (u.app S.obj₃).symm)
  exact ⟨W, hW, ⟨(u.app W).symm ≪≫ w ≪≫ u.app T.obj₃⟩⟩

end IntegralARC.WindowLift
end
