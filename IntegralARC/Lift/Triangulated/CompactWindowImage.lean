module

public import StacksFrontier.CategoryTheory.Triangulated.CompactLift
public import StacksFrontier.CategoryTheory.Triangulated.LocallySmallRoof
public import StacksFrontier.CategoryTheory.Triangulated.LocallySmallTransport
public import TauCeti.CategoryTheory.Triangulated.Dense

/-! # Compact images under localization of a finite window -/

@[expose] public noncomputable section
namespace IntegralARC.WindowLift
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty ZeroObject
universe w v u u'
variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T] [LocallySmall.{w} T] [HasCoproducts.{w} T]
  {C : Type u'} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [LocallySmall.{w} C] [HasCoproducts.{w} C]
  {L : T ⥤ C} {G : C ⥤ T} [L.CommShift ℤ] [L.IsTriangulated]

/-- Objects admitting an actual compact lift. -/
def compactImage (L : T ⥤ C) : ObjectProperty C := fun Y ↦
  ∃ X : T, IsCompactObject.{w} X ∧ Nonempty (L.obj X ≅ Y)

instance : (compactImage.{w} L).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨X,hX,⟨t⟩⟩ ↦ ⟨X,hX,⟨t ≪≫ e⟩⟩⟩

/-- These are the kernel tests in the compact roof theorem: the tests are compact,
localization kills them, and vanishing against all their shifts detects local objects. -/
structure KernelTests (adj : L ⊣ G) {ι : Type w} (K : ι → T) : Prop where
  compact : ∀ i, IsCompactObject.{w} (K i)
  killed : ∀ i, IsZero (L.obj (K i))
  detects : ∀ E : T, (∀ i (n : ℤ) (g : (K i)⟦n⟧ ⟶ E), g = 0) → IsIso (adj.unit.app E)

variable {adj : L ⊣ G} [IsIso adj.counit] {ι : Type w} {K : ι → T}
  (H : KernelTests adj K)
include H

theorem compactImage_triangulated : (compactImage.{w} L).IsTriangulated := by
  let A := compactImage.{w} L
  have : A.ContainsZero := ⟨⟨L.obj 0, L.map_isZero (isZero_zero T), 0,
    isCompactObject_zero' (T := T), ⟨Iso.refl _⟩⟩⟩
  have : A.IsStableUnderShift ℤ := ⟨fun n ↦ ⟨fun _ ⟨X,h,⟨e⟩⟩ ↦
    ⟨X⟦n⟧,isCompactObject_shift h n,⟨(L.commShiftIso n).app X ≪≫ (shiftFunctor C n).mapIso e⟩⟩⟩⟩
  have : A.IsTriangulatedClosed₃ := by
    apply IsTriangulatedClosed₃.mk'
    rintro D hD ⟨X,hX,⟨e⟩⟩ ⟨Y,hY,⟨f⟩⟩
    obtain ⟨Z,s,g,hZ,hs,hg⟩ := exists_roof_of_locallySmall.{w} adj K H.compact H.killed H.detects
      hX (e.hom ≫ D.mor₁ ≫ f.inv)
    obtain ⟨W,i,p,hw⟩ := distinguished_cocone_triangle g
    let a : Arrow.mk (L.map g) ≅ Arrow.mk D.mor₁ :=
      Arrow.isoMk (asIso (L.map s) ≪≫ e) f (by simp [hg])
    obtain ⟨t,-⟩ := exists_iso_of_arrow_iso _ _ (L.map_distinguished _ hw) hD a
    exact ⟨W,isCompactObject_obj₃ _ hw hZ hY,⟨Triangle.π₃.mapIso t⟩⟩
  have : A.IsTriangulatedClosed₂ := .of_isTriangulatedClosed₃
  exact ⟨⟩

theorem compact_retract_image [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G]
    {κ : Type w} [Nonempty κ] (gen : κ → T) (hc : ∀ j, IsCompactObject.{w} (gen j))
    (hg : (ofObj gen).IsWeakTriangulatedGenerator) {Y : C} (hY : IsCompactObject.{w} Y) :
    (compactImage.{w} L).retractClosure Y := by
  obtain ⟨X,hX,e⟩ := exists_isCompactObject_iso_biprod_shift_of_locallySmall.{w} adj K H.compact H.killed H.detects gen hc hg Y hY
  exact ⟨_,⟨X,hX,e⟩,⟨⟨biprod.inl,biprod.fst,biprod.inl_fst⟩⟩⟩

end IntegralARC.WindowLift
end
