module

public import IntegralARC.Lift.Triangulated.CompactWindowImage

/-! # Lifting the diagonal by comparing its two projective presentations -/

@[expose] public noncomputable section
namespace IntegralARC.WindowLift
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TauCeti.StableClasses
universe w v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [LocallySmall.{w} C] [HasCoproducts.{w} C]
  (A : ObjectProperty C) [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
  (hr : ∀ (X : C), IsCompactObject.{w} X → A.retractClosure X)

include hr

omit [IsTriangulated C] in
theorem stable_shift_neg_two (X : C) (hX : IsCompactObject.{w} X) :
    mk A (X⟦(-2 : ℤ)⟧) = mk A X := by
  have h₂ := mk_add_mk_shift_one (hr _ (isCompactObject_shift hX (-2)))
  have h₁ := mk_add_mk_shift_one (hr _ (isCompactObject_shift hX (-1)))
  let e₂ := ((shiftFunctorAdd' C (-2) 1 (-1 : ℤ) (by decide)).app X).symm
  let e₁ := ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by decide)).app X)
  have he₂ : mk A ((X⟦(-2 : ℤ)⟧)⟦(1 : ℤ)⟧) = mk A (X⟦(-1 : ℤ)⟧) := mk_congr e₂
  have he₁ : mk A ((X⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧) = mk A X := mk_congr e₁
  rw [he₂] at h₂
  rw [he₁] at h₁
  exact left_neg_eq_right_neg h₂ h₁

omit [IsTriangulated C] in
/-- If the two-link correction lifts, the diagonal does too. The presentations
may have unrelated attaching maps. Their sources differ by the even shift of
one summand and their targets agree. -/
theorem diagonal_of_correction {X : C} (hX : IsCompactObject.{w} X)
    (T S : Triangle C) (ht : T ∈ distTriang C) (hs : S ∈ distTriang C)
    (et : T.obj₁ ≅ X ⊞ X⟦(-2 : ℤ)⟧) (es : S.obj₁ ≅ X ⊞ X)
    (e : T.obj₂ ≅ S.obj₂) (hc : IsCompactObject.{w} S.obj₂) (lifted : A S.obj₃) :
    A T.obj₃ := by
  have hsrc : mk A T.obj₁ = mk A S.obj₁ := by
    rw [mk_congr et, mk_congr es, mk_biprod, mk_biprod, stable_shift_neg_two A hr X hX]
  have hshift : mk A (T.obj₁⟦(1 : ℤ)⟧) = mk A (S.obj₁⟦(1 : ℤ)⟧) :=
    by simpa only [shift_mk] using congrArg (shift (1 : ℤ)) hsrc
  have cone (U : Triangle C) (h : U ∈ distTriang C)
      (h₁ : IsCompactObject.{w} U.obj₁) (h₂ : IsCompactObject.{w} U.obj₂) :
      mk A U.obj₃ = mk A U.obj₂ + mk A (U.obj₁⟦(1 : ℤ)⟧) :=
    mk_distTriang (rot_of_distTriang U h) (hr _ h₂) (hr _ (isCompactObject_shift h₁ 1))
  have hT := cone T ht (isCompactObject_of_iso et (isCompactObject_biprod hX (isCompactObject_shift hX (-2))))
    (isCompactObject_of_iso e hc)
  have hS := cone S hs (isCompactObject_of_iso es (isCompactObject_biprod hX hX)) hc
  apply mk_eq_zero_iff.mp
  rw [hT,mk_congr e,hshift,← hS]
  exact mk_eq_zero_of_prop lifted

omit hr in
/-- Compact roofs and the two independently lifted correction summands
produce an actual compact preimage of the diagonal. -/
theorem exists_compact_diagonal
    {D : Type*} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] [LocallySmall.{w} D] [HasCoproducts.{w} D]
    {L : D ⥤ C} {G : C ⥤ D} (adj : L ⊣ G) [IsIso adj.counit] [L.CommShift ℤ] [L.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G]
    {ι : Type w} {K : ι → D} (H : KernelTests adj K)
    {κ : Type w} [Nonempty κ] (gen : κ → D) (hc : ∀ j, IsCompactObject.{w} (gen j))
    (hg : (ObjectProperty.ofObj gen).IsWeakTriangulatedGenerator)
    {X : C} (hX : IsCompactObject.{w} X) (T S : Triangle C)
    (ht : T ∈ distTriang C) (hs : S ∈ distTriang C)
    (et : T.obj₁ ≅ X ⊞ X⟦(-2 : ℤ)⟧) (es : S.obj₁ ≅ X ⊞ X)
    (e : T.obj₂ ≅ S.obj₂) (hy : IsCompactObject.{w} S.obj₂)
    {U V : D} (hu : IsCompactObject.{w} U) (hv : IsCompactObject.{w} V)
    (corr : L.obj U ⊞ L.obj V ≅ S.obj₃) :
    ∃ W : D, IsCompactObject.{w} W ∧ Nonempty (L.obj W ≅ T.obj₃) := by
  let A := compactImage.{w} L
  have : A.IsTriangulated := compactImage_triangulated H
  have liftable (Y : C) (h : IsCompactObject.{w} Y) : A.retractClosure Y :=
    compact_retract_image H gen hc hg h
  have := adj.leftAdjoint_preservesColimits
  have : PreservesBinaryBiproduct U V L := preservesBinaryBiproduct_of_preservesBinaryCoproduct L
  exact diagonal_of_correction A liftable hX T S ht hs et es e hy
    ⟨U ⊞ V,isCompactObject_biprod hu hv,⟨L.mapBiprod U V ≪≫ corr⟩⟩

end IntegralARC.WindowLift
end
