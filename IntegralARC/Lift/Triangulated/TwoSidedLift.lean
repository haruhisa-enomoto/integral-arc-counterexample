module

public import IntegralARC.Lift.Triangulated.JointLocalCompact
public import IntegralARC.Lift.Triangulated.LocalizeIsoConsequences

/-! # A compact lift with both one-sided localizations prescribed

Let `K₁`, `K₂` be two families of compact tests and `K₃` a family whose local objects contain
the local objects of both. In the application `K₁` and `K₂` are the bimodule tests of the two
one-sided localizations and `K₃` their exterior products. The diagonal lift in the
`K₃`-localization gives a compact object whose `K₃`-localization is prescribed. Since each
one-sided localization factors through the `K₃`-localization, both one-sided localizations of
the lift are then the prescribed ones. -/

@[expose] public noncomputable section
namespace IntegralARC.WindowLift
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ObjectProperty
universe w v u

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] [LocallySmall.{w} D] [HasCoproducts.{w} D]

/-- A localization with more local objects determines one with fewer. -/
def localizeIsoOfLe {ι₁ ι₃ : Type w} {K₁ : ι₁ → D} {K₃ : ι₃ → D} [∀ i, IsCompactObject.{w} (K₁ i)]
    [∀ i, IsCompactObject.{w} (K₃ i)] (h : ∀ Y, localObjects K₁ Y → localObjects K₃ Y) {N₁ N₂ : D}
    (e : (localize K₃).obj N₁ ≅ (localize K₃).obj N₂) : (localize K₁).obj N₁ ≅ (localize K₁).obj N₂ :=
  isoOfLocalizeIso (Adjunction.ofIsRightAdjoint (localObjects K₁).ι) (fun W ↦ h _ W.property) e

/-- **The two-sided diagonal lift.** -/
theorem exists_compact_two_sided {ι₁ ι₂ ι₃ : Type w} (K₁ : ι₁ → D) (K₂ : ι₂ → D) (K₃ : ι₃ → D)
    [∀ i, IsCompactObject.{w} (K₁ i)] [∀ i, IsCompactObject.{w} (K₂ i)]
    [∀ i, IsCompactObject.{w} (K₃ i)]
    (h₁ : ∀ Y, localObjects K₁ Y → localObjects K₃ Y)
    (h₂ : ∀ Y, localObjects K₂ Y → localObjects K₃ Y)
    (hker : ∀ N, localObjects K₃ N → IsZero ((localize K₂).obj N) → localObjects K₁ N)
    {κ : Type w} [Nonempty κ] (gen : κ → D) (hc : ∀ j, IsCompactObject.{w} (gen j))
    (hg : (ofObj gen).IsWeakTriangulatedGenerator)
    (T S : Triangle D) (ht : T ∈ distTriang D) (hs : S ∈ distTriang D) {X : D}
    (hX₁ : IsCompactObject.{w} ((localize K₁).obj X)) (hX₂ : IsCompactObject.{w} ((localize K₂).obj X))
    (et : T.obj₁ ≅ X ⊞ X⟦(-2 : ℤ)⟧) (es : S.obj₁ ≅ X ⊞ X) (e : T.obj₂ ≅ S.obj₂)
    (hy₁ : IsCompactObject.{w} ((localize K₁).obj S.obj₂))
    (hy₂ : IsCompactObject.{w} ((localize K₂).obj S.obj₂))
    {U V : D} (hu : IsCompactObject.{w} U) (hv : IsCompactObject.{w} V)
    (corr : (localize K₃).obj U ⊞ (localize K₃).obj V ≅ (localize K₃).obj S.obj₃) :
    ∃ W : D, IsCompactObject.{w} W ∧ Nonempty ((localize K₁).obj W ≅ (localize K₁).obj T.obj₃) ∧
      Nonempty ((localize K₂).obj W ≅ (localize K₂).obj T.obj₃) := by
  have hX := isCompactObject_localize_of_sides K₁ K₂ K₃ h₁ h₂ hker X hX₁ hX₂
  have hy := isCompactObject_localize_of_sides K₁ K₂ K₃ h₁ h₂ hker S.obj₂ hy₁ hy₂
  obtain ⟨W, hW, ⟨w⟩⟩ := exists_compact_local_diagonal K₃ gen hc hg T S ht hs hX et es e hy hu hv corr
  exact ⟨W, hW, ⟨localizeIsoOfLe h₁ w⟩, ⟨localizeIsoOfLe h₂ w⟩⟩

end IntegralARC.WindowLift
end
