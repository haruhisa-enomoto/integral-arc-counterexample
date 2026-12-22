module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Shift.Adjunction

/-! # The cone of the unit has no maps to the image of the right adjoint

Let `L ⊣ U` with invertible counit, `U` compatible with shifts, and the source pretriangulated.
For every object `V`, the third object `Z` of a distinguished triangle on the unit
`V → U L V` has no nonzero maps to `(U N)⟦j⟧` (`hom_cone_unit_eq_zero`). This is the first step
of the unit argument: together with ordinary density and the top-cohomology lemma it shows that
`Z` is acyclic.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory Limits Pretriangulated

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- In a distinguished triangle `X → Y → Z → X⟦1⟧`, a map `Z → W` vanishes if precomposition
with `X → Y` is injective on maps to `W` and precomposition with its shift is surjective. -/
theorem hom_obj₃_eq_zero (T : Triangle C) (hT : T ∈ distTriang C) {W : C}
    (hinj : ∀ a : T.obj₂ ⟶ W, T.mor₁ ≫ a = 0 → a = 0)
    (hsurj : ∀ b : T.obj₁⟦(1 : ℤ)⟧ ⟶ W, ∃ c : T.obj₂⟦(1 : ℤ)⟧ ⟶ W, T.mor₁⟦(1 : ℤ)⟧' ≫ c = b)
    (h : T.obj₃ ⟶ W) : h = 0 := by
  have h2 : T.mor₂ ≫ h = 0 := hinj _ (by
    rw [← Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, zero_comp])
  obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₃ T hT h h2
  obtain ⟨c, rfl⟩ := hsurj g
  rw [← Category.assoc, comp_distTriang_mor_zero₃₁ _ hT, zero_comp]

omit [Preadditive C] [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
theorem comp_iso_bijective {X Y Z : C} (e : Y ≅ Z) :
    Function.Bijective fun b : X ⟶ Y ↦ b ≫ e.hom :=
  Function.bijective_iff_has_inverse.mpr ⟨fun c ↦ c ≫ e.inv, fun b ↦ by simp, fun c ↦ by simp⟩

omit [Preadditive C] [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
theorem iso_comp_bijective {X Y Z : C} (e : X ≅ Y) :
    Function.Bijective fun b : Y ⟶ Z ↦ e.hom ≫ b :=
  Function.bijective_iff_has_inverse.mpr ⟨fun c ↦ e.inv ≫ c, fun b ↦ by simp, fun c ↦ by simp⟩

variable {D : Type*} [Category D] [HasShift D ℤ] {L : C ⥤ D} {U : D ⥤ C} (adj : L ⊣ U)

omit [Preadditive C] [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasShift D ℤ] in
/-- With invertible counit, precomposition with the unit is bijective on maps into `U N`. -/
theorem unit_comp_bijective [IsIso adj.counit] (V : C) (N : D) :
    Function.Bijective fun a : U.obj (L.obj V) ⟶ U.obj N ↦ adj.unit.app V ≫ a := by
  have hU := adj.fullyFaithfulROfIsIsoCounit
  have e : (fun a : U.obj (L.obj V) ⟶ U.obj N ↦ adj.unit.app V ≫ a) =
      (adj.homEquiv V N) ∘ hU.homEquiv.symm := by
    funext a
    simp only [Function.comp_apply, Adjunction.homEquiv_unit,
      Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage]
  rw [e]
  exact (adj.homEquiv V N).bijective.comp hU.homEquiv.symm.bijective

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- The same after shifting the target. -/
theorem unit_comp_bijective_shift [IsIso adj.counit] [U.CommShift ℤ] (V : C) (N : D) (j : ℤ) :
    Function.Bijective fun a : U.obj (L.obj V) ⟶ (U.obj N)⟦j⟧ ↦ adj.unit.app V ≫ a := by
  let e := (U.commShiftIso j).app N
  have h := unit_comp_bijective adj V (N⟦j⟧)
  have hf : (fun a : U.obj (L.obj V) ⟶ (U.obj N)⟦j⟧ ↦ adj.unit.app V ≫ a) =
      (fun b ↦ b ≫ e.hom) ∘ (fun a : U.obj (L.obj V) ⟶ U.obj (N⟦j⟧) ↦ adj.unit.app V ≫ a) ∘
        (fun a ↦ a ≫ e.inv) := by
    funext a
    simp
  rw [hf]
  exact (comp_iso_bijective e).comp (h.comp (comp_iso_bijective e.symm))

/-- **The cone of the unit has no maps to shifts of the image of the right adjoint.** -/
theorem hom_cone_unit_eq_zero [IsIso adj.counit] [U.CommShift ℤ] (T : Triangle C)
    (hT : T ∈ distTriang C) (V : C) (eV : T.obj₁ ≅ V) (eY : T.obj₂ ≅ U.obj (L.obj V))
    (hmor : T.mor₁ ≫ eY.hom = eV.hom ≫ adj.unit.app V) (N : D) (j : ℤ)
    (h : T.obj₃ ⟶ (U.obj N)⟦j⟧) : h = 0 := by
  have hb (W : C) (hW : Function.Bijective fun a : U.obj (L.obj V) ⟶ W ↦ adj.unit.app V ≫ a) :
      Function.Bijective fun a : T.obj₂ ⟶ W ↦ T.mor₁ ≫ a := by
    have hf : (fun a : T.obj₂ ⟶ W ↦ T.mor₁ ≫ a) =
        (fun b ↦ eV.hom ≫ b) ∘ (fun a : U.obj (L.obj V) ⟶ W ↦ adj.unit.app V ≫ a) ∘
          (fun a ↦ eY.inv ≫ a) := by
      funext a
      simp only [Function.comp_apply, ← Category.assoc, ← hmor]
      simp
    rw [hf]
    exact (iso_comp_bijective eV).comp (hW.comp (iso_comp_bijective eY.symm))
  refine hom_obj₃_eq_zero T hT (fun a ha ↦ ?_) (fun b ↦ ?_) h
  · exact (hb _ (unit_comp_bijective_shift adj V N j)).1 (show T.mor₁ ≫ a = T.mor₁ ≫ 0 by rw [ha, Limits.comp_zero])
  · let ι : ((U.obj N)⟦j - 1⟧)⟦(1 : ℤ)⟧ ≅ (U.obj N)⟦j⟧ :=
      (shiftFunctorAdd' C (j - 1) 1 j (by omega)).symm.app _
    obtain ⟨b₀, hb₀⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (b ≫ ι.inv)
    obtain ⟨c₀, hc₀⟩ := (hb _ (unit_comp_bijective_shift adj V N (j - 1))).2 b₀
    refine ⟨(shiftFunctor C (1 : ℤ)).map c₀ ≫ ι.hom, ?_⟩
    rw [← Category.assoc, ← Functor.map_comp]
    have hc₀' : T.mor₁ ≫ c₀ = b₀ := hc₀
    rw [hc₀', hb₀, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end IntegralARC.Kernel
