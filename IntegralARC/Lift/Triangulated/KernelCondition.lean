module

public import IntegralARC.Lift.Triangulated.JointLocalCompact
public import IntegralARC.Lift.Triangulated.CompactKernelRecognition

/-! # The kernel condition of the joint localization from triangles

`isCompactObject_localize_of_sides` needs: a `K₃`-local object killed by the `K₂`-localization
is `K₁`-local. This follows once each `K₂`-test is an extension of a `K₁`-local object by an
object of the localizing subcategory of `K₃`. Indeed the objects whose `K₃`-localization is
`K₁`-local form a localizing subcategory, which then contains the `K₂`-tests, hence every object
killed by the `K₂`-localization. -/

@[expose] public noncomputable section
namespace IntegralARC.WindowLift
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ObjectProperty
universe w v u

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [LocallySmall.{w} D] [HasCoproducts.{w} D]

/-- An object killed by the localization lies in the localizing subcategory of the tests. -/
theorem localizingClosure_of_localize_isZero {ι : Type w} (K : ι → D)
    [hK : ∀ i, IsCompactObject.{w} (K i)] {N : D} (h : IsZero ((localize K).obj N)) :
    (ofObj K).localizingClosure.{w} N :=
  (kernel_iff_localizingClosure K (Adjunction.ofIsRightAdjoint (localObjects K).ι)
    (fun i ↦ hK i) ((essImage_ι _).trans (isoClosure_eq_self _)) N).mp h

variable {ι₁ ι₂ ι₃ : Type w} (K₁ : ι₁ → D) (K₂ : ι₂ → D) (K₃ : ι₃ → D)
  [∀ i, IsCompactObject.{w} (K₁ i)] [∀ i, IsCompactObject.{w} (K₂ i)]
  [∀ i, IsCompactObject.{w} (K₃ i)]

omit [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] [LocallySmall.{w} D] [HasCoproducts.{w} D] in
/-- A weak generator in the form used below. -/
theorem isZero_of_weakGenerator {G : D} (hG : (singleton G).IsWeakTriangulatedGenerator)
    (M : D) (h : ∀ (n : ℤ) (f : G⟦n⟧ ⟶ M), f = 0) : IsZero M := by
  refine hG M fun Y f hY ↦ ?_
  obtain ⟨Z, n, e, hZ⟩ := hY
  rw [singleton_iff] at hZ
  subst hZ
  rw [← cancel_epi e.inv, comp_zero]
  exact h n _

/-- **The kernel condition from triangles.** -/
theorem hker_of_triangles (h₁ : ∀ Y, localObjects K₁ Y → localObjects K₃ Y)
    (htri : ∀ j, ∃ T : Triangle D, T ∈ distTriang D ∧ (ofObj K₃).localizingClosure.{w} T.obj₁ ∧
      localObjects K₁ T.obj₃ ∧ Nonempty (T.obj₂ ≅ K₂ j)) :
    ∀ N, localObjects K₃ N → IsZero ((localize K₂).obj N) → localObjects K₁ N := by
  intro N hN hz
  obtain ⟨F₃, adj₃, _, _⟩ := (localObjects K₃).exists_isTriangulated_leftAdjoint_ι
  let u₃ : F₃ ≅ localize K₃ := Adjunction.leftAdjointUniq adj₃ (Adjunction.ofIsRightAdjoint _)
  let G : D ⥤ D := F₃ ⋙ (localObjects K₃).ι
  have : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) G := fun J ↦
    have : PreservesColimitsOfShape (Discrete J) F₃ := adj₃.leftAdjoint_preservesColimits.preservesColimitsOfShape
    have : PreservesColimitsOfShape (Discrete J) (localObjects K₃).ι :=
      preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape _
    inferInstance
  let 𝒜 := (localObjects K₁).inverseImage G
  have hle : (ofObj K₂).localizingClosure.{w} ≤ 𝒜 := by
    refine localizingClosure_le ?_
    rintro _ ⟨j⟩
    obtain ⟨T, hT, h₁T, h₃T, ⟨e⟩⟩ := htri j
    have hz₁ : IsZero (F₃.obj T.obj₁) := (u₃.app _).isZero_iff.mpr (localize_isZero K₃ h₁T)
    have hT' := G.map_distinguished T hT
    have : IsIso (G.map T.mor₂) :=
      (Triangle.isZero₁_iff_isIso₂ _ hT').mp ((localObjects K₃).ι.map_isZero hz₁)
    have : IsIso (adj₃.unit.app T.obj₃) :=
      adj₃.isIso_unit_app_of_iso (X := ⟨T.obj₃, h₁ _ h₃T⟩) (Iso.refl _)
    have e' : G.obj (K₂ j) ≅ T.obj₃ :=
      G.mapIso e.symm ≪≫ asIso (G.map T.mor₂) ≪≫ (asIso (adj₃.unit.app T.obj₃)).symm
    exact (localObjects K₁).prop_of_iso e'.symm h₃T
  have hN' := hle _ (localizingClosure_of_localize_isZero K₂ hz)
  have : IsIso (adj₃.unit.app N) := adj₃.isIso_unit_app_of_iso (X := ⟨N, hN⟩) (Iso.refl _)
  exact (localObjects K₁).prop_of_iso (asIso (adj₃.unit.app N)).symm hN'

omit [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] [LocallySmall.{w} D] [HasCoproducts.{w} D] in
/-- **Locality through an adjunction.** If a functor with a right adjoint sends a weak
generator into the tests, then the local objects of the tests see no image under the functor. -/
theorem homZero_of_adjoint {D' : Type*} [Category D'] [Preadditive D'] [HasShift D' ℤ]
    (G : D') (hG : ∀ M : D', (∀ (n : ℤ) (f : G⟦n⟧ ⟶ M), f = 0) → IsZero M)
    (Φ : D' ⥤ D) [Φ.CommShift ℤ] [Φ.Additive] {Ψ : D ⥤ D'} (adj : Φ ⊣ Ψ) {N : D}
    (h : ∀ (n : ℤ) (f : (Φ.obj G)⟦n⟧ ⟶ N), f = 0) (X : D') (n : ℤ)
    (f : (Φ.obj X)⟦n⟧ ⟶ N) : f = 0 := by
  have hz : IsZero (Ψ.obj N) := by
    refine hG _ fun m g ↦ ?_
    apply (adj.homEquiv _ _).symm.injective
    rw [show (adj.homEquiv _ _).symm (0 : G⟦m⟧ ⟶ Ψ.obj N) = 0 by
      rw [Adjunction.homEquiv_counit, Functor.map_zero, Limits.zero_comp]]
    have := h m (((Φ.commShiftIso m).app G).inv ≫ (adj.homEquiv _ _).symm g)
    rw [← cancel_epi ((Φ.commShiftIso m).app G).inv, this, comp_zero]
  have : (((Φ.commShiftIso n).app X).hom ≫ f) = 0 :=
    (adj.homEquiv _ _).injective (hz.eq_of_tgt _ _)
  rwa [← cancel_epi ((Φ.commShiftIso n).app X).hom, comp_zero]

/-- **Inclusion of local objects through adjunctions.** Suppose each test `K j` is the image of
a weak generator under a functor `Φ j` with a right adjoint, and each test `K' i` is the image of
some object under one of these functors. Then `K`-local objects are `K'`-local. -/
theorem localObjects_le_of_adjoint {ι ι' : Type w} (K : ι → D) (K' : ι' → D)
    [∀ i, IsCompactObject.{w} (K i)] [∀ i, IsCompactObject.{w} (K' i)]
    {D' : Type*} [Category D'] [Preadditive D'] [HasShift D' ℤ]
    (G : D') (hG : ∀ M : D', (∀ (n : ℤ) (f : G⟦n⟧ ⟶ M), f = 0) → IsZero M)
    (Φ : ι → D' ⥤ D) [∀ j, (Φ j).CommShift ℤ] [∀ j, (Φ j).Additive] (Ψ : ι → D ⥤ D') (adj : ∀ j, Φ j ⊣ Ψ j)
    (e : ∀ j, K j ≅ (Φ j).obj G) (p : ι' → ι) (X : ι' → D')
    (e' : ∀ i, K' i ≅ (Φ (p i)).obj (X i)) (Y : D) (hY : localObjects K Y) :
    localObjects K' Y := by
  rw [localObjects_iff] at hY ⊢
  intro i n f
  have h := homZero_of_adjoint G hG (Φ (p i)) (adj (p i))
    (fun m g ↦ by
      have := hY (p i) m ((shiftFunctor D m).map (e (p i)).hom ≫ g)
      rwa [← cancel_epi ((shiftFunctor D m).map (e (p i)).inv), comp_zero, ← Category.assoc,
        ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp] at this)
    (X i) n ((shiftFunctor D n).map (e' i).inv ≫ f)
  rwa [← cancel_epi ((shiftFunctor D n).map (e' i).hom), comp_zero, ← Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp] at h

omit [IsTriangulated D] [LocallySmall.{w} D] [HasCoproducts.{w} D] in
/-- A triangulated functor preserving coproducts maps the localizing closure of `P` into the
localizing closure of anything containing the image of `P`. -/
theorem localizingClosure_le_inverseImage {D' : Type*} [Category D'] [Preadditive D']
    [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive]
    [Pretriangulated D'] (F : D' ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
    (P : ObjectProperty D') (Q : ObjectProperty D)
    (h : ∀ X, P X → Q.localizingClosure.{w} (F.obj X)) :
    P.localizingClosure.{w} ≤ (Q.localizingClosure.{w}).inverseImage F :=
  localizingClosure_le h

/-- A compact weak generator generates everything as a localizing subcategory. -/
theorem localizingClosure_of_weakGenerator {G : D} [IsCompactObject.{w} G]
    (hG : (singleton G).IsWeakTriangulatedGenerator) (X : D) :
    (ofObj (fun _ : PUnit.{w + 1} ↦ G)).localizingClosure.{w} X := by
  refine localizingClosure_of_localize_isZero (fun _ : PUnit.{w + 1} ↦ G) ?_
  let Y := (localize (fun _ : PUnit.{w + 1} ↦ G)).obj X
  have hY : IsZero Y.obj := isZero_of_weakGenerator hG _ fun n f ↦
    ((localObjects_iff _ _).mp Y.property) PUnit.unit n f
  rw [IsZero.iff_id_eq_zero]
  exact (localObjects (fun _ : PUnit.{w + 1} ↦ G)).ι.map_injective (hY.eq_of_src _ _)

end IntegralARC.WindowLift
end
