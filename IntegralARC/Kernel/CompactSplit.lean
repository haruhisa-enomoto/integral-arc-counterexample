module

public import IntegralARC.Kernel.HonestLift
public import IntegralARC.Kernel.StabData

/-! # Adding and cancelling a known compact lift -/

@[expose] public noncomputable section

namespace IntegralARC.WindowLift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ObjectProperty
universe w v u

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] [LocallySmall.{w} D]
  [HasCoproducts.{w} D] {ι : Type w} (K : ι → D) [hK : ∀ i, IsCompactObject.{w} (K i)]

theorem localCompactImage_ext₁ (T : Triangle D) (hT : T ∈ distTriang D)
    (h₂ : localCompactImage K T.obj₂) (h₃ : localCompactImage K T.obj₃) :
    localCompactImage K T.obj₁ := by
  have : HasCoproducts.{w} (localObjects K).FullSubcategory := ⟨fun (J : Type w) ↦
    hasColimitsOfShape_of_closedUnderColimits (P := localObjects K) (J := Discrete J)⟩
  obtain ⟨F, adj, _, _⟩ := (localObjects K).exists_isTriangulated_leftAdjoint_ι
  let u : F ≅ localize K := Adjunction.leftAdjointUniq adj (Adjunction.ofIsRightAdjoint _)
  have hT' : KernelTests adj K := by
    refine ⟨hK, localize_test_isZero K adj, fun E hE ↦ ?_⟩
    have hl : localObjects K E := (localObjects_iff K E).mpr hE
    exact adj.isIso_unit_app_of_iso (Iso.refl ((localObjects K).ι.obj ⟨E, hl⟩))
  have htri := compactImage_triangulated hT'
  have hc : ∀ Y, localCompactImage K Y ↔ compactImage.{w} F (F.obj Y) := fun Y ↦
    ⟨fun ⟨X, hX, ⟨e⟩⟩ ↦ ⟨X, hX, ⟨u.app X ≪≫ e ≪≫ (u.app Y).symm⟩⟩,
     fun ⟨X, hX, ⟨e⟩⟩ ↦ ⟨X, hX, ⟨(u.app X).symm ≪≫ e ≪≫ u.app Y⟩⟩⟩
  rw [hc] at h₂ h₃ ⊢
  exact (compactImage.{w} F).ext_of_isTriangulatedClosed₁ (F.mapTriangle.obj T)
    (F.map_distinguished _ hT) h₂ h₃

theorem localCompactImage_split {X Y Z : D}
    (i : X ⟶ Z) (j : Y ⟶ Z) (p : Z ⟶ X) (q : Z ⟶ Y)
    (hi : i ≫ p = 𝟙 _) (hj : j ≫ q = 𝟙 _)
    (hiq : i ≫ q = 0) (hjp : j ≫ p = 0) (hs : p ≫ i + q ≫ j = 𝟙 _)
    (hy : localCompactImage K Y) :
    localCompactImage K X ↔ localCompactImage K Z := by
  let e : X ⊞ Y ≅ Z :=
    { hom := biprod.desc i j
      inv := biprod.lift p q
      hom_inv_id := by ext <;> simp [hi, hj, hiq, hjp]
      inv_hom_id := by rw [biprod.lift_desc]; exact hs }
  have h := binaryBiproductTriangle_distinguished X Y
  exact ⟨fun hx ↦ localCompactImage_of_iso e (localCompactImage_ext₂ _ h hx hy),
    fun hz ↦ localCompactImage_ext₁ K _ h (localCompactImage_of_iso e.symm hz) hy⟩

end IntegralARC.WindowLift

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule WindowLift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0,0} k}
  {ι : Type} (T : ι → derivedCategory' A) [∀ i, IsCompactObject.{0} (T i)]

abbrev Lifts (X : DifferentialGradedModule.{0,0,0} A) :=
  localCompactImage T ((toDerivedCategory' A).obj X)

theorem lifts_split {X Y Z : DifferentialGradedModule.{0,0,0} A}
    (i : X ⟶ Z) (j : Y ⟶ Z) (p : Z ⟶ X) (q : Z ⟶ Y)
    (hi : i ≫ p = 𝟙 _) (hj : j ≫ q = 𝟙 _)
    (hiq : i ≫ q = 0) (hjp : j ≫ p = 0) (hs : p ≫ i + q ≫ j = 𝟙 _)
    (hy : Lifts T Y) :
    Lifts T X ↔ Lifts T Z := by
  let F := toDerivedCategory' A
  exact localCompactImage_split T (F.map i) (F.map j) (F.map p) (F.map q)
    (by rw [← F.map_comp, hi, F.map_id]) (by rw [← F.map_comp, hj, F.map_id])
    (by rw [← F.map_comp, hiq, F.map_zero]) (by rw [← F.map_comp, hjp, F.map_zero])
    (by rw [← F.map_comp, ← F.map_comp, ← F.map_add, hs, F.map_id]) hy

end IntegralARC.Kernel
