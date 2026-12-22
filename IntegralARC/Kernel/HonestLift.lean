module

public import IntegralARC.Lift.Triangulated.LocalTestsLift
public import IntegralARC.Lift.Triangulated.CompactKernelRecognition
public import IntegralARC.Kernel.VertexFiltration

/-! # Honest compact lifts through a vertex filtration

Fix compact tests `K` in a triangulated category `D`. The objects `Y` whose localization is the
localization of a compact object are closed under extensions (`localCompactImage_ext₂`), by the
compact roof theorem. For a DG module filtered by a directed family of idempotents, it follows that
the localization of the module is the localization of a compact object as soon as this holds for
each vertex corner (`localCompactImage_of_vertexCorners`). -/

@[expose] public noncomputable section

namespace IntegralARC.WindowLift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ObjectProperty
universe w v u

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] [LocallySmall.{w} D]
  [HasCoproducts.{w} D] {ι : Type w} (K : ι → D) [hK : ∀ i, IsCompactObject.{w} (K i)]

/-- The objects whose localization is the localization of a compact object. -/
def localCompactImage : ObjectProperty D := fun Y ↦
  ∃ X : D, IsCompactObject.{w} X ∧ Nonempty ((localize K).obj X ≅ (localize K).obj Y)

variable {K}

theorem localCompactImage_of_iso {Y Y' : D} (e : Y ≅ Y') (h : localCompactImage K Y) :
    localCompactImage K Y' :=
  let ⟨X, hX, ⟨f⟩⟩ := h
  ⟨X, hX, ⟨f ≪≫ (localize K).mapIso e⟩⟩

theorem localCompactImage_of_compact {Y : D} (hY : IsCompactObject.{w} Y) :
    localCompactImage K Y :=
  ⟨Y, hY, ⟨Iso.refl _⟩⟩

theorem localCompactImage_of_isZero {Y : D} (hY : IsZero Y) : localCompactImage K Y :=
  localCompactImage_of_compact (isCompactObject_of_iso hY.isoZero isCompactObject_zero')

/-- **Local compact images are closed under extensions.** -/
theorem localCompactImage_ext₂ (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : localCompactImage K T.obj₁) (h₃ : localCompactImage K T.obj₃) :
    localCompactImage K T.obj₂ := by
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
  rw [hc] at h₁ h₃ ⊢
  exact (compactImage.{w} F).ext_of_isTriangulatedClosed₂ (F.mapTriangle.obj T)
    (F.map_distinguished _ hT) h₁ h₃

end IntegralARC.WindowLift

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}

/-- **Honest compact lift through the vertex filtration.** If the localization of every vertex
corner of `M` is the localization of a compact object, so is the localization of `M`. -/
theorem localCompactImage_of_vertexCorners {n : ℕ} (E : DirectedIdems A n)
    {ι : Type} (K : ι → derivedCategory' A) [∀ i, IsCompactObject.{0} (K i)]
    (M : DifferentialGradedModule.{0, 0, 0} A)
    (h : ∀ k : Fin n, WindowLift.localCompactImage K (UpperIdem.dQ ((E.vertexIdem k).corner M))) :
    WindowLift.localCompactImage K (UpperIdem.dQ M) := by
  have key : ∀ m k : ℕ, k + m = n →
      WindowLift.localCompactImage K (UpperIdem.dQ ((E.upperIdem k).corner M)) := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [add_zero] at hk
      subst hk
      refine WindowLift.localCompactImage_of_isZero ?_
      exact ((toHomotopyCategory A) ⋙ (quasiIsomorphisms' A).Q).map_isZero
        ((E.upperIdem _).isZero_of_eq_zero M E.upperIdem_n_f)
    | succ m ih =>
      intro k hk
      let kf : Fin n := ⟨k, by omega⟩
      have hq := ih (k + 1) (by omega)
      have := WindowLift.localCompactImage_ext₂ ((E.pair kf).triangle M)
        ((E.pair kf).triangle_distinguished M) hq
        (WindowLift.localCompactImage_of_iso ((E.pair kf).triangleObj₃Iso M).symm (h kf))
      exact this
  have h0 := key n 0 (zero_add n)
  exact WindowLift.localCompactImage_of_iso
    (((toHomotopyCategory A) ⋙ (quasiIsomorphisms' A).Q).mapIso
      ((E.upperIdem 0).isoOfEqOne M E.upperIdem_zero_f)) h0

end IntegralARC.Kernel
