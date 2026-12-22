module

public import IntegralARC.Kernel.LocalizeUnit
public import IntegralARC.Kernel.LocalizeMatrix
public import IntegralARC.Kernel.HomologicalEpiRegular
public import IntegralARC.Kernel.HonestBimoduleLift

/-! # Compact tests for a composite of derived localizations

The second family of compact tests need not be expressed as matrices
in the original paths. Lift each test together with its shift and use
the sum of the two families of tests.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ObjectProperty
  DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule WindowLift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

section Orthogonality

variable {D E : Type*} [Category* D] [Category* E] [Preadditive D] [Preadditive E]
  [HasShift D ℤ] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor E n).Additive]

def ShiftOrthogonal (X Y : D) : Prop := ∀ n : ℤ, ∀ f : X⟦n⟧ ⟶ Y, f = 0

omit [∀ n : ℤ, (shiftFunctor D n).Additive] in
theorem ShiftOrthogonal.iso {X Y X' Y' : D} (h : ShiftOrthogonal X Y) (e : X ≅ X') (d : Y ≅ Y') :
    ShiftOrthogonal X' Y' := by
  intro n f
  apply (cancel_mono d.inv).mp
  apply (cancel_epi ((shiftFunctor D n).mapIso e).hom).mp
  exact (h n _).trans (by simp)

theorem ShiftOrthogonal.sumShift [HasBinaryBiproducts D] (X Y : D) :
    ShiftOrthogonal (X ⊞ X⟦(1 : ℤ)⟧) Y ↔ ShiftOrthogonal X Y := by
  constructor
  · intro h n f
    have he := h n ((biprod.fst : X ⊞ X⟦(1 : ℤ)⟧ ⟶ X)⟦n⟧' ≫ f)
    have hu := congrArg (fun g ↦ (biprod.inl : X ⟶ X ⊞ X⟦(1 : ℤ)⟧)⟦n⟧' ≫ g) he
    simpa only [← Category.assoc, ← Functor.map_comp, biprod.inl_fst,
      (shiftFunctor D n).map_id, Category.id_comp, comp_zero] using hu
  · intro h n f
    let e := (shiftFunctorAdd D (1 : ℤ) n).app X
    have hin : (biprod.inl : X ⟶ X ⊞ X⟦(1 : ℤ)⟧)⟦n⟧' ≫ f = 0 := h n _
    have hir : (biprod.inr : X⟦(1 : ℤ)⟧ ⟶ X ⊞ X⟦(1 : ℤ)⟧)⟦n⟧' ≫ f = 0 := by
      apply (cancel_epi e.hom).mp
      exact (h (1+n) _).trans (by simp)
    have htot := congrArg (fun a ↦ (shiftFunctor D n).map a ≫ f)
      (biprod.total (X := X) (Y := X⟦(1 : ℤ)⟧))
    simpa only [Functor.map_add, Functor.map_comp, (shiftFunctor D n).map_id, Category.id_comp,
      Preadditive.add_comp, Category.assoc, hin, hir, comp_zero, add_zero] using htot.symm

omit [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive] in
theorem shiftOrthogonal_adj {F : D ⥤ E} {G : E ⥤ D} (adj : F ⊣ G) [F.CommShift ℤ] [F.Additive]
    [G.Additive] (X : D) (Y : E) :
    ShiftOrthogonal X (G.obj Y) ↔ ShiftOrthogonal (F.obj X) Y := by
  constructor
  · intro h n f
    let e := (F.commShiftIso n).app X
    apply (cancel_epi e.hom).mp
    apply (adj.homEquiv _ _).injective
    exact (h n _).trans (by simp [Adjunction.homEquiv_apply])
  · intro h n f
    let e := (F.commShiftIso n).app X
    apply (adj.homEquiv _ _).symm.injective
    apply (cancel_epi e.inv).mp
    exact (h n _).trans (by simp [Adjunction.homEquiv_symm_apply])

theorem shiftOrthogonal_all_iff (X : D) : (∀ Y, ShiftOrthogonal X Y) ↔ IsZero X := by
  constructor
  · intro h
    let e := (shiftFunctorZero D ℤ).app X
    rw [IsZero.iff_id_eq_zero]
    exact e.inv_hom_id.symm.trans (by rw [h X 0 e.hom, comp_zero])
  · intro h Y n f
    exact ((shiftFunctor D n).map_isZero h).eq_of_src _ _

end Orthogonality

variable {k : Type} [CommRing k] {A B C : DifferentialGradedAlgebra.{0,0} k}

/-- A homological epimorphism whose derived restrictions are cut out by
a small family of compact tests. -/
structure CompactLocalization (φ : A.Hom B) : Prop where
  epi : IsHomologicalEpi φ
  family : ∃ (ι : Type) (T : ι → derivedCategory' A),
    (∀ i, IsCompactObject.{0} (T i)) ∧
    ∀ Y, (∀ i, ShiftOrthogonal (T i) Y) ↔ ∃ Z, Nonempty ((derivedRestriction φ).obj Z ≅ Y)

namespace CompactLocalization

variable {φ : A.Hom B} {ψ : B.Hom C}

theorem kernels {ι : Type} {T : ι → derivedCategory' A}
    (he : IsHomologicalEpi φ) (hc : ∀ i, IsCompactObject.{0} (T i))
    (h : ∀ Y, (∀ i, ShiftOrthogonal (T i) Y) ↔ ∃ Z, Nonempty ((derivedRestriction φ).obj Z ≅ Y)) :
    KernelTests (derivedTensorFunctor_adj_derivedRestriction φ) T := by
  obtain ⟨h₁, h₂⟩ := (isHomologicalEpi_iff_fullyFaithful φ).mp he
  refine ⟨hc, fun i ↦ (shiftOrthogonal_all_iff _).mp fun Y ↦
    (shiftOrthogonal_adj (derivedTensorFunctor_adj_derivedRestriction φ) _ Y).mp
      ((h _).mpr ⟨Y, ⟨Iso.refl _⟩⟩ i), fun Y hY ↦ ?_⟩
  obtain ⟨Z, ⟨e⟩⟩ := (h Y).mp hY
  exact (derivedTensorFunctor_adj_derivedRestriction φ).isIso_unit_app_of_iso e.symm

theorem comp (hφ : CompactLocalization φ) (hψ : CompactLocalization ψ) :
    CompactLocalization (ψ.comp φ) := by
  obtain ⟨ι, T, hc, hT⟩ := hφ.family
  obtain ⟨κ, U, hd, hU⟩ := hψ.family
  let adj := derivedTensorFunctor_adj_derivedRestriction φ
  have : IsIso adj.counit := hφ.epi
  have : ∀ J : Type, PreservesColimitsOfShape (Discrete J) (derivedRestriction φ) :=
    preservesColimitsOfShape_derivedRestriction φ
  have kt := kernels hφ.epi hc hT
  let Z := (toDerivedCategory' A).obj (regularModule A)
  have hg : (ofObj (fun _ : Unit ↦ Z)).IsWeakTriangulatedGenerator := by
    exact isWeakTriangulatedGenerator_q_regularModule A
  choose V hv e using fun j ↦ exists_isCompactObject_iso_biprod_shift_of_locallySmall.{0}
    adj T hc kt.killed kt.detects (fun _ : Unit ↦ Z)
    (fun _ ↦ isCompactObject_q_regularModule A) hg (U j) (hd j)
  have hvu (j : κ) (Y : derivedCategory' B) :
      ShiftOrthogonal (V j) ((derivedRestriction φ).obj Y) ↔ ShiftOrthogonal (U j) Y := by
    rw [shiftOrthogonal_adj adj, ← ShiftOrthogonal.sumShift (U j)]
    constructor
    · exact fun h ↦ h.iso (e j).some (Iso.refl _)
    · exact fun h ↦ h.iso (e j).some.symm (Iso.refl _)
  let i := derivedRestrictionComp φ ψ
  refine ⟨hφ.epi.comp hψ.epi, ι ⊕ κ, Sum.elim T V, ?_, ?_⟩
  · rintro (a|b)
    · exact hc a
    · exact hv b
  intro Y
  constructor
  · intro h
    obtain ⟨M, ⟨m⟩⟩ := (hT Y).mp fun a ↦ h (.inl a)
    obtain ⟨N, ⟨n⟩⟩ := (hU M).mp fun b ↦ (hvu b M).mp
      ((h (.inr b)).iso (Iso.refl _) m.symm)
    exact ⟨N, ⟨(i.app N).symm ≪≫ (derivedRestriction φ).mapIso n ≪≫ m⟩⟩
  · rintro ⟨N, ⟨n⟩⟩ (a|b)
    · exact (hT _).mpr ⟨_, ⟨i.app N ≪≫ n⟩⟩ a
    · exact ((hvu b _).mpr ((hU _).mpr ⟨N, ⟨Iso.refl _⟩⟩ b)).iso (Iso.refl _) (i.app N ≪≫ n)

open Lift

/-- A compact family on a finite directed source admits actual finite cell representatives. -/
theorem cells [IsDomain k] [IsPrincipalIdealRing k] {D : FiniteDirectedDGA k}
    {f : D.toDGA.Hom B} (h : CompactLocalization f) :
    ∃ (ι : Type) (T : ι → DifferentialGradedModule.{0,0,0} D.toDGA)
      (hc : ∀ i, D.HasFiniteVertexCell (T i)),
      letI : ∀ i, IsCompactObject.{0} ((toDerivedCategory' D.toDGA).obj (T i)) :=
        fun i ↦ (hc i).isCompactObject
      let K := fun i ↦ (toDerivedCategory' D.toDGA).obj (T i)
      PathLocal K f ∧ ∀ i, IsZero ((derivedTensorFunctor (regular f)).obj (K i)) := by
  obtain ⟨ι, U, hu, H⟩ := h.family
  choose T hc e using fun i ↦ D.exists_finiteVertexCell_of_compact (U i) (hu i)
  refine ⟨ι, T, hc, ?_⟩
  let K := fun i ↦ (toDerivedCategory' D.toDGA).obj (T i)
  have : ∀ i, IsCompactObject.{0} (K i) := fun i ↦ (hc i).isCompactObject
  have hK (Y) : (∀ i, ShiftOrthogonal (K i) Y) ↔ ∃ Z, Nonempty ((derivedRestriction f).obj Z ≅ Y) :=
    (show (∀ i, ShiftOrthogonal (K i) Y) ↔ ∀ i, ShiftOrthogonal (U i) Y from
      ⟨fun a i ↦ (a i).iso (e i).some (Iso.refl _),
        fun a i ↦ (a i).iso (e i).some.symm (Iso.refl _)⟩).trans (H Y)
  exact ⟨pathLocal_of_restriction K f h.epi fun Y hY ↦
    (hK Y).mp ((localObjects_iff K Y).mp hY), (kernels h.epi this hK).killed⟩

end CompactLocalization
end IntegralARC.Kernel
