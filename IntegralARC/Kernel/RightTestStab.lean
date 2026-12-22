module

public import IntegralARC.Kernel.RightTestKill
public import IntegralARC.Kernel.KProjExt
public import IntegralARC.Kernel.KroneckerMarkRes
public import IntegralARC.Kernel.StabTestKill
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionComposite
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleRepresents

/-! # Maps from induced tests into exterior products

Maps from `A₁ ⊠ X` into `V ⊠ U` are maps from `X` into the restriction `V|_R ⊠ U`, by extension
and restriction of scalars along `A₂ → A₁ ⊗ A₂`. So they vanish when maps from the shifts of `X`
into `U` vanish and `V` is finite over the base ring (`homOut_ext_regular`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

variable {R : Type} [CommRing R]

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

section Ground

variable [IsDomain R] [IsPrincipalIdealRing R] {D : DifferentialGradedAlgebra.{0, 0} R}

/-- **Maps into `C ⊠ S` for a finite complex `C` over the base ring.** -/
theorem homIn_extG (X : derivedCategory' D) (S : DifferentialGradedModule.{0, 0, 0} D)
    [Module.Projective R S.M] {a b : ℤ} (hSb : ∀ q, q < a ∨ b < q → S.grading q = ⊥)
    (hS : HomInZero X S)
    (C : DifferentialGradedModule.{0, 0, 0} (groundDGA R)) [Module.Finite R C.M] {lo hi : ℤ}
    (hCb : ∀ n, n < lo ∨ hi < n → C.grading n = ⊥) : HomInZero X (extG C S) := by
  obtain ⟨K, q, hK, hq⟩ := (FiniteDirectedDGA.baseRingFD R).exists_finiteVertexCell_qiso_of_boundedFGCohomology
    C (hasBoundedFGCohomology_of_finite _ C hCb)
  have h₁ : HomInZero X (extG K S) := (cellClosed_homIn X).extG hS hK
  have hq' := (isIso_q_map_toHomotopyCategory_map_iff _ q).2 hq
  have h₂ := isIso_Q_map_dgExtMap_left q hq' S a b hSb
  let φ := inclRightDGA (groundDGA R) D
  let e : UpperIdem.dQ (extG K S) ≅ UpperIdem.dQ (extG C S) :=
    (dQRestrictIso φ _).symm ≪≫ (derivedRestriction φ).mapIso (@asIso _ _ _ _ _ h₂) ≪≫
      dQRestrictIso φ _
  exact (cellClosed_homIn X).iso ⟨e⟩ h₁

end Ground

section Induced

variable {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}

/-- `A₁ ⊠ X` is the derived extension of scalars of `X` along `A₂ → A₁ ⊗ A₂`. -/
def inducedIso {X : DifferentialGradedModule.{0, 0, 0} A₂} (hX : kProj A₂ X) :
    (derivedTensorFunctor (Bimodule.regular (inclRightDGA A₁ A₂))).obj
        ((toDerivedCategory' A₂).obj X) ≅
      (toDerivedCategory' (tensorProduct A₁ A₂)).obj (dgExtModule (regularModule A₁) X) :=
  tensorDerivedIso _ hX ≪≫ (toDerivedCategory' (tensorProduct A₁ A₂)).mapIso
    (tensorIsoOfBimoduleIso (dgExtRightBimodule_regular_iso A₁ A₂).symm X ≪≫
      tensorObj_dgExtRightBimodule_iso (regularModule A₁) X)

/-- **Maps out of an induced module.** -/
theorem homOut_induced {X : DifferentialGradedModule.{0, 0, 0} A₂} (hX : kProj A₂ X)
    (Y : derivedCategory' (tensorProduct A₁ A₂))
    (h : ∀ (m : ℤ) (g : (toDerivedCategory' A₂).obj X ⟶
      ((derivedRestriction (inclRightDGA A₁ A₂)).obj Y)⟦m⟧), g = 0) :
    HomOutAll Y ((toDerivedCategory' (tensorProduct A₁ A₂)).obj (dgExtModule (regularModule A₁) X)) := by
  intro m g
  let φ := inclRightDGA A₁ A₂
  let adj := derivedTensorFunctor_adj_derivedRestriction φ
  have h₁ := h m (adj.homEquiv _ _ ((inducedIso hX).hom ≫ g) ≫
    ((derivedRestriction φ).commShiftIso m).hom.app Y)
  have h₂ : adj.homEquiv _ _ ((inducedIso hX).hom ≫ g) = 0 := by
    simpa only [Preadditive.IsIso.comp_right_eq_zero] using h₁
  have h₃ : (inducedIso hX).hom ≫ g = 0 := by
    apply (adj.homEquiv _ _).injective
    rw [h₂, Adjunction.homEquiv_apply, Functor.map_zero, comp_zero]
  simpa only [Preadditive.IsIso.comp_left_eq_zero] using h₃

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- **Maps from `A₁ ⊠ X` into `V ⊠ U`.** They vanish when maps from the shifts of `X` into `U`
vanish and `V` is finite and bounded over the base ring. -/
theorem homOut_ext_regular {X : DifferentialGradedModule.{0, 0, 0} A₂} (hX : kProj A₂ X)
    (V : DifferentialGradedModule.{0, 0, 0} A₁) [Module.Finite R V.M] {lo hi : ℤ}
    (hVb : ∀ n, n < lo ∨ hi < n → V.grading n = ⊥)
    (U : DifferentialGradedModule.{0, 0, 0} A₂) [Module.Projective R U.M] {a b : ℤ}
    (hUb : ∀ q, q < a ∨ b < q → U.grading q = ⊥)
    (hXU : HomInZero ((toDerivedCategory' A₂).obj X) U) :
    HomOutAll ((toDerivedCategory' (tensorProduct A₁ A₂)).obj (dgExtModule V U))
      ((toDerivedCategory' (tensorProduct A₁ A₂)).obj (dgExtModule (regularModule A₁) X)) := by
  refine homOut_induced hX _ fun m g ↦ ?_
  let C : DifferentialGradedModule.{0, 0, 0} (groundDGA R) := restrictScalars (baseHom A₁) V
  have : Module.Finite R C.M := inferInstanceAs (Module.Finite R V.M)
  have hC := homIn_extG ((toDerivedCategory' A₂).obj X) U hUb hXU C (lo := lo) (hi := hi) hVb
  let φ := inclRightDGA A₁ A₂
  let e : (derivedRestriction φ).obj ((toDerivedCategory' (tensorProduct A₁ A₂)).obj (dgExtModule V U)) ≅
      UpperIdem.dQ (extG C U) :=
    dQRestrictIso φ _ ≪≫ dQMapIso (restrictExtIso (baseHom A₁) V U)
  have := shift_hom_eq_zero' hC m 0
    ((shiftFunctorZero _ ℤ).hom.app _ ≫ g ≫ (CategoryTheory.shiftFunctor _ m).map e.hom)
  simpa only [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] using this

end Induced

section Swap

variable {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}

/-- Restriction along the graded swap is an equivalence. -/
def swapEquiv (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    derivedCategory' (tensorProduct A₂ A₁) ≌ derivedCategory' (tensorProduct A₁ A₂) :=
  CategoryTheory.Equivalence.mk (derivedRestriction (tensorSwap A₁ A₂))
    (derivedRestriction (tensorSwap A₂ A₁))
    ((derivedRestrictionIdIso (tensorProduct A₂ A₁)).symm ≪≫
      eqToIso (by rw [tensorSwap_comp_self A₂ A₁]) ≪≫
      (derivedRestrictionComp (tensorSwap A₂ A₁) (tensorSwap A₁ A₂)).symm)
    (derivedRestrictionComp (tensorSwap A₁ A₂) (tensorSwap A₂ A₁) ≪≫
      eqToIso (by rw [tensorSwap_comp_self A₁ A₂]) ≪≫ derivedRestrictionIdIso (tensorProduct A₁ A₂))

/-- Vanishing of maps transports along the graded swap. -/
theorem homOut_of_swap {X Y : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂)}
    {X' Y' : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₂ A₁)}
    (eX : X ≅ restrictScalars (tensorSwap A₁ A₂) X') (eY : Y ≅ restrictScalars (tensorSwap A₁ A₂) Y')
    (h : HomOutAll ((toDerivedCategory' _).obj Y') ((toDerivedCategory' _).obj X')) :
    HomOutAll ((toDerivedCategory' _).obj Y) ((toDerivedCategory' _).obj X) := by
  intro m f
  let F := derivedRestriction (tensorSwap A₁ A₂)
  have : F.Full := inferInstanceAs (swapEquiv A₁ A₂).functor.Full
  let iX : (toDerivedCategory' _).obj X ≅ F.obj ((toDerivedCategory' _).obj X') :=
    dQMapIso eX ≪≫ (dQRestrictIso _ _).symm
  let iY : ((toDerivedCategory' _).obj Y)⟦m⟧ ≅ F.obj (((toDerivedCategory' _).obj Y')⟦m⟧) :=
    (CategoryTheory.shiftFunctor _ m).mapIso (dQMapIso eY ≪≫ (dQRestrictIso _ _).symm) ≪≫
      (F.commShiftIso m).symm.app _
  have h₁ : iX.inv ≫ f ≫ iY.hom = 0 := by
    rw [← F.map_preimage (iX.inv ≫ f ≫ iY.hom), h m (F.preimage _), F.map_zero]
  simpa only [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] using h₁

end Swap

section Stab

variable [IsDomain R] [IsPrincipalIdealRing R]

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- The cell resolution `Z'_W` of the Kronecker mark receives no map from a shift of `K_W`. -/
theorem homIn_kroneckerTest_markRes :
    HomInZero ((toDerivedCategory' (kroneckerDGA R).toDGA).obj (kroneckerTestRight R))
      (kroneckerMarkRes R) := by
  intro n f
  have h : HomOutAll ((toDerivedCategory' (kroneckerDGA R).toDGA).obj (kroneckerMark R))
      ((toDerivedCategory' (kroneckerDGA R).toDGA).obj (kroneckerTestRight R)) :=
    fun m g ↦ (kroneckerMark_local R m).elim _ _
  have := shift_hom_eq_zero h n 0
    (f ≫ (kroneckerMarkResIso R).hom ≫ (shiftFunctorZero _ ℤ).inv.app _)
  simpa only [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] using this

/-- **The stabilized right tests map to no shift of `U ⊠ Z'_W`**, when `U` is a finite cell that
receives no map from a shift of an old right test. -/
theorem homOut_stabR (B : FiniteDirectedDGA R) {ιR : Type 0}
    (Rs : ιR → DifferentialGradedModule.{0, 0, 0} B.toDGA) (hR : ∀ j, B.HasFiniteVertexCell (Rs j))
    (U : DifferentialGradedModule.{0, 0, 0} B.toDGA) (hU : B.HasFiniteVertexCell U)
    (hUR : ∀ j, HomInZero ((toDerivedCategory' B.toDGA).obj (Rs j)) U) (s : ιR ⊕ Unit) :
    HomOutAll ((toDerivedCategory' (B.tensorFD (kroneckerDGA R)).toDGA).obj
        (dgExtModule U (kroneckerMarkRes R)))
      ((toDerivedCategory' (B.tensorFD (kroneckerDGA R)).toDGA).obj (stabRTests B Rs s)) := by
  let W := kroneckerDGA R
  have hZ := kroneckerMarkRes_cell R
  obtain ⟨zlo, zhi, hZb⟩ := hZ.bounded
  obtain ⟨ulo, uhi, hUb⟩ := hU.bounded
  have : Module.Finite R (kroneckerMarkRes R).M := hZ.free_finite.2
  have : Module.Free R (kroneckerMarkRes R).M := hZ.free_finite.1
  have : Module.Finite R U.M := hU.free_finite.2
  have : Module.Free R U.M := hU.free_finite.1
  rcases s with j | ⟨⟩
  · have h := homOut_ext_regular (A₁ := W.toDGA) (A₂ := B.toDGA) (hR j).leftOrthogonal_acyclic
      (kroneckerMarkRes R) hZb U hUb (hUR j)
    exact homOut_of_swap (dgExtModule_swap_iso (Rs j) (regularModule W.toDGA))
      (dgExtModule_swap_iso U (kroneckerMarkRes R)) h
  · exact homOut_ext_regular (A₁ := B.toDGA) (A₂ := W.toDGA)
      (kroneckerTestRight_cell R).leftOrthogonal_acyclic U hUb (kroneckerMarkRes R) hZb
      homIn_kroneckerTest_markRes

/-- **The advancing test hypothesis for `U ⊠ Z'_W`.** For every K-projective `Z`, `Θ_Z` of a
shifted stabilized right bimodule test maps to `U ⊠ Z'_W` only by zero. -/
theorem hY_stabR (B : FiniteDirectedDGA R) {ιR : Type 0}
    (Rs : ιR → DifferentialGradedModule.{0, 0, 0} B.toDGA) (hR : ∀ j, B.HasFiniteVertexCell (Rs j))
    (U : DifferentialGradedModule.{0, 0, 0} B.toDGA) (hU : B.HasFiniteVertexCell U)
    (hUR : ∀ j, HomInZero ((toDerivedCategory' B.toDGA).obj (Rs j)) U) :
    ∀ (Z : DifferentialGradedModule.{0, 0, 0} (B.tensorFD (kroneckerDGA R)).toDGA),
      kProj _ Z → ∀ j (n : ℤ)
      (f : (derivedTensorFunctor (evalBimodule Z)).obj
        ((bimodK2 (B.tensorFD (kroneckerDGA R)).oppFD (B.tensorFD (kroneckerDGA R))
          (stabRTests B Rs) j)⟦n⟧) ⟶
        (toDerivedCategory' (B.tensorFD (kroneckerDGA R)).toDGA).obj
          (dgExtModule U (kroneckerMarkRes R))), f = 0 := by
  let BW := B.tensorFD (kroneckerDGA R)
  have hS := stabRTests_cell B Rs hR
  refine hY_of_rightModule
    (fun j ↦ dgExtModule (regularModule BW.oppFD.toDGA) (stabRTests B Rs j))
    (fun j ↦ (hasFiniteVertexCell_dgExtModule BW.oppFD BW
      (hasFiniteVertexCell_regularModule BW.oppFD) (hS j)).leftOrthogonal_acyclic) _ fun j ↦ ?_
  obtain ⟨a, b, hb⟩ := (hS j).bounded
  have : Module.Free R (stabRTests B Rs j).M := (hS j).free_finite.1
  have : Module.Finite R (oppAlgebra BW.toDGA).A := FiniteDirectedDGA.instModuleFinite BW.oppFD
  exact homOut_rightModule_freeTest _ (stabRTests B Rs j) hb (homOut_stabR B Rs hR U hU hUR j)
    (fdGrading_eq_bot BW.oppFD)

end Stab

end IntegralARC.Kernel
