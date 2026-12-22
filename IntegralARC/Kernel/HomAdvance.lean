module

public import IntegralARC.Kernel.HomKunneth
public import IntegralARC.Kernel.HomTransfer
public import IntegralARC.Kernel.RightTestStab
public import IntegralARC.Kernel.StabReturn
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomPrecompositionIso

/-! # The advancing isomorphism over `B ⊗ W`

Derived Hom out of a finite cell kernel `K` on `B ⊗ W` whose localization at the stabilized
right tests is that of `M ⊠ Δ_W` sends `U ⊠ Z'_W` to `RHom_M(U) ⊠ Z'_W`. The proof transfers
along the localization (`nonempty_rHom_iso_of_localize_iso`), replaces `Δ'_W` by the diagonal
`Δ_W` (`derivedPrecomp_isIso`), computes derived Hom out of the homotopically projective
`M ⊠ Δ_W` by its Hom module, and applies the strict Hom Künneth isomorphism. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGraded.Bimodule
open scoped TensorProduct

variable {R : Type} [CommRing R]

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

section AcyclicRight

open CategoryTheory.Pretriangulated

variable {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}

/-- Acyclicity of an exterior product does not depend on the order of the factors. -/
theorem acyclic_dgExt_swap {X : DifferentialGradedModule.{0, 0, 0} A₁}
    {Y : DifferentialGradedModule.{0, 0, 0} A₂} (h : (dgExtModule Y X).toCochainComplex.Acyclic) :
    (dgExtModule X Y).toCochainComplex.Acyclic := by
  have h' : (restrictScalars (tensorSwap A₁ A₂) (dgExtModule Y X)).toCochainComplex.Acyclic := h
  rw [← isZero_dQ_iff] at h' ⊢
  exact h'.of_iso ((quasiIsomorphisms' _).Q.mapIso
    ((toHomotopyCategory _).mapIso (dgExtModule_swap_iso X Y)))

/-- `V` is flat for exterior products on the right: `X ⊠ V` is acyclic for acyclic `X`. -/
def ExtFlat (A₁ : DifferentialGradedAlgebra.{0, 0} R) (V : DifferentialGradedModule.{0, 0, 0} A₂) :
    Prop :=
  ∀ X : DifferentialGradedModule.{0, 0, 0} A₁, X.toCochainComplex.Acyclic →
    (dgExtModule X V).toCochainComplex.Acyclic

theorem extFlat_of_projective (V : DifferentialGradedModule.{0, 0, 0} A₂) [Module.Projective R V.M]
    (a b : ℤ) (hbdd : ∀ q, q < a ∨ b < q → V.grading q = ⊥) : ExtFlat A₁ V :=
  fun X hX ↦ acyclic_dgExtModule_left X V hX a b hbdd

/-- Exterior product with a flat module preserves quasi-isomorphisms. -/
theorem isIso_Q_map_dgExtMap_left_of_flat {K L : DifferentialGradedModule.{0, 0, 0} A₁} (f : K ⟶ L)
    (hf : IsIso ((quasiIsomorphisms' A₁).Q.map ((toHomotopyCategory A₁).map f)))
    (V : DifferentialGradedModule.{0, 0, 0} A₂) (hV : ExtFlat A₁ V) :
    IsIso ((quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.map
      ((toHomotopyCategory (tensorProduct A₁ A₂)).map (dgExtMap f (𝟙 V)))) := by
  rw [isIso_Q_map_iff_isZero_cone]
  have h1 : (coneModule f).toCochainComplex.Acyclic :=
    (isZero_dQ_iff _).mp ((isIso_Q_map_iff_isZero_cone f).mp hf)
  have h2 := (isZero_dQ_iff _).mpr (hV _ h1)
  exact h2.of_iso ((quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.mapIso
    ((toHomotopyCategory (tensorProduct A₁ A₂)).mapIso (dgExtModule_cone_left_iso f V))).symm

/-- The derived exterior product with a flat module is the underived one. -/
theorem nonempty_dgExtLeftFunctor_obj_iso_of_flat (N : DifferentialGradedModule.{0, 0, 0} A₁)
    (V : DifferentialGradedModule.{0, 0, 0} A₂) (hV : ExtFlat A₁ V) :
    Nonempty ((dgExtLeftFunctor A₁ V).obj ((toDerivedCategory' A₁).obj N) ≅
      (toDerivedCategory' (tensorProduct A₁ A₂)).obj (dgExtModule N V)) := by
  obtain ⟨P, hP, s, hs⟩ := exists_quasiIso_leftOrthogonal_acyclic_homotopy A₁
    ((toHomotopyCategory A₁).obj N)
  obtain ⟨s', rfl⟩ := (toHomotopyCategory A₁).map_surjective s
  have hs' : IsIso ((quasiIsomorphisms' A₁).Q.map ((toHomotopyCategory A₁).map s')) :=
    Localization.inverts (quasiIsomorphisms' A₁).Q (quasiIsomorphisms' A₁) _ hs
  have ht := isIso_Q_map_dgExtMap_left_of_flat s' hs' V hV
  exact ⟨((dgExtLeftFunctor A₁ V).mapIso (@asIso _ _ _ _ _ hs')).symm ≪≫
    derivedTensor_dgExtLeftBimodule_iso hP V ≪≫ @asIso _ _ _ _ _ ht⟩

/-- **Exterior product with an acyclic flat module is acyclic.** For a finite directed `B`,
`N ⊠ V` is acyclic for every `N` when `V` is acyclic and flat: the derived functor `− ⊠ V`
vanishes on `B` and so everywhere. -/
theorem acyclic_dgExt_of_acyclic_right (B : FiniteDirectedDGA R)
    (V : DifferentialGradedModule.{0, 0, 0} A₂) (hflat : ExtFlat B.toDGA V)
    (hV : V.toCochainComplex.Acyclic) (N : DifferentialGradedModule.{0, 0, 0} B.toDGA) :
    (dgExtModule N V).toCochainComplex.Acyclic := by
  let F := dgExtLeftFunctor B.toDGA V
  have adj := derivedTensorFunctor_adj_derivedHomFunctor (dgExtLeftBimodule B.toDGA V)
  have : PreservesColimitsOfSize.{0, 0} F := adj.leftAdjoint_preservesColimits
  have hall : ∀ X, IsZero (F.obj X) := by
    refine property_of_coproducts_of_two_out_of_three_of_shifts B.toDGA (fun X ↦ IsZero (F.obj X))
      ?_ ?_ ?_
    · intro ι K hK
      have hs : IsZero (∐ fun i ↦ F.obj (K i)) := by
        rw [IsZero.iff_id_eq_zero]
        exact Sigma.hom_ext _ _ fun i ↦ (hK i).eq_of_src _ _
      exact IsZero.of_iso hs (PreservesCoproduct.iso F K)
    · intro Δ hΔ
      have hT := F.map_distinguished Δ hΔ
      exact ⟨fun h₁ h₂ ↦ Triangle.isZero₃_of_isZero₁₂ _ hT h₁ h₂,
        fun h₁ h₃ ↦ Triangle.isZero₂_of_isZero₁₃ _ hT h₁ h₃,
        fun h₂ h₃ ↦ Triangle.isZero₁_of_isZero₂₃ _ hT h₂ h₃⟩
    · intro k
      obtain ⟨e⟩ := nonempty_dgExtLeftFunctor_obj_iso_of_flat (regularModule B.toDGA) V hflat
      have h0 : IsZero ((toDerivedCategory' (tensorProduct B.toDGA A₂)).obj
          (dgExtModule (regularModule B.toDGA) V)) :=
        (isZero_dQ_iff _).mpr (acyclic_dgExtModule_right (regularModule B.toDGA) B.minDeg B.maxDeg
          (fdGrading_eq_bot B) hV)
      exact IsZero.of_iso ((CategoryTheory.shiftFunctor
        (derivedCategory' (tensorProduct B.toDGA A₂)) k).map_isZero (h0.of_iso e))
        ((F.commShiftIso k).app _)
  obtain ⟨e⟩ := nonempty_dgExtLeftFunctor_obj_iso_of_flat N V hflat
  exact (isZero_dQ_iff _).mp ((hall _).of_iso e.symm)

/-- A quasi-isomorphism between flat modules has a flat acyclic cone. -/
theorem extFlat_cone {V V' : DifferentialGradedModule.{0, 0, 0} A₂} (τ : V ⟶ V')
    (hV : ExtFlat A₁ V) (hV' : ExtFlat A₁ V') : ExtFlat A₁ (coneModule τ) := by
  intro X hX
  apply acyclic_dgExt_swap
  have hq : IsIso ((quasiIsomorphisms' (tensorProduct A₂ A₁)).Q.map
      ((toHomotopyCategory (tensorProduct A₂ A₁)).map (dgExtMap τ (𝟙 X)))) := by
    have h1 := (isZero_dQ_iff _).mpr (acyclic_dgExt_swap (hV X hX))
    have h2 := (isZero_dQ_iff _).mpr (acyclic_dgExt_swap (hV' X hX))
    exact isIso_of_source_target_iso_zero _ h1.isoZero h2.isoZero
  have hc := (isIso_Q_map_iff_isZero_cone _).mp hq
  exact (isZero_dQ_iff _).mp (hc.of_iso ((quasiIsomorphisms' _).Q.mapIso
    ((toHomotopyCategory _).mapIso (dgExtModule_cone_left_iso τ X))))

/-- **Exterior product on the right with a quasi-isomorphism of flat modules is a
quasi-isomorphism**, for any module over a finite directed algebra on the left. -/
theorem isIso_Q_map_dgExtMap_right_of_flat (B : FiniteDirectedDGA R)
    (N : DifferentialGradedModule.{0, 0, 0} B.toDGA) {V V' : DifferentialGradedModule.{0, 0, 0} A₂}
    (τ : V ⟶ V') (hτ : IsIso ((quasiIsomorphisms' A₂).Q.map ((toHomotopyCategory A₂).map τ)))
    (hV : ExtFlat B.toDGA V) (hV' : ExtFlat B.toDGA V') :
    IsIso ((quasiIsomorphisms' (tensorProduct B.toDGA A₂)).Q.map
      ((toHomotopyCategory (tensorProduct B.toDGA A₂)).map (dgExtMap (𝟙 N) τ))) := by
  have hc : (coneModule τ).toCochainComplex.Acyclic :=
    (isZero_dQ_iff _).mp ((isIso_Q_map_iff_isZero_cone τ).mp hτ)
  have h0 := acyclic_dgExt_swap (acyclic_dgExt_of_acyclic_right B (coneModule τ)
    (extFlat_cone τ hV hV') hc N)
  have h1 : IsIso ((quasiIsomorphisms' (tensorProduct A₂ B.toDGA)).Q.map
      ((toHomotopyCategory (tensorProduct A₂ B.toDGA)).map (dgExtMap τ (𝟙 N)))) := by
    rw [isIso_Q_map_iff_isZero_cone]
    exact ((isZero_dQ_iff _).mpr h0).of_iso ((quasiIsomorphisms' _).Q.mapIso
      ((toHomotopyCategory _).mapIso (dgExtModule_cone_left_iso τ N))).symm
  let A₁ := B.toDGA
  have h2 : IsIso ((quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.map
      ((toHomotopyCategory (tensorProduct A₁ A₂)).map
        ((restrictScalarsFunctor (tensorSwap A₁ A₂)).map (dgExtMap τ (𝟙 N))))) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr
      ((isIso_q_map_toHomotopyCategory_map_iff (tensorProduct A₂ A₁) (dgExtMap τ (𝟙 N))).mp h1)
  have h3 : IsIso ((quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.map
      ((toHomotopyCategory (tensorProduct A₁ A₂)).map
        (dgExtMap (𝟙 N) τ ≫ (dgExtModule_swap_iso N V').hom))) := by
    rw [swap_hom_natural]
    erw [(toHomotopyCategory (tensorProduct A₁ A₂)).map_comp,
      (quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.map_comp]
    exact IsIso.comp_isIso' ((quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.mapIso
      ((toHomotopyCategory (tensorProduct A₁ A₂)).mapIso (dgExtModule_swap_iso N V))).isIso_hom h2
  rw [(toHomotopyCategory (tensorProduct A₁ A₂)).map_comp,
    (quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.map_comp] at h3
  have := ((quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.mapIso
      ((toHomotopyCategory (tensorProduct A₁ A₂)).mapIso (dgExtModule_swap_iso N V'))).isIso_hom
  exact IsIso.of_isIso_comp_right _ ((quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.map
      ((toHomotopyCategory (tensorProduct A₁ A₂)).map (dgExtModule_swap_iso N V').hom))

end AcyclicRight

section RightExt

variable {A₁ A₂ C₁ C₂ : DifferentialGradedAlgebra.{0, 0} R}
  (K₁ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₁ C₁))
  (K₂ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₂ C₂))

/-- Right multiplication on the exterior product of the right modules. -/
def rmulD : (tensorProduct C₁ C₂).A →ₗ[R] K₁.M ⊗[R] K₂.M →ₗ[R] K₁.M ⊗[R] K₂.M :=
  rmulBil (dgExtModule (bimG K₁).rightModule (bimG K₂).rightModule)

theorem rmulK_eq_dgExt (c : (tensorProduct C₁ C₂).A) (x : K₁.M ⊗[R] K₂.M) :
    rmulK K₁ K₂ c x = rmulD K₁ K₂ c x := by
  induction c using dgaTensor_induction C₁ C₂ with
  | hzero => simp only [map_zero, LinearMap.zero_apply]
  | hadd c c' hc hc' => simp only [map_add, LinearMap.add_apply, hc, hc']
  | htmul t s c₁ c₂ =>
    induction x using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul k₁ k₂ =>
      induction k₂ using DirectSum.Decomposition.inductionOn K₂.grading with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
      | @homogeneous l k₂ =>
        rw [rmulK_tmul K₁ K₂ c₁ c₂.1 k₁ k₂.2]
        exact (dgExtModule_smul_tmul (bimG K₁).rightModule (bimG K₂).rightModule c₁ c₂.1 k₁
          (show (bimG K₂).rightModule.grading l from k₂)).symm

/-- The right module of an exterior product bimodule is the exterior product of the right
modules. -/
def rightExtIso : (bimG (extK K₁ K₂)).rightModule ≅
    dgExtModule (bimG K₁).rightModule (bimG K₂).rightModule :=
  dgModIsoOfBijective
    (DifferentialGradedModule.Hom.mk (LinearMap.id : K₁.M ⊗[R] K₂.M →ₗ[R] K₁.M ⊗[R] K₂.M)
      (fun x c ↦ rmulK_eq_dgExt K₁ K₂ c x) (fun _ _ hx ↦ hx) rfl)
    Function.bijective_id

end RightExt

/-- An isomorphism of bimodules gives an isomorphism of right modules. -/
def rightIsoOfBimodIso {A C : DifferentialGradedAlgebra.{0, 0} R} {N N' : Bimodule A C}
    (e : N ≅ N') : N.rightModule ≅ N'.rightModule where
  hom := e.hom.rightHom
  inv := e.inv.rightHom
  hom_inv_id := congrArg Bimodule.Hom.rightHom e.hom_inv_id
  inv_hom_id := congrArg Bimodule.Hom.rightHom e.inv_hom_id

/-- The right module of `M ⊠ Δ_W` is homotopically projective when that of `M` is. -/
theorem leftOrthogonal_right_indK {B : DifferentialGradedAlgebra.{0, 0} R} (W : FiniteDirectedDGA R)
    {M : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra B B)}
    (hMr : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj (bimG M).rightModule)) :
    (acyclic' (tensorProduct B W.toDGA)).leftOrthogonal
      ((toHomotopyCategory (tensorProduct B W.toDGA)).obj (bimG (indK M W.toDGA)).rightModule) := by
  have hΔ : W.HasFiniteVertexCell (bimG (regΔ W.toDGA)).rightModule :=
    FiniteDirectedDGA.HasFiniteVertexCell.iso (rightIsoOfBimodIso (bimRegIso W.toDGA)).symm
      (hasFiniteVertexCell_regularModule W)
  exact ObjectProperty.prop_of_iso _ ((toHomotopyCategory _).mapIso (rightExtIso M (regΔ W.toDGA)).symm)
    (leftOrthogonal_dgExt_cell_right hMr W hΔ)

/-- Derived Hom out of a bimodule with homotopically projective right module is computed by
the Hom module. -/
def rHomPresentIso {D : DifferentialGradedAlgebra.{0, 0} R} (N : Bimodule D D)
    (hN : (acyclic' D).leftOrthogonal ((toHomotopyCategory D).obj N.rightModule))
    (P : DifferentialGradedModule.{0, 0, 0} D) :
    (derivedHomData D D N.rightModule N.leftAction).functor.obj ((toDerivedCategory' D).obj P) ≅
      (toDerivedCategory' D).obj (homModulePresentation D D N.rightModule N.leftAction P).module :=
  haveI : IsIso (derivedHomData D D N.rightModule N.leftAction).comparison :=
    DerivedHomData.isIso_comparison_of_bijective_q_map D D N.rightModule N.leftAction
      (derivedHomData D D N.rightModule N.leftAction)
      (fun P ↦ bijective_q_map_of_leftOrthogonal hN P)
  (asIso ((derivedHomData D D N.rightModule N.leftAction).comparison.app
    ((toHomotopyCategory D).obj P))).symm ≪≫
    (quasiIsomorphisms' D).Q.mapIso ((homHomotopyDescent N.rightModule N.leftAction).app P)

section Diag

/-- A finite cell over a finite directed algebra is flat for exterior products. -/
theorem extFlat_of_cell {A : DifferentialGradedAlgebra.{0, 0} R} (E : FiniteDirectedDGA R)
    {V : DifferentialGradedModule.{0, 0, 0} E.toDGA} (hV : E.HasFiniteVertexCell V) :
    ExtFlat A V := by
  obtain ⟨lo, hi, hb⟩ := hV.bounded
  have := hV.free_finite.1
  exact extFlat_of_projective V lo hi hb

variable (R) in
/-- The quasi-isomorphism `Δ'_W ⟶ Δ_W` onto the diagonal. -/
def kroneckerDiagResMap : kroneckerDiagRes R ⟶ regΔ (kroneckerDGA R).toDGA :=
  coneToCoker (kroneckerTauMap R) (kroneckerTauProj R) (kroneckerTauProj_comp_tauMap R) ≫
    (kroneckerDiagIso R).hom

theorem isIso_Q_kroneckerDiagResMap :
    IsIso ((quasiIsomorphisms' (kroneckerDGA R).envelopingFD.toDGA).Q.map
      ((toHomotopyCategory _).map (kroneckerDiagResMap R))) := by
  have h1 := (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr (kroneckerTau_quasiIso R)
  rw [kroneckerDiagResMap]
  erw [Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso' h1 ((quasiIsomorphisms' _).Q.mapIso
    ((toHomotopyCategory _).mapIso (kroneckerDiagIso R))).isIso_hom

variable (B : FiniteDirectedDGA R) (M : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA)

/-- The bimodule map `M ⊠ Δ'_W ⟶ M ⊠ Δ_W`. -/
def extDiagMap : bimOf (extK M (kroneckerDiagRes R)) ⟶
    bimOf (indK M (kroneckerDGA R).toDGA) :=
  ofTensorHom _ _ ((restrictScalarsFunctor (envelopingTensorToProdHom B.toDGA (kroneckerDGA R).toDGA
    B.toDGA (kroneckerDGA R).toDGA)).map (dgExtMap (𝟙 M) (kroneckerDiagResMap R)))

theorem quasiIso_extDiagMap :
    QuasiIso ((forgetToCochainComplex (B.tensorFD (kroneckerDGA R)).toDGA).map
      (extDiagMap B M).rightHom) := by
  have := regΔ_projective R (kroneckerDGA R)
  have h := isIso_Q_map_dgExtMap_right_of_flat B.envelopingFD M (kroneckerDiagResMap R)
    isIso_Q_kroneckerDiagResMap (extFlat_of_cell _ (kroneckerDiagCell R))
    (extFlat_of_projective _ _ _ (fdGrading_eq_bot (kroneckerDGA R)))
  have h' := (isIso_q_map_toHomotopyCategory_map_iff _ _).mp h
  exact h'

/-- **Derived Hom out of `M ⊠ Δ'_W` is derived Hom out of `M ⊠ Δ_W`.** -/
def rHomDiagIso : rHomOf (extK M (kroneckerDiagRes R)) ≅ rHomOf (indK M (kroneckerDGA R).toDGA) :=
  let D := (B.tensorFD (kroneckerDGA R)).toDGA
  let DN := derivedHomData D D (bimOf (indK M (kroneckerDGA R).toDGA)).rightModule
    (bimOf (indK M (kroneckerDGA R).toDGA)).leftAction
  let DM := derivedHomData D D (bimOf (extK M (kroneckerDiagRes R))).rightModule
    (bimOf (extK M (kroneckerDiagRes R))).leftAction
  haveI : IsIso (derivedPrecomp DN DM (extDiagMap B M)) :=
    derivedPrecomp_isIso DN DM (extDiagMap B M) (quasiIso_extDiagMap B M)
  (asIso (derivedPrecomp DN DM (extDiagMap B M))).symm

end Diag

section Advance

variable [IsDomain R] [IsPrincipalIdealRing R]

set_option maxHeartbeats 1600000 in
/-- **The advancing isomorphism over `B ⊗ W`.** Let `K` be a finite cell over `(B ⊗ W)ᵉ` whose
localization at the stabilized right tests is that of `M ⊠ Δ_W`. If `RHom_M(U) ≅ U'` in `D(B)`
and no map goes from the right tests into the shifts of `U`, then
`RHom_K(U ⊠ Z'_W) ≅ U' ⊠ Z'_W` in `D(B ⊗ W)`. -/
theorem nonempty_stab_advance_iso (B : FiniteDirectedDGA R) {ιR : Type 0}
    (Rs : ιR → DifferentialGradedModule.{0, 0, 0} B.toDGA) (hR : ∀ j, B.HasFiniteVertexCell (Rs j))
    (M : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA)
    (hM : (acyclic' B.envelopingFD.toDGA).leftOrthogonal
      ((toHomotopyCategory B.envelopingFD.toDGA).obj M))
    (hMr : (acyclic' B.toDGA).leftOrthogonal ((toHomotopyCategory B.toDGA).obj (bimOf M).rightModule))
    (K : DifferentialGradedModule.{0, 0, 0} (B.tensorFD (kroneckerDGA R)).envelopingFD.toDGA)
    (hK : (B.tensorFD (kroneckerDGA R)).envelopingFD.HasFiniteVertexCell K)
    (e : letI := bimodK2_isCompact (B.tensorFD (kroneckerDGA R)).oppFD
          (B.tensorFD (kroneckerDGA R)) (stabRTests B Rs) (stabRTests_cell B Rs hR)
      (IntegralARC.WindowLift.localize (bimodK2 (B.tensorFD (kroneckerDGA R)).oppFD
          (B.tensorFD (kroneckerDGA R)) (stabRTests B Rs))).obj
          ((toDerivedCategory' (B.tensorFD (kroneckerDGA R)).envelopingFD.toDGA).obj K) ≅
        (IntegralARC.WindowLift.localize (bimodK2 (B.tensorFD (kroneckerDGA R)).oppFD
          (B.tensorFD (kroneckerDGA R)) (stabRTests B Rs))).obj
          ((extRightEnv B M).obj ((toDerivedCategory' (kroneckerDGA R).envelopingFD.toDGA).obj
            (kroneckerDiag R))))
    (U U' : DifferentialGradedModule.{0, 0, 0} B.toDGA) (hU : B.HasFiniteVertexCell U)
    (hUR : ∀ j, HomInZero ((toDerivedCategory' B.toDGA).obj (Rs j)) U)
    (eU : (rHomOf M).obj ((toDerivedCategory' B.toDGA).obj U) ≅ (toDerivedCategory' B.toDGA).obj U') :
    Nonempty ((rHomOf K).obj ((toDerivedCategory' (B.tensorFD (kroneckerDGA R)).toDGA).obj
        (dgExtModule U (kroneckerMarkRes R))) ≅
      (toDerivedCategory' (B.tensorFD (kroneckerDGA R)).toDGA).obj
        (dgExtModule U' (kroneckerMarkRes R))) := by
  let W := kroneckerDGA R
  let BW := B.tensorFD W
  let Z' := kroneckerMarkRes R
  let T := bimodK2 BW.oppFD BW (stabRTests B Rs)
  have hTc : ∀ s, IsCompactObject.{0} (T s) :=
    bimodK2_isCompact BW.oppFD BW (stabRTests B Rs) (stabRTests_cell B Rs hR)
  have hΔ := kroneckerDiagCell R
  have h₂ := leftOrthogonal_extK M (kroneckerDiagRes R)
    (leftOrthogonal_dgExt_cell_right hM W.envelopingFD hΔ)
  let e' := (IntegralARC.WindowLift.localize T).mapIso
    ((extRightEnv_obj_iso B M hΔ.leftOrthogonal_acyclic).symm ≪≫
      (extRightEnv B M).mapIso (kroneckerDiagResIso R))
  obtain ⟨e₁⟩ := @nonempty_rHom_iso_of_localize_iso R _ BW.toDGA _ T hTc
    ((toDerivedCategory' BW.toDGA).obj (dgExtModule U Z')) (hY_stabR B Rs hR U hU hUR) _ _
    (e ≪≫ e'.symm) hK.leftOrthogonal_acyclic h₂
  let e₂ := (rHomDiagIso B M).app ((toDerivedCategory' BW.toDGA).obj (dgExtModule U Z'))
  let e₃ := rHomPresentIso (bimOf (indK M W.toDGA)) (leftOrthogonal_right_indK W hMr)
    (dgExtModule U Z')
  have hZ := kroneckerMarkRes_cell R
  obtain ⟨lo, hi, hb⟩ := hZ.bounded
  have := hZ.free_finite.1
  have := hZ.free_finite.2
  obtain ⟨ι, _, ⟨E⟩⟩ := exists_homogBasis Z' lo hi hb
  let H := homModulePresentation B.toDGA B.toDGA (bimOf M).rightModule (bimOf M).leftAction U
  let H₀ := homModulePresentation BW.toDGA BW.toDGA (bimOf (indK M W.toDGA)).rightModule
    (bimOf (indK M W.toDGA)).leftAction (dgExtModule U Z')
  let e₄ := (toDerivedCategory' BW.toDGA).mapIso (homKunnethIso M U Z' H H₀ E).symm
  let eHU := (rHomPresentIso (bimOf M) hMr U).symm ≪≫ eU
  obtain ⟨eH⟩ := nonempty_dgExtLeftFunctor_obj_iso H.module Z' lo hi hb
  obtain ⟨eU'⟩ := nonempty_dgExtLeftFunctor_obj_iso U' Z' lo hi hb
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄ ≪≫ eH.symm ≪≫ (dgExtLeftFunctor B.toDGA Z').mapIso eHU ≪≫ eU'⟩

end Advance

end IntegralARC.Kernel
