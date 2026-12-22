module

public import IntegralARC.Kernel.HomAdvance

/-! # The stabilized orbit from a returning and advancing kernel

Let `M` be a homotopically projective kernel over `Bᵉ` with compact one-sided localizations,
and let `U_n` be finite cells over `B` such that successors kill the left tests, all marks
receive no maps from the right tests, and `U_{n+1} ⊗ M ≅ U_n` and `RHom_M(U_n) ≅ U_{n+1}`. The two-sided window lift
gives a finite cell kernel `K` over `(B ⊗ W)ᵉ`; with `T = K` the marks `U_n ⊠ Z'_W` satisfy
`Tᵛ ⊗ (U_n ⊠ Z'_W) ≅ U_{n+1} ⊠ Z'_W` and `T ⊗ (U_{n+1} ⊠ Z'_W) ≅ U_n ⊠ Z'_W`. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits IntegralARC.Lift
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGraded.Bimodule

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

/-- The Hom-dual tensor computes derived Hom out of a finite cell kernel on finite cells. -/
def homDualTensorIso {D : FiniteDirectedDGA R}
    (K : DifferentialGradedModule.{0, 0, 0} D.envelopingFD.toDGA)
    (hK : D.envelopingFD.HasFiniteVertexCell K) {X : DifferentialGradedModule.{0, 0, 0} D.toDGA}
    (hX : D.HasFiniteVertexCell X) :
    (toDerivedCategory' D.toDGA).obj (tensorObj' (homDualBimodule (bimOf K)) X) ≅
      (rHomOf K).obj ((toDerivedCategory' D.toDGA).obj X) :=
  (tensorDerivedIso (homDualBimodule (bimOf K)) hX.leftOrthogonal_acyclic).symm ≪≫
    (derivedTensor_homDualBimodule_iso_derivedHom D (bimOf K)
      (hasFiniteVertexCell_ofTensorModule_right D hK)).app _

/-- **One stabilized kernel for a family of pairs.** -/
theorem exists_stab_pair_kernel (B : FiniteDirectedDGA R) {ιL ιR : Type 0}
    (Ls : ιL → DifferentialGradedModule.{0, 0, 0} B.oppFD.toDGA)
    (Rs : ιR → DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (hL : ∀ i, B.oppFD.HasFiniteVertexCell (Ls i)) (hR : ∀ j, B.HasFiniteVertexCell (Rs j))
    (M : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA)
    (hM : (acyclic' B.envelopingFD.toDGA).leftOrthogonal
      ((toHomotopyCategory B.envelopingFD.toDGA).obj M))
    (hMr : (acyclic' B.toDGA).leftOrthogonal ((toHomotopyCategory B.toDGA).obj (bimOf M).rightModule))
    (M_L M_R : derivedCategory' B.envelopingFD.toDGA)
    (hML_c : IsCompactObject.{0} M_L) (hMR_c : IsCompactObject.{0} M_R)
    (hML_loc : letI := bimodK1_isCompact B.oppFD B Ls hL
      Nonempty ((IntegralARC.WindowLift.localize (bimodK1 B.oppFD B Ls)).obj M_L ≅
        (IntegralARC.WindowLift.localize (bimodK1 B.oppFD B Ls)).obj
          ((toDerivedCategory' B.envelopingFD.toDGA).obj M)))
    (hMR_loc : letI := bimodK2_isCompact B.oppFD B Rs hR
      Nonempty ((IntegralARC.WindowLift.localize (bimodK2 B.oppFD B Rs)).obj M_R ≅
        (IntegralARC.WindowLift.localize (bimodK2 B.oppFD B Rs)).obj
          ((toDerivedCategory' B.envelopingFD.toDGA).obj M)))
    (U V : ℕ → DifferentialGradedModule.{0, 0, 0} B.toDGA) (hU : ∀ n, B.HasFiniteVertexCell (U n))
    (hV : ∀ n, B.HasFiniteVertexCell (V n))
    (hUL : ∀ n i, IsZero (UpperIdem.dQ
      (tensorObj (bimG (dgExtModule (Ls i) (regularModule B.toDGA))) (V n))))
    (hUR : ∀ n j, HomInZero ((toDerivedCategory' B.toDGA).obj (Rs j)) (U n))
    (eBack : ∀ n, (toDerivedCategory' B.toDGA).obj (tensorObj (bimOf M) (V n)) ≅
      (toDerivedCategory' B.toDGA).obj (U n))
    (eAdv : ∀ n, (rHomOf M).obj ((toDerivedCategory' B.toDGA).obj (U n)) ≅
      (toDerivedCategory' B.toDGA).obj (V n)) :
    ∃ K : DifferentialGradedModule.{0, 0, 0} (B.tensorFD (kroneckerDGA R)).envelopingFD.toDGA,
      (B.tensorFD (kroneckerDGA R)).envelopingFD.HasFiniteVertexCell K ∧
      ∀ n, Nonempty ((toDerivedCategory' (B.tensorFD (kroneckerDGA R)).toDGA).obj
          (tensorObj' (homDualBimodule (bimOf K)) (dgExtModule (U n) (kroneckerMarkRes R))) ≅
          (toDerivedCategory' (B.tensorFD (kroneckerDGA R)).toDGA).obj
            (dgExtModule (V n) (kroneckerMarkRes R))) ∧
        Nonempty ((toDerivedCategory' (B.tensorFD (kroneckerDGA R)).toDGA).obj
          (tensorObj' (bimOf K) (dgExtModule (V n) (kroneckerMarkRes R))) ≅
          (toDerivedCategory' (B.tensorFD (kroneckerDGA R)).toDGA).obj
            (dgExtModule (U n) (kroneckerMarkRes R))) := by
  obtain ⟨K, hK, ⟨eL⟩, ⟨eR⟩⟩ := exists_finiteVertexCell_twoSided_lift B Ls Rs hL hR M hM M_L M_R
    hML_c hMR_c hML_loc hMR_loc
  refine ⟨K, hK, fun n ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨a⟩ := nonempty_stab_advance_iso B Rs hR M hM hMr K hK eR (U n) (V n) (hU n)
      (hUR n) (eAdv n)
    exact ⟨homDualTensorIso K hK (hasFiniteVertexCell_dgExtModule B (kroneckerDGA R) (hU n)
      (kroneckerMarkRes_cell R)) ≪≫ a⟩
  · exact nonempty_stab_return_iso B Ls hL M hM hMr K hK eL (V n) (U n) (hV _) (hU _)
      (hUL n) (eBack n)

/-- **The stabilized orbit.** -/
theorem exists_stab_orbit_kernel (B : FiniteDirectedDGA R) {ιL ιR : Type 0}
    (Ls : ιL → DifferentialGradedModule.{0, 0, 0} B.oppFD.toDGA)
    (Rs : ιR → DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (hL : ∀ i, B.oppFD.HasFiniteVertexCell (Ls i)) (hR : ∀ j, B.HasFiniteVertexCell (Rs j))
    (M : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA)
    (hM : (acyclic' B.envelopingFD.toDGA).leftOrthogonal
      ((toHomotopyCategory B.envelopingFD.toDGA).obj M))
    (hMr : (acyclic' B.toDGA).leftOrthogonal ((toHomotopyCategory B.toDGA).obj (bimOf M).rightModule))
    (M_L M_R : derivedCategory' B.envelopingFD.toDGA)
    (hML_c : IsCompactObject.{0} M_L) (hMR_c : IsCompactObject.{0} M_R)
    (hML_loc : letI := bimodK1_isCompact B.oppFD B Ls hL
      Nonempty ((IntegralARC.WindowLift.localize (bimodK1 B.oppFD B Ls)).obj M_L ≅
        (IntegralARC.WindowLift.localize (bimodK1 B.oppFD B Ls)).obj
          ((toDerivedCategory' B.envelopingFD.toDGA).obj M)))
    (hMR_loc : letI := bimodK2_isCompact B.oppFD B Rs hR
      Nonempty ((IntegralARC.WindowLift.localize (bimodK2 B.oppFD B Rs)).obj M_R ≅
        (IntegralARC.WindowLift.localize (bimodK2 B.oppFD B Rs)).obj
          ((toDerivedCategory' B.envelopingFD.toDGA).obj M)))
    (U : ℕ → DifferentialGradedModule.{0, 0, 0} B.toDGA) (hU : ∀ n, B.HasFiniteVertexCell (U n))
    (hUL : ∀ n i, IsZero (UpperIdem.dQ
      (tensorObj (bimG (dgExtModule (Ls i) (regularModule B.toDGA))) (U (n + 1)))))
    (hUR : ∀ n j, HomInZero ((toDerivedCategory' B.toDGA).obj (Rs j)) (U n))
    (eBack : ∀ n, (toDerivedCategory' B.toDGA).obj (tensorObj (bimOf M) (U (n + 1))) ≅
      (toDerivedCategory' B.toDGA).obj (U n))
    (eAdv : ∀ n, (rHomOf M).obj ((toDerivedCategory' B.toDGA).obj (U n)) ≅
      (toDerivedCategory' B.toDGA).obj (U (n + 1))) :
    ∃ K : DifferentialGradedModule.{0, 0, 0} (B.tensorFD (kroneckerDGA R)).envelopingFD.toDGA,
      (B.tensorFD (kroneckerDGA R)).envelopingFD.HasFiniteVertexCell K ∧
      ∀ n, Nonempty ((toDerivedCategory' (B.tensorFD (kroneckerDGA R)).toDGA).obj
          (tensorObj' (homDualBimodule (bimOf K)) (dgExtModule (U n) (kroneckerMarkRes R))) ≅
          (toDerivedCategory' (B.tensorFD (kroneckerDGA R)).toDGA).obj
            (dgExtModule (U (n + 1)) (kroneckerMarkRes R))) ∧
        Nonempty ((toDerivedCategory' (B.tensorFD (kroneckerDGA R)).toDGA).obj
          (tensorObj' (bimOf K) (dgExtModule (U (n + 1)) (kroneckerMarkRes R))) ≅
          (toDerivedCategory' (B.tensorFD (kroneckerDGA R)).toDGA).obj
            (dgExtModule (U n) (kroneckerMarkRes R))) :=
  exists_stab_pair_kernel B Ls Rs hL hR M hM hMr M_L M_R hML_c hMR_c hML_loc hMR_loc
    U (fun n ↦ U (n + 1)) hU (fun n ↦ hU (n + 1)) hUL hUR eBack eAdv

end IntegralARC.Kernel
