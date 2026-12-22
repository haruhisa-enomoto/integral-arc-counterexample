module

public import IntegralARC.Kernel.StabTestKill
public import IntegralARC.Kernel.EvaluationBimodule
public import IntegralARC.Lift.TensorCellProjective

/-! # The returning side over `B ⊗ W`

Let `K` be a finite cell over `(B ⊗ W)ᵉ` whose localization at the stabilized left tests is that
of `M ⊠ Δ_W`. If `U ⊗ M ≅ U'` in `D(B)` and `U` kills the left tests over `B`, then
`(U ⊠ Z'_W) ⊗ K ≅ U' ⊠ Z'_W` in `D(B ⊗ W)` (`nonempty_stab_return_iso`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

variable {R : Type} [CommRing R]

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

/-- **The returning isomorphism over `B ⊗ W`.** -/
theorem nonempty_stab_return_iso (B : FiniteDirectedDGA R) {ιL : Type 0}
    (Ls : ιL → DifferentialGradedModule.{0, 0, 0} B.oppFD.toDGA)
    (hL : ∀ i, B.oppFD.HasFiniteVertexCell (Ls i))
    (M : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA)
    (hM : (acyclic' B.envelopingFD.toDGA).leftOrthogonal
      ((toHomotopyCategory B.envelopingFD.toDGA).obj M))
    (hMr : (acyclic' B.toDGA).leftOrthogonal ((toHomotopyCategory B.toDGA).obj (bimOf M).rightModule))
    (K : DifferentialGradedModule.{0, 0, 0} (B.tensorFD (kroneckerDGA R)).envelopingFD.toDGA)
    (hK : (B.tensorFD (kroneckerDGA R)).envelopingFD.HasFiniteVertexCell K)
    (e : letI := bimodK1_isCompact (B.tensorFD (kroneckerDGA R)).oppFD
          (B.tensorFD (kroneckerDGA R)) (stabLTests B Ls) (stabLTests_cell B Ls hL)
      (IntegralARC.WindowLift.localize (bimodK1 (B.tensorFD (kroneckerDGA R)).oppFD
          (B.tensorFD (kroneckerDGA R)) (stabLTests B Ls))).obj
          ((toDerivedCategory' (B.tensorFD (kroneckerDGA R)).envelopingFD.toDGA).obj K) ≅
        (IntegralARC.WindowLift.localize (bimodK1 (B.tensorFD (kroneckerDGA R)).oppFD
          (B.tensorFD (kroneckerDGA R)) (stabLTests B Ls))).obj
          ((extRightEnv B M).obj ((toDerivedCategory' (kroneckerDGA R).envelopingFD.toDGA).obj
            (kroneckerDiag R))))
    (U U' : DifferentialGradedModule.{0, 0, 0} B.toDGA) (hU : B.HasFiniteVertexCell U)
    (hU' : B.HasFiniteVertexCell U')
    (hUL : ∀ i, IsZero (UpperIdem.dQ (tensorObj (bimG (dgExtModule (Ls i) (regularModule B.toDGA))) U)))
    (eU : (toDerivedCategory' B.toDGA).obj (tensorObj (bimOf M) U) ≅ (toDerivedCategory' B.toDGA).obj U') :
    Nonempty ((toDerivedCategory' (B.tensorFD (kroneckerDGA R)).toDGA).obj
        (tensorObj (bimOf K) (dgExtModule U (kroneckerMarkRes R))) ≅
      (toDerivedCategory' (B.tensorFD (kroneckerDGA R)).toDGA).obj
        (dgExtModule U' (kroneckerMarkRes R))) := by
  let W := kroneckerDGA R
  let BW := B.tensorFD W
  let T := bimodK1 BW.oppFD BW (stabLTests B Ls)
  have hTc : ∀ s, IsCompactObject.{0} (T s) :=
    bimodK1_isCompact BW.oppFD BW (stabLTests B Ls) (stabLTests_cell B Ls hL)
  have hΔ := kroneckerDiagCell R
  have h₂ := leftOrthogonal_extK M (kroneckerDiagRes R)
    (leftOrthogonal_dgExt_cell_right hM W.envelopingFD hΔ)
  let e' := (IntegralARC.WindowLift.localize T).mapIso
    ((extRightEnv_obj_iso B M hΔ.leftOrthogonal_acyclic).symm ≪≫
      (extRightEnv B M).mapIso (kroneckerDiagResIso R))
  obtain ⟨e₁⟩ := @nonempty_tensor_iso_of_localize_iso R _ BW.toDGA (dgExtModule U (kroneckerMarkRes R))
    _ T hTc (isZero_evalTensor_stabL B Ls hL U hU hUL) _ _ hK.leftOrthogonal_acyclic h₂ (e ≪≫ e'.symm)
  let e₂ := (toDerivedCategory' BW.toDGA).mapIso
    (kunnethIso U (kroneckerMarkRes R) M (kroneckerDiagRes R))
  have hUM : (acyclic' B.toDGA).leftOrthogonal
      ((toHomotopyCategory B.toDGA).obj (tensorObj (bimOf M) U)) :=
    leftOrthogonal_tensorObj_of_cell B (bimOf M) hMr hU
  let V := tensorObj (bimG (kroneckerDiagRes R)) (kroneckerMarkRes R)
  let e₃ := (derivedTensor_dgExtLeftBimodule_iso hUM V).symm ≪≫
    (dgExtLeftFunctor B.toDGA V).mapIso eU ≪≫
    derivedTensor_dgExtLeftBimodule_iso hU'.leftOrthogonal_acyclic V
  obtain ⟨lo, hi, hb⟩ := hU'.bounded
  have := hU'.free_finite.1
  obtain ⟨e₄⟩ := nonempty_dgExtRightFunctor_obj_iso U' lo hi hb V
  obtain ⟨e₅⟩ := nonempty_dgExtRightFunctor_obj_iso U' lo hi hb (kroneckerMarkRes R)
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄.symm ≪≫
    (dgExtRightFunctor U' W.toDGA).mapIso (kroneckerDiagTensorIso R (kroneckerMarkRes_cell R)) ≪≫ e₅⟩

end IntegralARC.Kernel
