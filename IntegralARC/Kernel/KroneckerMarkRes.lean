module

public import IntegralARC.Kernel.KroneckerLeftTest
public import IntegralARC.Kernel.ExtKunneth
public import IntegralARC.Kernel.CellTensorExact

/-! # The cell resolution of the Kronecker mark

`Z'_W = cone(z)` is a finite cell resolving the Kronecker mark `Z_W`. Tensoring with a finite
cell bimodule preserves quasi-isomorphisms (`isIso_Q_tensor_of_cell`), so `Z'_W` also kills the
opposite Kronecker test: `Z'_W ⊗ (K_W^∨ ⊠ W)` is acyclic (`isZero_markRes_tensor_testOpp`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

variable (R : Type) [CommRing R]

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

/-- The finite cell resolution `Z'_W = cone(z : e₁W ⟶ e₀W)` of the Kronecker mark. -/
abbrev kroneckerMarkRes : DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).toDGA :=
  coneModule (kroneckerZMap R)

theorem kroneckerMarkRes_cell : (kroneckerDGA R).HasFiniteVertexCell (kroneckerMarkRes R) :=
  FiniteDirectedDGA.HasFiniteVertexCell.cone _
    (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj 1)
    (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj 0)

/-- The resolution map `Z'_W ⟶ Z_W`. -/
def kroneckerMarkResMap : kroneckerMarkRes R ⟶ kroneckerMark R :=
  coneToCoker (kroneckerZMap R) (kroneckerMarkProj R) (fun a ↦ by
    apply KroneckerMarkCarrier.ext
    · show (KroneckerCarrier.z R * a.1).c0 = 0; simp [KroneckerCarrier.z]
    · show (KroneckerCarrier.z R * a.1).cl = 0; simp [KroneckerCarrier.z])

theorem kroneckerMarkResMap_quasiIso :
    QuasiIso ((forgetToCochainComplex (kroneckerDGA R).toDGA).map (kroneckerMarkResMap R)) :=
  kroneckerMark_resolution_quasiIso R

instance : IsIso ((toDerivedCategory' (kroneckerDGA R).toDGA).map (kroneckerMarkResMap R)) :=
  (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr (kroneckerMarkResMap_quasiIso R)

/-- `Z'_W ≅ Z_W` in the derived category. -/
def kroneckerMarkResIso :
    (toDerivedCategory' (kroneckerDGA R).toDGA).obj (kroneckerMarkRes R) ≅
      (toDerivedCategory' (kroneckerDGA R).toDGA).obj (kroneckerMark R) :=
  asIso ((toDerivedCategory' (kroneckerDGA R).toDGA).map (kroneckerMarkResMap R))

instance regΔ_projective (A : FiniteDirectedDGA R) : Module.Projective R (regΔ A.toDGA).M :=
  inferInstanceAs (Module.Projective R A.toDGA.A)

section CellTensor

open CategoryTheory.Pretriangulated

variable {R} (A : FiniteDirectedDGA R)

/-- **Tensoring with a finite cell bimodule preserves quasi-isomorphisms.** -/
theorem isIso_Q_tensor_of_cell (a b : ℤ) (hbdd : ∀ q, q < a ∨ b < q → A.toDGA.grading q = ⊥)
    {K : DifferentialGradedModule.{0, 0, 0} A.envelopingFD.toDGA}
    (hK : A.envelopingFD.HasFiniteVertexCell K)
    {Y Y' : DifferentialGradedModule.{0, 0, 0} A.toDGA} (f : Y ⟶ Y')
    (hf : IsIso ((toDerivedCategory' A.toDGA).map f)) :
    IsIso ((toDerivedCategory' A.toDGA).map ((tensorCompFunctor (bimOf K)).map f)) := by
  let N := bimOf K
  let Q := (quasiIsomorphisms' A.toDGA).Q
  let F := tensorHomotopyFunctor N
  obtain ⟨_, _⟩ := tensorHomotopyFunctor_isTriangulated' N
  have hT := Q.map_distinguished _ (F.map_distinguished _ (mappingConeTriangle_mem_distTriang f))
  have hcone : (coneModule f).toCochainComplex.Acyclic :=
    (isZero_dQ_iff _).mp ((isIso_Q_map_iff_isZero_cone f).mp hf)
  have hJ : (evalBimodule (coneModule f)).rightModule.toCochainComplex.Acyclic :=
    acyclic_dgExtModule_left (coneModule f) (regΔ A.toDGA) hcone a b hbdd
  have hac := acyclic_tensorObj_of_cell A.envelopingFD (evalBimodule (coneModule f)) hJ hK
  have h3 : IsZero (Q.obj (F.obj ((toHomotopyCategory A.toDGA).obj (coneModule f)))) := by
    have h0 := (isZero_dQ_iff _).mpr hac
    exact h0.of_iso (Q.mapIso ((toHomotopyCategory A.toDGA).mapIso (evalTensorIso (coneModule f) K) ≪≫
      (tensorCompFunctor_quotient N).app (coneModule f))).symm
  have h1 : IsIso (Q.map (F.map ((toHomotopyCategory A.toDGA).map f))) :=
    (Triangle.isZero₃_iff_isIso₁ _ hT).mp h3
  have hn := (tensorCompFunctor_quotient N).hom.naturality f
  have h2 : IsIso (Q.map ((tensorCompFunctor_quotient N).hom.app Y ≫
      F.map ((toHomotopyCategory A.toDGA).map f))) := by
    rw [Q.map_comp]; infer_instance
  have h4 : IsIso (Q.map ((toHomotopyCategory A.toDGA).map ((tensorCompFunctor N).map f) ≫
      (tensorCompFunctor_quotient N).hom.app Y')) := by
    refine (show _ = _ from congrArg Q.map hn) ▸ h2
  rw [Q.map_comp] at h4
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (Q.map ((tensorCompFunctor_quotient N).hom.app Y'))
    inferInstance h4

end CellTensor

/-- The opposite Kronecker test `K_W^∨ ⊠ W` over `Wᵉ`. -/
abbrev kroneckerTestOppExt : DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).envelopingFD.toDGA :=
  dgExtModule (kroneckerTestOpp R) (regularModule (kroneckerDGA R).toDGA)

theorem kroneckerTestOppExt_cell :
    (kroneckerDGA R).envelopingFD.HasFiniteVertexCell (kroneckerTestOppExt R) :=
  hasFiniteVertexCell_dgExtModule (kroneckerDGA R).oppFD (kroneckerDGA R) (kroneckerTestOpp_cell R)
    (hasFiniteVertexCell_regularModule (kroneckerDGA R))

/-- **`Z'_W ⊗ (K_W^∨ ⊠ W)` is acyclic.** -/
theorem isZero_markRes_tensor_testOpp :
    IsZero ((toDerivedCategory' (kroneckerDGA R).toDGA).obj
      (tensorObj (bimOf (kroneckerTestOppExt R)) (kroneckerMarkRes R))) := by
  have hK := kroneckerTestOppExt_cell R
  have h := isIso_Q_tensor_of_cell (kroneckerDGA R) (-2) 0
    (fun q hq ↦ kroneckerDGA_supported R q (by omega)) hK (kroneckerMarkResMap R) inferInstance
  have hZ := (isZero_evalTensor_kroneckerTestOpp R).of_iso
    (evalDerivedIso (kroneckerMark R) (FiniteDirectedDGA.HasFiniteVertexCell.leftOrthogonal_acyclic _ hK)).symm
  exact hZ.of_iso (@asIso _ _ _ _ ((toDerivedCategory' (kroneckerDGA R).toDGA).map
    ((tensorCompFunctor (bimOf (kroneckerTestOppExt R))).map (kroneckerMarkResMap R))) h)

end IntegralARC.Kernel
