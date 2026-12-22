module

public import IntegralARC.Kernel.KroneckerDiag
public import IntegralARC.Kernel.CellTensorExact
public import IntegralARC.Kernel.KProjExt
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorRegularRight

/-! # Tensoring with a resolution of the diagonal

If `Δ'` is quasi-isomorphic to a module isomorphic to the regular bimodule, then
`Y ⊗ Δ' ≅ Y` in the derived category for every finite cell `Y` (`diagTensorIso`). For the
Kronecker algebra, `Δ'_W = cone(τ)` is a finite cell resolving `Δ_W` (`kroneckerDiagCell`,
`kroneckerDiagRes`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

variable {R : Type} [CommRing R]

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

section BimoduleIso

variable {A B : DifferentialGradedAlgebra.{0, 0} R}

/-- Isomorphic modules over `Aᵒᵖ ⊗ B` give isomorphic bimodules. -/
def bimIso {K K' : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A B)} (e : K ≅ K') :
    ofTensorModule A B K ≅ ofTensorModule A B K' :=
  (tensorFunctorFullyFaithful A B).preimageIso
    (toTensorModuleOfTensorModuleIso A B K ≪≫ e ≪≫ (toTensorModuleOfTensorModuleIso A B K').symm)

/-- The bimodule of the regular `Dᵉ`-module is the regular bimodule. -/
def bimRegIso (D : DifferentialGradedAlgebra.{0, 0} R) :
    ofTensorModule D D (regΔ D) ≅ Bimodule.regular D.idHom :=
  (tensorFunctorFullyFaithful D D).preimageIso (toTensorModuleOfTensorModuleIso D D (regΔ D))

/-- `Y ⊗ D ≅ Y`. -/
def tensorRegΔIso {D : DifferentialGradedAlgebra.{0, 0} R} (Y : DifferentialGradedModule.{0, 0, 0} D) :
    tensorObj (bimOf (regΔ D)) Y ≅ Y :=
  tensorIsoOfBimoduleIso (bimRegIso D) Y ≪≫ tensorRegularRightIso (idHom D) Y

end BimoduleIso

section Diag

variable (A : FiniteDirectedDGA R) {Y : DifferentialGradedModule.{0, 0, 0} A.toDGA}
  (hY : A.HasFiniteVertexCell Y)

/-- **Tensoring a finite cell with a resolution of the diagonal.** -/
def diagTensorIso {Δ' Δ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A.toDGA A.toDGA)}
    (e : (toDerivedCategory' _).obj Δ' ≅ (toDerivedCategory' _).obj Δ)
    (eΔ : Δ ≅ regΔ A.toDGA) :
    (toDerivedCategory' A.toDGA).obj (tensorObj (bimOf Δ') Y) ≅
      (toDerivedCategory' A.toDGA).obj Y :=
  (evalDerivedIsoOfCell A hY Δ').symm ≪≫
    (derivedTensorFunctor (evalBimodule Y)).mapIso e ≪≫
    evalDerivedIsoOfCell A hY Δ ≪≫
    (toDerivedCategory' A.toDGA).mapIso (tensorIsoOfBimoduleIso (bimIso eΔ) Y ≪≫ tensorRegΔIso Y)

end Diag

section Kronecker

variable (R)

/-- The finite cell resolution `Δ'_W = cone(τ)` of the Kronecker diagonal. -/
abbrev kroneckerDiagRes : DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).envelopingFD.toDGA :=
  coneModule (kroneckerTauMap R)

theorem kroneckerDiagCell : (kroneckerDGA R).envelopingFD.HasFiniteVertexCell (kroneckerDiagRes R) := by
  have hX : (kroneckerDGA R).envelopingFD.HasFiniteVertexCell (kroneckerX R) :=
    (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj (kroneckerV01 R)).shift 2
  have hX0 : (kroneckerDGA R).envelopingFD.HasFiniteVertexCell (kroneckerX0 R) :=
    FiniteDirectedDGA.HasFiniteVertexCell.vertexProj (kroneckerV01 R)
  have hP00 : (kroneckerDGA R).envelopingFD.HasFiniteVertexCell (kroneckerP00 R) :=
    FiniteDirectedDGA.HasFiniteVertexCell.vertexProj (kroneckerV00 R)
  have hP11 : (kroneckerDGA R).envelopingFD.HasFiniteVertexCell (kroneckerP11 R) :=
    FiniteDirectedDGA.HasFiniteVertexCell.vertexProj (kroneckerV11 R)
  exact FiniteDirectedDGA.HasFiniteVertexCell.cone _
    (FiniteDirectedDGA.HasFiniteVertexCell.directSumFin fun s ↦ match s with
      | 0 => hX | 1 => hX0)
    (FiniteDirectedDGA.HasFiniteVertexCell.directSumFin fun s ↦ match s with
      | 0 => hP00 | 1 => hP11)

/-- `Δ'_W ≅ Δ_W` in the derived category. -/
def kroneckerDiagResIso :
    (toDerivedCategory' (kroneckerDGA R).envelopingFD.toDGA).obj (kroneckerDiagRes R) ≅
      (toDerivedCategory' (kroneckerDGA R).envelopingFD.toDGA).obj (kroneckerDiag R) :=
  have := (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr (kroneckerTau_quasiIso R)
  asIso ((quasiIsomorphisms' _).Q.map ((toHomotopyCategory _).map
    (coneToCoker (kroneckerTauMap R) (kroneckerTauProj R) (kroneckerTauProj_comp_tauMap R))))

/-- **`Y ⊗ Δ'_W ≅ Y`** for every finite cell `Y` over `W`. -/
def kroneckerDiagTensorIso {Y : DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).toDGA}
    (hY : (kroneckerDGA R).HasFiniteVertexCell Y) :
    (toDerivedCategory' (kroneckerDGA R).toDGA).obj (tensorObj (bimOf (kroneckerDiagRes R)) Y) ≅
      (toDerivedCategory' (kroneckerDGA R).toDGA).obj Y :=
  diagTensorIso (kroneckerDGA R) hY (kroneckerDiagResIso R) (kroneckerDiagIso R)

end Kronecker

end IntegralARC.Kernel
