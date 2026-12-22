module

public import IntegralARC.Kernel.TensorQuasiIso
public import IntegralARC.Kernel.ProjectiveRestriction
public import IntegralARC.Kernel.StabOrbit
public import IntegralARC.Kernel.ColumnGraph
public import IntegralARC.Kernel.HonestBimoduleLift

/-! # Resolving the graph of a pair of substitutions

The graph itself can be infinite. Its homotopically projective resolution has the
same integral transform and the same localized images on the two sides. These are
the inputs for the two-sided finite lift.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {R : Type} [CommRing R]

section Comparison

variable {A B : DifferentialGradedAlgebra.{0, 0} R}

/-- Derived tensor preserves a change of bimodule by a quasi-isomorphism. -/
def tensorIsoQI {N N' : Bimodule A B} (f : N ⟶ N')
    (hf : QuasiIso ((forgetToCochainComplex B).map f.rightHom)) :
    derivedTensorFunctor N ≅ derivedTensorFunctor N' :=
  haveI := tensor_inverts_quasiIso A B f hf
  asIso (derivedTensorNatTrans f)

/-- The same statement for a strict isomorphism. -/
def tensorIsoStrict {N N' : Bimodule A B} (e : N ≅ N') :
    derivedTensorFunctor N ≅ derivedTensorFunctor N' :=
  tensorIsoQI e.hom (show QuasiIso ((forgetToCochainComplex B).map
    (rightIsoOfBimodIso e).hom) by infer_instance)

/-- Repackaging a bimodule as a module and back. -/
def bimRoundTrip (N : Bimodule A B) : ofTensorModule A B (toTensorModule A B N) ≅ N :=
  (tensorFunctorFullyFaithful A B).preimageIso
    (toTensorModuleOfTensorModuleIso A B (toTensorModule A B N))

/-- Compare the derived transforms of a bimodule and any resolution over the
enveloping algebra. -/
def tensorIsoResolution (N : Bimodule A B)
    {P : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A B)}
    (q : P ⟶ toTensorModule A B N)
    (hq : QuasiIso ((forgetToCochainComplex (tensorAlgebra A B)).map q)) :
    derivedTensorFunctor (ofTensorModule A B P) ≅ derivedTensorFunctor N :=
  tensorIsoQI (ofTensorHom A B q) hq ≪≫ tensorIsoStrict (bimRoundTrip N)

/-- Compare the right adjoints. -/
def homIsoTensorIso {N N' : Bimodule A B}
    (e : derivedTensorFunctor N ≅ derivedTensorFunctor N') :
    rHomD N ≅ rHomD N' :=
  ((adjD N).ofNatIsoLeft e).rightAdjointUniq (adjD N')

end Comparison

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- Resolve over the enveloping algebra while keeping the transform and its object
in the derived category of bimodules. -/
theorem exists_graph_resolution (B : FiniteDirectedDGA R) (N : Bimodule B.toDGA B.toDGA) :
    ∃ M : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA,
      kProj B.envelopingFD.toDGA M ∧ kProj B.toDGA (bimOf M).rightModule ∧
      Nonempty ((toDerivedCategory' B.envelopingFD.toDGA).obj M ≅
        (toDerivedCategory' B.envelopingFD.toDGA).obj (toTensorModule B.toDGA B.toDGA N)) ∧
      Nonempty (derivedTensorFunctor (bimOf M) ≅ derivedTensorFunctor N) := by
  obtain ⟨M, q, hq, hM⟩ := exists_quasiIso_leftOrthogonal_acyclic B.envelopingFD.toDGA
    (toTensorModule B.toDGA B.toDGA N)
  have : IsIso ((toDerivedCategory' B.envelopingFD.toDGA).map q) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ q).mpr hq
  exact ⟨M, hM, kProj_bimOf B hM, ⟨asIso ((toDerivedCategory' B.envelopingFD.toDGA).map q)⟩,
    ⟨tensorIsoResolution N q hq⟩⟩

end IntegralARC.Kernel
