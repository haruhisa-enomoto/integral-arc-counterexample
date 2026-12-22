module

public import IntegralARC.Kernel.StabOrbit
public import IntegralARC.Kernel.StabEndpoint

/-! # Stabilized kernel data

A kernel model over a finite directed integral DG algebra `B`, with compact one-sided lifts,
marks that the tests do not see, the returning and advancing identities, a linear top bound,
and fieldwise Hom conditions on the marks `Uₙ`. `Kernel/StabConditions.lean` derives
`IntegralReturningOrbit` from these data. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits IntegralARC.Lift IntegralARC.Line
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

/-- The stabilized algebra `B ⊗ W`. -/
abbrev stabFD (B : FiniteDirectedDGA ℤ) : FiniteDirectedDGA ℤ := B.tensorFD (kroneckerDGA ℤ)

/-- The stabilized marks `Uₙ ⊠ Z'_W`. -/
abbrev stabMark (B : FiniteDirectedDGA ℤ) (U : DifferentialGradedModule.{0, 0, 0} B.toDGA) :
    DifferentialGradedModule.{0, 0, 0} (stabFD B).toDGA :=
  dgExtModule U (kroneckerMarkRes ℤ)

/-- Integral kernel data before stabilization. -/
structure StabOrbitData where
  B : FiniteDirectedDGA ℤ
  dB : ℕ
  [supported : IsSupportedIn B.toDGA dB]
  ιL : Type
  ιR : Type
  Ls : ιL → DifferentialGradedModule.{0, 0, 0} B.oppFD.toDGA
  Rs : ιR → DifferentialGradedModule.{0, 0, 0} B.toDGA
  hL : ∀ i, B.oppFD.HasFiniteVertexCell (Ls i)
  hR : ∀ j, B.HasFiniteVertexCell (Rs j)
  M : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA
  hM : (acyclic' B.envelopingFD.toDGA).leftOrthogonal
    ((toHomotopyCategory B.envelopingFD.toDGA).obj M)
  hMr : (acyclic' B.toDGA).leftOrthogonal ((toHomotopyCategory B.toDGA).obj (bimOf M).rightModule)
  M_L : derivedCategory' B.envelopingFD.toDGA
  M_R : derivedCategory' B.envelopingFD.toDGA
  hML_c : IsCompactObject.{0} M_L
  hMR_c : IsCompactObject.{0} M_R
  hML_loc : letI := bimodK1_isCompact B.oppFD B Ls hL
    Nonempty ((IntegralARC.WindowLift.localize (bimodK1 B.oppFD B Ls)).obj M_L ≅
      (IntegralARC.WindowLift.localize (bimodK1 B.oppFD B Ls)).obj
        ((toDerivedCategory' B.envelopingFD.toDGA).obj M))
  hMR_loc : letI := bimodK2_isCompact B.oppFD B Rs hR
    Nonempty ((IntegralARC.WindowLift.localize (bimodK2 B.oppFD B Rs)).obj M_R ≅
      (IntegralARC.WindowLift.localize (bimodK2 B.oppFD B Rs)).obj
        ((toDerivedCategory' B.envelopingFD.toDGA).obj M))
  U : ℕ → DifferentialGradedModule.{0, 0, 0} B.toDGA
  hU : ∀ n, B.HasFiniteVertexCell (U n)
  hUL : ∀ n i, IsZero (UpperIdem.dQ
    (tensorObj (bimG (dgExtModule (Ls i) (regularModule B.toDGA))) (U (n + 1))))
  hUR : ∀ n j, HomInZero ((toDerivedCategory' B.toDGA).obj (Rs j)) (U n)
  eBack : ∀ n, (toDerivedCategory' B.toDGA).obj (tensorObj (bimOf M) (U (n + 1))) ≅
    (toDerivedCategory' B.toDGA).obj (U n)
  eAdv : ∀ n, (rHomOf M).obj ((toDerivedCategory' B.toDGA).obj (U n)) ≅
    (toDerivedCategory' B.toDGA).obj (U (n + 1))
  top : ℤ
  slope : ℤ
  markTop : ∀ (n : ℕ) (j : ℤ), top + n * slope < j → (U n).grading j = ⊥
  rational : FieldMarkConditions ℚ B U
  prime : ∀ (p : ℕ) [Fact p.Prime], FieldMarkConditions (ZMod p) B U

end IntegralARC.Kernel
