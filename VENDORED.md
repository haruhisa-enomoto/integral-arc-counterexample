# Module provenance and upstream dependencies

## Upstream Lean dependencies

The proof uses Lean `v4.37.0-rc1` and the following sources.

| Dependency | Revision | Role |
| --- | --- | --- |
| Mathlib | `92ac5b105c40dbce136526a6fc8256d5ea58f558` | Module categories, Ext, projective dimension, tensor products, commutative algebra |
| Tau Ceti (local source package) | `f98bd9c3c208db35fc8f57a4d28b8c152fb83008` | Quiver path algebras, dense triangulated subcategories, biproducts |
| AxiomMath/Stacks | `0fda22615cc667db43a1f335ab21abba659c976e` | DG modules, derived scalar extension, tensor–Hom adjunction, compactness, localization |

### Tau Ceti

The local package `vendor/TauCeti` contains the 91 modules imported
transitively from [Tau Ceti at the revision above](https://github.com/TauCetiProject/TauCeti/tree/f98bd9c3c208db35fc8f57a4d28b8c152fb83008).
The Lean files are unmodified and retain the contributors' copyright and
author notices. They are covered by the [Apache License 2.0](LICENSE).
The [source inventory](vendor/TauCeti/upstream.json) lists every path
relative to the upstream repository, with its SHA-256 digest.
`scripts/check-lean-sources.py` checks the inventory before replay.

The local Lake configuration builds just these modules with the upstream
Lean options and the same Mathlib as the proof. The upstream manifest pins
`9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`, at which the Stacks
module `StacksFrontier.CategoryTheory.Functor.Derived.Shift.ValueShift`
fails to elaborate. The project consequently includes the source subset
and declares its Mathlib revision explicitly. The separate adaptation
in `IntegralARC.Lift.QuiverDiagonalTerms` is listed below.

### Documentation

The separate documentation project pins doc-gen4 at
`43c98922de00e9f215d2f3fe027cd2f99873212f` for Lean 4.37.0-rc1.
The proof build does not import it.

## Reused internal modules from `formalization/finite_field_arc/`

The [inventory](verification/module-origins.json) covers 210 adapted files.

| Area | Files |
| --- | ---: |
| `BaseChange` | 6 |
| `Kernel` | 137 |
| `Lift` | 47 |
| `Line` | 20 |

`IntegralARC.Lift.QuiverDiagonalGraded` and
`IntegralARC.Lift.QuiverRepresentation` now define `extendTensorDiagonal'` and `algHom` through `opaque` constants,
and use `IntegralARC.Lift.PathLift`. Their statements are unchanged.

The base-change modules have since been reorganized. `BaseChange.Lattice`
extends the two module actions through the algebra map on endomorphisms. `BaseChange.Hom`
and `BaseChange.ExtDescent` use a free presentation in place of the full
resolution. `BaseChange.SplitExactZ` now derives the detection lemmas by
passing to the image. Ring equivalence transport from
`Line.IntegralLineBaseChange` is shared in `BaseChange.ExtTransport`.

The grading argument is now shared by `Line.IntegralDGA` and
`Line.IntegralDGModule`. The ordinary ARC consequences are in the two
`OrbitRefutation` modules. The kernel construction preserves a condition on
the first mark, so the shift argument is common to both endpoints.

Adapted into `IntegralARC` (source commit `936e858e4`; `DegreeGapOrbit` extended with generalized `hom_inflate_orbit_inflate_eq_zero` and `hom_inflate_regular_eq_zero_of_gap`, and `FieldFiberConservativity` / `BimoduleTwoSidedLift` updated with explicit `universe u v w` for `relaxedAutoImplicit = false`):

| `IntegralARC` module | Origin in `formalization/finite_field_arc/` |
| --- | --- |
| `IntegralARC.BaseChange.SplitExactZ` | `FiniteFieldARC.BaseChange.SplitExactZ` |
| `IntegralARC.BaseChange.IntegralBaseChange` | `FiniteFieldARC.BaseChange.IntegralBaseChange` |
| `IntegralARC.BaseChange.Lattice` | `FiniteFieldARC.BaseChange.IntegralBaseChange` |
| `IntegralARC.BaseChange.Hom` | Free Hom comparison and precomposition from `FiniteFieldARC.BaseChange.IntegralBaseChange` |
| `IntegralARC.BaseChange.ExtDescent` | Descent results adapted from `FiniteFieldARC.BaseChange.IntegralBaseChange` |
| `IntegralARC.BaseChange.ExtTransport` | `FiniteFieldARC.Line.IntegralLineBaseChange` |
| `IntegralARC.Lift.BimoduleTwoSidedLift` | `FiniteFieldARC.Lift.BimoduleTwoSidedLift` |
| `IntegralARC.Lift.CellBaseChange` | `FiniteFieldARC.Lift.CellBaseChange` |
| `IntegralARC.Lift.ExteriorProduct` | `FiniteFieldARC.Lift.ExteriorProduct` |
| `IntegralARC.Lift.FieldFiberConservativity` | `FiniteFieldARC.Lift.FieldFiberConservativity` |
| `IntegralARC.Lift.FiniteDirected` | `FiniteFieldARC.Lift.FiniteDirected` |
| `IntegralARC.Lift.FiniteDirectedResolution` | `FiniteFieldARC.Lift.FiniteDirectedResolution` |
| `IntegralARC.Lift.GradedDualBasis` | `FiniteFieldARC.Lift.GradedDualBasis` |
| `IntegralARC.Lift.HomDualBaseChange` | `FiniteFieldARC.Lift.HomDualBaseChange` |
| `IntegralARC.Lift.KroneckerTwoArrow` | `FiniteFieldARC.Lift.KroneckerTwoArrow` |
| `IntegralARC.Lift.OrdinaryDerivedHom` | `FiniteFieldARC.Lift.OrdinaryDerivedHom` |
| `IntegralARC.Lift.RegradeDerived` | `FiniteFieldARC.Lift.RegradeDerived` |
| `IntegralARC.Lift.RestrictionCone` | `FiniteFieldARC.Lift.RestrictionCone` |
| `IntegralARC.Lift.SquareZeroBaseChange` | `FiniteFieldARC.Lift.SquareZeroBaseChange` |
| `IntegralARC.Lift.StabilizedLift` | `FiniteFieldARC.Lift.StabilizedLift` |
| `IntegralARC.Lift.Triangulated.CompactKernelRecognition` | `FiniteFieldARC.Lift.Triangulated.CompactKernelRecognition` |
| `IntegralARC.Lift.Triangulated.CompactWindowImage` | `FiniteFieldARC.Lift.Triangulated.CompactWindowImage` |
| `IntegralARC.Lift.Triangulated.EvenArrowLift` | `FiniteFieldARC.Lift.Triangulated.EvenArrowLift` |
| `IntegralARC.Lift.Triangulated.JointLocalCompact` | `FiniteFieldARC.Lift.Triangulated.JointLocalCompact` |
| `IntegralARC.Lift.Triangulated.KernelCondition` | `FiniteFieldARC.Lift.Triangulated.KernelCondition` |
| `IntegralARC.Lift.Triangulated.LocalTestsLift` | `FiniteFieldARC.Lift.Triangulated.LocalTestsLift` |
| `IntegralARC.Lift.Triangulated.LocalizeIsoConsequences` | `FiniteFieldARC.Lift.Triangulated.LocalizeIsoConsequences` |
| `IntegralARC.Lift.Triangulated.LocalizeTransport` | `FiniteFieldARC.Lift.Triangulated.LocalizeTransport` |
| `IntegralARC.Lift.Triangulated.ReturningCounit` | `FiniteFieldARC.Lift.Triangulated.ReturningCounit` |
| `IntegralARC.Lift.Triangulated.TwoSidedLift` | `FiniteFieldARC.Lift.Triangulated.TwoSidedLift` |
| `IntegralARC.Line.DegreeGapOrbit` | `FiniteFieldARC.Line.DegreeGapOrbit` |
| `IntegralARC.Line.IntegralDGA` | `FiniteFieldARC.Line.IntegralLineBaseChange` |
| `IntegralARC.Line.IntegralDGModule` | `FiniteFieldARC.Line.IntegralLineBaseChange` |
| `IntegralARC.Line.IntegralLineBaseChange` | `FiniteFieldARC.Line.IntegralLineBaseChange` |
| `IntegralARC.Line.IntegralOrbit` | `FiniteFieldARC.Line.IntegralOrbit` |
| `IntegralARC.Line.IntegralReturningOrbit` | `FiniteFieldARC.Line.IntegralReturningOrbit` |
| `IntegralARC.Line.LineAlgCogenerators` | `FiniteFieldARC.Line.LineAlgCogenerators` |
| `IntegralARC.Line.LineAlgDef` | `FiniteFieldARC.Line.LineAlgDef` |
| `IntegralARC.Line.LineAlgModules` | `FiniteFieldARC.Line.LineAlgModules` |
| `IntegralARC.Line.LineAlgRing` | `FiniteFieldARC.Line.LineAlgRing` |
| `IntegralARC.Line.LineExtComparison` | `FiniteFieldARC.Line.LineExtComparison` |
| `IntegralARC.Line.LineExtMap` | `FiniteFieldARC.Line.LineExtMap` |
| `IntegralARC.Line.LineMap` | `FiniteFieldARC.Line.LineMap` |
| `IntegralARC.Line.LineTrunc` | `FiniteFieldARC.Line.LineTrunc` |
| `IntegralARC.Line.OrbitRefutation` | Ordinary ARC consequences from `FiniteFieldARC.Line.PrimeFieldOrbit` and `FiniteFieldARC.Line.IntegralReturningOrbit` |
| `IntegralARC.Line.PrimeFieldOrbit` | `FiniteFieldARC.Line.PrimeFieldOrbit` |
| `IntegralARC.Line.ReturningOrbit` | `FiniteFieldARC.Line.ReturningOrbit` |
| `IntegralARC.Line.SquareZeroExt` | `FiniteFieldARC.Line.SquareZeroExt` |
| `IntegralARC.Line.IntegralCellOrbit` | `FiniteFieldARC.Line.IntegralCellOrbit` |
| `IntegralARC.Line.IntegralCellOrbitTF` | `FiniteFieldARC.Line.IntegralCellOrbitTF` |
| `IntegralARC.Lift.BaseChangeHomotopy` | `FiniteFieldARC.Lift.BaseChangeHomotopy` |
| `IntegralARC.Lift.BaseChangeQuasiIso` | `FiniteFieldARC.Lift.BaseChangeQuasiIso` |
| `IntegralARC.Lift.CoordinateDual` | `FiniteFieldARC.Lift.CoordinateDual` |
| `IntegralARC.Lift.NonposResolution` | `FiniteFieldARC.Lift.NonposResolution` |
| `IntegralARC.Lift.OrderedQuiver` | `FiniteFieldARC.Lift.OrderedQuiver` |
| `IntegralARC.Lift.QuiverBaseChange` | `FiniteFieldARC.Lift.QuiverBaseChange` |
| `IntegralARC.Lift.QuiverDiagonalDifferential` | `FiniteFieldARC.Lift.QuiverDiagonalDifferential` |
| `IntegralARC.Lift.QuiverDiagonalEvaluation` | `FiniteFieldARC.Lift.QuiverDiagonalEvaluation` |
| `IntegralARC.Lift.QuiverDiagonalEvaluationGrading` | `FiniteFieldARC.Lift.QuiverDiagonalEvaluationGrading` |
| `IntegralARC.Lift.QuiverDiagonalGenerators` | `FiniteFieldARC.Lift.QuiverDiagonalGenerators` |
| `IntegralARC.Lift.QuiverDiagonalProjective` | `FiniteFieldARC.Lift.QuiverDiagonalProjective` |
| `IntegralARC.Lift.QuiverDiagonalSplit` | `FiniteFieldARC.Lift.QuiverDiagonalSplit` |
| `IntegralARC.Lift.QuiverDiagonalTensor` | `FiniteFieldARC.Lift.QuiverDiagonalTensor` |
| `IntegralARC.Lift.QuiverDiagonalTerms` | `FiniteFieldARC.Lift.QuiverDiagonalTerms`, ported from `TauCeti.RepresentationTheory.Quiver.PathAlgebra.SemifreeResolution.DGBimodule` |
| `IntegralARC.Lift.QuiverMarkCochains` | `FiniteFieldARC.Lift.QuiverMarkCochains` |
| `IntegralARC.Lift.QuiverMarkDerived` | `FiniteFieldARC.Lift.QuiverMarkDerived` |
| `IntegralARC.Lift.RegradeCells` | `FiniteFieldARC.Lift.RegradeCells` |
| `IntegralARC.Lift.TensorBaseChange` | `FiniteFieldARC.Lift.TensorBaseChange` |
| `IntegralARC.Lift.TensorCellProjective` | `FiniteFieldARC.Lift.TensorCellProjective` |
| `IntegralARC.Kernel.BCExt` | `FiniteFieldARC.Kernel.BCExt` |
| `IntegralARC.Kernel.BaseChangeAdj` | `FiniteFieldARC.Kernel.BaseChangeAdj` |
| `IntegralARC.Kernel.BimoduleFiltration` | `FiniteFieldARC.Kernel.BimoduleFiltration` |
| `IntegralARC.Kernel.CellInduction` | `FiniteFieldARC.Kernel.CellInduction` |
| `IntegralARC.Kernel.CellTensorExact` | `FiniteFieldARC.Kernel.CellTensorExact` |
| `IntegralARC.Kernel.CornerAdj` | `FiniteFieldARC.Kernel.CornerAdj` |
| `IntegralARC.Kernel.DedekindEnd` | `FiniteFieldARC.Kernel.DedekindEnd` |
| `IntegralARC.Kernel.DiagTensor` | `FiniteFieldARC.Kernel.DiagTensor` |
| `IntegralARC.Kernel.EvaluationBimodule` | `FiniteFieldARC.Kernel.EvaluationBimodule` |
| `IntegralARC.Kernel.ExtKunneth` | `FiniteFieldARC.Kernel.ExtKunneth` |
| `IntegralARC.Kernel.ExtRetract` | `FiniteFieldARC.Kernel.ExtRetract` |
| `IntegralARC.Kernel.FiniteCarrier` | `FiniteFieldARC.Kernel.FiniteCarrier` |
| `IntegralARC.Kernel.GradedLift` | `FiniteFieldARC.Kernel.GradedLift` |
| `IntegralARC.Kernel.GraphBimodule` | `FiniteFieldARC.Kernel.GraphBimodule` |
| `IntegralARC.Kernel.GroundCell` | `FiniteFieldARC.Kernel.GroundCell` |
| `IntegralARC.Kernel.HomAdvance` | `FiniteFieldARC.Kernel.HomAdvance` |
| `IntegralARC.Kernel.HomDualBounds` | `FiniteFieldARC.Kernel.HomDualBounds` |
| `IntegralARC.Kernel.HomKunneth` | `FiniteFieldARC.Kernel.HomKunneth` |
| `IntegralARC.Kernel.HomTransfer` | `FiniteFieldARC.Kernel.HomTransfer` |
| `IntegralARC.Kernel.IdempotentCorner` | `FiniteFieldARC.Kernel.IdempotentCorner` |
| `IntegralARC.Kernel.KProjExt` | `FiniteFieldARC.Kernel.KProjExt` |
| `IntegralARC.Kernel.KroneckerDiag` | `FiniteFieldARC.Kernel.KroneckerDiag` |
| `IntegralARC.Kernel.KroneckerLeftTest` | `FiniteFieldARC.Kernel.KroneckerLeftTest` |
| `IntegralARC.Kernel.KroneckerMarkRes` | `FiniteFieldARC.Kernel.KroneckerMarkRes` |
| `IntegralARC.Kernel.KunnethTensor` | `FiniteFieldARC.Kernel.KunnethTensor` |
| `IntegralARC.Kernel.LeftActionBimodule` | `FiniteFieldARC.Kernel.LeftActionBimodule` |
| `IntegralARC.Kernel.MarkCorner` | `FiniteFieldARC.Kernel.MarkCorner` |
| `IntegralARC.Kernel.RegradeBimodule` | `FiniteFieldARC.Kernel.RegradeBimodule` |
| `IntegralARC.Kernel.RetractTensor` | `FiniteFieldARC.Kernel.RetractTensor` |
| `IntegralARC.Kernel.RightTestKill` | `FiniteFieldARC.Kernel.RightTestKill` |
| `IntegralARC.Kernel.RightTestStab` | `FiniteFieldARC.Kernel.RightTestStab` |
| `IntegralARC.Kernel.ShiftKernel` | `FiniteFieldARC.Kernel.ShiftKernel` |
| `IntegralARC.Kernel.StabConditions` | `FiniteFieldARC.Kernel.StabConditions` |
| `IntegralARC.Kernel.StabData` | `FiniteFieldARC.Kernel.StabData` |
| `IntegralARC.Kernel.OrbitRefutation` | Ordinary ARC consequences from `FiniteFieldARC.Kernel.StabEndpoint`, `FiniteFieldARC.Kernel.StabConditions` and `FiniteFieldARC.Kernel.PairEndpoint` (the latter at `05a0b3ca6`) |
| `IntegralARC.Kernel.StabEndpoint` | `FiniteFieldARC.Kernel.StabEndpoint` |
| `IntegralARC.Kernel.StabOrbit` | `FiniteFieldARC.Kernel.StabOrbit` |
| `IntegralARC.Kernel.StabReturn` | `FiniteFieldARC.Kernel.StabReturn` |
| `IntegralARC.Kernel.StabTestKill` | `FiniteFieldARC.Kernel.StabTestKill` |
| `IntegralARC.Kernel.VertexCharacter` | `FiniteFieldARC.Kernel.VertexCharacter` |
| `IntegralARC.Kernel.VertexFiltration` | `FiniteFieldARC.Kernel.VertexFiltration` |
| `IntegralARC.Lift.PathAlgebraMap` | `FiniteFieldARC.Lift.PathAlgebraMap` |
| `IntegralARC.Lift.QuiverDiagonalGraded` | `FiniteFieldARC.Lift.QuiverDiagonalGraded` |
| `IntegralARC.Lift.QuiverRepresentation` | `FiniteFieldARC.Lift.QuiverRepresentation` |
| `IntegralARC.Kernel.BlockHomotopy` | `FiniteFieldARC.Kernel.BlockHomotopy` |
| `IntegralARC.Kernel.BlockPaths` | `FiniteFieldARC.Kernel.BlockPaths` |
| `IntegralARC.Kernel.CoindAcyclic` | `FiniteFieldARC.Kernel.CoindAcyclic` |
| `IntegralARC.Kernel.Coinduced` | `FiniteFieldARC.Kernel.Coinduced` |
| `IntegralARC.Kernel.InverseBlocks` | `FiniteFieldARC.Kernel.InverseBlocks` |
| `IntegralARC.Kernel.MapBoundary` | `FiniteFieldARC.Kernel.MapBoundary` |
| `IntegralARC.Kernel.MatrixBlocks` | `FiniteFieldARC.Kernel.MatrixBlocks` |
| `IntegralARC.Kernel.MatrixBlocksCoherence` | `FiniteFieldARC.Kernel.MatrixBlocksCoherence` |
| `IntegralARC.Kernel.MatrixBlocksExtend` | `FiniteFieldARC.Kernel.MatrixBlocksExtend` |
| `IntegralARC.Kernel.MatrixCone` | `FiniteFieldARC.Kernel.MatrixCone` |
| `IntegralARC.Kernel.ModuleExtension` | `FiniteFieldARC.Kernel.ModuleExtension` |
| `IntegralARC.Kernel.ProjectiveClosedMap` | `FiniteFieldARC.Kernel.ProjectiveClosedMap` |

(Note: `IntegralARC.Kernel.StrictStab` is original to `IntegralARC`, extending `StabOrbitData` with scalar-endomorphism preservation through stabilization and shift to a strict returning orbit.)

### Additional `Kernel` and `Lift` localization/pair-kernel closure (M4a)

The remaining modules below derive from `FiniteFieldARC` at `05a0b3ca6`.

| `IntegralARC` module | Origin in `formalization/finite_field_arc/` |
| --- | --- |
| `IntegralARC.Kernel.BimoduleResolution` | `FiniteFieldARC.Kernel.BimoduleResolution` |
| `IntegralARC.Kernel.BlockLists` | `FiniteFieldARC.Kernel.BlockLists` |
| `IntegralARC.Kernel.ChartCorner` | `FiniteFieldARC.Kernel.ChartCorner` |
| `IntegralARC.Kernel.ChartLift` | `FiniteFieldARC.Kernel.ChartLift` |
| `IntegralARC.Kernel.ChartSplit` | `FiniteFieldARC.Kernel.ChartSplit` |
| `IntegralARC.Kernel.ColRep` | `FiniteFieldARC.Kernel.ColRep` |
| `IntegralARC.Kernel.ColumnGraph` | `FiniteFieldARC.Kernel.ColumnGraph` |
| `IntegralARC.Kernel.ColumnProjective` | `FiniteFieldARC.Kernel.ColumnProjective` |
| `IntegralARC.Kernel.ColumnRestrict` | `FiniteFieldARC.Kernel.ColumnRestrict` |
| `IntegralARC.Kernel.ColumnUnit` | `FiniteFieldARC.Kernel.ColumnUnit` |
| `IntegralARC.Kernel.CompactLocalization` | `FiniteFieldARC.Kernel.CompactLocalization` |
| `IntegralARC.Kernel.CompactSplit` | `FiniteFieldARC.Kernel.CompactSplit` |
| `IntegralARC.Kernel.ConeMaps` | `FiniteFieldARC.Kernel.ConeMaps` |
| `IntegralARC.Kernel.ConeValues` | `FiniteFieldARC.Kernel.ConeValues` |
| `IntegralARC.Kernel.ConjugateKernel` | `FiniteFieldARC.Kernel.ConjugateKernel` |
| `IntegralARC.Kernel.CounitCriterion` | `FiniteFieldARC.Kernel.CounitCriterion` |
| `IntegralARC.Kernel.Env` | `FiniteFieldARC.Kernel.Env` |
| `IntegralARC.Kernel.EvaluationLeft` | `FiniteFieldARC.Kernel.EvaluationLeft` |
| `IntegralARC.Kernel.GraphAction` | `FiniteFieldARC.Kernel.GraphAction` |
| `IntegralARC.Kernel.GraphCharts` | `FiniteFieldARC.Kernel.GraphCharts` |
| `IntegralARC.Kernel.GraphCoordinates` | `FiniteFieldARC.Kernel.GraphCoordinates` |
| `IntegralARC.Kernel.GraphCorners` | `FiniteFieldARC.Kernel.GraphCorners` |
| `IntegralARC.Kernel.GraphLift` | `FiniteFieldARC.Kernel.GraphLift` |
| `IntegralARC.Kernel.GraphLocalMarks` | `FiniteFieldARC.Kernel.GraphLocalMarks` |
| `IntegralARC.Kernel.HomologicalEpiComp` | `FiniteFieldARC.Kernel.HomologicalEpiComp` |
| `IntegralARC.Kernel.HomologicalEpiRegular` | `FiniteFieldARC.Kernel.HomologicalEpiRegular` |
| `IntegralARC.Kernel.HomologicalEpiRestriction` | `FiniteFieldARC.Kernel.HomologicalEpiRestriction` |
| `IntegralARC.Kernel.HonestBimoduleLift` | `FiniteFieldARC.Kernel.HonestBimoduleLift` |
| `IntegralARC.Kernel.HonestLift` | `FiniteFieldARC.Kernel.HonestLift` |
| `IntegralARC.Kernel.InducedLeft` | `FiniteFieldARC.Kernel.InducedLeft` |
| `IntegralARC.Kernel.ListColumn` | `FiniteFieldARC.Kernel.ListColumn` |
| `IntegralARC.Kernel.ListCounit` | `FiniteFieldARC.Kernel.ListCounit` |
| `IntegralARC.Kernel.ListKernel` | `FiniteFieldARC.Kernel.ListKernel` |
| `IntegralARC.Kernel.ListModel` | `FiniteFieldARC.Kernel.ListModel` |
| `IntegralARC.Kernel.ListModelInv` | `FiniteFieldARC.Kernel.ListModelInv` |
| `IntegralARC.Kernel.ListModelMap` | `FiniteFieldARC.Kernel.ListModelMap` |
| `IntegralARC.Kernel.LocalRestrict` | `FiniteFieldARC.Kernel.LocalRestrict` |
| `IntegralARC.Kernel.LocalizeMatrix` | `FiniteFieldARC.Kernel.LocalizeMatrix` |
| `IntegralARC.Kernel.LocalizeUnit` | `FiniteFieldARC.Kernel.LocalizeUnit` |
| `IntegralARC.Kernel.LocalizeUniversal` | `FiniteFieldARC.Kernel.LocalizeUniversal` |
| `IntegralARC.Kernel.LoopColumn` | `FiniteFieldARC.Kernel.LoopColumn` |
| `IntegralARC.Kernel.LoopTests` | `FiniteFieldARC.Kernel.LoopTests` |
| `IntegralARC.Kernel.LoopTransfer` | `FiniteFieldARC.Kernel.LoopTransfer` |
| `IntegralARC.Kernel.MatrixBlockHomotopy` | `FiniteFieldARC.Kernel.MatrixBlockHomotopy` |
| `IntegralARC.Kernel.MatrixBlocksEpi` | `FiniteFieldARC.Kernel.MatrixBlocksEpi` |
| `IntegralARC.Kernel.MatrixBlocksNull` | `FiniteFieldARC.Kernel.MatrixBlocksNull` |
| `IntegralARC.Kernel.MatrixMorita` | `FiniteFieldARC.Kernel.MatrixMorita` |
| `IntegralARC.Kernel.MatrixQI` | `FiniteFieldARC.Kernel.MatrixQI` |
| `IntegralARC.Kernel.MatrixRep` | `FiniteFieldARC.Kernel.MatrixRep` |
| `IntegralARC.Kernel.MoritaUnit` | `FiniteFieldARC.Kernel.MoritaUnit` |
| `IntegralARC.Kernel.NilpotentContraction` | `FiniteFieldARC.Kernel.NilpotentContraction` |
| `IntegralARC.Kernel.NonpositiveBlocks` | `FiniteFieldARC.Kernel.NonpositiveBlocks` |
| `IntegralARC.Kernel.PairComposition` | `FiniteFieldARC.Kernel.PairComposition` |
| `IntegralARC.Kernel.PairEndpoint` | `FiniteFieldARC.Kernel.PairEndpoint` |
| `IntegralARC.Kernel.PairKernel` | `FiniteFieldARC.Kernel.PairKernel` |
| `IntegralARC.Kernel.PathMatrix` | `FiniteFieldARC.Kernel.PathMatrix` |
| `IntegralARC.Kernel.ProjectiveComposition` | `FiniteFieldARC.Kernel.ProjectiveComposition` |
| `IntegralARC.Kernel.ProjectiveRestriction` | `FiniteFieldARC.Kernel.ProjectiveRestriction` |
| `IntegralARC.Kernel.QuotientAdjHom` | `FiniteFieldARC.Kernel.QuotientAdjHom` |
| `IntegralARC.Kernel.RegradeConditions` | `FiniteFieldARC.Kernel.RegradeConditions` |
| `IntegralARC.Kernel.RegradeEquivalence` | `FiniteFieldARC.Kernel.RegradeEquivalence` |
| `IntegralARC.Kernel.RegradeTensor` | `FiniteFieldARC.Kernel.RegradeTensor` |
| `IntegralARC.Kernel.RegularUnit` | `FiniteFieldARC.Kernel.RegularUnit` |
| `IntegralARC.Kernel.RestrictLocal` | `FiniteFieldARC.Kernel.RestrictLocal` |
| `IntegralARC.Kernel.RowChart` | `FiniteFieldARC.Kernel.RowChart` |
| `IntegralARC.Kernel.RowModule` | `FiniteFieldARC.Kernel.RowModule` |
| `IntegralARC.Kernel.RowNullHom` | `FiniteFieldARC.Kernel.RowNullHom` |
| `IntegralARC.Kernel.RowsOver` | `FiniteFieldARC.Kernel.RowsOver` |
| `IntegralARC.Kernel.SelfCorner` | `FiniteFieldARC.Kernel.SelfCorner` |
| `IntegralARC.Kernel.SemifreeLift` | `FiniteFieldARC.Kernel.SemifreeLift` |
| `IntegralARC.Kernel.StrictUnit` | `FiniteFieldARC.Kernel.StrictUnit` |
| `IntegralARC.Kernel.TensorQuasiIso` | `FiniteFieldARC.Kernel.TensorQuasiIso` |
| `IntegralARC.Kernel.TestCones` | `FiniteFieldARC.Kernel.TestCones` |
| `IntegralARC.Kernel.TopCohomology` | `FiniteFieldARC.Kernel.TopCohomology` |
| `IntegralARC.Kernel.Transpose` | `FiniteFieldARC.Kernel.Transpose` |
| `IntegralARC.Kernel.TwistCol` | `FiniteFieldARC.Kernel.TwistCol` |
| `IntegralARC.Kernel.UnitCone` | `FiniteFieldARC.Kernel.UnitCone` |
| `IntegralARC.Kernel.UnitDensity` | `FiniteFieldARC.Kernel.UnitDensity` |
| `IntegralARC.Kernel.WeightedProjective` | `FiniteFieldARC.Kernel.WeightedProjective` |
| `IntegralARC.Lift.RegradeBaseChange` | `FiniteFieldARC.Lift.RegradeBaseChange` |

Additional 5-file transitive closure for opposite quiver presentations and ordered weights (source commit `7bdc12cab`, namespace `FiniteFieldARC` → `IntegralARC` only):

| `IntegralARC` module | Origin in `formalization/finite_field_arc/` |
| --- | --- |
| `IntegralARC.Kernel.AntiLocalization` | `FiniteFieldARC.Kernel.AntiLocalization` |
| `IntegralARC.Kernel.KoszulOpposite` | `FiniteFieldARC.Kernel.KoszulOpposite` |
| `IntegralARC.Kernel.OppositePresentation` | `FiniteFieldARC.Kernel.OppositePresentation` |
| `IntegralARC.Kernel.OppositeQuiver` | `FiniteFieldARC.Kernel.OppositeQuiver` |
| `IntegralARC.Kernel.OrderedWeights` | `FiniteFieldARC.Kernel.OrderedWeights` |
