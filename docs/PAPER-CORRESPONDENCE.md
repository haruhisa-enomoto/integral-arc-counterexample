# Correspondence with the paper

The [version table](MANUSCRIPT.md) matches the four targets to
[hexagon:2612.03817v1](https://hexagonmath.org/2612.03817v1). In particular, the symmetric
application is Theorem C in the preprint. The detailed table below uses
the **17 December draft** throughout, as do the Lean docstrings.

Names are relative to the namespace `IntegralARC`. The last column gives the main Lean
construction or result for that row. The four compared declarations are
in [Challenge](../Challenge.lean) and [Solution](../Solution.lean).
See also the [proof guide](proofs/proof-route.md).

| 17 December draft | Status | Lean |
| --- | --- | --- |
| Theorem A | proved | `Challenge.integralAugmentedRefutation` |
| Corollary B | proved | `Challenge.symmetricTachikawaRefutation` |
| Introduction, commutative rings | proved | `Challenge.commRingRefutation` |
| Introduction, finite fields | proved | `Challenge.finiteFieldRefutation` |
| Theorem C | not formalized | — |
| Setting 2.1 | formalized | `Line.IntegralReturningOrbit`, `Line.StrictIntegralReturningOrbit` |
| Theorem 2.2 | formalized | `Line.DegreeGapOrbitData.degreeGapOrbit_arc_counterexample`, `Line.stableHomEquivDerived`, `Line.unit_stableEnd_bijective_of_degreeGap` |
| Corollary 2.3 | formalized | `Line.DegreeGapOrbitData.ofReturningAdjunction` |
| 2.4–2.8 | formalized | `Line.LineAlg`, `Line.extComparisonHolds_of_ext_one_acyclic`, `Line.squareZeroExt` |
| Lemma 2.9 | formalized | `BaseChange.Grading.decomposition`, `Line.baseAlgLineAlgEquiv`, `Line.baseModOfDGAddEquiv_map_smul` |
| Lemma 2.10 | formalized | `BaseChange.homBaseChange_of_ext_one`, `BaseChange.ext_int_of_zmod`, `BaseChange.ext_baseMod_of_int` |
| Construction 3.1 | formalized | `ProjectiveLine.p1DiagFD`, `ProjectiveLine.p1PinFD`, `ProjectiveLine.p1Data` |
| Lemma 3.2 | not used | the Lean proof gives explicit bimodule maps |
| 3.3, 3.4 | formalized | `ProjectiveLine.graphModDiag`, `ProjectiveLine.graphModPin`, `ProjectiveLine.p1Data` |
| Proposition 3.5 | formalized | `ProjectiveLine.p1VarSDR`, `ProjectiveLine.graphModPin_hom_subsingleton_ne`, `ProjectiveLine.graphModPin_scalarEnd_bijective` |
| Definition 3.6 | formalized | `ProjectiveLine.p1LocU`, `ProjectiveLine.p1LocV` |
| Construction 3.7 | formalized | `ProjectiveLine.p1SuccHom`, `ProjectiveLine.p1SuccBim` |
| Lemma 3.8 | formalized | `ProjectiveLine.p1Succ_rHom_graph_iso` |
| Proposition 3.9 | formalized | `Crossing.successor_predecessor`, `Crossing.predecessor_successor`, `Crossing.p1SuccEquiv` |
| Construction 4.1, Lemma 4.2 | formalized | `PuncturedSquare.puncturedSquareFD`, `PuncturedSquare.psGraphMod_hom_subsingleton_ne`, `PuncturedSquare.psOmegaRes_bijective` |
| Lemma 4.3 | formalized | `PuncturedSquare.psSuccBim_isIso_counit_and_unit`, `PuncturedSquare.psSucc_rHom_psGraph_iso` |
| 4.4–4.6 | formalized | `Crossing.p1DiagResData`, `Crossing.p1ConeData`, `Crossing.crossingKHomIsoSixTermCone`, `Crossing.crossingFD` |
| Proposition 4.7 | formalized | `Crossing.crossingGraphMod_hom_subsingleton_ne`, `Crossing.crossingGraphMod_hom_subsingleton_diag`, `Crossing.crossingGraphMod_scalarEnd_bijective`, `Crossing.crossingGraphMod_end_nontrivial` |
| Proposition 4.8 | formalized in the form needed | `Crossing.P1SuccEquiv.crossingPairKernel`, `Crossing.crossingSucc_rHom_graph_iso` |
| Proposition 4.9 | formalized | `Kernel.PairKernel.exists_strictIntegralReturningOrbit`, `Crossing.P1SuccEquiv.exists_strictOrbit`, `exists_strictIntegralReturningOrbit` |
| Theorem 4.10 | formalized except the growth of the Betti numbers | `Line.StrictIntegralReturningOrbit.exists_integral_infiniteGrade` (inside its proof) |
| Theorem 5.1 | formalized | `Endomorphism.CornerE.ext_coind_of_corner`, `Endomorphism.CornerE.infiniteGrade_of_idemE_smul_zero` |
| Proposition 5.2 | formalized | `Endomorphism.exists_infiniteGrade_augmentation` |
| Theorem 5.3 | finite free case with the augmentation line and idempotent 1 | `Endomorphism.Wedge.hasExceptionalModule_of_infiniteGrade` |
| Lemma 5.4 | augmentation-line case | `Endomorphism.WedgeAlg.Outer.adj`, `Endomorphism.WedgeAlg.ArmSquare.shortExact`, `Endomorphism.WedgeAlg.wedge_ext_succ_bijective`, `Endomorphism.WedgeAlg.arm₁Ext_zero_bijective` |
| Lemma 5.5 | bypassed by a pushout | `Endomorphism.Wedge.presentation_shortExact`, `Endomorphism.PushoutExt.ext_succ` |
| Theorem 5.6 | formalized | `Endomorphism.integralAugmentedRefutation_of_scalar_module`, `Endomorphism.Wedge.integralAugmentedRefutation_of_integral_infiniteGrade` |
| Corollary 6.1 | not formalized | — |
| Lemma 6.2 | formalized | `Applications.SymTrivExt.isSymmetricIntAlgebra`, `Applications.TildeMod.ext_succ_iff`, `Applications.symTrivExt_ext_succ_iff` |
| Proposition 6.3 | formalized | `Applications.tachikawaOne_of_symmetric_selfOrthogonal` |
| Corollary 6.4 | formalized | `Applications.symmetricTachikawaRefutation_of_integralAugmented` |
| Theorem 6.5 | not formalized | — |
| Appendix A | formalized | `Lift.exists_finiteVertexCell_twoSided_lift`, `Kernel.PairKernel` |

## Differences in the compared statements

1. **Sides.** The paper uses right modules. The Lean statements use left modules. So the ring `Δ` in
   Lean corresponds to the opposite of the ring in the paper. In Corollary B the ring `Γ` in Lean is
   isomorphic to the opposite of the endomorphism ring of the left module `Σ ⊕ S`.
2. **Universes.** `Δ`, `Σ` and `Γ` are in `Type`. The ring `R` and the field `k` are in an arbitrary
   universe, and the modules are in the same universe.
3. **Theorem A.** The module `S_R` is the abelian group `R` on which `R ⊗ Δ` acts through the
   augmentation. The statement `End(S_R) ≃ R` is the existence of a ring isomorphism. The statement
   also lists that `S_R` is not projective, which follows from the projective dimension.
4. **Corollary B.** In the paper, `Σ` is the trivial extension of the ring `Δ` of Theorem A. The Lean
   statement asserts the existence of a symmetric `Σ` with the listed properties.
   The proof constructs the trivial extension from Theorem A and uses the
   opposite endomorphism ring as explained in item 1. In the notation
   of Hexagon v1, Theorem 6.6 also states symmetry after every base change
   and positive Ext vanishing into the symmetric regular module. The Lean
   target specifies symmetry over ℤ and positive self-Ext vanishing after
   every nonzero commutative base change.
5. **Infinite dominant dimension.** The paper asks that all terms of the minimal injective resolution
   are projective. Lean asks for an exact sequence `0 → B → I₀ → I₁ → ⋯` whose terms are finitely
   generated, projective and injective. For finite-dimensional algebras the two conditions agree,
   because the minimal resolution is a direct summand of every injective resolution. This
   equivalence is not part of the formal statement.
6. **Two more statements.** `CommRingRefutation` and `FiniteFieldRefutation` are consequences of
   Theorem A which the paper states in its introduction.

## Draft statements outside the formalization

- Theorem C (= Theorem 6.5) on orders and the Cohen–Macaulay Nakayama conjecture
- Corollary 6.1 on modules of projective dimension `1, 2, …`
- the quadratic growth of the Betti numbers in Theorem 4.10
- the remarks in the introduction on other conjectures, except as stated above.
