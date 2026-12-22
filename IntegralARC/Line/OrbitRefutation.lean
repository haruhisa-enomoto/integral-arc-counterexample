module

public import IntegralARC.Line.IntegralLineBaseChange
public import IntegralARC.Line.IntegralReturningOrbit
public import IntegralARC.BaseChange.IntegralBaseChange

/-! # Ordinary counterexamples under the weaker degree gap

A returning orbit already gives nonprojectivity and the two Ext
vanishings. This consequence needs neither strict separation nor
scalar derived endomorphisms. It is independent of the passage through
the stable character and the rank-one augmentation in Theorem A.
-/

@[expose] public noncomputable section

namespace IntegralARC.Line

open CategoryTheory CategoryTheory.Abelian
open DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
open IntegralARC.BaseChange IntegralARC.Lift

universe u

/-- **Main integral DG bridge to `CommRingRefutation.{u}`.**
Given a single DG `ℤ`-algebra `T` supported in `[-d, 0]` and a right DG `T`-module `M` supported in
`[-d, 0]`, both finitely generated and free over `ℤ`, if the rational fiber and each prime
characteristic fiber are nonprojective, and each prime characteristic fiber has vanishing
positive self-Ext and regular-coefficient Ext,
then `CommRingRefutation.{u}` holds in every universe `u` (and hence `FiniteFieldRefutation.{u}`). -/
theorem commRingRefutation_of_integral_dg_witness
    (T : DifferentialGradedAlgebra.{0, 0} ℤ) (d : ℕ) [IsSupportedIn T d]
    [Module.Free ℤ T.A] [Module.Finite ℤ T.A]
    (M : DifferentialGradedModule.{0, 0, 0} T) [LineAlg.IsSupportedInMod M d]
    [Module.Free ℤ M.M] [Module.Finite ℤ M.M]
    (hnp_rat : ¬ Module.Projective (LineAlg (baseChangeDGA ℚ T) d)
      (LineAlg.ofDG (T := baseChangeDGA ℚ T) (d := d) (baseChangeDGMod ℚ M)))
    (hnp_zmod : ∀ (p : ℕ) [Fact p.Prime],
      ¬ Module.Projective (LineAlg (baseChangeDGA (ZMod p) T) d)
        (LineAlg.ofDG (T := baseChangeDGA (ZMod p) T) (d := d) (baseChangeDGMod (ZMod p) M)))
    (hext : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ),
      let Γp := LineAlg (baseChangeDGA (ZMod p) T) d
      let Mp := LineAlg.ofDG (T := baseChangeDGA (ZMod p) T) (d := d) (baseChangeDGMod (ZMod p) M)
      Subsingleton (Ext.{0} Mp Mp (n + 1)) ∧
        Subsingleton (Ext.{0} Mp (ModuleCat.of Γp Γp) (n + 1))) :
    CommRingRefutation.{u} := by
  have ⟨hΓfin, hΓfree⟩ := lineAlg_finite_free_int T d
  have ⟨hMfin, hMfree⟩ := ofDG_finite_free_int d M
  have _ : Module.Finite ℤ (AsRing (LineAlg T d)) := hΓfin
  have _ : Module.Free ℤ (AsRing (LineAlg T d)) := hΓfree
  have _ : Module.Finite ℤ (AsLineMod d M) := hMfin
  have _ : Module.Free ℤ (AsLineMod d M) := hMfree
  have transport (k : Type) [CommRing k]
      (hnp : ¬ Module.Projective (LineAlg (baseChangeDGA k T) d)
        (LineAlg.ofDG (T := baseChangeDGA k T) (d := d) (baseChangeDGMod k M))) :
      ¬ Module.Projective (BaseAlg k (AsRing (LineAlg T d)))
        (BaseMod k (AsRing (LineAlg T d)) (AsLineMod d M)) := by
    let e := (baseAlgLineAlgEquiv k T d).toRingEquiv
    let f := baseModOfDGAddEquiv k d M
    exact fun hproj ↦ hnp ((projective_iff_of_ringEquiv e f
      (baseModOfDGAddEquiv_map_smul k d M)).mp hproj)
  refine commRingRefutation_of_integral_witness (AsRing (LineAlg T d)) (AsLineMod d M)
    (transport ℚ hnp_rat) (fun p _ ↦ transport (ZMod p) (hnp_zmod p)) ?_
  intro p _ n
  let e := (baseAlgLineAlgEquiv (ZMod p) T d).toRingEquiv
  let f := baseModOfDGAddEquiv (ZMod p) d M
  have hf := baseModOfDGAddEquiv_map_smul (ZMod p) d M
  exact ⟨(ext_subsingleton_iff_of_ringEquiv e f hf f hf (n + 1)).mpr (hext p n).1,
    (ext_subsingleton_iff_of_ringEquiv e f hf e.toAddEquiv (fun a b ↦ e.map_mul a b) (n + 1)).mpr
      (hext p n).2⟩

/-- A common integral DG line with degree-gap presentations over the prime fields
gives an Auslander–Reiten counterexample over every nontrivial commutative base. -/
theorem commRingRefutation_of_primeField_orbits
    (T : DifferentialGradedAlgebra.{0, 0} ℤ) (d : ℕ) [IsSupportedIn T d]
    [Module.Free ℤ T.A] [Module.Finite ℤ T.A]
    (M : DifferentialGradedModule.{0, 0, 0} T) [LineAlg.IsSupportedInMod M d]
    [Module.Free ℤ M.M] [Module.Finite ℤ M.M]
    (rational : Nonempty (DegreeGapPresentation ℚ d (LineAlg (baseChangeDGA ℚ T) d)
      (LineAlg.ofDG (d := d) (baseChangeDGMod ℚ M))))
    (prime : ∀ (p : ℕ) [Fact p.Prime],
      Nonempty (DegreeGapPresentation (ZMod p) d (LineAlg (baseChangeDGA (ZMod p) T) d)
        (LineAlg.ofDG (d := d) (baseChangeDGMod (ZMod p) M)))) :
    CommRingRefutation.{u} :=
  commRingRefutation_of_integral_dg_witness T d M rational.some.arc_conditions.1
    (fun p _ ↦ (prime p).some.arc_conditions.1) (fun p _ ↦ (prime p).some.arc_conditions.2)

/-- **The refutation from an integral returning kernel.** -/
theorem IntegralReturningOrbit.commRingRefutation (I : IntegralReturningOrbit) :
    CommRingRefutation.{u} := by
  let := isSupportedInMod_inflate ℤ (homDualBimodule I.T) I.P (d := I.d)
  have hP := hasFiniteVertexCell_free_finite_bounded I.D I.markCell
  have e : AddCommGroup.toIntModule I.P.M = I.P.module := Subsingleton.elim _ _
  have h1 : @Module.Free ℤ I.P.M _ _ (AddCommGroup.toIntModule _) := by
    rw [e]; exact hP.1
  have h2 : @Module.Finite ℤ I.P.M _ _ (AddCommGroup.toIntModule _) := by
    rw [e]; exact hP.2.1
  have : Module.Free ℤ (SquareZeroExt.inflate I.D.toDGA (homDualBimodule I.T) I.P).M := h1
  have : Module.Finite ℤ (SquareZeroExt.inflate I.D.toDGA (homDualBimodule I.T) I.P).M := h2
  exact commRingRefutation_of_primeField_orbits
    (squareZeroExt I.D.toDGA (homDualBimodule I.T)) I.d
    (SquareZeroExt.inflate I.D.toDGA (homDualBimodule I.T) I.P)
    (I.presentation ℚ I.rational) (fun p _ ↦ I.presentation (ZMod p) (I.prime p))

end IntegralARC.Line
