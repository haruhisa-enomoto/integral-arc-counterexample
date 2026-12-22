/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.Fibres
public import IntegralARC.Crossing.HomDescent

/-! # Derived Hom between crossing graph modules over any commutative ring

Proposition 4.7 follows from the field calculation in `Crossing.Fibres`.
Resolve the source by a finite vertex-cell module. The complex of graded
maps then computes derived Hom after every base change. Apply the two
descent theorems in `Crossing.HomDescent` to vanishing and to the cycle
represented by the resolution map.

The returning orbit needs only the field calculation.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TauCeti TauCeti.PathAlgebra MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Kernel hiding GradedComplex
open IntegralARC.Lift IntegralARC.Line IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.Env IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
open IntegralARC.BaseChange
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

attribute [local instance 10000] altAlgModHigh altModModHigh

private lemma crossingHom_vanishing (R : Type) [CommRing R] (i j : ℕ) (l : ℤ)
    (h : ∀ (k : Type) [Field k],
      Subsingleton ((toDerivedCategory' (baseChangeDGA k (crossingFD ℤ).toDGA)).obj
          (baseChangeDGMod k (crossingGraphMod ℤ i)) ⟶
        ((toDerivedCategory' (baseChangeDGA k (crossingFD ℤ).toDGA)).obj
          (baseChangeDGMod k (crossingGraphMod ℤ j)))⟦l⟧)) :
    Subsingleton ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R i) ⟶
      ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R j))⟦l⟧) := by
  obtain ⟨P, q, hP, hq⟩ := exists_crossingGraphRes i
  obtain ⟨_, _, _, hJ⟩ := crossingGraphMod_free_finite_int j
  apply (crossingDerivedHomEquivBC R i j l).subsingleton_congr.mpr
  apply subsingleton_hom_of_iso (crossingGraphResIso R hP q hq) (Iso.refl _)
  apply bcDerivedHom_subsingleton_of_zmod (crossingFD ℤ) hP hJ l _ R
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  exact subsingleton_hom_of_iso (crossingGraphResIso (ZMod p) hP q hq).symm (Iso.refl _)
    (h (ZMod p))

/-- **Proposition 4.7 (`negative`), off-diagonal**: over any commutative ring `R`,
`RHom_B(U_i, U_j) = 0` for `i ≠ j`. -/
theorem crossingGraphMod_hom_subsingleton_ne (R : Type) [CommRing R]
    (i j : ℕ) (hij : i ≠ j) (l : ℤ) :
    Subsingleton ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R i) ⟶
      ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R j))⟦l⟧) := by
  exact crossingHom_vanishing R i j l fun k _ ↦ (crossingGraphMod_bc_field_props k).1 i j hij l

/-- **Proposition 4.7 (`negative`), diagonal vanishing**: over any commutative ring `R`,
`Hom_{D(B)}(U_i, U_i⟦l⟧) = 0` for all `l ∉ {0, -1}`. -/
theorem crossingGraphMod_hom_subsingleton_diag (R : Type) [CommRing R]
    (i : ℕ) (l : ℤ) (hl0 : l ≠ 0) (hl1 : l ≠ -1) :
    Subsingleton ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R i) ⟶
      ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R i))⟦l⟧) := by
  exact crossingHom_vanishing R i i l fun k _ ↦ (crossingGraphMod_bc_field_props k).2.1 i l hl0 hl1

/-- **Proposition 4.7 (`negative`), scalar endomorphisms**: over any commutative ring `R`,
the scalar multiplication map `R → End_{D(B)}(U_i)` is bijective. -/
theorem crossingGraphMod_scalarEnd_bijective (R : Type) [CommRing R] (i : ℕ) :
    Function.Bijective (fun c : R ↦
      (toDerivedCategory' (crossingFD R).toDGA).map (dgSmulR R c (crossingGraphMod R i))) := by
  let Bz := (crossingFD ℤ).toDGA
  let U := crossingGraphMod ℤ i
  obtain ⟨P, q, hP, hq⟩ := exists_crossingGraphRes i
  obtain ⟨_, _, _, hU⟩ := crossingGraphMod_free_finite_int i
  -- Precomposition with the resolution identifies scalars on U with multiples of q.
  have viaResolution (S : Type) [CommRing S] :
      Function.Bijective (fun c : S ↦ (toDerivedCategory' (baseChangeDGA S Bz)).map
        (dgSmulR S c (baseChangeDGMod S U))) ↔
      Function.Bijective (fun c : S ↦
        (toDerivedCategory' (baseChangeDGA S Bz)).map (baseChangeDGModMap S q) ≫
        (toDerivedCategory' (baseChangeDGA S Bz)).map (dgSmulR S c (baseChangeDGMod S U))) := by
    let e := Iso.homCongr (crossingGraphResIso S hP q hq).symm
      (Iso.refl ((toDerivedCategory' (baseChangeDGA S Bz)).obj (baseChangeDGMod S U)))
    rw [← Function.Bijective.of_comp_iff' e.bijective]
    simp only [Function.comp_def, e, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id]
    rfl
  rw [crossingScalarEnd_iff, viaResolution]
  apply bcDerivedHom_bijective_of_zmod hP hU q R
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  exact (viaResolution (ZMod p)).mp ((crossingGraphMod_bc_field_props (ZMod p)).2.2.1 i)

/-- Over any nontrivial commutative ring `R`, `End_{D(B)}(U_i)` is nontrivial. -/
theorem crossingGraphMod_end_nontrivial (R : Type) [CommRing R] [Nontrivial R] (i : ℕ) :
    Nontrivial ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R i) ⟶
      (toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R i)) :=
  (crossingGraphMod_scalarEnd_bijective R i).1.nontrivial

end IntegralARC.Crossing
