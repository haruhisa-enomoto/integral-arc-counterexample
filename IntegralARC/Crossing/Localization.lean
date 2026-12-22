/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.Algebra
public import IntegralARC.PuncturedSquare.Localization

/-! # Drinfeld DG localizations `𝒰_B` and `𝒱_B` on the crossing algebra `B`

Over any commutative ring `R : Type`, pushes the Drinfeld test families `psTestsU R` and
`psTestsV R` forward from the punctured square `C = puncturedSquareFD R` to the crossing DG
algebra `B = crossingFD R` along the canonical inclusion `crossingInclC R : C → B` (matching
vertex idempotents via `crossingToPS.symm`).

Main results:
1. `crossingTestsU`, `crossingTestsV`, `crossingLocU`, `crossingLocV`, `crossingLocUHom`,
   `crossingLocVHom`, `crossingLocUVHom`, and the functorial maps
   `crossingLocUInclC : psLocU R → crossingLocU R`,
   `crossingLocVInclC : psLocV R → crossingLocV R`.
2. `isHomologicalEpi_crossingLocUHom`, `isHomologicalEpi_crossingLocVHom`, and two-sided
   `CompactLocalization` instances (`crossingLocUHom_compactLocalization`,
   `crossingLocUHom_compactLocalization_opp`, `crossingLocVHom_compactLocalization`,
   `crossingLocVHom_compactLocalization_opp`).
3. General locality transfer from `restrictScalars (crossingInclC R) Y` to `Y`, and locality of
   the crossing graph modules `crossingGraphMod R n` (`U_n`) for `𝒰_B` and
   `crossingGraphMod R (n + 1)` for `𝒱_B`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  MulOpposite IntegralARC.Lift IntegralARC.Kernel IntegralARC.PuncturedSquare
open scoped BigOperators

attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

/-! ## Section 1: Test families, localized DG algebras, and `CompactLocalization` -/

section Localizations

variable (R : Type) [CommRing R]

/-- The inclusion `crossingInclC R : C → B` sends vertex idempotent `i` to `crossingToPS.symm i`. -/
lemma crossingInclC_idem (i : Fin (puncturedSquareFD R).numVertices) :
    (crossingInclC R).toAlgebraHom ((puncturedSquareFD R).idem i) =
      (crossingFD R).idem (crossingToPS.symm i : Fin (crossingFD R).numVertices) :=
  congrArg (fun k : Fin 64 ↦ (⟨(puncturedSquareFD R).idem k, 0⟩ : (crossingDGA R).A))
    (crossingToPS.apply_symm_apply (i : Fin 64)).symm

/-- The 160 Drinfeld tests defining `𝒰_B` on `crossingFD R`. -/
def crossingTestsU (k : (Fin 10 × Fin 8) ⊕ (Fin 8 × Fin 10)) :
    FDDrinfeldTest (crossingFD R) :=
  (psTestsU R k).map (crossingInclC R)
    (fun i ↦ crossingToPS.symm i) (crossingInclC_idem R)

/-- The 192 Drinfeld tests defining `𝒱_B` on `crossingFD R`. -/
def crossingTestsV (k : ((Fin 10 ⊕ Fin 2) × Fin 8) ⊕ (Fin 8 × (Fin 10 ⊕ Fin 2))) :
    FDDrinfeldTest (crossingFD R) :=
  (psTestsV R k).map (crossingInclC R)
    (fun i ↦ crossingToPS.symm i) (crossingInclC_idem R)

/-- The Drinfeld DG localization `𝒰_B` of `crossingFD R`. -/
def crossingLocU : DifferentialGradedAlgebra.{0, 0} R :=
  fdDrinAlg (crossingFD R) (crossingTestsU R)

/-- The Drinfeld DG localization `𝒱_B` of `crossingFD R`. -/
def crossingLocV : DifferentialGradedAlgebra.{0, 0} R :=
  fdDrinAlg (crossingFD R) (crossingTestsV R)

/-- Canonical localization homomorphism `B → 𝒰_B`. -/
def crossingLocUHom : (crossingFD R).toDGA.Hom (crossingLocU R) :=
  fdDrinHom (crossingFD R) (crossingTestsU R)

/-- Canonical localization homomorphism `B → 𝒱_B`. -/
def crossingLocVHom : (crossingFD R).toDGA.Hom (crossingLocV R) :=
  fdDrinHom (crossingFD R) (crossingTestsV R)

private lemma crossingTest_map_id (t : FDDrinfeldTest (crossingFD R)) :
    t.map (crossingFD R).toDGA.idHom id (fun _ ↦ rfl) = t := by
  cases t; rfl

/-- Canonical comparison homomorphism `𝒰_B → 𝒱_B`. -/
def crossingLocUVHom : (crossingLocU R).Hom (crossingLocV R) :=
  fdDrinMap (crossingFD R).toDGA.idHom id (fun _ ↦ rfl) (crossingTestsU R) (crossingTestsV R)
    (Sum.map (Prod.map Sum.inl id) (Prod.map id Sum.inl)) fun k ↦ by
      rcases k with ⟨k, j₀⟩ | ⟨i₀, k⟩
      · exact (crossingTest_map_id R _).symm
      · exact (crossingTest_map_id R _).symm

/-- Functorial localization map `𝒰_C → 𝒰_B` induced by `crossingInclC R : C → B`. -/
def crossingLocUInclC : (psLocU R).Hom (crossingLocU R) :=
  fdDrinMap (crossingInclC R) (fun i ↦ crossingToPS.symm i) (crossingInclC_idem R)
    (psTestsU R) (crossingTestsU R) id fun _ ↦ rfl

/-- Functorial localization map `𝒱_C → 𝒱_B` induced by `crossingInclC R : C → B`. -/
def crossingLocVInclC : (psLocV R).Hom (crossingLocV R) :=
  fdDrinMap (crossingInclC R) (fun i ↦ crossingToPS.symm i) (crossingInclC_idem R)
    (psTestsV R) (crossingTestsV R) id fun _ ↦ rfl

lemma crossingLocUVHom_comp :
    (crossingLocUVHom R).comp (crossingLocUHom R) = crossingLocVHom R :=
  FDDrinSolution.dgHom_comp _

lemma crossingLocUInclC_comp :
    (crossingLocUInclC R).comp (psLocUHom R) = (crossingLocUHom R).comp (crossingInclC R) :=
  FDDrinSolution.dgHom_comp _

lemma crossingLocVInclC_comp :
    (crossingLocVInclC R).comp (psLocVHom R) = (crossingLocVHom R).comp (crossingInclC R) :=
  FDDrinSolution.dgHom_comp _

theorem isHomologicalEpi_crossingLocUHom : IsHomologicalEpi (crossingLocUHom R) :=
  isHomologicalEpi_fdDrinHom (crossingFD R) (crossingTestsU R)

theorem isHomologicalEpi_crossingLocVHom : IsHomologicalEpi (crossingLocVHom R) :=
  isHomologicalEpi_fdDrinHom (crossingFD R) (crossingTestsV R)

theorem crossingLocUHom_compactLocalization : CompactLocalization (crossingLocUHom R) :=
  fdDrinHom_compactLocalization (crossingFD R) (crossingTestsU R)

theorem crossingLocUHom_compactLocalization_opp :
    CompactLocalization (DifferentialGradedAlgebra.oppHom (crossingLocUHom R)) :=
  fdDrinHom_compactLocalization_opp (crossingFD R) (crossingTestsU R)

theorem crossingLocVHom_compactLocalization : CompactLocalization (crossingLocVHom R) :=
  fdDrinHom_compactLocalization (crossingFD R) (crossingTestsV R)

theorem crossingLocVHom_compactLocalization_opp :
    CompactLocalization (DifferentialGradedAlgebra.oppHom (crossingLocVHom R)) :=
  fdDrinHom_compactLocalization_opp (crossingFD R) (crossingTestsV R)

end Localizations

/-! ## Section 2: Locality transfer and locality of `crossingGraphMod R n` -/

section Locality

variable {R : Type} [CommRing R]

private lemma fdTwistHomCx_map_acyclic {B₁ B₂ : FiniteDirectedDGA R}
    (φ : B₁.toDGA.Hom B₂.toDGA) (v : Fin B₁.numVertices → Fin B₂.numVertices)
    (hv : ∀ i, φ.toAlgebraHom (B₁.idem i) = B₂.idem (v i))
    (t : FDDrinfeldTest B₁) (Y : DifferentialGradedModule.{0, 0, 0} B₂.toDGA)
    (hac : (fdTwistHomCx (restrictScalars φ Y) t).Acyclic) :
    (fdTwistHomCx Y (t.map φ v hv)).Acyclic := by
  intro m z hz hdz
  have hz' : z ∈ fdTwistHomGr (restrictScalars φ Y) t (m + 1) := fun a ↦ by
    refine ⟨(hz a).1, ?_⟩
    change rightMulLin Y (φ.toAlgebraHom (B₁.idem (t.vert a))) (z a) = z a
    rw [hv]; exact (hz a).2
  have hdz' : fdTwistHomD (restrictScalars φ Y) t z = 0 := hdz
  obtain ⟨w, hw, hdw⟩ := hac m z hz' hdz'
  refine ⟨w, fun a ↦ ⟨(hw a).1, ?_⟩, hdw⟩
  change rightMulLin Y (B₂.idem (v (t.vert a))) (w a) = w a
  rw [← hv]; exact (hw a).2

private lemma fdTwistHomCx_restrict_crossingGraphMod (n : ℕ)
    (t : FDDrinfeldTest (puncturedSquareFD R))
    (hac : (fdTwistHomCx (psGraphMod R n) t).Acyclic) :
    (fdTwistHomCx (restrictScalars (crossingInclC R) (crossingGraphMod R n)) t).Acyclic :=
  hac

variable (R)

/-- If `restrictScalars (crossingInclC R) Y` has acyclic `fdTwistHomCx` against `psTestsU R`, then
`Y` has acyclic `fdTwistHomCx` against `crossingTestsU R`. -/
theorem crossing_twistHomCx_U_acyclic_of_restrict
    (Y : DifferentialGradedModule.{0, 0, 0} (crossingFD R).toDGA)
    (hY : ∀ k, (fdTwistHomCx (restrictScalars (crossingInclC R) Y) (psTestsU R k)).Acyclic)
    (k : (Fin 10 × Fin 8) ⊕ (Fin 8 × Fin 10)) :
    (fdTwistHomCx Y (crossingTestsU R k)).Acyclic :=
  fdTwistHomCx_map_acyclic (crossingInclC R) (fun i ↦ crossingToPS.symm i) (crossingInclC_idem R)
    (psTestsU R k) Y (hY k)

/-- If `restrictScalars (crossingInclC R) Y` has acyclic `fdTwistHomCx` against `psTestsV R`, then
`Y` has acyclic `fdTwistHomCx` against `crossingTestsV R`. -/
theorem crossing_twistHomCx_V_acyclic_of_restrict
    (Y : DifferentialGradedModule.{0, 0, 0} (crossingFD R).toDGA)
    (hY : ∀ k, (fdTwistHomCx (restrictScalars (crossingInclC R) Y) (psTestsV R k)).Acyclic)
    (k : ((Fin 10 ⊕ Fin 2) × Fin 8) ⊕ (Fin 8 × (Fin 10 ⊕ Fin 2))) :
    (fdTwistHomCx Y (crossingTestsV R k)).Acyclic :=
  fdTwistHomCx_map_acyclic (crossingInclC R) (fun i ↦ crossingToPS.symm i) (crossingInclC_idem R)
    (psTestsV R k) Y (hY k)

/-- If `restrictScalars (crossingInclC R) Y` is acyclic against `psTestsU R`, then `Y` lifts along
`derivedRestriction (crossingLocUHom R)`. -/
theorem exists_crossing_locU_iso_of_restrict_acyclic
    (Y : DifferentialGradedModule.{0, 0, 0} (crossingFD R).toDGA)
    (hY : ∀ k, (fdTwistHomCx (restrictScalars (crossingInclC R) Y) (psTestsU R k)).Acyclic) :
    ∃ Z, Nonempty ((derivedRestriction (crossingLocUHom R)).obj Z ≅
      (toDerivedCategory' (crossingFD R).toDGA).obj Y) :=
  (exists_derivedRestriction_fdDrin_iso_iff (crossingFD R) (crossingTestsU R) Y).mp
    (crossing_twistHomCx_U_acyclic_of_restrict R Y hY)

/-- If `restrictScalars (crossingInclC R) Y` is acyclic against `psTestsV R`, then `Y` lifts along
`derivedRestriction (crossingLocVHom R)`. -/
theorem exists_crossing_locV_iso_of_restrict_acyclic
    (Y : DifferentialGradedModule.{0, 0, 0} (crossingFD R).toDGA)
    (hY : ∀ k, (fdTwistHomCx (restrictScalars (crossingInclC R) Y) (psTestsV R k)).Acyclic) :
    ∃ Z, Nonempty ((derivedRestriction (crossingLocVHom R)).obj Z ≅
      (toDerivedCategory' (crossingFD R).toDGA).obj Y) :=
  (exists_derivedRestriction_fdDrin_iso_iff (crossingFD R) (crossingTestsV R) Y).mp
    (crossing_twistHomCx_V_acyclic_of_restrict R Y hY)

/-- `crossingGraphMod R n` has acyclic `fdTwistHomCx` against every test in `crossingTestsU R`. -/
theorem crossingGraphMod_twistHomCx_U_acyclic (n : ℕ)
    (k : (Fin 10 × Fin 8) ⊕ (Fin 8 × Fin 10)) :
    (fdTwistHomCx (crossingGraphMod R n) (crossingTestsU R k)).Acyclic :=
  crossing_twistHomCx_U_acyclic_of_restrict R (crossingGraphMod R n)
    (fun j ↦ fdTwistHomCx_restrict_crossingGraphMod n (psTestsU R j)
      (psGraphMod_twistHomCx_U_acyclic R n j)) k

/-- `crossingGraphMod R (n + 1)` has acyclic `fdTwistHomCx` against every test in
`crossingTestsV R`. -/
theorem crossingGraphMod_twistHomCx_V_succ_acyclic (n : ℕ)
    (k : ((Fin 10 ⊕ Fin 2) × Fin 8) ⊕ (Fin 8 × (Fin 10 ⊕ Fin 2))) :
    (fdTwistHomCx (crossingGraphMod R (n + 1)) (crossingTestsV R k)).Acyclic :=
  crossing_twistHomCx_V_acyclic_of_restrict R (crossingGraphMod R (n + 1))
    (fun j ↦ fdTwistHomCx_restrict_crossingGraphMod (n + 1) (psTestsV R j)
      (psGraphMod_twistHomCx_V_succ_acyclic R n j)) k

/-- For every `n : ℕ`, `crossingGraphMod R n` lifts along
`derivedRestriction (crossingLocUHom R)`. -/
theorem exists_crossingGraphMod_locU_iso (n : ℕ) :
    ∃ Z, Nonempty ((derivedRestriction (crossingLocUHom R)).obj Z ≅
      (toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R n)) :=
  (exists_derivedRestriction_fdDrin_iso_iff (crossingFD R) (crossingTestsU R) _).mp
    (crossingGraphMod_twistHomCx_U_acyclic R n)

/-- For every `n : ℕ`, `crossingGraphMod R (n + 1)` lifts along
`derivedRestriction (crossingLocVHom R)`. -/
theorem exists_crossingGraphMod_succ_locV_iso (n : ℕ) :
    ∃ Z, Nonempty ((derivedRestriction (crossingLocVHom R)).obj Z ≅
      (toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R (n + 1))) :=
  (exists_derivedRestriction_fdDrin_iso_iff (crossingFD R) (crossingTestsV R) _).mp
    (crossingGraphMod_twistHomCx_V_succ_acyclic R n)

/-- `crossingGraphMod R n` is shift-orthogonal to every compact generator of the kernel of
`crossingLocUHom`. -/
theorem crossingGraphMod_local_U (n : ℕ) (k : (Fin 10 × Fin 8) ⊕ (Fin 8 × Fin 10)) :
    ShiftOrthogonal
      ((toDerivedCategory' (crossingFD R).toDGA).obj
        (TwistCol.module (crossingTestsU R k).toTwistCol))
      ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R n)) :=
  (fdDrinHom_shiftOrthogonal_iff (crossingFD R) (crossingTestsU R) _).mpr
    (exists_crossingGraphMod_locU_iso R n) k

/-- `crossingGraphMod R (n + 1)` is shift-orthogonal to every compact generator of the kernel of
`crossingLocVHom`. -/
theorem crossingGraphMod_succ_local_V (n : ℕ)
    (k : ((Fin 10 ⊕ Fin 2) × Fin 8) ⊕ (Fin 8 × (Fin 10 ⊕ Fin 2))) :
    ShiftOrthogonal
      ((toDerivedCategory' (crossingFD R).toDGA).obj
        (TwistCol.module (crossingTestsV R k).toTwistCol))
      ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R (n + 1))) :=
  (fdDrinHom_shiftOrthogonal_iff (crossingFD R) (crossingTestsV R) _).mpr
    (exists_crossingGraphMod_succ_locV_iso R n) k

end Locality

end IntegralARC.Crossing
