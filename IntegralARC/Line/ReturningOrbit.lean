module

public import IntegralARC.Lift.Triangulated.ReturningCounit
public import IntegralARC.Line.DegreeGapOrbit
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleCompactUniverse

/-! # Regular-module tests for a returning DG orbit -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule DifferentialGraded.Bimodule

namespace IntegralARC.Line

universe u

variable {R : Type u} [CommRing R] (B : DifferentialGradedAlgebra.{u, u} R)

/-- A nonzero derived object with a nonpositive model receives a nonzero map
from the regular module in some nonpositive degree. -/
theorem exists_nonzero_map_from_regular_of_nonpositive
    {X : derivedCategory' B} (hX : ¬ IsZero X)
    (Y : DifferentialGradedModule.{u, u, u} B)
    (hY : ∀ j : ℤ, 0 < j → Y.grading j = ⊥)
    (e : X ≅ (toDerivedCategory' B).obj Y) :
    ∃ j : ℤ, j ≤ 0 ∧
      ¬ Subsingleton ((toDerivedCategory' B).obj (regularModule B) ⟶ X⟦j⟧) := by
  obtain ⟨j, f, hf⟩ := exists_hom_q_regularModule_ne_zero_of_not_isZero B hX
  refine ⟨j, le_of_not_gt ?_, fun h ↦ hf (h.elim f 0)⟩
  intro hj
  let ej := (CategoryTheory.shiftFunctor (derivedCategory' B) j).mapIso e
  have h := hom_regular_shift_subsingleton_of_grading_eq_bot B Y j (hY j hj)
  apply hf
  apply (cancel_mono ej.hom).mp
  simpa only [zero_comp] using h.elim (f ≫ ej.hom) 0

/-- The invertible returning counit gives the regular-coefficient map comparison
at every step, and the orbit stays nonzero from a nonzero initial mark. -/
theorem returningOrbit_regular_tests
    (J : DifferentialGraded.Bimodule B B) (L : derivedCategory' B ⥤ derivedCategory' B)
    (adj : L ⊣ derivedTensorFunctor J) (E : ℕ → derivedCategory' B)
    (step : ∀ n, E (n + 1) ≅ (derivedTensorFunctor J).obj (E n))
    (returns : ∀ n, IsIso (adj.counit.app (E n)))
    (initial : ¬ IsZero (E 0))
    (nonpositive : ∀ n, ∃ Y : DifferentialGradedModule.{u, u, u} B,
      (∀ j : ℤ, 0 < j → Y.grading j = ⊥) ∧ Nonempty (E n ≅ (toDerivedCategory' B).obj Y)) :
    (∀ (n : ℕ) (j : ℤ),
      Function.Bijective (fun f : E n ⟶ ((toDerivedCategory' B).obj (regularModule B))⟦j⟧ ↦
        (derivedTensorFunctor J).map f)) ∧
    (∀ n, ∃ j : ℤ, j ≤ 0 ∧
      ¬ Subsingleton ((toDerivedCategory' B).obj (regularModule B) ⟶ (E n)⟦j⟧)) := by
  have hnonzero (n : ℕ) : ¬ IsZero (E n) := by
    induction n with
    | zero => exact initial
    | succ n ih =>
      intro h
      letI := returns n
      exact Lift.not_isZero_obj_of_returning_counit adj (E n) ih (h.of_iso (step n).symm)
  refine ⟨?_, fun n ↦ ?_⟩
  · intro n j
    letI := returns n
    exact Lift.bijective_map_of_returning_counit adj (E n) _
  · obtain ⟨Y, hY, ⟨e⟩⟩ := nonpositive n
    exact exists_nonzero_map_from_regular_of_nonpositive B (hnonzero n) Y hY e

variable {k : Type u} [Field k]
variable {A : DifferentialGradedAlgebra.{u, u} k} {d : ℕ}
variable {J : DifferentialGraded.Bimodule A A}
variable [IsSupportedIn A d] [IsSupportedIn (squareZeroExt A J) d]

/-- Assemble the degree-gap data using the returning counit and the initial
nonzero mark for the two tests involving the regular module. -/
def DegreeGapOrbitData.ofReturningAdjunction
    (P : DifferentialGradedModule.{u, u, u} A)
    (supJ infP supP : ℤ)
    (gap : supJ + supP < -(d : ℤ)) (separation : supJ ≤ infP)
    (idealTop : ∀ n : ℤ, supJ < n → J.rightModule.grading n = ⊥)
    (support : LineAlg.IsSupportedInMod (SquareZeroExt.inflate A J P) d)
    (markBottom : ∀ n : ℤ, n < infP → P.grading n = ⊥)
    (markTop : ∀ n : ℤ, supP < n → P.grading n = ⊥)
    (gradedProjective : GradedSplitProjective P)
    (orthogonal : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P))
    (L : derivedCategory' A ⥤ derivedCategory' A) (adj : L ⊣ derivedTensorFunctor J)
    (E : ℕ → derivedCategory' A) (initial : E 0 ≅ (toDerivedCategory' A).obj P)
    (nonzero : ¬ IsZero (E 0))
    (step : ∀ n, E (n + 1) ≅ (derivedTensorFunctor J).obj (E n))
    (returns : ∀ n, IsIso (adj.counit.app (E n)))
    (nonpositive : ∀ n, ∃ Y : DifferentialGradedModule.{u, u, u} A,
      (∀ j : ℤ, 0 < j → Y.grading j = ⊥) ∧ Nonempty (E n ≅ (toDerivedCategory' A).obj Y))
    (self : ∀ j : ℤ, 0 < j →
      Subsingleton ((toDerivedCategory' A).obj P ⟶ ((toDerivedCategory' A).obj P)⟦j⟧))
    (laterToFirst : ∀ (n : ℕ), 0 < n → ∀ j : ℤ,
      Subsingleton (E n ⟶ ((toDerivedCategory' A).obj P)⟦j⟧)) :
    DegreeGapOrbitData A J d :=
  let h := returningOrbit_regular_tests A J L adj E step returns nonzero nonpositive
  { supJ := supJ
    infP := infP
    supP := supP
    hgap := gap
    hsupJ_infP := separation
    hJ_top := idealTop
    P := P
    hP_supp := support
    hP_bot := markBottom
    hP_top := markTop
    hP_gsp := gradedProjective
    hP_orth := orthogonal
    E := E
    eE0 := initial
    eEstep := step
    hE_nonpos := nonpositive
    hPP_pos := self
    hEnP_zero := laterToFirst
    hV := h.1
    hEd1_nonzero := h.2 (d + 1) }

end IntegralARC.Line
