module

public import IntegralARC.Line.IntegralDGModule
public import IntegralARC.Line.DegreeGapOrbit
public import IntegralARC.BaseChange.ExtTransport

/-! # Prime-field orbit certificates for a common integral finite line -/

@[expose] public noncomputable section

open CategoryTheory.Abelian DifferentialGraded DifferentialGradedModule

namespace IntegralARC.Line

/-- A degree-gap orbit on a finite line, with its ordinary algebra and module identified
with the prescribed fiber. -/
structure DegreeGapPresentation (k : Type) [Field k] (d : ℕ) (Γ : Type) [Ring Γ]
    (M : ModuleCat Γ) where
  base : DifferentialGradedAlgebra.{0, 0} k
  coefficient : Bimodule base base
  [baseSupport : IsSupportedIn base d]
  [extensionSupport : IsSupportedIn (squareZeroExt base coefficient) d]
  orbit : DegreeGapOrbitData base coefficient d
  baseFinite : Module.Finite k base.A
  coefficientFinite : Module.Finite k coefficient.rightModule.M
  markFinite : Module.Finite k orbit.P.M
  algebraEquiv : Γ ≃+* LineAlg (squareZeroExt base coefficient) d
  moduleEquiv : M ≃+ LineAlg.ofDG (T := squareZeroExt base coefficient) (d := d)
    (SquareZeroExt.inflate base coefficient orbit.P)
  map_smul : ∀ (a : Γ) (m : M), moduleEquiv (a • m) = algebraEquiv a • moduleEquiv m

namespace DegreeGapPresentation

variable {k : Type} [Field k] {d : ℕ} {Γ : Type} [Ring Γ] {M : ModuleCat Γ}

/-- Transport the nonprojectivity and ordinary Ext calculations from the finite line. -/
theorem arc_conditions (P : DegreeGapPresentation k d Γ M) :
    ¬ Module.Projective Γ M ∧
      ∀ n : ℕ, Subsingleton (Ext M M (n + 1)) ∧
        Subsingleton (Ext M (ModuleCat.of Γ Γ) (n + 1)) := by
  let := P.baseSupport
  let := P.extensionSupport
  let := P.baseFinite
  let := P.coefficientFinite
  let := P.markFinite
  obtain ⟨hnp, hext⟩ := P.orbit.degreeGapOrbit_arc_counterexample
  exact ⟨fun h ↦ hnp ((projective_iff_of_ringEquiv P.algebraEquiv P.moduleEquiv P.map_smul).mp h),
    fun n ↦ ⟨(ext_subsingleton_iff_of_ringEquiv P.algebraEquiv P.moduleEquiv P.map_smul
        P.moduleEquiv P.map_smul (n + 1)).mpr (hext n).1,
      (ext_subsingleton_iff_of_ringEquiv P.algebraEquiv P.moduleEquiv P.map_smul
        P.algebraEquiv.toAddEquiv P.algebraEquiv.map_mul (n + 1)).mpr (hext n).2⟩⟩

end DegreeGapPresentation

end IntegralARC.Line
