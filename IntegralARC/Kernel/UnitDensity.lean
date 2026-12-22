module

public import IntegralARC.Kernel.TopCohomology
public import IntegralARC.Kernel.UnitCone
public import IntegralARC.Kernel.CounitCriterion

/-! # The unit is invertible by ordinary density

Let `L ⊣ U` be an adjunction into the derived category of a nonpositive DG algebra `B`, with
invertible counit and `U` compatible with shifts. If every `B`-module supported in degree `0` is
the image under `U` of some object, then the unit at `V` is invertible as soon as its cone is
represented by a bounded-above module (`isIso_unit_of_density`). This is the unit argument of the
kernel step.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory Limits Pretriangulated DifferentialGradedModule IntegralARC.Line

universe u

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

variable {k : Type u} [CommRing k] {B : DifferentialGradedAlgebra.{u, u} k}
  {D : Type*} [Category D] [HasShift D ℤ]
  {L : derivedCategory' B ⥤ D} {U : D ⥤ derivedCategory' B} (adj : L ⊣ U)

/-- **The unit is invertible by ordinary density.** -/
theorem isIso_unit_of_density [IsIso adj.counit] [U.CommShift ℤ] (hB : IsNonpositiveDGA B)
    (hdens : ∀ H : DifferentialGradedModule.{u, u, u} B, (∀ n : ℤ, n ≠ 0 → H.grading n = ⊥) →
      ∃ N : D, Nonempty ((toDerivedCategory' B).obj H ≅ U.obj N))
    (V : derivedCategory' B) (T : Triangle (derivedCategory' B)) (hT : T ∈ distTriang _)
    (eV : T.obj₁ ≅ V) (eY : T.obj₂ ≅ U.obj (L.obj V))
    (hmor : T.mor₁ ≫ eY.hom = eV.hom ≫ adj.unit.app V)
    (Zm : DifferentialGradedModule.{u, u, u} B) (eZ : T.obj₃ ≅ (toDerivedCategory' B).obj Zm)
    (a : ℤ) (hbd : ∀ n : ℤ, a < n → ExactAtDeg Zm n) :
    IsIso (adj.unit.app V) := by
  have hex : ∀ n, ExactAtDeg Zm n := exactAtDeg_of_hom_eq_zero hB Zm a hbd fun H hH m f ↦ by
    obtain ⟨N, ⟨e⟩⟩ := hdens H hH
    have h0 := hom_cone_unit_eq_zero adj T hT V eV eY hmor N m
      (eZ.hom ≫ f ≫ (CategoryTheory.shiftFunctor _ m).map e.hom)
    rw [← cancel_epi eZ.hom, Limits.comp_zero,
      ← cancel_mono ((CategoryTheory.shiftFunctor _ m).map e.hom), Limits.zero_comp,
      Category.assoc, h0]
  have hZ : IsZero T.obj₃ :=
    (isZero_toDerivedCategory'_of_exactAtDeg Zm hex).of_iso eZ
  have := (Triangle.isZero₃_iff_isIso₁ T hT).mp hZ
  have e : adj.unit.app V = eV.inv ≫ T.mor₁ ≫ eY.hom := by
    rw [hmor, Iso.inv_hom_id_assoc]
  rw [e]
  infer_instance

end IntegralARC.Kernel

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGraded.Bimodule

section Bimodule

variable {R : Type} [CommRing R] {A C : DifferentialGradedAlgebra.{0, 0} R}

/-- Derived Hom out of a bimodule commutes with shifts, as the right adjoint of the derived
tensor. -/
noncomputable instance rHomD_commShift (N : Bimodule A C) : (rHomD N).CommShift ℤ :=
  (adjD N).rightAdjointCommShift ℤ

end Bimodule

end IntegralARC.Kernel
