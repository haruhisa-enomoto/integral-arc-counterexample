module

public import IntegralARC.Lift.RegradeDerived
public import StacksFrontier.Algebra.DifferentialGraded.Module.HomotopyClassOfClosedMap
public import StacksFrontier.Algebra.DifferentialGraded.Module.HomotopyExtension

/-! # Closed maps out of homotopically projective modules

If `Y` is homotopically projective and `N` is acyclic, every closed homogeneous `A`-linear map
`Y → N` of any degree is a boundary for the Hom differential
(`exists_homogeneousMapDifferential_eq`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}

/-- Shifts of acyclic modules are acyclic. -/
theorem acyclic_shift {N : DifferentialGradedModule.{0, 0, 0} A}
    (hN : N.toCochainComplex.Acyclic) (k : ℤ) : (N.shift k).toCochainComplex.Acyclic := by
  rw [Lift.FiniteDirectedDGA.acyclic_iff_exists_d_eq] at hN ⊢
  intro m x hx hdx
  simp only [shift_grading, shift_d, LinearMap.smul_apply, Units.smul_def] at hx hdx ⊢
  have hdx' : N.d x = 0 := by
    have := congrArg (fun z ↦ ((k.negOnePow : ℤ) : ℤ) • z) hdx
    simpa only [smul_zero, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_smul] using this
  obtain ⟨y, hy, hyd⟩ := hN (m + k) x (by rwa [show m + k + 1 = m + 1 + k by ring]) hdx'
  refine ⟨(k.negOnePow : ℤ) • y, Submodule.smul_of_tower_mem _ _ hy, ?_⟩
  rw [map_zsmul, hyd, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- **Closed maps from a homotopically projective module into an acyclic module are
boundaries.** -/
theorem exists_homogeneousMapDifferential_eq {Y N : DifferentialGradedModule.{0, 0, 0} A}
    (hY : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj Y))
    (hN : N.toCochainComplex.Acyclic) {k : ℤ} (f : HomogeneousMap A Y N k)
    (hf : homogeneousMapDifferential A f = 0) :
    ∃ c : HomogeneousMap A Y N (k - 1), (homogeneousMapDifferential A c).val = f.val := by
  obtain ⟨F, hF⟩ := (homogeneousMapDifferential_eq_zero_iff_exists_hom_shift A Y N k f).mp hf
  have h0 : Homotopic F 0 := (leftOrthogonal_acyclic_iff Y).mp hY _ (acyclic_shift hN k) F
  have hmap : (toHomotopyCategory A).map F = (toHomotopyCategory A).map 0 :=
    (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel A) F 0).mpr h0
  obtain ⟨c, hc⟩ := (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential A
    (f := f) (g := 0) hF (by rfl)).mp hmap
  exact ⟨c, by rw [hc]; simp⟩

end IntegralARC.Kernel
