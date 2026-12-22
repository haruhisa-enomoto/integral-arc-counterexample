module

public import IntegralARC.Lift.FiniteDirectedResolution

/-! # Finite carriers over a finite directed DG algebra -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory IntegralARC.Lift DifferentialGradedModule

variable {R : Type} [CommRing R]

/-- A finitely generated underlying module has only finitely many nonzero degrees. -/
theorem bounded_of_moduleFinite {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) [Module.Finite R M.M] :
    ∃ lo hi : ℤ, ∀ n, n < lo ∨ hi < n → M.grading n = ⊥ := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M.M)
  let t := s.biUnion fun x ↦ (DirectSum.decompose M.grading x).support
  obtain ⟨lo, hlo⟩ := t.finite_toSet.bddBelow
  obtain ⟨hi, hhi⟩ := t.finite_toSet.bddAbove
  refine ⟨lo, hi, fun n hn ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
  let p := (DirectSum.component R ℤ (fun i ↦ ↥(M.grading i)) n).comp
    (DirectSum.decomposeLinearEquiv M.grading).toLinearMap
  have hp : ⊤ ≤ LinearMap.ker p := by
    rw [← hs]
    refine Submodule.span_le.mpr fun y hy ↦ ?_
    change DirectSum.decompose M.grading y n = 0
    apply DFinsupp.notMem_support_iff.mp
    intro h
    have hm : n ∈ t := Finset.mem_biUnion.mpr ⟨y, hy, h⟩
    exact hn.elim (not_lt_of_ge (hlo hm)) (not_lt_of_ge (hhi hm))
  have hz : p x = 0 := hp (show x ∈ (⊤ : Submodule R M.M) from trivial)
  exact (DirectSum.decompose_of_mem_same M.grading hx).symm.trans (congrArg Subtype.val hz)

/-- A module with finite carrier and bounded grading has bounded finitely generated vertex
cohomology over a Noetherian ring. -/
theorem hasBoundedFGCohomology_of_finite [IsNoetherianRing R] (A : FiniteDirectedDGA R)
    (M : DifferentialGradedModule.{0, 0, 0} A.toDGA) [Module.Finite R M.M] {lo hi : ℤ}
    (hbd : ∀ n, n < lo ∨ hi < n → M.grading n = ⊥) : A.HasBoundedFGCohomology M := by
  refine ⟨⟨lo, hi, fun i n hn ↦ ⟨fun a b ↦ ?_⟩⟩, fun i n ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    congr 1; apply Subtype.ext
    have hbot := hbd n hn
    have hx := x.2.1; rw [hbot] at hx
    have hy := y.2.1; rw [hbot] at hy
    exact hx.trans hy.symm
  · have : IsNoetherian R M.M := isNoetherian_of_isNoetherianRing_of_finite R M.M
    have : Module.Finite R (A.vertexCocycles M i n) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (A.vertexCocycles M i n))
    exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.Quotient.mk_surjective _)

/-- Replace any finite bimodule, including a composite, by a finite cell resolution. -/
theorem exists_cell_of_finite [IsDomain R] [IsPrincipalIdealRing R] (A : FiniteDirectedDGA R)
    (M : DifferentialGradedModule.{0, 0, 0} A.toDGA) [Module.Finite R M.M] :
    ∃ (K : DifferentialGradedModule.{0, 0, 0} A.toDGA) (q : K ⟶ M),
      A.HasFiniteVertexCell K ∧ QuasiIso ((forgetToCochainComplex A.toDGA).map q) := by
  obtain ⟨lo, hi, hb⟩ := bounded_of_moduleFinite M
  exact A.exists_finiteVertexCell_qiso_of_boundedFGCohomology M
    (hasBoundedFGCohomology_of_finite A M hb)

end IntegralARC.Kernel
