module

public import IntegralARC.Kernel.VertexFiltration
public import IntegralARC.Lift.FiniteDirectedResolution

/-! # Vertex characters and simple modules of a finite directed DG algebra

For a finite directed DG algebra `B` and a vertex `k`, the scalar `ε_k(b)` with
`e_k b e_k = ε_k(b) e_k` is a homomorphism of DG algebras `B → R` (`vertexChar`), since
`e_k B e_j B e_k = 0` for `j ≠ k`. The simple module `S_k` is `R` with `B` acting through
`ε_k` (`simpleModule`). The vertex idempotents form a directed family (`directedIdems`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedAlgebra

variable {R : Type} [CommRing R] (B : FiniteDirectedDGA R)

namespace FiniteDirectedDGA'

/-- The vertex idempotents of a finite directed DG algebra form a directed family. -/
def directedIdems : DirectedIdems B.toDGA B.numVertices where
  ε := B.idem
  mul := B.idem_mul
  sum := B.sum_idem
  mem := B.idem_deg0
  d_eq := B.idem_d
  directed := B.directed

variable (k : Fin B.numVertices)

/-- The diagonal coefficient: `e_k b e_k = coeff k b • e_k`. -/
def coeff (b : B.toDGA.A) : R := Classical.choose (B.diag_eq k b)

theorem coeff_spec (b : B.toDGA.A) : B.idem k * b * B.idem k = coeff B k b • B.idem k :=
  Classical.choose_spec (B.diag_eq k b)

theorem coeff_eq {b : B.toDGA.A} {r : R} (h : B.idem k * b * B.idem k = r • B.idem k) :
    coeff B k b = r := by
  have h' := (coeff_spec B k b).symm.trans h
  rw [← sub_eq_zero]
  apply B.diag_inj k
  rw [sub_smul, h', sub_self]

theorem coeff_add (b c : B.toDGA.A) : coeff B k (b + c) = coeff B k b + coeff B k c :=
  coeff_eq B k (by rw [mul_add, add_mul, coeff_spec, coeff_spec, add_smul])

theorem coeff_smul (r : R) (b : B.toDGA.A) : coeff B k (r • b) = r * coeff B k b :=
  coeff_eq B k (by rw [mul_smul_comm, smul_mul_assoc, coeff_spec, smul_smul])

theorem coeff_one : coeff B k 1 = 1 :=
  coeff_eq B k (by rw [mul_one, B.idem_self, one_smul])

theorem idem_mul_mul_idem_ne {j : Fin B.numVertices} (h : j ≠ k) (b c : B.toDGA.A) :
    B.idem k * b * B.idem j * c * B.idem k = 0 := by
  rcases lt_or_gt_of_ne h with hjk | hkj
  · rw [B.directed k j hjk b, zero_mul, zero_mul]
  · rw [show B.idem k * b * B.idem j * c * B.idem k =
        (B.idem k * b) * (B.idem j * c * B.idem k) by noncomm_ring, B.directed j k hkj c, mul_zero]

theorem coeff_mul (b c : B.toDGA.A) : coeff B k (b * c) = coeff B k b * coeff B k c := by
  refine coeff_eq B k ?_
  have hsplit : B.idem k * (b * c) * B.idem k =
      ∑ j, B.idem k * b * B.idem j * c * B.idem k := by
    rw [show B.idem k * (b * c) * B.idem k = B.idem k * b * (∑ j, B.idem j) * c * B.idem k by
      rw [B.sum_idem, mul_one, mul_assoc (B.idem k) b c]]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  rw [hsplit, Finset.sum_eq_single k (fun j _ hj ↦ idem_mul_mul_idem_ne B k hj b c)
    (fun h ↦ absurd (Finset.mem_univ k) h)]
  rw [coeff_spec, smul_mul_assoc, smul_mul_assoc, coeff_spec, smul_smul]

theorem coeff_eq_zero_of_mem {n : ℤ} (hn : n ≠ 0) {b : B.toDGA.A} (hb : b ∈ B.toDGA.grading n) :
    coeff B k b = 0 := by
  have hmem : B.idem k * b * B.idem k ∈ B.toDGA.grading n := by
    have h1 := SetLike.mul_mem_graded (SetLike.mul_mem_graded (B.idem_deg0 k) hb) (B.idem_deg0 k)
    rwa [zero_add, add_zero] at h1
  have hmem0 : B.idem k * b * B.idem k ∈ B.toDGA.grading 0 := by
    rw [coeff_spec]
    exact Submodule.smul_mem _ _ (B.idem_deg0 k)
  have hz : B.idem k * b * B.idem k = 0 := by
    have h1 := DirectSum.decompose_of_mem_ne B.toDGA.grading hmem hn
    rwa [DirectSum.decompose_of_mem_same B.toDGA.grading hmem0] at h1
  apply B.diag_inj k
  rw [← coeff_spec, hz]

theorem coeff_d (b : B.toDGA.A) : coeff B k (B.toDGA.d b) = 0 := by
  refine coeff_eq B k ?_
  have h1 : B.idem k * B.toDGA.d b * B.idem k = B.toDGA.d (B.idem k * b * B.idem k) := by
    have hdr : ∀ x : B.toDGA.A, B.toDGA.d (x * B.idem k) = B.toDGA.d x * B.idem k := by
      intro x
      induction x using DirectSum.Decomposition.inductionOn B.toDGA.grading with
      | zero => simp
      | @homogeneous q x =>
        rw [B.toDGA.leibniz q 0 x.1 (B.idem k) x.2 (B.idem_deg0 k), B.idem_d, mul_zero,
          smul_zero, add_zero]
      | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
    rw [hdr, B.d_idem_mul]
  rw [h1, coeff_spec, map_smul, B.idem_d, smul_zero, zero_smul]

/-- **The vertex character** `ε_k : B → R`, a homomorphism of DG algebras. -/
def vertexChar : B.toDGA.Hom (degreeZero R R) where
  toAlgebraHom :=
    { toFun := coeff B k
      map_one' := coeff_one B k
      map_mul' := coeff_mul B k
      map_zero' := by
        have h := coeff_smul B k 0 0
        rwa [zero_smul, zero_mul] at h
      map_add' := coeff_add B k
      commutes' := fun r ↦ by
        change coeff B k (algebraMap R B.toDGA.A r) = r
        rw [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one, mul_one] }
  map_grading n b hb := by
    by_cases hn : n = 0
    · subst hn
      change coeff B k b ∈ degreeZeroGrading R R 0
      rw [degreeZeroGrading_zero]
      exact Submodule.mem_top
    · change coeff B k b ∈ degreeZeroGrading R R n
      rw [coeff_eq_zero_of_mem B k hn hb]
      exact Submodule.zero_mem _
  map_d b := coeff_d B k b

theorem vertexChar_apply (b : B.toDGA.A) : (vertexChar B k).toAlgebraHom b = coeff B k b := rfl

/-- **The simple module** `S_k`: the base ring with `B` acting through `ε_k`. -/
abbrev simpleModule : DifferentialGradedModule.{0, 0, 0} B.toDGA :=
  restrictScalars (vertexChar B k) (regularModule (degreeZero R R))

end FiniteDirectedDGA'

end IntegralARC.Kernel
