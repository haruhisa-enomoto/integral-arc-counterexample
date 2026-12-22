module

public import StacksFrontier.Algebra.DifferentialGraded.Module.BaseChange
public import StacksFrontier.Algebra.DifferentialGraded.Module.BaseChangeTensorKFlat
public import StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleOfTensor
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionTriangulated
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite Directed Differential Graded Algebras and Even Vertex-Shift Regrading

A finite directed DG `R`-algebra (`FiniteDirectedDGA R`) consists of a DG `R`-algebra `A`
together with:
* a finite ordered set of vertices `Fin numVertices` and orthogonal closed degree-0 idempotents
  `idem : Fin numVertices → A.A` summing to `1`,
* strict forward directedness `idem i * a * idem j = 0` for `j < i`,
* scalar diagonal `idem i * A * idem i = R · idem i` (faithful in degree 0),
* a finite homogeneous vertex-bi-homogeneous `R`-basis `basis : Module.Basis (Fin dim) R A.A`.

Main constructions:
1. Automatic `Module.Free`, `Module.Finite`, bounded degree support `[minDeg, maxDeg]`, and
   prime-torsion-freeness over `ℤ` (`primeTorsionFree_int`).
2. Closure under base change (`baseChangeFD`), graded opposite (`oppFD`), graded tensor product
   (`tensorFD`), and enveloping algebra (`envelopingFD := oppFD.tensorFD`).
3. **Even vertex-shift regrading (`regradeEven`)**: shifting vertex `i` by an even integer
   `2 * s i` keeps the exact same underlying ring, differential, and basis, changes degrees by
   `deg'(b) = deg(b) + 2 * (s (tgt b) - s (src b))` with ZERO Koszul sign twist, induces an
   exact isomorphism of categories `Mod^{dg}_A ≃ Mod^{dg}_{A.regradeEven s}` (and hence a
   triangulated equivalence on `derivedCategory'`), and makes any `FiniteDirectedDGA R`
   nonpositive (`nonposRegrade`).
-/

@[expose] public section

namespace IntegralARC.Lift

open CategoryTheory
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open scoped TensorProduct DirectSum GradedTensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

local instance (priority := high) dgModModuleHighFD {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) dgaModuleHighFD {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) :
    Module R A.A := A.isAlg.toModule

/-! ## Section 1: Finite directed DG algebras -/

/-- A finite directed differential graded algebra over a commutative ring `R`. -/
structure FiniteDirectedDGA (R : Type 0) [CommRing R] where
  /-- The underlying differential graded `R`-algebra. -/
  toDGA : DifferentialGradedAlgebra.{0, 0} R
  /-- Number of ordered vertices. -/
  numVertices : ℕ
  /-- Orthogonal closed degree-0 vertex idempotents. -/
  idem : Fin numVertices → toDGA.A
  idem_mul : ∀ i j : Fin numVertices, idem i * idem j = if i = j then idem i else 0
  sum_idem : ∑ i : Fin numVertices, idem i = 1
  idem_deg0 : ∀ i : Fin numVertices, idem i ∈ toDGA.grading 0
  idem_d : ∀ i : Fin numVertices, toDGA.d (idem i) = 0
  /-- Strict forward directedness: `e_i A e_j = 0` whenever `j < i`. -/
  directed : ∀ (i j : Fin numVertices), j < i → ∀ a : toDGA.A, idem i * a * idem j = 0
  /-- Scalar diagonal: `e_i A e_i = R · e_i`. -/
  diag_eq : ∀ (i : Fin numVertices) (a : toDGA.A), ∃ r : R, idem i * a * idem i = r • idem i
  /-- Faithfulness on diagonal: `r • e_i = 0 → r = 0`. -/
  diag_inj : ∀ (i : Fin numVertices) (r : R), r • idem i = 0 → r = 0
  /-- Finite `R`-rank of `A`. -/
  dim : ℕ
  /-- A finite homogeneous, vertex-bi-homogeneous `R`-basis of `A`. -/
  basis : Module.Basis (Fin dim) R toDGA.A
  basisDeg : Fin dim → ℤ
  basis_mem : ∀ α : Fin dim, basis α ∈ toDGA.grading (basisDeg α)
  basisSrc : Fin dim → Fin numVertices
  basisTgt : Fin dim → Fin numVertices
  basis_idem : ∀ α : Fin dim, idem (basisSrc α) * basis α * idem (basisTgt α) = basis α

namespace FiniteDirectedDGA

section BasicProperties

variable {R : Type 0} [CommRing R] (A : FiniteDirectedDGA R)

instance instModuleFree : Module.Free R A.toDGA.A :=
  Module.Free.of_basis A.basis

instance instModuleFinite : Module.Finite R A.toDGA.A :=
  Module.Finite.of_basis A.basis

lemma idem_self (i : Fin A.numVertices) : A.idem i * A.idem i = A.idem i := by
  simpa using A.idem_mul i i

lemma idem_ne_mul {i j : Fin A.numVertices} (h : i ≠ j) : A.idem i * A.idem j = 0 := by
  simpa [h] using A.idem_mul i j

/-- For any basis element `α`, `basisSrc α ≤ basisTgt α` (unless `R` is trivial). -/
lemma basisSrc_le_basisTgt [Nontrivial R] (α : Fin A.dim) : A.basisSrc α ≤ A.basisTgt α := by
  by_contra h
  have hlt : A.basisTgt α < A.basisSrc α := not_le.mp h
  have h0 : A.basis α = 0 := by
    rw [← A.basis_idem α]
    exact A.directed (A.basisSrc α) (A.basisTgt α) hlt (A.basis α)
  exact A.basis.ne_zero α h0

/-- Every basis element with `basisSrc α = basisTgt α` has degree `0` (when `R` is nontrivial). -/
lemma basisDeg_eq_zero_of_src_eq_tgt [Nontrivial R] (α : Fin A.dim)
    (heq : A.basisSrc α = A.basisTgt α) : A.basisDeg α = 0 := by
  obtain ⟨r, hr⟩ := A.diag_eq (A.basisSrc α) (A.basis α)
  have hb : A.basis α = r • A.idem (A.basisSrc α) := by
    rw [← A.basis_idem α, ← heq, hr]
  have hmem0 : A.basis α ∈ A.toDGA.grading 0 := by
    rw [hb]; exact Submodule.smul_mem _ r (A.idem_deg0 (A.basisSrc α))
  by_contra hne
  have h0 : A.basis α = 0 := by
    have h1 := DirectSum.decompose_of_mem_same A.toDGA.grading (A.basis_mem α)
    have h2 := DirectSum.decompose_of_mem_ne A.toDGA.grading hmem0 (Ne.symm hne)
    rw [h2] at h1
    exact h1.symm
  exact A.basis.ne_zero α h0

/-- Lower degree bound of `A`. -/
def minDeg : ℤ :=
  if h : (Finset.univ : Finset (Fin A.dim)).Nonempty then
    Finset.univ.inf' h A.basisDeg
  else 0

/-- Upper degree bound of `A`. -/
def maxDeg : ℤ :=
  if h : (Finset.univ : Finset (Fin A.dim)).Nonempty then
    Finset.univ.sup' h A.basisDeg
  else 0

lemma minDeg_le_basisDeg (α : Fin A.dim) : A.minDeg ≤ A.basisDeg α := by
  have hne : (Finset.univ : Finset (Fin A.dim)).Nonempty := ⟨α, Finset.mem_univ α⟩
  simp only [minDeg, dif_pos hne]
  exact Finset.inf'_le A.basisDeg (Finset.mem_univ α)

lemma basisDeg_le_maxDeg (α : Fin A.dim) : A.basisDeg α ≤ A.maxDeg := by
  have hne : (Finset.univ : Finset (Fin A.dim)).Nonempty := ⟨α, Finset.mem_univ α⟩
  simp only [maxDeg, dif_pos hne]
  exact Finset.le_sup' A.basisDeg (Finset.mem_univ α)

/-- Every element of `A.toDGA.grading n` is `0` when `n < A.minDeg` or `A.maxDeg < n`. -/
lemma eq_zero_of_mem_grading_of_lt_minDeg {n : ℤ} (hn : n < A.minDeg)
    {a : A.toDGA.A} (ha : a ∈ A.toDGA.grading n) : a = 0 := by
  have hsum := (A.basis.sum_repr a).symm
  have hproj : ((DirectSum.decompose A.toDGA.grading a n) : A.toDGA.A) = a :=
    DirectSum.decompose_of_mem_same A.toDGA.grading ha
  rw [← hproj, hsum]
  let dec := DirectSum.decomposeAddEquiv A.toDGA.grading
  change ((A.toDGA.grading n).subtype.toAddMonoidHom
    (DFinsupp.evalAddMonoidHom n (dec (∑ α, A.basis.repr a α • A.basis α)))) = 0
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hne : A.basisDeg α ≠ n := ne_of_gt (lt_of_lt_of_le hn (A.minDeg_le_basisDeg α))
  exact DirectSum.decompose_of_mem_ne A.toDGA.grading
    (Submodule.smul_mem _ _ (A.basis_mem α)) hne

lemma eq_zero_of_mem_grading_of_maxDeg_lt {n : ℤ} (hn : A.maxDeg < n)
    {a : A.toDGA.A} (ha : a ∈ A.toDGA.grading n) : a = 0 := by
  have hsum := (A.basis.sum_repr a).symm
  have hproj : ((DirectSum.decompose A.toDGA.grading a n) : A.toDGA.A) = a :=
    DirectSum.decompose_of_mem_same A.toDGA.grading ha
  rw [← hproj, hsum]
  let dec := DirectSum.decomposeAddEquiv A.toDGA.grading
  change ((A.toDGA.grading n).subtype.toAddMonoidHom
    (DFinsupp.evalAddMonoidHom n (dec (∑ α, A.basis.repr a α • A.basis α)))) = 0
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hne : A.basisDeg α ≠ n := ne_of_lt (lt_of_le_of_lt (A.basisDeg_le_maxDeg α) hn)
  exact DirectSum.decompose_of_mem_ne A.toDGA.grading
    (Submodule.smul_mem _ _ (A.basis_mem α)) hne

/-- Any finite directed DG `ℤ`-algebra is prime-torsion-free (hence satisfies the hypothesis of
`FieldFiberConservativity`). -/
lemma primeTorsionFree_int (A : FiniteDirectedDGA ℤ) :
    ∀ (p : ℕ), p.Prime → ∀ a : A.toDGA.A, p • a = 0 → a = 0 := by
  intro p hp a ha
  apply A.basis.repr.injective
  ext α
  have h1 : A.basis.repr (p • a) α = 0 := by rw [ha, map_zero]; rfl
  rw [map_nsmul, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul] at h1
  rw [map_zero, Finsupp.zero_apply]
  exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma op_finset_sum {ι α : Type*} [AddCommMonoid α]
    (s : Finset ι) (f : ι → α) :
    MulOpposite.op (∑ i ∈ s, f i) = ∑ i ∈ s, MulOpposite.op (f i) :=
  map_sum MulOpposite.opAddEquiv f s

end BasicProperties

/-! ## Section 2: Closure under opposite, tensor product, base change, and enveloping algebra -/

section Operations

variable {R : Type 0} [CommRing R]

/-- The graded opposite of a finite directed DG `R`-algebra is finite directed (reversing vertex order). -/
noncomputable def oppFD (A : FiniteDirectedDGA R) : FiniteDirectedDGA R :=
  let O := DifferentialGradedAlgebra.opposite R A.toDGA
  let e : (oppAlgebra A.toDGA).A ≃ₗ[R] A.toDGA.A := O.equiv
  have hmul0_left : ∀ (x y : (oppAlgebra A.toDGA).A),
      x ∈ (oppAlgebra A.toDGA).grading 0 → e (x * y) = e y * e x := by
    intro x y hx
    induction y using DirectSum.Decomposition.inductionOn (oppAlgebra A.toDGA).grading with
    | zero => simp [mul_zero, zero_mul, map_zero]
    | add y₁ y₂ h₁ h₂ => simp [mul_add, add_mul, map_add, h₁, h₂]
    | @homogeneous m y =>
      have hm := O.map_mul_of_mem 0 m x y.1 hx y.2
      simpa [zero_mul, Int.negOnePow_zero] using hm
  have hmul0_right : ∀ (x y : (oppAlgebra A.toDGA).A),
      y ∈ (oppAlgebra A.toDGA).grading 0 → e (x * y) = e y * e x := by
    intro x y hy
    induction x using DirectSum.Decomposition.inductionOn (oppAlgebra A.toDGA).grading with
    | zero => simp [zero_mul, mul_zero, map_zero]
    | add x₁ x₂ h₁ h₂ => simp [add_mul, mul_add, map_add, h₁, h₂]
    | @homogeneous n x =>
      have hn := O.map_mul_of_mem n 0 x.1 y x.2 hy
      simpa [mul_zero, Int.negOnePow_zero] using hn
  { toDGA := oppAlgebra A.toDGA
    numVertices := A.numVertices
    idem := fun i ↦ e.symm (A.idem i.rev)
    idem_mul := fun i j ↦ by
      apply e.injective
      have hj0 : e.symm (A.idem j.rev) ∈ (oppAlgebra A.toDGA).grading 0 := by
        rw [O.mem_grading_iff, e.apply_symm_apply]; exact A.idem_deg0 j.rev
      rw [hmul0_right _ _ hj0, e.apply_symm_apply, e.apply_symm_apply, A.idem_mul j.rev i.rev]
      by_cases hij : i = j
      · subst hij; simp
      · have hrev : j.rev ≠ i.rev := fun h ↦ hij (Fin.rev_inj.mp h).symm
        simp [hij, hrev]
    sum_idem := by
      apply e.injective
      rw [map_sum, O.map_one]
      simp only [LinearEquiv.apply_symm_apply]
      exact (Equiv.sum_comp Fin.revPerm A.idem).trans A.sum_idem
    idem_deg0 := fun i ↦ by
      rw [O.mem_grading_iff, e.apply_symm_apply]; exact A.idem_deg0 i.rev
    idem_d := fun i ↦ by
      apply e.injective
      rw [O.map_d, e.apply_symm_apply, A.idem_d, map_zero]
    directed := fun i j hij a ↦ by
      apply e.injective
      have hi0 : e.symm (A.idem i.rev) ∈ (oppAlgebra A.toDGA).grading 0 := by
        rw [O.mem_grading_iff, e.apply_symm_apply]; exact A.idem_deg0 i.rev
      have hj0 : e.symm (A.idem j.rev) ∈ (oppAlgebra A.toDGA).grading 0 := by
        rw [O.mem_grading_iff, e.apply_symm_apply]; exact A.idem_deg0 j.rev
      rw [hmul0_right _ _ hj0, hmul0_left _ _ hi0, e.apply_symm_apply, e.apply_symm_apply,
        ← mul_assoc, map_zero]
      exact A.directed j.rev i.rev (Fin.rev_lt_rev.mpr hij) (e a)
    diag_eq := fun i a ↦ by
      obtain ⟨r, hr⟩ := A.diag_eq i.rev (e a)
      refine ⟨r, ?_⟩
      apply e.injective
      have hi0 : e.symm (A.idem i.rev) ∈ (oppAlgebra A.toDGA).grading 0 := by
        rw [O.mem_grading_iff, e.apply_symm_apply]; exact A.idem_deg0 i.rev
      rw [hmul0_right _ _ hi0, hmul0_left _ _ hi0, e.apply_symm_apply, map_smul,
        e.apply_symm_apply, ← mul_assoc, hr]
    diag_inj := fun i r hr ↦ by
      have h1 := congrArg e hr
      rw [map_smul, e.apply_symm_apply, map_zero] at h1
      exact A.diag_inj i.rev r h1
    dim := A.dim
    basis := A.basis.map e.symm
    basisDeg := A.basisDeg
    basis_mem := fun α ↦ by
      rw [Module.Basis.map_apply, O.mem_grading_iff, e.apply_symm_apply]
      exact A.basis_mem α
    basisSrc := fun α ↦ (A.basisTgt α).rev
    basisTgt := fun α ↦ (A.basisSrc α).rev
    basis_idem := fun α ↦ by
      apply e.injective
      have hs0 : e.symm (A.idem (A.basisTgt α).rev.rev) ∈ (oppAlgebra A.toDGA).grading 0 := by
        rw [O.mem_grading_iff, e.apply_symm_apply]; exact A.idem_deg0 _
      have ht0 : e.symm (A.idem (A.basisSrc α).rev.rev) ∈ (oppAlgebra A.toDGA).grading 0 := by
        rw [O.mem_grading_iff, e.apply_symm_apply]; exact A.idem_deg0 _
      rw [hmul0_right _ _ ht0, hmul0_left _ _ hs0, Module.Basis.map_apply,
        e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply,
        Fin.rev_rev, Fin.rev_rev, ← mul_assoc, A.basis_idem α] }

/-- Helper: multiplying a degree-0 pure tensor on the left/right in `A.tensorProduct B` has no sign. -/
private lemma gradedTensor_mul_tmul_deg0 {A B : DifferentialGradedAlgebra.{0, 0} R}
    (a₁ a₂ : A.A) (b₁ b₂ : B.A) (hb₁ : b₁ ∈ B.grading 0) :
    ((a₁ ᵍ⊗ₜ[R] b₁ : A.grading ᵍ⊗[R] B.grading) *
      (a₂ ᵍ⊗ₜ[R] b₂ : A.grading ᵍ⊗[R] B.grading)) =
    ((a₁ * a₂) ᵍ⊗ₜ[R] (b₁ * b₂) : A.grading ᵍ⊗[R] B.grading) := by
  induction a₂ using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp [GradedTensorProduct.tmul]
  | add x y hx hy => rw [tmul_add_left, mul_add, hx, hy, mul_add, tmul_add_left]
  | @homogeneous p a₂ =>
    simpa using GradedTensorProduct.tmul_coe_mul_coe_tmul A.grading B.grading a₁ ⟨b₁, hb₁⟩ a₂ b₂

private lemma gradedTensor_mul_tmul_deg0_right {A B : DifferentialGradedAlgebra.{0, 0} R}
    (a₁ a₂ : A.A) (b₁ b₂ : B.A) (ha₂ : a₂ ∈ A.grading 0) :
    ((a₁ ᵍ⊗ₜ[R] b₁ : A.grading ᵍ⊗[R] B.grading) *
      (a₂ ᵍ⊗ₜ[R] b₂ : A.grading ᵍ⊗[R] B.grading)) =
    ((a₁ * a₂) ᵍ⊗ₜ[R] (b₁ * b₂) : A.grading ᵍ⊗[R] B.grading) := by
  induction b₁ using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp [GradedTensorProduct.tmul]
  | add x y hx hy => rw [tmul_add_right, add_mul, hx, hy, add_mul, tmul_add_right]
  | @homogeneous q b₁ =>
    simpa using GradedTensorProduct.tmul_coe_mul_coe_tmul A.grading B.grading a₁ b₁ ⟨a₂, ha₂⟩ b₂

/-- Coordinate functional `e_i A e_i → R` for a vertex `i` of a `FiniteDirectedDGA`. -/
private noncomputable def diagCoord (A : FiniteDirectedDGA R) (i : Fin A.numVertices) :
    A.toDGA.A →ₗ[R] R where
  toFun a := (A.diag_eq i a).choose
  map_add' a₁ a₂ := sub_eq_zero.mp (A.diag_inj i _ (by
    have h12 := (A.diag_eq i (a₁ + a₂)).choose_spec
    have h1 := (A.diag_eq i a₁).choose_spec
    have h2 := (A.diag_eq i a₂).choose_spec
    rw [sub_smul, add_smul, ← h12, ← h1, ← h2, mul_add, add_mul, sub_self]))
  map_smul' c a := sub_eq_zero.mp (A.diag_inj i _ (by
    have hca := (A.diag_eq i (c • a)).choose_spec
    have ha := (A.diag_eq i a).choose_spec
    change ((A.diag_eq i (c • a)).choose - c * (A.diag_eq i a).choose) • A.idem i = 0
    rw [sub_smul, mul_smul, ← hca, ← ha, mul_smul_comm, smul_mul_assoc, sub_self]))

private lemma diagCoord_idem (A : FiniteDirectedDGA R) (i : Fin A.numVertices) :
    diagCoord A i (A.idem i) = 1 := sub_eq_zero.mp (A.diag_inj i _ (by
  have hi := (A.diag_eq i (A.idem i)).choose_spec
  change ((A.diag_eq i (A.idem i)).choose - 1) • A.idem i = 0
  rw [sub_smul, one_smul, ← hi, A.idem_self, A.idem_self, sub_self]))

private lemma tensorFD_lex_lt {m n : ℕ} {k₁ k₂ : Fin (m * n)} (hlt : k₂ < k₁) :
    (finProdFinEquiv.symm k₂).1 < (finProdFinEquiv.symm k₁).1 ∨
      ((finProdFinEquiv.symm k₂).1 = (finProdFinEquiv.symm k₁).1 ∧
        (finProdFinEquiv.symm k₂).2 < (finProdFinEquiv.symm k₁).2) := by
  have hk : k₂.val < k₁.val := hlt
  have h1 : (finProdFinEquiv.symm k₁).1.val * n + (finProdFinEquiv.symm k₁).2.val = k₁.val := by
    have := congrArg Fin.val (finProdFinEquiv.apply_symm_apply k₁)
    simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using this
  have h2 : (finProdFinEquiv.symm k₂).1.val * n + (finProdFinEquiv.symm k₂).2.val = k₂.val := by
    have := congrArg Fin.val (finProdFinEquiv.apply_symm_apply k₂)
    simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using this
  have hlt1 : (finProdFinEquiv.symm k₁).2.val < n := (finProdFinEquiv.symm k₁).2.isLt
  have hlt2 : (finProdFinEquiv.symm k₂).2.val < n := (finProdFinEquiv.symm k₂).2.isLt
  by_cases heq : (finProdFinEquiv.symm k₂).1.val = (finProdFinEquiv.symm k₁).1.val
  · right
    refine ⟨Fin.ext heq, ?_⟩
    change (finProdFinEquiv.symm k₂).2.val < (finProdFinEquiv.symm k₁).2.val
    rw [heq] at h2; omega
  · left
    change (finProdFinEquiv.symm k₂).1.val < (finProdFinEquiv.symm k₁).1.val
    by_contra hge
    have hle : (finProdFinEquiv.symm k₁).1.val + 1 ≤ (finProdFinEquiv.symm k₂).1.val := by omega
    have hmul : ((finProdFinEquiv.symm k₁).1.val + 1) * n ≤
        (finProdFinEquiv.symm k₂).1.val * n := Nat.mul_le_mul_right n hle
    rw [Nat.add_mul, one_mul] at hmul
    omega

noncomputable def tensorFDBasis (A B : FiniteDirectedDGA R) :
    Module.Basis (Fin (A.dim * B.dim)) R (A.toDGA.tensorProduct B.toDGA).A :=
  ((A.basis.tensorProduct B.basis).map
    (GradedTensorProduct.of R A.toDGA.grading B.toDGA.grading)).reindex finProdFinEquiv

private lemma tensorFDBasis_apply (A B : FiniteDirectedDGA R) (γ : Fin (A.dim * B.dim)) :
    tensorFDBasis A B γ =
      ((A.basis (finProdFinEquiv.symm γ).1 ᵍ⊗ₜ[R] B.basis (finProdFinEquiv.symm γ).2 :
        A.toDGA.grading ᵍ⊗[R] B.toDGA.grading)) := by
  rw [tensorFDBasis, Module.Basis.reindex_apply, Module.Basis.map_apply]
  change GradedTensorProduct.of R A.toDGA.grading B.toDGA.grading
      ((A.basis.tensorProduct B.basis) (finProdFinEquiv.symm γ)) =
    GradedTensorProduct.of R A.toDGA.grading B.toDGA.grading
      (A.basis (finProdFinEquiv.symm γ).1 ⊗ₜ[R] B.basis (finProdFinEquiv.symm γ).2)
  congr 1
  exact Module.Basis.tensorProduct_apply A.basis B.basis
    (finProdFinEquiv.symm γ).1 (finProdFinEquiv.symm γ).2

/-- The graded tensor product of two finite directed DG `R`-algebras is finite directed
(with vertices ordered lexicographically via `finProdFinEquiv`). -/
noncomputable def tensorFD (A B : FiniteDirectedDGA R) : FiniteDirectedDGA R :=
  let eOf := GradedTensorProduct.of R A.toDGA.grading B.toDGA.grading
  let prodV : Fin A.numVertices × Fin B.numVertices ≃ Fin (A.numVertices * B.numVertices) :=
    finProdFinEquiv
  let prodB : Fin A.dim × Fin B.dim ≃ Fin (A.dim * B.dim) := finProdFinEquiv
  have htmul_mem : ∀ (i j : ℤ) (a : A.toDGA.A) (b : B.toDGA.A),
      a ∈ A.toDGA.grading i → b ∈ B.toDGA.grading j →
      ((a ᵍ⊗ₜ[R] b : A.toDGA.grading ᵍ⊗[R] B.toDGA.grading)) ∈
        (A.toDGA.tensorProduct B.toDGA).grading (i + j) :=
    fun i j a b ha hb ↦ tmul_mem_grading A.toDGA B.toDGA i j a b ha hb
  { toDGA := A.toDGA.tensorProduct B.toDGA
    numVertices := A.numVertices * B.numVertices
    idem := fun k ↦
      let p := prodV.symm k
      ((A.idem p.1 ᵍ⊗ₜ[R] B.idem p.2 : A.toDGA.grading ᵍ⊗[R] B.toDGA.grading))
    idem_mul := fun k₁ k₂ ↦ by
      dsimp only
      rw [gradedTensor_mul_tmul_deg0 _ _ _ _ (B.idem_deg0 _), A.idem_mul, B.idem_mul]
      by_cases h : k₁ = k₂
      · subst h; simp
      · rw [if_neg h]
        have hp : prodV.symm k₁ ≠ prodV.symm k₂ := fun heq ↦ h (prodV.symm.injective heq)
        by_cases h1 : (prodV.symm k₁).1 = (prodV.symm k₂).1
        · have h2 : (prodV.symm k₁).2 ≠ (prodV.symm k₂).2 := fun h2 ↦ hp (Prod.ext h1 h2)
          simp [h1, h2, GradedTensorProduct.tmul]
        · simp [h1, GradedTensorProduct.tmul]
    sum_idem := by
      rw [← Equiv.sum_comp prodV]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i : Fin A.numVertices,
          ∑ j : Fin B.numVertices,
            ((A.idem i ᵍ⊗ₜ[R] B.idem j : A.toDGA.grading ᵍ⊗[R] B.toDGA.grading)) =
          ((A.idem i ᵍ⊗ₜ[R] (1 : B.toDGA.A) : A.toDGA.grading ᵍ⊗[R] B.toDGA.grading)) := by
        intro i
        change ∑ j, eOf (A.idem i ⊗ₜ[R] B.idem j) = eOf (A.idem i ⊗ₜ[R] 1)
        rw [← map_sum, ← TensorProduct.tmul_sum, B.sum_idem]
      simp_rw [hinner]
      change ∑ i, eOf (A.idem i ⊗ₜ[R] (1 : B.toDGA.A)) = 1
      rw [← map_sum, ← TensorProduct.sum_tmul, A.sum_idem]
      exact GradedTensorProduct.of_one A.toDGA.grading B.toDGA.grading
    idem_deg0 := fun k ↦ by
      simpa using htmul_mem 0 0 _ _ (A.idem_deg0 _) (B.idem_deg0 _)
    idem_d := fun k ↦ by
      change tensorProductDifferential A.toDGA B.toDGA
        ((A.idem (prodV.symm k).1 ᵍ⊗ₜ[R] B.idem (prodV.symm k).2 :
          A.toDGA.grading ᵍ⊗[R] B.toDGA.grading)) = 0
      rw [tensorProductDifferential_tmul_aux A.toDGA B.toDGA 0
        ⟨A.idem (prodV.symm k).1, A.idem_deg0 _⟩ (B.idem (prodV.symm k).2),
        A.idem_d, B.idem_d]
      simp [GradedTensorProduct.tmul]
    directed := fun k₁ k₂ hlt x ↦ by
      obtain ⟨t, rfl⟩ := eOf.surjective x
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ =>
        rw [map_add, mul_add, add_mul, h₁, h₂, add_zero]
      | tmul a b =>
        change (((A.idem (prodV.symm k₁).1 ᵍ⊗ₜ[R] B.idem (prodV.symm k₁).2 :
            A.toDGA.grading ᵍ⊗[R] B.toDGA.grading) *
          (a ᵍ⊗ₜ[R] b : A.toDGA.grading ᵍ⊗[R] B.toDGA.grading)) *
          (A.idem (prodV.symm k₂).1 ᵍ⊗ₜ[R] B.idem (prodV.symm k₂).2 :
            A.toDGA.grading ᵍ⊗[R] B.toDGA.grading)) = 0
        rw [gradedTensor_mul_tmul_deg0 _ _ _ _ (B.idem_deg0 _),
          gradedTensor_mul_tmul_deg0_right _ _ _ _ (A.idem_deg0 _)]
        rcases tensorFD_lex_lt hlt with hA | ⟨_, hB⟩
        · rw [A.directed _ _ hA a]; simp [GradedTensorProduct.tmul]
        · rw [B.directed _ _ hB b]; simp [GradedTensorProduct.tmul]
    diag_eq := fun k x ↦ by
      obtain ⟨t, rfl⟩ := eOf.surjective x
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ =>
        obtain ⟨r₁, hr₁⟩ := h₁
        obtain ⟨r₂, hr₂⟩ := h₂
        exact ⟨r₁ + r₂, by rw [map_add, mul_add, add_mul, hr₁, hr₂, add_smul]⟩
      | tmul a b =>
        obtain ⟨rA, hrA⟩ := A.diag_eq (prodV.symm k).1 a
        obtain ⟨rB, hrB⟩ := B.diag_eq (prodV.symm k).2 b
        refine ⟨rA * rB, ?_⟩
        change (((A.idem (prodV.symm k).1 ᵍ⊗ₜ[R] B.idem (prodV.symm k).2 :
            A.toDGA.grading ᵍ⊗[R] B.toDGA.grading) *
          (a ᵍ⊗ₜ[R] b : A.toDGA.grading ᵍ⊗[R] B.toDGA.grading)) *
          (A.idem (prodV.symm k).1 ᵍ⊗ₜ[R] B.idem (prodV.symm k).2 :
            A.toDGA.grading ᵍ⊗[R] B.toDGA.grading)) = _
        rw [gradedTensor_mul_tmul_deg0 _ _ _ _ (B.idem_deg0 _),
          gradedTensor_mul_tmul_deg0_right _ _ _ _ (A.idem_deg0 _), hrA, hrB]
        change eOf ((rA • A.idem (prodV.symm k).1) ⊗ₜ[R] (rB • B.idem (prodV.symm k).2)) =
          (rA * rB) • eOf (A.idem (prodV.symm k).1 ⊗ₜ[R] B.idem (prodV.symm k).2)
        rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, map_smul]
    diag_inj := fun k r hr ↦ by
      have h1 : r • (A.idem (prodV.symm k).1 ⊗ₜ[R] B.idem (prodV.symm k).2) = 0 := by
        have h0 := congrArg eOf.symm hr
        change eOf.symm (r • eOf (A.idem (prodV.symm k).1 ⊗ₜ[R] B.idem (prodV.symm k).2)) =
          eOf.symm 0 at h0
        rwa [map_smul, map_zero, eOf.symm_apply_apply] at h0
      let fAB : A.toDGA.A ⊗[R] B.toDGA.A →ₗ[R] R :=
        TensorProduct.lift
          ((LinearMap.lsmul R R).comp (diagCoord A (prodV.symm k).1)
            |>.flip.comp (diagCoord B (prodV.symm k).2) |>.flip)
      have hval := congrArg fAB h1
      simp only [fAB, map_smul, map_zero, TensorProduct.lift.tmul, LinearMap.flip_apply,
        LinearMap.comp_apply, LinearMap.lsmul_apply, diagCoord_idem, smul_eq_mul, mul_one] at hval
      exact hval
    dim := A.dim * B.dim
    basis := tensorFDBasis A B
    basisDeg := fun γ ↦ A.basisDeg (prodB.symm γ).1 + B.basisDeg (prodB.symm γ).2
    basis_mem := fun γ ↦ by
      rw [tensorFDBasis_apply]
      exact htmul_mem _ _ _ _ (A.basis_mem _) (B.basis_mem _)
    basisSrc := fun γ ↦ prodV (A.basisSrc (prodB.symm γ).1, B.basisSrc (prodB.symm γ).2)
    basisTgt := fun γ ↦ prodV (A.basisTgt (prodB.symm γ).1, B.basisTgt (prodB.symm γ).2)
    basis_idem := fun γ ↦ by
      dsimp only
      rw [tensorFDBasis_apply, prodV.symm_apply_apply, prodV.symm_apply_apply,
        gradedTensor_mul_tmul_deg0 _ _ _ _ (B.idem_deg0 _),
        gradedTensor_mul_tmul_deg0_right _ _ _ _ (A.idem_deg0 _),
        A.basis_idem, B.basis_idem] }

/-- The enveloping algebra `Aᵉ = Aᵒᵖ ⊗_R A` of a finite directed DG `R`-algebra is finite directed. -/
noncomputable def envelopingFD (A : FiniteDirectedDGA R) : FiniteDirectedDGA R :=
  (A.oppFD).tensorFD A

/-- The trivial 1-vertex degree-0 finite directed DG `R`-algebra `R` (useful for base change). -/
noncomputable def baseRingFD (R : Type 0) [CommRing R] : FiniteDirectedDGA R where
  toDGA := degreeZero R R
  numVertices := 1
  idem := fun _ ↦ 1
  idem_mul := fun i j ↦ by
    have : i = j := Subsingleton.elim i j
    simp [this]
  sum_idem := by simp
  idem_deg0 := fun _ ↦ by simp [degreeZero, degreeZeroGrading]
  idem_d := fun _ ↦ rfl
  directed := fun i j h _ ↦ absurd (Subsingleton.elim i j) (ne_of_gt h)
  diag_eq := fun _ a ↦ ⟨a, by simp⟩
  diag_inj := fun _ r hr ↦ by simpa using hr
  dim := 1
  basis := Module.Basis.singleton (Fin 1) R
  basisDeg := fun _ ↦ 0
  basis_mem := fun _ ↦ by simp [degreeZero, degreeZeroGrading]
  basisSrc := fun _ ↦ 0
  basisTgt := fun _ ↦ 0
  basis_idem := fun _ ↦ by simp

/-- Base change of a finite directed DG `R`-algebra along `R → R'` (`A ⊗_R R'`), viewed as a
finite directed DG `R'`-algebra when equipped with its natural `R'`-algebra structure, or as a
finite free `R'`-module. Here we provide the `R'`-basis on `(A.toDGA.baseChange R').A`. -/
lemma baseChange_idem_mul {R' : Type 0} [CommRing R'] [Algebra R R'] (A : FiniteDirectedDGA R)
    (i j : Fin A.numVertices) :
    ((A.idem i ᵍ⊗ₜ[R] (1 : R') : A.toDGA.grading ᵍ⊗[R] (degreeZero R R').grading) *
      (A.idem j ᵍ⊗ₜ[R] (1 : R') : A.toDGA.grading ᵍ⊗[R] (degreeZero R R').grading)) =
    if i = j then (A.idem i ᵍ⊗ₜ[R] (1 : R') : A.toDGA.grading ᵍ⊗[R] (degreeZero R R').grading)
    else 0 := by
  have h10 : (1 : R') ∈ (degreeZero R R').grading 0 := by simp [degreeZeroGrading]
  rw [gradedTensor_mul_tmul_deg0 _ _ _ _ h10, A.idem_mul, mul_one]
  split_ifs <;> simp [GradedTensorProduct.tmul]

end Operations

/-! ## Section 3: Even vertex-shift regrading -/

section RegradeEven

variable {R : Type 0} [CommRing R] (A : FiniteDirectedDGA R) (s : Fin A.numVertices → ℤ)

/-- Shifted degree of basis element `α` under even vertex shifts `2 * s i`. -/
def shiftedBasisDeg (α : Fin A.dim) : ℤ :=
  A.basisDeg α + 2 * (s (A.basisTgt α) - s (A.basisSrc α))

/-- The regraded degree-`n` submodule: spanned by basis elements with `shiftedBasisDeg α = n`. -/
noncomputable def regradeEvenGrading (n : ℤ) : Submodule R A.toDGA.A :=
  Submodule.span R {b : A.toDGA.A | ∃ α : Fin A.dim, A.shiftedBasisDeg s α = n ∧ b = A.basis α}

lemma basis_mem_regradeEvenGrading (α : Fin A.dim) :
    A.basis α ∈ A.regradeEvenGrading s (A.shiftedBasisDeg s α) :=
  Submodule.subset_span ⟨α, rfl, rfl⟩

/-- Characterize membership in `regradeEvenGrading s n` via basis coordinates! -/
lemma mem_regradeEvenGrading_iff (n : ℤ) (a : A.toDGA.A) :
    a ∈ A.regradeEvenGrading s n ↔
      ∀ α : Fin A.dim, A.basis.repr a α ≠ 0 → A.shiftedBasisDeg s α = n := by
  constructor
  · intro ha
    refine Submodule.span_induction
      (p := fun x _ ↦ ∀ α : Fin A.dim, A.basis.repr x α ≠ 0 → A.shiftedBasisDeg s α = n)
      ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨α₀, hdeg, rfl⟩ α hne
      rw [A.basis.repr_self] at hne
      have hEq : α₀ = α := by
        by_contra h
        exact hne (Finsupp.single_eq_of_ne (Ne.symm h))
      subst hEq; exact hdeg
    · intro α h; rw [map_zero] at h; exact absurd rfl h
    · intro x y _ _ hx hy α hne
      rw [map_add, Finsupp.add_apply] at hne
      by_cases hx0 : A.basis.repr x α = 0
      · rw [hx0, zero_add] at hne; exact hy α hne
      · exact hx α hx0
    · intro c x _ hx α hne
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hne
      exact hx α (right_ne_zero_of_mul hne)
  · intro h
    rw [← A.basis.sum_repr a]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    by_cases h0 : A.basis.repr a α = 0
    · rw [h0, zero_smul]; exact Submodule.zero_mem _
    · rw [← h α h0]
      exact Submodule.smul_mem _ _ (A.basis_mem_regradeEvenGrading s α)

/-- Characterize membership in `A.toDGA.grading n` via basis coordinates! -/
lemma mem_grading_iff_basis (n : ℤ) (a : A.toDGA.A) :
    a ∈ A.toDGA.grading n ↔
      ∀ α : Fin A.dim, A.basis.repr a α ≠ 0 → A.basisDeg α = n := by
  constructor
  · intro ha α hne
    by_contra hdeg
    -- Decompose `a = ∑ β, c_β • b_β` and project to degree `basisDeg α` vs `n`.
    have hproj : ((DirectSum.decompose A.toDGA.grading a (A.basisDeg α)) : A.toDGA.A) = 0 :=
      DirectSum.decompose_of_mem_ne A.toDGA.grading ha (Ne.symm hdeg)
    let dec := DirectSum.decomposeAddEquiv A.toDGA.grading
    have hsum : ((dec a (A.basisDeg α)) : A.toDGA.A) =
        ∑ β : Fin A.dim, if A.basisDeg β = A.basisDeg α then A.basis.repr a β • A.basis β else 0 := by
      conv_lhs => rw [← A.basis.sum_repr a]
      change ((A.toDGA.grading (A.basisDeg α)).subtype.toAddMonoidHom
        (DFinsupp.evalAddMonoidHom (A.basisDeg α)
          (dec (∑ β, A.basis.repr a β • A.basis β)))) = _
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      by_cases hβ : A.basisDeg β = A.basisDeg α
      · rw [if_pos hβ]
        have hmem : A.basis.repr a β • A.basis β ∈ A.toDGA.grading (A.basisDeg α) := by
          rw [← hβ]; exact Submodule.smul_mem _ _ (A.basis_mem β)
        exact DirectSum.decompose_of_mem_same A.toDGA.grading hmem
      · rw [if_neg hβ]
        exact DirectSum.decompose_of_mem_ne A.toDGA.grading
          (Submodule.smul_mem _ _ (A.basis_mem β)) hβ
    have hzero : (∑ β : Fin A.dim,
        if A.basisDeg β = A.basisDeg α then A.basis.repr a β • A.basis β else 0) = 0 :=
      hsum.symm.trans hproj
    have hcoord := congrArg (fun x ↦ A.basis.repr x α) hzero
    rw [map_sum, map_zero, finsupp_sum_apply, Finsupp.zero_apply] at hcoord
    have hterm : ∀ β : Fin A.dim,
        A.basis.repr (if A.basisDeg β = A.basisDeg α then A.basis.repr a β • A.basis β else 0) α =
        if β = α then A.basis.repr a α else 0 := by
      intro β
      by_cases hβα : β = α
      · subst hβα; simp
      · rw [if_neg hβα]
        split_ifs with hβ
        · rw [map_smul, Finsupp.smul_apply, A.basis.repr_self,
            Finsupp.single_eq_of_ne (Ne.symm hβα), smul_zero]
        · rw [map_zero]; rfl
    simp_rw [hterm] at hcoord
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ α)] at hcoord
    exact hne hcoord
  · intro h
    rw [← A.basis.sum_repr a]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    by_cases h0 : A.basis.repr a α = 0
    · rw [h0, zero_smul]; exact Submodule.zero_mem _
    · rw [← h α h0]
      exact Submodule.smul_mem _ _ (A.basis_mem α)

/-- Vertex-piece coordinate lemma: if `e_i * a * e_j = a` and `A.basis.repr a α ≠ 0`, then
`basisSrc α = i` and `basisTgt α = j`. -/
lemma basisSrc_tgt_of_idem_mul_idem {i j : Fin A.numVertices} {a : A.toDGA.A}
    (ha : A.idem i * a * A.idem j = a) {α : Fin A.dim} (hα : A.basis.repr a α ≠ 0) :
    A.basisSrc α = i ∧ A.basisTgt α = j := by
  have h1 : A.idem i * a * A.idem j =
      ∑ β : Fin A.dim, if A.basisSrc β = i ∧ A.basisTgt β = j then
        A.basis.repr a β • A.basis β else 0 := by
    conv_lhs => rw [← A.basis.sum_repr a]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]
    conv_lhs => rw [← A.basis_idem β]
    rw [← mul_assoc (A.idem i), ← mul_assoc (A.idem i), A.idem_mul,
      mul_assoc _ (A.idem (A.basisTgt β)), A.idem_mul]
    by_cases hs : i = A.basisSrc β
    · by_cases ht : A.basisTgt β = j
      · subst hs; subst ht; simp [A.basis_idem β]
      · simp [hs, ht]
    · have hs' : A.basisSrc β ≠ i := Ne.symm hs
      simp [hs, hs']
  rw [ha] at h1
  have hcoord := congrArg (fun x ↦ A.basis.repr x α) h1
  rw [map_sum, finsupp_sum_apply] at hcoord
  have hterm : ∀ β : Fin A.dim,
      A.basis.repr (if A.basisSrc β = i ∧ A.basisTgt β = j then
        A.basis.repr a β • A.basis β else 0) α =
      if β = α then (if A.basisSrc α = i ∧ A.basisTgt α = j then A.basis.repr a α else 0) else 0 := by
    intro β
    by_cases hβα : β = α
    · subst hβα
      by_cases hst : A.basisSrc β = i ∧ A.basisTgt β = j
      · simp [hst]
      · simp [hst]
    · rw [if_neg hβα]
      split_ifs
      · rw [map_smul, Finsupp.smul_apply, A.basis.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hβα), smul_zero]
      · rw [map_zero]; rfl
  simp_rw [hterm] at hcoord
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ α)] at hcoord
  by_contra hnot
  rw [if_neg hnot] at hcoord
  exact hα hcoord

/-- Direct sum decomposition for `regradeEvenGrading s`. -/
@[instance_reducible]
noncomputable def regradeEvenDecomposition :
    DirectSum.Decomposition (A.regradeEvenGrading s) where
  decompose' a :=
    ∑ α : Fin A.dim,
      DirectSum.of (fun n : ℤ ↦ A.regradeEvenGrading s n) (A.shiftedBasisDeg s α)
        ⟨A.basis.repr a α • A.basis α,
          Submodule.smul_mem _ _ (A.basis_mem_regradeEvenGrading s α)⟩
  left_inv a := by
    change DirectSum.coeAddMonoidHom (A.regradeEvenGrading s) _ = a
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact A.basis.sum_repr a
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      simp only [map_zero, Finsupp.zero_apply, zero_smul]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have h0 : (⟨0, Submodule.zero_mem _⟩ :
          A.regradeEvenGrading s (A.shiftedBasisDeg s α)) = 0 := Subtype.ext rfl
      rw [h0, map_zero]
    | add x₁ x₂ h₁ h₂ =>
      simp only [map_add, Finsupp.add_apply, add_smul]
      have hterm : ∀ α : Fin A.dim,
          DirectSum.of (fun n : ℤ ↦ A.regradeEvenGrading s n) (A.shiftedBasisDeg s α)
            ⟨A.basis.repr (DirectSum.coeAddMonoidHom (A.regradeEvenGrading s) x₁) α • A.basis α +
              A.basis.repr (DirectSum.coeAddMonoidHom (A.regradeEvenGrading s) x₂) α • A.basis α,
              _⟩ =
          DirectSum.of (fun n : ℤ ↦ A.regradeEvenGrading s n) (A.shiftedBasisDeg s α)
            ⟨A.basis.repr (DirectSum.coeAddMonoidHom (A.regradeEvenGrading s) x₁) α • A.basis α,
              Submodule.smul_mem _ _ (A.basis_mem_regradeEvenGrading s α)⟩ +
          DirectSum.of (fun n : ℤ ↦ A.regradeEvenGrading s n) (A.shiftedBasisDeg s α)
            ⟨A.basis.repr (DirectSum.coeAddMonoidHom (A.regradeEvenGrading s) x₂) α • A.basis α,
              Submodule.smul_mem _ _ (A.basis_mem_regradeEvenGrading s α)⟩ := fun α ↦ by
        rw [← map_add]; rfl
      simp_rw [hterm, Finset.sum_add_distrib, h₁, h₂]
    | of n y =>
      rw [DirectSum.coeAddMonoidHom_of]
      have hy := (A.mem_regradeEvenGrading_iff s n y.1).mp y.2
      have hmem_term : ∀ α : Fin A.dim, A.basis.repr y.1 α • A.basis α ∈ A.regradeEvenGrading s n := by
        intro α
        by_cases h0 : A.basis.repr y.1 α = 0
        · rw [h0, zero_smul]; exact Submodule.zero_mem _
        · have hdeg := hy α h0
          have hmem : A.basis.repr y.1 α • A.basis α ∈
              A.regradeEvenGrading s (A.shiftedBasisDeg s α) :=
            Submodule.smul_mem _ _ (A.basis_mem_regradeEvenGrading s α)
          rwa [hdeg] at hmem
      have hsum_eq : ∑ α : Fin A.dim,
          DirectSum.of (fun m : ℤ ↦ A.regradeEvenGrading s m) (A.shiftedBasisDeg s α)
            ⟨A.basis.repr y.1 α • A.basis α,
              Submodule.smul_mem _ _ (A.basis_mem_regradeEvenGrading s α)⟩ =
          DirectSum.of (fun m : ℤ ↦ A.regradeEvenGrading s m) n
            ⟨∑ α : Fin A.dim, A.basis.repr y.1 α • A.basis α,
              Submodule.sum_mem _ fun α _ ↦ hmem_term α⟩ := by
        rw [show (⟨∑ α : Fin A.dim, A.basis.repr y.1 α • A.basis α,
              Submodule.sum_mem _ fun α _ ↦ hmem_term α⟩ : A.regradeEvenGrading s n) =
            ∑ α : Fin A.dim, ⟨A.basis.repr y.1 α • A.basis α, hmem_term α⟩
            from Subtype.ext (by simp)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        by_cases h0 : A.basis.repr y.1 α = 0
        · have h1 : (⟨A.basis.repr y.1 α • A.basis α,
              Submodule.smul_mem _ _ (A.basis_mem_regradeEvenGrading s α)⟩ :
              A.regradeEvenGrading s (A.shiftedBasisDeg s α)) = 0 :=
            Subtype.ext (by dsimp only; rw [h0, zero_smul]; rfl)
          have h2 : (⟨A.basis.repr y.1 α • A.basis α, hmem_term α⟩ :
              A.regradeEvenGrading s n) = 0 :=
            Subtype.ext (by dsimp only; rw [h0, zero_smul]; rfl)
          rw [h1, h2, map_zero, map_zero]
        · have hdeg := hy α h0
          have heq : ∀ (m : ℤ) (hm : A.shiftedBasisDeg s α = m) (hp : A.basis.repr y.1 α • A.basis α ∈ A.regradeEvenGrading s m),
              DirectSum.of (fun k : ℤ ↦ A.regradeEvenGrading s k) (A.shiftedBasisDeg s α)
                ⟨A.basis.repr y.1 α • A.basis α, Submodule.smul_mem _ _ (A.basis_mem_regradeEvenGrading s α)⟩ =
              DirectSum.of (fun k : ℤ ↦ A.regradeEvenGrading s k) m
                ⟨A.basis.repr y.1 α • A.basis α, hp⟩ := by
            rintro _ rfl _; rfl
          exact heq n hdeg (hmem_term α)
      change (∑ α : Fin A.dim,
        DirectSum.of (fun m : ℤ ↦ A.regradeEvenGrading s m) (A.shiftedBasisDeg s α)
          ⟨A.basis.repr y.1 α • A.basis α,
            Submodule.smul_mem _ _ (A.basis_mem_regradeEvenGrading s α)⟩) = _
      rw [hsum_eq]
      congr 1; apply Subtype.ext; exact A.basis.sum_repr y.1

/-- `regradeEvenGrading s` makes `A.toDGA.A` a graded algebra. -/
@[instance_reducible]
noncomputable def regradeEvenGradedAlgebra :
    GradedAlgebra (A.regradeEvenGrading s) :=
  letI := A.regradeEvenDecomposition s
  { one_mem := by
      rw [← A.sum_idem]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [A.mem_regradeEvenGrading_iff]
      intro α hα
      have hidem : A.idem i * A.idem i * A.idem i = A.idem i := by
        rw [A.idem_self, A.idem_self]
      obtain ⟨hs, ht⟩ := A.basisSrc_tgt_of_idem_mul_idem hidem hα
      have hdeg0 : A.basisDeg α = 0 := (A.mem_grading_iff_basis 0 (A.idem i)).mp (A.idem_deg0 i) α hα
      simp [shiftedBasisDeg, hdeg0, hs, ht]
    mul_mem := fun n m a b ha hb ↦ by
      rw [A.mem_regradeEvenGrading_iff] at ha hb ⊢
      rw [← A.basis.sum_repr a, ← A.basis.sum_repr b, Finset.sum_mul]
      intro γ hγ
      rw [map_sum, finsupp_sum_apply] at hγ
      obtain ⟨α, _, hαne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
      rw [Finset.mul_sum, map_sum, finsupp_sum_apply] at hαne
      obtain ⟨β, _, hβne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hαne
      rw [smul_mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul] at hβne
      have hα0 : A.basis.repr a α ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hβne)
      have hβ0 : A.basis.repr b β ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hβne)
      have hprod0 : A.basis.repr (A.basis α * A.basis β) γ ≠ 0 := right_ne_zero_of_mul hβne
      have hmatch : A.basisTgt α = A.basisSrc β := by
        by_contra hne
        have h0 : A.basis α * A.basis β = 0 := by
          rw [← A.basis_idem α, ← A.basis_idem β,
            mul_assoc (A.idem (A.basisSrc α) * A.basis α),
            ← mul_assoc (A.idem (A.basisTgt α)),
            ← mul_assoc (A.idem (A.basisTgt α)),
            A.idem_ne_mul hne, zero_mul, zero_mul, mul_zero]
        rw [h0, map_zero] at hprod0
        exact hprod0 rfl
      have hsrc_tgt : A.basisSrc γ = A.basisSrc α ∧ A.basisTgt γ = A.basisTgt β := by
        refine A.basisSrc_tgt_of_idem_mul_idem ?_ hprod0
        have hL : A.idem (A.basisSrc α) * A.basis α = A.basis α := by
          conv_lhs => rw [← A.basis_idem α]
          rw [← mul_assoc, ← mul_assoc, A.idem_self, A.basis_idem α]
        have hR : A.basis β * A.idem (A.basisTgt β) = A.basis β := by
          conv_lhs => rw [← A.basis_idem β]
          rw [mul_assoc, A.idem_self, A.basis_idem β]
        rw [← mul_assoc, hL, mul_assoc, hR]
      have hdeg_prod : A.basisDeg γ = A.basisDeg α + A.basisDeg β :=
        (A.mem_grading_iff_basis (A.basisDeg α + A.basisDeg β) _).mp
          (SetLike.mul_mem_graded (A.basis_mem α) (A.basis_mem β)) γ hprod0
      have hα_deg := ha α hα0
      have hβ_deg := hb β hβ0
      simp only [shiftedBasisDeg] at hα_deg hβ_deg ⊢
      rw [hdeg_prod, hsrc_tgt.1, hsrc_tgt.2]
      rw [hmatch] at hα_deg
      omega }

/-- The even-vertex-shifted underlying DG `R`-algebra. Marked `abbrev` on the carrier via `regradeEvenDGA`. -/
noncomputable def regradeEvenDGA : DifferentialGradedAlgebra.{0, 0} R where
  A := A.toDGA.A
  ring := A.toDGA.ring
  isAlg := A.toDGA.isAlg
  grading := A.regradeEvenGrading s
  gradedAlg := A.regradeEvenGradedAlgebra s
  d := A.toDGA.d
  d_comp_d := A.toDGA.d_comp_d
  d_mem := fun n a ha ↦ by
    rw [A.mem_regradeEvenGrading_iff] at ha ⊢
    rw [← A.basis.sum_repr a, map_sum]
    intro β hβ
    rw [map_sum, finsupp_sum_apply] at hβ
    obtain ⟨α, _, hαne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] at hαne
    have hα0 : A.basis.repr a α ≠ 0 := left_ne_zero_of_mul hαne
    have hd0 : A.basis.repr (A.toDGA.d (A.basis α)) β ≠ 0 := right_ne_zero_of_mul hαne
    have hdidem : A.idem (A.basisSrc α) * A.toDGA.d (A.basis α) * A.idem (A.basisTgt α) =
        A.toDGA.d (A.basis α) := by
      have h1 := A.toDGA.leibniz 0 (A.basisDeg α) (A.idem (A.basisSrc α)) (A.basis α)
        (A.idem_deg0 _) (A.basis_mem α)
      rw [A.idem_d, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul] at h1
      have h2 := A.toDGA.leibniz (A.basisDeg α) 0 (A.idem (A.basisSrc α) * A.basis α)
        (A.idem (A.basisTgt α))
        (by simpa [zero_add] using SetLike.mul_mem_graded (A.idem_deg0 _) (A.basis_mem α))
        (A.idem_deg0 _)
      rw [A.idem_d, mul_zero, zsmul_zero, add_zero, A.basis_idem α, h1] at h2
      exact h2.symm
    obtain ⟨hs, ht⟩ := A.basisSrc_tgt_of_idem_mul_idem hdidem hd0
    have hdeg : A.basisDeg β = A.basisDeg α + 1 :=
      (A.mem_grading_iff_basis _ _).mp (A.toDGA.d_mem _ _ (A.basis_mem α)) β hd0
    have hα_deg := ha α hα0
    simp only [shiftedBasisDeg] at hα_deg ⊢
    rw [hdeg, hs, ht]; omega
  leibniz := fun n m a b ha hb ↦ by
    rw [A.mem_regradeEvenGrading_iff] at ha hb
    conv_lhs => rw [← A.basis.sum_repr a, ← A.basis.sum_repr b]
    conv_rhs => rw [← A.basis.sum_repr a, ← A.basis.sum_repr b]
    rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hα0 : A.basis.repr a α = 0
    · simp [hα0, map_zero]
    · rw [Finset.mul_sum, map_sum, Finset.mul_sum, map_sum, Finset.mul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      by_cases hβ0 : A.basis.repr b β = 0
      · simp [hβ0, map_zero]
      · have hα_deg : A.basisDeg α + 2 * (s (A.basisTgt α) - s (A.basisSrc α)) = n := ha α hα0
        have hsign : (n.negOnePow : ℤ) = ((A.basisDeg α).negOnePow : ℤ) := by
          have hev : (2 * (s (A.basisTgt α) - s (A.basisSrc α))).negOnePow = 1 :=
            Int.negOnePow_even _ ⟨s (A.basisTgt α) - s (A.basisSrc α), by ring⟩
          rw [← hα_deg, Int.negOnePow_add, hev, mul_one]
        rw [smul_mul_smul_comm, map_smul, A.toDGA.leibniz _ _ _ _ (A.basis_mem α) (A.basis_mem β),
          smul_add, map_smul, map_smul, smul_mul_smul_comm, smul_mul_smul_comm, hsign,
          smul_comm (A.basis.repr a α * A.basis.repr b β)]

/-- The even-vertex-shifted DG `R`-algebra `A.regradeEven s` (exact same ring, differential,
idempotents, and basis; degrees shifted by `2 * (s tgt - s src)`). -/
noncomputable abbrev regradeEven : FiniteDirectedDGA R where
  toDGA := A.regradeEvenDGA s
  numVertices := A.numVertices
  idem := A.idem
  idem_mul := A.idem_mul
  sum_idem := A.sum_idem
  idem_deg0 := fun i ↦ by
    change A.idem i ∈ A.regradeEvenGrading s 0
    rw [A.mem_regradeEvenGrading_iff]
    intro α hα
    have hidem : A.idem i * A.idem i * A.idem i = A.idem i := by
      rw [A.idem_self, A.idem_self]
    obtain ⟨hs, ht⟩ := A.basisSrc_tgt_of_idem_mul_idem hidem hα
    have hdeg0 := (A.mem_grading_iff_basis 0 (A.idem i)).mp (A.idem_deg0 i) α hα
    simp [shiftedBasisDeg, hdeg0, hs, ht]
  idem_d := A.idem_d
  directed := A.directed
  diag_eq := A.diag_eq
  diag_inj := A.diag_inj
  dim := A.dim
  basis := A.basis
  basisDeg := A.shiftedBasisDeg s
  basis_mem := A.basis_mem_regradeEvenGrading s
  basisSrc := A.basisSrc
  basisTgt := A.basisTgt
  basis_idem := A.basis_idem

/-- Nonpositive even vertex-shift regrading: `s i = -(M * i)` with `M = max 0 A.maxDeg + 1`. -/
def nonposShift (A : FiniteDirectedDGA R) : Fin A.numVertices → ℤ :=
  fun i ↦ -((max 0 A.maxDeg + 1) * (i.val : ℤ))

/-- `A.nonposRegrade` is nonpositive (`grading n = ⊥` for all `n > 0`) whenever `R` is nontrivial. -/
noncomputable abbrev nonposRegrade (A : FiniteDirectedDGA R) : FiniteDirectedDGA R :=
  A.regradeEven A.nonposShift

lemma nonposRegrade_grading_eq_bot [Nontrivial R] (A : FiniteDirectedDGA R) (n : ℤ) (hn : 0 < n) :
    (A.nonposRegrade).toDGA.grading n = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro a ha
  let a0 : A.toDGA.A := a
  have ha0 : a0 ∈ A.regradeEvenGrading A.nonposShift n := ha
  change a0 = 0
  apply A.basis.repr.injective
  ext α
  rw [map_zero, Finsupp.zero_apply]
  by_contra hne
  have hdeg : A.shiftedBasisDeg A.nonposShift α = n :=
    (A.mem_regradeEvenGrading_iff A.nonposShift n a0).mp ha0 α hne
  have hle : A.basisSrc α ≤ A.basisTgt α := A.basisSrc_le_basisTgt α
  have hM : 0 < max 0 A.maxDeg + 1 := by omega
  have hmax : A.basisDeg α ≤ max 0 A.maxDeg := le_trans (A.basisDeg_le_maxDeg α) (le_max_right _ _)
  by_cases heq : A.basisSrc α = A.basisTgt α
  · have h0 := A.basisDeg_eq_zero_of_src_eq_tgt α heq
    simp [shiftedBasisDeg, h0, heq] at hdeg
    omega
  · have hlt : (A.basisSrc α).val < (A.basisTgt α).val := lt_of_le_of_ne hle (fun h ↦ heq (Fin.ext h))
    have hdiff : 1 ≤ ((A.basisTgt α).val : ℤ) - ((A.basisSrc α).val : ℤ) := by omega
    have hneg : A.nonposShift (A.basisTgt α) - A.nonposShift (A.basisSrc α) ≤
        -(max 0 A.maxDeg + 1) := by
      simp only [nonposShift]
      nlinarith
    simp only [shiftedBasisDeg] at hdeg
    omega

/-! ### Module regrading functor `Mod^{dg}_A ⥤ Mod^{dg}_{A.regradeEven s}` -/

/-- The degree-`n` submodule of the regraded right DG module `regradeEvenMod A s M`:
`x ∈ grading' n` iff for every vertex `i`, `x · e_i ∈ M.grading (n - 2 * s i)`. -/
noncomputable def regradeEvenModGrading (M : DifferentialGradedModule.{0, 0, 0} A.toDGA) (n : ℤ) :
    Submodule R M.M where
  carrier := {x : M.M | ∀ i : Fin A.numVertices, MulOpposite.op (A.idem i) • x ∈ M.grading (n - 2 * s i)}
  zero_mem' i := by rw [smul_zero]; exact Submodule.zero_mem _
  add_mem' hx hy i := by rw [smul_add]; exact Submodule.add_mem _ (hx i) (hy i)
  smul_mem' r x hx i := by rw [smul_comm]; exact Submodule.smul_mem _ r (hx i)

lemma mem_regradeEvenModGrading_of_idem (M : DifferentialGradedModule.{0, 0, 0} A.toDGA)
    (i : Fin A.numVertices) (n : ℤ) {x : M.M} (hx : x ∈ M.grading (n - 2 * s i)) :
    MulOpposite.op (A.idem i) • x ∈ A.regradeEvenModGrading s M n := by
  intro j
  rw [← mul_smul, ← MulOpposite.op_mul, A.idem_mul]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    simpa [add_zero] using M.smul_mem _ 0 x (A.idem i) hx (A.idem_deg0 i)
  · rw [if_neg hij, MulOpposite.op_zero, zero_smul]
    exact Submodule.zero_mem _

lemma mem_regradeEvenModGrading_of_idem_mem (M : DifferentialGradedModule.{0, 0, 0} A.toDGA)
    (i : Fin A.numVertices) (n : ℤ) {x : M.M}
    (hx : MulOpposite.op (A.idem i) • x ∈ M.grading (n - 2 * s i)) :
    MulOpposite.op (A.idem i) • x ∈ A.regradeEvenModGrading s M n := by
  have h := A.mem_regradeEvenModGrading_of_idem s M i n hx
  rwa [← mul_smul, ← MulOpposite.op_mul, A.idem_self] at h

open Classical in
/-- Direct sum decomposition for `regradeEvenModGrading A s M`. -/
@[instance_reducible]
noncomputable def regradeEvenModDecomposition (M : DifferentialGradedModule.{0, 0, 0} A.toDGA) :
    DirectSum.Decomposition (A.regradeEvenModGrading s M) where
  decompose' x :=
    ∑ i : Fin A.numVertices,
      let dx := DirectSum.decompose M.grading (MulOpposite.op (A.idem i) • x)
      ∑ p ∈ dx.support,
        DirectSum.of (fun n : ℤ ↦ A.regradeEvenModGrading s M n) (p + 2 * s i)
          ⟨MulOpposite.op (A.idem i) • (dx p : M.M),
            A.mem_regradeEvenModGrading_of_idem s M i (p + 2 * s i)
              (by simp [add_sub_cancel_right])⟩
  left_inv x := by
    change DirectSum.coeAddMonoidHom (A.regradeEvenModGrading s M) _ = x
    rw [map_sum]
    have hinner : ∀ i : Fin A.numVertices,
        DirectSum.coeAddMonoidHom (A.regradeEvenModGrading s M)
          (∑ p ∈ (DirectSum.decompose M.grading (MulOpposite.op (A.idem i) • x)).support,
            DirectSum.of (fun n : ℤ ↦ A.regradeEvenModGrading s M n) (p + 2 * s i)
              ⟨MulOpposite.op (A.idem i) •
                ((DirectSum.decompose M.grading (MulOpposite.op (A.idem i) • x) p) : M.M),
                A.mem_regradeEvenModGrading_of_idem s M i (p + 2 * s i)
                  (by simp [add_sub_cancel_right])⟩) =
        MulOpposite.op (A.idem i) • x := by
      intro i
      rw [map_sum]
      simp only [DirectSum.coeAddMonoidHom_of]
      rw [← Finset.smul_sum, DirectSum.sum_support_decompose M.grading,
        ← mul_smul, ← MulOpposite.op_mul, A.idem_self]
    simp_rw [hinner]
    rw [← Finset.sum_smul]
    have hsum : ∑ i : Fin A.numVertices, MulOpposite.op (A.idem i) = MulOpposite.op (1 : A.toDGA.A) := by
      rw [← op_finset_sum, A.sum_idem]
    rw [hsum, MulOpposite.op_one, one_smul]
  right_inv y := by
    let f : M.M →+ ⨁ n : ℤ, A.regradeEvenModGrading s M n :=
      { toFun := fun x ↦
          ∑ i : Fin A.numVertices,
            ∑ p ∈ (DirectSum.decompose M.grading (MulOpposite.op (A.idem i) • x)).support,
              DirectSum.of (fun n : ℤ ↦ A.regradeEvenModGrading s M n) (p + 2 * s i)
                ⟨MulOpposite.op (A.idem i) •
                  ((DirectSum.decompose M.grading (MulOpposite.op (A.idem i) • x) p) : M.M),
                  A.mem_regradeEvenModGrading_of_idem s M i (p + 2 * s i)
                    (by simp [add_sub_cancel_right])⟩
        map_zero' := by
          simp only [smul_zero, DirectSum.decompose_zero, DFinsupp.support_zero,
            Finset.sum_empty, Finset.sum_const_zero]
        map_add' := fun a b ↦ by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          let da := DirectSum.decompose M.grading (MulOpposite.op (A.idem i) • a)
          let db := DirectSum.decompose M.grading (MulOpposite.op (A.idem i) • b)
          let dab := DirectSum.decompose M.grading (MulOpposite.op (A.idem i) • (a + b))
          have hdab : dab = da + db := by
            change DirectSum.decomposeAddEquiv M.grading (MulOpposite.op (A.idem i) • (a + b)) =
              DirectSum.decomposeAddEquiv M.grading (MulOpposite.op (A.idem i) • a) +
              DirectSum.decomposeAddEquiv M.grading (MulOpposite.op (A.idem i) • b)
            rw [smul_add, map_add]
          let S := da.support ∪ db.support
          have hsub_ab : dab.support ⊆ S := by rw [hdab]; exact DFinsupp.support_add
          have hsub_a : da.support ⊆ S := Finset.subset_union_left
          have hsub_b : db.support ⊆ S := Finset.subset_union_right
          have hext : ∀ (d : ⨁ p : ℤ, M.grading p) (hs : d.support ⊆ S),
              ∑ p ∈ d.support, DirectSum.of (fun n : ℤ ↦ A.regradeEvenModGrading s M n) (p + 2 * s i)
                ⟨MulOpposite.op (A.idem i) • (d p : M.M),
                  A.mem_regradeEvenModGrading_of_idem s M i (p + 2 * s i)
                    (by simp [add_sub_cancel_right])⟩ =
              ∑ p ∈ S, DirectSum.of (fun n : ℤ ↦ A.regradeEvenModGrading s M n) (p + 2 * s i)
                ⟨MulOpposite.op (A.idem i) • (d p : M.M),
                  A.mem_regradeEvenModGrading_of_idem s M i (p + 2 * s i)
                    (by simp [add_sub_cancel_right])⟩ := by
            intro d hs
            refine Finset.sum_subset hs fun p _ hp ↦ ?_
            have h0 : d p = 0 := DFinsupp.notMem_support_iff.mp hp
            have hsub0 : (⟨MulOpposite.op (A.idem i) • (d p : M.M),
                A.mem_regradeEvenModGrading_of_idem s M i (p + 2 * s i)
                  (by simp [add_sub_cancel_right])⟩ :
                A.regradeEvenModGrading s M (p + 2 * s i)) = 0 :=
              Subtype.ext (by dsimp only; rw [h0]; simp)
            rw [hsub0, map_zero]
          change (∑ p ∈ dab.support, _) = (∑ p ∈ da.support, _) + (∑ p ∈ db.support, _)
          rw [hext dab hsub_ab, hext da hsub_a, hext db hsub_b, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← map_add]; congr 1; apply Subtype.ext
          change MulOpposite.op (A.idem i) • (dab p : M.M) =
            MulOpposite.op (A.idem i) • (da p : M.M) + MulOpposite.op (A.idem i) • (db p : M.M)
          rw [hdab, DFinsupp.add_apply, Submodule.coe_add, smul_add] }
    change f (DirectSum.coeAddMonoidHom (A.regradeEvenModGrading s M) y) = y
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | of n z =>
      rw [DirectSum.coeAddMonoidHom_of]
      have hterm : ∀ i : Fin A.numVertices,
          ∑ p ∈ (DirectSum.decompose M.grading (MulOpposite.op (A.idem i) • z.1)).support,
            DirectSum.of (fun m : ℤ ↦ A.regradeEvenModGrading s M m) (p + 2 * s i)
              ⟨MulOpposite.op (A.idem i) •
                ((DirectSum.decompose M.grading (MulOpposite.op (A.idem i) • z.1) p) : M.M),
                A.mem_regradeEvenModGrading_of_idem s M i (p + 2 * s i)
                  (by simp [add_sub_cancel_right])⟩ =
          DirectSum.of (fun m : ℤ ↦ A.regradeEvenModGrading s M m) n
            ⟨MulOpposite.op (A.idem i) • z.1,
              A.mem_regradeEvenModGrading_of_idem_mem s M i n (z.2 i)⟩ := by
        intro i
        have hzi : MulOpposite.op (A.idem i) • z.1 ∈ M.grading (n - 2 * s i) := z.2 i
        let d := DirectSum.decompose M.grading (MulOpposite.op (A.idem i) • z.1)
        by_cases h0 : MulOpposite.op (A.idem i) • z.1 = 0
        · have hd0 : d = 0 := by simp [d, h0]
          have hsub0 : (⟨MulOpposite.op (A.idem i) • z.1,
              A.mem_regradeEvenModGrading_of_idem_mem s M i n (z.2 i)⟩ :
              A.regradeEvenModGrading s M n) = 0 := Subtype.ext h0
          change (∑ p ∈ d.support, _) = _
          rw [hd0, DFinsupp.support_zero, Finset.sum_empty, hsub0, map_zero]
        · have hsupp : d.support = {n - 2 * s i} := by
            ext p
            simp only [DFinsupp.mem_support_iff, Finset.mem_singleton]
            constructor
            · intro hp
              by_contra hne
              exact hp (Subtype.ext (DirectSum.decompose_of_mem_ne M.grading hzi (Ne.symm hne)))
            · rintro rfl
              intro heq
              have := congrArg Subtype.val heq
              rw [DirectSum.decompose_of_mem_same M.grading hzi] at this
              exact h0 this
          change (∑ p ∈ d.support, _) = _
          rw [hsupp, Finset.sum_singleton]
          have hidx : (n - 2 * s i) + 2 * s i = n := sub_add_cancel n (2 * s i)
          have hval : ((d (n - 2 * s i)) : M.M) = MulOpposite.op (A.idem i) • z.1 :=
            DirectSum.decompose_of_mem_same M.grading hzi
          have hval2 : MulOpposite.op (A.idem i) • ((d (n - 2 * s i)) : M.M) =
              MulOpposite.op (A.idem i) • z.1 := by
            rw [hval, ← mul_smul, ← MulOpposite.op_mul, A.idem_self]
          have hof_eq : ∀ (m : ℤ) (hm : (n - 2 * s i) + 2 * s i = m)
              (x₁ : A.regradeEvenModGrading s M ((n - 2 * s i) + 2 * s i))
              (x₂ : A.regradeEvenModGrading s M m), x₁.1 = x₂.1 →
              DirectSum.of (fun k : ℤ ↦ A.regradeEvenModGrading s M k) ((n - 2 * s i) + 2 * s i) x₁ =
                DirectSum.of (fun k : ℤ ↦ A.regradeEvenModGrading s M k) m x₂ := by
            rintro _ rfl x₁ x₂ hx; congr 1; exact Subtype.ext hx
          exact hof_eq n hidx _ _ hval2
      change (∑ i : Fin A.numVertices, _) = _
      simp_rw [hterm]
      rw [← map_sum]
      congr 1; apply Subtype.ext
      simp only [Submodule.coe_sum, ← Finset.sum_smul]
      have hsum : ∑ i : Fin A.numVertices, MulOpposite.op (A.idem i) = MulOpposite.op (1 : A.toDGA.A) := by
        rw [← op_finset_sum, A.sum_idem]
      rw [hsum, MulOpposite.op_one, one_smul]

/-- The regraded right DG module `A.regradeEvenMod s M : DifferentialGradedModule (A.regradeEven s).toDGA`. -/
noncomputable def regradeEvenMod (M : DifferentialGradedModule.{0, 0, 0} A.toDGA) :
    DifferentialGradedModule.{0, 0, 0} (A.regradeEven s).toDGA where
  M := M.M
  addCommGroup := M.addCommGroup
  module := M.module
  rmodule := M.rmodule
  isScalarTower := M.isScalarTower
  grading := A.regradeEvenModGrading s M
  decomposition := A.regradeEvenModDecomposition s M
  smul_mem := fun n m x a hx ha j ↦ by
    let a0 : A.toDGA.A := a
    have ha0 : a0 ∈ A.regradeEvenGrading s m := ha
    change MulOpposite.op (A.idem j) • (MulOpposite.op a0 • x) ∈ M.grading (n + m - 2 * s j)
    rw [← mul_smul, ← MulOpposite.op_mul, ← A.basis.sum_repr a0, Finset.sum_mul,
      op_finset_sum, Finset.sum_smul]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    by_cases hα0 : A.basis.repr a0 α = 0
    · simp [hα0]
    · rw [smul_mul_assoc, MulOpposite.op_smul, smul_assoc]
      refine Submodule.smul_mem _ _ ?_
      have hdeg : A.basisDeg α + 2 * (s (A.basisTgt α) - s (A.basisSrc α)) = m :=
        (A.mem_regradeEvenGrading_iff s m a0).mp ha0 α hα0
      have hmul : A.basis α * A.idem j =
          if A.basisTgt α = j then A.idem (A.basisSrc α) * A.basis α else 0 := by
        conv_lhs => rw [← A.basis_idem α]
        rw [mul_assoc _ (A.idem (A.basisTgt α)), A.idem_mul]
        by_cases htj : A.basisTgt α = j
        · subst htj
          rw [if_pos rfl, if_pos rfl, A.basis_idem α]
          conv_rhs => rw [← A.basis_idem α]
          rw [← mul_assoc, ← mul_assoc, A.idem_self, A.basis_idem α]
        · rw [if_neg htj, if_neg htj, mul_zero]
      rw [hmul]
      by_cases htj : A.basisTgt α = j
      · subst htj
        rw [if_pos rfl, MulOpposite.op_mul, mul_smul]
        have hmem := M.smul_mem (n - 2 * s (A.basisSrc α)) (A.basisDeg α)
          (MulOpposite.op (A.idem (A.basisSrc α)) • x) (A.basis α)
          (hx (A.basisSrc α)) (A.basis_mem α)
        have hidx : n - 2 * s (A.basisSrc α) + A.basisDeg α = n + m - 2 * s (A.basisTgt α) := by
          omega
        rwa [← hidx]
      · rw [if_neg htj, MulOpposite.op_zero, zero_smul]
        exact Submodule.zero_mem _
  d := M.d
  d_comp_d := M.d_comp_d
  d_mem := fun n x hx i ↦ by
    have hd_idem : ∀ y : M.M, M.d (MulOpposite.op (A.idem i) • y) =
        MulOpposite.op (A.idem i) • M.d y := fun y ↦ by
      induction y using DirectSum.Decomposition.inductionOn M.grading with
      | zero => simp [smul_zero, map_zero]
      | add y₁ y₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
      | @homogeneous p y =>
        rw [M.leibniz p 0 y.1 (A.idem i) y.2 (A.idem_deg0 i), A.idem_d,
          MulOpposite.op_zero, zero_smul, zsmul_zero, add_zero]
    rw [← hd_idem x]
    have hidx : n - 2 * s i + 1 = n + 1 - 2 * s i := by omega
    rw [← hidx]
    exact M.d_mem _ _ (hx i)
  leibniz := fun n m x a hx ha ↦ by
    let a0 : A.toDGA.A := a
    change M.d (MulOpposite.op a0 • x) =
      MulOpposite.op a0 • M.d x + (n.negOnePow : ℤ) • (MulOpposite.op (A.toDGA.d a0) • x)
    have hxsum : x = ∑ i : Fin A.numVertices, MulOpposite.op (A.idem i) • x := by
      rw [← Finset.sum_smul]
      have hsum : ∑ i : Fin A.numVertices, MulOpposite.op (A.idem i) = MulOpposite.op (1 : A.toDGA.A) := by
        rw [← op_finset_sum, A.sum_idem]
      rw [hsum, MulOpposite.op_one, one_smul]
    conv_lhs => rw [hxsum, ← A.basis.sum_repr a0]
    conv_rhs => rw [hxsum, ← A.basis.sum_repr a0]
    rw [Finset.smul_sum, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [op_finset_sum, Finset.sum_smul, map_sum,
      Finset.sum_smul, map_sum A.toDGA.d, op_finset_sum, Finset.sum_smul,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hα0 : A.basis.repr a0 α = 0
    · simp [hα0, map_zero]
    · have hsign : (n.negOnePow : ℤ) = ((n - 2 * s i).negOnePow : ℤ) := by
        have h1 : n = (n - 2 * s i) + 2 * s i := by omega
        have hev : (2 * s i).negOnePow = 1 := Int.negOnePow_even _ ⟨s i, by ring⟩
        conv_lhs => rw [h1, Int.negOnePow_add, hev, mul_one]
      rw [MulOpposite.op_smul, smul_assoc, map_smul,
        M.leibniz (n - 2 * s i) (A.basisDeg α) (MulOpposite.op (A.idem i) • x) (A.basis α)
          (hx i) (A.basis_mem α),
        smul_add, map_smul A.toDGA.d, MulOpposite.op_smul, smul_assoc, smul_assoc, hsign]
      congr 1
      exact smul_comm ((A.basis.repr a0) α) ((n - 2 * s i).negOnePow : ℤ) _

/-- Functor `Mod^{dg}_A ⥤ Mod^{dg}_{A.regradeEven s}` (identity on underlying maps!). -/
noncomputable def regradeEvenFunctor :
    DifferentialGradedModule.{0, 0, 0} A.toDGA ⥤
      DifferentialGradedModule.{0, 0, 0} (A.regradeEven s).toDGA where
  obj := A.regradeEvenMod s
  map {M N} f :=
    { toFun := f.toFun
      map_smul := f.map_smul
      map_grading := fun n x hx i ↦ by
        let x0 : M.M := x
        change MulOpposite.op (A.idem i) • f.toFun x0 ∈ N.grading (n - 2 * s i)
        rw [← f.map_smul x0 (A.idem i)]
        exact f.map_grading (n - 2 * s i) _ (hx i)
      map_d := f.map_d }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inversely regraded right DG module `Mod^{dg}_{A.regradeEven s} → Mod^{dg}_A`. -/
noncomputable def regradeEvenInvMod (M : DifferentialGradedModule.{0, 0, 0} (A.regradeEven s).toDGA) :
    DifferentialGradedModule.{0, 0, 0} A.toDGA where
  M := M.M
  addCommGroup := M.addCommGroup
  module := M.module
  rmodule := M.rmodule
  isScalarTower := M.isScalarTower
  grading := (A.regradeEven s).regradeEvenModGrading (-s) M
  decomposition := (A.regradeEven s).regradeEvenModDecomposition (-s) M
  smul_mem := fun n m x a hx ha ↦
    ((A.regradeEven s).regradeEvenMod (-s) M).smul_mem n m x a hx (by
      let a' : (A.regradeEven s).toDGA.A := a
      change a' ∈ (A.regradeEven s).regradeEvenGrading (-s) m
      rw [(A.regradeEven s).mem_regradeEvenGrading_iff]
      intro α hα
      have hdeg := (A.mem_grading_iff_basis m a).mp ha α hα
      simp only [regradeEven, shiftedBasisDeg, Pi.neg_apply]
      omega)
  d := M.d
  d_comp_d := M.d_comp_d
  d_mem := ((A.regradeEven s).regradeEvenMod (-s) M).d_mem
  leibniz := fun n m x a hx ha ↦
    ((A.regradeEven s).regradeEvenMod (-s) M).leibniz n m x a hx (by
      let a' : (A.regradeEven s).toDGA.A := a
      change a' ∈ (A.regradeEven s).regradeEvenGrading (-s) m
      rw [(A.regradeEven s).mem_regradeEvenGrading_iff]
      intro α hα
      have hdeg := (A.mem_grading_iff_basis m a).mp ha α hα
      simp only [regradeEven, shiftedBasisDeg, Pi.neg_apply]
      omega)

/-- The inverse functor `Mod^{dg}_{A.regradeEven s} ⥤ Mod^{dg}_A` (identity on underlying maps!). -/
noncomputable def regradeEvenInvFunctor :
    DifferentialGradedModule.{0, 0, 0} (A.regradeEven s).toDGA ⥤
      DifferentialGradedModule.{0, 0, 0} A.toDGA where
  obj := A.regradeEvenInvMod s
  map {M N} f :=
    { toFun := f.toFun
      map_smul := f.map_smul
      map_grading := fun n x hx i ↦ by
        let x0 : M.M := x
        change MulOpposite.op ((A.regradeEven s).idem i) • f.toFun x0 ∈ N.grading (n - 2 * (-s i))
        rw [← f.map_smul x0 ((A.regradeEven s).idem i)]
        exact f.map_grading (n - 2 * (-s i)) _ (hx i)
      map_d := f.map_d }
  map_id _ := rfl
  map_comp _ _ := rfl

end RegradeEven

end FiniteDirectedDGA

end IntegralARC.Lift
