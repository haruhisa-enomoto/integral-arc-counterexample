module

public import IntegralARC.Lift.FiniteDirected
public import IntegralARC.Lift.FieldFiberConservativity
public import IntegralARC.Line.SquareZeroExt
public import StacksFrontier.Algebra.DifferentialGraded.Module.CompactFiniteFree
public import StacksFrontier.Algebra.DifferentialGraded.Module.OrthogonalAcyclic
public import StacksFrontier.Algebra.DifferentialGraded.Module.MappingConeTriangle
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryCoproducts
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Vertex Projectives and 2-Step PID Vertex-Clearing Resolution over Finite Directed DGAs

Let `R` be a commutative ring and `A : FiniteDirectedDGA R`.
This file constructs:
1. The vertex projectives `vertexProj A i = e_i A` (`i : Fin A.numVertices`) as explicit direct
   summands of `regularModule A.toDGA`, with finite `R`-basis, bounded grading,
   `LeftOrthogonal (acyclic' A.toDGA)`, and `IsCompactObject`.
2. The inductive class `HasFiniteVertexCell A K` of finite vertex-projective cell modules
   (generated from zero and vertex projectives by shifts, `Fin`-indexed direct sums, mapping cones,
   and isomorphisms). Every member admits an explicit graded right-`A`-linear isomorphism to a
   finite direct sum of shifted vertex projectives (`HasFiniteVertexGradedBasis A K`), whence
   `Module.Free R K.M`, `Module.Finite R K.M`, bounded grading, `GradedSplitProjective K`,
   `LeftOrthogonal (acyclic' A.toDGA)`, and `IsCompactObject`.
3. Explicit vertex cohomology `vertexCohom A M i n = Z^n(M e_i) / B^n(M e_i)` and the exact
   cone isomorphism `vertexCohom A (coneModule f) i n ≃ₗ[R] ker (vertexCohomMap A f i (n + 1))`
   whenever `f*` is surjective on `vertexCohom` at vertex `i`.
4. **2-Step PID Vertex-Clearing Resolution (`[IsDomain R] [IsPrincipalIdealRing R]`)**:
   - `exists_finiteVertexCell_iso_of_boundedFGCohomology` &
     `exists_finiteVertexCell_qiso_of_boundedFGCohomology`: every right DG `A`-module `Y` with
     bounded finitely generated vertex cohomology receives a quasi-isomorphism `q : K ⟶ Y` from
     a finite vertex-projective cell module `K` (`HasFiniteVertexCell A K`).
   - `exists_finiteVertexCell_of_compact`: every compact object `E : derivedCategory' A.toDGA`
     is isomorphic in `D(A)` to a finite vertex-projective cell module `K` over `R` (valid for
     both `R = ℤ` and any field `R = k`!).
-/

@[expose] public section

namespace IntegralARC.Lift

namespace FiniteDirectedDGA

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule
open scoped DirectSum

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

/-! ## Section 1: Vertex Projectives `vertexProj A i = e_i A` -/

section VertexProj

variable {R : Type 0} [CommRing R] (A : FiniteDirectedDGA R)

/-- The right ideal `e_i A` as an `R`-submodule of `A.toDGA.A`. -/
noncomputable def vertexProjSubmodule (i : Fin A.numVertices) : Submodule R A.toDGA.A where
  carrier := {a : A.toDGA.A | A.idem i * a = a}
  zero_mem' := mul_zero _
  add_mem' {a b} ha hb := by change A.idem i * (a + b) = a + b; rw [mul_add, ha, hb]
  smul_mem' r {a} ha := by change A.idem i * (r • a) = r • a; rw [mul_smul_comm, ha]

@[simp] lemma mem_vertexProjSubmodule (i : Fin A.numVertices) (a : A.toDGA.A) :
    a ∈ A.vertexProjSubmodule i ↔ A.idem i * a = a := Iff.rfl

/-- Right `A`-module structure on `e_i A` via right multiplication. -/
noncomputable def vertexProjRModule (i : Fin A.numVertices) :
    Module (MulOpposite A.toDGA.A) (A.vertexProjSubmodule i) where
  smul b x := ⟨x.1 * MulOpposite.unop b, by
    change A.idem i * (x.1 * MulOpposite.unop b) = x.1 * MulOpposite.unop b
    rw [← mul_assoc, x.2]⟩
  one_smul x := Subtype.ext (mul_one x.1)
  mul_smul b₁ b₂ x := Subtype.ext (by
    change x.1 * (MulOpposite.unop b₂ * MulOpposite.unop b₁) =
      x.1 * MulOpposite.unop b₂ * MulOpposite.unop b₁
    rw [mul_assoc])
  smul_zero b := Subtype.ext (zero_mul _)
  smul_add b x y := Subtype.ext (add_mul x.1 y.1 _)
  add_smul b₁ b₂ x := Subtype.ext (mul_add x.1 _ _)
  zero_smul x := Subtype.ext (mul_zero x.1)

/-- Degree-`n` piece of `e_i A`. -/
noncomputable def vertexProjGrading (i : Fin A.numVertices) (n : ℤ) :
    Submodule R (A.vertexProjSubmodule i) :=
  (A.toDGA.grading n).comap (A.vertexProjSubmodule i).subtype

lemma mul_idem_mem_grading (i : Fin A.numVertices) (n : ℤ) {a : A.toDGA.A}
    (ha : a ∈ A.toDGA.grading n) : A.idem i * a ∈ A.toDGA.grading n := by
  simpa [zero_add] using SetLike.mul_mem_graded (A.idem_deg0 i) ha

lemma d_idem_mul (i : Fin A.numVertices) (a : A.toDGA.A) :
    A.toDGA.d (A.idem i * a) = A.idem i * A.toDGA.d a := by
  induction a using DirectSum.Decomposition.inductionOn A.toDGA.grading with
  | zero => simp [mul_zero, map_zero]
  | add x y hx hy => simp [mul_add, map_add, hx, hy]
  | @homogeneous p x =>
    rw [A.toDGA.leibniz 0 p (A.idem i) x.1 (A.idem_deg0 i) x.2, A.idem_d, zero_mul, zero_add,
      Int.negOnePow_zero, Units.val_one, one_zsmul]

/-- Direct-sum decomposition of `e_i A`. -/
@[instance_reducible]
noncomputable def vertexProjDecomposition (i : Fin A.numVertices) :
    DirectSum.Decomposition (A.vertexProjGrading i) where
  decompose' x :=
    DirectSum.map
      (fun n ↦
        { toFun := fun y ↦ ⟨⟨A.idem i * y.1, by
            change A.idem i * (A.idem i * y.1) = A.idem i * y.1
            rw [← mul_assoc, A.idem_self]⟩,
            A.mul_idem_mem_grading i n y.2⟩
          map_zero' := Subtype.ext (Subtype.ext (mul_zero _))
          map_add' := fun a b ↦ Subtype.ext (Subtype.ext (mul_add _ _ _)) })
      (DirectSum.decompose A.toDGA.grading x.1)
  left_inv x := by
    apply Subtype.ext
    have hmap : ∀ d : ⨁ n : ℤ, A.toDGA.grading n,
        (DirectSum.coeAddMonoidHom (A.vertexProjGrading i)
          (DirectSum.map
            (fun n ↦
              { toFun := fun y ↦ ⟨⟨A.idem i * y.1, by
                  change A.idem i * (A.idem i * y.1) = A.idem i * y.1
                  rw [← mul_assoc, A.idem_self]⟩,
                  A.mul_idem_mem_grading i n y.2⟩
                map_zero' := Subtype.ext (Subtype.ext (mul_zero _))
                map_add' := fun a b ↦ Subtype.ext (Subtype.ext (mul_add _ _ _)) })
            d) : A.vertexProjSubmodule i).1 =
        A.idem i * DirectSum.coeAddMonoidHom A.toDGA.grading d := by
      intro d
      induction d using DirectSum.induction_on with
      | zero => simp [mul_zero]
      | of n y => simp
      | add d₁ d₂ h₁ h₂ =>
        rw [map_add, map_add, Submodule.coe_add, h₁, h₂, map_add, mul_add]
    have hL : DirectSum.coeAddMonoidHom A.toDGA.grading
        (DirectSum.decompose A.toDGA.grading x.1) = x.1 :=
      DirectSum.Decomposition.left_inv x.1
    exact (hmap _).trans (by rw [hL, x.2])
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => simp
    | add d₁ d₂ h₁ h₂ =>
      have hlin : ∀ (a b : A.vertexProjSubmodule i),
          DirectSum.map
            (fun n ↦
              { toFun := fun y ↦
                  (⟨⟨A.idem i * y.1, by
                    change A.idem i * (A.idem i * y.1) = A.idem i * y.1
                    rw [← mul_assoc, A.idem_self]⟩,
                    A.mul_idem_mem_grading i n y.2⟩ : A.vertexProjGrading i n)
                map_zero' := Subtype.ext (Subtype.ext (mul_zero _))
                map_add' := fun u v ↦ Subtype.ext (Subtype.ext (mul_add _ _ _)) })
            (DirectSum.decompose A.toDGA.grading (a + b).1) =
          DirectSum.map _ (DirectSum.decompose A.toDGA.grading a.1) +
          DirectSum.map _ (DirectSum.decompose A.toDGA.grading b.1) := fun a b ↦ by
        have hd : DirectSum.decompose A.toDGA.grading (a + b).1 =
            DirectSum.decompose A.toDGA.grading a.1 +
            DirectSum.decompose A.toDGA.grading b.1 :=
          map_add (DirectSum.decomposeAddEquiv A.toDGA.grading) a.1 b.1
        rw [hd, map_add]
      have hcoe : DirectSum.coeAddMonoidHom (A.vertexProjGrading i) (d₁ + d₂) =
          DirectSum.coeAddMonoidHom (A.vertexProjGrading i) d₁ +
          DirectSum.coeAddMonoidHom (A.vertexProjGrading i) d₂ := map_add _ d₁ d₂
      change DirectSum.map _ (DirectSum.decompose A.toDGA.grading
        (DirectSum.coeAddMonoidHom (A.vertexProjGrading i) (d₁ + d₂)).1) = d₁ + d₂
      rw [hcoe, hlin]
      exact congrArg₂ (· + ·) h₁ h₂
    | of n y =>
      rw [DirectSum.coeAddMonoidHom_of]
      have hy : DirectSum.decompose A.toDGA.grading y.1.1 =
          DirectSum.of (fun m : ℤ ↦ A.toDGA.grading m) n ⟨y.1.1, y.2⟩ :=
        DirectSum.decompose_of_mem A.toDGA.grading y.2
      change DirectSum.map _ (DirectSum.decompose A.toDGA.grading y.1.1) = _
      rw [hy, DirectSum.map_of]
      congr 1; apply Subtype.ext; apply Subtype.ext
      exact y.1.2

/-- The vertex projective right DG `A`-module `vertexProj A i = e_i A`. -/
noncomputable def vertexProj (i : Fin A.numVertices) :
    DifferentialGradedModule.{0, 0, 0} A.toDGA :=
  letI : Module (MulOpposite A.toDGA.A) (A.vertexProjSubmodule i) := A.vertexProjRModule i
  { M := A.vertexProjSubmodule i
    addCommGroup := inferInstance
    module := inferInstance
    rmodule := A.vertexProjRModule i
    isScalarTower := ⟨fun r b x ↦ Subtype.ext (by
      change x.1 * (r • MulOpposite.unop b) = r • (x.1 * MulOpposite.unop b)
      exact mul_smul_comm r x.1 (MulOpposite.unop b))⟩
    grading := A.vertexProjGrading i
    decomposition := A.vertexProjDecomposition i
    smul_mem := fun n m x a hx ha ↦ by
      change x.1 * a ∈ A.toDGA.grading (n + m)
      exact SetLike.mul_mem_graded hx ha
    d :=
      { toFun := fun x ↦ ⟨A.toDGA.d x.1, by
          change A.idem i * A.toDGA.d x.1 = A.toDGA.d x.1
          rw [← A.d_idem_mul, x.2]⟩
        map_add' := fun x y ↦ Subtype.ext (map_add A.toDGA.d x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul A.toDGA.d r x.1) }
    d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun A.toDGA.d_comp_d x.1)
    d_mem := fun n x hx ↦ A.toDGA.d_mem n x.1 hx
    leibniz := fun n m x a hx ha ↦ Subtype.ext (A.toDGA.leibniz n m x.1 a hx ha) }

/-- Canonical inclusion `vertexProj A i ⟶ regularModule A.toDGA`. -/
noncomputable def vertexProjIncl (i : Fin A.numVertices) :
    A.vertexProj i ⟶ regularModule A.toDGA where
  toFun := (A.vertexProjSubmodule i).subtype
  map_smul _ _ := rfl
  map_grading _ _ hx := hx
  map_d := rfl

/-- Canonical projection `regularModule A.toDGA ⟶ vertexProj A i`, sending `a ↦ e_i * a`. -/
noncomputable def vertexProjProj (i : Fin A.numVertices) :
    regularModule A.toDGA ⟶ A.vertexProj i where
  toFun :=
    { toFun := fun a ↦ ⟨A.idem i * a, by
        change A.idem i * (A.idem i * a) = A.idem i * a
        rw [← mul_assoc, A.idem_self]⟩
      map_add' := fun a b ↦ Subtype.ext (mul_add _ a b)
      map_smul' := fun r a ↦ Subtype.ext (mul_smul_comm r (A.idem i) a) }
  map_smul a b := Subtype.ext (by
    change A.idem i * (a * b) = A.idem i * a * b
    rw [mul_assoc])
  map_grading n a ha := A.mul_idem_mem_grading i n ha
  map_d := LinearMap.ext fun a ↦ Subtype.ext (A.d_idem_mul i a).symm

lemma vertexProjIncl_comp_proj (i : Fin A.numVertices) :
    A.vertexProjIncl i ≫ A.vertexProjProj i = 𝟙 (A.vertexProj i) :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext x.2)

lemma sum_vertexProjProj_comp_incl :
    ∀ a : (regularModule A.toDGA).M,
      ∑ i : Fin A.numVertices, (A.vertexProjProj i ≫ A.vertexProjIncl i).toFun a = a := fun a ↦ by
  change ∑ i : Fin A.numVertices, A.idem i * a = a
  rw [← Finset.sum_mul, A.sum_idem, one_mul]

/-- Directedness on `vertexProj A i`: for `j < i`, `e_j` kills `e_i A` on the right. -/
lemma vertexProj_directed_zero {i j : Fin A.numVertices} (hlt : j < i)
    (x : (A.vertexProj i).M) :
    letI := (A.vertexProj i).rmodule
    MulOpposite.op (A.idem j) • x = 0 := by
  apply Subtype.ext
  change x.1 * A.idem j = 0
  rw [← x.2]
  exact A.directed i j hlt x.1

/-- Explicit `R`-basis of `vertexProj A i` indexed by `{α : Fin A.dim // A.basisSrc α = i}`. -/
noncomputable def vertexProjBasis (i : Fin A.numVertices) :
    Module.Basis {α : Fin A.dim // A.basisSrc α = i} R (A.vertexProjSubmodule i) :=
  Module.Basis.mk
    (v := fun α ↦ ⟨A.basis α.1, by
      change A.idem i * A.basis α.1 = A.basis α.1
      have h : A.idem (A.basisSrc α.1) * A.basis α.1 = A.basis α.1 := by
        conv_lhs => rw [← A.basis_idem α.1]
        rw [← mul_assoc, ← mul_assoc, A.idem_self, A.basis_idem α.1]
      rwa [α.2] at h⟩)
    (by
      rw [linearIndependent_iff']
      intro s c hsum α hα
      have hval : (∑ β ∈ s, c β • A.basis β.1) = 0 := by
        have h1 := congrArg Subtype.val hsum
        simpa [Submodule.coe_sum, Submodule.coe_smul] using h1
      have hcoord := congrArg (fun x ↦ A.basis.repr x α.1) hval
      rw [map_sum, map_zero] at hcoord
      have hlin : (∑ β ∈ s, A.basis.repr (c β • A.basis β.1)) α.1 =
          ∑ β ∈ s, A.basis.repr (c β • A.basis β.1) α.1 := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih => simp [Finset.sum_insert ha, ih]
      rw [hlin, Finsupp.zero_apply] at hcoord
      have hterm : ∀ β ∈ s, A.basis.repr (c β • A.basis β.1) α.1 = if β = α then c α else 0 := by
        intro β _
        rw [map_smul, Finsupp.smul_apply, A.basis.repr_self, smul_eq_mul]
        by_cases hβα : β = α
        · subst hβα; simp
        · have hne : β.1 ≠ α.1 := fun h ↦ hβα (Subtype.ext h)
          rw [if_neg hβα, Finsupp.single_eq_of_ne hne.symm, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hα] at hcoord
      exact hcoord)
    (by
      intro x _
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun α ↦ A.basis.repr x.1 α.1, ?_⟩
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      have hx : A.idem i * x.1 = x.1 := x.2
      have hzero : ∀ α : Fin A.dim, A.basisSrc α ≠ i → A.basis.repr x.1 α = 0 := by
        intro α hne
        have h1 : A.idem i * x.1 =
            ∑ β : Fin A.dim, if A.basisSrc β = i then A.basis.repr x.1 β • A.basis β else 0 := by
          conv_lhs => rw [← A.basis.sum_repr x.1]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [mul_smul_comm]
          conv_lhs => rw [← A.basis_idem β]
          rw [← mul_assoc, ← mul_assoc, A.idem_mul]
          by_cases hs : i = A.basisSrc β
          · subst hs; simp [A.basis_idem β]
          · have hs' : A.basisSrc β ≠ i := Ne.symm hs
            simp [hs, hs']
        rw [hx] at h1
        have hcoord := congrArg (fun y ↦ A.basis.repr y α) h1
        rw [map_sum] at hcoord
        have hlin : (∑ β : Fin A.dim,
              A.basis.repr (if A.basisSrc β = i then A.basis.repr x.1 β • A.basis β else 0)) α =
            ∑ β : Fin A.dim,
              A.basis.repr (if A.basisSrc β = i then A.basis.repr x.1 β • A.basis β else 0) α := by
          classical
          generalize (Finset.univ : Finset (Fin A.dim)) = s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a t ha ih => simp [Finset.sum_insert ha, ih]
        rw [hlin] at hcoord
        have hterm : ∀ β : Fin A.dim,
            A.basis.repr (if A.basisSrc β = i then A.basis.repr x.1 β • A.basis β else 0) α = 0 := by
          intro β
          by_cases hβ : A.basisSrc β = i
          · rw [if_pos hβ, map_smul, Finsupp.smul_apply, A.basis.repr_self, smul_eq_mul]
            have hβα : β ≠ α := fun h ↦ hne (h ▸ hβ)
            rw [Finsupp.single_eq_of_ne hβα.symm, mul_zero]
          · rw [if_neg hβ, map_zero, Finsupp.zero_apply]
        simp_rw [hterm, Finset.sum_const_zero] at hcoord
        exact hcoord
      have hsum : (∑ α : {α : Fin A.dim // A.basisSrc α = i}, A.basis.repr x.1 α.1 • A.basis α.1) =
          ∑ α : Fin A.dim, A.basis.repr x.1 α • A.basis α := by
        rw [← Finset.sum_subtype (Finset.univ.filter (fun α : Fin A.dim ↦ A.basisSrc α = i))
          (p := fun α ↦ A.basisSrc α = i)
          (fun α ↦ by simp) (f := fun α ↦ A.basis.repr x.1 α • A.basis α)]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun α _ hα ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        rw [hzero α hα, zero_smul]
      exact hsum.trans (A.basis.sum_repr x.1))

lemma vertexProj_free_finite (i : Fin A.numVertices) :
    Module.Free R (A.vertexProj i).M ∧ Module.Finite R (A.vertexProj i).M :=
  ⟨Module.Free.of_basis (A.vertexProjBasis i), Module.Finite.of_basis (A.vertexProjBasis i)⟩

lemma vertexProj_bounded (i : Fin A.numVertices) :
    ∀ n : ℤ, (n < A.minDeg ∨ A.maxDeg < n) → (A.vertexProj i).grading n = ⊥ := by
  intro n hn
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply Subtype.ext
  rcases hn with hlt | hgt
  · exact A.eq_zero_of_mem_grading_of_lt_minDeg hlt hx
  · exact A.eq_zero_of_mem_grading_of_maxDeg_lt hgt hx

lemma regularModule_leftOrthogonal_acyclic :
    (acyclic' A.toDGA).leftOrthogonal ((toHomotopyCategory A.toDGA).obj (regularModule A.toDGA)) :=
  leftOrthogonal_acyclic_of_iso A.toDGA ((shiftZeroIso A.toDGA).app (regularModule A.toDGA))
    (leftOrthogonal_acyclic_toHomotopyCategory_shift_regularModule A.toDGA 0)

lemma vertexProj_leftOrthogonal_acyclic (i : Fin A.numVertices) :
    (acyclic' A.toDGA).leftOrthogonal ((toHomotopyCategory A.toDGA).obj (A.vertexProj i)) := by
  intro Z f hZ
  have h0 : (toHomotopyCategory A.toDGA).map (A.vertexProjProj i) ≫ f = 0 :=
    A.regularModule_leftOrthogonal_acyclic _ hZ
  have h1 := congrArg ((toHomotopyCategory A.toDGA).map (A.vertexProjIncl i) ≫ ·) h0
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, A.vertexProjIncl_comp_proj,
    CategoryTheory.Functor.map_id, Category.id_comp, Limits.comp_zero] at h1
  exact h1

/-- Universal morphism `shift (vertexProj A i) (-n) ⟶ M` determined by a degree-`n` cocycle
`z ∈ Z^n(M)`. Sends `a ↦ op a • z`, so `e_i ↦ z` when `op e_i • z = z`. -/
noncomputable def vertexProjHom {M : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (i : Fin A.numVertices) (n : ℤ) (z : M.M) (hz_deg : z ∈ M.grading n)
    (hz_d : M.d z = 0) :
    shift (A.vertexProj i) (-n) ⟶ M :=
  letI := M.rmodule
  letI := M.isScalarTower
  { toFun :=
      { toFun := fun a ↦ MulOpposite.op a.1 • z
        map_add' := fun a b ↦ by
          change MulOpposite.op (a.1 + b.1) • z = _
          rw [MulOpposite.op_add, add_smul]
        map_smul' := fun r a ↦ by
          change MulOpposite.op (r • a.1) • z = r • (MulOpposite.op a.1 • z)
          rw [MulOpposite.op_smul, smul_assoc] }
    map_smul := fun a b ↦ by
      change MulOpposite.op (a.1 * b) • z = MulOpposite.op b • (MulOpposite.op a.1 • z)
      rw [MulOpposite.op_mul, mul_smul]
    map_grading := fun p a ha ↦ by
      have ha' : a.1 ∈ A.toDGA.grading (p + (-n)) := ha
      have hmem := M.smul_mem n (p + (-n)) z a.1 hz_deg ha'
      have hidx : n + (p + (-n)) = p := by omega
      rwa [hidx] at hmem
    map_d := LinearMap.ext fun a ↦ by
      change MulOpposite.op (((-n).negOnePow : ℤ) • A.toDGA.d a.1) • z =
        M.d (MulOpposite.op a.1 • z)
      suffices h : ∀ x : A.toDGA.A,
          MulOpposite.op (((-n).negOnePow : ℤ) • A.toDGA.d x) • z =
            M.d (MulOpposite.op x • z) from h a.1
      intro x
      induction x using DirectSum.Decomposition.inductionOn A.toDGA.grading with
      | zero => simp [map_zero, smul_zero]
      | add x₁ x₂ h₁ h₂ =>
        rw [map_add, smul_add, MulOpposite.op_add, add_smul, h₁, h₂,
          MulOpposite.op_add, add_smul, map_add]
      | @homogeneous q y =>
        rw [M.leibniz n q z y.1 hz_deg y.2, hz_d, smul_zero, zero_add, Int.negOnePow_neg]
        rcases Int.units_eq_one_or n.negOnePow with h1 | h1 <;> simp [h1] }

lemma vertexProjHom_idem {M : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (i : Fin A.numVertices) (n : ℤ) (z : M.M) (hz_deg : z ∈ M.grading n)
    (hz_d : M.d z = 0)
    (hz_idem : letI := M.rmodule; MulOpposite.op (A.idem i) • z = z) :
    (A.vertexProjHom i n z hz_deg hz_d).toFun ⟨A.idem i, A.idem_self i⟩ = z :=
  hz_idem

end VertexProj

/-! ## Section 2: Finite Vertex-Projective Cell Modules (`HasFiniteVertexCell`) -/

section FiniteVertexCell

variable {R : Type 0} [CommRing R] (A : FiniteDirectedDGA R)

/-- The inductive class of finite vertex-projective cell right DG `A`-modules. -/
inductive HasFiniteVertexCell : DifferentialGradedModule.{0, 0, 0} A.toDGA → Prop
  | of_subsingleton {K : DifferentialGradedModule.{0, 0, 0} A.toDGA} (h : Subsingleton K.M) :
      HasFiniteVertexCell K
  | vertexProj (i : Fin A.numVertices) :
      HasFiniteVertexCell (A.vertexProj i)
  | shift {K : DifferentialGradedModule.{0, 0, 0} A.toDGA} (hK : HasFiniteVertexCell K) (n : ℤ) :
      HasFiniteVertexCell (DifferentialGradedModule.shift K n)
  | directSumFin {m : ℕ} {F : Fin m → DifferentialGradedModule.{0, 0, 0} A.toDGA}
      (hF : ∀ k, HasFiniteVertexCell (F k)) :
      HasFiniteVertexCell (directSumObj F)
  | cone {K L : DifferentialGradedModule.{0, 0, 0} A.toDGA} (f : K ⟶ L)
      (hK : HasFiniteVertexCell K) (hL : HasFiniteVertexCell L) :
      HasFiniteVertexCell (coneModule f)
  | iso {K L : DifferentialGradedModule.{0, 0, 0} A.toDGA} (e : K ≅ L)
      (hK : HasFiniteVertexCell K) :
      HasFiniteVertexCell L

/-- The canonical zero DG `A`-module (with `Fin 0 → R` carrier). -/
noncomputable def zeroDGMod : DifferentialGradedModule.{0, 0, 0} A.toDGA :=
  letI rmod : Module (MulOpposite A.toDGA.A) (Fin 0 → R) :=
    { smul := fun _ _ k ↦ k.elim0
      one_smul := fun _ ↦ funext fun k ↦ k.elim0
      mul_smul := fun _ _ _ ↦ funext fun k ↦ k.elim0
      smul_zero := fun _ ↦ funext fun k ↦ k.elim0
      smul_add := fun _ _ _ ↦ funext fun k ↦ k.elim0
      add_smul := fun _ _ _ ↦ funext fun k ↦ k.elim0
      zero_smul := fun _ ↦ funext fun k ↦ k.elim0 }
  { M := Fin 0 → R
    addCommGroup := inferInstance
    module := inferInstance
    rmodule := rmod
    isScalarTower := ⟨fun _ _ _ ↦ funext fun k ↦ k.elim0⟩
    grading := fun _ ↦ ⊤
    decomposition :=
      { decompose' := fun _ ↦ 0
        left_inv := fun _ ↦ funext fun k ↦ k.elim0
        right_inv := fun x ↦ by
          apply DirectSum.ext; intro n; exact Subsingleton.elim _ _ }
    smul_mem := fun _ _ _ _ _ _ ↦ trivial
    d := 0
    d_comp_d := rfl
    d_mem := fun _ _ _ ↦ trivial
    leibniz := fun _ _ _ _ _ _ ↦ funext fun k ↦ k.elim0 }

lemma hasFiniteVertexCell_zeroDGMod : A.HasFiniteVertexCell A.zeroDGMod :=
  HasFiniteVertexCell.of_subsingleton (inferInstanceAs (Subsingleton (Fin 0 → R)))

/-- Underlying graded right-`A`-module isomorphism to a finite direct sum of shifted vertex
projectives. This ignores differentials, so it is preserved trivially by cones and shifts and
immediately implies `GradedSplitProjective`, `Module.Free`, `Module.Finite`, and boundedness. -/
def HasFiniteVertexGradedBasis (K : DifferentialGradedModule.{0, 0, 0} A.toDGA) : Prop :=
  letI := K.rmodule
  ∃ (m : ℕ) (v : Fin m → Fin A.numVertices) (sh : Fin m → ℤ)
    (e : K.M ≃ₗ[MulOpposite A.toDGA.A]
      (k : Fin m) → (A.vertexProj (v k)).M),
    ∀ (n : ℤ) (x : K.M),
      x ∈ K.grading n ↔ ∀ k : Fin m, e x k ∈ (A.vertexProj (v k)).grading (n + sh k)

/-- Every `HasFiniteVertexCell` has an underlying finite vertex-projective graded basis. -/
lemma HasFiniteVertexCell.gradedBasis {K : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (hK : A.HasFiniteVertexCell K) :
    A.HasFiniteVertexGradedBasis K := by
  induction hK with
  | of_subsingleton h =>
    haveI := h
    letI := K.rmodule
    refine ⟨0, Fin.elim0, Fin.elim0,
      { toFun := fun _ k ↦ k.elim0
        invFun := fun _ ↦ 0
        map_add' := fun _ _ ↦ funext fun k ↦ k.elim0
        map_smul' := fun _ _ ↦ funext fun k ↦ k.elim0
        left_inv := fun x ↦ Subsingleton.elim 0 x
        right_inv := fun f ↦ funext fun k ↦ k.elim0 },
      fun n x ↦ ⟨fun _ k ↦ k.elim0, fun _ ↦ by
        have hx0 : x = 0 := Subsingleton.elim x 0
        rw [hx0]; exact Submodule.zero_mem _⟩⟩
  | vertexProj i =>
    letI := (A.vertexProj i).rmodule
    refine ⟨1, fun _ ↦ i, fun _ ↦ 0,
      { toFun := fun x _ ↦ x
        invFun := fun f ↦ f 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun k ↦ by rw [Subsingleton.elim k 0] },
      fun n x ↦ ⟨fun hx _ ↦ by simpa using hx, fun h ↦ by simpa using h 0⟩⟩
  | @shift K _ s ih =>
    letI := K.rmodule
    obtain ⟨m, v, sh, e, hdeg⟩ := ih
    refine ⟨m, v, fun k ↦ s + sh k, e, fun n x ↦ ?_⟩
    change x ∈ K.grading (n + s) ↔ _
    rw [hdeg (n + s) x]
    simp only [add_assoc]
  | @directSumFin r F _ ih =>
    choose m v sh e hdeg using ih
    let tot := Fintype.card ((j : Fin r) × Fin (m j))
    let eqIdx : (j : Fin r) × Fin (m j) ≃ Fin tot := Fintype.equivFin _
    let v' : Fin tot → Fin A.numVertices := fun idx ↦ v (eqIdx.symm idx).1 (eqIdx.symm idx).2
    let sh' : Fin tot → ℤ := fun idx ↦ sh (eqIdx.symm idx).1 (eqIdx.symm idx).2
    letI := (directSumObj F).rmodule
    letI : ∀ j, Module (MulOpposite A.toDGA.A) (F j).M := fun j ↦ (F j).rmodule
    letI : ∀ idx, Module (MulOpposite A.toDGA.A) (A.vertexProj (v' idx)).M :=
      fun idx ↦ (A.vertexProj (v' idx)).rmodule
    let asDS (x : (directSumObj F).M) : ⨁ j : Fin r, (F j).M := x
    let toF : (directSumObj F).M →ₗ[MulOpposite A.toDGA.A] ((idx : Fin tot) → (A.vertexProj (v' idx)).M) :=
      { toFun := fun x idx ↦ e (eqIdx.symm idx).1 (asDS x (eqIdx.symm idx).1) (eqIdx.symm idx).2
        map_add' := fun x y ↦ funext fun idx ↦ by
          change e _ ((asDS x + asDS y) _) _ = _; rw [DirectSum.add_apply, map_add]; rfl
        map_smul' := fun b x ↦ funext fun idx ↦ by
          change e _ ((b • asDS x) _) _ = _; rw [DirectSum.smul_apply, map_smul]; rfl }
    let invF : ((idx : Fin tot) → (A.vertexProj (v' idx)).M) → (directSumObj F).M :=
      fun f ↦ ∑ j : Fin r, DirectSum.of (fun j ↦ (F j).M) j
        ((e j).symm fun t ↦ by
          have hcast : v' (eqIdx ⟨j, t⟩) = v j t := by dsimp only [v']; rw [eqIdx.symm_apply_apply]
          exact hcast ▸ f (eqIdx ⟨j, t⟩))
    have hleft : ∀ x : (directSumObj F).M, invF (toF x) = x := by
      intro x
      change (invF (toF x) : ⨁ j : Fin r, (F j).M) = asDS x
      apply DirectSum.ext
      intro j
      change (∑ l : Fin r, DirectSum.of (fun l ↦ (F l).M) l _) j = asDS x j
      rw [DirectSum.sum_apply, Finset.sum_eq_single j]
      · rw [DirectSum.of_eq_same]
        apply (e j).injective
        rw [(e j).apply_symm_apply]
        funext t
        dsimp only [toF, LinearMap.coe_mk, AddHom.coe_mk]
        have hstep : ∀ (q : (j : Fin r) × Fin (m j)) (hq : q = ⟨j, t⟩)
            (hc : v q.1 q.2 = v j t),
            hc ▸ e q.1 (asDS x q.1) q.2 = e j (asDS x j) t := by
          rintro _ rfl _; rfl
        exact hstep (eqIdx.symm (eqIdx ⟨j, t⟩)) (eqIdx.symm_apply_apply ⟨j, t⟩) _
      · intro l _ hlj; exact DirectSum.of_eq_of_ne _ _ _ hlj.symm
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hright : ∀ f : (idx : Fin tot) → (A.vertexProj (v' idx)).M, toF (invF f) = f := by
      intro f
      funext idx
      change e (eqIdx.symm idx).1 ((∑ l : Fin r, DirectSum.of (fun l ↦ (F l).M) l _) (eqIdx.symm idx).1)
        (eqIdx.symm idx).2 = f idx
      rw [DirectSum.sum_apply, Finset.sum_eq_single (eqIdx.symm idx).1]
      · rw [DirectSum.of_eq_same, (e _).apply_symm_apply]
        have hstep : ∀ (idx' : Fin tot) (hidx : idx' = idx)
            (hc : v' idx' = v' idx),
            hc ▸ f idx' = f idx := by
          rintro _ rfl _; rfl
        exact hstep _ (eqIdx.apply_symm_apply idx) _
      · intro l _ hlj; exact DirectSum.of_eq_of_ne _ _ _ hlj.symm
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    let eqv : (directSumObj F).M ≃ₗ[MulOpposite A.toDGA.A] ((idx : Fin tot) → (A.vertexProj (v' idx)).M) :=
      { toFun := toF
        invFun := invF
        map_add' := toF.map_add'
        map_smul' := toF.map_smul'
        left_inv := hleft
        right_inv := hright }
    refine ⟨tot, v', sh', eqv, fun n x ↦ ?_⟩
    constructor
    · intro hx idx
      exact (hdeg (eqIdx.symm idx).1 n (asDS x (eqIdx.symm idx).1)).mp (hx (eqIdx.symm idx).1)
        (eqIdx.symm idx).2
    · intro hx j
      rw [hdeg j n (asDS x j)]
      intro t
      have hidx := hx (eqIdx ⟨j, t⟩)
      change e (eqIdx.symm (eqIdx ⟨j, t⟩)).1 (asDS x (eqIdx.symm (eqIdx ⟨j, t⟩)).1)
        (eqIdx.symm (eqIdx ⟨j, t⟩)).2 ∈
        (A.vertexProj (v' (eqIdx ⟨j, t⟩))).grading (n + sh' (eqIdx ⟨j, t⟩)) at hidx
      dsimp only [v', sh'] at hidx
      have hsymm : eqIdx.symm (eqIdx ⟨j, t⟩) = ⟨j, t⟩ := eqIdx.symm_apply_apply ⟨j, t⟩
      have hcast : ∀ (q : (j : Fin r) × Fin (m j)), q = ⟨j, t⟩ →
          e q.1 (asDS x q.1) q.2 ∈ (A.vertexProj (v q.1 q.2)).grading (n + sh q.1 q.2) →
          e j (asDS x j) t ∈ (A.vertexProj (v j t)).grading (n + sh j t) := by
        rintro _ rfl h; exact h
      exact hcast _ hsymm hidx
  | @cone K L f _ _ ihK ihL =>
    letI := K.rmodule
    letI := L.rmodule
    letI := (coneModule f).rmodule
    obtain ⟨mK, vK, shK, eK, hdegK⟩ := ihK
    obtain ⟨mL, vL, shL, eL, hdegL⟩ := ihL
    let eqSum : Fin mL ⊕ Fin mK ≃ Fin (mL + mK) := finSumFinEquiv
    let v' : Fin (mL + mK) → Fin A.numVertices :=
      fun idx ↦ Sum.elim vL vK (eqSum.symm idx)
    let sh' : Fin (mL + mK) → ℤ :=
      fun idx ↦ Sum.elim shL (fun k ↦ 1 + shK k) (eqSum.symm idx)
    letI : ∀ idx, Module (MulOpposite A.toDGA.A) (A.vertexProj (v' idx)).M :=
      fun idx ↦ (A.vertexProj (v' idx)).rmodule
    let castV {a b : Fin A.numVertices} (h : a = b) :
        (A.vertexProj a).M ≃ₗ[MulOpposite A.toDGA.A] (A.vertexProj b).M := by
      subst h; exact LinearEquiv.refl _ _
    let toFAt (x : (coneModule f).M) (idx : Fin (mL + mK)) :
        ∀ (s : Fin mL ⊕ Fin mK), eqSum.symm idx = s → (A.vertexProj (v' idx)).M
      | Sum.inl i, h => castV (by dsimp [v']; rw [h]; rfl)
          (eL ((DifferentialGradedModule.cone f).coordinates x).1 i)
      | Sum.inr j, h => castV (by dsimp [v']; rw [h]; rfl)
          (eK ((DifferentialGradedModule.cone f).coordinates x).2 j)
    let toF : (coneModule f).M →ₗ[MulOpposite A.toDGA.A]
        ((idx : Fin (mL + mK)) → (A.vertexProj (v' idx)).M) :=
      { toFun := fun x idx ↦ toFAt x idx (eqSum.symm idx) rfl
        map_add' := fun x y ↦ funext fun idx ↦ by
          have hstep : ∀ (s : Fin mL ⊕ Fin mK) (h : eqSum.symm idx = s),
              toFAt (x + y) idx s h = toFAt x idx s h + toFAt y idx s h := by
            rintro (i | j) h <;> simp [toFAt, map_add]
          exact hstep (eqSum.symm idx) rfl
        map_smul' := fun b x ↦ funext fun idx ↦ by
          have hcoord : (DifferentialGradedModule.cone f).coordinates (b • x) =
              (b • ((DifferentialGradedModule.cone f).coordinates x).1,
                b • ((DifferentialGradedModule.cone f).coordinates x).2) := rfl
          have hstep : ∀ (s : Fin mL ⊕ Fin mK) (h : eqSum.symm idx = s),
              toFAt (b • x) idx s h = b • toFAt x idx s h := by
            rintro (i | j) h <;> simp [toFAt, hcoord, map_smul]
          exact hstep (eqSum.symm idx) rfl }
    let invF : ((idx : Fin (mL + mK)) → (A.vertexProj (v' idx)).M) → (coneModule f).M :=
      fun g ↦ (DifferentialGradedModule.cone f).coordinates.symm
        ((eL.symm fun i ↦ castV (by simp [v'] : v' (eqSum (Sum.inl i)) = vL i)
            (g (eqSum (Sum.inl i)))),
         (eK.symm fun j ↦ castV (by simp [v'] : v' (eqSum (Sum.inr j)) = vK j)
            (g (eqSum (Sum.inr j)))))
    have hcast_comp : ∀ {a b c : Fin A.numVertices} (h1 : a = b) (h2 : b = c)
        (x : (A.vertexProj a).M), castV h2 (castV h1 x) = castV (h1.trans h2) x := by
      rintro _ _ _ rfl rfl x; rfl
    have hcast_refl : ∀ {a : Fin A.numVertices} (h : a = a) (x : (A.vertexProj a).M),
        castV h x = x := fun _ _ ↦ rfl
    have htoF_inl : ∀ (x : (coneModule f).M) (i : Fin mL),
        toF x (eqSum (Sum.inl i)) =
          castV (by simp [v'] : vL i = v' (eqSum (Sum.inl i)))
            (eL ((DifferentialGradedModule.cone f).coordinates x).1 i) := by
      intro x i
      have hstep : ∀ (s : Fin mL ⊕ Fin mK) (h : eqSum.symm (eqSum (Sum.inl i)) = s),
          toFAt x (eqSum (Sum.inl i)) s h =
            castV (by simp [v'] : vL i = v' (eqSum (Sum.inl i)))
              (eL ((DifferentialGradedModule.cone f).coordinates x).1 i) := by
        rintro (i' | j') h
        · obtain rfl := Sum.inl.inj (h.symm.trans (eqSum.symm_apply_apply (Sum.inl i)))
          rfl
        · exact absurd (h.symm.trans (eqSum.symm_apply_apply (Sum.inl i))) (by simp)
      exact hstep _ rfl
    have htoF_inr : ∀ (x : (coneModule f).M) (j : Fin mK),
        toF x (eqSum (Sum.inr j)) =
          castV (by simp [v'] : vK j = v' (eqSum (Sum.inr j)))
            (eK ((DifferentialGradedModule.cone f).coordinates x).2 j) := by
      intro x j
      have hstep : ∀ (s : Fin mL ⊕ Fin mK) (h : eqSum.symm (eqSum (Sum.inr j)) = s),
          toFAt x (eqSum (Sum.inr j)) s h =
            castV (by simp [v'] : vK j = v' (eqSum (Sum.inr j)))
              (eK ((DifferentialGradedModule.cone f).coordinates x).2 j) := by
        rintro (i' | j') h
        · exact absurd (h.symm.trans (eqSum.symm_apply_apply (Sum.inr j))) (by simp)
        · obtain rfl := Sum.inr.inj (h.symm.trans (eqSum.symm_apply_apply (Sum.inr j)))
          rfl
      exact hstep _ rfl
    have hleft : ∀ x : (coneModule f).M, invF (toF x) = x := by
      intro x
      apply (DifferentialGradedModule.cone f).coordinates.injective
      dsimp only [invF]
      rw [(DifferentialGradedModule.cone f).coordinates.apply_symm_apply]
      apply Prod.ext
      · apply eL.injective; rw [eL.apply_symm_apply]; funext i
        rw [htoF_inl, hcast_comp]; exact hcast_refl rfl _
      · apply eK.injective; rw [eK.apply_symm_apply]; funext j
        rw [htoF_inr, hcast_comp]; exact hcast_refl rfl _
    have hright : ∀ g : (idx : Fin (mL + mK)) → (A.vertexProj (v' idx)).M, toF (invF g) = g := by
      intro g
      funext idx
      have hstep : ∀ (s : Fin mL ⊕ Fin mK) (h : eqSum.symm idx = s),
          toFAt (invF g) idx s h = g idx := by
        rintro (i | j) h
        · dsimp only [toFAt, invF]
          rw [(DifferentialGradedModule.cone f).coordinates.apply_symm_apply, eL.apply_symm_apply]
          have happ : eqSum (Sum.inl i) = idx := by rw [← h, eqSum.apply_symm_apply]
          have htr : ∀ (idx' : Fin (mL + mK)) (hj : idx' = idx) (h1 : v' idx' = vL i) (h2 : vL i = v' idx),
              castV h2 (castV h1 (g idx')) = g idx := by
            rintro _ rfl h1 h2; rw [hcast_comp]; exact hcast_refl rfl _
          exact htr _ happ _ _
        · dsimp only [toFAt, invF]
          rw [(DifferentialGradedModule.cone f).coordinates.apply_symm_apply, eK.apply_symm_apply]
          have happ : eqSum (Sum.inr j) = idx := by rw [← h, eqSum.apply_symm_apply]
          have htr : ∀ (idx' : Fin (mL + mK)) (hj : idx' = idx) (h1 : v' idx' = vK j) (h2 : vK j = v' idx),
              castV h2 (castV h1 (g idx')) = g idx := by
            rintro _ rfl h1 h2; rw [hcast_comp]; exact hcast_refl rfl _
          exact htr _ happ _ _
      exact hstep _ rfl
    let eqv : (coneModule f).M ≃ₗ[MulOpposite A.toDGA.A]
        ((idx : Fin (mL + mK)) → (A.vertexProj (v' idx)).M) :=
      { toFun := toF
        invFun := invF
        map_add' := toF.map_add'
        map_smul' := toF.map_smul'
        left_inv := hleft
        right_inv := hright }
    have hcast_mem : ∀ {a b : Fin A.numVertices} (h : a = b) (p : ℤ) (x : (A.vertexProj a).M),
        castV h x ∈ (A.vertexProj b).grading p ↔ x ∈ (A.vertexProj a).grading p := by
      rintro _ _ rfl _ _; rfl
    refine ⟨mL + mK, v', sh', eqv, fun n x ↦ ?_⟩
    rw [(DifferentialGradedModule.cone f).grading_iff, hdegL n, hdegK (n + 1)]
    constructor
    · rintro ⟨hL', hK'⟩ idx
      have hstep : ∀ (s : Fin mL ⊕ Fin mK) (h : eqSum.symm idx = s),
          toFAt x idx s h ∈ (A.vertexProj (v' idx)).grading (n + sh' idx) := by
        rintro (i | j) h
        · dsimp only [toFAt]
          rw [hcast_mem]
          have hsh : n + sh' idx = n + shL i := by dsimp [sh']; rw [h]; rfl
          rw [hsh]; exact hL' i
        · dsimp only [toFAt]
          rw [hcast_mem]
          have hsh : n + sh' idx = n + 1 + shK j := by dsimp [sh']; rw [h]; change n + (1 + shK j) = _; omega
          rw [hsh]; exact hK' j
      exact hstep _ rfl
    · intro hx
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hi := hx (eqSum (Sum.inl i))
        change toF x (eqSum (Sum.inl i)) ∈ _ at hi
        rw [htoF_inl, hcast_mem] at hi
        have hsh : n + sh' (eqSum (Sum.inl i)) = n + shL i := by simp [sh']
        rwa [hsh] at hi
      · have hj := hx (eqSum (Sum.inr j))
        change toF x (eqSum (Sum.inr j)) ∈ _ at hj
        rw [htoF_inr, hcast_mem] at hj
        have hsh : n + sh' (eqSum (Sum.inr j)) = n + 1 + shK j := by simp [sh']; omega
        rwa [hsh] at hj
  | @iso K L e _ ih =>
    letI := K.rmodule
    letI := L.rmodule
    obtain ⟨m, v, sh, eK, hdeg⟩ := ih
    let eKL : L.M ≃ₗ[MulOpposite A.toDGA.A] K.M :=
      { toFun := e.inv.toFun
        invFun := e.hom.toFun
        map_add' := fun x y ↦ map_add e.inv.toFun x y
        map_smul' := fun b x ↦ e.inv.map_smul x (MulOpposite.unop b)
        left_inv := fun y ↦ congrArg (fun u : L ⟶ L ↦ u.toFun y) e.inv_hom_id
        right_inv := fun x ↦ congrArg (fun u : K ⟶ K ↦ u.toFun x) e.hom_inv_id }
    refine ⟨m, v, sh, eKL.trans eK, fun n y ↦ ?_⟩
    constructor
    · intro hy
      exact (hdeg n (e.inv.toFun y)).mp (e.inv.map_grading n y hy)
    · intro h
      have hinv : e.inv.toFun y ∈ K.grading n := (hdeg n (e.inv.toFun y)).mpr h
      have hhom := e.hom.map_grading n _ hinv
      have hid : e.hom.toFun (e.inv.toFun y) = y :=
        congrArg (fun u : L ⟶ L ↦ u.toFun y) e.inv_hom_id
      rwa [hid] at hhom

/-- From a finite vertex-projective graded basis over a field `k`, `K` is `GradedSplitProjective`. -/
lemma gradedSplitProjective_of_gradedBasis {k : Type 0} [Field k] (A : FiniteDirectedDGA k)
    {K : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (hK : A.HasFiniteVertexGradedBasis K) :
    IntegralARC.Line.GradedSplitProjective K := by
  classical
  letI := K.rmodule
  obtain ⟨m, v, sh, e, hdeg⟩ := hK
  intro E π hπ
  letI := E.rmodule
  letI := E.isScalarTower
  let basisVec (j : Fin m) : (l : Fin m) → (A.vertexProj (v l)).M :=
    fun l ↦ if h : l = j then (by subst h; exact ⟨A.idem (v l), A.idem_self (v l)⟩) else 0
  have hgen : ∀ j : Fin m, ∃ ek : E.M,
      ek ∈ E.grading (-sh j) ∧
      π.toFun ek = e.symm (basisVec j) := by
    intro j
    let gk : K.M := e.symm (basisVec j)
    have hgk_mem : gk ∈ K.grading (-sh j) := by
      rw [hdeg (-sh j) gk, e.apply_symm_apply]
      intro l
      dsimp only [basisVec]
      by_cases hlj : l = j
      · subst hlj
        simp only [basisVec, ↓reduceDIte, neg_add_cancel]
        exact A.idem_deg0 (v l)
      · simp only [basisVec, hlj, ↓reduceDIte]
        exact Submodule.zero_mem _
    obtain ⟨ek0, hek0⟩ := hπ gk
    let ek : E.M := (DirectSum.decompose E.grading ek0 (-sh j) : E.M)
    refine ⟨ek, (DirectSum.decompose E.grading ek0 (-sh j)).2, ?_⟩
    have hdec : ((DirectSum.decompose K.grading (π.toFun ek0) (-sh j) : K.grading (-sh j)) : K.M) =
        π.toFun ek := by
      have hsum : π.toFun ek0 = ∑ p ∈ (DirectSum.decompose E.grading ek0).support,
          π.toFun ((DirectSum.decompose E.grading ek0 p : E.M)) := by
        rw [← map_sum, DirectSum.sum_support_decompose E.grading]
      change (K.grading (-sh j)).subtype
        (DirectSum.decomposeAddEquiv K.grading (π.toFun ek0) (-sh j)) =
        π.toFun ek
      rw [hsum, map_sum (DirectSum.decomposeAddEquiv K.grading),
        DirectSum.sum_apply, map_sum]
      by_cases h0 : -sh j ∈ (DirectSum.decompose E.grading ek0).support
      · rw [Finset.sum_eq_single (-sh j)]
        · exact DirectSum.decompose_of_mem_same K.grading
            (π.map_grading (-sh j) _ (DirectSum.decompose E.grading ek0 (-sh j)).2)
        · intro p _ hp
          exact DirectSum.decompose_of_mem_ne K.grading
            (π.map_grading p _ (DirectSum.decompose E.grading ek0 p).2) hp
        · intro hnot; exact absurd h0 hnot
      · have hek00 : ek = 0 :=
          congrArg Subtype.val ((DFinsupp.notMem_support_iff (f := DirectSum.decompose E.grading ek0)).mp h0)
        rw [hek00, map_zero]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hp0 : p ≠ -sh j := fun h ↦ h0 (h ▸ hp)
        exact DirectSum.decompose_of_mem_ne K.grading
          (π.map_grading p _ (DirectSum.decompose E.grading ek0 p).2) hp0
    have hsame : ((DirectSum.decompose K.grading (π.toFun ek0) (-sh j) : K.grading (-sh j)) : K.M) =
        gk := by
      rw [hek0]; exact DirectSum.decompose_of_mem_same K.grading hgk_mem
    exact hdec.symm.trans hsame
  choose ek hek_deg hek_π using hgen
  let s : K.M →ₗ[MulOpposite A.toDGA.A] E.M :=
    { toFun := fun x ↦ ∑ j : Fin m, MulOpposite.op (e x j).1 • ek j
      map_add' := fun x y ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h : (e (x + y) j).1 = (e x j).1 + (e y j).1 := by
          rw [map_add, Pi.add_apply]; rfl
        rw [h, MulOpposite.op_add, add_smul]
      map_smul' := fun b x ↦ by
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change MulOpposite.op ((e x j).1 * MulOpposite.unop b) • ek j =
          b • (MulOpposite.op (e x j).1 • ek j)
        rw [MulOpposite.op_mul, mul_smul, MulOpposite.op_unop] }
  refine ⟨s,
    fun n x hx ↦ by
      change (∑ j : Fin m, MulOpposite.op (e x j).1 • ek j) ∈ E.grading n
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have hxj : (e x j).1 ∈ A.toDGA.grading (n + sh j) := (hdeg n x).mp hx j
      have hmem := E.smul_mem (-sh j) (n + sh j) (ek j) (e x j).1 (hek_deg j) hxj
      have hidx : -sh j + (n + sh j) = n := by omega
      rwa [hidx] at hmem,
    fun x ↦ by
      change π.toFun (∑ j : Fin m, MulOpposite.op (e x j).1 • ek j) = x
      rw [map_sum]
      apply e.injective
      rw [map_sum]
      funext l
      rw [Finset.sum_apply]
      have hterm : ∀ j : Fin m,
          e (π.toFun (MulOpposite.op (e x j).1 • ek j)) l =
            if j = l then e x l else 0 := by
        intro j
        rw [π.map_smul, hek_π j, map_smul, e.apply_symm_apply, Pi.smul_apply]
        dsimp only [basisVec]
        by_cases hjl : j = l
        · subst hjl
          simp only [basisVec, ↓reduceDIte, ↓reduceIte]
          apply Subtype.ext
          change A.idem (v j) * (e x j).1 = (e x j).1
          exact (e x j).2
        · simp only [basisVec, hjl, Ne.symm hjl, ↓reduceDIte, ↓reduceIte, smul_zero]
      simp_rw [hterm, Finset.sum_ite_eq', if_pos (Finset.mem_univ l)]⟩

lemma HasFiniteVertexCell.gradedSplitProjective {k : Type 0} [Field k] (A : FiniteDirectedDGA k)
    {K : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (hK : A.HasFiniteVertexCell K) :
    IntegralARC.Line.GradedSplitProjective K :=
  A.gradedSplitProjective_of_gradedBasis hK.gradedBasis

lemma HasFiniteVertexCell.free_finite {K : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (hK : A.HasFiniteVertexCell K) :
    Module.Free R K.M ∧ Module.Finite R K.M := by
  obtain ⟨m, v, _, e, _⟩ := hK.gradedBasis
  haveI : ∀ k : Fin m, Module.Free R (A.vertexProj (v k)).M := fun k ↦ (A.vertexProj_free_finite _).1
  haveI : ∀ k : Fin m, Module.Finite R (A.vertexProj (v k)).M := fun k ↦ (A.vertexProj_free_finite _).2
  let eR : K.M ≃ₗ[R] ((k : Fin m) → (A.vertexProj (v k)).M) :=
    { toFun := e
      invFun := e.symm
      map_add' := e.map_add'
      map_smul' := fun r x ↦ by
        letI := K.rmodule
        letI := K.isScalarTower
        letI : ∀ k, Module (MulOpposite A.toDGA.A) (A.vertexProj (v k)).M :=
          fun k ↦ (A.vertexProj (v k)).rmodule
        letI : ∀ k, IsScalarTower R (MulOpposite A.toDGA.A) (A.vertexProj (v k)).M :=
          fun k ↦ (A.vertexProj (v k)).isScalarTower
        have h1 : r • x = MulOpposite.op (algebraMap R A.toDGA.A r) • x := by
          rw [← smul_one_smul (MulOpposite A.toDGA.A) r x, Algebra.algebraMap_eq_smul_one,
            MulOpposite.op_smul, MulOpposite.op_one]
        change e (r • x) = r • e x
        rw [h1, map_smul]
        funext k
        change MulOpposite.op (algebraMap R A.toDGA.A r) • e x k = r • e x k
        rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, MulOpposite.op_one,
          smul_one_smul]
      left_inv := e.left_inv
      right_inv := e.right_inv }
  exact ⟨Module.Free.of_equiv eR.symm, Module.Finite.equiv eR.symm⟩

lemma HasFiniteVertexCell.bounded {K : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (hK : A.HasFiniteVertexCell K) :
    ∃ lo hi : ℤ, ∀ n : ℤ, (n < lo ∨ hi < n) → K.grading n = ⊥ := by
  obtain ⟨m, v, sh, e, hdeg⟩ := hK.gradedBasis
  let lo := Finset.univ.fold min 0 (fun k : Fin m ↦ A.minDeg - sh k)
  let hi := Finset.univ.fold max 0 (fun k : Fin m ↦ A.maxDeg - sh k)
  refine ⟨lo, hi, fun n hn ↦ ?_⟩
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply e.injective
  rw [map_zero]
  funext k
  have hlo : lo ≤ A.minDeg - sh k := by
    have : ∀ (s : Finset (Fin m)), k ∈ s → s.fold min 0 (fun j ↦ A.minDeg - sh j) ≤ A.minDeg - sh k := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => exact absurd hs (Finset.notMem_empty _)
      | cons a t ha iht =>
        rw [Finset.fold_cons]
        rcases Finset.mem_cons.mp hs with rfl | ht
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (iht ht)
    exact this Finset.univ (Finset.mem_univ k)
  have hhi : A.maxDeg - sh k ≤ hi := by
    have : ∀ (s : Finset (Fin m)), k ∈ s → A.maxDeg - sh k ≤ s.fold max 0 (fun j ↦ A.maxDeg - sh j) := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => exact absurd hs (Finset.notMem_empty _)
      | cons a t ha iht =>
        rw [Finset.fold_cons]
        rcases Finset.mem_cons.mp hs with rfl | ht
        · exact le_max_left _ _
        · exact le_trans (iht ht) (le_max_right _ _)
    exact this Finset.univ (Finset.mem_univ k)
  have hxk : e x k ∈ (A.vertexProj (v k)).grading (n + sh k) := (hdeg n x).mp hx k
  have hbot := A.vertexProj_bounded (v k) (n + sh k) (by omega)
  rw [hbot] at hxk
  exact hxk

/-- Every finite vertex-projective cell module is left-orthogonal to acyclics in `K(A)`. -/
lemma HasFiniteVertexCell.leftOrthogonal_acyclic {K : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (hK : A.HasFiniteVertexCell K) :
    (acyclic' A.toDGA).leftOrthogonal ((toHomotopyCategory A.toDGA).obj K) := by
  induction hK with
  | of_subsingleton h =>
    intro Z f _
    obtain ⟨f0, rfl⟩ := Quot.exists_rep f
    have h0 : f0 = 0 := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ by
      have hx0 : x = 0 := @Subsingleton.elim _ h x 0
      rw [hx0, map_zero]; rfl)
    rw [h0]; rfl
  | vertexProj i => exact A.vertexProj_leftOrthogonal_acyclic i
  | @shift K _ n ih =>
    have hshift : (((toHomotopyCategory A.toDGA).obj K)⟦n⟧) =
        (toHomotopyCategory A.toDGA).obj (DifferentialGradedModule.shift K n) :=
      CategoryTheory.Quotient.functor_obj_shift (homotopyRel A.toDGA) ℤ K n
    rw [← hshift]
    exact ObjectProperty.le_shift (acyclic' A.toDGA).leftOrthogonal n _ ih
  | @directSumFin m F _ ih =>
    exact leftOrthogonal_acyclic_of_directSum (directSumInj F)
      (LinearEquiv.refl (MulOpposite A.toDGA.A) (⨁ k : Fin m, (F k).M))
      (fun _ _ ↦ rfl) (fun _ _ hz k ↦ hz k) ih
  | @cone K L f _ _ ihK ihL =>
    have hshift : (((toHomotopyCategory A.toDGA).obj K)⟦(1 : ℤ)⟧) =
        (toHomotopyCategory A.toDGA).obj (DifferentialGradedModule.shift K 1) :=
      CategoryTheory.Quotient.functor_obj_shift (homotopyRel A.toDGA) ℤ K 1
    have ihK1 : (acyclic' A.toDGA).leftOrthogonal
        ((toHomotopyCategory A.toDGA).obj (DifferentialGradedModule.shift K 1)) := by
      rw [← hshift]
      exact ObjectProperty.le_shift (acyclic' A.toDGA).leftOrthogonal (1 : ℤ) _ ihK
    exact leftOrthogonal_acyclic_of_isAdmissibleShortExact A.toDGA
      (coneInclusion f) (coneProjection f) (mappingCone_isAdmissibleShortExact f) ihL ihK1
  | @iso K L e _ ih =>
    exact leftOrthogonal_acyclic_of_iso A.toDGA e ih

lemma HasFiniteVertexCell.bijective_q_map {K : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (hK : A.HasFiniteVertexCell K) (M : DifferentialGradedModule.{0, 0, 0} A.toDGA) :
    Function.Bijective
      (((quasiIsomorphisms' A.toDGA).Q).map :
        ((toHomotopyCategory A.toDGA).obj K ⟶ (toHomotopyCategory A.toDGA).obj M) → _) :=
  bijective_q_map_of_leftOrthogonal (HasFiniteVertexCell.leftOrthogonal_acyclic A hK)
    ((toHomotopyCategory A.toDGA).obj M)

/-- Every mapping cone triangle is distinguished in `HomotopyCategory A`. -/
private lemma mappingConeTriangle_mem_distTriang {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R}
    {K L : DifferentialGradedModule.{0, 0, 0} A} (f : K ⟶ L) :
    mappingConeTriangle f ∈ distTriang (HomotopyCategory A) := by
  obtain ⟨L', M', f', g', hfg', _, _, e_cone, _, _⟩ :=
    exists_associatedTriangle_iso_mappingConeTriangle f
  exact isomorphic_distinguished _ (associatedTriangle_mem_distTriang A f' g' hfg') _ e_cone.symm

/-- Every finite vertex-projective cell module is compact in `D(A)`. -/
lemma HasFiniteVertexCell.isCompactObject {K : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (hK : A.HasFiniteVertexCell K) :
    IsCompactObject.{0}
      ((toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).obj K) := by
  letI := K.rmodule
  letI := K.isScalarTower
  haveI := hK.free_finite.2
  have hfin : DifferentialGradedModule.IsFinite K := by
    obtain ⟨s, hs⟩ := ‹Module.Finite R K.M›
    refine ⟨⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
    have hx : x ∈ Submodule.span R (s : Set K.M) := by rw [hs]; trivial
    refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy)
      (Submodule.zero_mem _) (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun r y _ hy ↦ ?_) hx
    rw [← smul_one_smul (MulOpposite A.toDGA.A) r y]
    exact Submodule.smul_mem _ _ hy
  exact isCompactObject_q_of_isFinite A.toDGA hfin hK.bijective_q_map

end FiniteVertexCell

/-! ## Section 3: Explicit Vertex Cohomology and Mapping-Cone Exactness -/

section VertexCohomology

variable {R : Type 0} [CommRing R] (A : FiniteDirectedDGA R)

/-- Helper: `d (op e_i • x) = op e_i • d x` in any right DG `A`-module `M`. -/
lemma d_op_idem_smul {M : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (i : Fin A.numVertices) (x : M.M) :
    letI := M.rmodule
    M.d (MulOpposite.op (A.idem i) • x) = MulOpposite.op (A.idem i) • M.d x := by
  letI := M.rmodule
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp [smul_zero, map_zero]
  | add a b ha hb => simp [smul_add, map_add, ha, hb]
  | @homogeneous p y =>
    rw [M.leibniz p 0 y.1 (A.idem i) y.2 (A.idem_deg0 i), A.idem_d,
      MulOpposite.op_zero, zero_smul, zsmul_zero, add_zero]

/-- Degree-`n` vertex-`i` cocycles `Z^n(M e_i)`. -/
noncomputable def vertexCocycles (M : DifferentialGradedModule.{0, 0, 0} A.toDGA)
    (i : Fin A.numVertices) (n : ℤ) : Submodule R M.M :=
  letI := M.rmodule
  { carrier := {x : M.M | x ∈ M.grading n ∧ MulOpposite.op (A.idem i) • x = x ∧ M.d x = 0}
    zero_mem' := ⟨Submodule.zero_mem _, smul_zero _, map_zero _⟩
    add_mem' := fun ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩ ↦
      ⟨Submodule.add_mem _ h1 g1, by rw [smul_add, h2, g2], by rw [map_add, h3, g3, add_zero]⟩
    smul_mem' := fun r _ ⟨h1, h2, h3⟩ ↦
      ⟨Submodule.smul_mem _ r h1, by rw [smul_comm, h2], by rw [map_smul, h3, smul_zero]⟩ }

/-- Degree-`n` vertex-`i` coboundaries `B^n(M e_i) ≤ Z^n(M e_i)`. -/
noncomputable def vertexCoboundaries (M : DifferentialGradedModule.{0, 0, 0} A.toDGA)
    (i : Fin A.numVertices) (n : ℤ) : Submodule R (A.vertexCocycles M i n) :=
  letI := M.rmodule
  { carrier := {z | ∃ y : M.M, y ∈ M.grading (n - 1) ∧ MulOpposite.op (A.idem i) • y = y ∧ M.d y = z.1}
    zero_mem' := ⟨0, Submodule.zero_mem _, smul_zero _, map_zero _⟩
    add_mem' := fun ⟨y₁, hy₁, hi₁, hd₁⟩ ⟨y₂, hy₂, hi₂, hd₂⟩ ↦
      ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by rw [smul_add, hi₁, hi₂],
        by rw [map_add, hd₁, hd₂]; rfl⟩
    smul_mem' := fun r _ ⟨y, hy, hi, hd⟩ ↦
      ⟨r • y, Submodule.smul_mem _ r hy, by rw [smul_comm, hi],
        by rw [map_smul, hd]; rfl⟩ }

/-- Degree-`n` vertex-`i` cohomology `H^n(M e_i) = Z^n(M e_i) ⧸ B^n(M e_i)`. -/
abbrev vertexCohom (M : DifferentialGradedModule.{0, 0, 0} A.toDGA)
    (i : Fin A.numVertices) (n : ℤ) : Type 0 :=
  A.vertexCocycles M i n ⧸ A.vertexCoboundaries M i n

/-- Functorial `R`-linear map `H^n(M e_i) →ₗ[R] H^n(N e_i)` induced by `f : M ⟶ N`. -/
noncomputable def vertexCohomMap {M N : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (f : M ⟶ N) (i : Fin A.numVertices) (n : ℤ) :
    A.vertexCohom M i n →ₗ[R] A.vertexCohom N i n :=
  Submodule.mapQ (A.vertexCoboundaries M i n) (A.vertexCoboundaries N i n)
    { toFun := fun z ↦ ⟨f.toFun z.1,
        f.map_grading n z.1 z.2.1,
        by
          letI := M.rmodule; letI := N.rmodule
          rw [← f.map_smul, z.2.2.1],
        by
          have hd := LinearMap.congr_fun f.map_d z.1
          change f.toFun (M.d z.1) = N.d (f.toFun z.1) at hd
          rw [← hd, z.2.2.2, map_zero]⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add f.toFun z₁.1 z₂.1)
      map_smul' := fun r z ↦ Subtype.ext (map_smul f.toFun r z.1) }
    (by
      rintro z ⟨y, hy, hi, hd⟩
      refine ⟨f.toFun y, f.map_grading (n - 1) y hy, ?_, ?_⟩
      · letI := M.rmodule; letI := N.rmodule
        rw [← f.map_smul, hi]
      · have hmd := LinearMap.congr_fun f.map_d y
        change f.toFun (M.d y) = N.d (f.toFun y) at hmd
        rw [← hmd, hd]; rfl)

@[simp] lemma vertexCohomMap_mk {M N : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (f : M ⟶ N) (i : Fin A.numVertices) (n : ℤ) (z : A.vertexCocycles M i n) :
    A.vertexCohomMap f i n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨f.toFun z.1, f.map_grading n z.1 z.2.1,
        by letI := M.rmodule; letI := N.rmodule; rw [← f.map_smul, z.2.2.1],
        by
          have hd := LinearMap.congr_fun f.map_d z.1
          change f.toFun (M.d z.1) = N.d (f.toFun z.1) at hd
          rw [← hd, z.2.2.2, map_zero]⟩ := rfl

/-- If `M` has vanishing vertex cohomology at all vertices and degrees, then `M` is acyclic. -/
lemma isAcyclic_of_vertexCohom_subsingleton (M : DifferentialGradedModule.{0, 0, 0} A.toDGA)
    (h : ∀ (i : Fin A.numVertices) (n : ℤ), Subsingleton (A.vertexCohom M i n)) :
    ∀ (n : ℤ) (x : M.M), x ∈ M.grading n → M.d x = 0 →
      ∃ y : M.M, y ∈ M.grading (n - 1) ∧ M.d y = x := by
  letI := M.rmodule
  intro n x hx hdx
  have hpiece : ∀ i : Fin A.numVertices,
      ∃ yi : M.M, yi ∈ M.grading (n - 1) ∧ M.d yi = MulOpposite.op (A.idem i) • x := by
    intro i
    let zi : A.vertexCocycles M i n :=
      ⟨MulOpposite.op (A.idem i) • x,
        by simpa [add_zero] using M.smul_mem n 0 x (A.idem i) hx (A.idem_deg0 i),
        by rw [← mul_smul, ← MulOpposite.op_mul, A.idem_self],
        by rw [A.d_op_idem_smul i x, hdx, smul_zero]⟩
    have h0 : (Submodule.Quotient.mk zi : A.vertexCohom M i n) = 0 :=
      @Subsingleton.elim _ (h i n) _ _
    obtain ⟨yi, hyi_deg, _, hyi_d⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
    exact ⟨yi, hyi_deg, hyi_d⟩
  choose yi hyi_deg hyi_d using hpiece
  refine ⟨∑ i : Fin A.numVertices, yi i, Submodule.sum_mem _ fun i _ ↦ hyi_deg i, ?_⟩
  rw [map_sum]
  simp_rw [hyi_d, ← Finset.sum_smul]
  have hsum : ∑ i : Fin A.numVertices, MulOpposite.op (A.idem i) = MulOpposite.op (1 : A.toDGA.A) := by
    change ∑ i : Fin A.numVertices, MulOpposite.opAddEquiv (A.idem i) = MulOpposite.opAddEquiv 1
    rw [← map_sum, A.sum_idem]
  rw [hsum, MulOpposite.op_one, one_smul]

/-- **Cone exactness at vertex `i`**: if `f* : H^p(K e_i) → H^p(L e_i)` is surjective for all `p`,
then `H^n((coneModule f) e_i) ≃ₗ[R] ker (f* : H^{n+1}(K e_i) → H^{n+1}(L e_i))`! -/
noncomputable def coneVertexCohomEquivKer
    {K L : DifferentialGradedModule.{0, 0, 0} A.toDGA} (f : K ⟶ L) (i : Fin A.numVertices)
    (hsurj : ∀ p : ℤ, Function.Surjective (A.vertexCohomMap f i p)) (n : ℤ) :
    A.vertexCohom (coneModule f) i n ≃ₗ[R]
      LinearMap.ker (A.vertexCohomMap f i (n + 1)) := by
  letI := K.rmodule; letI := L.rmodule; letI := (coneModule f).rmodule
  -- Connecting map `[(l, k)] ↦ [k]` into `ker (f*_{n+1})`
  let connZ : A.vertexCocycles (coneModule f) i n →ₗ[R]
      LinearMap.ker (A.vertexCohomMap f i (n + 1)) :=
    { toFun := fun z ↦
        let p := (cone f).coordinates z.1
        have hdeg : p.1 ∈ L.grading n ∧ p.2 ∈ K.grading (n + 1) :=
          ((cone f).grading_iff n z.1).mp z.2.1
        have hidem : MulOpposite.op (A.idem i) • p.1 = p.1 ∧
            MulOpposite.op (A.idem i) • p.2 = p.2 := by
          have h := congrArg (cone f).coordinates z.2.2.1
          exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        have hdiff : L.d p.1 + f.toFun p.2 = 0 ∧ -K.d p.2 = 0 := by
          have h := (cone f).differential z.1
          rw [z.2.2.2, map_zero] at h
          exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
        let kz : A.vertexCocycles K i (n + 1) :=
          ⟨p.2, hdeg.2, hidem.2, neg_eq_zero.mp hdiff.2⟩
        ⟨Submodule.Quotient.mk kz, by
          rw [LinearMap.mem_ker, vertexCohomMap_mk, Submodule.Quotient.mk_eq_zero]
          refine ⟨-p.1, by simpa [add_sub_cancel_right] using Submodule.neg_mem _ hdeg.1,
            by rw [smul_neg, hidem.1], ?_⟩
          rw [map_neg]
          exact (eq_neg_of_add_eq_zero_right hdiff.1).symm⟩
      map_add' := fun z₁ z₂ ↦ by
        apply Subtype.ext
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        congr 1
      map_smul' := fun r z ↦ by
        apply Subtype.ext
        change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1 }
  have hker : A.vertexCoboundaries (coneModule f) i n ≤ LinearMap.ker connZ := by
    rintro z ⟨y, hy_deg, hy_idem, hy_d⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change (Submodule.Quotient.mk _ : A.vertexCohom K i (n + 1)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    let py := (cone f).coordinates y
    have hy12 := ((cone f).grading_iff (n - 1) y).mp hy_deg
    have hyid := congrArg (cone f).coordinates hy_idem
    have hd := (cone f).differential y
    rw [hy_d] at hd
    refine ⟨-py.2, ?_, ?_, ?_⟩
    · have hidx : n - 1 + 1 = n + 1 - 1 := by omega
      rw [← hidx]; exact Submodule.neg_mem _ hy12.2
    · rw [smul_neg]; exact congrArg Neg.neg (congrArg Prod.snd hyid)
    · rw [map_neg]; exact (congrArg Prod.snd hd).symm
  let conn : A.vertexCohom (coneModule f) i n →ₗ[R]
      LinearMap.ker (A.vertexCohomMap f i (n + 1)) :=
    Submodule.liftQ _ connZ hker
  refine LinearEquiv.ofBijective conn ⟨?_, ?_⟩
  · -- Injectivity!
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [LinearMap.mem_ker] at hc
    change connZ z = 0 at hc
    have hk0 : ((connZ z).1 : A.vertexCohom K i (n + 1)) = 0 := congrArg Subtype.val hc
    obtain ⟨k', hk'_deg, hk'_idem, hk'_d⟩ := (Submodule.Quotient.mk_eq_zero _).mp hk0
    let p := (cone f).coordinates z.1
    have hdeg := ((cone f).grading_iff n z.1).mp z.2.1
    have hidem : MulOpposite.op (A.idem i) • p.1 = p.1 ∧
        MulOpposite.op (A.idem i) • p.2 = p.2 := by
      have h := congrArg (cone f).coordinates z.2.2.1
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have hdiff : L.d p.1 + f.toFun p.2 = 0 ∧ -K.d p.2 = 0 := by
      have h := (cone f).differential z.1
      rw [z.2.2.2, map_zero] at h
      exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
    have hk'_deg' : k' ∈ K.grading n := by simpa [add_sub_cancel_right] using hk'_deg
    -- `p.1 + f k'` is a cocycle in `L^n e_i`!
    let lz : A.vertexCocycles L i n :=
      ⟨p.1 + f.toFun k',
        Submodule.add_mem _ hdeg.1 (f.map_grading n k' hk'_deg'),
        by rw [smul_add, hidem.1, ← f.map_smul, hk'_idem],
        by
          have hfd := LinearMap.congr_fun f.map_d k'
          change f.toFun (K.d k') = L.d (f.toFun k') at hfd
          rw [map_add, ← hfd, hk'_d]; exact hdiff.1⟩
    -- Use surjectivity of `f*` in degree `n`!
    obtain ⟨ck, hck⟩ := hsurj n (Submodule.Quotient.mk lz)
    obtain ⟨k'', rfl⟩ := Submodule.Quotient.mk_surjective _ ck
    rw [vertexCohomMap_mk] at hck
    have hsub0 : Submodule.Quotient.mk (⟨f.toFun k''.1 - lz.1,
        Submodule.sub_mem _ (f.map_grading n k''.1 k''.2.1) lz.2.1,
        by rw [smul_sub, ← f.map_smul, k''.2.2.1, lz.2.2.1],
        by
          have hd := LinearMap.congr_fun f.map_d k''.1
          change f.toFun (K.d k''.1) = L.d (f.toFun k''.1) at hd
          rw [map_sub, ← hd, k''.2.2.2, map_zero, lz.2.2.2, sub_self]⟩ :
        A.vertexCocycles L i n) = (0 : A.vertexCohom L i n) := by
      have h1 := sub_eq_zero.mpr hck
      rwa [← Submodule.Quotient.mk_sub] at h1
    obtain ⟨l', hl'_deg, hl'_idem, hl'_d⟩ := (Submodule.Quotient.mk_eq_zero _).mp hsub0
    have hl'_d' : L.d l' = f.toFun k''.1 - (p.1 + f.toFun k') := hl'_d
    -- Now `y := (-l', k'' - k')` satisfies `d y = (p.1, p.2) = z`!
    rw [Submodule.Quotient.mk_eq_zero]
    let y : (coneModule f).M := (cone f).coordinates.symm (-l', k''.1 - k')
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [(cone f).grading_iff, (cone f).coordinates.apply_symm_apply]
      refine ⟨Submodule.neg_mem _ hl'_deg, ?_⟩
      have hidx : n - 1 + 1 = n := by omega
      rw [hidx]; exact Submodule.sub_mem _ k''.2.1 hk'_deg'
    · apply (cone f).coordinates.injective
      change (MulOpposite.op (A.idem i) • (-l'), MulOpposite.op (A.idem i) • (k''.1 - k')) = (-l', k''.1 - k')
      rw [smul_neg, hl'_idem, smul_sub, k''.2.2.1, hk'_idem]
    · apply (cone f).coordinates.injective
      rw [(cone f).differential, (cone f).coordinates.apply_symm_apply]
      apply Prod.ext
      · change L.d (-l') + f.toFun (k''.1 - k') = p.1
        rw [map_neg, hl'_d', map_sub]
        abel
      · change -K.d (k''.1 - k') = p.2
        rw [map_sub, k''.2.2.2, zero_sub, neg_neg]
        exact hk'_d
  · -- Surjectivity!
    rintro ⟨ck, hck⟩
    obtain ⟨kz, rfl⟩ := Submodule.Quotient.mk_surjective _ ck
    rw [LinearMap.mem_ker, vertexCohomMap_mk, Submodule.Quotient.mk_eq_zero] at hck
    obtain ⟨l0, hl0_deg, hl0_idem, hl0_d⟩ := hck
    have hl0_deg' : l0 ∈ L.grading n := by simpa [add_sub_cancel_right] using hl0_deg
    let z : A.vertexCocycles (coneModule f) i n :=
      ⟨(cone f).coordinates.symm (-l0, kz.1),
        by
          rw [(cone f).grading_iff, (cone f).coordinates.apply_symm_apply]
          exact ⟨Submodule.neg_mem _ hl0_deg', kz.2.1⟩,
        by
          apply (cone f).coordinates.injective
          change (MulOpposite.op (A.idem i) • (-l0), MulOpposite.op (A.idem i) • kz.1) = (-l0, kz.1)
          rw [smul_neg, hl0_idem, kz.2.2.1],
        by
          apply (cone f).coordinates.injective
          rw [(cone f).differential, (cone f).coordinates.apply_symm_apply, map_zero]
          apply Prod.ext
          · change L.d (-l0) + f.toFun kz.1 = 0
            rw [map_neg, hl0_d, neg_add_cancel]
          · change -K.d kz.1 = 0
            rw [kz.2.2.2, neg_zero]⟩
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    apply Subtype.ext
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk kz
    congr 1

/-- If `f* : H^p(K e_i) → H^p(L e_i)` is bijective for all `p`, then `H^n((coneModule f) e_i) = 0`. -/
lemma cone_vertexCohom_subsingleton_of_bijective
    {K L : DifferentialGradedModule.{0, 0, 0} A.toDGA} (f : K ⟶ L) (i : Fin A.numVertices)
    (hbij : ∀ p : ℤ, Function.Bijective (A.vertexCohomMap f i p)) (n : ℤ) :
    Subsingleton (A.vertexCohom (coneModule f) i n) := by
  let e := A.coneVertexCohomEquivKer f i (fun p ↦ (hbij p).2) n
  have hker : Subsingleton (LinearMap.ker (A.vertexCohomMap f i (n + 1))) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    exact (hbij (n + 1)).1 (x.2.trans y.2.symm)
  exact e.toEquiv.subsingleton

/-- If `K e_j = 0`, then `H^n((coneModule f) e_j) ≃ₗ[R] H^n(L e_j)`. -/
noncomputable def coneVertexCohomEquivOfLeftZero
    {K L : DifferentialGradedModule.{0, 0, 0} A.toDGA} (f : K ⟶ L) (j : Fin A.numVertices)
    (hzero : ∀ x : K.M, letI := K.rmodule; MulOpposite.op (A.idem j) • x = 0) (n : ℤ) :
    A.vertexCohom (coneModule f) j n ≃ₗ[R] A.vertexCohom L j n := by
  letI := K.rmodule; letI := L.rmodule; letI := (coneModule f).rmodule
  have hzeroK : ∀ p : ℤ, Subsingleton (A.vertexCohom K j p) := fun p ↦ ⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    congr 1; apply Subtype.ext
    rw [← x.2.2.1, hzero x.1, ← y.2.2.1, hzero y.1]⟩
  -- Inclusion `L → coneModule f` induces the inverse!
  let toL : A.vertexCocycles (coneModule f) j n →ₗ[R] A.vertexCohom L j n :=
    { toFun := fun z ↦
        let p := (cone f).coordinates z.1
        have hp2 : p.2 = 0 := by
          have h := congrArg (fun u ↦ ((cone f).coordinates u).2) z.2.2.1
          change MulOpposite.op (A.idem j) • p.2 = p.2 at h
          rw [hzero p.2] at h; exact h.symm
        have hdeg := ((cone f).grading_iff n z.1).mp z.2.1
        have hidem := congrArg (fun u ↦ ((cone f).coordinates u).1) z.2.2.1
        have hdiff : L.d p.1 = 0 := by
          have h := congrArg Prod.fst ((cone f).differential z.1)
          rw [z.2.2.2, map_zero, hp2, map_zero, add_zero] at h
          exact h.symm
        Submodule.Quotient.mk ⟨p.1, hdeg.1, hidem, hdiff⟩
      map_add' := fun z₁ z₂ ↦ by
        rw [← Submodule.Quotient.mk_add]; congr 1
      map_smul' := fun r z ↦ by
        rw [← Submodule.Quotient.mk_smul]; congr 1 }
  have hker : A.vertexCoboundaries (coneModule f) j n ≤ LinearMap.ker toL := by
    rintro z ⟨y, hy_deg, hy_idem, hy_d⟩
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk _ = (0 : A.vertexCohom L j n)
    rw [Submodule.Quotient.mk_eq_zero]
    let py := (cone f).coordinates y
    have hpy2 : py.2 = 0 := by
      have h := congrArg (fun u ↦ ((cone f).coordinates u).2) hy_idem
      change MulOpposite.op (A.idem j) • py.2 = py.2 at h
      rw [hzero py.2] at h; exact h.symm
    have hd := congrArg Prod.fst ((cone f).differential y)
    rw [hy_d, hpy2, map_zero, add_zero] at hd
    exact ⟨py.1, ((cone f).grading_iff (n - 1) y).mp hy_deg |>.1,
      congrArg (fun u ↦ ((cone f).coordinates u).1) hy_idem, hd.symm⟩
  let fwd := Submodule.liftQ _ toL hker
  let bwd := A.vertexCohomMap (coneInclusion f) j n
  refine LinearEquiv.ofLinear fwd bwd ?_ ?_
  · apply LinearMap.ext; intro c
    obtain ⟨lz, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk lz
    congr 1
  · apply LinearMap.ext; intro c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
    congr 1; apply Subtype.ext
    apply (cone f).coordinates.injective
    change (cone f).coordinates ((coneInclusion f).toFun ((cone f).coordinates z.1).1) = (cone f).coordinates z.1
    rw [(cone f).inclusion_coordinates]
    have hp2 : ((cone f).coordinates z.1).2 = 0 := by
      have h := congrArg (fun u ↦ ((cone f).coordinates u).2) z.2.2.1
      change MulOpposite.op (A.idem j) • ((cone f).coordinates z.1).2 = ((cone f).coordinates z.1).2 at h
      rw [hzero _] at h; exact h.symm
    exact Prod.ext rfl hp2.symm

/-- Bounded finitely generated vertex cohomology for a right DG `A`-module `M`. -/
structure HasBoundedFGCohomology (M : DifferentialGradedModule.{0, 0, 0} A.toDGA) : Prop where
  bounded : ∃ lo hi : ℤ, ∀ (i : Fin A.numVertices) (n : ℤ),
    (n < lo ∨ hi < n) → Subsingleton (A.vertexCohom M i n)
  finite : ∀ (i : Fin A.numVertices) (n : ℤ), Module.Finite R (A.vertexCohom M i n)

/-- Any finite vertex-projective cell module has bounded finitely generated vertex cohomology
over a Noetherian ring `R`. -/
lemma HasFiniteVertexCell.hasBoundedFGCohomology [IsNoetherianRing R]
    {K : DifferentialGradedModule.{0, 0, 0} A.toDGA} (hK : A.HasFiniteVertexCell K) :
    A.HasBoundedFGCohomology K := by
  obtain ⟨_, hfin⟩ := hK.free_finite
  obtain ⟨lo, hi, hbd⟩ := hK.bounded
  refine ⟨⟨lo, hi, fun i n hn ↦ ⟨fun a b ↦ ?_⟩⟩, fun i n ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    congr 1; apply Subtype.ext
    have hbot := hbd n hn
    have hx := x.2.1; rw [hbot] at hx
    have hy := y.2.1; rw [hbot] at hy
    exact hx.trans hy.symm
  · haveI : IsNoetherian R K.M := isNoetherian_of_isNoetherianRing_of_finite R K.M
    haveI : Module.Finite R (A.vertexCocycles K i n) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (A.vertexCocycles K i n))
    exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.Quotient.mk_surjective _)

/-- Mapping cone preserves `HasBoundedFGCohomology` over a Noetherian ring `R`. -/
lemma cone_hasBoundedFGCohomology [IsNoetherianRing R]
    {K L : DifferentialGradedModule.{0, 0, 0} A.toDGA} (f : K ⟶ L)
    (hK : A.HasBoundedFGCohomology K) (hL : A.HasBoundedFGCohomology L) :
    A.HasBoundedFGCohomology (coneModule f) := by
  letI := K.rmodule; letI := L.rmodule; letI := (coneModule f).rmodule
  obtain ⟨loK, hiK, hbK⟩ := hK.bounded
  obtain ⟨loL, hiL, hbL⟩ := hL.bounded
  -- Exactness `H^n(L e_i) → H^n(cone e_i) → H^{n+1}(K e_i)` via `coneInclusion` and `coneProjection`
  let inclMap (i : Fin A.numVertices) (n : ℤ) := A.vertexCohomMap (coneInclusion f) i n
  let projMap (i : Fin A.numVertices) (n : ℤ) :
      A.vertexCohom (coneModule f) i n →ₗ[R] A.vertexCohom K i (n + 1) :=
    Submodule.liftQ _
      { toFun := fun z ↦
          let p := (cone f).coordinates z.1
          have hdeg := ((cone f).grading_iff n z.1).mp z.2.1
          have hidem := congrArg (fun u ↦ ((cone f).coordinates u).2) z.2.2.1
          have hdiff := congrArg Prod.snd ((cone f).differential z.1)
          have hdk : K.d p.2 = 0 := by
            rw [z.2.2.2, map_zero] at hdiff; exact neg_eq_zero.mp hdiff.symm
          Submodule.Quotient.mk ⟨p.2, hdeg.2, hidem, hdk⟩
        map_add' := fun z₁ z₂ ↦ by
          rw [← Submodule.Quotient.mk_add]; congr 1
        map_smul' := fun r z ↦ by
          rw [← Submodule.Quotient.mk_smul]; congr 1 }
      (by
        rintro z ⟨y, hy_deg, hy_idem, hy_d⟩
        rw [LinearMap.mem_ker]
        change Submodule.Quotient.mk _ = (0 : A.vertexCohom K i (n + 1))
        rw [Submodule.Quotient.mk_eq_zero]
        let py := (cone f).coordinates y
        have hy12 := ((cone f).grading_iff (n - 1) y).mp hy_deg
        have hyid := congrArg (fun u ↦ ((cone f).coordinates u).2) hy_idem
        have hd := congrArg Prod.snd ((cone f).differential y)
        rw [hy_d] at hd
        refine ⟨-py.2, ?_, ?_, ?_⟩
        · have hidx : n - 1 + 1 = n + 1 - 1 := by omega
          rw [← hidx]; exact Submodule.neg_mem _ hy12.2
        · rw [smul_neg]; exact congrArg Neg.neg hyid
        · rw [map_neg]; exact hd.symm)
  have hexact : ∀ (i : Fin A.numVertices) (n : ℤ) (c : A.vertexCohom (coneModule f) i n),
      projMap i n c = 0 → c ∈ LinearMap.range (inclMap i n) := by
    intro i n c hc
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨k', hk'_deg, hk'_idem, hk'_d⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc
    let p := (cone f).coordinates z.1
    have hdeg := ((cone f).grading_iff n z.1).mp z.2.1
    have hidem : MulOpposite.op (A.idem i) • p.1 = p.1 ∧
        MulOpposite.op (A.idem i) • p.2 = p.2 := by
      have h := congrArg (cone f).coordinates z.2.2.1
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have hdiff : L.d p.1 + f.toFun p.2 = 0 := by
      have h := congrArg Prod.fst ((cone f).differential z.1)
      rw [z.2.2.2, map_zero] at h; exact h.symm
    have hk'_deg' : k' ∈ K.grading n := by simpa [add_sub_cancel_right] using hk'_deg
    let lz : A.vertexCocycles L i n :=
      ⟨p.1 + f.toFun k',
        Submodule.add_mem _ hdeg.1 (f.map_grading n k' hk'_deg'),
        by rw [smul_add, hidem.1, ← f.map_smul, hk'_idem],
        by
          have hfd := LinearMap.congr_fun f.map_d k'
          change f.toFun (K.d k') = L.d (f.toFun k') at hfd
          rw [map_add, ← hfd, hk'_d]; exact hdiff⟩
    refine ⟨Submodule.Quotient.mk lz, ?_⟩
    rw [← sub_eq_zero]
    change inclMap i n (Submodule.Quotient.mk lz) - Submodule.Quotient.mk z = 0
    rw [vertexCohomMap_mk, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    let y : (coneModule f).M := (cone f).coordinates.symm (0, k')
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [(cone f).grading_iff, (cone f).coordinates.apply_symm_apply]
      refine ⟨Submodule.zero_mem _, ?_⟩
      have hidx : n - 1 + 1 = n := by omega
      rwa [hidx]
    · apply (cone f).coordinates.injective
      change (MulOpposite.op (A.idem i) • (0 : L.M), MulOpposite.op (A.idem i) • k') = (0, k')
      rw [smul_zero, hk'_idem]
    · apply (cone f).coordinates.injective
      rw [(cone f).differential, (cone f).coordinates.apply_symm_apply]
      change (L.d 0 + f.toFun k', -K.d k') =
        (cone f).coordinates ((coneInclusion f).toFun lz.1) - (cone f).coordinates z.1
      rw [(cone f).inclusion_coordinates]
      apply Prod.ext
      · change L.d 0 + f.toFun k' = (p.1 + f.toFun k') - p.1
        rw [map_zero, zero_add, add_sub_cancel_left]
      · change -K.d k' = 0 - p.2
        rw [zero_sub, hk'_d]
  refine ⟨⟨min loL (loK - 1), max hiL (hiK - 1), fun i n hn ↦ ⟨fun a b ↦ ?_⟩⟩, fun i n ↦ ?_⟩
  · suffices h0 : ∀ c : A.vertexCohom (coneModule f) i n, c = 0 from (h0 a).trans (h0 b).symm
    intro c
    have hK0 : Subsingleton (A.vertexCohom K i (n + 1)) := hbK i (n + 1) (by omega)
    have hL0 : Subsingleton (A.vertexCohom L i n) := hbL i n (by omega)
    obtain ⟨x, rfl⟩ := hexact i n c (@Subsingleton.elim _ hK0 _ _)
    rw [@Subsingleton.elim _ hL0 x 0, map_zero]
  · -- Finite generation from exactness `H^n(L e_i) → H^n(cone e_i) → H^{n+1}(K e_i)`
    haveI := hK.finite i (n + 1)
    haveI := hL.finite i n
    haveI : IsNoetherian R (A.vertexCohom K i (n + 1)) :=
      isNoetherian_of_isNoetherianRing_of_finite R _
    haveI : Module.Finite R (LinearMap.range (projMap i n)) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    haveI : Module.Finite R (LinearMap.range (inclMap i n)) :=
      Module.Finite.of_surjective (LinearMap.rangeRestrict (inclMap i n))
        (LinearMap.surjective_rangeRestrict _)
    have hker_le : LinearMap.ker (projMap i n) ≤ LinearMap.range (inclMap i n) :=
      fun c hc ↦ hexact i n c hc
    haveI : IsNoetherian R (LinearMap.range (inclMap i n)) :=
      isNoetherian_of_isNoetherianRing_of_finite R _
    haveI : Module.Finite R (LinearMap.ker (projMap i n)) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian
        ((LinearMap.ker (projMap i n)).comap (LinearMap.range (inclMap i n)).subtype))
        |> fun h ↦ by
          let e : ((LinearMap.ker (projMap i n)).comap (LinearMap.range (inclMap i n)).subtype) ≃ₗ[R]
              LinearMap.ker (projMap i n) :=
            { toFun := fun x ↦ ⟨x.1.1, x.2⟩
              invFun := fun x ↦ ⟨⟨x.1, hker_le x.2⟩, x.2⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          exact Module.Finite.equiv e
    haveI : Module.Finite R (A.vertexCohom (coneModule f) i n ⧸ LinearMap.ker (projMap i n)) :=
      Module.Finite.equiv (LinearMap.quotKerEquivRange (projMap i n)).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker (projMap i n))

/-! ### Explicit cohomology of a finite sum of shifted vertex projectives `F = ⨁_s P_i[-d_s]` -/

/-- For `F = ⨁_{s : Fin m} shift (vertexProj A i) (-(deg s))`, construct the canonical DG morphism
`F ⟶ Y` sending generator `s` to cocycle `z s`. -/
noncomputable def directSumVertexProjHom {Y : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (i : Fin A.numVertices) {m : ℕ} (deg : Fin m → ℤ)
    (z : ∀ s : Fin m, A.vertexCocycles Y i (deg s)) :
    directSumObj (fun s : Fin m ↦ shift (A.vertexProj i) (-(deg s))) ⟶ Y :=
  directSumDesc (fun s : Fin m ↦ shift (A.vertexProj i) (-(deg s)))
    (fun s ↦ A.vertexProjHom i (deg s) (z s).1 (z s).2.1 (z s).2.2.2)

/-- For `F = ⨁_{s : Fin m} shift (vertexProj A i) (-(deg s))`, every `j < i` kills `F` on the right! -/
lemma directSumVertexProj_directed_zero {i j : Fin A.numVertices} (hlt : j < i)
    {m : ℕ} (deg : Fin m → ℤ)
    (x : (directSumObj (fun s : Fin m ↦ shift (A.vertexProj i) (-(deg s)))).M) :
    letI := (directSumObj (fun s : Fin m ↦ shift (A.vertexProj i) (-(deg s)))).rmodule
    MulOpposite.op (A.idem j) • x = 0 := by
  let F := fun s : Fin m ↦ shift (A.vertexProj i) (-(deg s))
  let x' : ⨁ s : Fin m, (F s).M := x
  change MulOpposite.op (A.idem j) • x' = 0
  apply DirectSum.ext; intro s
  rw [DirectSum.smul_apply, DirectSum.zero_apply]
  exact A.vertexProj_directed_zero hlt (x' s)

/-- Explicit `R`-basis of `vertexCohom A (⨁_s shift (vertexProj A i) (-(deg s))) i n` indexed by
`{s : Fin m // deg s = n}`, whose `s`-th basis element maps to `[z s]` under
`directSumVertexProjHom`. -/
noncomputable def directSumVertexProjCohomEquiv (i : Fin A.numVertices) {m : ℕ} (deg : Fin m → ℤ)
    (n : ℤ) :
    A.vertexCohom (directSumObj (fun s : Fin m ↦ shift (A.vertexProj i) (-(deg s)))) i n ≃ₗ[R]
      ({s : Fin m // deg s = n} → R) := by
  let F := fun s : Fin m ↦ shift (A.vertexProj i) (-(deg s))
  let asDS (x : (directSumObj F).M) : ⨁ s : Fin m, (F s).M := x
  letI := (directSumObj F).rmodule
  letI := (A.vertexProj i).rmodule
  have hdiag : ∀ a : (A.vertexProj i).M, MulOpposite.op (A.idem i) • a = a →
      ∃! r : R, a = ⟨r • A.idem i, by
        change A.idem i * (r • A.idem i) = r • A.idem i
        rw [mul_smul_comm, A.idem_self]⟩ := by
    intro a ha
    have ha' : A.idem i * a.1 * A.idem i = a.1 := by
      rw [a.2]; exact congrArg Subtype.val ha
    obtain ⟨r, hr⟩ := A.diag_eq i a.1
    refine ⟨r, Subtype.ext (ha'.symm.trans hr), fun r' hr' ↦ ?_⟩
    apply sub_eq_zero.mp
    apply A.diag_inj i
    have hr'v : a.1 = r' • A.idem i := congrArg Subtype.val hr'
    rw [sub_smul, ← hr'v, ← ha', hr, sub_self]
  have hcoord_deg : ∀ (p : ℤ) (x : (directSumObj F).M),
      x ∈ (directSumObj F).grading p → MulOpposite.op (A.idem i) • x = x →
      (∀ s : Fin m, deg s ≠ p → asDS x s = 0) ∧ (directSumObj F).d x = 0 := by
    intro p x hx hidem
    have hxs : ∀ s : Fin m, ∃ r : R, asDS x s = ⟨r • A.idem i, by
        change A.idem i * (r • A.idem i) = r • A.idem i
        rw [mul_smul_comm, A.idem_self]⟩ := by
      intro s
      have hs : MulOpposite.op (A.idem i) • asDS x s = asDS x s := by
        have h1 := congrArg (fun u : (directSumObj F).M ↦ asDS u s) hidem
        change (MulOpposite.op (A.idem i) • asDS x) s = asDS x s at h1
        rwa [DirectSum.smul_apply] at h1
      obtain ⟨r, hr, _⟩ := hdiag (asDS x s) hs
      exact ⟨r, hr⟩
    refine ⟨fun s hne ↦ ?_, ?_⟩
    · obtain ⟨r, hr⟩ := hxs s
      have hmem : (asDS x s).1 ∈ A.toDGA.grading (p + (-deg s)) := hx s
      have h0mem : (asDS x s).1 ∈ A.toDGA.grading 0 := by
        rw [hr]; exact Submodule.smul_mem _ r (A.idem_deg0 i)
      have hp0 : (0 : ℤ) ≠ p + (-deg s) := by omega
      have hdec := DirectSum.decompose_of_mem_ne A.toDGA.grading h0mem hp0
      have hsame := DirectSum.decompose_of_mem_same A.toDGA.grading hmem
      apply Subtype.ext
      exact hsame.symm.trans hdec
    · change asDS ((directSumObj F).d x) = 0
      apply DirectSum.ext; intro s
      rw [DirectSum.zero_apply]
      change directSumD F (asDS x) s = 0
      rw [directSumD_apply]
      obtain ⟨r, hr⟩ := hxs s
      change ((-deg s).negOnePow : ℤ) • (⟨A.toDGA.d (asDS x s).1, _⟩ : (A.vertexProj i).M) = 0
      apply Subtype.ext
      change ((-deg s).negOnePow : ℤ) • A.toDGA.d (asDS x s).1 = 0
      rw [hr, map_smul, A.idem_d, smul_zero, smul_zero]
  have hcob_bot : A.vertexCoboundaries (directSumObj F) i n = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro z ⟨y, hy_deg, hy_idem, hy_d⟩
    apply Subtype.ext
    rw [← hy_d, (hcoord_deg (n - 1) y hy_deg hy_idem).2]
    rfl
  have hzs_idem : ∀ (z : A.vertexCocycles (directSumObj F) i n) (s : {s : Fin m // deg s = n}),
      MulOpposite.op (A.idem i) • asDS z.1 s.1 = asDS z.1 s.1 := fun z s ↦ by
    have h1 := congrArg (fun u : (directSumObj F).M ↦ asDS u s.1) z.2.2.1
    change (MulOpposite.op (A.idem i) • asDS z.1) s.1 = asDS z.1 s.1 at h1
    rwa [DirectSum.smul_apply] at h1
  let toCoord : A.vertexCocycles (directSumObj F) i n →ₗ[R] ({s : Fin m // deg s = n} → R) :=
    { toFun := fun z s ↦ (hdiag (asDS z.1 s.1) (hzs_idem z s)).choose
      map_add' := fun z₁ z₂ ↦ funext fun s ↦ by
        have h1 := (hdiag (asDS z₁.1 s.1) (hzs_idem z₁ s)).choose_spec.1
        have h2 := (hdiag (asDS z₂.1 s.1) (hzs_idem z₂ s)).choose_spec.1
        have h12 := (hdiag (asDS (z₁ + z₂).1 s.1) (hzs_idem (z₁ + z₂) s)).choose_spec.1
        have h1v : (asDS z₁.1 s.1).1 = _ • A.idem i := congrArg Subtype.val h1
        have h2v : (asDS z₂.1 s.1).1 = _ • A.idem i := congrArg Subtype.val h2
        have h12v : (asDS (z₁ + z₂).1 s.1).1 = _ • A.idem i := congrArg Subtype.val h12
        apply sub_eq_zero.mp; apply A.diag_inj i
        rw [sub_smul]
        change (hdiag (asDS (z₁ + z₂).1 s.1) (hzs_idem (z₁ + z₂) s)).choose • A.idem i -
          ((hdiag (asDS z₁.1 s.1) (hzs_idem z₁ s)).choose +
            (hdiag (asDS z₂.1 s.1) (hzs_idem z₂ s)).choose) • A.idem i = 0
        rw [add_smul, ← h12v, ← h1v, ← h2v]
        change (asDS z₁.1 s.1 + asDS z₂.1 s.1).1 - ((asDS z₁.1 s.1).1 + (asDS z₂.1 s.1).1) = 0
        exact sub_self _
      map_smul' := fun r z ↦ funext fun s ↦ by
        have h1 := (hdiag (asDS z.1 s.1) (hzs_idem z s)).choose_spec.1
        have hr := (hdiag (asDS (r • z).1 s.1) (hzs_idem (r • z) s)).choose_spec.1
        have h1v : (asDS z.1 s.1).1 = _ • A.idem i := congrArg Subtype.val h1
        have hrv : (asDS (r • z).1 s.1).1 = _ • A.idem i := congrArg Subtype.val hr
        apply sub_eq_zero.mp; apply A.diag_inj i
        rw [sub_smul]
        change (hdiag (asDS (r • z).1 s.1) (hzs_idem (r • z) s)).choose • A.idem i -
          (r * (hdiag (asDS z.1 s.1) (hzs_idem z s)).choose) • A.idem i = 0
        rw [mul_smul, ← hrv, ← h1v]
        change (r • asDS z.1 s.1).1 - r • (asDS z.1 s.1).1 = 0
        exact sub_self _ }
  let fwd : A.vertexCohom (directSumObj F) i n →ₗ[R] ({s : Fin m // deg s = n} → R) :=
    Submodule.liftQ _ toCoord (by rw [hcob_bot]; exact bot_le)
  let bwd : ({s : Fin m // deg s = n} → R) →ₗ[R] A.vertexCohom (directSumObj F) i n :=
    { toFun := fun c ↦
        let x : (directSumObj F).M :=
          ∑ s : {s : Fin m // deg s = n},
            DirectSum.of (fun t : Fin m ↦ (F t).M) s.1
              ⟨c s • A.idem i, by
                change A.idem i * (c s • A.idem i) = c s • A.idem i
                rw [mul_smul_comm, A.idem_self]⟩
        have hx_deg : x ∈ (directSumObj F).grading n := fun t ↦ by
          change (∑ s : {s : Fin m // deg s = n},
            DirectSum.of (fun l : Fin m ↦ (F l).M) s.1
              ⟨c s • A.idem i, by
                change A.idem i * (c s • A.idem i) = c s • A.idem i
                rw [mul_smul_comm, A.idem_self]⟩) t ∈ (F t).grading n
          rw [DirectSum.sum_apply]
          refine Submodule.sum_mem _ fun s _ ↦ ?_
          by_cases hst : s.1 = t
          · subst hst
            have hof : (DirectSum.of (fun l : Fin m ↦ (F l).M) s.1
                ⟨c s • A.idem i, by
                  change A.idem i * (c s • A.idem i) = c s • A.idem i
                  rw [mul_smul_comm, A.idem_self]⟩) s.1 =
                ⟨c s • A.idem i, by
                  change A.idem i * (c s • A.idem i) = c s • A.idem i
                  rw [mul_smul_comm, A.idem_self]⟩ := DirectSum.of_eq_same _ _
            rw [hof]
            change c s • A.idem i ∈ A.toDGA.grading (n + (-deg s.1))
            rw [s.2, add_neg_cancel]
            exact Submodule.smul_mem _ _ (A.idem_deg0 i)
          · have hof : (DirectSum.of (fun l : Fin m ↦ (F l).M) s.1
                ⟨c s • A.idem i, by
                  change A.idem i * (c s • A.idem i) = c s • A.idem i
                  rw [mul_smul_comm, A.idem_self]⟩) t = 0 :=
              DirectSum.of_eq_of_ne _ _ _ (Ne.symm hst)
            rw [hof]; exact Submodule.zero_mem _
        have hx_idem : MulOpposite.op (A.idem i) • x = x := by
          change MulOpposite.op (A.idem i) • asDS x = asDS x
          apply DirectSum.ext; intro t
          change (MulOpposite.op (A.idem i) • (∑ s : {s : Fin m // deg s = n},
            DirectSum.of (fun l : Fin m ↦ (F l).M) s.1 _)) t =
            (∑ s : {s : Fin m // deg s = n}, DirectSum.of (fun l : Fin m ↦ (F l).M) s.1 _) t
          rw [DirectSum.smul_apply, DirectSum.sum_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hst : s.1 = t
          · subst hst
            have hof : (DirectSum.of (fun l : Fin m ↦ (F l).M) s.1
                ⟨c s • A.idem i, by
                  change A.idem i * (c s • A.idem i) = c s • A.idem i
                  rw [mul_smul_comm, A.idem_self]⟩) s.1 =
                ⟨c s • A.idem i, by
                  change A.idem i * (c s • A.idem i) = c s • A.idem i
                  rw [mul_smul_comm, A.idem_self]⟩ := DirectSum.of_eq_same _ _
            rw [hof]
            apply Subtype.ext
            change (c s • A.idem i) * A.idem i = c s • A.idem i
            rw [smul_mul_assoc, A.idem_self]
          · have hof : (DirectSum.of (fun l : Fin m ↦ (F l).M) s.1
                ⟨c s • A.idem i, by
                  change A.idem i * (c s • A.idem i) = c s • A.idem i
                  rw [mul_smul_comm, A.idem_self]⟩) t = 0 :=
              DirectSum.of_eq_of_ne _ _ _ (Ne.symm hst)
            rw [hof, smul_zero]
        Submodule.Quotient.mk ⟨x, hx_deg, hx_idem, (hcoord_deg n x hx_deg hx_idem).2⟩
      map_add' := fun c₁ c₂ ↦ by
        dsimp only
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
        change (∑ s : {s : Fin m // deg s = n}, _) =
          (∑ s : {s : Fin m // deg s = n}, _) + (∑ s : {s : Fin m // deg s = n}, _)
        apply DirectSum.ext; intro t
        rw [DirectSum.add_apply, DirectSum.sum_apply, DirectSum.sum_apply, DirectSum.sum_apply,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hst : s.1 = t
        · subst hst
          have h1 : (DirectSum.of (fun t : Fin m ↦ (F t).M) s.1
              ⟨(c₁ + c₂) s • A.idem i, by
                change A.idem i * ((c₁ + c₂) s • A.idem i) = (c₁ + c₂) s • A.idem i
                rw [mul_smul_comm, A.idem_self]⟩) s.1 =
              ⟨(c₁ + c₂) s • A.idem i, _⟩ := DirectSum.of_eq_same _ _
          have h2 : (DirectSum.of (fun t : Fin m ↦ (F t).M) s.1
              ⟨c₁ s • A.idem i, by
                change A.idem i * (c₁ s • A.idem i) = c₁ s • A.idem i
                rw [mul_smul_comm, A.idem_self]⟩) s.1 =
              ⟨c₁ s • A.idem i, _⟩ := DirectSum.of_eq_same _ _
          have h3 : (DirectSum.of (fun t : Fin m ↦ (F t).M) s.1
              ⟨c₂ s • A.idem i, by
                change A.idem i * (c₂ s • A.idem i) = c₂ s • A.idem i
                rw [mul_smul_comm, A.idem_self]⟩) s.1 =
              ⟨c₂ s • A.idem i, _⟩ := DirectSum.of_eq_same _ _
          rw [h1, h2, h3]
          apply Subtype.ext
          change (c₁ s + c₂ s) • A.idem i = c₁ s • A.idem i + c₂ s • A.idem i
          rw [add_smul]
        · have h1 : (DirectSum.of (fun t : Fin m ↦ (F t).M) s.1
              ⟨(c₁ + c₂) s • A.idem i, by
                change A.idem i * ((c₁ + c₂) s • A.idem i) = (c₁ + c₂) s • A.idem i
                rw [mul_smul_comm, A.idem_self]⟩) t = 0 :=
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hst)
          have h2 : (DirectSum.of (fun t : Fin m ↦ (F t).M) s.1
              ⟨c₁ s • A.idem i, by
                change A.idem i * (c₁ s • A.idem i) = c₁ s • A.idem i
                rw [mul_smul_comm, A.idem_self]⟩) t = 0 :=
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hst)
          have h3 : (DirectSum.of (fun t : Fin m ↦ (F t).M) s.1
              ⟨c₂ s • A.idem i, by
                change A.idem i * (c₂ s • A.idem i) = c₂ s • A.idem i
                rw [mul_smul_comm, A.idem_self]⟩) t = 0 :=
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hst)
          rw [h1, h2, h3, add_zero]
      map_smul' := fun r c ↦ by
        dsimp only
        rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
        change (∑ s : {s : Fin m // deg s = n}, _) = r • (∑ s : {s : Fin m // deg s = n}, _)
        apply DirectSum.ext; intro t
        rw [DirectSum.smul_apply, DirectSum.sum_apply, DirectSum.sum_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hst : s.1 = t
        · subst hst
          have h1 : (DirectSum.of (fun t : Fin m ↦ (F t).M) s.1
              ⟨(r • c) s • A.idem i, by
                change A.idem i * ((r • c) s • A.idem i) = (r • c) s • A.idem i
                rw [mul_smul_comm, A.idem_self]⟩) s.1 =
              ⟨(r • c) s • A.idem i, _⟩ := DirectSum.of_eq_same _ _
          have h2 : (DirectSum.of (fun t : Fin m ↦ (F t).M) s.1
              ⟨c s • A.idem i, by
                change A.idem i * (c s • A.idem i) = c s • A.idem i
                rw [mul_smul_comm, A.idem_self]⟩) s.1 =
              ⟨c s • A.idem i, _⟩ := DirectSum.of_eq_same _ _
          rw [h1, h2]
          apply Subtype.ext
          change (r * c s) • A.idem i = r • (c s • A.idem i)
          rw [mul_smul]
        · have h1 : (DirectSum.of (fun t : Fin m ↦ (F t).M) s.1
              ⟨(r • c) s • A.idem i, by
                change A.idem i * ((r • c) s • A.idem i) = (r • c) s • A.idem i
                rw [mul_smul_comm, A.idem_self]⟩) t = 0 :=
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hst)
          have h2 : (DirectSum.of (fun t : Fin m ↦ (F t).M) s.1
              ⟨c s • A.idem i, by
                change A.idem i * (c s • A.idem i) = c s • A.idem i
                rw [mul_smul_comm, A.idem_self]⟩) t = 0 :=
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hst)
          rw [h1, h2, smul_zero] }
  refine LinearEquiv.ofLinear fwd bwd ?_ ?_
  · apply LinearMap.ext; intro c; funext s
    have hlhs : ((∑ t : {t : Fin m // deg t = n},
        DirectSum.of (fun l : Fin m ↦ (F l).M) t.1
          ⟨c t • A.idem i, by
            change A.idem i * (c t • A.idem i) = c t • A.idem i
            rw [mul_smul_comm, A.idem_self]⟩) s.1) =
        ⟨c s • A.idem i, by
          change A.idem i * (c s • A.idem i) = c s • A.idem i
          rw [mul_smul_comm, A.idem_self]⟩ := by
      rw [DirectSum.sum_apply, Finset.sum_eq_single s]
      · exact DirectSum.of_eq_same _ _
      · intro t _ hts; exact DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hts (Subtype.ext h.symm))
      · intro hnot; exact absurd (Finset.mem_univ s) hnot
    have hidem : MulOpposite.op (A.idem i) • ((∑ t : {t : Fin m // deg t = n},
        DirectSum.of (fun l : Fin m ↦ (F l).M) t.1
          ⟨c t • A.idem i, by
            change A.idem i * (c t • A.idem i) = c t • A.idem i
            rw [mul_smul_comm, A.idem_self]⟩) s.1) =
        ((∑ t : {t : Fin m // deg t = n},
        DirectSum.of (fun l : Fin m ↦ (F l).M) t.1
          ⟨c t • A.idem i, by
            change A.idem i * (c t • A.idem i) = c t • A.idem i
            rw [mul_smul_comm, A.idem_self]⟩) s.1) := by
      rw [hlhs]; apply Subtype.ext
      change (c s • A.idem i) * A.idem i = c s • A.idem i
      rw [smul_mul_assoc, A.idem_self]
    have hval := (hdiag _ hidem).choose_spec.1
    have hval' := hlhs.symm.trans hval
    have hvalv : (hdiag _ hidem).choose • A.idem i = c s • A.idem i :=
      congrArg Subtype.val hval'.symm
    apply sub_eq_zero.mp; apply A.diag_inj i
    rw [sub_smul]
    change (hdiag _ hidem).choose • A.idem i - c s • A.idem i = 0
    rw [hvalv, sub_self]
  · apply LinearMap.ext; intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
    congr 1; apply Subtype.ext
    change (∑ s : {s : Fin m // deg s = n},
      DirectSum.of (fun t : Fin m ↦ (F t).M) s.1 _) = asDS z.1
    apply DirectSum.ext; intro t
    rw [DirectSum.sum_apply]
    by_cases ht : deg t = n
    · rw [Finset.sum_eq_single ⟨t, ht⟩]
      · have hof : (DirectSum.of (fun l : Fin m ↦ (F l).M) t
            ⟨toCoord z ⟨t, ht⟩ • A.idem i, by
              change A.idem i * (toCoord z ⟨t, ht⟩ • A.idem i) = toCoord z ⟨t, ht⟩ • A.idem i
              rw [mul_smul_comm, A.idem_self]⟩) t =
            ⟨toCoord z ⟨t, ht⟩ • A.idem i, by
              change A.idem i * (toCoord z ⟨t, ht⟩ • A.idem i) = toCoord z ⟨t, ht⟩ • A.idem i
              rw [mul_smul_comm, A.idem_self]⟩ := DirectSum.of_eq_same _ _
        change (DirectSum.of (fun l : Fin m ↦ (F l).M) t
          ⟨toCoord z ⟨t, ht⟩ • A.idem i, _⟩) t = asDS z.1 t
        rw [hof]
        exact ((hdiag (asDS z.1 t) (hzs_idem z ⟨t, ht⟩)).choose_spec.1).symm
      · intro s _ hst
        have hne : t ≠ s.1 := fun h ↦ hst (Subtype.ext h.symm)
        exact DirectSum.of_eq_of_ne _ _ _ hne
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · exact ((hcoord_deg n z.1 z.2.1 z.2.2.1).1 t ht).symm
      · intro s _
        have hne : t ≠ s.1 := fun h ↦ ht (h.symm ▸ s.2)
        exact DirectSum.of_eq_of_ne _ _ _ hne

lemma directSumVertexProjHom_cohom_comp_symm {Y : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (i : Fin A.numVertices) {m : ℕ} (deg : Fin m → ℤ)
    (z : ∀ s : Fin m, A.vertexCocycles Y i (deg s)) (n : ℤ)
    (c : {s : Fin m // deg s = n} → R) :
    A.vertexCohomMap (A.directSumVertexProjHom i deg z) i n
      ((A.directSumVertexProjCohomEquiv i deg n).symm c) =
    ∑ s : {s : Fin m // deg s = n},
      c s • (Submodule.Quotient.mk (⟨(z s.1).1,
        Eq.mp (congrArg (fun d ↦ (z s.1).1 ∈ Y.grading d) s.2) (z s.1).2.1,
        (z s.1).2.2.1, (z s.1).2.2.2⟩ : A.vertexCocycles Y i n) : A.vertexCohom Y i n) := by
  letI := Y.rmodule
  have hsum_mk : (∑ s : {s : Fin m // deg s = n},
        c s • (Submodule.Quotient.mk (⟨(z s.1).1,
          Eq.mp (congrArg (fun d ↦ (z s.1).1 ∈ Y.grading d) s.2) (z s.1).2.1,
          (z s.1).2.2.1, (z s.1).2.2.2⟩ : A.vertexCocycles Y i n) : A.vertexCohom Y i n)) =
      (Submodule.Quotient.mk (∑ s : {s : Fin m // deg s = n},
        c s • (⟨(z s.1).1,
          Eq.mp (congrArg (fun d ↦ (z s.1).1 ∈ Y.grading d) s.2) (z s.1).2.1,
          (z s.1).2.2.1, (z s.1).2.2.2⟩ : A.vertexCocycles Y i n)) : A.vertexCohom Y i n) := by
    change _ = (Submodule.mkQ (A.vertexCoboundaries Y i n))
      (∑ s : {s : Fin m // deg s = n},
        c s • (⟨(z s.1).1,
          Eq.mp (congrArg (fun d ↦ (z s.1).1 ∈ Y.grading d) s.2) (z s.1).2.1,
          (z s.1).2.2.1, (z s.1).2.2.2⟩ : A.vertexCocycles Y i n))
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact (map_smul (Submodule.mkQ (A.vertexCoboundaries Y i n)) (c s) _).symm
  rw [hsum_mk]
  unfold directSumVertexProjCohomEquiv vertexCohomMap
  dsimp only [LinearEquiv.ofLinear_symm_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.liftQ_apply]
  rw [Submodule.mapQ_apply]
  congr 1; apply Subtype.ext
  change (A.directSumVertexProjHom i deg z).toFun
      (∑ s : {s : Fin m // deg s = n},
        DirectSum.of (fun t : Fin m ↦ (shift (A.vertexProj i) (-(deg t))).M) s.1
          ⟨c s • A.idem i, by
            change A.idem i * (c s • A.idem i) = c s • A.idem i
            rw [mul_smul_comm, A.idem_self]⟩) =
    (∑ s : {s : Fin m // deg s = n},
      c s • (⟨(z s.1).1,
        Eq.mp (congrArg (fun d ↦ (z s.1).1 ∈ Y.grading d) s.2) (z s.1).2.1,
        (z s.1).2.2.1, (z s.1).2.2.2⟩ : A.vertexCocycles Y i n)).1
  rw [map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hof : (A.directSumVertexProjHom i deg z).toFun
      ((DirectSum.of (fun t : Fin m ↦ (shift (A.vertexProj i) (-(deg t))).M) s.1)
        ⟨c s • A.idem i, by
          change A.idem i * (c s • A.idem i) = c s • A.idem i
          rw [mul_smul_comm, A.idem_self]⟩) =
      MulOpposite.op (c s • A.idem i) • (z s.1).1 :=
    directSumDescLinear_of (fun t : Fin m ↦ shift (A.vertexProj i) (-(deg t)))
      (fun t ↦ A.vertexProjHom i (deg t) (z t).1 (z t).2.1 (z t).2.2.2) s.1 _
  rw [hof]
  change MulOpposite.op (c s • A.idem i) • (z s.1).1 = c s • (z s.1).1
  rw [MulOpposite.op_smul, smul_assoc, (z s.1).2.2.1]

end VertexCohomology

/-! ## Section 4: 2-Step PID Vertex-Clearing Resolution -/

section PIDVertexClearing

variable {R : Type 0} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable (A : FiniteDirectedDGA R)

/-- Helper: given a finite vertex-projective cell module `F`, a morphism `φ : F ⟶ Y`, and a
finite vertex-projective cell module `K_Z` isomorphic in `D(A)` to `coneModule φ`, lift the
connecting map to produce `K` (`HasFiniteVertexCell A K`) isomorphic in `D(A)` to `Y`! -/
private lemma exists_finiteVertexCell_pullback_cone
    {F Y K_Z : DifferentialGradedModule.{0, 0, 0} A.toDGA} (φ : F ⟶ Y)
    (hF : A.HasFiniteVertexCell F) (hKZ : A.HasFiniteVertexCell K_Z)
    (eZ : (toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).obj K_Z ≅
      (toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).obj (coneModule φ)) :
    ∃ K : DifferentialGradedModule.{0, 0, 0} A.toDGA, A.HasFiniteVertexCell K ∧
      Nonempty ((toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).obj K ≅
        (toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).obj Y) := by
  let Q := (quasiIsomorphisms' A.toDGA).Q
  let QD := toHomotopyCategory A.toDGA ⋙ Q
  -- Target connecting morphism `Q(cone φ) → Q(F[1])` from `mappingConeTriangle φ`
  let Tφ := Q.mapTriangle.obj (mappingConeTriangle φ)
  have hTφ : Tφ ∈ distTriang (derivedCategory' A.toDGA) :=
    Q.map_distinguished _ (mappingConeTriangle_mem_distTriang φ)
  -- Rotate `Tφ` twice: `cone φ → F[1] → Y[1] → (cone φ)[1]`
  let Tφ2 := Tφ.rotate.rotate
  have hTφ2 : Tφ2 ∈ distTriang (derivedCategory' A.toDGA) :=
    rot_of_distTriang _ (rot_of_distTriang Tφ hTφ)
  -- Lift `eZ.hom ≫ Tφ.mor₃ : QD K_Z ⟶ (QD F)⟦1⟧ ≅ QD (shift F 1)` to an actual DG map `g : K_Z ⟶ shift F 1`
  let eF1 : (QD.obj F)⟦(1 : ℤ)⟧ ≅ QD.obj (DifferentialGradedModule.shift F 1) :=
    ((Q.commShiftIso (1 : ℤ)).symm.app ((toHomotopyCategory A.toDGA).obj F)) ≪≫
    Q.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A.toDGA) ℤ F 1))
  let targetMor : QD.obj K_Z ⟶ QD.obj (DifferentialGradedModule.shift F 1) :=
    eZ.hom ≫ Tφ.mor₃ ≫ eF1.hom
  obtain ⟨gK, hgK⟩ := (HasFiniteVertexCell.bijective_q_map A hKZ (DifferentialGradedModule.shift F 1)).2 targetMor
  obtain ⟨g, rfl⟩ := Quot.exists_rep gK
  -- Take `K := shift (coneModule g) (-1)`
  let K := DifferentialGradedModule.shift (coneModule g) (-1)
  have hK : A.HasFiniteVertexCell K := (hKZ.cone g (hF.shift 1)).shift (-1)
  let Tg := Q.mapTriangle.obj (mappingConeTriangle g)
  have hTg : Tg ∈ distTriang (derivedCategory' A.toDGA) :=
    Q.map_distinguished _ (mappingConeTriangle_mem_distTriang g)
  have hcomm : Tg.mor₁ ≫ eF1.inv = eZ.hom ≫ Tφ2.mor₁ := by
    have hg' : Q.map ((toHomotopyCategory A.toDGA).map g) = targetMor := hgK
    change Q.map ((toHomotopyCategory A.toDGA).map g) ≫ eF1.inv = eZ.hom ≫ Tφ.mor₃
    rw [hg']
    dsimp only [targetMor]
    rw [Category.assoc]
    congr 1
    exact (Category.assoc _ _ _).trans (by erw [eF1.hom_inv_id, Category.comp_id])
  let eTri : Tg ≅ Tφ2 := isoTriangleOfIso₁₂ Tg Tφ2 hTg hTφ2 eZ eF1.symm hcomm
  -- `eTri` gives `QD (coneModule g) ≅ (QD Y)⟦1⟧`, hence `QD K ≅ QD Y`!
  let eCone : QD.obj (coneModule g) ≅ (QD.obj Y)⟦(1 : ℤ)⟧ := Triangle.π₃.mapIso eTri
  let eK_shift : QD.obj K ≅ (QD.obj (coneModule g))⟦(-1 : ℤ)⟧ :=
    Q.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A.toDGA) ℤ (coneModule g) (-1)).symm) ≪≫
    (Q.commShiftIso (-1 : ℤ)).app ((toHomotopyCategory A.toDGA).obj (coneModule g))
  let eY : QD.obj K ≅ QD.obj Y :=
    eK_shift ≪≫
    (shiftFunctor (derivedCategory' A.toDGA) (-1 : ℤ)).mapIso eCone ≪≫
    (shiftFunctorAdd' (derivedCategory' A.toDGA) (1 : ℤ) (-1 : ℤ) 0 (by omega)).symm.app (QD.obj Y) ≪≫
    (shiftFunctorZero (derivedCategory' A.toDGA) ℤ).app (QD.obj Y)
  exact ⟨K, hK, ⟨eY⟩⟩

/-- Helper: given a finite generating family at each degree `p ∈ [lo, hi]` for `H^p(Y e_i)`,
build a finite direct sum `F₁` of shifted `vertexProj A i` and a morphism `φ₁ : F₁ ⟶ Y`
which is surjective on `vertexCohom` at vertex `i` in every degree `p : ℤ`! -/
private lemma exists_finiteVertexCell_surj_at_vertex
    (Y : DifferentialGradedModule.{0, 0, 0} A.toDGA) (hY : A.HasBoundedFGCohomology Y)
    (i : Fin A.numVertices) :
    ∃ (m : ℕ) (deg : Fin m → ℤ) (z : ∀ s : Fin m, A.vertexCocycles Y i (deg s)),
      ∀ p : ℤ, Function.Surjective
        (A.vertexCohomMap (A.directSumVertexProjHom i deg z) i p) := by
  obtain ⟨lo, hi, hbd⟩ := hY.bounded
  let S : Finset ℤ := Finset.Icc lo hi
  -- For each `p ∈ S`, pick a finite generating set `Fin (cnt p) → vertexCohom A Y i p`
  have hgen : ∀ p : S, ∃ (cnt : ℕ) (g : Fin cnt → A.vertexCocycles Y i p.1),
      Submodule.span R (Set.range (fun k ↦ (Submodule.Quotient.mk (g k) : A.vertexCohom Y i p.1))) = ⊤ := by
    intro p
    haveI := hY.finite i p.1
    obtain ⟨cnt, t, ht⟩ := Module.Finite.exists_fin (R := R) (M := A.vertexCohom Y i p.1)
    have hsurj : ∀ k : Fin cnt, ∃ z : A.vertexCocycles Y i p.1, Submodule.Quotient.mk z = t k :=
      fun k ↦ Submodule.Quotient.mk_surjective _ (t k)
    choose g hg using hsurj
    exact ⟨cnt, g, by simpa [hg] using ht⟩
  choose cnt g hg using hgen
  -- Flatten `Σ p : S, Fin (cnt p)` to `Fin m`
  let eqIdx : (p : S) × Fin (cnt p) ≃ Fin (Fintype.card ((p : S) × Fin (cnt p))) :=
    Fintype.equivFin _
  let m := Fintype.card ((p : S) × Fin (cnt p))
  let deg : Fin m → ℤ := fun s ↦ (eqIdx.symm s).1.1
  let z : ∀ s : Fin m, A.vertexCocycles Y i (deg s) := fun s ↦ g (eqIdx.symm s).1 (eqIdx.symm s).2
  refine ⟨m, deg, z, fun p c ↦ ?_⟩
  by_cases hp : p ∈ S
  · let pS : S := ⟨p, hp⟩
    have hc : c ∈ Submodule.span R
        (Set.range (fun k : Fin (cnt pS) ↦ (Submodule.Quotient.mk (g pS k) : A.vertexCohom Y i p))) := by
      rw [hg pS]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hc
    obtain ⟨coeff, hcoeff⟩ := hc
    -- Build `cFun : {s : Fin m // deg s = p} → R` placing `coeff k` at `eqIdx ⟨pS, k⟩`
    classical
    let cFun : {s : Fin m // deg s = p} → R := fun s ↦
      if h : (eqIdx.symm s.1).1 = pS then coeff (h ▸ (eqIdx.symm s.1).2) else 0
    refine ⟨(A.directSumVertexProjCohomEquiv i deg p).symm cFun, ?_⟩
    rw [A.directSumVertexProjHom_cohom_comp_symm]
    -- Reindex the sum over `{s : Fin m // deg s = p}` by `k : Fin (cnt pS)`
    let eK : Fin (cnt pS) ≃ {s : Fin m // deg s = p} :=
      { toFun := fun k ↦ ⟨eqIdx ⟨pS, k⟩, by dsimp only [deg]; rw [eqIdx.symm_apply_apply]⟩
        invFun := fun s ↦
          have h1 : (eqIdx.symm s.1).1 = pS := Subtype.ext s.2
          h1 ▸ (eqIdx.symm s.1).2
        left_inv := fun k ↦ by
          have hsymm : eqIdx.symm (eqIdx ⟨pS, k⟩) = ⟨pS, k⟩ := eqIdx.symm_apply_apply ⟨pS, k⟩
          have hcast : ∀ (q : (p : S) × Fin (cnt p)) (hq : q = ⟨pS, k⟩) (h1 : q.1 = pS),
              h1 ▸ q.2 = k := by intro q hq; subst hq; intro _; rfl
          exact hcast _ hsymm _
        right_inv := fun s ↦ by
          apply Subtype.ext
          have h1 : (eqIdx.symm s.1).1 = pS := Subtype.ext s.2
          have hstep : ∀ (p' : S) (k' : Fin (cnt p')) (h1 : p' = pS),
              (⟨pS, h1 ▸ k'⟩ : (p : S) × Fin (cnt p)) = ⟨p', k'⟩ := by
            rintro _ k' rfl; rfl
          change eqIdx ⟨pS, h1 ▸ (eqIdx.symm s.1).2⟩ = s.1
          rw [hstep (eqIdx.symm s.1).1 (eqIdx.symm s.1).2 h1, eqIdx.apply_symm_apply] }
    rw [← Equiv.sum_comp eK]
    rw [← hcoeff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcf : cFun (eK k) = coeff k := by
      dsimp only [cFun, eK, Equiv.coe_fn_mk]
      have hsymm : eqIdx.symm (eqIdx ⟨pS, k⟩) = ⟨pS, k⟩ := eqIdx.symm_apply_apply ⟨pS, k⟩
      have h1 : (eqIdx.symm (eqIdx ⟨pS, k⟩)).1 = pS := by rw [hsymm]
      rw [dif_pos h1]
      have hcast : ∀ (q : (p : S) × Fin (cnt p)) (hq : q = ⟨pS, k⟩) (h2 : q.1 = pS),
          coeff (h2 ▸ q.2) = coeff k := by intro q hq; subst hq; intro _; rfl
      exact hcast _ hsymm h1
    rw [hcf]
    congr 1; congr 1; apply Subtype.ext
    dsimp only [z, eK, Equiv.coe_fn_mk]
    have hsymm : eqIdx.symm (eqIdx ⟨pS, k⟩) = ⟨pS, k⟩ := eqIdx.symm_apply_apply ⟨pS, k⟩
    have hcast : ∀ (q : (p : S) × Fin (cnt p)) (hq : q = ⟨pS, k⟩), (g q.1 q.2).1 = (g pS k).1 := by
      intro q hq; subst hq; rfl
    exact hcast _ hsymm
  · -- Outside `[lo, hi]`, `vertexCohom A Y i p` is subsingleton!
    have hltgt : p < lo ∨ hi < p := by
      simp only [S, Finset.mem_Icc, not_and_or, not_le] at hp
      exact hp
    have hsub := hbd i p hltgt
    exact ⟨0, @Subsingleton.elim _ hsub _ c⟩

/-- Helper: if `Y₁` has `HasBoundedFGCohomology` and `vertexCohom A Y₁ i p` is FREE over `R`
for every `p : ℤ`, build a finite direct sum `F₂` of shifted `vertexProj A i` and `φ₂ : F₂ ⟶ Y₁`
inducing a BIJECTION on `vertexCohom` at vertex `i` in every degree `p : ℤ`! -/
private lemma exists_finiteVertexCell_bij_at_vertex
    (Y₁ : DifferentialGradedModule.{0, 0, 0} A.toDGA) (hY₁ : A.HasBoundedFGCohomology Y₁)
    (i : Fin A.numVertices)
    (hfree : ∀ p : ℤ, Module.Free R (A.vertexCohom Y₁ i p)) :
    ∃ (m : ℕ) (deg : Fin m → ℤ) (z : ∀ s : Fin m, A.vertexCocycles Y₁ i (deg s)),
      ∀ p : ℤ, Function.Bijective
        (A.vertexCohomMap (A.directSumVertexProjHom i deg z) i p) := by
  obtain ⟨lo, hi, hbd⟩ := hY₁.bounded
  let S : Finset ℤ := Finset.Icc lo hi
  have hbas : ∀ p : S, ∃ (cnt : ℕ) (b : Module.Basis (Fin cnt) R (A.vertexCohom Y₁ i p.1))
      (g : Fin cnt → A.vertexCocycles Y₁ i p.1),
      ∀ k, Submodule.Quotient.mk (g k) = b k := by
    intro p
    haveI := hY₁.finite i p.1
    haveI := hfree p.1
    let b0 := Module.Free.chooseBasis R (A.vertexCohom Y₁ i p.1)
    let cnt := Fintype.card (Module.Free.ChooseBasisIndex R (A.vertexCohom Y₁ i p.1))
    let b : Module.Basis (Fin cnt) R (A.vertexCohom Y₁ i p.1) :=
      b0.reindex (Fintype.equivFin _)
    have hsurj : ∀ k : Fin cnt, ∃ z : A.vertexCocycles Y₁ i p.1, Submodule.Quotient.mk z = b k :=
      fun k ↦ Submodule.Quotient.mk_surjective _ (b k)
    choose g hg using hsurj
    exact ⟨cnt, b, g, hg⟩
  choose cnt b g hg using hbas
  let eqIdx : (p : S) × Fin (cnt p) ≃ Fin (Fintype.card ((p : S) × Fin (cnt p))) :=
    Fintype.equivFin _
  let m := Fintype.card ((p : S) × Fin (cnt p))
  let deg : Fin m → ℤ := fun s ↦ (eqIdx.symm s).1.1
  let z : ∀ s : Fin m, A.vertexCocycles Y₁ i (deg s) := fun s ↦ g (eqIdx.symm s).1 (eqIdx.symm s).2
  refine ⟨m, deg, z, fun p ↦ ?_⟩
  -- Check bijectivity by composing with `(directSumVertexProjCohomEquiv i deg p).symm`!
  suffices hbij : Function.Bijective
      (fun c : {s : Fin m // deg s = p} → R ↦
        A.vertexCohomMap (A.directSumVertexProjHom i deg z) i p
          ((A.directSumVertexProjCohomEquiv i deg p).symm c)) by
    have hcomp : A.vertexCohomMap (A.directSumVertexProjHom i deg z) i p =
        (fun c ↦ A.vertexCohomMap (A.directSumVertexProjHom i deg z) i p
          ((A.directSumVertexProjCohomEquiv i deg p).symm c)) ∘
        (A.directSumVertexProjCohomEquiv i deg p) := by
      ext x; simp
    rw [hcomp]
    exact hbij.comp (A.directSumVertexProjCohomEquiv i deg p).bijective
  by_cases hp : p ∈ S
  · let pS : S := ⟨p, hp⟩
    let eK : Fin (cnt pS) ≃ {s : Fin m // deg s = p} :=
      { toFun := fun k ↦ ⟨eqIdx ⟨pS, k⟩, by dsimp only [deg]; rw [eqIdx.symm_apply_apply]⟩
        invFun := fun s ↦
          have h1 : (eqIdx.symm s.1).1 = pS := Subtype.ext s.2
          h1 ▸ (eqIdx.symm s.1).2
        left_inv := fun k ↦ by
          have hsymm : eqIdx.symm (eqIdx ⟨pS, k⟩) = ⟨pS, k⟩ := eqIdx.symm_apply_apply ⟨pS, k⟩
          have hcast : ∀ (q : (p : S) × Fin (cnt p)) (hq : q = ⟨pS, k⟩) (h1 : q.1 = pS),
              h1 ▸ q.2 = k := by intro q hq; subst hq; intro _; rfl
          exact hcast _ hsymm _
        right_inv := fun s ↦ by
          apply Subtype.ext
          have h1 : (eqIdx.symm s.1).1 = pS := Subtype.ext s.2
          have hstep : ∀ (p' : S) (k' : Fin (cnt p')) (h1 : p' = pS),
              (⟨pS, h1 ▸ k'⟩ : (p : S) × Fin (cnt p)) = ⟨p', k'⟩ := by
            rintro _ k' rfl; rfl
          change eqIdx ⟨pS, h1 ▸ (eqIdx.symm s.1).2⟩ = s.1
          rw [hstep (eqIdx.symm s.1).1 (eqIdx.symm s.1).2 h1, eqIdx.apply_symm_apply] }
    have hfun : (fun c : {s : Fin m // deg s = p} → R ↦
          A.vertexCohomMap (A.directSumVertexProjHom i deg z) i p
            ((A.directSumVertexProjCohomEquiv i deg p).symm c)) =
        (b pS).equivFun.symm ∘ (Equiv.arrowCongr eK.symm (Equiv.refl R)) := by
      funext c
      rw [A.directSumVertexProjHom_cohom_comp_symm, ← Equiv.sum_comp eK]
      simp only [Function.comp_apply, Module.Basis.equivFun_symm_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hg pS k]
      have hterm : Submodule.Quotient.mk (⟨(z (eK k).1).1,
          Eq.mp (congrArg (fun d ↦ (z (eK k).1).1 ∈ Y₁.grading d) (eK k).2) (z (eK k).1).2.1,
          (z (eK k).1).2.2.1, (z (eK k).1).2.2.2⟩ : A.vertexCocycles Y₁ i p) =
          (Submodule.Quotient.mk (g pS k) : A.vertexCohom Y₁ i p) := by
        congr 1; apply Subtype.ext
        dsimp only [z, eK, Equiv.coe_fn_mk]
        have hsymm : eqIdx.symm (eqIdx ⟨pS, k⟩) = ⟨pS, k⟩ := eqIdx.symm_apply_apply ⟨pS, k⟩
        have hcast : ∀ (q : (p : S) × Fin (cnt p)) (hq : q = ⟨pS, k⟩), (g q.1 q.2).1 = (g pS k).1 := by
          intro q hq; subst hq; rfl
        exact hcast _ hsymm
      rw [hterm]
      rfl
    rw [hfun]
    exact (b pS).equivFun.symm.bijective.comp (Equiv.arrowCongr eK.symm (Equiv.refl R)).bijective
  · -- Outside `S`, both sides are subsingletons!
    have hltgt : p < lo ∨ hi < p := by
      simp only [S, Finset.mem_Icc, not_and_or, not_le] at hp; exact hp
    have hsubY := hbd i p hltgt
    have hempty : IsEmpty {s : Fin m // deg s = p} :=
      ⟨fun ⟨s, hs⟩ ↦ hp (hs ▸ (eqIdx.symm s).1.2)⟩
    haveI : Subsingleton ({s : Fin m // deg s = p} → R) := inferInstance
    haveI : Subsingleton (A.vertexCohom Y₁ i p) := hsubY
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- Inductive 2-step PID vertex-clearing: if `Y` has `HasBoundedFGCohomology A Y` and is
already cleared on vertices `0, ..., m - 1`, then `Y` is isomorphic in `D(A)` to a finite
vertex-projective cell module `K`. -/
private lemma exists_finiteVertexCell_iso_of_cleared :
    ∀ (k m : ℕ), m + k = A.numVertices →
      ∀ (Y : DifferentialGradedModule.{0, 0, 0} A.toDGA),
        A.HasBoundedFGCohomology Y →
        (∀ j : Fin A.numVertices, j.val < m → ∀ n : ℤ, Subsingleton (A.vertexCohom Y j n)) →
        ∃ K : DifferentialGradedModule.{0, 0, 0} A.toDGA, A.HasFiniteVertexCell K ∧
          Nonempty ((toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).obj K ≅
            (toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).obj Y) := by
  intro k
  induction k with
  | zero =>
    intro m hm Y _ hclear
    have hall : ∀ (j : Fin A.numVertices) (n : ℤ), Subsingleton (A.vertexCohom Y j n) :=
      fun j n ↦ hclear j (by omega) n
    have hacyc : ∀ (n : ℤ) (x : Y.M), x ∈ Y.grading n → Y.d x = 0 →
        ∃ y : Y.M, y ∈ Y.grading (n - 1) ∧ Y.d y = x :=
      A.isAcyclic_of_vertexCohom_subsingleton Y hall
    let z0 : A.zeroDGMod ⟶ Y :=
      { toFun := 0
        map_smul := fun _ _ ↦ (smul_zero _).symm
        map_grading := fun _ _ _ ↦ Submodule.zero_mem _
        map_d := by ext _; simp }
    have hqi : IsQuasiIsomorphism z0 := by
      intro n
      haveI : Subsingleton A.zeroDGMod.M := inferInstanceAs (Subsingleton (Fin 0 → R))
      refine ⟨fun m hm hdm ↦ ?_, fun _ _ _ _ ↦ ⟨0, trivial, Subsingleton.elim _ _⟩⟩
      obtain ⟨y, hy_deg, hy_d⟩ := hacyc n m hm hdm
      exact ⟨0, trivial, rfl, y, hy_deg, by simp [z0, hy_d]⟩
    have hqiso : IsIso ((toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).map z0) :=
      (isIso_q_map_toHomotopyCategory_map_iff A.toDGA z0).2 (quasiIso_of_isQuasiIsomorphism z0 hqi)
    exact ⟨A.zeroDGMod, A.hasFiniteVertexCell_zeroDGMod, ⟨@asIso _ _ _ _ _ hqiso⟩⟩
  | succ k ih =>
    intro m hm Y hY hclear
    let i : Fin A.numVertices := ⟨m, by omega⟩
    -- Step 1: Surjective kill at vertex `i`
    obtain ⟨m₁, deg₁, z₁, hsurj₁⟩ := A.exists_finiteVertexCell_surj_at_vertex Y hY i
    let F₁ := directSumObj (fun s : Fin m₁ ↦ shift (A.vertexProj i) (-(deg₁ s)))
    let φ₁ : F₁ ⟶ Y := A.directSumVertexProjHom i deg₁ z₁
    have hF₁ : A.HasFiniteVertexCell F₁ :=
      HasFiniteVertexCell.directSumFin fun s ↦ (HasFiniteVertexCell.vertexProj i).shift _
    let Y₁ := coneModule φ₁
    have hY₁ : A.HasBoundedFGCohomology Y₁ :=
      A.cone_hasBoundedFGCohomology φ₁ hF₁.hasBoundedFGCohomology hY
    -- On `Y₁`, `vertexCohom A Y₁ i p ≃ ker(φ₁*_{p+1})`, which is FREE over the PID `R`!
    have hY₁_free : ∀ p : ℤ, Module.Free R (A.vertexCohom Y₁ i p) := by
      intro p
      let e1 := A.coneVertexCohomEquivKer φ₁ i hsurj₁ p
      let e2 := A.directSumVertexProjCohomEquiv i deg₁ (p + 1)
      let sub : Submodule R ({s : Fin m₁ // deg₁ s = p + 1} → R) :=
        (LinearMap.ker (A.vertexCohomMap φ₁ i (p + 1))).map e2.toLinearMap
      let eSub : LinearMap.ker (A.vertexCohomMap φ₁ i (p + 1)) ≃ₗ[R] sub :=
        e2.submoduleMap (LinearMap.ker (A.vertexCohomMap φ₁ i (p + 1)))
      haveI : Module.Free R sub :=
        Module.Free.of_basis (Submodule.basisOfPid (Pi.basisFun R {s : Fin m₁ // deg₁ s = p + 1}) sub).2
      exact Module.Free.of_equiv (e1.trans eSub).symm
    -- Step 2: Isomorphic kill at vertex `i`
    obtain ⟨m₂, deg₂, z₂, hbij₂⟩ := A.exists_finiteVertexCell_bij_at_vertex Y₁ hY₁ i hY₁_free
    let F₂ := directSumObj (fun s : Fin m₂ ↦ shift (A.vertexProj i) (-(deg₂ s)))
    let φ₂ : F₂ ⟶ Y₁ := A.directSumVertexProjHom i deg₂ z₂
    have hF₂ : A.HasFiniteVertexCell F₂ :=
      HasFiniteVertexCell.directSumFin fun s ↦ (HasFiniteVertexCell.vertexProj i).shift _
    let Y₂ := coneModule φ₂
    have hY₂ : A.HasBoundedFGCohomology Y₂ :=
      A.cone_hasBoundedFGCohomology φ₂ hF₂.hasBoundedFGCohomology hY₁
    -- `Y₂` is cleared on all vertices `< m + 1`!
    have hclear₂ : ∀ j : Fin A.numVertices, j.val < m + 1 →
        ∀ n : ℤ, Subsingleton (A.vertexCohom Y₂ j n) := by
      intro j hj n
      by_cases hjm : j.val < m
      · have hlt : j < i := hjm
        let e2 := A.coneVertexCohomEquivOfLeftZero φ₂ j
          (A.directSumVertexProj_directed_zero hlt deg₂) n
        let e1 := A.coneVertexCohomEquivOfLeftZero φ₁ j
          (A.directSumVertexProj_directed_zero hlt deg₁) n
        haveI := hclear j hjm n
        exact (e2.trans e1).toEquiv.subsingleton
      · have hjeq : j = i := Fin.ext (by change j.val = m; omega)
        subst hjeq
        exact A.cone_vertexCohom_subsingleton_of_bijective φ₂ i hbij₂ n
    -- Apply IH to `Y₂` and pull back twice!
    obtain ⟨K₂, hK₂, ⟨e₂⟩⟩ := ih (m + 1) (by omega) Y₂ hY₂ hclear₂
    obtain ⟨K₁, hK₁, ⟨e₁⟩⟩ := A.exists_finiteVertexCell_pullback_cone φ₂ hF₂ hK₂ e₂
    exact A.exists_finiteVertexCell_pullback_cone φ₁ hF₁ hK₁ e₁

/-- **2-Step PID Vertex-Clearing Resolution (derived isomorphism form)**:
Every right DG `A`-module `Y` with bounded finitely generated vertex cohomology over a PID `R`
is isomorphic in `D(A)` to a finite vertex-projective cell module `K`. -/
theorem exists_finiteVertexCell_iso_of_boundedFGCohomology
    (Y : DifferentialGradedModule.{0, 0, 0} A.toDGA) (hY : A.HasBoundedFGCohomology Y) :
    ∃ K : DifferentialGradedModule.{0, 0, 0} A.toDGA, A.HasFiniteVertexCell K ∧
      Nonempty ((toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).obj K ≅
        (toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).obj Y) :=
  A.exists_finiteVertexCell_iso_of_cleared A.numVertices 0 (zero_add _) Y hY
    (fun _ h ↦ absurd h (Nat.not_lt_zero _))

/-- **2-Step PID Vertex-Clearing Resolution (quasi-isomorphism form)**:
Every right DG `A`-module `Y` with bounded finitely generated vertex cohomology over a PID `R`
receives an actual quasi-isomorphism `q : K ⟶ Y` from a finite vertex-projective cell module `K`. -/
theorem exists_finiteVertexCell_qiso_of_boundedFGCohomology
    (Y : DifferentialGradedModule.{0, 0, 0} A.toDGA) (hY : A.HasBoundedFGCohomology Y) :
    ∃ (K : DifferentialGradedModule.{0, 0, 0} A.toDGA) (q : K ⟶ Y),
      A.HasFiniteVertexCell K ∧ QuasiIso ((forgetToCochainComplex A.toDGA).map q) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := A.exists_finiteVertexCell_iso_of_boundedFGCohomology Y hY
  obtain ⟨qK, hqK⟩ := (HasFiniteVertexCell.bijective_q_map A hK Y).2 e.hom
  obtain ⟨q, rfl⟩ := Quot.exists_rep qK
  have hiso : IsIso ((toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).map q) := by
    have hq' : (quasiIsomorphisms' A.toDGA).Q.map ((toHomotopyCategory A.toDGA).map q) = e.hom := hqK
    change IsIso ((quasiIsomorphisms' A.toDGA).Q.map ((toHomotopyCategory A.toDGA).map q))
    rw [hq']; infer_instance
  exact ⟨K, q, hK, (isIso_q_map_toHomotopyCategory_map_iff A.toDGA q).1 hiso⟩

/-- Surjection from the degree-`0` homology of `shift Y n` (in `ModuleCat R`) to `vertexCohom A Y j n`. -/
private noncomputable def homologyToVertexCohom
    (Y : DifferentialGradedModule.{0, 0, 0} A.toDGA) (j : Fin A.numVertices) (n : ℤ) :
    ((forgetToCochainComplex A.toDGA).obj (DifferentialGradedModule.shift Y n)).sc 0
      |>.moduleCatLeftHomologyData.H →ₗ[R] A.vertexCohom Y j n := by
  let S := ((forgetToCochainComplex A.toDGA).obj (DifferentialGradedModule.shift Y n)).sc 0
  letI := Y.rmodule
  let xv (x : LinearMap.ker S.g.hom) : Y.M := (x.1 : (DifferentialGradedModule.shift Y n).grading 0).1
  let toZ : LinearMap.ker S.g.hom →ₗ[R] A.vertexCohom Y j n :=
    { toFun := fun x ↦
        have hx_deg : xv x ∈ Y.grading n := by
          have h : xv x ∈ Y.grading (0 + n) := (x.1 : (DifferentialGradedModule.shift Y n).grading 0).2
          rwa [zero_add] at h
        have hx_d : Y.d (xv x) = 0 := by
          have hker : S.g.hom x.1 = 0 := x.2
          have hval : (n.negOnePow : ℤ) • Y.d (xv x) = 0 := by
            have h1 : (S.g.hom x.1 : (DifferentialGradedModule.shift Y n).grading ((ComplexShape.up ℤ).next 0)).1 = 0 :=
              congrArg Subtype.val hker
            have hnext : (0 : ℤ) + 1 = (ComplexShape.up ℤ).next (0 : ℤ) := by simp
            have hgd : (S.g.hom x.1 : (DifferentialGradedModule.shift Y n).grading ((ComplexShape.up ℤ).next 0)).1 =
                (DifferentialGradedModule.shift Y n).d (xv x) := by
              have h1 := toCochainComplex_d (DifferentialGradedModule.shift Y n) 0
              have hstep : ∀ (b : ℤ) (hb : (0 : ℤ) + 1 = b),
                  ((((DifferentialGradedModule.shift Y n).toCochainComplex.d 0 b) x.1 :
                    (DifferentialGradedModule.shift Y n).grading b).1) =
                  (DifferentialGradedModule.shift Y n).d (xv x) := by
                rintro _ rfl; rw [h1]; rfl
              exact hstep _ hnext
            rw [hgd] at h1
            exact h1
          rcases Int.units_eq_one_or n.negOnePow with h1 | h1
          · rw [h1, Units.val_one, one_zsmul] at hval; exact hval
          · rw [h1, Units.val_neg, Units.val_one, neg_one_zsmul, neg_eq_zero] at hval; exact hval
        Submodule.Quotient.mk ⟨MulOpposite.op (A.idem j) • xv x,
          by simpa [add_zero] using Y.smul_mem n 0 _ (A.idem j) hx_deg (A.idem_deg0 j),
          by rw [← mul_smul, ← MulOpposite.op_mul, A.idem_self],
          by rw [A.d_op_idem_smul j, hx_d, smul_zero]⟩
      map_add' := fun x y ↦ by
        dsimp only
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
        change MulOpposite.op (A.idem j) • (xv x + xv y) = _
        rw [smul_add]; rfl
      map_smul' := fun r x ↦ by
        dsimp only
        rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
        change MulOpposite.op (A.idem j) • (r • xv x) = _
        rw [smul_comm]; rfl }
  refine Submodule.liftQ _ toZ ?_
  rintro x ⟨y, hy⟩
  rw [LinearMap.mem_ker]
  change (Submodule.Quotient.mk _ : A.vertexCohom Y j n) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  let yv : Y.M := (y : (DifferentialGradedModule.shift Y n).grading ((ComplexShape.up ℤ).prev 0)).1
  have hy_deg : yv ∈ Y.grading (n - 1) := by
    have h : yv ∈ Y.grading ((ComplexShape.up ℤ).prev 0 + n) :=
      (y : (DifferentialGradedModule.shift Y n).grading ((ComplexShape.up ℤ).prev 0)).2
    have hidx : (ComplexShape.up ℤ).prev (0 : ℤ) + n = n - 1 := by simp; omega
    rwa [hidx] at h
  have hy_eq : (n.negOnePow : ℤ) • Y.d yv = xv x := by
    have h := congrArg (fun u : LinearMap.ker S.g.hom ↦ xv u) hy
    have hprev : (ComplexShape.up ℤ).prev (0 : ℤ) + 1 = 0 := by simp
    have hgd : (S.f.hom y : (DifferentialGradedModule.shift Y n).grading 0).1 =
        (DifferentialGradedModule.shift Y n).d yv := by
      have h1 := toCochainComplex_d (DifferentialGradedModule.shift Y n) ((ComplexShape.up ℤ).prev 0)
      have hstep : ∀ (b : ℤ) (hb : (ComplexShape.up ℤ).prev (0 : ℤ) + 1 = b),
          ((((DifferentialGradedModule.shift Y n).toCochainComplex.d ((ComplexShape.up ℤ).prev 0) b) y :
            (DifferentialGradedModule.shift Y n).grading b).1) =
          (DifferentialGradedModule.shift Y n).d yv := by
        rintro _ rfl; rw [h1]; rfl
      exact hstep 0 hprev
    exact hgd.symm.trans h
  refine ⟨(n.negOnePow : ℤ) • (MulOpposite.op (A.idem j) • yv),
    zsmul_mem (by simpa [add_zero] using Y.smul_mem (n - 1) 0 _ (A.idem j) hy_deg (A.idem_deg0 j)) _,
    by rw [smul_comm, ← mul_smul, ← MulOpposite.op_mul, A.idem_self], ?_⟩
  rw [map_zsmul, A.d_op_idem_smul j, ← smul_comm, hy_eq]

private lemma homologyToVertexCohom_surjective
    (Y : DifferentialGradedModule.{0, 0, 0} A.toDGA) (j : Fin A.numVertices) (n : ℤ) :
    Function.Surjective (A.homologyToVertexCohom Y j n) := by
  let S := ((forgetToCochainComplex A.toDGA).obj (DifferentialGradedModule.shift Y n)).sc 0
  intro c
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hz_mem : z.1 ∈ (DifferentialGradedModule.shift Y n).grading 0 := by
    change z.1 ∈ Y.grading (0 + n); rw [zero_add]; exact z.2.1
  let x : LinearMap.ker S.g.hom :=
    ⟨(⟨z.1, hz_mem⟩ : (DifferentialGradedModule.shift Y n).grading 0), by
      apply Subtype.ext
      have h : (S.g.hom (⟨z.1, hz_mem⟩ : (DifferentialGradedModule.shift Y n).grading 0) :
          (DifferentialGradedModule.shift Y n).grading ((ComplexShape.up ℤ).next 0)).1 =
          (n.negOnePow : ℤ) • Y.d z.1 := by
        have hnext : (0 : ℤ) + 1 = (ComplexShape.up ℤ).next (0 : ℤ) := by simp
        have h1 := toCochainComplex_d (DifferentialGradedModule.shift Y n) 0
        have hstep : ∀ (b : ℤ) (hb : (0 : ℤ) + 1 = b),
            ((((DifferentialGradedModule.shift Y n).toCochainComplex.d 0 b)
              (⟨z.1, hz_mem⟩ : (DifferentialGradedModule.shift Y n).grading 0) :
              (DifferentialGradedModule.shift Y n).grading b).1) =
            (n.negOnePow : ℤ) • Y.d z.1 := by
          rintro _ rfl; rw [h1]; rfl
        exact hstep _ hnext
      rw [h, z.2.2.2, smul_zero]; rfl⟩
  refine ⟨Submodule.Quotient.mk x, ?_⟩
  dsimp only [homologyToVertexCohom]
  rw [Submodule.liftQ_apply]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
  congr 1; apply Subtype.ext
  exact z.2.2.1

/-- **Main compact resolution theorem over a PID (`ℤ` or any field `k`)**:
Every compact object `E : derivedCategory' A.toDGA` of a `FiniteDirectedDGA R` over a PID `R`
is isomorphic in `D(A)` to a finite vertex-projective cell module `K` (`HasFiniteVertexCell A K`). -/
theorem exists_finiteVertexCell_of_compact (E : derivedCategory' A.toDGA)
    (hE : IsCompactObject.{0} E) :
    ∃ K : DifferentialGradedModule.{0, 0, 0} A.toDGA, A.HasFiniteVertexCell K ∧
      Nonempty ((toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).obj K ≅ E) := by
  let Q := (quasiIsomorphisms' A.toDGA).Q
  let QD := toHomotopyCategory A.toDGA ⋙ Q
  obtain ⟨P, hP_free, _, iE, rE, hirE⟩ :=
    exists_retract_isFiniteFreeAsGradedModule_of_isCompactObject A.toDGA E hE
  let Y : DifferentialGradedModule.{0, 0, 0} A.toDGA := (Q.objPreimage E).as
  let eYE : QD.obj Y ≅ E := Q.objObjPreimageIso E
  -- First prove `P` is finite over `R` and bounded in grading!
  obtain ⟨J, hJ_fin, k, φ, ψ, hψφ, hφψ⟩ := hP_free
  haveI : Fintype J := Fintype.ofFinite J
  classical
  let eSigma : directSumObj (fun j : J ↦ DifferentialGradedModule.shift (regularModule A.toDGA) (k j)) ≅
      ∐ (fun j : J ↦ DifferentialGradedModule.shift (regularModule A.toDGA) (k j)) :=
    directSumObjIsoSigma (fun j : J ↦ DifferentialGradedModule.shift (regularModule A.toDGA) (k j))
  let loP : ℤ := Finset.univ.fold min 0 (fun j : J ↦ A.minDeg - k j)
  let hiP : ℤ := Finset.univ.fold max 0 (fun j : J ↦ A.maxDeg - k j)
  have hP_bd : ∀ n : ℤ, (n < loP ∨ hiP < n) → P.grading n = ⊥ := by
    intro n hn
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hmem : eSigma.inv.toFun (φ.toFun x) ∈
        (directSumObj (fun j : J ↦ DifferentialGradedModule.shift (regularModule A.toDGA) (k j))).grading n :=
      eSigma.inv.map_grading n _ (φ.map_grading n x hx)
    have h0 : eSigma.inv.toFun (φ.toFun x) = 0 := by
      let y : ⨁ j : J, (DifferentialGradedModule.shift (regularModule A.toDGA) (k j)).M :=
        eSigma.inv.toFun (φ.toFun x)
      change y = 0
      apply DirectSum.ext; intro j
      rw [DirectSum.zero_apply]
      have hlo : loP ≤ A.minDeg - k j := by
        have : ∀ (s : Finset J), j ∈ s → s.fold min 0 (fun l ↦ A.minDeg - k l) ≤ A.minDeg - k j := by
          intro s hs
          induction s using Finset.cons_induction with
          | empty => exact absurd hs (Finset.notMem_empty _)
          | cons a t ha iht =>
            rw [Finset.fold_cons]
            rcases Finset.mem_cons.mp hs with rfl | ht
            · exact min_le_left _ _
            · exact le_trans (min_le_right _ _) (iht ht)
        exact this Finset.univ (Finset.mem_univ j)
      have hhi : A.maxDeg - k j ≤ hiP := by
        have : ∀ (s : Finset J), j ∈ s → A.maxDeg - k j ≤ s.fold max 0 (fun l ↦ A.maxDeg - k l) := by
          intro s hs
          induction s using Finset.cons_induction with
          | empty => exact absurd hs (Finset.notMem_empty _)
          | cons a t ha iht =>
            rw [Finset.fold_cons]
            rcases Finset.mem_cons.mp hs with rfl | ht
            · exact le_max_left _ _
            · exact le_trans (iht ht) (le_max_right _ _)
        exact this Finset.univ (Finset.mem_univ j)
      have hxj : (y j : A.toDGA.A) ∈ A.toDGA.grading (n + k j) := hmem j
      rcases hn with hlt | hgt
      · have hlt' : n + k j < A.minDeg := by dsimp only [loP] at hlt hlo; omega
        exact A.eq_zero_of_mem_grading_of_lt_minDeg hlt' hxj
      · have hgt' : A.maxDeg < n + k j := by dsimp only [hiP] at hgt hhi; omega
        exact A.eq_zero_of_mem_grading_of_maxDeg_lt hgt' hxj
    have hφ0 : φ.toFun x = 0 := by
      have := congrArg eSigma.hom.toFun h0
      have hid : eSigma.hom.toFun (eSigma.inv.toFun (φ.toFun x)) = φ.toFun x :=
        congrArg (fun u ↦ u.toFun (φ.toFun x)) eSigma.inv_hom_id
      rw [hid, map_zero] at this
      exact this
    rw [← hψφ x, hφ0, map_zero]
  haveI hP_fin : Module.Finite R P.M := by
    let eqv : P.M ≃ₗ[R] (⨁ j : J, (DifferentialGradedModule.shift (regularModule A.toDGA) (k j)).M) :=
      { toFun := fun x ↦ eSigma.inv.toFun (φ.toFun x)
        invFun := fun y ↦ ψ.toFun (eSigma.hom.toFun y)
        map_add' := fun x₁ x₂ ↦ by rw [map_add, map_add]
        map_smul' := fun r x ↦ by rw [map_smul, map_smul]; rfl
        left_inv := fun x ↦ by
          dsimp only
          have hid : eSigma.hom.toFun (eSigma.inv.toFun (φ.toFun x)) = φ.toFun x :=
            congrArg (fun u ↦ u.toFun (φ.toFun x)) eSigma.inv_hom_id
          rw [hid, hψφ]
        right_inv := fun y ↦ by
          dsimp only
          rw [hφψ]
          exact congrArg (fun u ↦ u.toFun y) eSigma.hom_inv_id }
    haveI : ∀ j : J, Module.Finite R (DifferentialGradedModule.shift (regularModule A.toDGA) (k j)).M :=
      fun _ ↦ Module.Finite.of_basis A.basis
    let eqPi : (⨁ j : J, (DifferentialGradedModule.shift (regularModule A.toDGA) (k j)).M) ≃ₗ[R]
        ((j : J) → (DifferentialGradedModule.shift (regularModule A.toDGA) (k j)).M) :=
      DirectSum.linearEquivFunOnFintype R J _
    exact Module.Finite.equiv (eqv.trans eqPi).symm
  -- For every `n : ℤ`, compare degree-`n` cohomology of `Y` with degree-`n` cohomology of `P`
  -- via the functor `H_n := shiftFunctor n ⋙ degreeZeroCohomologyOnLocalization'`!
  have hret_hom : ∀ n : ℤ, ∃ f :
      (((forgetToCochainComplex A.toDGA).obj (DifferentialGradedModule.shift P n)).sc 0
        |>.moduleCatLeftHomologyData.H) →ₗ[R]
      (((forgetToCochainComplex A.toDGA).obj (DifferentialGradedModule.shift Y n)).sc 0
        |>.moduleCatLeftHomologyData.H), Function.Surjective f := by
    intro n
    let Hn : derivedCategory' A.toDGA ⥤ ModuleCat.{0} R :=
      shiftFunctor (derivedCategory' A.toDGA) n ⋙ degreeZeroCohomologyOnLocalization' A.toDGA
    let i' : QD.obj Y ⟶ QD.obj P := eYE.hom ≫ iE
    let r' : QD.obj P ⟶ QD.obj Y := rE ≫ eYE.inv
    have hir' : i' ≫ r' = 𝟙 (QD.obj Y) := by
      simp [i', r', Category.assoc, reassoc_of% hirE]
    -- Natural iso `Hn (QD M) ≅ ((forgetToCochainComplex A).obj (shift M n)).homology 0 ≅ H_left`
    let isoH (M : DifferentialGradedModule.{0, 0, 0} A.toDGA) :
        Hn.obj (QD.obj M) ≅
          ((forgetToCochainComplex A.toDGA).obj (DifferentialGradedModule.shift M n)).sc 0
            |>.moduleCatLeftHomologyData.H :=
      (degreeZeroCohomologyOnLocalization' A.toDGA).mapIso
        (((Q.commShiftIso n).symm.app ((toHomotopyCategory A.toDGA).obj M)) ≪≫
          Q.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A.toDGA) ℤ M n))) ≪≫
      (degreeZeroCohomologyOnLocalizationIso' A.toDGA).app _ ≪≫
      (degreeZeroCohomologyOnHomotopyIso' A.toDGA).app (DifferentialGradedModule.shift M n) ≪≫
      (((forgetToCochainComplex A.toDGA).obj (DifferentialGradedModule.shift M n)).sc 0).moduleCatHomologyIso
    let gMod := (isoH P).inv ≫ Hn.map r' ≫ (isoH Y).hom
    let sMod := (isoH Y).inv ≫ Hn.map i' ≫ (isoH P).hom
    have hsec : sMod ≫ gMod = 𝟙 _ := by
      dsimp only [sMod, gMod]
      rw [Category.assoc, Category.assoc, ← Category.assoc (isoH P).hom, Iso.hom_inv_id,
        Category.id_comp, ← Category.assoc (Hn.map i'), ← Hn.map_comp, hir', Hn.map_id,
        Category.id_comp, Iso.inv_hom_id]
    refine ⟨gMod.hom, fun y ↦ ⟨sMod.hom y, ?_⟩⟩
    have := congrArg (fun u ↦ u.hom y) hsec
    exact this
  -- Deduce `HasBoundedFGCohomology A Y`!
  have hY : A.HasBoundedFGCohomology Y := by
    refine ⟨⟨loP, hiP, fun j n hn ↦ ?_⟩, fun j n ↦ ?_⟩
    · obtain ⟨f, hf⟩ := hret_hom n
      have hP0 : Subsingleton (((forgetToCochainComplex A.toDGA).obj
          (DifferentialGradedModule.shift P n)).sc 0 |>.moduleCatLeftHomologyData.H) := by
        refine ⟨fun a b ↦ ?_⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        congr 1; apply Subtype.ext; apply Subtype.ext
        have hbot := hP_bd n hn
        have hx : ((x.1 : (DifferentialGradedModule.shift P n).grading 0).1 : P.M) ∈ P.grading n := by
          have h := (x.1 : (DifferentialGradedModule.shift P n).grading 0).2
          change _ ∈ P.grading (0 + n) at h; rwa [zero_add] at h
        have hy : ((y.1 : (DifferentialGradedModule.shift P n).grading 0).1 : P.M) ∈ P.grading n := by
          have h := (y.1 : (DifferentialGradedModule.shift P n).grading 0).2
          change _ ∈ P.grading (0 + n) at h; rwa [zero_add] at h
        rw [hbot] at hx hy
        exact hx.trans hy.symm
      haveI := hP0
      haveI : Subsingleton (((forgetToCochainComplex A.toDGA).obj
          (DifferentialGradedModule.shift Y n)).sc 0 |>.moduleCatLeftHomologyData.H) :=
        ⟨fun a b ↦ by
          obtain ⟨a', rfl⟩ := hf a; obtain ⟨b', rfl⟩ := hf b
          rw [Subsingleton.elim a' b']⟩
      exact ⟨fun a b ↦ by
        obtain ⟨a', rfl⟩ := A.homologyToVertexCohom_surjective Y j n a
        obtain ⟨b', rfl⟩ := A.homologyToVertexCohom_surjective Y j n b
        rw [Subsingleton.elim a' b']⟩
    · obtain ⟨f, hf⟩ := hret_hom n
      haveI : IsNoetherian R P.M := isNoetherian_of_isNoetherianRing_of_finite R P.M
      haveI : Module.Finite R (P.grading (0 + n)) :=
        Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (P.grading (0 + n)))
      haveI : IsNoetherian R (P.grading (0 + n)) := isNoetherian_of_isNoetherianRing_of_finite R _
      let SP := ((forgetToCochainComplex A.toDGA).obj (DifferentialGradedModule.shift P n)).sc 0
      haveI : IsNoetherian R SP.X₂ := isNoetherian_of_isNoetherianRing_of_finite R (P.grading (0 + n))
      haveI : Module.Finite R (LinearMap.ker SP.g.hom) :=
        Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
      haveI : Module.Finite R SP.moduleCatLeftHomologyData.H :=
        Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.Quotient.mk_surjective _)
      haveI : Module.Finite R (((forgetToCochainComplex A.toDGA).obj
          (DifferentialGradedModule.shift Y n)).sc 0 |>.moduleCatLeftHomologyData.H) :=
        Module.Finite.of_surjective f hf
      exact Module.Finite.of_surjective (A.homologyToVertexCohom Y j n)
        (A.homologyToVertexCohom_surjective Y j n)
  obtain ⟨K, hK, ⟨eKY⟩⟩ := A.exists_finiteVertexCell_iso_of_boundedFGCohomology Y hY
  exact ⟨K, hK, ⟨eKY ≪≫ eYE⟩⟩

end PIDVertexClearing

end FiniteDirectedDGA

end IntegralARC.Lift

