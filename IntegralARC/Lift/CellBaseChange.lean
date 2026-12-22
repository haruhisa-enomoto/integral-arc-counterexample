module

public import IntegralARC.Lift.ExteriorProduct
public import IntegralARC.Lift.RestrictionCone
public import IntegralARC.Line.IntegralDGModule
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorBimoduleVariable

/-!
# Finite vertex cells and integral scalar extension

A graded-split exact sequence is a cone of its connecting DG morphism. This
description shows that restriction of a finite cell module over an enveloping
algebra to the right algebra preserves its finite cell structure. Over a PID
these cell modules are finite free over the coefficient ring and bounded.

Extension of scalars from the integers preserves the vertex decomposition,
the finite cell structure, and the two actions of a DG bimodule.
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift

open CategoryTheory CategoryTheory.Limits
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open IntegralARC.Line
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

local instance (priority := high) dgModModuleHighCBC {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) dgaModuleHighCBC {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) :
    Module R A.A := A.isAlg.toModule

/-! ## Section 1: Graded-Split SES → Cone & Enveloping Cell Restriction -/

section GradedSplitCone

variable {R : Type 0} [CommRing R]

private lemma finsupp_sum_applyC {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi _ => simp [Finset.sum_insert hi]

/-- **Strict graded-split SES → cone isomorphism**:
If `V` decomposes as `U × Q` as a graded right `A`-module via `e : V.M ≃ₗ[R] U.M × Q.M`, with
`U ↪ V` and `V ↠ Q` compatible with the differentials, then `V ≅ coneModule δ` strictly in
`Mod^{dg}_A` for the connecting DG morphism `δ : shift Q (-1) ⟶ U`, `δ(q) = (e (V.d (e.symm (0, q)))).1`. -/
theorem coneModule_iso_of_gradedSplitSES {A : DifferentialGradedAlgebra.{0, 0} R}
    {U V Q : DifferentialGradedModule.{0, 0, 0} A}
    (e : V.M ≃ₗ[R] U.M × Q.M)
    (he_smul : ∀ (v : V.M) (a : A.A),
      e (MulOpposite.op a • v) = (MulOpposite.op a • (e v).1, MulOpposite.op a • (e v).2))
    (he_gr : ∀ (n : ℤ) (v : V.M),
      v ∈ V.grading n ↔ (e v).1 ∈ U.grading n ∧ (e v).2 ∈ Q.grading n)
    (he_dU : ∀ u : U.M, e (V.d (e.symm (u, 0))) = (U.d u, 0))
    (he_dQ : ∀ q : Q.M, (e (V.d (e.symm (0, q)))).2 = Q.d q) :
    ∃ δ : DifferentialGradedModule.shift Q (-1) ⟶ U, Nonempty (V ≅ coneModule δ) := by
  have he_symm_smul : ∀ (u : U.M) (q : Q.M) (a : A.A),
      MulOpposite.op a • e.symm (u, q) = e.symm (MulOpposite.op a • u, MulOpposite.op a • q) := by
    intro u q a
    apply e.injective
    rw [he_smul, e.apply_symm_apply, e.apply_symm_apply]
  let δLin : Q.M →ₗ[R] U.M :=
    (LinearMap.fst R U.M Q.M).comp (e.toLinearMap.comp (V.d.comp (e.symm.toLinearMap.comp (LinearMap.inr R U.M Q.M))))
  have hδLin : ∀ q : Q.M, δLin q = (e (V.d (e.symm (0, q)))).1 := fun _ ↦ rfl
  let δ : DifferentialGradedModule.shift Q (-1) ⟶ U :=
    { toFun := δLin
      map_smul := fun q a ↦ by
        let q' : Q.M := q
        change δLin (MulOpposite.op a • q') = MulOpposite.op a • δLin q'
        induction q' using DirectSum.Decomposition.inductionOn Q.grading with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | add q₁ q₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
        | @homogeneous p q' =>
          induction a using DirectSum.Decomposition.inductionOn A.grading with
          | zero => rw [MulOpposite.op_zero, zero_smul, map_zero, zero_smul]
          | add a₁ a₂ h₁ h₂ =>
            rw [MulOpposite.op_add, add_smul, map_add, add_smul, h₁, h₂]
          | @homogeneous r a =>
            have hqV : e.symm (0, q'.1) ∈ V.grading p := by
              rw [he_gr]; rw [e.apply_symm_apply]; exact ⟨zero_mem _, q'.2⟩
            have hleib := V.leibniz p r (e.symm (0, q'.1)) a.1 hqV a.2
            rw [hδLin, hδLin]
            have h1 : e.symm (0, MulOpposite.op a.1 • q'.1) = MulOpposite.op a.1 • e.symm (0, q'.1) := by
              rw [he_symm_smul, smul_zero]
            rw [h1, hleib, map_add, map_zsmul, he_smul, he_smul, e.apply_symm_apply, smul_zero]
            change (MulOpposite.op a.1 • (e (V.d (e.symm (0, q'.1)))).1) +
                (p.negOnePow : ℤ) • (0 : U.M) = _
            rw [smul_zero, add_zero]
      map_grading := fun n q hq ↦ by
        have hq' : q ∈ Q.grading (n + (-1)) := hq
        have hqV : e.symm (0, q) ∈ V.grading (n - 1) := by
          rw [he_gr, e.apply_symm_apply]
          exact ⟨zero_mem _, by simpa [sub_eq_add_neg] using hq'⟩
        have hdV : V.d (e.symm (0, q)) ∈ V.grading n := by
          have := V.d_mem (n - 1) (e.symm (0, q)) hqV
          rwa [show n - 1 + 1 = n by omega] at this
        exact ((he_gr n _).mp hdV).1
      map_d := LinearMap.ext fun q ↦ by
        let q' : Q.M := q
        change δLin (((-1 : ℤ).negOnePow : ℤ) • Q.d q') = U.d (δLin q')
        have hneg : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
        rw [hneg, neg_one_zsmul, map_neg]
        have hdd : V.d (V.d (e.symm (0, q'))) = 0 :=
          LinearMap.congr_fun V.d_comp_d (e.symm (0, q'))
        have hdecomp : V.d (e.symm (0, q')) = e.symm (δLin q', 0) + e.symm (0, Q.d q') := by
          apply e.injective
          rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
          apply Prod.ext
          · change (e (V.d (e.symm (0, q')))).1 = δLin q' + 0; rw [add_zero]; rfl
          · change (e (V.d (e.symm (0, q')))).2 = 0 + Q.d q'; rw [zero_add]; exact he_dQ q'
        rw [hdecomp, map_add] at hdd
        have h1 : (e (V.d (e.symm (δLin q', 0)) + V.d (e.symm (0, Q.d q')))).1 = 0 := by
          rw [hdd, map_zero]; rfl
        rw [map_add, he_dU] at h1
        change U.d (δLin q') + δLin (Q.d q') = 0 at h1
        rw [add_comm] at h1
        exact neg_eq_of_add_eq_zero_right h1 }
  let c := DifferentialGradedModule.cone δ
  let toLin : V.M →ₗ[R] (coneModule δ).M := c.coordinates.symm.toLinearMap.comp e.toLinearMap
  let invLin : (coneModule δ).M →ₗ[R] V.M := e.symm.toLinearMap.comp c.coordinates.toLinearMap
  have hto_inv : ∀ z, toLin (invLin z) = z := fun z ↦ by
    change c.coordinates.symm (e (e.symm (c.coordinates z))) = z
    rw [e.apply_symm_apply, c.coordinates.symm_apply_apply]
  have hinv_to : ∀ v, invLin (toLin v) = v := fun v ↦ by
    change e.symm (c.coordinates (c.coordinates.symm (e v))) = v
    rw [c.coordinates.apply_symm_apply, e.symm_apply_apply]
  have he_dV : ∀ v : V.M, e (V.d v) = (U.d (e v).1 + δLin (e v).2, Q.d (e v).2) := fun v ↦ by
    have hv : v = e.symm ((e v).1, 0) + e.symm (0, (e v).2) := by
      apply e.injective
      rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
      ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_add, he_dU]
    apply Prod.ext
    · rfl
    · change 0 + (e (V.d (e.symm (0, (e v).2)))).2 = Q.d (e v).2
      rw [zero_add]; exact he_dQ (e v).2
  have hto_smul : ∀ (v : V.M) (a : A.A), toLin (MulOpposite.op a • v) = MulOpposite.op a • toLin v := by
    intro v a
    apply c.coordinates.injective
    change c.coordinates (c.coordinates.symm (e (MulOpposite.op a • v))) =
      c.coordinates (MulOpposite.op a • c.coordinates.symm (e v))
    rw [c.coordinates.apply_symm_apply, he_smul]
    have hcr : ∀ p : U.M × (DifferentialGradedModule.shift (DifferentialGradedModule.shift Q (-1)) 1).M,
        c.coordinates (MulOpposite.op a • c.coordinates.symm p) =
          (MulOpposite.op a • p.1, MulOpposite.op a • p.2) := fun p ↦ by
      have hr : c.coordinates (MulOpposite.op a • c.coordinates.symm p) =
          (MulOpposite.op a • (c.coordinates (c.coordinates.symm p)).1,
           MulOpposite.op a • (c.coordinates (c.coordinates.symm p)).2) := rfl
      rw [hr, c.coordinates.apply_symm_apply]
    exact (hcr (e v)).symm
  have hto_d : ∀ v : V.M, toLin (V.d v) = (coneModule δ).d (toLin v) := by
    intro v
    apply c.coordinates.injective
    have hc1 : c.coordinates (toLin (V.d v)) = e (V.d v) := c.coordinates.apply_symm_apply _
    have hc2 : c.coordinates ((coneModule δ).d (toLin v)) =
        (U.d (c.coordinates (toLin v)).1 + δ.toFun (c.coordinates (toLin v)).2,
         -((DifferentialGradedModule.shift Q (-1)).d (c.coordinates (toLin v)).2)) := rfl
    have hc0 : c.coordinates (toLin v) = e v := c.coordinates.apply_symm_apply _
    rw [hc1, hc2, hc0, he_dV]
    apply Prod.ext
    · rfl
    · change Q.d (e v).2 = -(((-1 : ℤ).negOnePow : ℤ) • Q.d (e v).2)
      have hneg : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
      rw [hneg, neg_one_zsmul, neg_neg]
  refine ⟨δ, ⟨{
    hom :=
      { toFun := toLin
        map_smul := hto_smul
        map_grading := fun n v hv ↦ by
          rw [c.grading_iff]
          have hc0 : c.coordinates (toLin v) = e v := c.coordinates.apply_symm_apply _
          rw [hc0]
          have hgr := (he_gr n v).mp hv
          refine ⟨hgr.1, ?_⟩
          change (e v).2 ∈ Q.grading ((n + 1) + (-1))
          rw [show (n + 1) + (-1) = n by omega]
          exact hgr.2
        map_d := LinearMap.ext hto_d }
    inv :=
      { toFun := invLin
        map_smul := fun z a ↦ by
          apply e.injective
          have h1 := congrArg c.coordinates (hto_smul (invLin z) a)
          rw [hto_inv] at h1
          have h2 : c.coordinates (toLin (MulOpposite.op a • invLin z)) = e (MulOpposite.op a • invLin z) :=
            c.coordinates.apply_symm_apply _
          rw [h2] at h1
          change e (e.symm (c.coordinates (MulOpposite.op a • z))) = e (MulOpposite.op a • invLin z)
          rw [e.apply_symm_apply]
          exact h1.symm
        map_grading := fun n z hz ↦ by
          rw [he_gr, show e (invLin z) = c.coordinates z from e.apply_symm_apply _]
          have hgr := (c.grading_iff n z).mp hz
          refine ⟨hgr.1, ?_⟩
          have h2 : (c.coordinates z).2 ∈ Q.grading ((n + 1) + (-1)) := hgr.2
          rwa [show (n + 1) + (-1) = n by omega] at h2
        map_d := LinearMap.ext fun z ↦ by
          have h1 := congrArg invLin (hto_d (invLin z))
          rw [hinv_to, hto_inv] at h1
          exact h1.symm }
    hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hinv_to)
    inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hto_inv) }⟩⟩

/-- Every graded-split SES `0 → U → V → Q → 0` preserves `HasFiniteVertexCell`. -/
theorem hasFiniteVertexCell_of_gradedSplitSES {B : FiniteDirectedDGA R}
    {U V Q : DifferentialGradedModule.{0, 0, 0} B.toDGA}
    (hU : B.HasFiniteVertexCell U) (hQ : B.HasFiniteVertexCell Q)
    (e : V.M ≃ₗ[R] U.M × Q.M)
    (he_smul : ∀ (v : V.M) (a : B.toDGA.A),
      e (MulOpposite.op a • v) = (MulOpposite.op a • (e v).1, MulOpposite.op a • (e v).2))
    (he_gr : ∀ (n : ℤ) (v : V.M),
      v ∈ V.grading n ↔ (e v).1 ∈ U.grading n ∧ (e v).2 ∈ Q.grading n)
    (he_dU : ∀ u : U.M, e (V.d (e.symm (u, 0))) = (U.d u, 0))
    (he_dQ : ∀ q : Q.M, (e (V.d (e.symm (0, q)))).2 = Q.d q) :
    B.HasFiniteVertexCell V := by
  obtain ⟨δ, ⟨eIso⟩⟩ := coneModule_iso_of_gradedSplitSES e he_smul he_gr he_dU he_dQ
  exact (hQ.shift (-1)).cone δ hU |>.iso eIso.symm

set_option maxHeartbeats 600000 in
/-- For a finite-dimensional graded-free DG `A`-module `X` (specifically `A.vertexProj i`) and
a vertex projective `Y = B.vertexProj j`, the right DG `B`-module underlying `X ⊠ Y`
satisfies `B.HasFiniteVertexCell`. -/
theorem hasFiniteVertexCell_dgExtModule_vertexProj_right
    (A B : FiniteDirectedDGA R) (i : Fin A.numVertices) (j : Fin B.numVertices) :
    B.HasFiniteVertexCell
      (tensorRestrictRight A.toDGA B.toDGA (dgExtModule (A.vertexProj i) (B.vertexProj j))) := by
  let idx := {α : Fin A.dim // A.basisSrc α = i}
  have hX_basis : ∀ x : A.vertexProjSubmodule i, x.1 = ∑ α : idx, A.basis.repr x.1 α.1 • A.basis α.1 := fun x ↦ by
    have hx := (A.basis.sum_repr x.1).symm
    have hkill : ∀ α : Fin A.dim, A.basisSrc α ≠ i → A.basis.repr x.1 α = 0 := fun α hα ↦ by
      have h1 : A.idem i * x.1 = x.1 := x.2
      have h2 := congrArg (fun z ↦ A.basis.repr z α) h1
      rw [← A.basis.sum_repr x.1, Finset.mul_sum] at h2
      have hmul : ∀ β : Fin A.dim,
          A.idem i * (A.basis.repr x.1 β • A.basis β) =
            if A.basisSrc β = i then A.basis.repr x.1 β • A.basis β else 0 := fun β ↦ by
        rw [mul_smul_comm]
        conv_lhs => rw [← A.basis_idem β]
        rw [← mul_assoc, ← mul_assoc, A.idem_mul]
        by_cases hbi : i = A.basisSrc β
        · subst hbi; simp only [↓reduceIte]; rw [A.basis_idem β]
        · have hbi' : A.basisSrc β ≠ i := Ne.symm hbi
          simp only [hbi, hbi', ↓reduceIte, zero_mul, smul_zero]
      simp_rw [hmul] at h2
      rw [map_sum, finsupp_sum_applyC, Finset.sum_eq_single α] at h2
      · simp only [hα, ↓reduceIte, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
        rw [A.basis.sum_repr] at h2
        exact h2.symm
      · intro β _ hβα
        by_cases hβ : A.basisSrc β = i
        · simp [hβ, hβα.symm]
        · simp [hβ]
      · intro hnot; exact absurd (Finset.mem_univ α) hnot
    calc x.1 = ∑ α : Fin A.dim, A.basis.repr x.1 α • A.basis α := hx
      _ = ∑ α ∈ Finset.univ.filter (fun α : Fin A.dim ↦ A.basisSrc α = i),
            A.basis.repr x.1 α • A.basis α := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun α _ hnot ↦ ?_
          rw [Finset.mem_filter] at hnot
          have hne : A.basisSrc α ≠ i := fun h ↦ hnot ⟨Finset.mem_univ α, h⟩
          rw [hkill α hne, zero_smul]
      _ = ∑ α : idx, A.basis.repr x.1 α.1 • A.basis α.1 :=
          (Finset.sum_subtype (Finset.univ.filter fun α : Fin A.dim ↦ A.basisSrc α = i)
            (fun α ↦ by simp) (fun α ↦ A.basis.repr x.1 α • A.basis α))
  -- Coordinate projection onto degree `q` on `A.vertexProj i`.
  let projDeg (q : ℤ) : (A.vertexProj i).M →ₗ[R] (A.vertexProj i).M :=
    ((A.vertexProj i).grading q).subtype.comp
      ((DirectSum.component R ℤ (fun d ↦ (A.vertexProj i).grading d) q).comp
        (DirectSum.decomposeLinearEquiv (A.vertexProj i).grading).toLinearMap)
  have hprojDeg_of_mem : ∀ {q r : ℤ} {x : (A.vertexProj i).M}, x ∈ (A.vertexProj i).grading r →
      projDeg q x = if q = r then x else 0 := fun {q r x} hx ↦ by
    change ((DirectSum.decomposeLinearEquiv (A.vertexProj i).grading x q : (A.vertexProj i).grading q) :
      (A.vertexProj i).M) = _
    by_cases h : q = r
    · subst h; simp only [↓reduceIte]
      exact DirectSum.decompose_of_mem_same (A.vertexProj i).grading hx
    · simp only [h, ↓reduceIte]
      exact DirectSum.decompose_of_mem_ne (A.vertexProj i).grading hx (Ne.symm h)
  let lo : ℤ := A.minDeg
  let hi : ℤ := A.maxDeg
  have hX_supp : ∀ (q : ℤ) (x : (A.vertexProj i).M), x ∈ (A.vertexProj i).grading q →
      q < lo ∨ hi < q → x = 0 := fun q x hx hq ↦ by
    apply Subtype.ext
    have hx' : x.1 ∈ A.toDGA.grading q := hx
    rcases hq with hlt | hgt
    · exact A.eq_zero_of_mem_grading_of_lt_minDeg hlt hx'
    · exact A.eq_zero_of_mem_grading_of_maxDeg_lt hgt hx'
  have hsum_proj : ∀ x : (A.vertexProj i).M, x = ∑ q ∈ Finset.Icc lo hi, projDeg q x := fun x ↦ by
    induction x using DirectSum.Decomposition.inductionOn (A.vertexProj i).grading with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finset.sum_add_distrib, ← hu, ← hv]
    | @homogeneous r u =>
      by_cases hr : r ∈ Finset.Icc lo hi
      · rw [Finset.sum_eq_single r]
        · simp [hprojDeg_of_mem u.2]
        · intro q _ hqr; simp [hprojDeg_of_mem u.2, hqr]
        · intro hnot; exact absurd hr hnot
      · have h0 : u.1 = 0 := hX_supp r u.1 u.2 (by rw [Finset.mem_Icc] at hr; omega)
        rw [h0]; simp
  let projGe (p : ℤ) : (A.vertexProj i).M →ₗ[R] (A.vertexProj i).M :=
    ∑ q ∈ Finset.Icc p hi, projDeg q
  have hprojGe_hom : ∀ (p r : ℤ) (x : (A.vertexProj i).M), x ∈ (A.vertexProj i).grading r →
      projGe p x = if p ≤ r then x else 0 := fun p r x hx ↦ by
    simp only [projGe, LinearMap.sum_apply]
    by_cases hpr : p ≤ r
    · simp only [hpr, ↓reduceIte]
      by_cases hrhi : r ≤ hi
      · rw [Finset.sum_eq_single r]
        · simp [hprojDeg_of_mem hx]
        · intro q _ hqr; simp [hprojDeg_of_mem hx, hqr]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hpr, hrhi⟩) hnot
      · have h0 : x = 0 := hX_supp r x hx (Or.inr (by omega))
        rw [h0]; simp
    · simp only [hpr, ↓reduceIte]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [hprojDeg_of_mem hx]
      have hne : q ≠ r := by have := (Finset.mem_Icc.mp hq).1; omega
      simp [hne]
  have hprojGe_idem : ∀ (p : ℤ) (x : (A.vertexProj i).M), projGe p (projGe p x) = projGe p x := fun p x ↦ by
    induction x using DirectSum.Decomposition.inductionOn (A.vertexProj i).grading with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | @homogeneous r u =>
      rw [hprojGe_hom p r u.1 u.2]
      by_cases hpr : p ≤ r
      · simp [hpr, hprojGe_hom p r u.1 u.2]
      · simp [hpr]
  -- Define `πGe p` directly on `(A.vertexProj i).M ⊗[R] (B.vertexProj j).M`.
  let V := tensorRestrictRight A.toDGA B.toDGA (dgExtModule (A.vertexProj i) (B.vertexProj j))
  let πGe (p : ℤ) : ((A.vertexProj i).M ⊗[R] (B.vertexProj j).M) →ₗ[R]
      ((A.vertexProj i).M ⊗[R] (B.vertexProj j).M) :=
    TensorProduct.map (projGe p) LinearMap.id
  have hπGe_idem : ∀ (p : ℤ) (z : (A.vertexProj i).M ⊗[R] (B.vertexProj j).M),
      πGe p (πGe p z) = πGe p z := fun p z ↦ by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul x y =>
      change (projGe p (projGe p x)) ⊗ₜ[R] y = (projGe p x) ⊗ₜ[R] y
      rw [hprojGe_idem]
  have hV_smul_zero : ∀ (b : MulOpposite B.toDGA.A),
      @HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) b 0 = 0 := fun b ↦
    V.rmodule.smul_zero b
  have hV_smul_add : ∀ (b : MulOpposite B.toDGA.A) (u v : V.M),
      @HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) b (u + v) =
        @HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) b u +
        @HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) b v := fun b u v ↦
    V.rmodule.smul_add b u v
  have hact_tmul : ∀ (b : B.toDGA.A) (x : (A.vertexProj i).M) (y : (B.vertexProj j).M),
      @HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) (MulOpposite.op b) (x ⊗ₜ[R] y) =
        x ⊗ₜ[R] (MulOpposite.op b • y) := fun b x y ↦ by
    induction y using DirectSum.Decomposition.inductionOn (B.vertexProj j).grading with
    | zero =>
      rw [TensorProduct.tmul_zero, smul_zero, TensorProduct.tmul_zero]
      exact hV_smul_zero (MulOpposite.op b)
    | add u v hu hv =>
      rw [TensorProduct.tmul_add, smul_add, TensorProduct.tmul_add]
      exact (hV_smul_add (MulOpposite.op b) (x ⊗ₜ[R] u) (x ⊗ₜ[R] v)).trans (congrArg₂ (· + ·) hu hv)
    | @homogeneous q y =>
      have h1 : (1 : A.toDGA.A) ∈ A.toDGA.grading 0 := SetLike.one_mem_graded A.toDGA.grading
      change dgExtAct (A.vertexProj i) (B.vertexProj j)
        (GradedTensorProduct.of R A.toDGA.grading B.toDGA.grading ((1 : A.toDGA.A) ⊗ₜ[R] b))
        (x ⊗ₜ[R] y.1) = _
      rw [dgExtAct_tmul (A.vertexProj i) (B.vertexProj j) ⟨1, h1⟩ b x y, zero_mul, Int.negOnePow_zero,
        Units.val_one, one_zsmul, MulOpposite.op_one, one_smul]
  have hπGe_smul : ∀ (p : ℤ) (z : (A.vertexProj i).M ⊗[R] (B.vertexProj j).M) (b : B.toDGA.A),
      πGe p (@HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) (MulOpposite.op b) z) =
        @HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) (MulOpposite.op b) (πGe p z) := fun p z b ↦ by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv =>
      have h1 := hV_smul_add (MulOpposite.op b) u v
      have h2 := hV_smul_add (MulOpposite.op b) (πGe p u) (πGe p v)
      have h3 : πGe p (@HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) (MulOpposite.op b) (u + v)) =
          πGe p (@HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) (MulOpposite.op b) u) +
          πGe p (@HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) (MulOpposite.op b) v) :=
        (congrArg (πGe p) h1).trans (map_add (πGe p) _ _)
      have h4 : @HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) (MulOpposite.op b) (πGe p u) +
          @HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) (MulOpposite.op b) (πGe p v) =
          @HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) (MulOpposite.op b) (πGe p (u + v)) :=
        h2.symm.trans (congrArg _ (map_add (πGe p) u v).symm)
      exact h3.trans ((congrArg₂ (· + ·) hu hv).trans h4)
    | tmul x y =>
      rw [hact_tmul b x y]
      change projGe p x ⊗ₜ[R] (MulOpposite.op b • y) =
        @HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) (MulOpposite.op b) (projGe p x ⊗ₜ[R] y)
      rw [hact_tmul b (projGe p x) y]
  have hπGe_d : ∀ (p : ℤ) (z : (A.vertexProj i).M ⊗[R] (B.vertexProj j).M),
      πGe p (dgExtDifferential (A.vertexProj i) (B.vertexProj j) (πGe p z)) =
        dgExtDifferential (A.vertexProj i) (B.vertexProj j) (πGe p z) := fun p z ↦ by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | tmul x y =>
      induction x using DirectSum.Decomposition.inductionOn (A.vertexProj i).grading with
      | zero => simp [πGe]
      | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, map_add, hu, hv]
      | @homogeneous r u =>
        change πGe p (dgExtDifferential (A.vertexProj i) (B.vertexProj j) (projGe p u.1 ⊗ₜ[R] y)) =
          dgExtDifferential (A.vertexProj i) (B.vertexProj j) (projGe p u.1 ⊗ₜ[R] y)
        rw [hprojGe_hom p r u.1 u.2]
        by_cases hpr : p ≤ r
        · simp only [hpr, ↓reduceIte]
          rw [dgExtDifferential_tmul (A.vertexProj i) (B.vertexProj j) r u y, map_add, map_zsmul]
          change projGe p ((A.vertexProj i).d u.1) ⊗ₜ[R] y +
              (r.negOnePow : ℤ) • (projGe p u.1 ⊗ₜ[R] (B.vertexProj j).d y) = _
          rw [hprojGe_hom p (r + 1) ((A.vertexProj i).d u.1) ((A.vertexProj i).d_mem r u.1 u.2),
            hprojGe_hom p r u.1 u.2]
          have hpr1 : p ≤ r + 1 := by omega
          simp [hpr, hpr1]
        · simp only [hpr, ↓reduceIte, TensorProduct.zero_tmul, map_zero]
  have hπGe_gr : ∀ (p n : ℤ) (z : (A.vertexProj i).M ⊗[R] (B.vertexProj j).M),
      z ∈ dgExtGrading (A.vertexProj i) (B.vertexProj j) n →
        πGe p z ∈ dgExtGrading (A.vertexProj i) (B.vertexProj j) n := fun p n z hz ↦ by
    refine Submodule.span_induction (p := fun w _ ↦ πGe p w ∈ dgExtGrading (A.vertexProj i) (B.vertexProj j) n)
      ?_ (by rw [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz
    rintro _ ⟨r, q, x, y, hx, hy, hrq, rfl⟩
    change projGe p x ⊗ₜ[R] y ∈ dgExtGrading (A.vertexProj i) (B.vertexProj j) n
    rw [hprojGe_hom p r x hx]
    by_cases hpr : p ≤ r
    · simp only [hpr, ↓reduceIte]; rw [← hrq]
      exact dgExtTmul_mem (A.vertexProj i) (B.vertexProj j) hx hy
    · simp only [hpr, ↓reduceIte, TensorProduct.zero_tmul]; exact zero_mem _
  -- Build the filtered DG right `B`-module `F p` on carrier `LinearMap.range (πGe p)`.
  let F (p : ℤ) : DifferentialGradedModule.{0, 0, 0} B.toDGA :=
    let S := LinearMap.range (πGe p)
    have hmem_iff : ∀ z : (A.vertexProj i).M ⊗[R] (B.vertexProj j).M, z ∈ S ↔ πGe p z = z := fun z ↦
      ⟨by rintro ⟨w, rfl⟩; exact hπGe_idem p w, fun h ↦ ⟨z, h⟩⟩
    let rmod : Module (MulOpposite B.toDGA.A) S :=
      { smul := fun b z ↦ ⟨@HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) b z.1,
          (hmem_iff _).mpr (by
            rw [← MulOpposite.op_unop b, hπGe_smul, (hmem_iff _).mp z.2])⟩
        one_smul := fun z ↦ Subtype.ext (V.rmodule.one_smul z.1)
        mul_smul := fun b₁ b₂ z ↦ Subtype.ext (V.rmodule.mul_smul b₁ b₂ z.1)
        smul_zero := fun b ↦ Subtype.ext (hV_smul_zero b)
        smul_add := fun b z₁ z₂ ↦ Subtype.ext (hV_smul_add b z₁.1 z₂.1)
        add_smul := fun b₁ b₂ z ↦ Subtype.ext (V.rmodule.add_smul b₁ b₂ z.1)
        zero_smul := fun z ↦ Subtype.ext (V.rmodule.zero_smul z.1) }
    let gr (n : ℤ) : Submodule R S :=
      (dgExtGrading (A.vertexProj i) (B.vertexProj j) n).comap S.subtype
    let decMap (n : ℤ) : V.grading n →+ gr n :=
      { toFun := fun w ↦ ⟨⟨πGe p w.1, ⟨w.1, rfl⟩⟩, hπGe_gr p n w.1 w.2⟩
        map_zero' := Subtype.ext (Subtype.ext (map_zero (πGe p)))
        map_add' := fun a b ↦ Subtype.ext (Subtype.ext (map_add (πGe p) a.1 b.1)) }
    let _ : DirectSum.Decomposition V.grading := V.decomposition
    let decV : V.M ≃+ ⨁ n : ℤ, V.grading n := DirectSum.decomposeAddEquiv V.grading
    let dec : DirectSum.Decomposition gr :=
      { decompose' := fun z ↦ DirectSum.map decMap (decV z.1)
        left_inv := fun z ↦ by
          apply Subtype.ext
          have h1 : ∀ d : ⨁ n : ℤ, V.grading n,
              (DirectSum.coeAddMonoidHom gr (DirectSum.map decMap d)).1 =
                πGe p (DirectSum.coeAddMonoidHom V.grading d) := fun d ↦ by
            induction d using DirectSum.induction_on with
            | zero =>
              change (DirectSum.coeAddMonoidHom gr (DirectSum.map decMap 0)).1 =
                πGe p (DirectSum.coeAddMonoidHom V.grading 0)
              rw [map_zero, map_zero, map_zero]
              exact (map_zero (πGe p)).symm
            | of n w =>
              have hm : DirectSum.map decMap (DirectSum.of (fun m ↦ V.grading m) n w) =
                  DirectSum.of (fun m ↦ gr m) n (decMap n w) :=
                DirectSum.map_of decMap n w
              rw [hm, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]; rfl
            | add d₁ d₂ h₁ h₂ =>
              have hA : (DirectSum.coeAddMonoidHom gr (DirectSum.map decMap (d₁ + d₂))).1 =
                  (DirectSum.coeAddMonoidHom gr (DirectSum.map decMap d₁)).1 +
                  (DirectSum.coeAddMonoidHom gr (DirectSum.map decMap d₂)).1 := by
                rw [map_add, map_add]; rfl
              have hB : πGe p (DirectSum.coeAddMonoidHom V.grading (d₁ + d₂)) =
                  πGe p (DirectSum.coeAddMonoidHom V.grading d₁) +
                  πGe p (DirectSum.coeAddMonoidHom V.grading d₂) := by
                rw [map_add]; exact map_add (πGe p) _ _
              rw [hA, hB, h₁, h₂]
          rw [h1]
          have hinv : DirectSum.coeAddMonoidHom V.grading (decV z.1) = z.1 :=
            V.decomposition.left_inv z.1
          change πGe p (DirectSum.coeAddMonoidHom V.grading (decV z.1)) = z.1
          rw [hinv, (hmem_iff z.1).mp z.2]
        right_inv := fun d ↦ by
          induction d using DirectSum.induction_on with
          | zero =>
            change DirectSum.map decMap (decV (0 : V.M)) = 0
            rw [map_zero, map_zero]
          | add d₁ d₂ h₁ h₂ =>
            change DirectSum.map decMap (decV (DirectSum.coeAddMonoidHom gr (d₁ + d₂)).1) = d₁ + d₂
            have hadd : ((DirectSum.coeAddMonoidHom gr (d₁ + d₂)).1 : V.M) =
                ((DirectSum.coeAddMonoidHom gr d₁).1 : V.M) + ((DirectSum.coeAddMonoidHom gr d₂).1 : V.M) := by
              rw [map_add]; rfl
            calc DirectSum.map decMap (decV (DirectSum.coeAddMonoidHom gr (d₁ + d₂)).1)
                = DirectSum.map decMap (decV (((DirectSum.coeAddMonoidHom gr d₁).1 : V.M) +
                    ((DirectSum.coeAddMonoidHom gr d₂).1 : V.M))) := congrArg (fun u ↦ DirectSum.map decMap (decV u)) hadd
              _ = DirectSum.map decMap (decV (DirectSum.coeAddMonoidHom gr d₁).1 +
                    decV (DirectSum.coeAddMonoidHom gr d₂).1) := congrArg (DirectSum.map decMap) (map_add decV _ _)
              _ = DirectSum.map decMap (decV (DirectSum.coeAddMonoidHom gr d₁).1) +
                    DirectSum.map decMap (decV (DirectSum.coeAddMonoidHom gr d₂).1) := map_add (DirectSum.map decMap) _ _
              _ = d₁ + d₂ := congrArg₂ (· + ·) h₁ h₂
          | of n w =>
            apply DirectSum.ext; intro m
            rw [DirectSum.coeAddMonoidHom_of]
            change (⟨⟨πGe p (decV w.1.1 m : V.M), _⟩, _⟩ : gr m) = _
            by_cases hmn : m = n
            · subst hmn
              rw [DirectSum.of_eq_same]
              apply Subtype.ext; apply Subtype.ext
              have hw : w.1.1 ∈ V.grading m := w.2
              have hsame : (decV w.1.1 m : V.M) = w.1.1 :=
                DirectSum.decompose_of_mem_same V.grading hw
              change πGe p (decV w.1.1 m : V.M) = w.1.1
              rw [hsame, (hmem_iff w.1.1).mp w.1.2]
            · rw [DirectSum.of_eq_of_ne n m _ hmn]
              apply Subtype.ext; apply Subtype.ext
              have hw : w.1.1 ∈ V.grading n := w.2
              have hne : (decV w.1.1 m : V.M) = 0 :=
                DirectSum.decompose_of_mem_ne V.grading hw (Ne.symm hmn)
              change πGe p (decV w.1.1 m : V.M) = 0
              rw [hne]; exact map_zero (πGe p) }
    { M := S
      rmodule := rmod
      isScalarTower := ⟨fun r b z ↦ Subtype.ext (V.isScalarTower.smul_assoc r b z.1)⟩
      grading := gr
      decomposition := dec
      smul_mem := fun n m z b hz hb ↦ V.smul_mem n m z.1 b hz hb
      d :=
        { toFun := fun z ↦ ⟨dgExtDifferential (A.vertexProj i) (B.vertexProj j) z.1,
            (hmem_iff _).mpr (by
              have hz := (hmem_iff z.1).mp z.2
              conv_lhs => rw [← hz]
              conv_rhs => rw [← hz]
              exact hπGe_d p z.1)⟩
          map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add _ z₁.1 z₂.1)
          map_smul' := fun r z ↦ Subtype.ext (map_smul _ r z.1) }
      d_comp_d := LinearMap.ext fun z ↦ Subtype.ext (LinearMap.congr_fun V.d_comp_d z.1)
      d_mem := fun n z hz ↦ V.d_mem n z.1 hz
      leibniz := fun n m z b hz hb ↦ Subtype.ext (V.leibniz n m z.1 b hz hb) }
  -- Helper: `F p` has `HasFiniteVertexCell` for all `p` by descending induction from `hi + 1`!
  have hF_cell : ∀ n : ℕ, B.HasFiniteVertexCell (F (hi + 1 - (n : ℤ))) := by
    intro n
    induction n with
    | zero =>
      refine FiniteDirectedDGA.HasFiniteVertexCell.of_subsingleton ⟨fun a b ↦ ?_⟩
      apply Subtype.ext
      have h0 : ∀ z : (A.vertexProj i).M ⊗[R] (B.vertexProj j).M, πGe (hi + 1 - 0) z = 0 := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, hu, hv, add_zero]
        | tmul x y =>
          change projGe (hi + 1 - 0) x ⊗ₜ[R] y = 0
          have hx0 : projGe (hi + 1 - 0) x = 0 := by
            simp only [projGe, LinearMap.sum_apply]
            have hemp : Finset.Icc (hi + 1 - 0) hi = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hemp, Finset.sum_empty]
          rw [hx0, TensorProduct.zero_tmul]
      rcases a with ⟨_, ⟨za, rfl⟩⟩; rcases b with ⟨_, ⟨zb, rfl⟩⟩
      change πGe (hi + 1 - 0) za = πGe (hi + 1 - 0) zb
      rw [h0 za, h0 zb]
    | succ n ih =>
      set p : ℤ := hi + 1 - ((n + 1 : ℕ) : ℤ)
      have hp1 : p + 1 = hi + 1 - (n : ℤ) := by omega
      let idxP := {α : Fin A.dim // A.basisSrc α = i ∧ A.basisDeg α = p}
      let eqP : idxP ≃ Fin (Fintype.card idxP) := Fintype.equivFin idxP
      let Qp : DifferentialGradedModule.{0, 0, 0} B.toDGA :=
        directSumObj (fun _ : Fin (Fintype.card idxP) ↦ DifferentialGradedModule.shift (B.vertexProj j) (-p))
      have hQp_cell : B.HasFiniteVertexCell Qp :=
        FiniteDirectedDGA.HasFiniteVertexCell.directSumFin fun _ ↦
          (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj j).shift (-p)
      let coordLin : ((A.vertexProj i).M ⊗[R] (B.vertexProj j).M) →ₗ[R]
          (⨁ _ : Fin (Fintype.card idxP), (B.vertexProj j).M) :=
        TensorProduct.lift
          { toFun := fun x ↦
              { toFun := fun y ↦
                  ∑ α : idxP, DirectSum.of (fun _ : Fin (Fintype.card idxP) ↦ (B.vertexProj j).M) (eqP α)
                    (A.basis.repr x.1 α.1 • y)
                map_add' := fun y₁ y₂ ↦ by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun α _ ↦ by rw [smul_add, map_add]
                map_smul' := fun r y ↦ by
                  rw [RingHom.id_apply, Finset.smul_sum]
                  refine Finset.sum_congr rfl fun α _ ↦ by
                    rw [smul_comm]
                    exact (DirectSum.lof R (Fin (Fintype.card idxP))
                      (fun _ ↦ (B.vertexProj j).M) (eqP α)).map_smul r _ }
            map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
              change ∑ α : idxP, DirectSum.of (fun _ : Fin (Fintype.card idxP) ↦ (B.vertexProj j).M) (eqP α)
                (A.basis.repr (x₁.1 + x₂.1) α.1 • y) =
                (∑ α : idxP, DirectSum.of (fun _ : Fin (Fintype.card idxP) ↦ (B.vertexProj j).M) (eqP α)
                  (A.basis.repr x₁.1 α.1 • y)) +
                (∑ α : idxP, DirectSum.of (fun _ : Fin (Fintype.card idxP) ↦ (B.vertexProj j).M) (eqP α)
                  (A.basis.repr x₂.1 α.1 • y))
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun α _ ↦ by rw [map_add, Finsupp.add_apply, add_smul, map_add]
            map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
              change ∑ α : idxP, DirectSum.of (fun _ : Fin (Fintype.card idxP) ↦ (B.vertexProj j).M) (eqP α)
                (A.basis.repr (r • x.1) α.1 • y) =
                r • ∑ α : idxP, DirectSum.of (fun _ : Fin (Fintype.card idxP) ↦ (B.vertexProj j).M) (eqP α)
                  (A.basis.repr x.1 α.1 • y)
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              have hrepr : A.basis.repr (r • x.1) α.1 = r * A.basis.repr x.1 α.1 := by
                rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
              rw [hrepr, mul_smul]
              exact (DirectSum.lof R (Fin (Fintype.card idxP))
                (fun _ ↦ (B.vertexProj j).M) (eqP α)).map_smul r _ }
      have hα_idem : ∀ α : idxP, A.idem i * A.basis α.1 = A.basis α.1 := fun α ↦ by
        have hbi := A.basis_idem α.1
        rw [α.2.1] at hbi
        conv_lhs => rw [← hbi]
        rw [← mul_assoc, ← mul_assoc, A.idem_self, hbi]
      let liftLin : (⨁ _ : Fin (Fintype.card idxP), (B.vertexProj j).M) →ₗ[R]
          ((A.vertexProj i).M ⊗[R] (B.vertexProj j).M) :=
        DirectSum.toModule R (Fin (Fintype.card idxP)) _ fun s ↦
          { toFun := fun y ↦ (⟨A.basis (eqP.symm s).1, hα_idem (eqP.symm s)⟩ : A.vertexProjSubmodule i) ⊗ₜ[R] y
            map_add' := fun y₁ y₂ ↦ TensorProduct.tmul_add _ _ _
            map_smul' := fun r y ↦ TensorProduct.tmul_smul r _ _ }
      have hlift_of : ∀ (s : Fin (Fintype.card idxP)) (y : (B.vertexProj j).M),
          liftLin (DirectSum.of (fun _ ↦ (B.vertexProj j).M) s y) =
            (⟨A.basis (eqP.symm s).1, hα_idem (eqP.symm s)⟩ : (A.vertexProj i).M) ⊗ₜ[R] y := fun s y ↦
        DirectSum.toModule_lof (R := R) (ι := Fin (Fintype.card idxP))
          (M := fun _ ↦ (B.vertexProj j).M) s y
      have hmem_idxP : ∀ s : Fin (Fintype.card idxP),
          (⟨A.basis (eqP.symm s).1, hα_idem (eqP.symm s)⟩ : (A.vertexProj i).M) ∈
            (A.vertexProj i).grading p := fun s ↦ by
        change A.basis (eqP.symm s).1 ∈ A.toDGA.grading p
        have hmem := A.basis_mem (eqP.symm s).1
        rw [(eqP.symm s).2.2] at hmem
        exact hmem
      have hπGe_lift : ∀ q : ⨁ _ : Fin (Fintype.card idxP), (B.vertexProj j).M,
          πGe p (liftLin q) = liftLin q := fun q ↦ by
        induction q using DirectSum.induction_on with
        | zero => simp
        | add u v hu hv => rw [map_add, map_add, hu, hv]
        | of s y =>
          rw [hlift_of s y]
          change projGe p ⟨A.basis (eqP.symm s).1, hα_idem (eqP.symm s)⟩ ⊗ₜ[R] y = _
          rw [hprojGe_hom p p _ (hmem_idxP s)]; simp only [le_refl, ↓reduceIte]; rfl
      have hπGe1_lift : ∀ q : ⨁ _ : Fin (Fintype.card idxP), (B.vertexProj j).M,
          πGe (p + 1) (liftLin q) = 0 := fun q ↦ by
        induction q using DirectSum.induction_on with
        | zero => simp
        | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
        | of s y =>
          rw [hlift_of s y]
          change projGe (p + 1) ⟨A.basis (eqP.symm s).1, hα_idem (eqP.symm s)⟩ ⊗ₜ[R] y = 0
          rw [hprojGe_hom (p + 1) p _ (hmem_idxP s)]
          have hnot : ¬ (p + 1 ≤ p) := by omega
          simp [hnot]
      have hcoord_lift : ∀ q : ⨁ _ : Fin (Fintype.card idxP), (B.vertexProj j).M,
          coordLin (liftLin q) = q := fun q ↦ by
        induction q using DirectSum.induction_on with
        | zero => simp
        | add u v hu hv => rw [map_add, map_add, hu, hv]
        | of s y =>
          rw [hlift_of s y]
          change ∑ α : idxP, DirectSum.of (fun _ : Fin (Fintype.card idxP) ↦ (B.vertexProj j).M) (eqP α)
            (A.basis.repr (A.basis (eqP.symm s).1) α.1 • y) =
            DirectSum.of (fun _ : Fin (Fintype.card idxP) ↦ (B.vertexProj j).M) s y
          rw [Finset.sum_eq_single (eqP.symm s)]
          · simp [Equiv.apply_symm_apply]
          · intro α _ hαs
            have hne : α.1 ≠ (eqP.symm s).1 := fun h ↦ hαs (Subtype.ext h)
            rw [A.basis.repr_self, Finsupp.single_eq_of_ne hne, zero_smul, map_zero]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hcoord_πGe1 : ∀ z : (A.vertexProj i).M ⊗[R] (B.vertexProj j).M,
          coordLin (πGe (p + 1) z) = 0 := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
        | tmul x y =>
          induction x using DirectSum.Decomposition.inductionOn (A.vertexProj i).grading with
          | zero => simp [πGe]
          | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, hu, hv, add_zero]
          | @homogeneous r u =>
            change coordLin (projGe (p + 1) u.1 ⊗ₜ[R] y) = 0
            rw [hprojGe_hom (p + 1) r u.1 u.2]
            by_cases hr : p + 1 ≤ r
            · simp only [hr, ↓reduceIte]
              change ∑ α : idxP, DirectSum.of (fun _ ↦ (B.vertexProj j).M) (eqP α)
                (A.basis.repr u.1.1 α.1 • y) = 0
              refine Finset.sum_eq_zero fun α _ ↦ ?_
              have h0 : A.basis.repr u.1.1 α.1 = 0 := by
                by_contra hne
                have hdeg := (A.mem_grading_iff_basis r u.1.1).mp u.2 α.1 hne
                have := α.2.2; omega
              rw [h0, zero_smul, map_zero]
            · simp only [hr, ↓reduceIte, TensorProduct.zero_tmul, map_zero]
      have hsplit_V : ∀ z : (A.vertexProj i).M ⊗[R] (B.vertexProj j).M,
          πGe p z = πGe (p + 1) z + liftLin (coordLin z) := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]; abel
        | tmul x y =>
          have hα_idx : ∀ α : idx, A.idem i * A.basis α.1 = A.basis α.1 := fun α ↦ by
            have hbi := A.basis_idem α.1
            rw [α.2] at hbi
            conv_lhs => rw [← hbi]
            rw [← mul_assoc, ← mul_assoc, A.idem_self, hbi]
          let elemIdx (α : idx) : (A.vertexProj i).M := ⟨A.basis α.1, hα_idx α⟩
          let elemIdxP (α : idxP) : (A.vertexProj i).M := ⟨A.basis α.1, hα_idem α⟩
          have hx : projGe p x = projGe (p + 1) x +
              ∑ α : idxP, A.basis.repr x.1 α.1 • elemIdxP α := by
            have hxb : x = ∑ α : idx, A.basis.repr x.1 α.1 • elemIdx α := by
              apply Subtype.ext
              have hcoe := map_sum (A.vertexProjSubmodule i).subtype
                (fun α : idx ↦ A.basis.repr x.1 α.1 • elemIdx α) Finset.univ
              exact (hX_basis x).trans hcoe.symm
            rw [congrArg (projGe p) hxb, congrArg (projGe (p + 1)) hxb, map_sum, map_sum]
            have hterm : ∀ α : idx,
                projGe p (A.basis.repr x.1 α.1 • elemIdx α) =
                projGe (p + 1) (A.basis.repr x.1 α.1 • elemIdx α) +
                  (if A.basisDeg α.1 = p then A.basis.repr x.1 α.1 • elemIdx α else 0) := by
              intro α
              rw [map_smul, map_smul, hprojGe_hom p (A.basisDeg α.1) _ (A.basis_mem α.1),
                hprojGe_hom (p + 1) (A.basisDeg α.1) _ (A.basis_mem α.1)]
              by_cases h1 : p + 1 ≤ A.basisDeg α.1
              · have h1p : p ≤ A.basisDeg α.1 := by omega
                have hne : A.basisDeg α.1 ≠ p := by omega
                simp [h1, h1p, hne]
              · by_cases h2 : A.basisDeg α.1 = p
                · simp [h2]
                · have hnp : ¬ (p ≤ A.basisDeg α.1) := by omega
                  simp [h1, h2, hnp]
            simp_rw [hterm, Finset.sum_add_distrib]
            congr 1
            rw [← Finset.sum_filter]
            symm
            refine Finset.sum_bij (fun (α : idxP) _ ↦ (⟨α.1, α.2.1⟩ : idx))
              (fun α _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.2.2⟩)
              (fun α₁ _ α₂ _ h ↦ Subtype.ext (congrArg (fun u : idx ↦ u.1) h))
              (fun β hβ ↦ ⟨⟨β.1, β.2, (Finset.mem_filter.mp hβ).2⟩, Finset.mem_univ _, rfl⟩)
              (fun α _ ↦ rfl)
          change projGe p x ⊗ₜ[R] y = projGe (p + 1) x ⊗ₜ[R] y + liftLin (coordLin (x ⊗ₜ[R] y))
          rw [hx, TensorProduct.add_tmul]
          congr 1
          change (∑ α : idxP, A.basis.repr x.1 α.1 • elemIdxP α) ⊗ₜ[R] y =
            liftLin (∑ α : idxP, DirectSum.of (fun _ ↦ (B.vertexProj j).M) (eqP α) (A.basis.repr x.1 α.1 • y))
          rw [TensorProduct.sum_tmul, map_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [hlift_of (eqP α), Equiv.symm_apply_apply, TensorProduct.smul_tmul]
          rfl
      have hπGe_sub : ∀ z : (A.vertexProj i).M ⊗[R] (B.vertexProj j).M,
          πGe p (πGe (p + 1) z) = πGe (p + 1) z := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, map_add, hu, hv]
        | tmul x y =>
          induction x using DirectSum.Decomposition.inductionOn (A.vertexProj i).grading with
          | zero => simp [πGe]
          | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
          | @homogeneous r u =>
            change projGe p (projGe (p + 1) u.1) ⊗ₜ[R] y = projGe (p + 1) u.1 ⊗ₜ[R] y
            rw [hprojGe_hom (p + 1) r u.1 u.2]
            by_cases hr : p + 1 ≤ r
            · have hpr : p ≤ r := by omega
              simp [hr, hpr, hprojGe_hom p r u.1 u.2]
            · simp [hr]
      let eSplit : (F p).M ≃ₗ[R] (F (p + 1)).M × Qp.M :=
        LinearEquiv.ofLinearMap
          { toFun := fun z ↦ (⟨πGe (p + 1) z.1, ⟨z.1, rfl⟩⟩, coordLin z.1)
            map_add' := fun z₁ z₂ ↦ Prod.ext (Subtype.ext (map_add _ z₁.1 z₂.1)) (map_add _ z₁.1 z₂.1)
            map_smul' := fun r z ↦ Prod.ext (Subtype.ext (map_smul _ r z.1)) (map_smul _ r z.1) }
          { toFun := fun w ↦ ⟨w.1.1 + liftLin w.2, by
              rcases w.1 with ⟨_, ⟨z₁, rfl⟩⟩
              exact ⟨πGe (p + 1) z₁ + liftLin w.2, by rw [map_add, hπGe_sub, hπGe_lift]⟩⟩
            map_add' := fun w₁ w₂ ↦ Subtype.ext (by
              change (w₁.1.1 + w₂.1.1) + liftLin (w₁.2 + w₂.2) = (w₁.1.1 + liftLin w₁.2) + (w₂.1.1 + liftLin w₂.2)
              rw [map_add]; abel)
            map_smul' := fun r w ↦ Subtype.ext (by
              change (r • w.1.1) + liftLin (r • w.2) = r • (w.1.1 + liftLin w.2)
              rw [map_smul, smul_add]) }
          (LinearMap.ext fun w ↦ by
            rcases w with ⟨⟨u, ⟨z₁, rfl⟩⟩, q⟩
            apply Prod.ext
            · apply Subtype.ext
              change πGe (p + 1) (πGe (p + 1) z₁ + liftLin q) = πGe (p + 1) z₁
              rw [map_add, hπGe_idem, hπGe1_lift, add_zero]
            · change coordLin (πGe (p + 1) z₁ + liftLin q) = q
              rw [map_add, hcoord_πGe1, hcoord_lift, zero_add])
          (LinearMap.ext fun z ↦ by
            rcases z with ⟨_, ⟨z₀, rfl⟩⟩
            apply Subtype.ext
            change πGe (p + 1) (πGe p z₀) + liftLin (coordLin (πGe p z₀)) = πGe p z₀
            have h1 := hsplit_V (πGe p z₀)
            rw [hπGe_idem] at h1
            exact h1.symm)
      let _ := (F p).rmodule
      let _ := (F (p + 1)).rmodule
      let _ := Qp.rmodule
      have he_smul : ∀ (z : (F p).M) (b : B.toDGA.A),
          eSplit (MulOpposite.op b • z) = (MulOpposite.op b • (eSplit z).1, MulOpposite.op b • (eSplit z).2) := by
        intro z b
        apply Prod.ext
        · apply Subtype.ext
          exact hπGe_smul (p + 1) z.1 b
        · rcases z with ⟨z1, hz1⟩
          change coordLin (@HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) (MulOpposite.op b) z1) =
            @HSMul.hSMul _ Qp.M Qp.M (@instHSMul _ _ Qp.rmodule.toSMul) (MulOpposite.op b) (coordLin z1)
          clear hz1
          induction z1 using TensorProduct.inductionOn with
          | add u v hu hv =>
            have h1 := hV_smul_add (MulOpposite.op b) u v
            have h3 : coordLin (@HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) (MulOpposite.op b) (u + v)) =
                coordLin (@HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) (MulOpposite.op b) u) +
                coordLin (@HSMul.hSMul _ V.M V.M (@instHSMul _ _ V.rmodule.toSMul) (MulOpposite.op b) v) :=
              (congrArg coordLin h1).trans (map_add coordLin _ _)
            have h4 : MulOpposite.op b • coordLin u + MulOpposite.op b • coordLin v =
                MulOpposite.op b • coordLin (u + v) := by
              rw [map_add coordLin u v, smul_add]
            exact h3.trans ((congrArg₂ (· + ·) hu hv).trans h4)
          | tmul x y =>
            rw [hact_tmul b x y]
            change ∑ α : idxP, DirectSum.of (fun _ ↦ (B.vertexProj j).M) (eqP α)
                (A.basis.repr x.1 α.1 • (MulOpposite.op b • y)) =
              MulOpposite.op b •
                ∑ α : idxP, DirectSum.of (fun _ ↦ (B.vertexProj j).M) (eqP α) (A.basis.repr x.1 α.1 • y)
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            apply DirectSum.ext; intro s
            change DirectSum.of (fun _ ↦ (B.vertexProj j).M) (eqP α)
                (A.basis.repr x.1 α.1 • (MulOpposite.op b • y)) s =
              MulOpposite.op b • (DirectSum.of (fun _ ↦ (B.vertexProj j).M) (eqP α) (A.basis.repr x.1 α.1 • y) s)
            by_cases hs : s = eqP α
            · subst hs; rw [DirectSum.of_eq_same, DirectSum.of_eq_same, smul_comm]
            · rw [DirectSum.of_eq_of_ne _ _ _ hs, DirectSum.of_eq_of_ne _ _ _ hs, smul_zero]
      have hcoord_gr : ∀ (m : ℤ) (z : (A.vertexProj i).M ⊗[R] (B.vertexProj j).M),
          z ∈ dgExtGrading (A.vertexProj i) (B.vertexProj j) m → coordLin z ∈ Qp.grading m := fun m z hz ↦ by
        refine Submodule.span_induction (p := fun w _ ↦ coordLin w ∈ Qp.grading m)
          ?_ (by rw [map_zero]; exact zero_mem _)
          (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
          (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz
        rintro _ ⟨r, q, x, y, hx, hy, hrq, rfl⟩
        intro s
        change (∑ α : idxP, DirectSum.of (fun _ ↦ (B.vertexProj j).M) (eqP α) (A.basis.repr x.1 α.1 • y)) s ∈
          (B.vertexProj j).grading (m + (-p))
        rw [DirectSum.sum_apply, Finset.sum_eq_single (eqP.symm s)]
        · rw [Equiv.apply_symm_apply, DirectSum.of_eq_same]
          by_cases h0 : A.basis.repr x.1 (eqP.symm s).1 = 0
          · rw [h0, zero_smul]; exact zero_mem _
          · have hdeg := (A.mem_grading_iff_basis r x.1).mp hx (eqP.symm s).1 h0
            have hdp : r = p := hdeg.symm.trans (eqP.symm s).2.2
            rw [show m + (-p) = q by omega]
            exact Submodule.smul_mem _ _ hy
        · intro α _ hαs
          have hne : s ≠ eqP α := fun h ↦ hαs (by rw [h, Equiv.symm_apply_apply])
          rw [DirectSum.of_eq_of_ne _ _ _ hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hlift_gr : ∀ (m : ℤ) (q : ⨁ _ : Fin (Fintype.card idxP), (B.vertexProj j).M),
          q ∈ Qp.grading m → liftLin q ∈ dgExtGrading (A.vertexProj i) (B.vertexProj j) m := fun m q hq ↦ by
        have hqsum : q = ∑ s : Fin (Fintype.card idxP),
            DirectSum.of (fun _ : Fin (Fintype.card idxP) ↦ (B.vertexProj j).M) s (q s) := by
          apply DirectSum.ext; intro s
          rw [DirectSum.sum_apply, Finset.sum_eq_single s]
          · exact (@DirectSum.of_eq_same (Fin (Fintype.card idxP)) (fun _ ↦ (B.vertexProj j).M) _ _ s (q s)).symm
          · intro t _ hts; exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hts)
          · intro hnot; exact absurd (Finset.mem_univ s) hnot
        rw [hqsum, map_sum]
        refine Submodule.sum_mem _ fun s _ ↦ ?_
        rw [hlift_of s (q s)]
        have hmemY : q s ∈ (B.vertexProj j).grading (m + (-p)) := hq s
        have h := dgExtTmul_mem (A.vertexProj i) (B.vertexProj j) (hmem_idxP s) hmemY
        exact (show p + (m + -p) = m by omega) ▸ h
      have he_gr : ∀ (m : ℤ) (z : (F p).M),
          z ∈ (F p).grading m ↔ (eSplit z).1 ∈ (F (p + 1)).grading m ∧ (eSplit z).2 ∈ Qp.grading m := by
        intro m z
        constructor
        · intro hz
          exact ⟨hπGe_gr (p + 1) m z.1 hz, hcoord_gr m z.1 hz⟩
        · rintro ⟨h1, h2⟩
          have hz := (eSplit.symm_apply_apply z).symm
          change z.1 ∈ dgExtGrading (A.vertexProj i) (B.vertexProj j) m
          rw [congrArg Subtype.val hz]
          exact Submodule.add_mem _ h1 (hlift_gr m _ h2)
      have he_dU : ∀ u : (F (p + 1)).M, eSplit ((F p).d (eSplit.symm (u, 0))) = ((F (p + 1)).d u, 0) := by
        intro u
        rcases u with ⟨_, ⟨z₁, rfl⟩⟩
        apply Prod.ext
        · apply Subtype.ext
          change πGe (p + 1) (dgExtDifferential (A.vertexProj i) (B.vertexProj j) (πGe (p + 1) z₁ + liftLin 0)) =
            dgExtDifferential (A.vertexProj i) (B.vertexProj j) (πGe (p + 1) z₁)
          rw [map_zero, add_zero, hπGe_d]
        · change coordLin (dgExtDifferential (A.vertexProj i) (B.vertexProj j) (πGe (p + 1) z₁ + liftLin 0)) = 0
          rw [map_zero, add_zero, ← hπGe_d (p + 1) z₁, hcoord_πGe1]
      have he_dQ : ∀ q : Qp.M, (eSplit ((F p).d (eSplit.symm (0, q)))).2 = Qp.d q := by
        intro q
        change coordLin (dgExtDifferential (A.vertexProj i) (B.vertexProj j) (0 + liftLin q)) = Qp.d q
        rw [zero_add]
        induction q using DirectSum.induction_on with
        | zero => simp
        | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
        | of s y =>
          let x0 : (A.vertexProj i).M := ⟨A.basis (eqP.symm s).1, hα_idem (eqP.symm s)⟩
          have hx0 : x0 ∈ (A.vertexProj i).grading p := hmem_idxP s
          have hdX_mem : (A.vertexProj i).d x0 ∈ (A.vertexProj i).grading (p + 1) :=
            (A.vertexProj i).d_mem p x0 hx0
          change coordLin (dgExtDifferential (A.vertexProj i) (B.vertexProj j)
              (liftLin (DirectSum.of (fun _ ↦ (B.vertexProj j).M) s y))) =
            directSumD (fun _ : Fin (Fintype.card idxP) ↦ (B.vertexProj j).shift (-p))
              (DirectSum.of (fun _ ↦ (B.vertexProj j).M) s y)
          rw [hlift_of s y]
          change coordLin (dgExtDifferential (A.vertexProj i) (B.vertexProj j) (x0 ⊗ₜ[R] y)) =
            directSumD (fun _ : Fin (Fintype.card idxP) ↦ (B.vertexProj j).shift (-p))
              (DirectSum.of (fun _ ↦ (B.vertexProj j).M) s y)
          rw [dgExtDifferential_tmul (A.vertexProj i) (B.vertexProj j) p ⟨x0, hx0⟩ y,
            map_add, map_zsmul]
          have hds : directSumD (fun _ : Fin (Fintype.card idxP) ↦ (B.vertexProj j).shift (-p))
              (DirectSum.of (fun _ ↦ (B.vertexProj j).M) s y) =
            DirectSum.of (fun _ ↦ (B.vertexProj j).M) s (((-p).negOnePow : ℤ) • (B.vertexProj j).d y) :=
            directSumD_of (fun _ : Fin (Fintype.card idxP) ↦ (B.vertexProj j).shift (-p)) s y
          rw [hds]
          have hkill1 : coordLin ((A.vertexProj i).d x0 ⊗ₜ[R] y) = 0 := by
            have h1 := hcoord_πGe1 ((A.vertexProj i).d x0 ⊗ₜ[R] y)
            change coordLin (projGe (p + 1) ((A.vertexProj i).d x0) ⊗ₜ[R] y) = 0 at h1
            simpa [hprojGe_hom (p + 1) (p + 1) _ hdX_mem] using h1
          rw [hkill1, zero_add]
          have hc2 := hcoord_lift (DirectSum.of (fun _ : Fin (Fintype.card idxP) ↦ (B.vertexProj j).M) s ((B.vertexProj j).d y))
          rw [hlift_of s ((B.vertexProj j).d y)] at hc2
          have hc2' : coordLin (x0 ⊗ₜ[R] (B.vertexProj j).d y) =
              DirectSum.of (fun _ ↦ (B.vertexProj j).M) s ((B.vertexProj j).d y) := hc2
          change (p.negOnePow : ℤ) • coordLin (x0 ⊗ₜ[R] (B.vertexProj j).d y) = _
          rw [hc2']
          change (p.negOnePow : ℤ) • DirectSum.of (fun _ ↦ (B.vertexProj j).M) s ((B.vertexProj j).d y) =
            DirectSum.of (fun _ ↦ (B.vertexProj j).M) s (((-p).negOnePow : ℤ) • (B.vertexProj j).d y)
          rw [Int.negOnePow_neg, ← map_zsmul]
      have hU : B.HasFiniteVertexCell (F (p + 1)) := hp1 ▸ ih
      exact hasFiniteVertexCell_of_gradedSplitSES hU hQp_cell eSplit he_smul he_gr he_dU he_dQ
  have hlo : lo ≤ hi + 1 := by
    by_cases hdim : A.dim = 0
    · simp [lo, hi, FiniteDirectedDGA.minDeg, FiniteDirectedDGA.maxDeg, hdim]
    · have : 0 < A.dim := Nat.pos_of_ne_zero hdim
      have h0 := A.minDeg_le_basisDeg ⟨0, this⟩
      have h1 := A.basisDeg_le_maxDeg ⟨0, this⟩
      omega
  set N : ℕ := (hi + 1 - lo).toNat
  have hN : hi + 1 - (N : ℤ) = lo := by omega
  have hπlo : ∀ z : (A.vertexProj i).M ⊗[R] (B.vertexProj j).M, πGe lo z = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, hu, hv]
    | tmul x y =>
      change projGe lo x ⊗ₜ[R] y = x ⊗ₜ[R] y
      have hpx : projGe lo x = x := by
        simp only [projGe, LinearMap.sum_apply]; exact (hsum_proj x).symm
      rw [hpx]
  let eIso : F lo ≅ V :=
    { hom :=
        { toFun := (LinearMap.range (πGe lo)).subtype
          map_smul := fun _ _ ↦ rfl
          map_grading := fun _ _ h ↦ h
          map_d := rfl }
      inv :=
        { toFun :=
            { toFun := fun z ↦ ⟨z, ⟨z, hπlo z⟩⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          map_smul := fun _ _ ↦ rfl
          map_grading := fun _ _ h ↦ h
          map_d := rfl }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl) }
  exact (hN ▸ hF_cell N).iso eIso

/-- **Enveloping-to-right cell restriction**: if `K` has a finite vertex-projective cell structure
over `B.envelopingFD`, then `(ofTensorModule B.toDGA B.toDGA K).rightModule` has a finite
vertex-projective cell structure over `B`. -/
theorem hasFiniteVertexCell_ofTensorModule_right (B : FiniteDirectedDGA R)
    {K : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA}
    (hK : B.envelopingFD.HasFiniteVertexCell K) :
    B.HasFiniteVertexCell (ofTensorModule B.toDGA B.toDGA K).rightModule := by
  let Rfun := restrictScalarsFunctor (DifferentialGradedAlgebra.tensorIncludeRightHom B.oppFD.toDGA B.toDGA)
  -- Note `(ofTensorModule B.toDGA B.toDGA K).rightModule` is definitionally `Rfun.obj K`!
  induction hK with
  | @of_subsingleton M hsub =>
    exact FiniteDirectedDGA.HasFiniteVertexCell.of_subsingleton hsub
  | vertexProj k =>
    let ij := finProdFinEquiv.symm k
    have hk : finProdFinEquiv (ij.1, ij.2) = k := finProdFinEquiv.apply_symm_apply k
    let eVP : dgExtModule (B.oppFD.vertexProj ij.1) (B.vertexProj ij.2) ≅ B.envelopingFD.vertexProj k :=
      dgExtModule_vertexProj_iso B.oppFD B ij.1 ij.2 ≪≫ eqToIso (congrArg B.envelopingFD.vertexProj hk)
    exact (hasFiniteVertexCell_dgExtModule_vertexProj_right B.oppFD B ij.1 ij.2).iso
      (Rfun.mapIso eVP)
  | @iso M N e _ ih =>
    exact ih.iso (Rfun.mapIso e)
  | @shift M _ s ih =>
    exact ih.shift s
  | @directSumFin m F _ ih =>
    exact FiniteDirectedDGA.HasFiniteVertexCell.directSumFin ih
  | @cone M N f _ _ ihM ihN =>
    exact (ihM.cone (Rfun.map f) ihN).iso (restrictScalarsConeIso _ f).symm

end GradedSplitCone

/-! ## Section 2: Freeness, Finiteness, and Boundedness of Cells -/

section CellProperties

variable {R : Type 0} [CommRing R]

/-- Every `HasFiniteVertexCell` module over a `FiniteDirectedDGA R` is finitely generated and
free over `R`, and supported in a finite degree interval `[minP, maxP]`. -/
theorem hasFiniteVertexCell_free_finite_bounded (B : FiniteDirectedDGA R)
    {P : DifferentialGradedModule.{0, 0, 0} B.toDGA}
    (hP : B.HasFiniteVertexCell P) :
    Module.Free R P.M ∧ Module.Finite R P.M ∧
      ∃ lo hi : ℤ, ∀ n : ℤ, (n < lo ∨ hi < n) → P.grading n = ⊥ := by
  obtain ⟨m, v, sh, e, hdeg⟩ := hP.gradedBasis
  let eR : P.M ≃ₗ[R] ((s : Fin m) → (B.vertexProj (v s)).M) :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun r x ↦ by
        have h := e.map_smul (MulOpposite.op (algebraMap R B.toDGA.A r)) x
        have h1 : ∀ {M : DifferentialGradedModule.{0, 0, 0} B.toDGA} (y : M.M),
            MulOpposite.op (algebraMap R B.toDGA.A r) • y = r • y := fun {M} y ↦ by
          let _ := M.rmodule
          let _ := M.isScalarTower
          rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, MulOpposite.op_one, smul_assoc,
            one_smul]
        funext s
        have hs := congrFun h s
        rw [h1 x, Pi.smul_apply, h1 (e x s)] at hs
        exact hs }
  have hVP_basis : ∀ i : Fin B.numVertices,
      Nonempty (Module.Basis {α : Fin B.dim // B.basisSrc α = i} R (B.vertexProj i).M) := fun i ↦ by
    let idx := {α : Fin B.dim // B.basisSrc α = i}
    have hα_idem : ∀ α : idx, B.idem i * B.basis α.1 = B.basis α.1 := fun α ↦ by
      have hbi := B.basis_idem α.1
      rw [α.2] at hbi
      conv_lhs => rw [← hbi]
      rw [← mul_assoc, ← mul_assoc, B.idem_self, hbi]
    let toF : (B.vertexProjSubmodule i) →ₗ[R] (idx → R) :=
      { toFun := fun x α ↦ B.basis.repr x.1 α.1
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
    let fromF : (idx → R) →ₗ[R] (B.vertexProjSubmodule i) :=
      { toFun := fun c ↦ ⟨∑ α : idx, c α • B.basis α.1, by
          change B.idem i * ∑ α : idx, c α • B.basis α.1 = ∑ α : idx, c α • B.basis α.1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ by rw [mul_smul_comm, hα_idem α]⟩
        map_add' := fun c₁ c₂ ↦ Subtype.ext (by
          change ∑ α : idx, (c₁ α + c₂ α) • B.basis α.1 =
            (∑ α : idx, c₁ α • B.basis α.1) + (∑ α : idx, c₂ α • B.basis α.1)
          simp_rw [add_smul, Finset.sum_add_distrib])
        map_smul' := fun r c ↦ Subtype.ext (by
          change ∑ α : idx, (r • c α) • B.basis α.1 = r • ∑ α : idx, c α • B.basis α.1
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun α _ ↦ by rw [smul_eq_mul, mul_smul]) }
    have hl : ∀ x : B.vertexProjSubmodule i, fromF (toF x) = x := fun x ↦ by
      apply Subtype.ext
      have hkill : ∀ α : Fin B.dim, B.basisSrc α ≠ i → B.basis.repr x.1 α = 0 := fun α hα ↦ by
        have h1 : B.idem i * x.1 = x.1 := x.2
        have h2 := congrArg (fun z ↦ B.basis.repr z α) h1
        rw [← B.basis.sum_repr x.1, Finset.mul_sum] at h2
        have hmul : ∀ β : Fin B.dim,
            B.idem i * (B.basis.repr x.1 β • B.basis β) =
              if B.basisSrc β = i then B.basis.repr x.1 β • B.basis β else 0 := fun β ↦ by
          rw [mul_smul_comm]
          conv_lhs => rw [← B.basis_idem β]
          rw [← mul_assoc, ← mul_assoc, B.idem_mul]
          by_cases hbi : i = B.basisSrc β
          · subst hbi; simp only [↓reduceIte]; rw [B.basis_idem β]
          · have hbi' : B.basisSrc β ≠ i := Ne.symm hbi
            simp only [hbi, hbi', ↓reduceIte, zero_mul, smul_zero]
        simp_rw [hmul] at h2
        rw [map_sum, finsupp_sum_applyC, Finset.sum_eq_single α] at h2
        · simp only [hα, ↓reduceIte, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
          rw [B.basis.sum_repr] at h2
          exact h2.symm
        · intro β _ hβα
          by_cases hβ : B.basisSrc β = i
          · simp [hβ, hβα.symm]
          · simp [hβ]
        · intro hnot; exact absurd (Finset.mem_univ α) hnot
      change ∑ α : idx, B.basis.repr x.1 α.1 • B.basis α.1 = x.1
      have hsub1 : ∑ α : idx, B.basis.repr x.1 α.1 • B.basis α.1 =
          ∑ α ∈ Finset.univ.filter (fun α : Fin B.dim ↦ B.basisSrc α = i),
            B.basis.repr x.1 α • B.basis α :=
        (Finset.sum_subtype (Finset.univ.filter fun α : Fin B.dim ↦ B.basisSrc α = i)
          (p := fun α : Fin B.dim ↦ B.basisSrc α = i)
          (fun _ ↦ by simp) (fun α ↦ B.basis.repr x.1 α • B.basis α)).symm
      rw [hsub1]
      have hsub : ∑ α ∈ Finset.univ.filter (fun α : Fin B.dim ↦ B.basisSrc α = i),
            B.basis.repr x.1 α • B.basis α =
          ∑ α : Fin B.dim, B.basis.repr x.1 α • B.basis α := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun α _ hnot ↦ ?_
        rw [Finset.mem_filter] at hnot
        rw [hkill α (fun h ↦ hnot ⟨Finset.mem_univ α, h⟩), zero_smul]
      rw [hsub, B.basis.sum_repr]
    have hr : ∀ c : idx → R, toF (fromF c) = c := fun c ↦ funext fun α ↦ by
      change B.basis.repr (∑ β : idx, c β • B.basis β.1) α.1 = c α
      rw [map_sum, finsupp_sum_applyC, Finset.sum_eq_single α]
      · simp
      · intro β _ hβα
        have hne : α.1 ≠ β.1 := fun h ↦ hβα (Subtype.ext h.symm)
        simp [Finsupp.single_eq_of_ne hne]
      · intro hnot; exact absurd (Finset.mem_univ α) hnot
    let eqF : (B.vertexProj i).M ≃ₗ[R] (idx → R) :=
      LinearEquiv.ofLinearMap toF fromF (LinearMap.ext hr) (LinearMap.ext hl)
    exact ⟨Module.Basis.ofEquivFun eqF⟩
  have hVP_free : ∀ s : Fin m, Module.Free R (B.vertexProj (v s)).M := fun s ↦
    Module.Free.of_basis (hVP_basis (v s)).some
  have hVP_fin : ∀ s : Fin m, Module.Finite R (B.vertexProj (v s)).M := fun s ↦
    Module.Finite.of_basis (hVP_basis (v s)).some
  refine ⟨Module.Free.of_equiv eR.symm, Module.Finite.equiv eR.symm, ?_⟩
  let maxSh : ℤ := Finset.univ.fold max 0 sh
  let minSh : ℤ := Finset.univ.fold min 0 sh
  refine ⟨B.minDeg - maxSh, B.maxDeg - minSh, fun n hn ↦ ?_⟩
  rw [eq_bot_iff]
  intro x hx
  change x = 0
  apply e.injective
  rw [map_zero]
  funext s
  apply Subtype.ext
  have hxs : (e x s).1 ∈ B.toDGA.grading (n + sh s) := (hdeg n x).mp hx s
  have hle : sh s ≤ maxSh := by
    have : ∀ (t : Finset (Fin m)), s ∈ t → sh s ≤ t.fold max 0 sh := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => exact absurd ht (Finset.notMem_empty _)
      | insert a t ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp ht with rfl | hst
        · exact le_max_left _ _
        · exact (ih hst).trans (le_max_right _ _)
    exact this Finset.univ (Finset.mem_univ s)
  have hge : minSh ≤ sh s := by
    have : ∀ (t : Finset (Fin m)), s ∈ t → t.fold min 0 sh ≤ sh s := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => exact absurd ht (Finset.notMem_empty _)
      | insert a t ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp ht with rfl | hst
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hst)
    exact this Finset.univ (Finset.mem_univ s)
  rcases hn with hlt | hgt
  · have hlt' : n + sh s < B.minDeg := by omega
    exact B.eq_zero_of_mem_grading_of_lt_minDeg hlt' hxs
  · have hgt' : B.maxDeg < n + sh s := by omega
    exact B.eq_zero_of_mem_grading_of_maxDeg_lt hgt' hxs

end CellProperties

/-! ## Section 3: Base Change of Directed Algebras, Cells, and Bimodules -/

section BaseChangeFDAndBimodule

variable (k : Type 0) [CommRing k]

lemma dga_int_smul_eq_zsmul {B : DifferentialGradedAlgebra.{0, 0} ℤ} (c : ℤ) (a : B.A) :
    @HSMul.hSMul ℤ B.A B.A (@instHSMul ℤ B.A B.isAlg.toSMul) c a = c • a := by
  let _ := B.isAlg
  rw [Algebra.smul_def, eq_intCast (algebraMap ℤ B.A) c, zsmul_eq_mul]

private def directSumProjC {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type 0} [DecidableEq ι] (F : ι → DifferentialGradedModule.{0, 0, 0} A) (i : ι) :
    directSumObj F ⟶ F i where
  toFun := DirectSum.component R ι (fun j ↦ (F j).M) i
  map_smul := fun x a ↦ by
    let _ := (directSumObj F).rmodule
    let _ := (F i).rmodule
    let y : ⨁ j, (F j).M := x
    change (MulOpposite.op a • y) i = MulOpposite.op a • y i
    exact DirectSum.smul_apply _ _ _
  map_grading := fun _ _ hx ↦ hx i
  map_d := LinearMap.ext fun x ↦ by
    let y : ⨁ j, (F j).M := x
    change (directSumD F y) i = (F i).d (y i)
    induction y using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, DirectSum.add_apply, hu, hv]
    | of j z =>
      rw [directSumD_of]
      by_cases hij : i = j
      · subst hij; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hij, DirectSum.of_eq_of_ne _ _ _ hij, map_zero]

private lemma directSumInj_comp_projC {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type 0} [DecidableEq ι] (F : ι → DifferentialGradedModule.{0, 0, 0} A) (i : ι) :
    directSumInj F i ≫ directSumProjC F i = 𝟙 (F i) := by
  apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
  change (DirectSum.of (fun l ↦ (F l).M) i x) i = x
  exact @DirectSum.of_eq_same ι (fun l ↦ (F l).M) _ _ i x

private lemma dgHom_finset_sum_toFunC {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} {ι : Type*}
    (s : Finset ι) (f : ι → (M ⟶ N)) (x : M.M) :
    (∑ i ∈ s, f i).toFun x = ∑ i ∈ s, (f i).toFun x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact congrArg (fun u ↦ (f i).toFun x + u) ih

private lemma directSum_sum_proj_comp_injC {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type 0} [DecidableEq ι] [Fintype ι] (F : ι → DifferentialGradedModule.{0, 0, 0} A) :
    ∑ s : ι, (directSumProjC F s ≫ directSumInj F s) = 𝟙 (directSumObj F) := by
  apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
  rw [dgHom_finset_sum_toFunC]
  let y : ⨁ j, (F j).M := x
  change (∑ s : ι, DirectSum.of (fun l ↦ (F l).M) s (y s)) = y
  apply DirectSum.ext; intro l
  rw [DirectSum.sum_apply, Finset.sum_eq_single l]
  · exact @DirectSum.of_eq_same ι (fun j ↦ (F j).M) _ _ l (y l)
  · intro s _ hsl; exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hsl)
  · intro hnot; exact absurd (Finset.mem_univ l) hnot

/-- Base change of a `FiniteDirectedDGA ℤ` to any commutative ring `k : Type 0`, with underlying
DG `k`-algebra `Line.baseChangeDGA k B.toDGA`. -/
def baseChangeFD (B : FiniteDirectedDGA ℤ) : FiniteDirectedDGA k :=
  let toAsRing : B.toDGA.A ≃ₗ[ℤ] AsRing B.toDGA.A :=
    { toFun := AsRing.mk
      invFun := AsRing.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun n a ↦ AsRing.ext (dga_int_smul_eq_zsmul n a) }
  let basisZ : Module.Basis (Fin B.dim) ℤ (AsRing B.toDGA.A) := B.basis.map toAsRing
  let basisK : Module.Basis (Fin B.dim) k (Line.baseChangeDGA k B.toDGA).A := basisZ.baseChange k
  have hbasisK_apply : ∀ α : Fin B.dim, basisK α = (1 : k) ⊗ₜ[ℤ] (⟨B.basis α⟩ : AsRing B.toDGA.A) := fun α ↦ by
    change (basisZ.baseChange k) α = _
    rw [Module.Basis.baseChange_apply, Module.Basis.map_apply]; rfl
  { toDGA := Line.baseChangeDGA k B.toDGA
    numVertices := B.numVertices
    idem := fun i ↦ (1 : k) ⊗ₜ[ℤ] (⟨B.idem i⟩ : AsRing B.toDGA.A)
    idem_mul := fun i j ↦ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      change (1 : k) ⊗ₜ[ℤ] (⟨B.idem i * B.idem j⟩ : AsRing B.toDGA.A) = _
      rw [B.idem_mul i j]
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        exact TensorProduct.tmul_zero _ _
    sum_idem := by
      rw [← TensorProduct.tmul_sum]
      have hs : ∑ i : Fin B.numVertices, (⟨B.idem i⟩ : AsRing B.toDGA.A) = 1 := by
        apply AsRing.ext
        change (∑ i : Fin B.numVertices, (⟨B.idem i⟩ : AsRing B.toDGA.A)).val = 1
        have hval : ∀ (s : Finset (Fin B.numVertices)),
            (∑ i ∈ s, (⟨B.idem i⟩ : AsRing B.toDGA.A)).val = ∑ i ∈ s, B.idem i := fun s ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AsRing.val_add, ih]
        rw [hval, B.sum_idem]
      rw [hs]; rfl
    idem_deg0 := fun i ↦ BaseDGACarrier.tmul_mem_grading (1 : k) (B.idem_deg0 i)
    idem_d := fun i ↦ by
      change BaseDGACarrier.diff k B.toDGA ((1 : k) ⊗ₜ[ℤ] ⟨B.idem i⟩) = 0
      rw [BaseDGACarrier.diff_tmul, B.idem_d i]
      exact TensorProduct.tmul_zero _ _
    directed := fun i j hji a ↦ by
      induction a using TensorProduct.inductionOn with
      | tmul r x =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        change r ⊗ₜ[ℤ] (⟨B.idem i * x.val * B.idem j⟩ : AsRing B.toDGA.A) = 0
        rw [B.directed i j hji x.val]; exact TensorProduct.tmul_zero _ _
      | add a₁ a₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂, add_zero]
    diag_eq := fun i a ↦ by
      induction a using TensorProduct.inductionOn with
      | tmul r x =>
        obtain ⟨c, hc⟩ := B.diag_eq i x.val
        refine ⟨r * (c : k), ?_⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        change r ⊗ₜ[ℤ] (⟨B.idem i * x.val * B.idem i⟩ : AsRing B.toDGA.A) =
          (r * (c : k)) • ((1 : k) ⊗ₜ[ℤ] (⟨B.idem i⟩ : AsRing B.toDGA.A))
        rw [hc]
        have hsm : (⟨@HSMul.hSMul ℤ B.toDGA.A B.toDGA.A (@instHSMul ℤ B.toDGA.A B.toDGA.isAlg.toSMul) c (B.idem i)⟩ :
            AsRing B.toDGA.A) = c • (⟨B.idem i⟩ : AsRing B.toDGA.A) :=
          AsRing.ext (dga_int_smul_eq_zsmul c (B.idem i))
        rw [hsm, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul k,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
      | add a₁ a₂ h₁ h₂ =>
        rcases h₁ with ⟨r₁, hr₁⟩; rcases h₂ with ⟨r₂, hr₂⟩
        exact ⟨r₁ + r₂, by rw [mul_add, add_mul, hr₁, hr₂, add_smul]⟩
    diag_inj := fun i r hr ↦ by
      have hsum : ∑ α : Fin B.dim,
          @HSMul.hSMul ℤ B.toDGA.A B.toDGA.A (@instHSMul ℤ B.toDGA.A B.toDGA.isAlg.toSMul)
            (B.basis.repr (B.idem i) α) (B.idem i * B.basis α * B.idem i) = B.idem i := by
        have := congrArg (fun z ↦ B.idem i * z * B.idem i) (B.basis.sum_repr (B.idem i))
        rw [B.idem_self, B.idem_self, Finset.mul_sum, Finset.sum_mul] at this
        simpa only [mul_smul_comm, smul_mul_assoc] using this
      have hcoef : ∀ α : Fin B.dim, ∃ u : ℤ, B.idem i * B.basis α * B.idem i =
          @HSMul.hSMul ℤ B.toDGA.A B.toDGA.A (@instHSMul ℤ B.toDGA.A B.toDGA.isAlg.toSMul) u (B.idem i) :=
        fun α ↦ B.diag_eq i (B.basis α)
      choose u hu using hcoef
      have hsum' : (∑ α : Fin B.dim, B.basis.repr (B.idem i) α * u α) • B.idem i = B.idem i := by
        have hzs : ∀ (t : Finset (Fin B.dim)) (f : Fin B.dim → ℤ),
            (∑ α ∈ t, f α) • B.idem i = ∑ α ∈ t, f α • B.idem i := fun t f ↦ by
          classical
          induction t using Finset.induction_on with
          | empty => simp
          | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_zsmul, ih]
        rw [hzs]
        have hEq : (∑ α : Fin B.dim, (B.basis.repr (B.idem i) α * u α) • B.idem i) =
            ∑ α : Fin B.dim,
              @HSMul.hSMul ℤ B.toDGA.A B.toDGA.A (@instHSMul ℤ B.toDGA.A B.toDGA.isAlg.toSMul)
                (B.basis.repr (B.idem i) α) (B.idem i * B.basis α * B.idem i) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [hu α, dga_int_smul_eq_zsmul, dga_int_smul_eq_zsmul, mul_zsmul]
        exact hEq.trans hsum
      have h1 : (∑ α : Fin B.dim, B.basis.repr (B.idem i) α * u α) = 1 := by
        have hsub : @HSMul.hSMul ℤ B.toDGA.A B.toDGA.A (@instHSMul ℤ B.toDGA.A B.toDGA.isAlg.toSMul)
            (∑ α : Fin B.dim, B.basis.repr (B.idem i) α * u α - 1) (B.idem i) = 0 := by
          rw [dga_int_smul_eq_zsmul, sub_zsmul, one_zsmul, hsum', add_neg_cancel]
        exact sub_eq_zero.mp (B.diag_inj i _ hsub)
      have hrepr : ∀ α : Fin B.dim,
          basisK.repr ((1 : k) ⊗ₜ[ℤ] (⟨B.idem i⟩ : AsRing B.toDGA.A)) α =
            (B.basis.repr (B.idem i) α : k) := fun α ↦ by
        change (basisZ.baseChange k).repr ((1 : k) ⊗ₜ[ℤ] toAsRing (B.idem i)) α = _
        rw [Module.Basis.baseChange_repr_tmul, zsmul_eq_mul, mul_one, Module.Basis.map_repr]
        rfl
      have h0 : ∑ α : Fin B.dim, basisK.repr (r • ((1 : k) ⊗ₜ[ℤ] (⟨B.idem i⟩ : AsRing B.toDGA.A))) α *
          (u α : k) = 0 := by
        rw [hr, map_zero]; simp
      simp_rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hrepr, mul_assoc, ← Finset.mul_sum] at h0
      have h1k : ∑ α : Fin B.dim, (B.basis.repr (B.idem i) α : k) * (u α : k) = 1 := by
        have := congrArg (Int.cast (R := k)) h1
        simpa [Int.cast_sum, Int.cast_mul] using this
      rw [h1k, mul_one] at h0
      exact h0
    dim := B.dim
    basis := basisK
    basisDeg := B.basisDeg
    basis_mem := fun α ↦ by
      rw [hbasisK_apply α]
      exact BaseDGACarrier.tmul_mem_grading (1 : k) (B.basis_mem α)
    basisSrc := B.basisSrc
    basisTgt := B.basisTgt
    basis_idem := fun α ↦ by
      rw [hbasisK_apply α]
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
      change (1 : k) ⊗ₜ[ℤ] (⟨B.idem (B.basisSrc α) * B.basis α * B.idem (B.basisTgt α)⟩ : AsRing B.toDGA.A) = _
      rw [B.basis_idem α] }

/-- Base change of a DG module morphism `f : M ⟶ N` over a `ℤ`-DGA `T` to `Line.baseChangeDGA k T`. -/
def baseChangeDGModMap {T : DifferentialGradedAlgebra.{0, 0} ℤ}
    {M N : DifferentialGradedModule.{0, 0, 0} T} (f : M ⟶ N) :
    Line.baseChangeDGMod k M ⟶ Line.baseChangeDGMod k N :=
  let fZ : AsAb M.M →ₗ[ℤ] AsAb N.M :=
    ({ toFun := fun x ↦ ⟨f.toFun x.val⟩
       map_zero' := AsAb.ext (map_zero f.toFun)
       map_add' := fun x₁ x₂ ↦ AsAb.ext (map_add f.toFun x₁.val x₂.val) } :
      AsAb M.M →+ AsAb N.M).toIntLinearMap
  let fK : BaseDGModCarrier k M →ₗ[k] BaseDGModCarrier k N :=
    BaseDGModCarrier.toTensorEquiv.symm.toLinearMap.comp
      ((fZ.baseChange k).comp BaseDGModCarrier.toTensorEquiv.toLinearMap)
  have hfK_tmul : ∀ (r : k) (m : M.M), fK ⟨r ⊗ₜ[ℤ] ⟨m⟩⟩ = ⟨r ⊗ₜ[ℤ] ⟨f.toFun m⟩⟩ := fun r m ↦
    BaseDGModCarrier.ext (LinearMap.baseChange_tmul fZ r ⟨m⟩)
  { toFun := fK
    map_smul := fun x a ↦ by
      rcases x with ⟨z⟩
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ =>
        change fK (MulOpposite.op a • (⟨z₁⟩ + ⟨z₂⟩)) = MulOpposite.op a • fK (⟨z₁⟩ + ⟨z₂⟩)
        rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
      | tmul s m =>
        induction a using TensorProduct.inductionOn with
        | add a₁ a₂ h₁ h₂ =>
          rw [MulOpposite.op_add, add_smul, map_add, add_smul, h₁, h₂]
        | tmul r b =>
          change fK (MulOpposite.op (r ⊗ₜ[ℤ] b) • (⟨s ⊗ₜ[ℤ] m⟩ : BaseDGModCarrier k M)) =
            MulOpposite.op (r ⊗ₜ[ℤ] b) • fK ⟨s ⊗ₜ[ℤ] m⟩
          rw [BaseDGModCarrier.op_tmul_smul_tmul, hfK_tmul, hfK_tmul,
            BaseDGModCarrier.op_tmul_smul_tmul, f.map_smul]
    map_grading := fun n x hx ↦ by
      rcases hx with ⟨u, rfl⟩
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ =>
        rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂
      | tmul r m =>
        change fK ⟨r ⊗ₜ[ℤ] ⟨m.val.1⟩⟩ ∈ BaseDGModCarrier.grading k N n
        rw [hfK_tmul]
        exact BaseDGModCarrier.tmul_mem_grading r (f.map_grading n m.val.1 m.val.2)
    map_d := LinearMap.ext fun x ↦ by
      rcases x with ⟨z⟩
      change fK (BaseDGModCarrier.diff k M ⟨z⟩) = BaseDGModCarrier.diff k N (fK ⟨z⟩)
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ =>
        change fK (BaseDGModCarrier.diff k M (⟨z₁⟩ + ⟨z₂⟩)) =
          BaseDGModCarrier.diff k N (fK (⟨z₁⟩ + ⟨z₂⟩))
        rw [map_add, map_add, map_add, map_add, h₁, h₂]
      | tmul r m =>
        rw [BaseDGModCarrier.diff_tmul, hfK_tmul, hfK_tmul, BaseDGModCarrier.diff_tmul]
        have hd : f.toFun (M.d m.val) = N.d (f.toFun m.val) := LinearMap.congr_fun f.map_d m.val
        rw [hd] }

lemma baseChangeDGModMap_tmul {T : DifferentialGradedAlgebra.{0, 0} ℤ}
    {M N : DifferentialGradedModule.{0, 0, 0} T} (f : M ⟶ N) (r : k) (m : M.M) :
    (baseChangeDGModMap k f).toFun ⟨r ⊗ₜ[ℤ] ⟨m⟩⟩ = ⟨r ⊗ₜ[ℤ] ⟨f.toFun m⟩⟩ := by
  apply BaseDGModCarrier.ext
  exact LinearMap.baseChange_tmul _ r (⟨m⟩ : AsAb M.M)

def baseChangeDGModIso {T : DifferentialGradedAlgebra.{0, 0} ℤ}
    {M N : DifferentialGradedModule.{0, 0, 0} T} (e : M ≅ N) :
    Line.baseChangeDGMod k M ≅ Line.baseChangeDGMod k N where
  hom := baseChangeDGModMap k e.hom
  inv := baseChangeDGModMap k e.inv
  hom_inv_id := by
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
    rcases x with ⟨z⟩
    change (baseChangeDGModMap k e.inv).toFun ((baseChangeDGModMap k e.hom).toFun ⟨z⟩) = ⟨z⟩
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      change (baseChangeDGModMap k e.inv).toFun ((baseChangeDGModMap k e.hom).toFun (⟨z₁⟩ + ⟨z₂⟩)) = ⟨z₁⟩ + ⟨z₂⟩
      rw [map_add, map_add, h₁, h₂]
    | tmul r m =>
      rw [baseChangeDGModMap_tmul, baseChangeDGModMap_tmul]
      have h : e.inv.toFun (e.hom.toFun m.val) = m.val :=
        congrArg (fun φ : M ⟶ M ↦ φ.toFun m.val) e.hom_inv_id
      rw [h]
  inv_hom_id := by
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
    rcases x with ⟨z⟩
    change (baseChangeDGModMap k e.hom).toFun ((baseChangeDGModMap k e.inv).toFun ⟨z⟩) = ⟨z⟩
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      change (baseChangeDGModMap k e.hom).toFun ((baseChangeDGModMap k e.inv).toFun (⟨z₁⟩ + ⟨z₂⟩)) = ⟨z₁⟩ + ⟨z₂⟩
      rw [map_add, map_add, h₁, h₂]
    | tmul r m =>
      rw [baseChangeDGModMap_tmul, baseChangeDGModMap_tmul]
      have h : e.hom.toFun (e.inv.toFun m.val) = m.val :=
        congrArg (fun φ : N ⟶ N ↦ φ.toFun m.val) e.inv_hom_id
      rw [h]

/-- Base change commutes strictly with `DifferentialGradedModule.shift`. -/
def baseChangeDGMod_shift_iso {T : DifferentialGradedAlgebra.{0, 0} ℤ}
    (M : DifferentialGradedModule.{0, 0, 0} T) (s : ℤ) :
    Line.baseChangeDGMod k (DifferentialGradedModule.shift M s) ≅
      DifferentialGradedModule.shift (Line.baseChangeDGMod k M) s where
  hom :=
    { toFun :=
        { toFun := fun x ↦ ⟨x.val⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ h ↦ by rcases h with ⟨u, rfl⟩; exact ⟨u, rfl⟩
      map_d := LinearMap.ext fun x ↦ by
        rcases x with ⟨z⟩
        apply BaseDGModCarrier.ext
        change (BaseDGModCarrier.diff k (M.shift s) ⟨z⟩).val =
          ((s.negOnePow : ℤ) • BaseDGModCarrier.diff k M ⟨z⟩).val
        induction z using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ =>
          change (BaseDGModCarrier.diff k (M.shift s) (⟨z₁⟩ + ⟨z₂⟩)).val =
            ((s.negOnePow : ℤ) • BaseDGModCarrier.diff k M (⟨z₁⟩ + ⟨z₂⟩)).val
          rw [map_add, map_add, smul_add, BaseDGModCarrier.val_add, BaseDGModCarrier.val_add, h₁, h₂]
        | tmul r m =>
          rcases m with ⟨m⟩
          rw [BaseDGModCarrier.diff_tmul, BaseDGModCarrier.diff_tmul]
          change r ⊗ₜ[ℤ] (⟨(s.negOnePow : ℤ) • M.d m⟩ : AsAb M.M) = (s.negOnePow : ℤ) • (r ⊗ₜ[ℤ] ⟨M.d m⟩)
          have h1 : (⟨(s.negOnePow : ℤ) • M.d m⟩ : AsAb M.M) = (s.negOnePow : ℤ) • ⟨M.d m⟩ := rfl
          rw [h1, TensorProduct.tmul_smul] }
  inv :=
    { toFun :=
        { toFun := fun x ↦ ⟨x.val⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ h ↦ by rcases h with ⟨u, rfl⟩; exact ⟨u, rfl⟩
      map_d := LinearMap.ext fun x ↦ by
        rcases x with ⟨z⟩
        apply BaseDGModCarrier.ext
        change ((s.negOnePow : ℤ) • BaseDGModCarrier.diff k M ⟨z⟩).val =
          (BaseDGModCarrier.diff k (M.shift s) ⟨z⟩).val
        induction z using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ =>
          change ((s.negOnePow : ℤ) • BaseDGModCarrier.diff k M (⟨z₁⟩ + ⟨z₂⟩)).val =
            (BaseDGModCarrier.diff k (M.shift s) (⟨z₁⟩ + ⟨z₂⟩)).val
          rw [map_add, map_add, smul_add, BaseDGModCarrier.val_add, BaseDGModCarrier.val_add, h₁, h₂]
        | tmul r m =>
          rcases m with ⟨m⟩
          rw [BaseDGModCarrier.diff_tmul, BaseDGModCarrier.diff_tmul]
          change (s.negOnePow : ℤ) • (r ⊗ₜ[ℤ] ⟨M.d m⟩) = r ⊗ₜ[ℤ] (⟨(s.negOnePow : ℤ) • M.d m⟩ : AsAb M.M)
          have h1 : (⟨(s.negOnePow : ℤ) • M.d m⟩ : AsAb M.M) = (s.negOnePow : ℤ) • ⟨M.d m⟩ := rfl
          rw [h1, TensorProduct.tmul_smul] }
  hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)
  inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)

/-- Base change preserves `HasFiniteVertexCell` (`B.HasFiniteVertexCell M → (baseChangeFD k B).HasFiniteVertexCell (Line.baseChangeDGMod k M)`). -/
theorem baseChangeDGMod_hasFiniteVertexCell (B : FiniteDirectedDGA ℤ)
    {M : DifferentialGradedModule.{0, 0, 0} B.toDGA}
    (hM : B.HasFiniteVertexCell M) :
    (baseChangeFD k B).HasFiniteVertexCell (Line.baseChangeDGMod k M) := by
  induction hM with
  | @of_subsingleton K hsub =>
    refine FiniteDirectedDGA.HasFiniteVertexCell.of_subsingleton ⟨fun x y ↦ ?_⟩
    apply BaseDGModCarrier.ext
    have h0 : ∀ z : k ⊗[ℤ] AsAb K.M, z = 0 := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add u v hu hv => rw [hu, hv, add_zero]
      | tmul r m =>
        have hm : m = 0 := AsAb.ext (@Subsingleton.elim _ hsub m.val 0)
        rw [hm, TensorProduct.tmul_zero]
    rw [h0 x.val, h0 y.val]
  | vertexProj i =>
    let i' : Fin (baseChangeFD k B).numVertices := i
    let inclZ : AsAb (B.vertexProj i).M →ₗ[ℤ] AsRing B.toDGA.A :=
      ({ toFun := fun x ↦ ⟨x.val.1⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
        AsAb (B.vertexProj i).M →+ AsRing B.toDGA.A).toIntLinearMap
    let projZ : AsRing B.toDGA.A →ₗ[ℤ] AsAb (B.vertexProj i).M :=
      ({ toFun := fun a ↦ ⟨⟨B.idem i * a.val, by
            change B.idem i * (B.idem i * a.val) = B.idem i * a.val
            rw [← mul_assoc, B.idem_self]⟩⟩
         map_zero' := AsAb.ext (Subtype.ext (mul_zero _))
         map_add' := fun a b ↦ AsAb.ext (Subtype.ext (mul_add _ a.val b.val)) } :
        AsRing B.toDGA.A →+ AsAb (B.vertexProj i).M).toIntLinearMap
    let fwdLin : BaseDGModCarrier k (B.vertexProj i) →ₗ[k] ((baseChangeFD k B).vertexProjSubmodule i') :=
      { toFun := fun x ↦ ⟨inclZ.baseChange k x.val, by
          rcases x with ⟨z⟩
          change ((1 : k) ⊗ₜ[ℤ] (⟨B.idem i⟩ : AsRing B.toDGA.A)) * (inclZ.baseChange k z) = inclZ.baseChange k z
          induction z using TensorProduct.inductionOn with
          | add u v hu hv =>
            rw [map_add, mul_add, hu, hv]
          | tmul r m =>
            change ((1 : k) ⊗ₜ[ℤ] (⟨B.idem i⟩ : AsRing B.toDGA.A)) * (r ⊗ₜ[ℤ] (⟨m.val.1⟩ : AsRing B.toDGA.A)) =
              r ⊗ₜ[ℤ] (⟨m.val.1⟩ : AsRing B.toDGA.A)
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
            change r ⊗ₜ[ℤ] (⟨B.idem i * m.val.1⟩ : AsRing B.toDGA.A) = _
            rw [m.val.2]⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add _ x₁.val x₂.val)
        map_smul' := fun r x ↦ Subtype.ext (map_smul _ r x.val) }
    let bwdLin : ((baseChangeFD k B).vertexProjSubmodule i') →ₗ[k] BaseDGModCarrier k (B.vertexProj i) :=
      { toFun := fun y ↦ ⟨projZ.baseChange k y.1⟩
        map_add' := fun y₁ y₂ ↦ BaseDGModCarrier.ext (map_add _ y₁.1 y₂.1)
        map_smul' := fun r y ↦ BaseDGModCarrier.ext (map_smul _ r y.1) }
    have hleft : ∀ x : BaseDGModCarrier k (B.vertexProj i), bwdLin (fwdLin x) = x := fun x ↦ by
      apply BaseDGModCarrier.ext
      change ((projZ.baseChange k).comp (inclZ.baseChange k)) x.val = x.val
      rw [← LinearMap.baseChange_comp]
      have h1 : projZ.comp inclZ = LinearMap.id := LinearMap.ext fun m ↦ AsAb.ext (Subtype.ext m.val.2)
      rw [h1, LinearMap.baseChange_id, LinearMap.id_apply]
    have hright : ∀ y : (baseChangeFD k B).vertexProjSubmodule i', fwdLin (bwdLin y) = y := fun y ↦ by
      apply Subtype.ext
      change ((inclZ.baseChange k).comp (projZ.baseChange k)) y.1 = y.1
      rw [← LinearMap.baseChange_comp]
      have hmul : ∀ z : BaseDGACarrier k B.toDGA,
          (inclZ.comp projZ).baseChange k z = ((1 : k) ⊗ₜ[ℤ] (⟨B.idem i⟩ : AsRing B.toDGA.A)) * z := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, mul_add, hu, hv]
        | tmul r a =>
          change r ⊗ₜ[ℤ] (⟨B.idem i * a.val⟩ : AsRing B.toDGA.A) =
            ((1 : k) ⊗ₜ[ℤ] (⟨B.idem i⟩ : AsRing B.toDGA.A)) * (r ⊗ₜ[ℤ] a)
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl
      rw [hmul y.1]
      exact y.2
    have hfwd_smul : ∀ (x : BaseDGModCarrier k (B.vertexProj i)) (a : (Line.baseChangeDGA k B.toDGA).A),
        fwdLin (MulOpposite.op a • x) =
          @HSMul.hSMul _ ((baseChangeFD k B).vertexProj i').M ((baseChangeFD k B).vertexProj i').M
            (@instHSMul _ _ ((baseChangeFD k B).vertexProj i').rmodule.toSMul) (MulOpposite.op a) (fwdLin x) := fun x a ↦ by
      apply Subtype.ext
      rcases x with ⟨z⟩
      let a' : BaseDGACarrier k B.toDGA := a
      let fval (u : BaseDGModCarrier k (B.vertexProj i)) : BaseDGACarrier k B.toDGA := inclZ.baseChange k u.val
      change fval (MulOpposite.op a' • (⟨z⟩ : BaseDGModCarrier k (B.vertexProj i))) = fval ⟨z⟩ * a'
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ =>
        change fval (MulOpposite.op a' • (⟨z₁⟩ + ⟨z₂⟩)) = fval (⟨z₁⟩ + ⟨z₂⟩) * a'
        have hfv : ∀ u v : BaseDGModCarrier k (B.vertexProj i), fval (u + v) = fval u + fval v :=
          fun u v ↦ map_add (inclZ.baseChange k) u.val v.val
        rw [smul_add, hfv, hfv, add_mul, h₁, h₂]
      | tmul s m =>
        induction a' using TensorProduct.inductionOn with
        | add a₁ a₂ h₁ h₂ =>
          have hfv : ∀ u v : BaseDGModCarrier k (B.vertexProj i), fval (u + v) = fval u + fval v :=
            fun u v ↦ map_add (inclZ.baseChange k) u.val v.val
          rw [MulOpposite.op_add, add_smul, hfv, mul_add, h₁, h₂]
        | tmul r b =>
          rw [BaseDGModCarrier.op_tmul_smul_tmul]
          change (r * s) ⊗ₜ[ℤ] (⟨m.val.1 * b.val⟩ : AsRing B.toDGA.A) =
            (s ⊗ₜ[ℤ] (⟨m.val.1⟩ : AsRing B.toDGA.A)) * (r ⊗ₜ[ℤ] b)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_comm s r]; rfl
    have hfwd_d : ∀ x : BaseDGModCarrier k (B.vertexProj i),
        fwdLin (BaseDGModCarrier.diff k (B.vertexProj i) x) = ((baseChangeFD k B).vertexProj i').d (fwdLin x) := fun x ↦ by
      apply Subtype.ext
      rcases x with ⟨z⟩
      change inclZ.baseChange k (BaseDGModCarrier.diff k (B.vertexProj i) ⟨z⟩).val =
        BaseDGACarrier.diff k B.toDGA (inclZ.baseChange k z)
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ =>
        change inclZ.baseChange k (BaseDGModCarrier.diff k (B.vertexProj i) (⟨z₁⟩ + ⟨z₂⟩)).val =
          BaseDGACarrier.diff k B.toDGA (inclZ.baseChange k (z₁ + z₂))
        rw [map_add, BaseDGModCarrier.val_add, map_add, map_add, map_add, h₁, h₂]
      | tmul r m =>
        rw [BaseDGModCarrier.diff_tmul]
        change inclZ.baseChange k (r ⊗ₜ[ℤ] (⟨(B.vertexProj i).d m.val⟩ : AsAb (B.vertexProj i).M)) =
          BaseDGACarrier.diff k B.toDGA (inclZ.baseChange k (r ⊗ₜ[ℤ] m))
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        change r ⊗ₜ[ℤ] (⟨B.toDGA.d m.val.1⟩ : AsRing B.toDGA.A) =
          BaseDGACarrier.diff k B.toDGA (r ⊗ₜ[ℤ] (⟨m.val.1⟩ : AsRing B.toDGA.A))
        rw [BaseDGACarrier.diff_tmul]
    let eVP : Line.baseChangeDGMod k (B.vertexProj i) ≅ (baseChangeFD k B).vertexProj i' :=
      { hom :=
          { toFun := fwdLin
            map_smul := hfwd_smul
            map_grading := fun n x hx ↦ by
              rcases hx with ⟨u, rfl⟩
              change inclZ.baseChange k (BaseDGModCarrier.modInclR k (B.vertexProj i) n u).val ∈
                BaseDGACarrier.grading k B.toDGA n
              induction u using TensorProduct.inductionOn with
              | add u₁ u₂ h₁ h₂ =>
                rw [map_add, BaseDGModCarrier.val_add, map_add]
                exact Submodule.add_mem _ h₁ h₂
              | tmul r m =>
                change (r ⊗ₜ[ℤ] (⟨m.val.1.1⟩ : AsRing B.toDGA.A)) ∈ BaseDGACarrier.grading k B.toDGA n
                exact BaseDGACarrier.tmul_mem_grading r m.val.2
            map_d := LinearMap.ext hfwd_d }
        inv :=
          { toFun := bwdLin
            map_smul := fun y a ↦ by
              have h1 := congrArg bwdLin (hfwd_smul (bwdLin y) a)
              rw [hleft, hright y] at h1; exact h1.symm
            map_grading := fun n y hy ↦ by
              rcases hy with ⟨u, hu⟩
              have hy1 : y.1 = BaseDGACarrier.inclR k B.toDGA n u := hu.symm
              change (⟨projZ.baseChange k y.1⟩ : BaseDGModCarrier k (B.vertexProj i)) ∈
                BaseDGModCarrier.grading k (B.vertexProj i) n
              rw [hy1]
              clear hy1 hu y
              induction u using TensorProduct.inductionOn with
              | add u₁ u₂ h₁ h₂ =>
                have : (⟨projZ.baseChange k (BaseDGACarrier.inclR k B.toDGA n (u₁ + u₂))⟩ :
                    BaseDGModCarrier k (B.vertexProj i)) =
                  ⟨projZ.baseChange k (BaseDGACarrier.inclR k B.toDGA n u₁)⟩ +
                  ⟨projZ.baseChange k (BaseDGACarrier.inclR k B.toDGA n u₂)⟩ := by
                  apply BaseDGModCarrier.ext; rw [map_add, map_add]; rfl
                rw [this]; exact Submodule.add_mem _ h₁ h₂
              | tmul r a =>
                have hmem : (⟨B.idem i * a.val.1, by
                    change B.idem i * (B.idem i * a.val.1) = B.idem i * a.val.1
                    rw [← mul_assoc, B.idem_self]⟩ : (B.vertexProj i).M) ∈
                    (B.vertexProj i).grading n := by
                  change B.idem i * a.val.1 ∈ B.toDGA.grading n
                  have := SetLike.mul_mem_graded (B.idem_deg0 i) a.val.2
                  rwa [zero_add] at this
                exact BaseDGModCarrier.tmul_mem_grading r hmem
            map_d := LinearMap.ext fun y ↦ by
              have h1 := congrArg bwdLin (hfwd_d (bwdLin y))
              rw [hleft (BaseDGModCarrier.diff k (B.vertexProj i) (bwdLin y)), hright y] at h1
              exact h1.symm }
        hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hleft)
        inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hright) }
    exact (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj (A := baseChangeFD k B) i').iso eVP.symm
  | @iso K L e _ ih =>
    exact ih.iso (baseChangeDGModIso k e)
  | @shift K _ s ih =>
    exact (ih.shift s).iso (baseChangeDGMod_shift_iso k K s).symm
  | @directSumFin m F _ ih =>
    let G := fun s : Fin m ↦ Line.baseChangeDGMod k (F s)
    let fwdLin : BaseDGModCarrier k (directSumObj F) →ₗ[k] (⨁ t : Fin m, (G t).M) :=
      ∑ s : Fin m, (DirectSum.lof k (Fin m) (fun t ↦ (G t).M) s).comp
        (baseChangeDGModMap k (directSumProjC F s)).toFun
    let bwdLin : (⨁ t : Fin m, (G t).M) →ₗ[k] BaseDGModCarrier k (directSumObj F) :=
      DirectSum.toModule k (Fin m) _ fun s ↦ (baseChangeDGModMap k (directSumInj F s)).toFun
    have hfwd_apply : ∀ x : BaseDGModCarrier k (directSumObj F),
        fwdLin x = ∑ s : Fin m, DirectSum.of (fun t ↦ (G t).M) s
          ((baseChangeDGModMap k (directSumProjC F s)).toFun x) := fun x ↦ by
      simp only [fwdLin, LinearMap.sum_apply, LinearMap.comp_apply, DirectSum.lof_eq_of]
    have hbwd_of : ∀ (t : Fin m) (x : (G t).M),
        bwdLin (DirectSum.of (fun j ↦ (G j).M) t x) =
          (baseChangeDGModMap k (directSumInj F t)).toFun x := fun t x ↦
      DirectSum.toModule_lof (R := k) (ι := Fin m) (M := fun j ↦ (G j).M) t x
    have hleft : ∀ x, bwdLin (fwdLin x) = x := fun x ↦ by
      rcases x with ⟨z⟩
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ =>
        change bwdLin (fwdLin (⟨z₁⟩ + ⟨z₂⟩)) = ⟨z₁⟩ + ⟨z₂⟩
        rw [map_add, map_add, h₁, h₂]
      | tmul r y =>
        rw [hfwd_apply, map_sum]
        have hterm : ∀ s : Fin m,
            bwdLin (DirectSum.of (fun t ↦ (G t).M) s
              ((baseChangeDGModMap k (directSumProjC F s)).toFun ⟨r ⊗ₜ[ℤ] y⟩)) =
              ⟨r ⊗ₜ[ℤ] ⟨(directSumProjC F s ≫ directSumInj F s).toFun y.val⟩⟩ := fun s ↦ by
          rw [hbwd_of, baseChangeDGModMap_tmul, baseChangeDGModMap_tmul]; rfl
        simp_rw [hterm]
        apply BaseDGModCarrier.ext
        have hsum : ∀ (t : Finset (Fin m)),
            (∑ s ∈ t, (⟨r ⊗ₜ[ℤ] ⟨(directSumProjC F s ≫ directSumInj F s).toFun y.val⟩⟩ :
              BaseDGModCarrier k (directSumObj F))).val =
            r ⊗ₜ[ℤ] ⟨(∑ s ∈ t, (directSumProjC F s ≫ directSumInj F s)).toFun y.val⟩ := fun t ↦ by
          classical
          induction t using Finset.induction_on with
          | empty => simp; exact (TensorProduct.tmul_zero _ _).symm
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, BaseDGModCarrier.val_add, ih]
            change r ⊗ₜ[ℤ] (⟨(directSumProjC F a ≫ directSumInj F a).toFun y.val⟩ : AsAb (directSumObj F).M) +
              r ⊗ₜ[ℤ] (⟨(∑ s ∈ t, directSumProjC F s ≫ directSumInj F s).toFun y.val⟩ : AsAb (directSumObj F).M) =
              r ⊗ₜ[ℤ] (⟨(directSumProjC F a ≫ directSumInj F a).toFun y.val +
                (∑ s ∈ t, directSumProjC F s ≫ directSumInj F s).toFun y.val⟩ : AsAb (directSumObj F).M)
            rw [← TensorProduct.tmul_add]; rfl
        rw [hsum, directSum_sum_proj_comp_injC F]; rfl
    have hright : ∀ w, fwdLin (bwdLin w) = w := fun w ↦ by
      induction w using DirectSum.induction_on with
      | zero => simp
      | add u v hu hv => rw [map_add, map_add, hu, hv]
      | of t x =>
        rcases x with ⟨z⟩
        change fwdLin (bwdLin (DirectSum.of (fun j ↦ (G j).M) t ⟨z⟩)) =
          DirectSum.of (fun j ↦ (G j).M) t ⟨z⟩
        induction z using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ =>
          change fwdLin (bwdLin (DirectSum.of (fun j ↦ (G j).M) t (⟨z₁⟩ + ⟨z₂⟩))) =
            DirectSum.of (fun j ↦ (G j).M) t (⟨z₁⟩ + ⟨z₂⟩)
          rw [map_add, map_add, map_add, h₁, h₂]
        | tmul r y =>
          rw [hbwd_of, baseChangeDGModMap_tmul, hfwd_apply]
          rw [Finset.sum_eq_single t]
          · rw [baseChangeDGModMap_tmul]
            have h1 : (directSumProjC F t).toFun ((directSumInj F t).toFun y.val) = y.val :=
              congrArg (fun φ : F t ⟶ F t ↦ φ.toFun y.val) (directSumInj_comp_projC F t)
            rw [h1]
          · intro s _ hst
            rw [baseChangeDGModMap_tmul]
            have h0 : (directSumProjC F s).toFun ((directSumInj F t).toFun y.val) = 0 :=
              @DirectSum.of_eq_of_ne (Fin m) (fun j ↦ (F j).M) _ _ t s y.val hst
            rw [h0]
            have h0' : (⟨r ⊗ₜ[ℤ] (⟨0⟩ : AsAb (F s).M)⟩ : BaseDGModCarrier k (F s)) = 0 :=
              BaseDGModCarrier.ext (TensorProduct.tmul_zero _ _)
            rw [h0', map_zero]
          · intro hnot; exact absurd (Finset.mem_univ t) hnot
    let _ := (directSumObj G).rmodule
    have hfwd_smul : ∀ (x : BaseDGModCarrier k (directSumObj F)) (a : (Line.baseChangeDGA k B.toDGA).A),
        fwdLin (MulOpposite.op a • x) = MulOpposite.op a • fwdLin x := fun x a ↦ by
      apply DirectSum.ext; intro t
      rw [hfwd_apply, hfwd_apply]
      rw [DirectSum.smul_apply, DirectSum.sum_apply, DirectSum.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hst : t = s
      · subst hst
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same,
          (baseChangeDGModMap k (directSumProjC F t)).map_smul]
      · rw [DirectSum.of_eq_of_ne _ _ _ hst, DirectSum.of_eq_of_ne _ _ _ hst, smul_zero]
    let eDS : Line.baseChangeDGMod k (directSumObj F) ≅ directSumObj G :=
      { hom :=
          { toFun := fwdLin
            map_smul := hfwd_smul
            map_grading := fun n x hx t ↦ by
              rw [hfwd_apply, DirectSum.sum_apply, Finset.sum_eq_single t]
              · rw [DirectSum.of_eq_same]
                exact (baseChangeDGModMap k (directSumProjC F t)).map_grading n x hx
              · intro s _ hst
                rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hst)]
              · intro hnot; exact absurd (Finset.mem_univ t) hnot
            map_d := LinearMap.ext fun x ↦ by
              change fwdLin ((Line.baseChangeDGMod k (directSumObj F)).d x) = directSumD G (fwdLin x)
              rw [hfwd_apply, hfwd_apply, map_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [directSumD_of]
              have hd := LinearMap.congr_fun (baseChangeDGModMap k (directSumProjC F s)).map_d x
              exact congrArg (DirectSum.of (fun j ↦ (G j).M) s) hd }
        inv :=
          { toFun := bwdLin
            map_smul := fun w a ↦ by
              have h1 := congrArg bwdLin (hfwd_smul (bwdLin w) a)
              rw [hleft, hright] at h1; exact h1.symm
            map_grading := fun n w hw ↦ by
              let w' : ⨁ s : Fin m, (G s).M := w
              have hwsum : w' = ∑ s : Fin m, DirectSum.of (fun j ↦ (G j).M) s (w' s) := by
                apply DirectSum.ext; intro t
                rw [DirectSum.sum_apply, Finset.sum_eq_single t]
                · exact (@DirectSum.of_eq_same (Fin m) (fun j ↦ (G j).M) _ _ t (w' t)).symm
                · intro s _ hst; exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hst)
                · intro hnot; exact absurd (Finset.mem_univ t) hnot
              change bwdLin w' ∈ (Line.baseChangeDGMod k (directSumObj F)).grading n
              rw [hwsum, map_sum]
              refine Submodule.sum_mem _ fun s _ ↦ ?_
              rw [hbwd_of]
              exact (baseChangeDGModMap k (directSumInj F s)).map_grading n (w' s) (hw s)
            map_d := LinearMap.ext fun w ↦ by
              let w' : ⨁ s : Fin m, (G s).M := w
              change bwdLin (directSumD G w') = (Line.baseChangeDGMod k (directSumObj F)).d (bwdLin w')
              induction w' using DirectSum.induction_on with
              | zero => simp
              | add u v hu hv =>
                rw [map_add, map_add, map_add, map_add, hu, hv]
              | of s x =>
                rw [directSumD_of, hbwd_of, hbwd_of]
                exact LinearMap.congr_fun (baseChangeDGModMap k (directSumInj F s)).map_d x }
        hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hleft)
        inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hright) }
    exact (FiniteDirectedDGA.HasFiniteVertexCell.directSumFin ih).iso eDS.symm
  | @cone K L f _ _ ihK ihL =>
    -- `baseChangeDGMod k (coneModule f) ≅ coneModule (baseChangeDGModMap k f)` via `coneModule_iso_of_gradedSplitSES`!
    let c := DifferentialGradedModule.cone f
    let pL : AsAb (coneModule f).M →ₗ[ℤ] AsAb L.M :=
      ({ toFun := fun z ↦ ⟨(c.coordinates z.val).1⟩
         map_zero' := AsAb.ext (by simp)
         map_add' := fun a b ↦ AsAb.ext (by simp) } : AsAb (coneModule f).M →+ AsAb L.M).toIntLinearMap
    let pK : AsAb (coneModule f).M →ₗ[ℤ] AsAb (K.shift 1).M :=
      ({ toFun := fun z ↦ ⟨(c.coordinates z.val).2⟩
         map_zero' := AsAb.ext (by simp)
         map_add' := fun a b ↦ AsAb.ext (by simp) } : AsAb (coneModule f).M →+ AsAb (K.shift 1).M).toIntLinearMap
    let iL : AsAb L.M →ₗ[ℤ] AsAb (coneModule f).M :=
      ({ toFun := fun l ↦ ⟨c.coordinates.symm (l.val, 0)⟩
         map_zero' := AsAb.ext (by simp)
         map_add' := fun a b ↦ AsAb.ext (by
           change c.coordinates.symm (a.val + b.val, 0) =
             c.coordinates.symm (a.val, 0) + c.coordinates.symm (b.val, 0)
           rw [← map_add]; congr 1; ext <;> simp) } : AsAb L.M →+ AsAb (coneModule f).M).toIntLinearMap
    let iK : AsAb (K.shift 1).M →ₗ[ℤ] AsAb (coneModule f).M :=
      ({ toFun := fun x ↦ ⟨c.coordinates.symm (0, x.val)⟩
         map_zero' := AsAb.ext (by simp)
         map_add' := fun a b ↦ AsAb.ext (by
           change c.coordinates.symm (0, a.val + b.val) =
             c.coordinates.symm (0, a.val) + c.coordinates.symm (0, b.val)
           rw [← map_add]; congr 1; ext <;> simp) } : AsAb (K.shift 1).M →+ AsAb (coneModule f).M).toIntLinearMap
    let K1 := DifferentialGradedModule.shift (Line.baseChangeDGMod k K) 1
    let eCone : (Line.baseChangeDGMod k (coneModule f)).M ≃ₗ[k]
        (Line.baseChangeDGMod k L).M × K1.M :=
      LinearEquiv.ofLinearMap
        { toFun := fun z ↦ (⟨pL.baseChange k z.val⟩, ⟨pK.baseChange k z.val⟩)
          map_add' := fun a b ↦ Prod.ext (BaseDGModCarrier.ext (map_add _ _ _)) (BaseDGModCarrier.ext (map_add _ _ _))
          map_smul' := fun r a ↦ Prod.ext (BaseDGModCarrier.ext (map_smul _ _ _)) (BaseDGModCarrier.ext (map_smul _ _ _)) }
        { toFun := fun w ↦ ⟨iL.baseChange k w.1.val + iK.baseChange k w.2.val⟩
          map_add' := fun a b ↦ BaseDGModCarrier.ext (by
            change iL.baseChange k (a.1.val + b.1.val) + iK.baseChange k (a.2.val + b.2.val) =
              (iL.baseChange k a.1.val + iK.baseChange k a.2.val) + (iL.baseChange k b.1.val + iK.baseChange k b.2.val)
            rw [map_add, map_add]; abel)
          map_smul' := fun r a ↦ BaseDGModCarrier.ext (by
            change iL.baseChange k (r • a.1.val) + iK.baseChange k (r • a.2.val) =
              r • (iL.baseChange k a.1.val + iK.baseChange k a.2.val)
            rw [map_smul, map_smul, smul_add]) }
        (LinearMap.ext fun w ↦ by
          rcases w with ⟨⟨u⟩, ⟨v⟩⟩
          apply Prod.ext
          · apply BaseDGModCarrier.ext
            change pL.baseChange k (iL.baseChange k u + iK.baseChange k v) = u
            rw [map_add, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
              ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
            have h1 : pL.comp iL = LinearMap.id := LinearMap.ext fun a ↦ AsAb.ext (by
              change (c.coordinates (c.coordinates.symm (a.val, 0))).1 = a.val; rw [c.coordinates.apply_symm_apply])
            have h2 : pL.comp iK = 0 := LinearMap.ext fun a ↦ AsAb.ext (by
              change (c.coordinates (c.coordinates.symm (0, a.val))).1 = 0; rw [c.coordinates.apply_symm_apply])
            rw [h1, h2, LinearMap.baseChange_id, LinearMap.baseChange_zero, LinearMap.id_apply,
              LinearMap.zero_apply, add_zero]
          · apply BaseDGModCarrier.ext
            change pK.baseChange k (iL.baseChange k u + iK.baseChange k v) = v
            rw [map_add, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
              ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
            have h1 : pK.comp iL = 0 := LinearMap.ext fun a ↦ AsAb.ext (by
              change (c.coordinates (c.coordinates.symm (a.val, 0))).2 = 0; rw [c.coordinates.apply_symm_apply])
            have h2 : pK.comp iK = LinearMap.id := LinearMap.ext fun a ↦ AsAb.ext (by
              change (c.coordinates (c.coordinates.symm (0, a.val))).2 = a.val; rw [c.coordinates.apply_symm_apply])
            rw [h1, h2, LinearMap.baseChange_zero, LinearMap.baseChange_id, LinearMap.zero_apply,
              LinearMap.id_apply, zero_add])
        (LinearMap.ext fun z ↦ by
          rcases z with ⟨z⟩
          apply BaseDGModCarrier.ext
          change iL.baseChange k (pL.baseChange k z) + iK.baseChange k (pK.baseChange k z) = z
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.comp_apply,
            ← LinearMap.baseChange_comp, ← LinearMap.add_apply, ← LinearMap.baseChange_add]
          have h1 : iL.comp pL + iK.comp pK = LinearMap.id := LinearMap.ext fun a ↦ AsAb.ext (by
            change c.coordinates.symm ((c.coordinates a.val).1, 0) + c.coordinates.symm (0, (c.coordinates a.val).2) = a.val
            apply c.coordinates.injective
            rw [map_add, c.coordinates.apply_symm_apply, c.coordinates.apply_symm_apply]
            ext <;> simp)
          rw [h1, LinearMap.baseChange_id, LinearMap.id_apply])
    refine hasFiniteVertexCell_of_gradedSplitSES ihL (ihK.shift 1) eCone ?_ ?_ ?_ ?_
    · intro z a
      rcases z with ⟨z⟩
      let _ := K1.rmodule
      let a' : (Line.baseChangeDGA k B.toDGA).A := a
      change eCone (MulOpposite.op a' • (⟨z⟩ : BaseDGModCarrier k (coneModule f))) =
        (MulOpposite.op a' • (eCone ⟨z⟩).1, MulOpposite.op a' • (eCone ⟨z⟩).2)
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ =>
        change eCone (MulOpposite.op a' • ((⟨z₁⟩ : BaseDGModCarrier k (coneModule f)) + ⟨z₂⟩)) =
          (MulOpposite.op a' • (eCone ((⟨z₁⟩ : BaseDGModCarrier k (coneModule f)) + ⟨z₂⟩)).1,
           MulOpposite.op a' • (eCone ((⟨z₁⟩ : BaseDGModCarrier k (coneModule f)) + ⟨z₂⟩)).2)
        rw [smul_add, map_add, map_add, Prod.fst_add, Prod.snd_add, smul_add, smul_add,
          ← Prod.mk_add_mk, h₁, h₂]
      | tmul s x =>
        induction a' using TensorProduct.inductionOn with
        | add a₁ a₂ h₁ h₂ =>
          rw [MulOpposite.op_add, add_smul, map_add, add_smul, add_smul, ← Prod.mk_add_mk, h₁, h₂]
        | tmul r b =>
          apply Prod.ext
          · apply BaseDGModCarrier.ext
            change pL.baseChange k (MulOpposite.op (r ⊗ₜ[ℤ] b) • (⟨s ⊗ₜ[ℤ] x⟩ : BaseDGModCarrier k (coneModule f))).val =
              (MulOpposite.op (r ⊗ₜ[ℤ] b) • (⟨pL.baseChange k (s ⊗ₜ[ℤ] x)⟩ : BaseDGModCarrier k L)).val
            rw [BaseDGModCarrier.op_tmul_smul_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
              BaseDGModCarrier.op_tmul_smul_tmul]; rfl
          · apply BaseDGModCarrier.ext
            change pK.baseChange k (MulOpposite.op (r ⊗ₜ[ℤ] b) • (⟨s ⊗ₜ[ℤ] x⟩ : BaseDGModCarrier k (coneModule f))).val =
              (MulOpposite.op (r ⊗ₜ[ℤ] b) • (⟨pK.baseChange k (s ⊗ₜ[ℤ] x)⟩ : BaseDGModCarrier k K)).val
            rw [BaseDGModCarrier.op_tmul_smul_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
            have hpk : pK x = ⟨(c.coordinates x.val).2⟩ := rfl
            rw [hpk, BaseDGModCarrier.op_tmul_smul_tmul]; rfl
    · intro n z
      constructor
      · intro hz
        rcases hz with ⟨u, rfl⟩
        induction u using TensorProduct.inductionOn with
        | add u₁ u₂ h₁ h₂ =>
          rw [map_add, map_add, Prod.fst_add, Prod.snd_add]
          exact ⟨Submodule.add_mem _ h₁.1 h₂.1, Submodule.add_mem _ h₁.2 h₂.2⟩
        | tmul r x =>
          have hx := (c.grading_iff n x.val.1).mp x.val.2
          exact ⟨BaseDGModCarrier.tmul_mem_grading r hx.1, BaseDGModCarrier.tmul_mem_grading r hx.2⟩
      · rintro ⟨h1, h2⟩
        have hz := (eCone.symm_apply_apply z).symm
        rw [hz]
        have hLmem : ∀ u : BaseDGModCarrier k L, u ∈ BaseDGModCarrier.grading k L n →
            (⟨iL.baseChange k u.val⟩ : BaseDGModCarrier k (coneModule f)) ∈
              BaseDGModCarrier.grading k (coneModule f) n := fun u hu ↦ by
          rcases hu with ⟨v, rfl⟩
          induction v using TensorProduct.inductionOn with
          | add v₁ v₂ ha hb =>
            have : (⟨iL.baseChange k (BaseDGModCarrier.modInclR k L n (v₁ + v₂)).val⟩ :
                BaseDGModCarrier k (coneModule f)) =
              ⟨iL.baseChange k (BaseDGModCarrier.modInclR k L n v₁).val⟩ +
              ⟨iL.baseChange k (BaseDGModCarrier.modInclR k L n v₂).val⟩ :=
              BaseDGModCarrier.ext (by rw [map_add, BaseDGModCarrier.val_add, map_add]; rfl)
            rw [this]; exact Submodule.add_mem _ ha hb
          | tmul r l =>
            have hmem : c.coordinates.symm (l.val.1, 0) ∈ (coneModule f).grading n := by
              rw [c.grading_iff, c.coordinates.apply_symm_apply]; exact ⟨l.val.2, zero_mem _⟩
            exact BaseDGModCarrier.tmul_mem_grading r hmem
        have hKmem : ∀ u : BaseDGModCarrier k K, u ∈ BaseDGModCarrier.grading k K (n + 1) →
            (⟨iK.baseChange k u.val⟩ : BaseDGModCarrier k (coneModule f)) ∈
              BaseDGModCarrier.grading k (coneModule f) n := fun u hu ↦ by
          rcases hu with ⟨v, rfl⟩
          induction v using TensorProduct.inductionOn with
          | add v₁ v₂ ha hb =>
            have : (⟨iK.baseChange k (BaseDGModCarrier.modInclR k K (n + 1) (v₁ + v₂)).val⟩ :
                BaseDGModCarrier k (coneModule f)) =
              ⟨iK.baseChange k (BaseDGModCarrier.modInclR k K (n + 1) v₁).val⟩ +
              ⟨iK.baseChange k (BaseDGModCarrier.modInclR k K (n + 1) v₂).val⟩ :=
              BaseDGModCarrier.ext (by rw [map_add, BaseDGModCarrier.val_add, map_add]; rfl)
            rw [this]; exact Submodule.add_mem _ ha hb
          | tmul r x =>
            have hmem : c.coordinates.symm (0, x.val.1) ∈ (coneModule f).grading n := by
              rw [c.grading_iff, c.coordinates.apply_symm_apply]; exact ⟨zero_mem _, x.val.2⟩
            exact BaseDGModCarrier.tmul_mem_grading r hmem
        have hadd : eCone.symm (eCone z) =
            (⟨iL.baseChange k (eCone z).1.val⟩ : BaseDGModCarrier k (coneModule f)) +
            ⟨iK.baseChange k (eCone z).2.val⟩ := rfl
        rw [hadd]
        exact Submodule.add_mem _ (hLmem _ h1) (hKmem _ h2)
    · intro u
      rcases u with ⟨u⟩
      change eCone (BaseDGModCarrier.diff k (coneModule f) (eCone.symm (⟨u⟩, 0))) =
        (BaseDGModCarrier.diff k L ⟨u⟩, 0)
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ =>
        change eCone (BaseDGModCarrier.diff k (coneModule f) (eCone.symm ((⟨u₁⟩ + ⟨u₂⟩), 0))) =
          (BaseDGModCarrier.diff k L (⟨u₁⟩ + ⟨u₂⟩), 0)
        have hpair : ((⟨u₁⟩ + ⟨u₂⟩, 0) : BaseDGModCarrier k L × K1.M) = (⟨u₁⟩, 0) + (⟨u₂⟩, 0) := by
          ext <;> simp
        rw [hpair, map_add, map_add, map_add, map_add, h₁, h₂, Prod.mk_add_mk, add_zero]
      | tmul r l =>
        apply Prod.ext
        · apply BaseDGModCarrier.ext
          change pL.baseChange k (BaseDGModCarrier.diff k (coneModule f) ⟨iL.baseChange k (r ⊗ₜ[ℤ] l) + iK.baseChange k 0⟩).val =
            (BaseDGModCarrier.diff k L ⟨r ⊗ₜ[ℤ] l⟩).val
          rw [map_zero, add_zero, LinearMap.baseChange_tmul, BaseDGModCarrier.diff_tmul,
            BaseDGModCarrier.diff_tmul, LinearMap.baseChange_tmul]
          have hd : c.coordinates ((coneModule f).d (c.coordinates.symm (l.val, 0))) = (L.d l.val, 0) := by
            have h1 : c.coordinates ((coneModule f).d (c.coordinates.symm (l.val, 0))) =
                (L.d (c.coordinates (c.coordinates.symm (l.val, 0))).1 +
                  f.toFun (c.coordinates (c.coordinates.symm (l.val, 0))).2,
                 -(K.d (c.coordinates (c.coordinates.symm (l.val, 0))).2)) := rfl
            rw [h1, c.coordinates.apply_symm_apply]; simp
          change r ⊗ₜ[ℤ] (⟨(c.coordinates ((coneModule f).d (c.coordinates.symm (l.val, 0)))).1⟩ : AsAb L.M) = _
          rw [hd]
        · apply BaseDGModCarrier.ext
          change pK.baseChange k (BaseDGModCarrier.diff k (coneModule f) ⟨iL.baseChange k (r ⊗ₜ[ℤ] l) + iK.baseChange k 0⟩).val = 0
          rw [map_zero, add_zero, LinearMap.baseChange_tmul, BaseDGModCarrier.diff_tmul,
            LinearMap.baseChange_tmul]
          have hd : (c.coordinates ((coneModule f).d (c.coordinates.symm (l.val, 0)))).2 = 0 := by
            have h1 : (c.coordinates ((coneModule f).d (c.coordinates.symm (l.val, 0)))).2 =
                -(K.d (c.coordinates (c.coordinates.symm (l.val, 0))).2) := rfl
            rw [h1, c.coordinates.apply_symm_apply]; simp
          change r ⊗ₜ[ℤ] (⟨(c.coordinates ((coneModule f).d (c.coordinates.symm (l.val, 0)))).2⟩ : AsAb (K.shift 1).M) = 0
          rw [hd]; exact TensorProduct.tmul_zero _ _
    · intro q
      rcases q with ⟨q⟩
      change (eCone (BaseDGModCarrier.diff k (coneModule f) (eCone.symm (0, ⟨q⟩)))).2 = K1.d ⟨q⟩
      induction q using TensorProduct.inductionOn with
      | add q₁ q₂ h₁ h₂ =>
        change (eCone (BaseDGModCarrier.diff k (coneModule f) (eCone.symm (0, ⟨q₁⟩ + ⟨q₂⟩)))).2 =
          K1.d (⟨q₁⟩ + ⟨q₂⟩)
        have hpair : ((0, ⟨q₁⟩ + ⟨q₂⟩) : BaseDGModCarrier k L × K1.M) = (0, ⟨q₁⟩) + (0, ⟨q₂⟩) := by
          ext <;> simp
        rw [hpair, map_add, map_add, map_add, map_add, Prod.snd_add, h₁, h₂]
      | tmul r x =>
        apply BaseDGModCarrier.ext
        change pK.baseChange k (BaseDGModCarrier.diff k (coneModule f) ⟨iL.baseChange k 0 + iK.baseChange k (r ⊗ₜ[ℤ] x)⟩).val =
          (((1 : ℤ).negOnePow : ℤ) • BaseDGModCarrier.diff k K ⟨r ⊗ₜ[ℤ] x⟩).val
        rw [map_zero, zero_add, LinearMap.baseChange_tmul, BaseDGModCarrier.diff_tmul,
          BaseDGModCarrier.diff_tmul, LinearMap.baseChange_tmul]
        have hd : (c.coordinates ((coneModule f).d (c.coordinates.symm (0, x.val)))).2 = -(K.d x.val) := by
          have h1 : (c.coordinates ((coneModule f).d (c.coordinates.symm (0, x.val)))).2 =
              -(K.d (c.coordinates (c.coordinates.symm (0, x.val))).2) := rfl
          rw [h1, c.coordinates.apply_symm_apply]
        have hneg : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
        change r ⊗ₜ[ℤ] (⟨(c.coordinates ((coneModule f).d (c.coordinates.symm (0, x.val)))).2⟩ : AsAb (K.shift 1).M) =
          ((1 : ℤ).negOnePow : ℤ) • (r ⊗ₜ[ℤ] (⟨K.d x.val⟩ : AsAb K.M))
        rw [hd, hneg, neg_one_zsmul, ← TensorProduct.tmul_neg]; rfl

/-- Left `BaseDGACarrier k B`-action on `Line.baseChangeDGMod k J.rightModule`. -/
def baseChangeLeftAct {B : DifferentialGradedAlgebra.{0, 0} ℤ}
    (J : DifferentialGraded.Bimodule B B) :
    (Line.baseChangeDGA k B).A →ₗ[k]
      ((Line.baseChangeDGMod k J.rightModule).M →ₗ[k] (Line.baseChangeDGMod k J.rightModule).M) :=
  let M := Line.baseChangeDGMod k J.rightModule
  let actZ (a : B.A) : AsAb J.rightModule.M →ₗ[ℤ] AsAb J.rightModule.M :=
    ({ toFun := fun j ↦ ⟨SquareZeroExtCarrier.leftAct (J := J) a j.val⟩
       map_zero' := AsAb.ext (SquareZeroExtCarrier.leftAct_zero_right a)
       map_add' := fun j₁ j₂ ↦ AsAb.ext (SquareZeroExtCarrier.leftAct_add_right a j₁.val j₂.val) } :
      AsAb J.rightModule.M →+ AsAb J.rightModule.M).toIntLinearMap
  let actBil : k →ₗ[ℤ] AsRing B.A →ₗ[ℤ] (M.M →ₗ[k] M.M) :=
    { toFun := fun r ↦
        ({ toFun := fun a ↦
             r • (BaseDGModCarrier.toTensorEquiv.symm.toLinearMap.comp
               (((actZ a.val).baseChange k).comp BaseDGModCarrier.toTensorEquiv.toLinearMap))
           map_zero' := LinearMap.ext fun x ↦ by
             rcases x with ⟨z⟩
             apply BaseDGModCarrier.ext
             change r • ((actZ 0).baseChange k z) = 0
             induction z using TensorProduct.inductionOn with
             | add z₁ z₂ h₁ h₂ =>
               rw [map_add, smul_add, h₁, h₂, add_zero]
             | tmul s j =>
               rw [LinearMap.baseChange_tmul]
               have h0 : actZ 0 j = 0 := AsAb.ext (SquareZeroExtCarrier.leftAct_zero_left j.val)
               rw [h0, TensorProduct.tmul_zero, smul_zero]
           map_add' := fun a₁ a₂ ↦ LinearMap.ext fun x ↦ by
             rcases x with ⟨z⟩
             apply BaseDGModCarrier.ext
             change r • ((actZ (a₁.val + a₂.val)).baseChange k z) =
               r • ((actZ a₁.val).baseChange k z) + r • ((actZ a₂.val).baseChange k z)
             induction z using TensorProduct.inductionOn with
             | add z₁ z₂ h₁ h₂ =>
               rw [map_add, map_add, map_add, smul_add, smul_add, smul_add, h₁, h₂]; abel
             | tmul s j =>
               rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
               have hadd : actZ (a₁.val + a₂.val) j = actZ a₁.val j + actZ a₂.val j :=
                 AsAb.ext (SquareZeroExtCarrier.leftAct_add_left a₁.val a₂.val j.val)
               rw [hadd, TensorProduct.tmul_add, smul_add] } :
          AsRing B.A →+ (M.M →ₗ[k] M.M)).toIntLinearMap
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun a ↦ LinearMap.ext fun x ↦ by
        let φ : M.M →ₗ[k] M.M := BaseDGModCarrier.toTensorEquiv.symm.toLinearMap.comp
          (((actZ a.val).baseChange k).comp BaseDGModCarrier.toTensorEquiv.toLinearMap)
        change ((r₁ + r₂) • φ) x = (r₁ • φ + r₂ • φ) x
        rw [add_smul]
      map_smul' := fun n r ↦ LinearMap.ext fun a ↦ LinearMap.ext fun x ↦ by
        let φ : M.M →ₗ[k] M.M := BaseDGModCarrier.toTensorEquiv.symm.toLinearMap.comp
          (((actZ a.val).baseChange k).comp BaseDGModCarrier.toTensorEquiv.toLinearMap)
        change ((n • r) • φ) x = (n • (r • φ)) x
        rw [smul_assoc] }
  { toFun := TensorProduct.lift actBil
    map_add' := fun a₁ a₂ ↦ map_add (TensorProduct.lift actBil) a₁ a₂
    map_smul' := fun r a ↦ by
      rw [RingHom.id_apply]
      induction a using TensorProduct.inductionOn with
      | add a₁ a₂ h₁ h₂ =>
        change TensorProduct.lift actBil (r • (a₁ + a₂)) = r • TensorProduct.lift actBil (a₁ + a₂)
        rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
      | tmul s a' =>
        rw [TensorProduct.smul_tmul', smul_eq_mul]
        change TensorProduct.lift actBil ((r * s) ⊗ₜ[ℤ] a') = r • TensorProduct.lift actBil (s ⊗ₜ[ℤ] a')
        rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
        apply LinearMap.ext; intro x
        let φ : M.M →ₗ[k] M.M := BaseDGModCarrier.toTensorEquiv.symm.toLinearMap.comp
          (((actZ a'.val).baseChange k).comp BaseDGModCarrier.toTensorEquiv.toLinearMap)
        change ((r * s) • φ) x = r • ((s • φ) x)
        rw [mul_smul, LinearMap.smul_apply] }

lemma baseChangeLeftAct_tmul {B : DifferentialGradedAlgebra.{0, 0} ℤ}
    (J : DifferentialGraded.Bimodule B B) (r s : k) (a : B.A) (j : J.rightModule.M) :
    baseChangeLeftAct k J (r ⊗ₜ[ℤ] ⟨a⟩) ⟨s ⊗ₜ[ℤ] ⟨j⟩⟩ =
      ⟨(r * s) ⊗ₜ[ℤ] ⟨SquareZeroExtCarrier.leftAct (J := J) a j⟩⟩ := by
  apply BaseDGModCarrier.ext
  change r • ((({ toFun := fun u : AsAb J.rightModule.M ↦ ⟨SquareZeroExtCarrier.leftAct (J := J) a u.val⟩
                  map_zero' := AsAb.ext (SquareZeroExtCarrier.leftAct_zero_right a)
                  map_add' := fun u₁ u₂ ↦ AsAb.ext (SquareZeroExtCarrier.leftAct_add_right a u₁.val u₂.val) } :
                  AsAb J.rightModule.M →+ AsAb J.rightModule.M).toIntLinearMap).baseChange k (s ⊗ₜ[ℤ] ⟨j⟩)) =
    (r * s) ⊗ₜ[ℤ] ⟨SquareZeroExtCarrier.leftAct (J := J) a j⟩
  rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]; rfl

/-- Base change of a DG `(B, B)`-bimodule `J` (over `ℤ`) to `Line.baseChangeDGA k B`. -/
def baseChangeBimodule {B : DifferentialGradedAlgebra.{0, 0} ℤ}
    (J : DifferentialGraded.Bimodule B B) :
    DifferentialGraded.Bimodule (Line.baseChangeDGA k B) (Line.baseChangeDGA k B) :=
  let Bk := Line.baseChangeDGA k B
  let M := Line.baseChangeDGMod k J.rightModule
  let leftActK := baseChangeLeftAct k J
  have hleftActK_tmul := baseChangeLeftAct_tmul k J
  have hleftActK_gr : ∀ (n p : ℤ) (a : Bk.A), a ∈ Bk.grading n →
      ∀ (x : M.M), x ∈ M.grading p → leftActK a x ∈ M.grading (p + n) := by
    intro n p a ha x hx
    rcases ha with ⟨ua, rfl⟩
    rcases hx with ⟨ux, rfl⟩
    induction ua using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ =>
      rw [map_add, map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂
    | tmul r a' =>
      induction ux using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ =>
        rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂
      | tmul s j =>
        change leftActK (r ⊗ₜ[ℤ] ⟨a'.val.1⟩) ⟨s ⊗ₜ[ℤ] ⟨j.val.1⟩⟩ ∈
          BaseDGModCarrier.grading k J.rightModule (p + n)
        rw [hleftActK_tmul, add_comm p n]
        exact BaseDGModCarrier.tmul_mem_grading (r * s)
          (SquareZeroExtCarrier.leftAct_mem_grading a'.val.2 j.val.2)
  have hleftActK_right : ∀ (a b : Bk.A) (x : M.M),
      leftActK a (MulOpposite.op b • x) = MulOpposite.op b • leftActK a x := by
    intro a b x
    rcases x with ⟨zx⟩
    induction a using TensorProduct.inductionOn with
    | add a₁ a₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply, smul_add, h₁, h₂]
    | tmul r a' =>
      induction zx using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ =>
        change leftActK (r ⊗ₜ[ℤ] a') (MulOpposite.op b • (⟨z₁⟩ + ⟨z₂⟩)) =
          MulOpposite.op b • leftActK (r ⊗ₜ[ℤ] a') (⟨z₁⟩ + ⟨z₂⟩)
        rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
      | tmul s j =>
        induction b using TensorProduct.inductionOn with
        | add b₁ b₂ h₁ h₂ =>
          rw [MulOpposite.op_add, add_smul, map_add, add_smul, h₁, h₂]
        | tmul t b' =>
          change leftActK (r ⊗ₜ[ℤ] a') (MulOpposite.op (t ⊗ₜ[ℤ] b') • (⟨s ⊗ₜ[ℤ] j⟩ : BaseDGModCarrier k J.rightModule)) =
            MulOpposite.op (t ⊗ₜ[ℤ] b') • leftActK (r ⊗ₜ[ℤ] a') ⟨s ⊗ₜ[ℤ] j⟩
          rw [BaseDGModCarrier.op_tmul_smul_tmul, hleftActK_tmul, hleftActK_tmul,
            BaseDGModCarrier.op_tmul_smul_tmul, SquareZeroExtCarrier.leftAct_commutes_right,
            mul_left_comm]
  have hleftActK_one : ∀ x : M.M, leftActK 1 x = x := fun x ↦ by
    rcases x with ⟨z⟩
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      change leftActK 1 (⟨z₁⟩ + ⟨z₂⟩) = ⟨z₁⟩ + ⟨z₂⟩; rw [map_add, h₁, h₂]
    | tmul s j =>
      change leftActK ((1 : k) ⊗ₜ[ℤ] (⟨1⟩ : AsRing B.A)) ⟨s ⊗ₜ[ℤ] j⟩ = ⟨s ⊗ₜ[ℤ] j⟩
      rw [hleftActK_tmul, one_mul, SquareZeroExtCarrier.leftAct_one]
  have hleftActK_mul : ∀ (a b : Bk.A) (x : M.M), leftActK (a * b) x = leftActK a (leftActK b x) := by
    intro a b x
    rcases x with ⟨zx⟩
    induction a using TensorProduct.inductionOn with
    | add a₁ a₂ h₁ h₂ =>
      rw [add_mul, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, h₁, h₂]
    | tmul r₁ a' =>
      induction b using TensorProduct.inductionOn with
      | add b₁ b₂ h₁ h₂ =>
        rw [mul_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, h₁, h₂]
      | tmul r₂ b' =>
        induction zx using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ =>
          change leftActK ((r₁ ⊗ₜ[ℤ] a') * (r₂ ⊗ₜ[ℤ] b')) (⟨z₁⟩ + ⟨z₂⟩) =
            leftActK (r₁ ⊗ₜ[ℤ] a') (leftActK (r₂ ⊗ₜ[ℤ] b') (⟨z₁⟩ + ⟨z₂⟩))
          rw [map_add, map_add, map_add, h₁, h₂]
        | tmul s j =>
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          change leftActK ((r₁ * r₂) ⊗ₜ[ℤ] ⟨a'.val * b'.val⟩) ⟨s ⊗ₜ[ℤ] j⟩ =
            leftActK (r₁ ⊗ₜ[ℤ] a') (leftActK (r₂ ⊗ₜ[ℤ] b') ⟨s ⊗ₜ[ℤ] j⟩)
          rw [hleftActK_tmul, hleftActK_tmul, hleftActK_tmul,
            SquareZeroExtCarrier.leftAct_mul, mul_assoc]
  have hleftActK_d : ∀ (n : ℤ) (a : Bk.A), a ∈ Bk.grading n → ∀ (x : M.M),
      leftActK (Bk.d a) x = M.d (leftActK a x) + ((n + 1).negOnePow : ℤ) • leftActK a (M.d x) := by
    intro n a ha x
    rcases ha with ⟨ua, rfl⟩
    rcases x with ⟨zx⟩
    induction ua using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
        map_add, LinearMap.add_apply, smul_add, h₁, h₂]; abel
    | tmul r a' =>
      change leftActK (Bk.d (r ⊗ₜ[ℤ] ⟨a'.val.1⟩)) ⟨zx⟩ =
        M.d (leftActK (r ⊗ₜ[ℤ] ⟨a'.val.1⟩) ⟨zx⟩) +
          ((n + 1).negOnePow : ℤ) • leftActK (r ⊗ₜ[ℤ] ⟨a'.val.1⟩) (M.d ⟨zx⟩)
      induction zx using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ =>
        change leftActK (Bk.d (r ⊗ₜ[ℤ] ⟨a'.val.1⟩)) (⟨z₁⟩ + ⟨z₂⟩) =
          M.d (leftActK (r ⊗ₜ[ℤ] ⟨a'.val.1⟩) (⟨z₁⟩ + ⟨z₂⟩)) +
            ((n + 1).negOnePow : ℤ) • leftActK (r ⊗ₜ[ℤ] ⟨a'.val.1⟩) (M.d (⟨z₁⟩ + ⟨z₂⟩))
        rw [map_add, map_add, map_add, map_add, map_add, smul_add, h₁, h₂]; abel
      | tmul s j =>
        change leftActK (BaseDGACarrier.diff k B (r ⊗ₜ[ℤ] ⟨a'.val.1⟩)) ⟨s ⊗ₜ[ℤ] j⟩ =
          BaseDGModCarrier.diff k J.rightModule (leftActK (r ⊗ₜ[ℤ] ⟨a'.val.1⟩) ⟨s ⊗ₜ[ℤ] j⟩) +
            ((n + 1).negOnePow : ℤ) • leftActK (r ⊗ₜ[ℤ] ⟨a'.val.1⟩)
              (BaseDGModCarrier.diff k J.rightModule ⟨s ⊗ₜ[ℤ] j⟩)
        rw [BaseDGACarrier.diff_tmul, hleftActK_tmul, hleftActK_tmul,
          BaseDGModCarrier.diff_tmul, BaseDGModCarrier.diff_tmul, hleftActK_tmul]
        apply BaseDGModCarrier.ext
        have hleib := SquareZeroExtCarrier.leftAct_leibniz (J := J) a'.val.2 j.val
        have hneg : ((n + 1).negOnePow : ℤ) = -(n.negOnePow : ℤ) := by
          rw [Int.negOnePow_succ]; simp
        have hsub : SquareZeroExtCarrier.leftAct (J := J) (B.d a'.val.1) j.val =
            J.rightModule.d (SquareZeroExtCarrier.leftAct (J := J) a'.val.1 j.val) +
              ((n + 1).negOnePow : ℤ) • SquareZeroExtCarrier.leftAct (J := J) a'.val.1 (J.rightModule.d j.val) := by
          rw [hneg, neg_zsmul, ← sub_eq_add_neg]
          exact eq_sub_of_add_eq hleib.symm
        change (r * s) ⊗ₜ[ℤ] (⟨SquareZeroExtCarrier.leftAct (J := J) (B.d a'.val.1) j.val⟩ : AsAb J.rightModule.M) =
          (r * s) ⊗ₜ[ℤ] ⟨J.rightModule.d (SquareZeroExtCarrier.leftAct (J := J) a'.val.1 j.val)⟩ +
            ((n + 1).negOnePow : ℤ) • ((r * s) ⊗ₜ[ℤ] ⟨SquareZeroExtCarrier.leftAct (J := J) a'.val.1 (J.rightModule.d j.val)⟩)
        rw [hsub]
        have h1 : (⟨J.rightModule.d (SquareZeroExtCarrier.leftAct (J := J) a'.val.1 j.val) +
              ((n + 1).negOnePow : ℤ) • SquareZeroExtCarrier.leftAct (J := J) a'.val.1 (J.rightModule.d j.val)⟩ : AsAb J.rightModule.M) =
            ⟨J.rightModule.d (SquareZeroExtCarrier.leftAct (J := J) a'.val.1 j.val)⟩ +
              ((n + 1).negOnePow : ℤ) • ⟨SquareZeroExtCarrier.leftAct (J := J) a'.val.1 (J.rightModule.d j.val)⟩ := rfl
        rw [h1, TensorProduct.tmul_add, TensorProduct.tmul_smul]
  let cochainOf (n : ℤ) (a : Bk.grading n) :
      CochainComplex.HomComplex.Cochain M.toCochainComplex M.toCochainComplex n :=
    CochainComplex.HomComplex.Cochain.mk fun p q hpq ↦
      ModuleCat.ofHom
        { toFun := fun x ↦ ⟨leftActK a.1 x.1, by
            have h := hleftActK_gr n p a.1 a.2 x.1 x.2
            rwa [hpq] at h⟩
          map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add (leftActK a.1) x₁.1 x₂.1)
          map_smul' := fun r x ↦ Subtype.ext (map_smul (leftActK a.1) r x.1) }
  let L : Bk.LeftAction M.toCochainComplex :=
    { action := fun n ↦
        { toFun := cochainOf n
          map_add' := fun a b ↦ by
            ext p q hpq x
            apply Subtype.ext
            let x' : M.grading p := x
            change leftActK (a.1 + b.1) x'.1 = leftActK a.1 x'.1 + leftActK b.1 x'.1
            rw [map_add, LinearMap.add_apply]
          map_smul' := fun r a ↦ by
            ext p q hpq x
            apply Subtype.ext
            let x' : M.grading p := x
            change leftActK (r • a.1) x'.1 = r • leftActK a.1 x'.1
            rw [map_smul, LinearMap.smul_apply] }
      map_one := by
        apply CochainComplex.HomComplex.Cochain.ext₀
        intro p; apply ModuleCat.hom_ext; ext x
        apply Subtype.ext
        let x' : M.grading p := x
        exact hleftActK_one x'.1
      map_mul := fun n m a b ↦ by
        ext p q hpq x
        apply Subtype.ext
        let x' : M.grading p := x
        exact hleftActK_mul a.1 b.1 x'.1
      map_d := fun n a ↦ by
        ext p q hpq x
        change ((cochainOf (n + 1) ⟨Bk.d a.1, Bk.d_mem n a.1 a.2⟩).v p q hpq) x =
          ((CochainComplex.HomComplex.δ n (n + 1) (cochainOf n a)).v p q hpq) x
        rw [CochainComplex.HomComplex.δ_v n (n + 1) (by omega) (cochainOf n a) p q hpq (q - 1) (p + 1)
          (by omega) (by omega)]
        apply Subtype.ext
        let x' : M.grading p := x
        let coeM (r : ℤ) (w : M.toCochainComplex.X r) : M.M := (w : M.grading r).1
        have hcoe_add : ∀ (r : ℤ) (u v : M.toCochainComplex.X r), coeM r (u + v) = coeM r u + coeM r v :=
          fun _ _ _ ↦ rfl
        have hcoe_zsmul : ∀ (r : ℤ) (z : ℤ) (u : M.toCochainComplex.X r), coeM r (z • u) = z • coeM r u :=
          fun _ _ _ ↦ rfl
        have hdM : ∀ {i j : ℤ} (hij : i + 1 = j) (w : M.toCochainComplex.X i),
            coeM j ((M.toCochainComplex.d i j) w) = M.d (coeM i w) := fun {i j} hij w ↦ by
          subst hij; simp only [DifferentialGradedModule.toCochainComplex_d]; rfl
        have hco : ∀ {r t : ℤ} (hrt : r + n = t) (w : M.toCochainComplex.X r),
            coeM t (((cochainOf n a).v r t hrt) w) = leftActK a.1 (coeM r w) := fun _ _ ↦ rfl
        change leftActK (Bk.d a.1) x'.1 =
          coeM q ((((cochainOf n a).v p (q - 1) (by omega) ≫ M.toCochainComplex.d (q - 1) q +
            (n + 1).negOnePow • (M.toCochainComplex.d p (p + 1) ≫ (cochainOf n a).v (p + 1) q (by omega))) x))
        simp only [ModuleCat.hom_add, ModuleCat.hom_zsmul, ModuleCat.hom_comp,
          LinearMap.add_apply, LinearMap.comp_apply, Units.smul_def, LinearMap.smul_apply]
        rw [hcoe_add, hcoe_zsmul, hdM (by omega), hco (by omega), hco (by omega), hdM rfl]
        exact hleftActK_d n a.1 a.2 x'.1 }
  { rightModule := M
    leftAction := ⟨L, fun n a ↦
      ⟨⟨leftActK a.1, ⟨fun p x hx ↦ hleftActK_gr n p a.1 a.2 x hx, fun b x ↦ hleftActK_right a.1 b x⟩⟩,
       fun _ _ ↦ rfl⟩⟩ }

lemma baseChangeBimodule_leftAction_v {B : DifferentialGradedAlgebra.{0, 0} ℤ}
    (J : DifferentialGraded.Bimodule B B) (n p : ℤ)
    (a : (Line.baseChangeDGA k B).grading n)
    (x : (baseChangeBimodule k J).rightModule.grading p) :
    (((baseChangeBimodule k J).leftAction.val.action n a).v p (p + n) (by omega) x :
        (baseChangeBimodule k J).rightModule.grading (p + n)).1 =
      baseChangeLeftAct k J a.1 x.1 := rfl

lemma baseChangeBimodule_leftActionTotal {B : DifferentialGradedAlgebra.{0, 0} ℤ}
    (J : DifferentialGraded.Bimodule B B)
    (a : (Line.baseChangeDGA k B).A) (x : (baseChangeBimodule k J).rightModule.M) :
    leftActionTotal (Line.baseChangeDGA k B) (Line.baseChangeDGA k B)
      (baseChangeBimodule k J).rightModule (baseChangeBimodule k J).leftAction.val a x =
      baseChangeLeftAct k J a x := by
  let M := Line.baseChangeDGMod k J.rightModule
  let L := leftActionTotal (Line.baseChangeDGA k B) (Line.baseChangeDGA k B)
    M (baseChangeBimodule k J).leftAction.val
  change L a (show M.M from x) = baseChangeLeftAct k J a (show M.M from x)
  induction a using DirectSum.Decomposition.inductionOn (Line.baseChangeDGA k B).grading with
  | zero => rw [map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  | add a₁ a₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, h₁, h₂]
  | @homogeneous n a =>
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => rw [map_zero, map_zero]
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | @homogeneous p x =>
      exact (leftAction_val (Line.baseChangeDGA k B) (Line.baseChangeDGA k B)
        (baseChangeBimodule k J) n p a x).symm.trans
          (baseChangeBimodule_leftAction_v k J n p a x)

end BaseChangeFDAndBimodule

end IntegralARC.Lift
