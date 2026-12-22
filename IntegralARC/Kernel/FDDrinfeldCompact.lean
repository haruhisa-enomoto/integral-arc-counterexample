/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.FDDrinfeld
public import IntegralARC.Kernel.DrinfeldQuotientCompact
public import IntegralARC.Kernel.DrinfeldTwisted

/-! # Compact localization, opposite symmetry, and twisted-complex extension for `fdDrinAlg`

For any `FiniteDirectedDGA R` `B` and any family `T : ι → FDDrinfeldTest B` of strictly upper
triangular finite twisted complexes over `B`, this file establishes:

1. `fdDrinTestMod_hasFiniteVertexCell`: each `(T k).toTwistCol.module` has a finite
   vertex-projective cell structure over `B`, hence is compact and homotopically projective.
2. `fdCoind_acyclic` and `fdVertexProjective_of_leftOrthogonal`: coinduced modules of acyclic
   graded complexes over `B` are acyclic (using `B.basis` and `B.maxDeg`), so every homotopically
   projective right DG `B`-module is `FDVertexProjective`.
3. `fdTwistHomCx` and `exists_restrict_fdDrin_iso`: restrictions from `fdDrinAlg B T` have acyclic
   Hom complexes out of every `T k`, and conversely every `FDVertexProjective` module with acyclic
   `fdTwistHomCx Y (T k)` lifts strictly to `fdDrinAlg B T`.
4. `fdDrinHom_compactLocalization`, `fdDrinHom_shiftOrthogonal_iff`, and
   `exists_derivedRestriction_fdDrin_iso_iff`: `fdDrinHom B T` is a compact localization with
   explicit locality characterization.
5. `FDDrinfeldTest.reverse` and `fdDrinHom_compactLocalization_opp`: `oppHom (fdDrinHom B T)` is
   also a compact localization.
6. `exists_fdDrinSolution_of_acyclic`: extending a diagonal-vertex `TwistEnd` map across
   `fdDrinAlg B T` whenever every induced test is acyclic.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule MulOpposite
  IntegralARC.Lift IntegralARC.WindowLift
open scoped BigOperators DirectSum

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

private lemma fdc_negOnePow_add (a b : ℤ) :
    ((a + b).negOnePow : ℤ) = (a.negOnePow : ℤ) * (b.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Units.val_mul]

private lemma fdc_negOnePow_sub (a b : ℤ) :
    ((a - b).negOnePow : ℤ) = (a.negOnePow : ℤ) * (b.negOnePow : ℤ) := by
  rw [Int.negOnePow_sub, Units.val_mul]

private lemma fdc_negOnePow_neg (a : ℤ) : ((-a).negOnePow : ℤ) = (a.negOnePow : ℤ) := by
  rw [Int.negOnePow_neg]

private lemma fdc_negOnePow_mul_sq (a : ℤ) : ((a * a).negOnePow : ℤ) = (a.negOnePow : ℤ) := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k) * (k + k) = 2 * (2 * k * k) by ring, show k + k = 2 * k by ring,
      Int.negOnePow_two_mul, Int.negOnePow_two_mul]
  · rw [show (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 by ring,
      Int.negOnePow_two_mul_add_one, Int.negOnePow_two_mul_add_one]

/-! ## Section 1: Finite vertex-cell structure on `FDDrinfeldTest` modules -/

section Cell

variable {R : Type} [CommRing R]

/-- Every strictly upper triangular `FDDrinfeldTest` module has a finite vertex-projective cell
structure over `B`. -/
theorem fdDrinTestMod_hasFiniteVertexCell (B : FiniteDirectedDGA R) (t : FDDrinfeldTest B) :
    B.HasFiniteVertexCell (TwistCol.module t.toTwistCol) := by
  suffices ∀ (m : ℕ) (t : FDDrinfeldTest B), t.size = m →
      B.HasFiniteVertexCell (TwistCol.module t.toTwistCol) from this t.size t rfl
  intro m
  induction m with
  | zero =>
    intro t hm
    refine FiniteDirectedDGA.HasFiniteVertexCell.of_subsingleton ⟨fun x y ↦ ?_⟩
    apply TwistCol.ent_ext
    funext i
    exact Fin.elim0 (hm ▸ i)
  | succ m ih =>
    intro t hm
    rcases t with ⟨sz, vert, deg, delta, hmem, hl, hr, hup, mc⟩
    dsimp only at hm
    subst hm
    let t : FDDrinfeldTest B := ⟨m + 1, vert, deg, delta, hmem, hl, hr, hup, mc⟩
    let t' : FDDrinfeldTest B := t.init rfl
    let U : DifferentialGradedModule.{0, 0, 0} B.toDGA := TwistCol.module t'.toTwistCol
    let V : DifferentialGradedModule.{0, 0, 0} B.toDGA := TwistCol.module t.toTwistCol
    let Qm : DifferentialGradedModule.{0, 0, 0} B.toDGA :=
      (B.vertexProj (vert (Fin.last m))).shift (-deg (Fin.last m))
    have hU : B.HasFiniteVertexCell U := ih t' rfl
    have hQ : B.HasFiniteVertexCell Qm :=
      (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj (A := B) (vert (Fin.last m))).shift _
    have hlast_zero : ∀ i : Fin (m + 1), delta (Fin.last m) i = 0 := fun i ↦
      hup _ _ (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ i.2))
    let e : V.M ≃ₗ[R] U.M × Qm.M :=
      { toFun := fun x ↦
          (⟨fun i ↦ x.1 i.castSucc, fun i ↦ x.2 i.castSucc⟩,
            ⟨x.1 (Fin.last m), x.2 (Fin.last m)⟩)
        invFun := fun p ↦
          ⟨fun i ↦ if h : i.1 < m then p.1.1 ⟨i.1, h⟩ else p.2.1, fun i ↦ by
            dsimp only
            split_ifs with h
            · exact p.1.2 ⟨i.1, h⟩
            · have hi : i = Fin.last m := Fin.ext (show i.1 = m by have : i.1 < m + 1 := i.2; omega)
              subst hi; exact p.2.2⟩
        left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
          change (if h : i.1 < m then x.1 ⟨i.1, Nat.lt_succ_of_lt h⟩ else x.1 (Fin.last m)) = x.1 i
          split_ifs with h
          · rfl
          · have : i.1 < m + 1 := i.2
            exact congrArg (fun k ↦ x.1 k) (Fin.ext (show m = i.1 by omega)))
        right_inv := fun ⟨u, q⟩ ↦ Prod.ext
          (Subtype.ext (funext fun i ↦ dite_eq_left i.2))
          (Subtype.ext (dite_eq_right (Nat.lt_irrefl m)))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine hasFiniteVertexCell_of_gradedSplitSES hU hQ e ?_ ?_ ?_ ?_
    · intro x a; rfl
    · intro p x
      constructor
      · intro hx
        refine ⟨fun i ↦ hx i.castSucc, ?_⟩
        change x.1 (Fin.last m) ∈ B.toDGA.grading (p + -deg (Fin.last m))
        rw [← sub_eq_add_neg]; exact hx (Fin.last m)
      · rintro ⟨h1, h2⟩
        refine Fin.lastCases ?_ h1
        change x.1 (Fin.last m) ∈ B.toDGA.grading (p + -deg (Fin.last m)) at h2
        rwa [← sub_eq_add_neg] at h2
    · intro u
      let dA : Fin (m + 1) → Fin (m + 1) → B.toDGA.A := delta
      let uv : Fin m → B.toDGA.A := u.1
      refine Prod.ext (Subtype.ext (funext fun j ↦ ?_)) (Subtype.ext ?_)
      · change ∑ i : Fin (m + 1), dA j.castSucc i * (if h : i.1 < m then uv ⟨i.1, h⟩ else 0) +
            ((deg j.castSucc).negOnePow : ℤ) •
              B.toDGA.d (if h : j.castSucc.1 < m then uv ⟨j.castSucc.1, h⟩ else 0) =
            ∑ i : Fin m, dA j.castSucc i.castSucc * uv i +
            ((deg j.castSucc).negOnePow : ℤ) • B.toDGA.d (uv j)
        rw [Fin.sum_univ_castSucc, dite_eq_right_iff.mpr (by simp), mul_zero, add_zero]
        rw [show (if h : j.castSucc.1 < m then uv ⟨j.castSucc.1, h⟩ else 0) = uv j from
          dite_eq_left j.2]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show (if h : i.castSucc.1 < m then uv ⟨i.castSucc.1, h⟩ else 0) = uv i from
          dite_eq_left i.2]
      · dsimp only [e]
        change ∑ i : Fin (m + 1), dA (Fin.last m) i * (if h : i.1 < m then uv ⟨i.1, h⟩ else 0) +
            ((deg (Fin.last m)).negOnePow : ℤ) •
              B.toDGA.d (if h : (Fin.last m).1 < m then uv ⟨(Fin.last m).1, h⟩ else 0) = 0
        simp only [show ∀ i, dA (Fin.last m) i = 0 from hlast_zero,
          zero_mul, Finset.sum_const_zero, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
          map_zero, smul_zero, add_zero]
    · intro q
      let dA : Fin (m + 1) → Fin (m + 1) → B.toDGA.A := delta
      let qv : B.toDGA.A := q.1
      apply Subtype.ext
      dsimp only [e]
      change ∑ i : Fin (m + 1), dA (Fin.last m) i * (if h : i.1 < m then 0 else qv) +
          ((deg (Fin.last m)).negOnePow : ℤ) •
            B.toDGA.d (if h : (Fin.last m).1 < m then 0 else qv) =
          (-deg (Fin.last m)).negOnePow • B.toDGA.d qv
      simp only [show ∀ i, dA (Fin.last m) i = 0 from hlast_zero,
        zero_mul, Finset.sum_const_zero, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        zero_add, Units.smul_def, fdc_negOnePow_neg]

end Cell

/-! ## Section 2: Coinduced acyclicity and `FDVertexProjective` -/

section VertexProj

variable {R : Type} [CommRing R] (B : FiniteDirectedDGA R)

private def fdCoindStage (Z : GradedComplex R) (v : Fin B.numVertices) (m : ℤ)
    (u : B.toDGA.A →ₗ[R] Z.M) : ℕ → Fin B.dim → Z.M
  | 0 => fun _ ↦ 0
  | k + 1 => fun α ↦
      if B.basisTgt α = v ∧ B.basisDeg α = B.maxDeg - k then
        pick Z (B.maxDeg - k + m) (u (B.basis α) + (m.negOnePow : ℤ) •
          B.basis.constr R (fdCoindStage Z v m u k) (B.toDGA.d (B.basis α)))
      else fdCoindStage Z v m u k α

private def fdCoindWfin (Z : GradedComplex R) (v : Fin B.numVertices) (m : ℤ)
    (u : B.toDGA.A →ₗ[R] Z.M) (α : Fin B.dim) : Z.M :=
  fdCoindStage B Z v m u ((B.maxDeg - B.basisDeg α).toNat + 1) α

private def fdCoindWMap (Z : GradedComplex R) (v : Fin B.numVertices) (m : ℤ)
    (u : B.toDGA.A →ₗ[R] Z.M) : B.toDGA.A →ₗ[R] Z.M :=
  B.basis.constr R (fdCoindWfin B Z v m u)

/-- **Coinduced modules over a `FiniteDirectedDGA` are acyclic** when the target complex `Z` is
acyclic (built downward from `B.maxDeg` on `B.basis`). -/
theorem fdCoind_acyclic (Z : GradedComplex R) (v : Fin B.numVertices) (hZ : Z.Acyclic) :
    (coind B.toDGA (B.idem v) Z (B.idem_deg0 v) (B.idem_d v)).toCochainComplex.Acyclic := by
  have hstage_ne : ∀ (m : ℤ) (u : B.toDGA.A →ₗ[R] Z.M) {α : Fin B.dim} (hα : B.basisTgt α ≠ v)
      (k : ℕ), fdCoindStage B Z v m u k α = 0 := by
    intro m u α hα k; induction k with
    | zero => rfl
    | succ k ih => dsimp only [fdCoindStage]; rw [ite_eq_right (fun h ↦ hα h.1), ih]
  have hstage_ge : ∀ (m : ℤ) (u : B.toDGA.A →ₗ[R] Z.M) {α : Fin B.dim} {j : ℕ}
      (hj : B.basisDeg α = B.maxDeg - j) (k : ℕ), j + 1 ≤ k →
      fdCoindStage B Z v m u k α = fdCoindStage B Z v m u (j + 1) α := by
    intro m u α j hj k hk; induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hk with heq | hlt
      · rw [heq]
      · conv_lhs => dsimp only [fdCoindStage]
        rw [ite_eq_right (fun h ↦ by omega), ih (by omega)]
  have hstage_eq : ∀ (m : ℤ) (u : B.toDGA.A →ₗ[R] Z.M) {α : Fin B.dim} {k : ℕ},
      B.maxDeg - k < B.basisDeg α →
      fdCoindStage B Z v m u k α = fdCoindWfin B Z v m u α := by
    intro m u α k hk
    by_cases hα : B.basisTgt α = v
    · have hle := B.basisDeg_le_maxDeg α
      exact hstage_ge m u (j := (B.maxDeg - B.basisDeg α).toNat) (by omega) k (by omega)
    · rw [hstage_ne m u hα, fdCoindWfin, hstage_ne m u hα]
  have hwfin_mem : ∀ (m : ℤ) (u : B.toDGA.A →ₗ[R] Z.M) (α : Fin B.dim),
      fdCoindWfin B Z v m u α ∈ Z.grading (B.basisDeg α + m) := by
    intro m u α
    by_cases hα : B.basisTgt α = v
    · have hle := B.basisDeg_le_maxDeg α
      set j := (B.maxDeg - B.basisDeg α).toNat
      have hw : B.basisDeg α = B.maxDeg - j := by omega
      dsimp only [fdCoindWfin, fdCoindStage]; rw [ite_eq_left ⟨hα, hw⟩]
      exact grading_congr Z (by omega) (pick_mem Z _ _)
    · rw [fdCoindWfin, hstage_ne m u hα]; exact Submodule.zero_mem _
  have hwMap_mem : ∀ (m : ℤ) (u : B.toDGA.A →ₗ[R] Z.M),
      fdCoindWMap B Z v m u ∈ coindHom B.toDGA (B.idem v) Z m := by
    intro m u
    refine ⟨fun a ↦ ?_, fun q a ha ↦ ?_⟩
    · refine fd_basis_linear_ext B
        (f := (fdCoindWMap B Z v m u).comp (LinearMap.mulRight R (B.idem v)))
        (g := fdCoindWMap B Z v m u) (fun α ↦ ?_) a
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, fd_basis_mul_idem]
      split_ifs with h
      · rfl
      · rw [map_zero, fdCoindWMap, Module.Basis.constr_basis, fdCoindWfin, hstage_ne m u h]
    · rw [← B.basis.sum_repr a, map_sum]
      refine Submodule.sum_mem _ fun α _ ↦ ?_
      by_cases h0 : B.basis.repr a α = 0
      · simp [h0]
      · rw [map_smul, fdCoindWMap, Module.Basis.constr_basis]
        exact Submodule.smul_mem _ _
          (grading_congr Z (by rw [(B.mem_grading_iff_basis q a).mp ha α h0]) (hwfin_mem m u α))
  rw [Lift.FiniteDirectedDGA.acyclic_iff_exists_d_eq]
  intro m x hx hdx
  set u := (x : Coind B.toDGA (B.idem v) Z).1
  have hu : u ∈ coindHom B.toDGA (B.idem v) Z (m + 1) := hx
  have hcl : dMap B.toDGA Z (m + 1) u = 0 := by
    have := congrArg Subtype.val
      (show coindD B.toDGA (B.idem v) Z (B.idem_deg0 v) (B.idem_d v) x = 0 from hdx)
    rwa [coindD_of_mem B.toDGA (B.idem v) Z (B.idem_deg0 v) (B.idem_d v) hx] at this
  have hne : ∀ {α : Fin B.dim}, B.basisTgt α ≠ v →
      Z.d (fdCoindWMap B Z v m u (B.basis α)) =
        u (B.basis α) + (m.negOnePow : ℤ) • fdCoindWMap B Z v m u (B.toDGA.d (B.basis α)) := by
    intro α hα
    have h0 : B.basis α * B.idem v = 0 := by rw [fd_basis_mul_idem, if_neg hα]
    have h1 : u (B.basis α) = 0 := by rw [← hu.1, h0, map_zero]
    have h2 : fdCoindWMap B Z v m u (B.toDGA.d (B.basis α)) = 0 := by
      rw [← (hwMap_mem m u).1, ← fd_d_mul_idem, h0, map_zero, map_zero]
    rw [h1, h2, fdCoindWMap, Module.Basis.constr_basis, fdCoindWfin, hstage_ne m u hα,
      map_zero, smul_zero, add_zero]
  have heq : ∀ (j : ℕ) (α : Fin B.dim), B.basisTgt α = v → B.basisDeg α = B.maxDeg - j →
      Z.d (fdCoindWMap B Z v m u (B.basis α)) =
        u (B.basis α) + (m.negOnePow : ℤ) • fdCoindWMap B Z v m u (B.toDGA.d (B.basis α)) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro α hα hdeg
    have hdα : B.toDGA.d (B.basis α) ∈ B.toDGA.grading (B.maxDeg - j + 1) := by
      have := B.toDGA.d_mem _ _ (B.basis_mem α); rwa [hdeg] at this
    set z := u (B.basis α) + (m.negOnePow : ℤ) • fdCoindWMap B Z v m u (B.toDGA.d (B.basis α))
    have hstage : B.basis.constr R (fdCoindStage B Z v m u j) (B.toDGA.d (B.basis α)) =
        fdCoindWMap B Z v m u (B.toDGA.d (B.basis α)) :=
      fd_linear_eq_of_mem_grading B hdα fun β hβ ↦ by
        simp only [fdCoindWMap, Module.Basis.constr_basis]
        exact hstage_eq m u (by omega)
    have hwx : fdCoindWMap B Z v m u (B.basis α) = pick Z (B.maxDeg - j + m) z := by
      rw [fdCoindWMap, Module.Basis.constr_basis, fdCoindWfin,
        show (B.maxDeg - B.basisDeg α).toNat = j by omega]
      dsimp only [fdCoindStage]
      rw [ite_eq_left ⟨hα, hdeg⟩, hstage]
    have hup : ∀ β : Fin B.dim, B.basisDeg β = B.maxDeg - j + 1 →
        Z.d (fdCoindWMap B Z v m u (B.basis β)) =
          u (B.basis β) + (m.negOnePow : ℤ) • fdCoindWMap B Z v m u (B.toDGA.d (B.basis β)) := by
      intro β hβ
      by_cases hβv : B.basisTgt β = v
      · have hle := B.basisDeg_le_maxDeg β
        exact ih (j - 1) (by omega) β hβv (by omega)
      · exact hne hβv
    have hdw : Z.d (fdCoindWMap B Z v m u (B.toDGA.d (B.basis α))) = u (B.toDGA.d (B.basis α)) := by
      have := fd_linear_eq_of_mem_grading B (g := u + (m.negOnePow : ℤ) •
        (fdCoindWMap B Z v m u ∘ₗ B.toDGA.d)) (f := Z.d ∘ₗ fdCoindWMap B Z v m u) hdα (fun β hβ ↦ hup β hβ)
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply] at this
      rw [this, show B.toDGA.d (B.toDGA.d (B.basis α)) = 0 from
        LinearMap.congr_fun B.toDGA.d_comp_d (B.basis α), map_zero, smul_zero, add_zero]
    have hdu : Z.d (u (B.basis α)) = ((m + 1).negOnePow : ℤ) • u (B.toDGA.d (B.basis α)) := by
      have := LinearMap.congr_fun hcl (B.basis α)
      rwa [dMap_apply, LinearMap.zero_apply, sub_eq_zero] at this
    have hzmem : z ∈ Z.grading (B.maxDeg - j + m + 1) := by
      refine Submodule.add_mem _ ?_ (Submodule.smul_of_tower_mem _ _ ?_)
      · exact grading_congr Z (by omega) (hu.2 _ _ (hdeg ▸ B.basis_mem α))
      · exact grading_congr Z (by omega) ((hwMap_mem m u).2 _ _ hdα)
    have hzd : Z.d z = 0 := by
      rw [show z = _ from rfl, map_add, map_zsmul, hdw, hdu, Int.negOnePow_succ, Units.val_neg,
        neg_smul, neg_add_cancel]
    rw [hwx, d_pick Z hZ hzmem hzd]
  have hw := hwMap_mem m u
  let w : (coind B.toDGA (B.idem v) Z (B.idem_deg0 v) (B.idem_d v)).M :=
    ⟨fdCoindWMap B Z v m u, Submodule.mem_iSup_of_mem m hw⟩
  refine ⟨w, hw, Subtype.ext ?_⟩
  change (coindD B.toDGA (B.idem v) Z (B.idem_deg0 v) (B.idem_d v) w).1 = u
  rw [coindD_of_mem B.toDGA (B.idem v) Z (B.idem_deg0 v) (B.idem_d v) (u := w) hw]
  refine B.basis.ext fun α ↦ ?_
  rw [dMap_apply]
  by_cases hα : B.basisTgt α = v
  · have hle := B.basisDeg_le_maxDeg α
    rw [heq (B.maxDeg - B.basisDeg α).toNat α hα (by omega), add_sub_cancel_right]
  · rw [hne hα, add_sub_cancel_right]

variable {B}

/-- The parity involution `y ↦ (-1)^m y` on homogeneous degree-`m` elements of a DG module. -/
def fdParity {A : DifferentialGradedAlgebra.{0, 0} R} (Y : DifferentialGradedModule.{0, 0, 0} A) :
    Y.M →ₗ[R] Y.M :=
  DirectSum.toModule R ℤ Y.M (fun m ↦ (m.negOnePow : ℤ) • (Y.grading m).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv Y.grading).toLinearMap

theorem fdParity_of_mem {A : DifferentialGradedAlgebra.{0, 0} R}
    (Y : DifferentialGradedModule.{0, 0, 0} A) {m : ℤ} {y : Y.M} (hy : y ∈ Y.grading m) :
    fdParity Y y = (m.negOnePow : ℤ) • y := by
  rw [fdParity, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem Y.grading hy]
  erw [DirectSum.toModule_lof]; rfl

theorem fdParity_mem {A : DifferentialGradedAlgebra.{0, 0} R}
    (Y : DifferentialGradedModule.{0, 0, 0} A) {m : ℤ} {y : Y.M} (hy : y ∈ Y.grading m) :
    fdParity Y y ∈ Y.grading m := by
  rw [fdParity_of_mem Y hy]; exact Submodule.smul_of_tower_mem _ _ hy

theorem fdParity_smul_idem (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (v : Fin B.numVertices) (y : Y.M) :
    fdParity Y (op (B.idem v) • y) = op (B.idem v) • fdParity Y y := by
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => simp
  | add x z hx hz => simp [smul_add, map_add, hx, hz]
  | @homogeneous m x =>
    have hm : op (B.idem v) • x.1 ∈ Y.grading m := by
      simpa using Y.smul_mem m 0 x.1 (B.idem v) x.2 (B.idem_deg0 v)
    rw [fdParity_of_mem Y hm, fdParity_of_mem Y x.2, smul_comm]

/-- Vertex-projectivity of a right DG `B`-module: closed maps from `Y e_v` into acyclic graded
complexes are null-homotopic. -/
def FDVertexProjective (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA) : Prop :=
  ∀ {Z : GradedComplex R}, Z.Acyclic → ∀ {v : Fin B.numVertices}
    {u : Y.M →ₗ[R] Z.M}, (∀ y, u (op (B.idem v) • y) = u y) → ∀ {k : ℤ},
    (∀ (q : ℤ) (y : Y.M), y ∈ Y.grading q → u y ∈ Z.grading (q + k)) →
    (∀ y, Z.d (u y) = (k.negOnePow : ℤ) • u (Y.d y)) →
    ∃ H : Y.M →ₗ[R] Z.M, (∀ y, H (op (B.idem v) • y) = H y) ∧
      (∀ (q : ℤ) (y : Y.M), y ∈ Y.grading q → H y ∈ Z.grading (q + (k - 1))) ∧
      ∀ y, u y = Z.d (H y) + (k.negOnePow : ℤ) • H (Y.d y)

/-- Every homotopically projective right DG module over a `FiniteDirectedDGA` is
`FDVertexProjective`. -/
theorem fdVertexProjective_of_leftOrthogonal (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (hY : (acyclic' B.toDGA).leftOrthogonal ((toHomotopyCategory B.toDGA).obj Y)) :
    FDVertexProjective Y := fun {Z} hZ {v} u hue k hdeg hcl ↦
  exists_eq_d_add_of_coind (B.idem_deg0 v) (B.idem_d v) hY (fdCoind_acyclic B Z v hZ) hue hdeg hcl

end VertexProj

/-! ## Section 3: Hom complex `fdTwistHomCx` and locality -/

section HomComplex

variable {R : Type} [CommRing R] {B : FiniteDirectedDGA R}

/-- Graded piece of the Hom complex `Hom_B(t, Y)` in degree `p`. -/
def fdTwistHomGr (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA) (t : FDDrinfeldTest B)
    (p : ℤ) : Submodule R (Fin t.size → Y.M) where
  carrier := { y | ∀ a, y a ∈ Y.grading (t.deg a + p) ∧ op (B.idem (t.vert a)) • y a = y a }
  add_mem' hx hy a := ⟨Submodule.add_mem _ (hx a).1 (hy a).1, by
    simp only [Pi.add_apply, smul_add, (hx a).2, (hy a).2]⟩
  zero_mem' _ := ⟨Submodule.zero_mem _, smul_zero _⟩
  smul_mem' r _ hx a := ⟨Submodule.smul_mem _ r (hx a).1, by
    simp only [Pi.smul_apply, smul_comm _ r, (hx a).2]⟩

/-- The `R`-linear differential on `Fin t.size → Y.M`. -/
def fdTwistHomD (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA) (t : FDDrinfeldTest B) :
    (Fin t.size → Y.M) →ₗ[R] (Fin t.size → Y.M) where
  toFun y b := Y.d (y b) - ∑ c, op (t.delta c b) • (fdSign t c • fdParity Y (y c))
  map_add' _ _ := funext fun b ↦ by
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]; abel
  map_smul' r _ := funext fun b ↦ by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sub, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [smul_comm (fdSign t c) r, smul_comm (op (t.delta c b)) r]

theorem fdTwistHomD_apply_of_mem (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (t : FDDrinfeldTest B) {p : ℤ} {y : Fin t.size → Y.M} (hy : y ∈ fdTwistHomGr Y t p)
    (b : Fin t.size) :
    fdTwistHomD Y t y b = Y.d (y b) - (p.negOnePow : ℤ) • ∑ c, op (t.delta c b) • y c := by
  change Y.d (y b) - ∑ c, op (t.delta c b) • (fdSign t c • fdParity Y (y c)) = _
  rw [Finset.smul_sum]; congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [fdParity_of_mem Y (hy c).1, smul_smul, fdSign, fdc_negOnePow_add, ← mul_assoc, dSign_sq,
    one_mul, smul_comm]

theorem fdTwistHomD_mem (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA) (t : FDDrinfeldTest B)
    {p : ℤ} {y : Fin t.size → Y.M} (hy : y ∈ fdTwistHomGr Y t p) :
    fdTwistHomD Y t y ∈ fdTwistHomGr Y t (p + 1) := fun b ↦ by
  rw [fdTwistHomD_apply_of_mem Y t hy b]
  refine ⟨Submodule.sub_mem _ (Y.mem_grading_congr (by ring) (Y.d_mem _ _ (hy b).1))
    (Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun c _ ↦
      Y.mem_grading_congr (by ring) (Y.smul_mem _ _ _ _ (hy c).1 (t.delta_mem c b)))), ?_⟩
  rw [smul_sub, ← fd_d_mod_smul_idem, (hy b).2, smul_comm, Finset.smul_sum]
  congr 2; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← mul_smul, ← op_mul, t.delta_right c b]

/-- The Hom complex `Hom_B(t.toTwistCol.module, Y)` as a `GradedComplex R`. -/
@[reducible] def fdTwistHomCx (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (t : FDDrinfeldTest B) : GradedComplex R where
  M := Fin t.size → Y.M
  grading := fdTwistHomGr Y t
  indep := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s z hz hsum m hm
    funext a
    have hsum' : ∑ p ∈ s, z p a = 0 := by simpa [Finset.sum_apply] using congrArg (· a) hsum
    have := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      (DirectSum.Decomposition.isInternal Y.grading).submodule_iSupIndep
      (s.image (t.deg a + ·)) (fun q ↦ z (q - t.deg a) a) (fun q hq ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        simpa using (hz p hp a).1) (by
        rw [Finset.sum_image (fun p _ q _ h ↦ by simpa using h)]
        simpa using hsum') (t.deg a + m) (Finset.mem_image_of_mem _ hm)
    simpa using this
  d := fdTwistHomD Y t
  d_d y := by
    have hdd_hom : ∀ (p : ℤ) (z : Fin t.size → Y.M), (∀ a, z a ∈ Y.grading (t.deg a + p)) →
        fdTwistHomD Y t (fdTwistHomD Y t z) = 0 := by
      intro p z hz
      have hz1 : ∀ c, fdTwistHomD Y t z c ∈ Y.grading (t.deg c + (p + 1)) := fun c ↦ by
        change Y.d (z c) - ∑ j, op (t.delta j c) • (fdSign t j • fdParity Y (z j)) ∈ _
        refine Submodule.sub_mem _ (Y.mem_grading_congr (by ring) (Y.d_mem _ _ (hz c)))
          (Submodule.sum_mem _ fun j _ ↦ Y.mem_grading_congr (by ring)
            (Y.smul_mem _ _ _ _ (Submodule.smul_of_tower_mem _ _ (fdParity_mem Y (hz j)))
              (t.delta_mem j c)))
      have happ (q : ℤ) (w : Fin t.size → Y.M) (hw : ∀ a, w a ∈ Y.grading (t.deg a + q))
          (b : Fin t.size) :
          fdTwistHomD Y t w b = Y.d (w b) - (q.negOnePow : ℤ) • ∑ c, op (t.delta c b) • w c := by
        change Y.d (w b) - ∑ c, op (t.delta c b) • (fdSign t c • fdParity Y (w c)) = _
        rw [Finset.smul_sum]; congr 1
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [fdParity_of_mem Y (hw c), smul_smul, fdSign, fdc_negOnePow_add, ← mul_assoc,
          dSign_sq, one_mul, smul_comm]
      funext b
      rw [Pi.zero_apply, happ (p + 1) _ hz1 b, happ p _ hz b, map_sub, map_zsmul, map_sum,
        show Y.d (Y.d (z b)) = 0 from LinearMap.congr_fun Y.d_comp_d _, zero_sub]
      simp only [happ p _ hz, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
        Int.negOnePow_succ, Units.val_neg, neg_smul]
      have hleib : ∀ c, Y.d (op (t.delta c b) • z c) = op (t.delta c b) • Y.d (z c) +
          ((t.deg c + p).negOnePow : ℤ) • (op (B.toDGA.d (t.delta c b)) • z c) :=
        fun c ↦ Y.leibniz _ _ _ _ (hz c) (t.delta_mem c b)
      simp_rw [hleib, smul_add, Finset.sum_add_distrib, smul_smul, fdc_negOnePow_add]
      have hsign : ∀ c, (p.negOnePow : ℤ) * (((t.deg c).negOnePow : ℤ) * (p.negOnePow : ℤ)) =
          ((t.deg c).negOnePow : ℤ) := fun c ↦ by
        calc _ = (p.negOnePow : ℤ) * (p.negOnePow : ℤ) * ((t.deg c).negOnePow : ℤ) := by ring
          _ = ((t.deg c).negOnePow : ℤ) := by rw [dSign_sq, one_mul]
      simp only [hsign, smul_comm (op _) (p.negOnePow : ℤ), Finset.smul_sum, smul_smul, dSign_sq,
        one_smul]
      have hdbl : ∑ c, ∑ j, op (t.delta c b) • op (t.delta j c) • z j =
          ∑ j, op (∑ c, t.delta j c * t.delta c b) • z j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.op_sum, Finset.sum_smul]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [op_mul, mul_smul]
      have hmc : ∑ j, (op (∑ c, t.delta j c * t.delta c b) • z j +
          ((t.deg j).negOnePow : ℤ) • op (B.toDGA.d (t.delta j b)) • z j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [← smul_assoc, ← add_smul]
          change op (∑ c, t.delta j c * t.delta c b +
            ((t.deg j).negOnePow : ℤ) • B.toDGA.d (t.delta j b)) • z j = 0
          rw [t.mc j b, op_zero, zero_smul]
      rw [Finset.sum_add_distrib] at hmc
      simp only [mul_smul, Finset.sum_neg_distrib, neg_add, sub_neg_eq_add]
      change -(∑ c, (p.negOnePow : ℤ) • op (t.delta c b) • Y.d (z c)) +
            -(∑ c, ((t.deg c).negOnePow : ℤ) • op (B.toDGA.d (t.delta c b)) • z c) -
          (-(∑ c, (p.negOnePow : ℤ) • op (t.delta c b) • Y.d (z c)) +
            ∑ c, ∑ j, op (t.delta c b) • op (t.delta j c) • z j) = 0
      rw [hdbl, show ∀ a b c : Y.M, -a + -b - (-a + c) = -(c + b) from fun _ _ _ ↦ by abel,
        hmc, neg_zero]
    rw [show y = ∑ a : Fin t.size, Pi.single a (y a) from funext fun b ↦ by
      simp [Finset.sum_apply, Pi.single_apply], map_sum, map_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    induction y a using DirectSum.Decomposition.inductionOn Y.grading with
    | zero => simp
    | add u v hu hv =>
      rw [show (Pi.single a (u + v) : Fin t.size → Y.M) = Pi.single a u + Pi.single a v from
        funext fun b ↦ by by_cases h : b = a <;> simp [Pi.single_apply, h],
        map_add, map_add, hu, hv, add_zero]
    | @homogeneous q u =>
      refine hdd_hom (q - t.deg a) _ fun b ↦ ?_
      by_cases h : b = a
      · subst h; simp [u.2]
      · simp [Pi.single_eq_of_ne h]
  d_mem _ _ hy := fdTwistHomD_mem Y t hy

/-- The `R`-linear map `t.toTwistCol.module → Y` induced by `y : Fin t.size → Y.M`. -/
def fdTwistEval (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA) (t : FDDrinfeldTest B)
    (y : Fin t.size → Y.M) : (TwistCol.module t.toTwistCol).M →ₗ[R] Y.M where
  toFun x := ∑ a, op (TwistCol.ent t.toTwistCol x a) • y a
  map_add' _ _ := by
    simp only [TwistCol.ent_add, Pi.add_apply, MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change op (r • TwistCol.ent t.toTwistCol x a) • y a = _
    rw [op_smul, smul_assoc]

theorem fdTwistEval_mem (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA) (t : FDDrinfeldTest B)
    {p : ℤ} {y : Fin t.size → Y.M} (hy : y ∈ fdTwistHomGr Y t p) :
    fdTwistEval Y t y ∈ HomogeneousMap B.toDGA (TwistCol.module t.toTwistCol) Y p := by
  refine ⟨fun q x hx ↦ ?_, fun r x ↦ ?_⟩
  · change ∑ a, op (TwistCol.ent t.toTwistCol x a) • y a ∈ _
    exact Submodule.sum_mem _ fun a _ ↦
      Y.mem_grading_congr (by omega)
        (Y.smul_mem (t.deg a + p) (q - t.deg a) (y a) _ (hy a).1 (hx a))
  · change ∑ a, op (TwistCol.ent t.toTwistCol (op r • x) a) • y a =
      op r • ∑ a, op (TwistCol.ent t.toTwistCol x a) • y a
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [TwistCol.ent_smul, op_mul, mul_smul]

theorem fdTwistEval_hom_d (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA) (t : FDDrinfeldTest B)
    {p : ℤ} {y : Fin t.size → Y.M} (hy : y ∈ fdTwistHomGr Y t p)
    {q : ℤ} {x : (TwistCol.module t.toTwistCol).M}
    (hx : x ∈ (TwistCol.module t.toTwistCol).grading q) :
    Y.d (fdTwistEval Y t y x) -
        (p.negOnePow : ℤ) • fdTwistEval Y t y ((TwistCol.module t.toTwistCol).d x) =
      fdTwistEval Y t (fdTwistHomD Y t y) x := by
  simp only [fdTwistEval, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.smul_sum]
  have hleib : ∀ a, Y.d (op (TwistCol.ent t.toTwistCol x a) • y a) =
      op (TwistCol.ent t.toTwistCol x a) • Y.d (y a) +
      ((t.deg a + p).negOnePow : ℤ) • (op (B.toDGA.d (TwistCol.ent t.toTwistCol x a)) • y a) :=
    fun a ↦ Y.leibniz _ _ _ _ (hy a).1 (hx a)
  simp only [hleib, Finset.sum_add_distrib, TwistCol.ent_d, MulOpposite.op_add, add_smul, smul_add,
    op_zsmul, smul_comm (TwistCol.sgn t.toTwistCol _) (op _), TwistCol.sgn, fdc_negOnePow_add]
  have hdbl : ∑ j, (p.negOnePow : ℤ) • ∑ i, op (t.delta j i * TwistCol.ent t.toTwistCol x i) • y j =
      ∑ i, op (TwistCol.ent t.toTwistCol x i) • ((p.negOnePow : ℤ) • ∑ j, op (t.delta j i) • y j) := by
    simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [op_mul, mul_smul, smul_comm]
  have hsum1 : ∀ x1, op (∑ x2, t.delta x1 x2 * TwistCol.ent t.toTwistCol x x2) • y x1 =
      ∑ x2, op (t.delta x1 x2 * TwistCol.ent t.toTwistCol x x2) • y x1 := fun _ ↦ by
    rw [Finset.op_sum, Finset.sum_smul]
  have hsum2 : ∀ x1, op (((t.deg x1).negOnePow : ℤ) •
        B.toDGA.d (TwistCol.ent t.toTwistCol x x1)) • y x1 =
      ((t.deg x1).negOnePow : ℤ) • op (B.toDGA.d (TwistCol.ent t.toTwistCol x x1)) • y x1 := fun _ ↦ by
    change (((t.deg _).negOnePow : ℤ) • op _) • _ = _; rw [smul_assoc]
  simp_rw [show t.toTwistCol.δ = t.delta from rfl, show t.toTwistCol.deg = t.deg from rfl,
    hsum1, hsum2, smul_smul, mul_comm ((t.deg _).negOnePow : ℤ) (p.negOnePow : ℤ)]
  simp_rw [fdTwistHomD_apply_of_mem Y t hy, smul_sub, Finset.sum_sub_distrib, ← hdbl]
  abel

theorem fdTwistHomCx_acyclic_of_local (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (t : FDDrinfeldTest B)
    (hloc : ∀ (m : ℤ) (F : TwistCol.module t.toTwistCol ⟶ Y.shift m),
      (toHomotopyCategory B.toDGA).map F = 0) :
    (fdTwistHomCx Y t).Acyclic := by
  intro m z hz hdz
  let p := m + 1
  have hz' : z ∈ fdTwistHomGr Y t p := hz
  have hf_mem := fdTwistEval_mem Y t hz'
  let F : TwistCol.module t.toTwistCol ⟶ Y.shift p :=
    { toFun := fdTwistEval Y t z
      map_smul := fun x a ↦ hf_mem.2 a x
      map_grading := fun q x hx ↦ hf_mem.1 q x hx
      map_d := LinearMap.ext fun x ↦ by
        induction x using DirectSum.Decomposition.inductionOn
            (TwistCol.module t.toTwistCol).grading with
        | zero => simp
        | add u v hu hv =>
          simp only [map_add] at *; rw [LinearMap.comp_apply] at *
          simpa using congrArg₂ (· + ·) hu hv
        | @homogeneous q x =>
          rw [LinearMap.comp_apply, LinearMap.comp_apply]
          change fdTwistEval Y t z ((TwistCol.module t.toTwistCol).d x.1) =
              p.negOnePow • Y.d (fdTwistEval Y t z x.1)
          rw [Units.smul_def]
          have h := fdTwistEval_hom_d Y t hz' x.2
          rw [show fdTwistHomD Y t z = 0 from hdz] at h
          rw [show fdTwistEval Y t 0 x.1 = 0 by simp [fdTwistEval], sub_eq_zero] at h
          rw [h, smul_smul, dSign_sq, one_smul] }
  have hF0 : (toHomotopyCategory B.toDGA).map F =
      (toHomotopyCategory B.toDGA).map (0 : TwistCol.module t.toTwistCol ⟶ Y.shift p) := by
    rw [hloc p F, Functor.map_zero]
  obtain ⟨c, hc⟩ := (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential B.toDGA
    (f := ⟨fdTwistEval Y t z, hf_mem⟩) (g := 0) rfl rfl).mp hF0
  have hpm : p - 1 = m := by omega
  let w : Fin t.size → Y.M := fun a ↦ c.1 (TwistCol.gen t.toTwistCol a)
  have hw : w ∈ fdTwistHomGr Y t m := fun a ↦
    ⟨Y.mem_grading_congr (by dsimp [TwistCol.basis, FDDrinfeldTest.toTwistCol]; omega)
        (c.2.1 _ _ ((TwistCol.basis t.toTwistCol).gen_mem a)),
      (c.2.2 _ _).symm.trans (congrArg c.1 ((TwistCol.basis t.toTwistCol).gen_f a))⟩
  refine ⟨w, hw, ?_⟩
  have hcw : c.1 = fdTwistEval Y t w := LinearMap.ext fun x ↦ by
    conv_lhs => rw [← (TwistCol.basis t.toTwistCol).expand x]
    simp only [map_sum, c.2.2]; rfl
  funext a
  have hca := LinearMap.congr_fun hc (TwistCol.gen t.toTwistCol a)
  change Y.d (c.1 _) - DifferentialGraded.gradedSign R (p - 1) • c.1 _ =
      fdTwistEval Y t z (TwistCol.gen t.toTwistCol a) - 0 at hca
  rw [sub_zero, ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul, hcw, hpm,
    fdTwistEval_hom_d Y t hw (x := TwistCol.gen t.toTwistCol a)
      ((TwistCol.basis t.toTwistCol).gen_mem a)] at hca
  have hev : ∀ u : Fin t.size → Y.M, u ∈ fdTwistHomGr Y t p →
      fdTwistEval Y t u (TwistCol.gen t.toTwistCol a) = u a := fun u hu ↦ by
    simp only [fdTwistEval, LinearMap.coe_mk, AddHom.coe_mk, TwistCol.ent_gen,
      Pi.single_apply, apply_ite op, op_zero, zero_smul, ite_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact (hu a).2
  rwa [hev _ (fdTwistHomD_mem Y t hw), hev z hz'] at hca

theorem toHomotopyCategory_eq_zero_of_fdTwistHomCx_acyclic
    (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA) (t : FDDrinfeldTest B)
    (hac : (fdTwistHomCx Y t).Acyclic) (p : ℤ) (F : TwistCol.module t.toTwistCol ⟶ Y.shift p) :
    (toHomotopyCategory B.toDGA).map F = 0 := by
  let z : Fin t.size → Y.M := fun a ↦ F.toFun (TwistCol.gen t.toTwistCol a)
  have hz : z ∈ fdTwistHomGr Y t p := fun a ↦
    ⟨F.map_grading _ _ ((TwistCol.basis t.toTwistCol).gen_mem a),
      (F.map_smul _ _).symm.trans (congrArg F.toFun ((TwistCol.basis t.toTwistCol).gen_f a))⟩
  have hF : F.toFun = fdTwistEval Y t z := LinearMap.ext fun x ↦ by
    conv_lhs => rw [← (TwistCol.basis t.toTwistCol).expand x]
    simp only [map_sum, F.map_smul]; rfl
  have hdz : fdTwistHomD Y t z = 0 := by
    funext a
    have h := fdTwistEval_hom_d Y t hz (x := TwistCol.gen t.toTwistCol a)
      ((TwistCol.basis t.toTwistCol).gen_mem a)
    have hev : fdTwistEval Y t (fdTwistHomD Y t z) (TwistCol.gen t.toTwistCol a) =
        fdTwistHomD Y t z a := by
      simp only [fdTwistEval, LinearMap.coe_mk, AddHom.coe_mk, TwistCol.ent_gen,
        Pi.single_apply, apply_ite op, op_zero, zero_smul, ite_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      exact (fdTwistHomD_mem Y t hz a).2
    rw [Pi.zero_apply, ← hev, ← h, ← hF, sub_eq_zero]
    have hfd := LinearMap.congr_fun F.map_d (TwistCol.gen t.toTwistCol a)
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hfd
    change F.toFun _ = p.negOnePow • Y.d (F.toFun _) at hfd
    rw [Units.smul_def] at hfd
    rw [hfd, smul_smul, dSign_sq, one_smul]
  obtain ⟨w, hw, hdw⟩ := hac (p - 1) z (by rwa [sub_add_cancel]) hdz
  have h0 : (toHomotopyCategory B.toDGA).map F =
      (toHomotopyCategory B.toDGA).map (0 : TwistCol.module t.toTwistCol ⟶ Y.shift p) := by
    refine (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential B.toDGA
      (f := ⟨fdTwistEval Y t z, fdTwistEval_mem Y t hz⟩) (g := 0) hF rfl).mpr
      ⟨⟨fdTwistEval Y t w, fdTwistEval_mem Y t hw⟩, LinearMap.ext fun x ↦ ?_⟩
    induction x using DirectSum.Decomposition.inductionOn
        (TwistCol.module t.toTwistCol).grading with
    | zero => simp
    | add u v hu hv =>
      change Y.d _ - _ = _ at hu hv ⊢
      simp only [map_add, smul_add, sub_zero] at hu hv ⊢
      rw [show ∀ a b c d : Y.M, (a + b) - (c + d) = (a - c) + (b - d) from fun _ _ _ _ ↦ by abel,
        hu, hv]
    | @homogeneous q x =>
      change Y.d (fdTwistEval Y t w x.1) - DifferentialGraded.gradedSign R (p - 1) •
          fdTwistEval Y t w _ = fdTwistEval Y t z x.1 - 0
      rw [sub_zero, ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul,
        fdTwistEval_hom_d Y t hw x.2]
      exact congrArg (fun u ↦ fdTwistEval Y t u x.1) hdw
  rwa [Functor.map_zero] at h0

/-- For any right DG `fdDrinAlg B T`-module `X`, `fdTwistHomCx (restrictScalars X) (T k)` is
acyclic. -/
theorem fdTwistHomCx_restrict_acyclic {ι : Type} (T : ι → FDDrinfeldTest B)
    (X : DifferentialGradedModule.{0, 0, 0} (fdDrinAlg B T)) (k : ι) :
    (fdTwistHomCx (restrictScalars (fdDrinHom B T) X) (T k)).Acyclic := by
  letI := X.rmodule
  intro m z hz hdz
  let p := m + 1
  let za : Fin (T k).size → X.M := fun a ↦ z a
  have hz_gr : ∀ a, za a ∈ X.grading ((T k).deg a + p) := fun a ↦ (hz a).1
  have hz_e : ∀ a, op ((fdDrinHom B T).toAlgebraHom (B.idem ((T k).vert a))) • za a = za a :=
    fun a ↦ (hz a).2
  let u : Fin (T k).size → X.M := fun b ↦
    (p.negOnePow : ℤ) • ∑ a, op (fdDrinGen T k a b) • za a
  have hu : u ∈ fdTwistHomGr (restrictScalars (fdDrinHom B T) X) (T k) m := fun b ↦ by
    refine ⟨Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun a _ ↦
      X.mem_grading_congr (by omega)
        (X.smul_mem _ _ _ _ (hz_gr a) (fdDrinGen_mem T k a b))), ?_⟩
    change op ((fdDrinHom B T).toAlgebraHom (B.idem ((T k).vert b))) •
        ((p.negOnePow : ℤ) • ∑ a, op (fdDrinGen T k a b) • za a) =
      (p.negOnePow : ℤ) • ∑ a, op (fdDrinGen T k a b) • za a
    rw [smul_comm (op ((fdDrinHom B T).toAlgebraHom (B.idem ((T k).vert b)))) (p.negOnePow : ℤ),
      Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_smul, ← op_mul, fdDrinGen_right]
  refine ⟨u, hu, ?_⟩
  funext b
  have hdz_a : ∀ a, X.d (za a) = (p.negOnePow : ℤ) • ∑ j, op (fdDrinDelta T k j a) • za j := by
    intro a
    have := congrArg (fun f : Fin (T k).size → X.M ↦ f a) hdz
    change fdTwistHomD (restrictScalars (fdDrinHom B T) X) (T k) z a = 0 at this
    rwa [fdTwistHomD_apply_of_mem _ _ hz a, sub_eq_zero] at this
  change fdTwistHomD (restrictScalars (fdDrinHom B T) X) (T k) u b = za b
  rw [fdTwistHomD_apply_of_mem _ _ hu b]
  change X.d (u b) - (m.negOnePow : ℤ) • ∑ c, op (fdDrinDelta T k c b) • u c = za b
  have hmp : (m.negOnePow : ℤ) = -(p.negOnePow : ℤ) := by
    simp only [p, Int.negOnePow_succ, Units.val_neg, neg_neg]
  have hterm : ∀ a, X.d (op (fdDrinGen T k a b) • za a) =
      (p.negOnePow : ℤ) • (
        (∑ j, op (fdDrinGen T k a b) • op (fdDrinDelta T k j a) • za j) +
        (if a = b then za a else 0) -
        (∑ c, op (fdDrinGen T k c b) • op (fdDrinDelta T k a c) • za a) -
        (∑ c, op (fdDrinDelta T k c b) • op (fdDrinGen T k a c) • za a)) := fun a ↦ by
    rw [X.leibniz _ _ _ _ (hz_gr a) (fdDrinGen_mem T k a b), hdz_a a, fdDrin_d_gen,
      smul_comm (op _), Finset.smul_sum, fdc_negOnePow_add ((T k).deg a) p,
      mul_comm (((T k).deg a).negOnePow : ℤ), mul_smul, ← smul_add]
    congr 1
    rw [MulOpposite.op_sub, MulOpposite.op_sub, sub_smul, sub_smul, smul_sub, smul_sub, op_smul, op_smul, smul_assoc,
      smul_assoc, smul_smul, smul_smul, fdSign, dSign_sq, one_smul,
      show op (∑ c, fdDrinDelta T k a c * fdDrinGen T k c b) =
        ∑ c, op (fdDrinDelta T k a c * fdDrinGen T k c b) from map_sum opAddEquiv _ _,
      show op (∑ c, fdDrinGen T k a c * fdDrinDelta T k c b) =
        ∑ c, op (fdDrinGen T k a c * fdDrinDelta T k c b) from map_sum opAddEquiv _ _,
      Finset.sum_smul, Finset.sum_smul]
    simp only [op_mul, mul_smul]
    have hite : (((T k).deg a).negOnePow : ℤ) • op (if a = b then fdSign (T k) a •
        (fdDrinHom B T).toAlgebraHom (B.idem ((T k).vert a)) else 0) • za a =
        if a = b then za a else 0 := by
      split_ifs
      · rw [op_smul, smul_assoc, fdSign, smul_smul, dSign_sq, one_smul, hz_e a]
      · rw [op_zero, zero_smul, smul_zero]
    rw [hite]; abel
  dsimp only [u]
  simp only [map_zsmul, map_sum, hterm, ← Finset.smul_sum, smul_smul, dSign_sq, one_smul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    smul_comm (op _) (p.negOnePow : ℤ), hmp, neg_mul, neg_one_zsmul, sub_neg_eq_add]
  simp only [← Finset.smul_sum, Finset.smul_sum, smul_smul] at *
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a j ↦ (op (fdDrinGen T k a b) * op (fdDrinDelta T k j a)) • za j),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a c ↦ (op (fdDrinDelta T k c b) * op (fdDrinGen T k a c)) • za a)]
  abel

end HomComplex

/-! ## Section 4: Strict module extension for local `FDVertexProjective` modules -/

section ModuleExtend

variable {R : Type} [CommRing R] {B : FiniteDirectedDGA R}

/-- Right-action properties of the Drinfeld generators for a single test `t` on a `B`-module `Y`. -/
structure IsFDDrinTestAction (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA) (t : FDDrinfeldTest B)
    (F : Fin t.size → Fin t.size → Y.M →ₗ[R] Y.M) (a : Fin t.size) : Prop where
  tgt : ∀ b y, F a b (op (B.idem (t.vert a)) • y) = F a b y
  src : ∀ b y, op (B.idem (t.vert b)) • F a b y = F a b y
  mem : ∀ b q y, y ∈ Y.grading q → F a b y ∈ Y.grading (q + (t.deg b - t.deg a - 1))
  d_eq : ∀ b q y, y ∈ Y.grading q →
    Y.d (F a b y) = F a b (Y.d y) + (q.negOnePow : ℤ) • (
      (if a = b then fdSign t a • (op (B.idem (t.vert a)) • y) else 0) -
      fdSign t a • ∑ c, F c b (op (t.delta a c) • y) -
      fdSign t a • ∑ c, op (t.delta c b) • F a c y)

/-- Construct the Drinfeld generator actions for one test `t` on an `FDVertexProjective` module `Y`
with acyclic `fdTwistHomCx Y t`, by downward induction on `a : Fin t.size`. -/
theorem exists_isFDDrinTestAction (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (t : FDDrinfeldTest B) (hp : FDVertexProjective Y) (hac : (fdTwistHomCx Y t).Acyclic) :
    ∃ F : Fin t.size → Fin t.size → Y.M →ₗ[R] Y.M, ∀ a, IsFDDrinTestAction Y t F a := by
  suffices ∀ r : ℕ, ∃ F : Fin t.size → Fin t.size → Y.M →ₗ[R] Y.M,
      ∀ a : Fin t.size, t.size ≤ a.1 + r → IsFDDrinTestAction Y t F a by
    obtain ⟨F, hF⟩ := this t.size
    exact ⟨F, fun a ↦ hF a (Nat.le_add_left _ _)⟩
  intro r
  induction r with
  | zero => exact ⟨fun _ _ ↦ 0, fun a ha ↦ absurd ha (by omega)⟩
  | succ r ih =>
    by_cases hsz : r < t.size
    · obtain ⟨F, hF⟩ := ih
      let a0 : Fin t.size := ⟨t.size - 1 - r, by omega⟩
      have hgt : ∀ c : Fin t.size, a0.1 < c.1 → IsFDDrinTestAction Y t F c :=
        fun c hc ↦ hF c (by dsimp [a0] at hc; omega)
      let sa : ℤ := fdSign t a0
      have hsa_sq : sa * sa = 1 := dSign_sq _
      let W := (fdTwistHomCx Y t).scaleD (-sa)
      have hWac : W.Acyclic := (fdTwistHomCx Y t).scaleD_acyclic hac (by rw [neg_mul_neg, hsa_sq])
      let u : Y.M →ₗ[R] (Fin t.size → Y.M) :=
        { toFun := fun y b ↦
            -(if a0 = b then op (B.idem (t.vert a0)) • fdParity Y y else 0) +
              ∑ c, F c b (op (t.delta a0 c) • fdParity Y y)
          map_add' := fun _ _ ↦ funext fun b ↦ by
            simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
            split_ifs <;> abel
          map_smul' := fun rc _ ↦ funext fun b ↦ by
            simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_comm (op _) rc,
              smul_add, smul_neg, Finset.smul_sum]
            split_ifs <;> simp }
      have hu_e : ∀ y, u (op (B.idem (t.vert a0)) • y) = u y := fun y ↦ funext fun b ↦ by
        change -(if a0 = b then op (B.idem (t.vert a0)) • fdParity Y (op (B.idem (t.vert a0)) • y) else 0) +
            ∑ c, F c b (op (t.delta a0 c) • fdParity Y (op (B.idem (t.vert a0)) • y)) = _
        rw [fdParity_smul_idem]
        congr 1
        · split_ifs
          · rw [← mul_smul, ← op_mul, B.idem_self]
          · rfl
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← mul_smul, ← op_mul, t.delta_left a0 c]
      have hu_mem : ∀ q y, y ∈ Y.grading q → u y ∈ fdTwistHomGr Y t (q + (-t.deg a0)) := fun q y hy b ↦ by
        change _ ∈ Y.grading (t.deg b + (q + -t.deg a0)) ∧ op (B.idem (t.vert b)) • _ = _
        constructor
        · refine Submodule.add_mem _ (Submodule.neg_mem _ ?_) (Submodule.sum_mem _ fun c _ ↦ ?_)
          · split_ifs with h
            · subst h
              exact Y.mem_grading_congr (by ring)
                (Y.smul_mem q 0 _ _ (fdParity_mem Y hy) (B.idem_deg0 _))
            · exact Submodule.zero_mem _
          · by_cases hc : a0.1 < c.1
            · exact Y.mem_grading_congr (by ring) ((hgt c hc).mem b _ _
                (Y.smul_mem _ _ _ _ (fdParity_mem Y hy) (t.delta_mem a0 c)))
            · rw [t.delta_upper a0 c (Fin.le_def.mpr (Nat.le_of_not_lt hc)), op_zero, zero_smul, map_zero]
              exact Submodule.zero_mem _
        · change op (B.idem (t.vert b)) • (-(if a0 = b then op (B.idem (t.vert a0)) • fdParity Y y else 0) +
              ∑ c, F c b (op (t.delta a0 c) • fdParity Y y)) = _
          rw [smul_add, smul_neg, Finset.smul_sum]
          congr 1
          · congr 1
            split_ifs with h
            · subst h; rw [← mul_smul, ← op_mul, B.idem_self]
            · exact smul_zero _
          · refine Finset.sum_congr rfl fun c _ ↦ ?_
            by_cases hc : a0.1 < c.1
            · exact (hgt c hc).src b _
            · rw [t.delta_upper a0 c (Fin.le_def.mpr (Nat.le_of_not_lt hc)), op_zero, zero_smul, map_zero,
                smul_zero]
      have hu_cl : ∀ y, W.d (u y) = ((-t.deg a0).negOnePow : ℤ) • (u (Y.d y) : W.M) := fun y ↦ by
        rw [fdc_negOnePow_neg]
        induction y using DirectSum.Decomposition.inductionOn Y.grading with
        | zero => simp
        | add x1 x2 h1 h2 => simp only [map_add, smul_add, h1, h2]
        | @homogeneous q y =>
          obtain ⟨y, hy⟩ := y
          change (-sa) • fdTwistHomD Y t (u y) = sa • u (Y.d y)
          suffices hsum : fdTwistHomD Y t (u y) + u (Y.d y) = 0 by
            rw [eq_neg_of_add_eq_zero_left hsum, smul_neg, neg_smul, neg_neg]
          funext b
          rw [Pi.add_apply, Pi.zero_apply, fdTwistHomD_apply_of_mem Y t (hu_mem q y hy) b]
          have hp_sign : ((q + -t.deg a0).negOnePow : ℤ) = (q.negOnePow : ℤ) * sa := by
            rw [fdc_negOnePow_add, fdc_negOnePow_neg]
          have hu_y : ∀ x : Fin t.size, u y x = (q.negOnePow : ℤ) • (
              -(if a0 = x then op (B.idem (t.vert a0)) • y else 0) +
                ∑ c, F c x (op (t.delta a0 c) • y)) := fun x ↦ by
            change -(if a0 = x then op (B.idem (t.vert a0)) • fdParity Y y else 0) +
                ∑ c, F c x (op (t.delta a0 c) • fdParity Y y) = _
            rw [fdParity_of_mem Y hy]
            simp only [smul_add, smul_neg, Finset.smul_sum, smul_comm (op _) (q.negOnePow : ℤ),
              map_zsmul, apply_ite (q.negOnePow.1 • ·), smul_zero]
          have hu_dy : u (Y.d y) b = -(q.negOnePow : ℤ) • (
              -(if a0 = b then op (B.idem (t.vert a0)) • Y.d y else 0) +
                ∑ c, F c b (op (t.delta a0 c) • Y.d y)) := by
            change -(if a0 = b then op (B.idem (t.vert a0)) • fdParity Y (Y.d y) else 0) +
                ∑ c, F c b (op (t.delta a0 c) • fdParity Y (Y.d y)) = _
            rw [fdParity_of_mem Y (Y.d_mem q y hy), Int.negOnePow_succ, Units.val_neg,
              neg_smul, neg_smul, smul_add, neg_add, Finset.smul_sum, ← Finset.sum_neg_distrib]
            congr 1
            · split_ifs
              · rw [smul_neg, smul_neg, smul_comm (op _) (q.negOnePow : ℤ)]
              · simp
            · refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [smul_neg, map_neg, smul_comm (op _) (q.negOnePow : ℤ), map_zsmul]
          rw [hu_y b, hu_dy, hp_sign]
          have hpull : ∑ c, op (t.delta c b) • u y c = (q.negOnePow : ℤ) • ∑ c, op (t.delta c b) •
              (-(if a0 = c then op (B.idem (t.vert a0)) • y else 0) +
                ∑ j, F j c (op (t.delta a0 j) • y)) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [hu_y c, smul_comm (op (t.delta c b)) (q.negOnePow : ℤ)]
          rw [hpull, smul_smul, mul_right_comm (q.negOnePow : ℤ) sa (q.negOnePow : ℤ),
            dSign_sq, one_mul]
          simp only [map_zsmul, map_add, map_neg, map_sum, smul_add, smul_neg, smul_sub,
            Finset.sum_add_distrib, Finset.smul_sum,
            show ∀ (s : ℤ) (x : Y.M), -(s • x) = (-s) • x from fun _ _ ↦ (neg_smul _ _).symm]
          have hd_ite : Y.d (if a0 = b then op (B.idem (t.vert a0)) • y else 0) =
              if a0 = b then op (B.idem (t.vert a0)) • Y.d y else 0 := by
            split_ifs
            · exact fd_d_mod_smul_idem B _ y
            · exact map_zero _
          have hd_F : ∀ c, Y.d (F c b (op (t.delta a0 c) • y)) =
              F c b (op (t.delta a0 c) • Y.d y) +
              (q.negOnePow : ℤ) • F c b (op (B.toDGA.d (t.delta a0 c)) • y) -
              ((q.negOnePow : ℤ) * sa) • (
                (if c = b then op (t.delta a0 c) • y else 0) -
                ∑ j, F j b (op (t.delta c j) • op (t.delta a0 c) • y) -
                ∑ j, op (t.delta j b) • F c j (op (t.delta a0 c) • y)) := fun c ↦ by
            by_cases hc : a0.1 < c.1
            · rw [(hgt c hc).d_eq b _ _ (Y.smul_mem _ _ _ _ hy (t.delta_mem a0 c)),
                Y.leibniz _ _ _ _ hy (t.delta_mem a0 c), map_add, map_zsmul]
              have hsc : ((q + (t.deg c - t.deg a0 + 1)).negOnePow : ℤ) =
                  -((q.negOnePow : ℤ) * sa * fdSign t c) := by
                rw [fdc_negOnePow_add, fdc_negOnePow_add, fdc_negOnePow_sub, Int.negOnePow_one,
                  Units.val_neg, Units.val_one]
                simp only [sa, fdSign]; ring
              rw [hsc, neg_smul, ← sub_eq_add_neg, mul_smul]
              congr 2
              rw [smul_sub, smul_sub, smul_smul, smul_smul, dSign_sq, one_smul]
              congr 1
              · congr 1
                split_ifs with hcb
                · subst hcb
                  rw [smul_smul, dSign_sq, one_smul, ← op_mul, t.delta_right a0 c]
                · exact smul_zero _
              · rw [smul_smul, dSign_sq, one_smul]
            · simp [t.delta_upper a0 c (Fin.le_def.mpr (Nat.le_of_not_lt hc))]
          have hite_sum : ∑ c, (-sa) • op (t.delta c b) •
                (if a0 = c then op (B.idem (t.vert a0)) • y else 0) =
              -(sa • op (t.delta a0 b) • y) := by
            rw [Finset.sum_eq_single a0]
            · rw [if_pos rfl, ← mul_smul, ← op_mul, t.delta_left a0 b, neg_smul]
            · intro c _ hc; rw [if_neg hc.symm, smul_zero, smul_zero]
            · simp
          rw [hd_ite, hite_sum]
          simp only [hd_F, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub,
            smul_neg, Finset.smul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            smul_smul, ← mul_assoc, dSign_sq, one_mul, one_smul, neg_smul]
          have hmc_term : ∑ c, F c b (op (B.toDGA.d (t.delta a0 c)) • y) +
              ∑ c, ∑ j, sa • F j b (op (t.delta c j) • op (t.delta a0 c) • y) = 0 := by
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have h1 : ∑ c, sa • F j b (op (t.delta c j) • op (t.delta a0 c) • y) =
                sa • F j b (op (∑ c, t.delta a0 c * t.delta c j) • y) := by
              rw [← Finset.smul_sum, ← map_sum, Finset.op_sum, Finset.sum_smul]
              exact congrArg (sa • F j b ·)
                (Finset.sum_congr rfl fun c _ ↦ by rw [op_mul, mul_smul])
            rw [h1, show F j b (op (B.toDGA.d (t.delta a0 j)) • y) =
                sa • F j b (op (sa • B.toDGA.d (t.delta a0 j)) • y) from by
              change F j b (op (B.toDGA.d (t.delta a0 j)) • y) =
                sa • F j b ((sa • op (B.toDGA.d (t.delta a0 j))) • y)
              rw [smul_assoc, map_zsmul, smul_smul, hsa_sq, one_smul],
              ← smul_add, ← map_add, ← add_smul, ← MulOpposite.op_add, add_comm]
            change sa • F j b (op (∑ c, t.delta a0 c * t.delta c j +
              ((t.deg a0).negOnePow : ℤ) • B.toDGA.d (t.delta a0 j)) • y) = 0
            rw [t.mc a0 j, op_zero, zero_smul, map_zero, smul_zero]
          have hswap : ∑ c, ∑ j, sa • op (t.delta j b) • F c j (op (t.delta a0 c) • y) =
              ∑ c, ∑ j, sa • op (t.delta c b) • F j c (op (t.delta a0 j) • y) := Finset.sum_comm
          have hite_b2 : ∑ x : Fin t.size, sa • (if x = b then op (t.delta a0 x) • y else 0) =
              sa • op (t.delta a0 b) • y := by
            rw [Finset.sum_eq_single b]
            · simp
            · intro x _ hx; rw [if_neg hx, smul_zero]
            · simp
          rw [hite_b2, hswap]
          simp only [mul_smul, Finset.sum_neg_distrib]
          have heq : ∀ x0 x1 x2 x3 x4 x5 : Y.M,
              -x0 + (x1 + x2 - (x3 - x4 - x5)) - (-x3 + x5) + (- -x0 + -x1) = x2 + x4 :=
            fun _ _ _ _ _ _ ↦ by abel
          rw [heq, hmc_term]
      obtain ⟨H, hH_e, hH_mem, hH_eq⟩ := hp hWac hu_e hu_mem hu_cl
      let F' : Fin t.size → Fin t.size → Y.M →ₗ[R] Y.M := fun a b ↦
        if a = a0 then (LinearMap.proj b).comp H else F a b
      refine ⟨F', fun a ha ↦ ?_⟩
      by_cases haa : a = a0
      · subst haa
        have hF'_eq : ∀ c, a0.1 < c.1 → ∀ b, F' c b = F c b := fun c hc b ↦
          if_neg (fun h ↦ by subst h; omega)
        have hF'_a0 : ∀ b, F' a0 b = (LinearMap.proj b).comp H := fun b ↦ if_pos rfl
        have hH_mem_gr : ∀ q y, y ∈ Y.grading q →
            H y ∈ fdTwistHomGr Y t (q + (-t.deg a0 - 1)) := fun q y hy ↦ hH_mem q y hy
        refine ⟨fun b y ↦ by simp [hF'_a0, hH_e],
          fun b y ↦ by
            simp only [hF'_a0, LinearMap.comp_apply, LinearMap.proj_apply]
            induction y using DirectSum.Decomposition.inductionOn Y.grading with
            | zero => simp
            | add x1 x2 h1 h2 => simp only [map_add, Pi.add_apply, smul_add, h1, h2]
            | @homogeneous q y => exact (hH_mem_gr q y.1 y.2 b).2,
          fun b q y hy ↦ by
            simp only [hF'_a0, LinearMap.comp_apply, LinearMap.proj_apply]
            exact Y.mem_grading_congr (by ring) (hH_mem_gr q y hy b).1,
          fun b q y hy ↦ ?_⟩
        simp only [hF'_a0, LinearMap.comp_apply, LinearMap.proj_apply]
        have hsumF : ∑ c, F' c b (op (t.delta a0 c) • y) = ∑ c, F c b (op (t.delta a0 c) • y) :=
          Finset.sum_congr rfl fun c _ ↦ by
            by_cases hc : a0.1 < c.1
            · rw [hF'_eq c hc b]
            · simp [t.delta_upper a0 c (Fin.le_def.mpr (Nat.le_of_not_lt hc))]
        rw [hsumF]
        have heq0 := congrArg (fun z : W.M ↦ (-sa) • z b) (hH_eq y)
        change (-sa) • u y b = (-sa) • ((-sa) • fdTwistHomD Y t (H y) b +
            ((-t.deg a0).negOnePow : ℤ) • H (Y.d y) b) at heq0
        rw [fdc_negOnePow_neg, smul_add, smul_smul, neg_mul_neg, hsa_sq, one_smul,
          smul_smul, neg_mul, hsa_sq, neg_one_zsmul,
          fdTwistHomD_apply_of_mem Y t (hH_mem_gr q y hy) b] at heq0
        have hr_sign : ((q + (-t.deg a0 - 1)).negOnePow : ℤ) = -((q.negOnePow : ℤ) * sa) := by
          rw [fdc_negOnePow_add, fdc_negOnePow_sub, fdc_negOnePow_neg, Int.negOnePow_one,
            Units.val_neg, Units.val_one]
          simp only [sa]; ring
        rw [hr_sign] at heq0
        have huy : (-sa) • u y b = (q.negOnePow : ℤ) • (
            (if a0 = b then sa • (op (B.idem (t.vert a0)) • y) else 0) -
              sa • ∑ c, F c b (op (t.delta a0 c) • y)) := by
          change (-sa) • (-(if a0 = b then op (B.idem (t.vert a0)) • fdParity Y y else 0) +
              ∑ c, F c b (op (t.delta a0 c) • fdParity Y y)) = _
          rw [fdParity_of_mem Y hy, neg_smul, smul_add, neg_add, smul_neg, neg_neg, smul_sub,
            Finset.smul_sum, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · split_ifs
            · rw [smul_comm (op _) (q.negOnePow : ℤ), smul_comm sa (q.negOnePow : ℤ)]
            · simp
          · rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [smul_comm (op _) (q.negOnePow : ℤ), map_zsmul, smul_comm sa (q.negOnePow : ℤ)]
        rw [huy, neg_smul, sub_neg_eq_add, smul_sub, mul_smul] at heq0
        rw [smul_sub, smul_sub, ← sub_eq_zero]
        have heq1 := sub_eq_zero.mpr heq0
        rw [show ∀ x1 x2 x3 x4 x5 : Y.M,
            x1 - (x2 + (x3 - x4 - x5)) = -((x3 - x4) - (x1 + x5 + -x2)) from fun _ _ _ _ _ ↦ by abel]
        exact neg_eq_zero.mpr heq1
      · have hagt : a0.1 < a.1 := by
          have : a.1 ≠ a0.1 := fun h ↦ haa (Fin.ext h)
          dsimp [a0] at this ⊢; omega
        have hFa := hgt a hagt
        have hF'_eq : ∀ c, a0.1 < c.1 → ∀ b, F' c b = F c b := fun c hc b ↦
          if_neg (fun h ↦ by subst h; omega)
        refine ⟨fun b y ↦ by rw [hF'_eq a hagt b]; exact hFa.tgt b y,
          fun b y ↦ by rw [hF'_eq a hagt b]; exact hFa.src b y,
          fun b q y hy ↦ by rw [hF'_eq a hagt b]; exact hFa.mem b q y hy,
          fun b q y hy ↦ ?_⟩
        rw [hF'_eq a hagt b]
        have hs1 : ∑ c, F' c b (op (t.delta a c) • y) = ∑ c, F c b (op (t.delta a c) • y) :=
          Finset.sum_congr rfl fun c _ ↦ by
            by_cases hc : a.1 < c.1
            · rw [hF'_eq c (hagt.trans hc) b]
            · simp [t.delta_upper a c (Fin.mk_le_mk.mpr (by omega))]
        have hs2 : ∑ c, op (t.delta c b) • F' a c y = ∑ c, op (t.delta c b) • F a c y :=
          Finset.sum_congr rfl fun c _ ↦ by rw [hF'_eq a hagt c]
        rw [hs1, hs2]
        exact hFa.d_eq b q y hy
    · obtain ⟨F, hF⟩ := ih
      exact ⟨F, fun a ha ↦ hF a (by omega)⟩

/-- Extend an `FDVertexProjective` module `Y` with acyclic `fdTwistHomCx Y (T k)` strictly to a
right DG module over `fdDrinAlg B T`. -/
theorem exists_restrict_fdDrin_iso {ι : Type} (T : ι → FDDrinfeldTest B)
    (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA) (hp : FDVertexProjective Y)
    (hac : ∀ k, (fdTwistHomCx Y (T k)).Acyclic) :
    ∃ Z : DifferentialGradedModule.{0, 0, 0} (fdDrinAlg B T),
      Nonempty (restrictScalars (fdDrinHom B T) Z ≅ Y) := by
  choose F hF using fun k ↦ exists_isFDDrinTestAction Y (T k) hp (hac k)
  let oldActFD : B.toDGA.A →ₐ[R] (Module.End R Y.M)ᵐᵒᵖ :=
    { toFun := fun a ↦ op
        { toFun := fun y ↦ op a • y
          map_add' := smul_add (op a)
          map_smul' := fun r y ↦ smul_comm (op a) r y }
      map_one' := unop_injective (LinearMap.ext fun y ↦ one_smul _ y)
      map_mul' := fun a b ↦ unop_injective (LinearMap.ext fun y ↦ by
        change op (a * b) • y = op b • op a • y; rw [op_mul, mul_smul])
      map_zero' := unop_injective (LinearMap.ext fun y ↦ zero_smul _ y)
      map_add' := fun a b ↦ unop_injective (LinearMap.ext fun y ↦ by
        change op (a + b) • y = op a • y + op b • y; rw [MulOpposite.op_add, add_smul])
      commutes' := fun r ↦ unop_injective (LinearMap.ext fun y ↦ by
        change op (algebraMap R B.toDGA.A r) • y = r • y
        rw [Algebra.algebraMap_eq_smul_one, op_smul, op_one, smul_assoc, one_smul]) }
  let ev : FDDrinAlgEval T oldActFD :=
    { H := fun k a b ↦ op (F k a b)
      H_left := fun k a b ↦ unop_injective (LinearMap.ext fun y ↦ (hF k a).tgt b y)
      H_right := fun k a b ↦ unop_injective (LinearMap.ext fun y ↦ (hF k a).src b y) }
  let ρ : (fdDrinAlg B T).A →ₐ[R] (Module.End R Y.M)ᵐᵒᵖ := ev.algHom
  have hact_incl : ∀ (a : B.toDGA.A) (y : Y.M), act ρ ((fdDrinHom B T).toAlgebraHom a) y =
      op a • y := fun a y ↦ by
    change (ev.algHom ((fdDrinHom B T).toAlgebraHom a)).unop y = _; rw [ev.incl]; rfl
  have hact_gen : ∀ k a b (y : Y.M), act ρ (fdDrinGen T k a b) y = F k a b y := fun k a b y ↦ by
    change (ev.algHom (fdDrinGen T k a b)).unop y = _; rw [ev.gen]; rfl
  have hword_mem : ∀ (w : FDDrinBasis B T) (m : ℤ) (y : Y.M), y ∈ Y.grading m →
      act ρ (fdOfWord B T w) y ∈ Y.grading (m + w.1.deg) := by
    intro ⟨w, hw⟩; induction w with
    | nil α =>
      intro m y hy
      rw [← fdOfB_basis (T := T) α]
      exact (hact_incl (B.basis α) y).symm ▸ Y.smul_mem m _ y _ hy (B.basis_mem α)
    | snoc u g α ih =>
      rcases hw with ⟨hu, h1, h2⟩
      intro m y hy
      let _ := fdDrinRing B T
      have hw0 : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
          fdOfWord B T ⟨u, hu⟩ * fdOfGen B T g * fdOfB B T (B.basis α) :=
        (fdOfWord_snoc_eq u g α hu h1 h2).trans (fdSnocB_eq_mul T _ _ _)
      let wA : (fdDrinAlg B T).A := fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩
      let uA : (fdDrinAlg B T).A := fdOfWord B T ⟨u, hu⟩
      have hw' : wA = uA * fdDrinGen T g.1 g.2.1 g.2.2 *
          (fdDrinHom B T).toAlgebraHom (B.basis α) := hw0
      change act ρ wA y ∈ _
      rw [hw', act_mul, act_mul, hact_incl, hact_gen]
      exact Y.mem_grading_congr (by simp [FDDrinWord.deg]; ring)
        (Y.smul_mem _ _ _ _ ((hF g.1 g.2.1).mem g.2.2 _ _ (ih hu m y hy)) (B.basis_mem α))
  have hword_d : ∀ (w : FDDrinBasis B T) (m : ℤ) (y : Y.M), y ∈ Y.grading m →
      Y.d (act ρ (fdOfWord B T w) y) = act ρ (fdOfWord B T w) (Y.d y) +
        (m.negOnePow : ℤ) • act ρ ((fdDrinAlg B T).d (fdOfWord B T w)) y := by
    intro ⟨w, hw⟩; induction w with
    | nil α =>
      intro m y hy
      rw [← fdOfB_basis (T := T) α]
      change Y.d (act ρ ((fdDrinHom B T).toAlgebraHom (B.basis α)) y) =
        act ρ ((fdDrinHom B T).toAlgebraHom (B.basis α)) (Y.d y) +
          (m.negOnePow : ℤ) • act ρ ((fdDrinAlg B T).d ((fdDrinHom B T).toAlgebraHom (B.basis α))) y
      rw [← (fdDrinHom B T).map_d, hact_incl, hact_incl, hact_incl]
      exact Y.leibniz m _ y _ hy (B.basis_mem α)
    | snoc u g α ih =>
      rcases hw with ⟨hu, h1, h2⟩
      intro m y hy
      let _ := fdDrinRing B T
      have hw0 : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
          (fdOfWord B T ⟨u, hu⟩ * fdOfGen B T g) * fdOfB B T (B.basis α) :=
        (fdOfWord_snoc_eq u g α hu h1 h2).trans (fdSnocB_eq_mul T _ _ _)
      let wA : (fdDrinAlg B T).A := fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩
      let uA : (fdDrinAlg B T).A := fdOfWord B T ⟨u, hu⟩
      have hw' : wA = (uA * fdDrinGen T g.1 g.2.1 g.2.2) *
          (fdDrinHom B T).toAlgebraHom (B.basis α) := hw0
      have hdg : ∀ (q : ℤ) (z : Y.M), z ∈ Y.grading q →
          Y.d (act ρ (fdDrinGen T g.1 g.2.1 g.2.2) z) =
            act ρ (fdDrinGen T g.1 g.2.1 g.2.2) (Y.d z) +
              (q.negOnePow : ℤ) • act ρ ((fdDrinAlg B T).d (fdDrinGen T g.1 g.2.1 g.2.2)) z := by
        intro q z hz
        rw [hact_gen, hact_gen, (hF g.1 g.2.1).d_eq g.2.2 q z hz, fdDrin_d_gen,
          act_sub, act_sub, act_zsmul, act_zsmul, act_sum, act_sum]
        congr 2; congr 1
        · congr 1
          · split_ifs
            · rw [act_zsmul, hact_incl]
            · exact (act_zero ρ z).symm
          · congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [act_mul, fdDrinDelta, hact_incl, hact_gen]
        · congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [act_mul, fdDrinDelta, hact_gen, hact_incl]
      have hum := hword_mem ⟨u, hu⟩ m y hy
      have hugm : act ρ (fdDrinGen T g.1 g.2.1 g.2.2) (act ρ (fdOfWord B T ⟨u, hu⟩) y) ∈
          Y.grading (m + u.deg + g.deg) := by
        rw [hact_gen]; exact (hF g.1 g.2.1).mem g.2.2 _ _ hum
      change Y.d (act ρ wA y) = act ρ wA (Y.d y) + (m.negOnePow : ℤ) • act ρ ((fdDrinAlg B T).d wA) y
      rw [hw', act_mul, hact_incl, Y.leibniz _ _ _ _ (by rw [act_mul]; exact hugm) (B.basis_mem α),
        act_mul, hdg _ _ hum, ih hu m y hy,
        (fdDrinAlg B T).leibniz _ _ _ _
          (show uA * fdDrinGen T g.1 g.2.1 g.2.2 ∈ (fdDrinAlg B T).grading (u.deg + g.deg) from
            fdMulLin_mem (fdOfWord_mem ⟨u, hu⟩) (fdOfGen_mem g))
          ((fdDrinHom B T).map_grading _ _ (B.basis_mem α)),
        (fdDrinAlg B T).leibniz _ _ _ _
          (show uA ∈ (fdDrinAlg B T).grading u.deg from fdOfWord_mem ⟨u, hu⟩)
          (fdDrinGen_mem T g.1 g.2.1 g.2.2),
        ← (fdDrinHom B T).map_d]
      simp only [act_add, act_mul, act_zsmul, hact_incl, smul_add, smul_smul,
        ← Units.val_mul, ← Int.negOnePow_add, smul_comm (op (B.basis α)), add_assoc]
      dsimp only [act, uA]
      simp only [map_add, map_zsmul, smul_add, smul_comm (op (B.basis α))]
      abel
  let rmod : Module (fdDrinAlg B T).Aᵐᵒᵖ Y.M :=
    Module.compHom Y.M ((RingEquiv.opOp (Module.End R Y.M)).symm.toRingHom.comp
      (RingHom.op ρ.toRingHom))
  haveI : IsScalarTower R (fdDrinAlg B T).Aᵐᵒᵖ Y.M := by
    letI := rmod
    constructor; intro r a y
    change act ρ (unop (r • a)) y = r • act ρ (unop a) y
    rw [unop_smul, act_smul]
  let Z : DifferentialGradedModule.{0, 0, 0} (fdDrinAlg B T) :=
    { M := Y.M
      addCommGroup := Y.addCommGroup
      module := Y.module
      rmodule := rmod
      isScalarTower := inferInstance
      grading := Y.grading
      d := Y.d
      d_comp_d := Y.d_comp_d
      d_mem := Y.d_mem
      smul_mem := fun m n y a hy ha ↦ by
        let a' : FDDrinCarrier B T := a
        have ha' : a' ∈ fdDrinGrading B T n := ha
        let wA : FDDrinBasis B T → (fdDrinAlg B T).A := fun w ↦ fdOfWord B T w
        have ha_eq : a = ∑ w ∈ a'.support, a' w • wA w := by
          change a' = ∑ w ∈ a'.support, a' w • fdOfWord B T w
          conv_lhs => rw [← Finsupp.sum_single a']
          rw [Finsupp.sum]; exact Finset.sum_congr rfl fun w _ ↦ by simp [fdOfWord]
        change act ρ a y ∈ Y.grading (m + n)
        rw [ha_eq, act_sum]
        refine Submodule.sum_mem _ fun w hw ↦ ?_
        rw [act_smul]
        exact Submodule.smul_mem _ _ (ha' w hw ▸ hword_mem w m y hy)
      leibniz := fun m n y a hy ha ↦ by
        let a' : FDDrinCarrier B T := a
        let wA : FDDrinBasis B T → (fdDrinAlg B T).A := fun w ↦ fdOfWord B T w
        have ha_eq : a = ∑ w ∈ a'.support, a' w • wA w := by
          change a' = ∑ w ∈ a'.support, a' w • fdOfWord B T w
          conv_lhs => rw [← Finsupp.sum_single a']
          rw [Finsupp.sum]; exact Finset.sum_congr rfl fun w _ ↦ by simp [fdOfWord]
        change Y.d (act ρ a y) = act ρ a (Y.d y) + (m.negOnePow : ℤ) • act ρ ((fdDrinAlg B T).d a) y
        rw [ha_eq, act_sum, act_sum, map_sum, map_sum, act_sum,
          Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [act_smul, act_smul, map_smul, map_smul, act_smul, hword_d w m y hy, smul_add,
          smul_comm (a' w)] }
  exact ⟨Z, ⟨{ hom := { toFun := LinearMap.id
                        map_smul := fun y a ↦ hact_incl a y
                        map_grading := fun _ _ hy ↦ hy
                        map_d := rfl }
               inv := { toFun := LinearMap.id
                        map_smul := fun y a ↦ (hact_incl a y).symm
                        map_grading := fun _ _ hy ↦ hy
                        map_d := rfl } }⟩⟩

end ModuleExtend

/-! ## Section 5: `CompactLocalization (fdDrinHom B T)` and explicit locality -/

section CompactLoc

variable {R : Type} [CommRing R]

/-- Derived restrictions along `fdDrinHom B T` are precisely the objects shift-orthogonal to
every `(T k).toTwistCol.module`. -/
theorem fdDrinHom_shiftOrthogonal_iff (B : FiniteDirectedDGA R) {ι : Type}
    (T : ι → FDDrinfeldTest B) (Y : derivedCategory' B.toDGA) :
    (∀ k, ShiftOrthogonal ((toDerivedCategory' B.toDGA).obj (TwistCol.module (T k).toTwistCol)) Y) ↔
      ∃ Z, Nonempty ((derivedRestriction (fdDrinHom B T)).obj Z ≅ Y) := by
  have hcell : ∀ k, B.HasFiniteVertexCell (TwistCol.module (T k).toTwistCol) :=
    fun k ↦ fdDrinTestMod_hasFiniteVertexCell B (T k)
  constructor
  · intro hY
    obtain ⟨X, ⟨eX⟩⟩ := exists_toDerivedCategory_iso Y
    obtain ⟨P, f, hf, hP⟩ := exists_quasiIso_leftOrthogonal_acyclic B.toDGA X
    have : IsIso ((toDerivedCategory' B.toDGA).map f) :=
      (isIso_q_map_toHomotopyCategory_map_iff _ f).mpr hf
    let eP := asIso ((toDerivedCategory' B.toDGA).map f) ≪≫ eX
    have hPl : ∀ k, ShiftOrthogonal
        ((toDerivedCategory' B.toDGA).obj (TwistCol.module (T k).toTwistCol))
        ((toDerivedCategory' B.toDGA).obj P) :=
      fun k ↦ (hY k).iso (Iso.refl _) eP.symm
    obtain ⟨Z, ⟨g⟩⟩ := exists_restrict_fdDrin_iso T P
      (fdVertexProjective_of_leftOrthogonal P hP)
      fun k ↦ fdTwistHomCx_acyclic_of_local P (T k) fun m F ↦
        toHomotopyCategory_map_eq_zero_of_local (hcell k).leftOrthogonal_acyclic (hPl k) m F
    exact ⟨(toDerivedCategory' _).obj Z,
      ⟨derivedRestrictionObjIso _ Z ≪≫ (toDerivedCategory' _).mapIso g ≪≫ eP⟩⟩
  · rintro ⟨Z, ⟨eZ⟩⟩ k
    obtain ⟨X, ⟨eX⟩⟩ := exists_toDerivedCategory_iso Z
    refine ShiftOrthogonal.iso ?_ (Iso.refl _)
      ((derivedRestrictionObjIso _ X).symm ≪≫ (derivedRestriction _).mapIso eX ≪≫ eZ)
    intro m f
    exact local_of_toHomotopyCategory_map_eq_zero (hcell k).leftOrthogonal_acyclic
      (toHomotopyCategory_eq_zero_of_fdTwistHomCx_acyclic _ (T k)
        (fdTwistHomCx_restrict_acyclic T X k)) m f

/-- A DG `B`-module `Y` lies in the essential image of `derivedRestriction (fdDrinHom B T)` iff
`fdTwistHomCx Y (T k)` is acyclic for every `k`. -/
theorem exists_derivedRestriction_fdDrin_iso_iff (B : FiniteDirectedDGA R) {ι : Type}
    (T : ι → FDDrinfeldTest B) (Y : DifferentialGradedModule.{0, 0, 0} B.toDGA) :
    (∀ k, (fdTwistHomCx Y (T k)).Acyclic) ↔
      ∃ Z, Nonempty ((derivedRestriction (fdDrinHom B T)).obj Z ≅
        (toDerivedCategory' B.toDGA).obj Y) := by
  rw [← fdDrinHom_shiftOrthogonal_iff]
  refine forall_congr' fun k ↦ ?_
  have hcell := (fdDrinTestMod_hasFiniteVertexCell B (T k)).leftOrthogonal_acyclic
  exact ⟨fun hac n f ↦ local_of_toHomotopyCategory_map_eq_zero hcell
      (toHomotopyCategory_eq_zero_of_fdTwistHomCx_acyclic Y (T k) hac) n f,
    fun hloc ↦ fdTwistHomCx_acyclic_of_local Y (T k) fun m F ↦
      toHomotopyCategory_map_eq_zero_of_local hcell hloc m F⟩

/-- **Drinfeld DG quotients of any `FiniteDirectedDGA R` are compact localizations.** -/
theorem fdDrinHom_compactLocalization (B : FiniteDirectedDGA R) {ι : Type}
    (T : ι → FDDrinfeldTest B) : CompactLocalization (fdDrinHom B T) :=
  ⟨isHomologicalEpi_fdDrinHom B T, ι,
    fun k ↦ (toDerivedCategory' B.toDGA).obj (TwistCol.module (T k).toTwistCol),
    fun k ↦ (fdDrinTestMod_hasFiniteVertexCell B (T k)).isCompactObject,
    fdDrinHom_shiftOrthogonal_iff B T⟩

end CompactLoc

/-! ## Section 6: Opposite symmetry `FDDrinfeldTest.reverse` and `fdDrinHom_compactLocalization_opp` -/

section Opposite

variable {R : Type} [CommRing R]

private lemma fdc_oppTwistSign_sq (flip : Bool) (a b : ℤ) :
    oppTwistSign flip a b * oppTwistSign flip a b = 1 := by
  unfold oppTwistSign
  calc _ = (((if flip then b else a).negOnePow : ℤ) * ((if flip then b else a).negOnePow : ℤ)) *
        (((a * b).negOnePow : ℤ) * ((a * b).negOnePow : ℤ)) := by ring
    _ = 1 := by rw [dSign_sq, dSign_sq, mul_one]

private lemma fdc_oppGenSign_sq (flip : Bool) (a b : ℤ) :
    oppGenSign flip a b * oppGenSign flip a b = 1 := by
  unfold oppGenSign
  calc _ = (((if flip then b else a).negOnePow : ℤ) * ((if flip then b else a).negOnePow : ℤ)) *
        (((a * b).negOnePow : ℤ) * ((a * b).negOnePow : ℤ)) := by ring
    _ = 1 := by rw [dSign_sq, dSign_sq, mul_one]

private lemma fdc_oppGenSign_diag (flip : Bool) (a : ℤ) : oppGenSign flip a a = 1 := by
  unfold oppGenSign; cases flip <;> simp [fdc_negOnePow_mul_sq, dSign_sq]

private lemma fdc_oppTwistSign_true_neg_swap (a b : ℤ) :
    oppTwistSign true (-a) (-b) = oppTwistSign false b a := by
  simp [oppTwistSign, fdc_negOnePow_neg, neg_mul_neg, mul_comm]

private lemma fdc_oppGenSign_true_neg_swap (a b : ℤ) :
    oppGenSign true (-a) (-b) = oppGenSign false b a := by
  simp [oppGenSign, fdc_negOnePow_neg, neg_mul_neg, mul_comm]

private lemma fdc_opp_sign_triple (flip : Bool) (l i j : ℤ) :
    oppTwistSign flip i j * oppTwistSign flip l i * (((j - i + 1) * (i - l + 1)).negOnePow : ℤ) =
      (j.negOnePow : ℤ) * (l.negOnePow : ℤ) * oppTwistSign flip l j := by
  have he : (j - i + 1) * (i - l + 1) =
      (j * i + i * l + l * j) + (j + i + l + 1) - 2 * (i * (i + 1) / 2 + l * j + l) := by
    have hi : 2 * (i * (i + 1) / 2) = i * (i + 1) :=
      Int.mul_ediv_cancel' (Int.even_mul_succ_self i).two_dvd
    linarith
  have hpow : (((j - i + 1) * (i - l + 1)).negOnePow : ℤ) =
      -((i * j).negOnePow : ℤ) * ((l * i).negOnePow : ℤ) * ((l * j).negOnePow : ℤ) *
        (j.negOnePow : ℤ) * (i.negOnePow : ℤ) * (l.negOnePow : ℤ) := by
    rw [he, fdc_negOnePow_sub, Int.negOnePow_two_mul, Units.val_one, mul_one,
      fdc_negOnePow_add, fdc_negOnePow_add, fdc_negOnePow_add, fdc_negOnePow_add,
      fdc_negOnePow_add, fdc_negOnePow_add, Int.negOnePow_one, Units.val_neg, Units.val_one,
      mul_comm j i, mul_comm i l]
    ring
  rw [hpow]
  have s1 := dSign_sq i; have s2 := dSign_sq (i * j); have s3 := dSign_sq (l * i)
  cases flip
  · simp only [oppTwistSign, Bool.false_eq_true, ↓reduceIte]
    calc _ = -(i.negOnePow.1 * i.negOnePow.1) * ((i * j).negOnePow.1 * (i * j).negOnePow.1) *
          ((l * i).negOnePow.1 * (l * i).negOnePow.1) *
          (j.negOnePow.1 * l.negOnePow.1 * (l.negOnePow.1 * (l * j).negOnePow.1)) := by ring
      _ = _ := by rw [s1, s2, s3]; ring
  · simp only [oppTwistSign, ↓reduceIte]
    calc _ = -(i.negOnePow.1 * i.negOnePow.1) * ((i * j).negOnePow.1 * (i * j).negOnePow.1) *
          ((l * i).negOnePow.1 * (l * i).negOnePow.1) *
          (j.negOnePow.1 * l.negOnePow.1 * (j.negOnePow.1 * (l * j).negOnePow.1)) := by ring
      _ = _ := by rw [s1, s2, s3]; ring

private lemma fdc_antiHom_mul_graded {A C : DifferentialGradedAlgebra.{0, 0} R} (a : AntiHom A C)
    {p q : ℤ} {x y : A.A} (hx : x ∈ A.grading p) (hy : y ∈ A.grading q) :
    a.val (x * y) = ((p * q).negOnePow : ℤ) • (a.val y * a.val x) := by
  apply (rev C).injective
  rw [← a.apply, map_mul, a.apply, a.apply, rev_mul C (a.gr hy) (a.gr hx), mul_comm,
    Units.smul_def, map_zsmul]

/-- Reverse an `FDDrinfeldTest` across an `AntiHom` flipping vertex idempotents by `Fin.rev`. -/
def FDDrinfeldTest.reverseOfAnti {B₁ B₂ : FiniteDirectedDGA R} (hn : B₁.numVertices = B₂.numVertices)
    (flip : Bool) (φ : AntiHom B₁.toDGA B₂.toDGA)
    (hvtx : ∀ v, φ.val (B₁.idem v) = B₂.idem (v.rev.cast hn))
    (t : FDDrinfeldTest B₁) : FDDrinfeldTest B₂ where
  size := t.size
  vert a := ((t.vert a.rev).rev).cast hn
  deg a := -t.deg a.rev
  delta j i := oppTwistSign flip (t.deg i.rev) (t.deg j.rev) • φ.val (t.delta i.rev j.rev)
  delta_mem j i := Submodule.smul_of_tower_mem _ _ (by
    have h := φ.gr (t.delta_mem i.rev j.rev)
    rwa [show t.deg j.rev - t.deg i.rev + 1 = -t.deg i.rev - -t.deg j.rev + 1 by ring] at h)
  delta_left j i := by
    rw [mul_smul_comm, ← hvtx, ← φ.mul_right (B₁.idem_deg0 _), t.delta_right]
  delta_right j i := by
    rw [smul_mul_assoc, ← hvtx, ← φ.mul_left (B₁.idem_deg0 _), t.delta_left]
  delta_upper j i h := by
    rw [t.delta_upper i.rev j.rev (Fin.mk_le_mk.mpr (by simp [Fin.val_rev]; omega)),
      map_zero, smul_zero]
  mc j l := by
    let c_ji (i : Fin t.size) : ℤ := oppTwistSign flip (t.deg i.rev) (t.deg j.rev)
    let c_li (i : Fin t.size) : ℤ := oppTwistSign flip (t.deg l.rev) (t.deg i.rev)
    let c_lj : ℤ := oppTwistSign flip (t.deg l.rev) (t.deg j.rev)
    change ∑ i : Fin t.size, (c_ji i • φ.val (t.delta i.rev j.rev)) *
        (c_li i • φ.val (t.delta l.rev i.rev)) +
      ((-t.deg j.rev).negOnePow : ℤ) • B₂.toDGA.d (c_lj • φ.val (t.delta l.rev j.rev)) = 0
    have hterm : ∀ i : Fin t.size, (c_ji i • φ.val (t.delta i.rev j.rev)) *
        (c_li i • φ.val (t.delta l.rev i.rev)) =
        (((t.deg j.rev).negOnePow : ℤ) * ((t.deg l.rev).negOnePow : ℤ) * c_lj) •
          φ.val (t.delta l.rev i.rev * t.delta i.rev j.rev) := fun i ↦ by
      rw [smul_mul_smul_comm, fdc_antiHom_mul_graded φ (t.delta_mem l.rev i.rev)
        (t.delta_mem i.rev j.rev), smul_smul]
      congr 1
      have ht := fdc_opp_sign_triple flip (t.deg l.rev) (t.deg i.rev) (t.deg j.rev)
      have hsq := dSign_sq ((t.deg j.rev - t.deg i.rev + 1) * (t.deg i.rev - t.deg l.rev + 1))
      dsimp only [c_ji, c_li, c_lj]
      rw [mul_comm (t.deg i.rev - t.deg l.rev + 1)]
      calc oppTwistSign flip (t.deg i.rev) (t.deg j.rev) * oppTwistSign flip (t.deg l.rev) (t.deg i.rev)
          = oppTwistSign flip (t.deg i.rev) (t.deg j.rev) * oppTwistSign flip (t.deg l.rev) (t.deg i.rev) *
              (((t.deg j.rev - t.deg i.rev + 1) * (t.deg i.rev - t.deg l.rev + 1)).negOnePow.1 *
               ((t.deg j.rev - t.deg i.rev + 1) * (t.deg i.rev - t.deg l.rev + 1)).negOnePow.1) := by
            rw [hsq, mul_one]
        _ = (oppTwistSign flip (t.deg i.rev) (t.deg j.rev) * oppTwistSign flip (t.deg l.rev) (t.deg i.rev) *
              ((t.deg j.rev - t.deg i.rev + 1) * (t.deg i.rev - t.deg l.rev + 1)).negOnePow.1) *
              ((t.deg j.rev - t.deg i.rev + 1) * (t.deg i.rev - t.deg l.rev + 1)).negOnePow.1 := by ring
        _ = _ := by rw [ht]
    rw [fdc_negOnePow_neg, map_zsmul, ← φ.d, smul_smul]
    simp_rw [hterm]
    rw [← Finset.smul_sum, ← map_sum,
      show (∑ x, t.delta l.rev x.rev * t.delta x.rev j.rev) = ∑ x, t.delta l.rev x * t.delta x j.rev from
        Fintype.sum_bijective Fin.rev Fin.rev_bijective _ _ (fun _ ↦ rfl),
      show ((t.deg j.rev).negOnePow : ℤ) * ((t.deg l.rev).negOnePow : ℤ) * c_lj =
        (((t.deg j.rev).negOnePow : ℤ) * c_lj) * ((t.deg l.rev).negOnePow : ℤ) by ring,
      mul_smul, ← map_zsmul, ← smul_add, ← map_add]
    have hmc' : ((t.deg l.rev).negOnePow : ℤ) • ∑ x, t.delta l.rev x * t.delta x j.rev +
        B₁.toDGA.d (t.delta l.rev j.rev) = 0 := by
      have := congrArg (((t.deg l.rev).negOnePow : ℤ) • ·) (t.mc l.rev j.rev)
      rwa [smul_add, smul_smul, dSign_sq, one_smul, smul_zero] at this
    rw [hmc', map_zero, smul_zero]

/-- Canonical anti-homomorphism from `B.toDGA` to `B.oppFD.toDGA`. -/
def fdOppAnti (B : FiniteDirectedDGA R) : AntiHom B.toDGA B.oppFD.toDGA :=
  ⟨AntiHom.doubleRev B.toDGA⟩

lemma fdOppAnti_val (B : FiniteDirectedDGA R) (x : B.toDGA.A) :
    (fdOppAnti B).val x = rev B.toDGA x :=
  (rev (DifferentialGraded.Bimodule.oppAlgebra B.toDGA)).symm_apply_apply (rev B.toDGA x)

/-- Reverse an `FDDrinfeldTest B` to an `FDDrinfeldTest B.oppFD` (using `oppTwistSign false`). -/
def FDDrinfeldTest.reverse {B : FiniteDirectedDGA R} (t : FDDrinfeldTest B) :
    FDDrinfeldTest B.oppFD :=
  t.reverseOfAnti (B₂ := B.oppFD) (show B.numVertices = B.oppFD.numVertices from rfl) false
    (fdOppAnti B) (fun v ↦ by
    rw [fdOppAnti_val]
    change rev B.toDGA (B.idem v) = rev B.toDGA (B.idem v.rev.rev)
    rw [Fin.rev_rev])

private def fdExtendReverseAnti {B₁ B₂ : FiniteDirectedDGA R}
    (hn : B₁.numVertices = B₂.numVertices) (flip : Bool) (φ : AntiHom B₁.toDGA B₂.toDGA)
    (hvtx : ∀ v, φ.val (B₁.idem v) = B₂.idem (v.rev.cast hn))
    {ι : Type} (T : ι → FDDrinfeldTest B₁) (T' : ι → FDDrinfeldTest B₂)
    (hsz : ∀ k, (T' k).size = (T k).size)
    (hv : ∀ k a, (T' k).vert a = ((T k).vert (a.rev.cast (hsz k))).rev.cast hn)
    (hd : ∀ k a, (T' k).deg a = -(T k).deg (a.rev.cast (hsz k)))
    (hδ : ∀ k j i, (T' k).delta j i =
      oppTwistSign flip ((T k).deg (i.rev.cast (hsz k))) ((T k).deg (j.rev.cast (hsz k))) •
        φ.val ((T k).delta (i.rev.cast (hsz k)) (j.rev.cast (hsz k)))) :
    AntiHom (fdDrinAlg B₁ T) (fdDrinAlg B₂ T') := by
  let incl' := fdDrinHom B₂ T'
  let fBase : B₁.toDGA.Hom (DifferentialGraded.Bimodule.oppAlgebra (fdDrinAlg B₂ T')) :=
    (DifferentialGradedAlgebra.oppHom incl').comp φ.hom
  let castIdx : ∀ k, Fin (T k).size → Fin (T' k).size := fun k a ↦ (a.cast (hsz k).symm).rev
  have hcast_back : ∀ k a, (castIdx k a).rev.cast (hsz k) = a := fun k a ↦ by
    ext; simp [castIdx, Fin.val_rev]
  exact ⟨FDDrinSolution.dgHom (f := fBase)
    { H := fun k a b ↦ oppGenSign flip ((T k).deg a) ((T k).deg b) •
        rev _ (fdDrinGen T' k (castIdx k b) (castIdx k a))
      H_mem := fun k a b ↦ Submodule.smul_of_tower_mem _ _ ((rev_mem _ _ _).mpr (by
        have h := fdDrinGen_mem T' k (castIdx k b) (castIdx k a)
        rwa [hd, hd, hcast_back, hcast_back,
          show -(T k).deg a - -(T k).deg b - 1 = (T k).deg b - (T k).deg a - 1 by ring] at h))
      H_left := fun k a b ↦ by
        rw [mul_smul_comm]; congr 1
        change rev _ (incl'.toAlgebraHom (φ.val (B₁.idem ((T k).vert a)))) * _ = _
        rw [hvtx, rev_mul_right _ (incl'.map_grading 0 _ (B₂.idem_deg0 _))]
        congr 1
        have h := fdDrinGen_right T' k (castIdx k b) (castIdx k a)
        rwa [hv, hcast_back] at h
      H_right := fun k a b ↦ by
        rw [smul_mul_assoc]; congr 1
        change _ * rev _ (incl'.toAlgebraHom (φ.val (B₁.idem ((T k).vert b)))) = _
        rw [hvtx, rev_mul_left _ (incl'.map_grading 0 _ (B₂.idem_deg0 _))]
        congr 1
        have h := fdDrinGen_left T' k (castIdx k b) (castIdx k a)
        rwa [hv, hcast_back] at h
      H_d := fun k a b ↦ by
        let A' := fdDrinAlg B₂ T'
        let ga := fdDrinGen T' k (castIdx k b) (castIdx k a)
        rw [map_zsmul, ← rev_d A' ga, fdDrin_d_gen, map_sub, map_sub, map_zsmul, map_zsmul,
          map_sum, map_sum, smul_sub, smul_sub, smul_smul, smul_smul]
        have hmul_rev : ∀ {p q : ℤ} {u w : A'.A}, u ∈ A'.grading p → w ∈ A'.grading q →
            rev A' u * rev A' w = ((p * q).negOnePow : ℤ) • rev A' (w * u) := fun hu hw ↦ by
          rw [rev_mul A' hw hu, mul_comm, Units.smul_def]
        have hrev_bij : Function.Bijective (castIdx k) :=
          ⟨fun x y h ↦ by simpa [hcast_back] using congrArg (fun z ↦ z.rev.cast (hsz k)) h,
           fun y ↦ ⟨y.rev.cast (hsz k), by ext; simp [castIdx, Fin.val_rev]⟩⟩
        have hsg_b : fdSign (T' k) (castIdx k b) = ((T k).deg b).negOnePow := by
          simp [fdSign, hd, hcast_back]
        have hsign_prod : ∀ x y z : ℤ,
            oppGenSign flip y z * oppTwistSign flip x y * (((z - y - 1) * (y - x + 1)).negOnePow : ℤ) =
              ((x.negOnePow : ℤ) * (z.negOnePow : ℤ)) * oppGenSign flip x z := fun x y z ↦ by
          rw [show (((z - y - 1) * (y - x + 1)).negOnePow : ℤ) =
                (((z - y + 1) * (y - x + 1)).negOnePow : ℤ) by
              rw [show (z - y - 1) * (y - x + 1) = (z - y + 1) * (y - x + 1) - 2 * (y - x + 1) by ring,
                fdc_negOnePow_sub, Int.negOnePow_two_mul, Units.val_one, mul_one]]
          have ht := fdc_opp_sign_triple flip x y z
          have hg1 : oppGenSign flip y z = -oppTwistSign flip y z := by unfold oppGenSign oppTwistSign; ring
          have hg2 : oppGenSign flip x z = -oppTwistSign flip x z := by unfold oppGenSign oppTwistSign; ring
          rw [hg1, hg2]; linarith
        have hite : oppGenSign flip ((T k).deg a) ((T k).deg b) • rev A' (if castIdx k b = castIdx k a then
            fdSign (T' k) (castIdx k b) • incl'.toAlgebraHom (B₂.idem ((T' k).vert (castIdx k b)))
            else 0) = if a = b then fdSign (T k) a • fBase.toAlgebraHom (B₁.idem ((T k).vert a)) else 0 := by
          by_cases hab : a = b
          · subst hab; rw [if_pos rfl, if_pos rfl, fdc_oppGenSign_diag, one_smul, map_zsmul, hsg_b,
              hv, hcast_back]
            congr 1; change rev A' (incl'.toAlgebraHom _) = rev A' (incl'.toAlgebraHom (φ.val _)); rw [hvtx]
          · rw [if_neg (fun h ↦ hab (hrev_bij.1 h).symm), if_neg hab, map_zero, smul_zero]
        have hs1 : ∑ c, fBase.toAlgebraHom ((T k).delta a c) *
              (oppGenSign flip ((T k).deg c) ((T k).deg b) •
                rev A' (fdDrinGen T' k (castIdx k b) (castIdx k c))) =
            ((T k).deg a).negOnePow.1 • (oppGenSign flip ((T k).deg a) ((T k).deg b) *
              fdSign (T' k) (castIdx k b)) •
              ∑ c', rev A' (fdDrinGen T' k (castIdx k b) c' * fdDrinDelta T' k c' (castIdx k a)) := by
          rw [← Fintype.sum_bijective (castIdx k) hrev_bij _ _ (fun _ ↦ rfl),
            Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [mul_smul_comm]
          have hdm : incl'.toAlgebraHom (φ.val ((T k).delta a c)) ∈
              A'.grading ((T k).deg c - (T k).deg a + 1) :=
            incl'.map_grading _ _ (φ.gr ((T k).delta_mem a c))
          have hgm : fdDrinGen T' k (castIdx k b) (castIdx k c) ∈
              A'.grading ((T k).deg b - (T k).deg c - 1) := by
            have := fdDrinGen_mem T' k (castIdx k b) (castIdx k c)
            rwa [hd, hd, hcast_back, hcast_back,
              show -(T k).deg c - -(T k).deg b - 1 = (T k).deg b - (T k).deg c - 1 by ring] at this
          rw [show fBase.toAlgebraHom ((T k).delta a c) =
                rev A' (incl'.toAlgebraHom (φ.val ((T k).delta a c))) from rfl,
            hmul_rev hdm hgm, smul_smul, hsg_b, smul_smul, fdDrinDelta, hδ, hcast_back, hcast_back,
            map_zsmul, mul_smul_comm, map_zsmul, smul_smul]
          congr 1
          have hp := hsign_prod ((T k).deg a) ((T k).deg c) ((T k).deg b)
          have hsq := fdc_oppTwistSign_sq flip ((T k).deg a) ((T k).deg c)
          rw [mul_comm ((T k).deg c - (T k).deg a + 1)]
          linear_combination oppTwistSign flip ((T k).deg a) ((T k).deg c) * hp -
            (oppGenSign flip ((T k).deg c) ((T k).deg b) *
              (((T k).deg b - (T k).deg c - 1) * ((T k).deg c - (T k).deg a + 1)).negOnePow.1) * hsq
        have hs2 : ∑ c, (oppGenSign flip ((T k).deg a) ((T k).deg c) •
                rev A' (fdDrinGen T' k (castIdx k c) (castIdx k a))) *
              fBase.toAlgebraHom ((T k).delta c b) =
            ((T k).deg a).negOnePow.1 • (oppGenSign flip ((T k).deg a) ((T k).deg b) *
              fdSign (T' k) (castIdx k b)) •
              ∑ c', rev A' (fdDrinDelta T' k (castIdx k b) c' * fdDrinGen T' k c' (castIdx k a)) := by
          rw [← Fintype.sum_bijective (castIdx k) hrev_bij _ _ (fun _ ↦ rfl),
            Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [smul_mul_assoc]
          have hdm : incl'.toAlgebraHom (φ.val ((T k).delta c b)) ∈
              A'.grading ((T k).deg b - (T k).deg c + 1) :=
            incl'.map_grading _ _ (φ.gr ((T k).delta_mem c b))
          have hgm : fdDrinGen T' k (castIdx k c) (castIdx k a) ∈
              A'.grading ((T k).deg c - (T k).deg a - 1) := by
            have := fdDrinGen_mem T' k (castIdx k c) (castIdx k a)
            rwa [hd, hd, hcast_back, hcast_back,
              show -(T k).deg a - -(T k).deg c - 1 = (T k).deg c - (T k).deg a - 1 by ring] at this
          rw [show fBase.toAlgebraHom ((T k).delta c b) =
                rev A' (incl'.toAlgebraHom (φ.val ((T k).delta c b))) from rfl,
            hmul_rev hgm hdm, smul_smul, hsg_b, smul_smul, fdDrinDelta, hδ, hcast_back, hcast_back,
            map_zsmul, smul_mul_assoc, map_zsmul, smul_smul]
          congr 1
          have ht := fdc_opp_sign_triple flip ((T k).deg a) ((T k).deg c) ((T k).deg b)
          have heq : (((T k).deg c - (T k).deg a - 1) * ((T k).deg b - (T k).deg c + 1)).negOnePow.1 =
              (((T k).deg b - (T k).deg c + 1) * ((T k).deg c - (T k).deg a + 1)).negOnePow.1 := by
            rw [mul_comm, show ((T k).deg b - (T k).deg c + 1) * ((T k).deg c - (T k).deg a - 1) =
              ((T k).deg b - (T k).deg c + 1) * ((T k).deg c - (T k).deg a + 1) -
                2 * ((T k).deg b - (T k).deg c + 1) by ring,
              fdc_negOnePow_sub, Int.negOnePow_two_mul, Units.val_one, mul_one]
          have hg1 : oppGenSign flip ((T k).deg a) ((T k).deg c) = -oppTwistSign flip ((T k).deg a) ((T k).deg c) := by
            unfold oppGenSign oppTwistSign; ring
          have hg2 : oppGenSign flip ((T k).deg a) ((T k).deg b) = -oppTwistSign flip ((T k).deg a) ((T k).deg b) := by
            unfold oppGenSign oppTwistSign; ring
          have hsq := fdc_oppTwistSign_sq flip ((T k).deg c) ((T k).deg b)
          rw [heq, hg1, hg2]
          linear_combination -(oppTwistSign flip ((T k).deg c) ((T k).deg b)) * ht +
            (oppTwistSign flip ((T k).deg a) ((T k).deg c) *
              (((T k).deg b - (T k).deg c + 1) * ((T k).deg c - (T k).deg a + 1)).negOnePow.1) * hsq
        rw [hite, hs1, hs2]
        dsimp only [fdSign]
        rw [smul_smul, dSign_sq, one_smul, smul_smul, dSign_sq, one_smul]
        abel }⟩

/-- **The opposite of a Drinfeld DG quotient of a `FiniteDirectedDGA R` is also a compact
localization.** -/
theorem fdDrinHom_compactLocalization_opp (B : FiniteDirectedDGA R) {ι : Type}
    (T : ι → FDDrinfeldTest B) :
    CompactLocalization (DifferentialGradedAlgebra.oppHom (fdDrinHom B T)) := by
  let a : AntiHom B.toDGA B.oppFD.toDGA := fdOppAnti B
  let b : AntiHom B.oppFD.toDGA B.toDGA := ⟨(DifferentialGraded.Bimodule.oppAlgebra B.toDGA).idHom⟩
  have hab : a.Inverse b := ⟨fun x ↦ by
      change (rev B.toDGA).symm ((fdOppAnti B).val x) = x
      rw [fdOppAnti_val]; exact (rev B.toDGA).symm_apply_apply x,
    fun y ↦ by
      let y' : (DifferentialGraded.Bimodule.oppAlgebra B.toDGA).A := y
      change (fdOppAnti B).val ((rev B.toDGA).symm y') = y'
      rw [fdOppAnti_val]; exact (rev B.toDGA).apply_symm_apply y'⟩
  have ha_vtx : ∀ v, a.val (B.idem v) = B.oppFD.idem v.rev := fun v ↦ by
    change (fdOppAnti B).val (B.idem v) = rev B.toDGA (B.idem v.rev.rev)
    rw [fdOppAnti_val, Fin.rev_rev]
  have hb_vtx : ∀ v : Fin B.oppFD.numVertices, b.val (B.oppFD.idem v) = B.idem v.rev := fun v ↦ by
    let v' : Fin B.numVertices := v
    have h1 := ha_vtx v'.rev
    rw [Fin.rev_rev] at h1
    change b.val (B.oppFD.idem v') = B.idem v'.rev
    rw [← h1, hab.1]
  let T' : ι → FDDrinfeldTest B.oppFD := fun k ↦ (T k).reverse
  let c : AntiHom (fdDrinAlg B T) (fdDrinAlg B.oppFD T') :=
    fdExtendReverseAnti (show B.numVertices = B.oppFD.numVertices from rfl) false a ha_vtx T T'
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  let d : AntiHom (fdDrinAlg B.oppFD T') (fdDrinAlg B T) :=
    fdExtendReverseAnti (show B.oppFD.numVertices = B.numVertices from rfl) true b hb_vtx T' T
      (fun _ ↦ rfl)
      (fun k x ↦ Fin.ext (by
        simp only [T', FDDrinfeldTest.reverse, FDDrinfeldTest.reverseOfAnti, Fin.val_cast,
          Fin.val_rev, Fin.rev_rev, Fin.cast_refl, id_eq]
        have hlt : ((T k).vert x).1 < B.numVertices := ((T k).vert x).2
        change ((T k).vert x).1 = B.numVertices - (B.numVertices - (((T k).vert x).1 + 1) + 1)
        omega))
      (fun k x ↦ by simp [T', FDDrinfeldTest.reverse, FDDrinfeldTest.reverseOfAnti, Fin.rev_rev])
      (fun k j i ↦ by
        simp only [T', FDDrinfeldTest.reverse, FDDrinfeldTest.reverseOfAnti, Fin.cast_refl,
          id_eq, Fin.rev_rev, map_zsmul, smul_smul, fdc_oppTwistSign_true_neg_swap,
          fdc_oppTwistSign_sq, one_smul]
        exact (hab.1 ((T k).delta j i)).symm)
  have hc_incl : ∀ x, c.val ((fdDrinHom B T).toAlgebraHom x) =
      (fdDrinHom B.oppFD T').toAlgebraHom (a.val x) := fun x ↦ by
    apply (rev _).injective
    rw [← c.apply]
    exact (FDDrinSolution.dgHom_incl _ x).trans (by
      change rev _ ((fdDrinHom B.oppFD T').toAlgebraHom ((rev _).symm (a.hom.toAlgebraHom x))) = _
      rw [a.apply, LinearEquiv.symm_apply_apply])
  have hd_incl : ∀ y, d.val ((fdDrinHom B.oppFD T').toAlgebraHom y) =
      (fdDrinHom B T).toAlgebraHom (b.val y) := fun y ↦ by
    apply (rev _).injective
    rw [← d.apply]
    exact (FDDrinSolution.dgHom_incl _ y).trans (by
      change rev _ ((fdDrinHom B T).toAlgebraHom ((rev _).symm (b.hom.toAlgebraHom y))) = _
      rw [b.apply, LinearEquiv.symm_apply_apply])
  have hc_gen : ∀ k i j, c.val (fdDrinGen T k i j) =
      oppGenSign false ((T k).deg i) ((T k).deg j) • fdDrinGen T' k j.rev i.rev := fun k i j ↦ by
    apply (rev _).injective; rw [← c.apply, map_zsmul]; exact FDDrinSolution.dgHom_gen _ k i j
  have hd_gen : ∀ k i j, d.val (fdDrinGen T' k i j) =
      oppGenSign true ((T' k).deg i) ((T' k).deg j) • fdDrinGen T k j.rev i.rev := fun k i j ↦ by
    apply (rev _).injective; rw [← d.apply, map_zsmul]; exact FDDrinSolution.dgHom_gen _ k i j
  have hcd : c.Inverse d := by
    constructor
    · intro x
      have hhom : (d.read.comp c.hom).toAlgebraHom = (fdDrinAlg B T).idHom.toAlgebraHom :=
        fdDrinAlg_ext
          (fun u ↦ by
            change d.read.toAlgebraHom (c.hom.toAlgebraHom _) = _
            rw [c.apply, AntiHom.read_rev, hc_incl, hd_incl, hab.1]; rfl)
          (fun k i j ↦ by
            change d.read.toAlgebraHom (c.hom.toAlgebraHom _) = fdDrinGen T k i j
            rw [c.apply, AntiHom.read_rev, hc_gen, map_zsmul]
            let jr : Fin (T' k).size := j.rev
            let ir : Fin (T' k).size := i.rev
            change _ • d.val (fdDrinGen T' k jr ir) = _
            rw [hd_gen, smul_smul]
            simp only [jr, ir, T', FDDrinfeldTest.reverse, FDDrinfeldTest.reverseOfAnti,
              Fin.rev_rev, fdc_oppGenSign_true_neg_swap, fdc_oppGenSign_sq, one_smul])
      have hx := DFunLike.congr_fun hhom x
      change d.read.toAlgebraHom (c.hom.toAlgebraHom x) = x at hx
      rwa [c.apply, AntiHom.read_rev] at hx
    · intro y
      have hhom : (c.read.comp d.hom).toAlgebraHom = (fdDrinAlg B.oppFD T').idHom.toAlgebraHom :=
        fdDrinAlg_ext
          (fun u ↦ by
            change c.read.toAlgebraHom (d.hom.toAlgebraHom _) = _
            rw [d.apply, AntiHom.read_rev, hd_incl, hc_incl, hab.2]; rfl)
          (fun k i j ↦ by
            change c.read.toAlgebraHom (d.hom.toAlgebraHom _) = fdDrinGen T' k i j
            rw [d.apply, AntiHom.read_rev, hd_gen, map_zsmul]
            let jr : Fin (T k).size := j.rev
            let ir : Fin (T k).size := i.rev
            change _ • c.val (fdDrinGen T k jr ir) = _
            rw [hc_gen, smul_smul, show oppGenSign true ((T' k).deg i) ((T' k).deg j) *
                oppGenSign false ((T k).deg jr) ((T k).deg ir) = 1 from by
              simp only [jr, ir, T', FDDrinfeldTest.reverse, FDDrinfeldTest.reverseOfAnti,
                Fin.rev_rev, fdc_oppGenSign_true_neg_swap, fdc_oppGenSign_sq], one_zsmul]
            have hir : (ir.rev : Fin (T' k).size) = i := Fin.ext (by
              have hi : i.1 < (T k).size := i.2
              have hsz : (T' k).size = (T k).size := rfl
              change (T k).size - (i.rev.1 + 1) = i.1
              rw [Fin.val_rev]; omega)
            have hjr : (jr.rev : Fin (T' k).size) = j := Fin.ext (by
              have hj : j.1 < (T k).size := j.2
              have hsz : (T' k).size = (T k).size := rfl
              change (T k).size - (j.rev.1 + 1) = j.1
              rw [Fin.val_rev]; omega)
            exact congrArg₂ (fdDrinGen T' k) hir hjr)
      have hy := DFunLike.congr_fun hhom y
      change c.read.toAlgebraHom (d.hom.toAlgebraHom y) = y at hy
      rwa [d.apply, AntiHom.read_rev] at hy
  exact hab.localization hcd (fdDrinHom B T) (fdDrinHom B.oppFD T')
    (fun x ↦ (hc_incl x).symm) (fdDrinHom_compactLocalization B.oppFD T')

end Opposite

/-! ## Section 7: Extending `TwistEnd` maps across `fdDrinAlg B T` -/

section DrinExtend

variable {R : Type} [CommRing R] {B : FiniteDirectedDGA R}
  {A : DifferentialGradedAlgebra.{0, 0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
  (T : TwistCol.Data A ι) (v : ι → Fin B.numVertices) (φ : B.toDGA.Hom (TwistEnd.dga T))

/-- Predicate that `φ` sends each vertex idempotent `B.idem k` to the diagonal cut on
`{i // v i = k}`. -/
def FDDiagVertexMap : Prop :=
  ∀ (k : Fin B.numVertices) (j i : ι),
    TwistEnd.val T (φ.toAlgebraHom (B.idem k)) j i =
      if j = i ∧ v j = k then T.f j else 0

theorem fdDiagVertexMap_entry_eq_zero (hv : FDDiagVertexMap T v φ)
    {a b : Fin B.numVertices} {x : B.toDGA.A}
    (hl : B.idem a * x = x) (hr : x * B.idem b = x)
    {j i : ι} (h : v j ≠ a ∨ v i ≠ b) :
    TwistEnd.val T (φ.toAlgebraHom x) j i = 0 := by
  rw [show φ.toAlgebraHom x = φ.toAlgebraHom (B.idem a) * φ.toAlgebraHom x * φ.toAlgebraHom (B.idem b)
    by rw [← map_mul, ← map_mul, hl, hr]]
  change ∑ l, (∑ r, TwistEnd.val T (φ.toAlgebraHom (B.idem a)) j r *
      TwistEnd.val T (φ.toAlgebraHom x) r l) *
    TwistEnd.val T (φ.toAlgebraHom (B.idem b)) l i = 0
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [hv b l i]
  by_cases hli : l = i ∧ v l = b
  · rcases hli with ⟨rfl, rfl⟩
    have hja : v j ≠ a := h.resolve_right (not_not.mpr rfl)
    rw [Finset.sum_eq_zero fun r _ ↦ by
      rw [hv a j r, ite_eq_right (by intro ⟨_, h1⟩; exact hja h1), zero_mul], zero_mul]
  · rw [ite_eq_right hli, mul_zero]

/-- Induced twisted complex over `A` obtained by applying `φ` to an `FDDrinfeldTest B`. -/
def fdInduceTest (t : FDDrinfeldTest B) : TwistCol.Data A (Fin t.size × ι) where
  deg p := t.deg p.1 + T.deg p.2
  f p := T.f p.2
  f_mem p := T.f_mem p.2
  f_idem p := T.f_idem p.2
  f_d p := T.f_d p.2
  δ p q := (if p.1 = q.1 then ((t.deg p.1).negOnePow : ℤ) • T.δ p.2 q.2 else 0) +
    TwistEnd.val T (φ.toAlgebraHom (t.delta p.1 q.1)) p.2 q.2
  δ_mem p q := by
    refine Submodule.add_mem _ ?_ ?_
    · rcases p with ⟨a, j⟩; rcases q with ⟨b, i⟩; dsimp only
      split_ifs with h
      · subst h
        exact (show T.deg i - T.deg j + 1 = t.deg a + T.deg i - (t.deg a + T.deg j) + 1 by ring) ▸
          zsmul_mem (T.δ_mem j i) ((t.deg a).negOnePow : ℤ)
      · exact Submodule.zero_mem _
    · exact (show t.deg q.1 - t.deg p.1 + 1 + T.deg q.2 - T.deg p.2 =
        t.deg q.1 + T.deg q.2 - (t.deg p.1 + T.deg p.2) + 1 by ring) ▸
        φ.map_grading _ _ (t.delta_mem p.1 q.1) p.2 q.2
  δ_left p q := by
    rw [mul_add, ((φ.toAlgebraHom (t.delta p.1 q.1) : TwistEnd.Mat T).cut p.2 q.2).1]
    congr 1; split_ifs
    · rw [mul_smul_comm, T.δ_left]
    · rw [mul_zero]
  δ_right p q := by
    rw [add_mul, ((φ.toAlgebraHom (t.delta p.1 q.1) : TwistEnd.Mat T).cut p.2 q.2).2]
    congr 1; split_ifs
    · rw [smul_mul_assoc, T.δ_right]
    · rw [zero_mul]
  mc := by
    rintro ⟨a, j⟩ ⟨c, l⟩
    dsimp only
    simp only [Fintype.sum_prod_type]
    have hdiag : ∀ b : Fin t.size, ∀ x y : ι,
        TwistEnd.val T (φ.toAlgebraHom (t.delta b b)) x y = 0 := fun b _ _ ↦ by
      rw [t.delta_upper b b le_rfl, map_zero]; rfl
    by_cases hac : a = c
    · subst hac
      have hprod : ∀ b : Fin t.size, ∀ i : ι,
          TwistEnd.val T (φ.toAlgebraHom (t.delta a b)) j i *
            TwistEnd.val T (φ.toAlgebraHom (t.delta b a)) i l = 0 := fun b _ ↦ by
        by_cases hba : b ≤ a
        · rw [t.delta_upper a b hba, map_zero]; exact zero_mul _
        · rw [t.delta_upper b a (le_of_not_ge hba), map_zero]; exact mul_zero _
      have hsum : ∑ b : Fin t.size, ∑ i : ι,
          ((if a = b then ((t.deg a).negOnePow : ℤ) • T.δ j i else 0) +
            TwistEnd.val T (φ.toAlgebraHom (t.delta a b)) j i) *
          ((if b = a then ((t.deg b).negOnePow : ℤ) • T.δ i l else 0) +
            TwistEnd.val T (φ.toAlgebraHom (t.delta b a)) i l) =
          ∑ i : ι, T.δ j i * T.δ i l := by
        simp only [add_mul, mul_add, hprod, add_zero, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb.symm, hb])
          (by simp)]
        have hz1 : ∑ b : Fin t.size, ∑ i : ι,
            TwistEnd.val T (φ.toAlgebraHom (t.delta a b)) j i *
              (if b = a then ((t.deg b).negOnePow : ℤ) • T.δ i l else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            by_cases hba : b = a
            · subst hba; rw [hdiag, zero_mul]
            · simp [hba]
        have hz2 : ∑ b : Fin t.size, ∑ i : ι,
            (if a = b then ((t.deg a).negOnePow : ℤ) • T.δ j i else 0) *
              TwistEnd.val T (φ.toAlgebraHom (t.delta b a)) i l = 0 :=
          Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            by_cases hab : a = b
            · subst hab; rw [hdiag, mul_zero]
            · simp [hab]
        rw [hz1, hz2, add_zero, add_zero]
        refine Finset.sum_congr rfl fun _ _ ↦ by
          simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul, dSign_sq, one_smul]
      rw [hsum, ite_eq_left rfl, hdiag, add_zero, map_zsmul, smul_smul, Int.negOnePow_add,
        Units.val_mul, show (t.deg a).negOnePow.val * (T.deg j).negOnePow.val * (t.deg a).negOnePow.val =
          ((t.deg a).negOnePow.val * (t.deg a).negOnePow.val) * (T.deg j).negOnePow.val by ring,
        dSign_sq, one_mul]
      exact T.mc j l
    · have hsum : ∑ b : Fin t.size, ∑ i : ι,
          ((if a = b then ((t.deg a).negOnePow : ℤ) • T.δ j i else 0) +
            TwistEnd.val T (φ.toAlgebraHom (t.delta a b)) j i) *
          ((if b = c then ((t.deg b).negOnePow : ℤ) • T.δ i l else 0) +
            TwistEnd.val T (φ.toAlgebraHom (t.delta b c)) i l) =
          ((t.deg a).negOnePow : ℤ) • (∑ i : ι, T.δ j i * TwistEnd.val T (φ.toAlgebraHom (t.delta a c)) i l) +
          ((t.deg c).negOnePow : ℤ) • (∑ i : ι, TwistEnd.val T (φ.toAlgebraHom (t.delta a c)) j i * T.δ i l) +
          TwistEnd.val T (φ.toAlgebraHom (∑ b : Fin t.size, t.delta a b * t.delta b c)) j l := by
        simp only [add_mul, mul_add, Finset.sum_add_distrib]
        have hz0 : ∑ b : Fin t.size, ∑ i : ι,
            (if a = b then ((t.deg a).negOnePow : ℤ) • T.δ j i else 0) *
              (if b = c then ((t.deg b).negOnePow : ℤ) • T.δ i l else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            by_cases hab : a = b
            · subst hab; simp [hac]
            · simp [hab]
        have h1 : ∑ b : Fin t.size, ∑ i : ι,
            (if a = b then ((t.deg a).negOnePow : ℤ) • T.δ j i else 0) *
              TwistEnd.val T (φ.toAlgebraHom (t.delta b c)) i l =
            ((t.deg a).negOnePow : ℤ) • ∑ i : ι, T.δ j i * TwistEnd.val T (φ.toAlgebraHom (t.delta a c)) i l := by
          rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb.symm]) (by simp)]
          simp only [↓reduceIte, smul_mul_assoc, Finset.smul_sum]
        have h2 : ∑ b : Fin t.size, ∑ i : ι,
            TwistEnd.val T (φ.toAlgebraHom (t.delta a b)) j i *
              (if b = c then ((t.deg b).negOnePow : ℤ) • T.δ i l else 0) =
            ((t.deg c).negOnePow : ℤ) • ∑ i : ι, TwistEnd.val T (φ.toAlgebraHom (t.delta a c)) j i * T.δ i l := by
          rw [Finset.sum_eq_single c (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb]) (by simp)]
          simp only [↓reduceIte, mul_smul_comm, Finset.smul_sum]
        have h3 : TwistEnd.val T (φ.toAlgebraHom (∑ b : Fin t.size, t.delta a b * t.delta b c)) j l =
            ∑ b : Fin t.size, ∑ i : ι, TwistEnd.val T (φ.toAlgebraHom (t.delta a b)) j i *
              TwistEnd.val T (φ.toAlgebraHom (t.delta b c)) i l := by
          rw [map_sum]
          refine (TwistEnd.val_sum T Finset.univ
            (fun b : Fin t.size ↦ (φ.toAlgebraHom (t.delta a b * t.delta b c) : TwistEnd.Mat T)) j l).trans ?_
          refine Finset.sum_congr rfl fun b _ ↦ by rw [map_mul]; rfl
        rw [hz0, h1, h2, h3]; abel
      have hd_eq := congrArg (fun M : TwistEnd.Mat T ↦ TwistEnd.val T M j l)
        (show TwistEnd.dLin T (φ.toAlgebraHom (t.delta a c)) = φ.toAlgebraHom (B.toDGA.d (t.delta a c))
          from (φ.map_d (t.delta a c)).symm)
      rw [TwistEnd.val_dLin_homog T (φ.map_grading _ _ (t.delta_mem a c))] at hd_eq
      have hmc_eq := congrArg (fun x ↦ TwistEnd.val T (φ.toAlgebraHom x) j l) (t.mc a c)
      rw [map_add, map_zsmul, map_zero] at hmc_eq
      replace hmc_eq : TwistEnd.val T (φ.toAlgebraHom (∑ b : Fin t.size, t.delta a b * t.delta b c)) j l +
        ((t.deg a).negOnePow : ℤ) • TwistEnd.val T (φ.toAlgebraHom (B.toDGA.d (t.delta a c))) j l = 0 := hmc_eq
      rw [← hd_eq, smul_sub, smul_add, smul_smul, smul_smul,
        show (t.deg a).negOnePow.val * TwistCol.sgn T j = ((t.deg a + T.deg j).negOnePow : ℤ) by
          rw [TwistCol.sgn, Int.negOnePow_add, Units.val_mul],
        sub_eq_add_neg, ← neg_smul,
        show -((t.deg a).negOnePow.val * ((t.deg c - t.deg a + 1).negOnePow : ℤ)) =
          ((t.deg c).negOnePow : ℤ) by
          rw [Int.negOnePow_add, Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_mul,
            Units.val_neg, Units.val_one]
          linear_combination ((t.deg c).negOnePow : ℤ) * dSign_sq (t.deg a)] at hmc_eq
      rw [hsum, ite_eq_right hac, zero_add, ← hmc_eq]; abel

theorem fdDiagVertexMap_delta_eq_zero (hv : FDDiagVertexMap T v φ) {j i : ι} (hne : v j ≠ v i) :
    T.δ j i = 0 := by
  have hd := congrArg (fun M : TwistEnd.Mat T ↦ TwistEnd.val T M j i)
    (show TwistEnd.dLin T (φ.toAlgebraHom (B.idem (v i))) =
        φ.toAlgebraHom (B.toDGA.d (B.idem (v i))) from (φ.map_d _).symm)
  rw [TwistEnd.val_dLin_homog T (φ.map_grading 0 _ (B.idem_deg0 _)),
    Int.negOnePow_zero, Units.val_one, one_smul,
    hv (v i) j i, ite_eq_right (by intro ⟨h, _⟩; subst h; exact hne rfl), map_zero, smul_zero,
    add_zero,
    show ∑ l, T.δ j l * TwistEnd.val T (φ.toAlgebraHom (B.idem (v i))) l i = T.δ j i by
      rw [Finset.sum_eq_single i (fun l _ hl ↦ by
            rw [hv, ite_eq_right (by intro ⟨h, _⟩; exact hl h), mul_zero]) (by simp),
        hv, ite_eq_left ⟨rfl, rfl⟩, T.δ_right],
    show ∑ l, TwistEnd.val T (φ.toAlgebraHom (B.idem (v i))) j l * T.δ l i = 0 from
      Finset.sum_eq_zero fun _ _ ↦ by rw [hv, ite_eq_right (by intro ⟨_, h⟩; exact hne h), zero_mul],
    sub_zero, B.idem_d, map_zero] at hd
  exact hd

/-- Sub-twisted-complex of `fdInduceTest T φ t` supported on matching vertex pairs `v i = t.vert a`. -/
def fdInduceTestSub (hv : FDDiagVertexMap T v φ) (t : FDDrinfeldTest B) :
    TwistCol.Data A { p : Fin t.size × ι // v p.2 = t.vert p.1 } where
  deg p := (fdInduceTest T φ t).deg p.1
  f p := (fdInduceTest T φ t).f p.1
  f_mem p := (fdInduceTest T φ t).f_mem p.1
  f_idem p := (fdInduceTest T φ t).f_idem p.1
  f_d p := (fdInduceTest T φ t).f_d p.1
  δ p q := (fdInduceTest T φ t).δ p.1 q.1
  δ_mem p q := (fdInduceTest T φ t).δ_mem p.1 q.1
  δ_left p q := (fdInduceTest T φ t).δ_left p.1 q.1
  δ_right p q := (fdInduceTest T φ t).δ_right p.1 q.1
  mc p r := by
    rw [← (fdInduceTest T φ t).mc p.1 r.1]; congr 1
    refine (Finset.sum_subtype (Finset.univ.filter fun q : Fin t.size × ι ↦ v q.2 = t.vert q.1)
      (fun _ ↦ by simp) (fun q ↦ (fdInduceTest T φ t).δ p.1 q * (fdInduceTest T φ t).δ q r.1)).symm.trans ?_
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have h0 : (fdInduceTest T φ t).δ p.1 q = 0 := by
      change (if p.1.1 = q.1 then ((t.deg p.1.1).negOnePow : ℤ) • T.δ p.1.2 q.2 else 0) +
        TwistEnd.val T (φ.toAlgebraHom (t.delta p.1.1 q.1)) p.1.2 q.2 = 0
      rw [fdDiagVertexMap_entry_eq_zero T v φ hv (t.delta_left _ _) (t.delta_right _ _) (Or.inr hq),
        add_zero]
      split_ifs with hpq
      · rw [fdDiagVertexMap_delta_eq_zero T v φ hv (fun he ↦ hq (hpq ▸ he.symm.trans p.2)), smul_zero]
      · rfl
    rw [h0, zero_mul]

/-- **Extend a `TwistEnd` map across `fdDrinAlg B P` whenever every induced test is acyclic.** -/
theorem exists_fdDrinSolution_of_acyclic (hv : FDDiagVertexMap T v φ)
    (w : ι → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i)
    {κ : Type} (P : κ → FDDrinfeldTest B)
    (hacyc : ∀ k : κ, acyclic' A ((toHomotopyCategory A).obj
      (TwistCol.module (fdInduceTestSub T v φ hv (P k))))) :
    Nonempty (FDDrinSolution P φ) := by
  have hzero_cross : ∀ (t : FDDrinfeldTest B) {p q : Fin t.size × ι},
      (v p.2 = t.vert p.1 ∧ v q.2 ≠ t.vert q.1) ∨ (v p.2 ≠ t.vert p.1 ∧ v q.2 = t.vert q.1) →
      (fdInduceTest T φ t).δ p q = 0 := by
    intro t p q h
    change (if p.1 = q.1 then ((t.deg p.1).negOnePow : ℤ) • T.δ p.2 q.2 else 0) +
      TwistEnd.val T (φ.toAlgebraHom (t.delta p.1 q.1)) p.2 q.2 = 0
    rw [fdDiagVertexMap_entry_eq_zero T v φ hv (t.delta_left _ _) (t.delta_right _ _)
      (h.elim (fun x ↦ Or.inr x.2) (fun x ↦ Or.inl x.1)), add_zero]
    split_ifs with hpq
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [fdDiagVertexMap_delta_eq_zero T v φ hv (fun he ↦ h2 (hpq ▸ he.symm.trans h1)), smul_zero]
      · rw [fdDiagVertexMap_delta_eq_zero T v φ hv (fun he ↦ h1 (he.trans (hpq ▸ h2))), smul_zero]
    · rfl
  have hsingle : ∀ (t : FDDrinfeldTest B),
      acyclic' A ((toHomotopyCategory A).obj (TwistCol.module (fdInduceTestSub T v φ hv t))) →
      ∃ H : Fin t.size → Fin t.size → (TwistEnd.dga T).A,
        (∀ a b, H a b ∈ (TwistEnd.dga T).grading (t.deg b - t.deg a - 1)) ∧
        (∀ a b, φ.toAlgebraHom (B.idem (t.vert a)) * H a b = H a b) ∧
        (∀ a b, H a b * φ.toAlgebraHom (B.idem (t.vert b)) = H a b) ∧
        (∀ a b, (TwistEnd.dga T).d (H a b) =
          (if a = b then fdSign t a • φ.toAlgebraHom (B.idem (t.vert a)) else 0)
            - fdSign t a • ∑ c, φ.toAlgebraHom (t.delta a c) * H c b
            - fdSign t a • ∑ c, H a c * φ.toAlgebraHom (t.delta c b)) := by
    intro t ht
    let S := fdInduceTestSub T v φ hv t
    let M := TwistCol.module S
    have hwt : ∀ p q : { p : Fin t.size × ι // v p.2 = t.vert p.1 }, S.δ p q ≠ 0 →
        p.1.1.1 * (Finset.univ.sup w + 1) + w p.1.2 < q.1.1.1 * (Finset.univ.sup w + 1) + w q.1.2 := by
      rintro ⟨⟨a, j⟩, _⟩ ⟨⟨b, i⟩, _⟩ hne
      change (if a = b then ((t.deg a).negOnePow : ℤ) • T.δ j i else 0) +
        TwistEnd.val T (φ.toAlgebraHom (t.delta a b)) j i ≠ 0 at hne
      by_cases hab : a = b
      · subst hab
        rw [t.delta_upper a a le_rfl] at hne
        simp only [ite_true, map_zero, show TwistEnd.val T (0 : TwistEnd.Mat T) j i = 0 from rfl,
          add_zero] at hne
        exact Nat.add_lt_add_left (hw j i fun h ↦ hne (by rw [h, smul_zero, zero_add]; rfl)) _
      · rw [ite_eq_right hab, zero_add] at hne
        have hlt : a.1 < b.1 := by
          by_contra hle; exact hne (by rw [t.delta_upper a b (Fin.mk_le_mk.mpr (by omega)), map_zero]; rfl)
        have hle_j : w j ≤ Finset.univ.sup w := Finset.le_sup (Finset.mem_univ j)
        nlinarith
    have hkp := TwistCol.leftOrthogonal S _ hwt
    obtain ⟨h, hdeg, hrel⟩ := (General.isNullHomotopic_iff_homotopic_zero (𝟙 M)).mpr
      ((General.leftOrthogonal_acyclic_iff M).mp hkp M ht (𝟙 M))
    let H : Fin t.size → Fin t.size → TwistEnd.Mat T := fun a b ↦
      ⟨Matrix.of fun j i ↦
        if hj : v j = t.vert a then
          if hi : v i = t.vert b then
            TwistCol.ent S (h (TwistCol.gen S ⟨(b, i), hi⟩)) ⟨(a, j), hj⟩
          else 0
        else 0, fun j i ↦ by
        dsimp only [Matrix.of_apply]
        split_ifs with hj hi
        · refine ⟨TwistCol.f_ent S _ ⟨(a, j), hj⟩, ?_⟩
          have hsm := h.map_smul (op (T.f i)) (TwistCol.gen S ⟨(b, i), hi⟩)
          have hgf : op (T.f i) • TwistCol.gen S ⟨(b, i), hi⟩ = TwistCol.gen S ⟨(b, i), hi⟩ :=
            (TwistCol.basis S).gen_f ⟨(b, i), hi⟩
          rw [hgf] at hsm
          exact (congrArg (fun z ↦ TwistCol.ent S z ⟨(a, j), hj⟩) hsm).symm
        all_goals simp⟩
    refine ⟨fun a b ↦ H a b, fun a b j i ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
    · change (if hj : v j = t.vert a then if hi : v i = t.vert b then _ else 0 else 0) ∈ _
      split_ifs with hj hi
      · exact (show t.deg b + T.deg i - 1 - (t.deg a + T.deg j) =
          t.deg b - t.deg a - 1 + T.deg i - T.deg j by ring) ▸
          hdeg _ _ ((TwistCol.basis S).gen_mem ⟨(b, i), hi⟩) ⟨(a, j), hj⟩
      all_goals exact Submodule.zero_mem _
    · refine TwistEnd.ext T fun j i ↦ ?_
      change ∑ l, TwistEnd.val T (φ.toAlgebraHom (B.idem (t.vert a))) j l *
          TwistEnd.val T (H a b) l i = TwistEnd.val T (H a b) j i
      rw [Finset.sum_eq_single j (fun l _ hl ↦ by
            rw [hv, ite_eq_right (by intro ⟨h, _⟩; exact hl h.symm), zero_mul]) (by simp), hv]
      by_cases hj : v j = t.vert a
      · rw [ite_eq_left ⟨rfl, hj⟩, ((H a b).cut j i).1]
      · rw [ite_eq_right (by intro ⟨_, h⟩; exact hj h), zero_mul]
        change 0 = if _ : v j = t.vert a then _ else 0; rw [dite_eq_right hj]
    · refine TwistEnd.ext T fun j i ↦ ?_
      change ∑ l, TwistEnd.val T (H a b) j l *
          TwistEnd.val T (φ.toAlgebraHom (B.idem (t.vert b))) l i = TwistEnd.val T (H a b) j i
      rw [Finset.sum_eq_single i (fun l _ hl ↦ by
            rw [hv, ite_eq_right (by intro ⟨h, _⟩; exact hl h), mul_zero]) (by simp), hv]
      by_cases hi : v i = t.vert b
      · rw [ite_eq_left ⟨rfl, hi⟩, ((H a b).cut j i).2]
      · rw [ite_eq_right (by intro ⟨_, h⟩; exact hi h), mul_zero]
        change 0 = if _ : v j = t.vert a then if _ : v i = t.vert b then _ else 0 else 0
        split_ifs <;> rfl
    · refine TwistEnd.ext T fun j i ↦ ?_
      have hHmem : H a b ∈ TwistEnd.gr T (t.deg b - t.deg a - 1) := fun j' i' ↦ by
        change (if hj : v j' = t.vert a then if hi : v i' = t.vert b then _ else 0 else 0) ∈ _
        split_ifs with hj hi
        · exact (show t.deg b + T.deg i' - 1 - (t.deg a + T.deg j') =
            t.deg b - t.deg a - 1 + T.deg i' - T.deg j' by ring) ▸
            hdeg _ _ ((TwistCol.basis S).gen_mem ⟨(b, i'), hi⟩) ⟨(a, j'), hj⟩
        all_goals exact Submodule.zero_mem _
      let φM : B.toDGA.A → TwistEnd.Mat T := fun x ↦ φ.toAlgebraHom x
      by_cases hj : v j = t.vert a
      · by_cases hi : v i = t.vert b
        · have hgid := congrArg (fun z ↦ TwistCol.ent S z ⟨(a, j), hj⟩)
            (hrel (TwistCol.gen S ⟨(b, i), hi⟩))
          change TwistCol.ent S (TwistCol.gen S ⟨(b, i), hi⟩) ⟨(a, j), hj⟩ =
            TwistCol.ent S (M.d (h (TwistCol.gen S ⟨(b, i), hi⟩))) ⟨(a, j), hj⟩ +
            TwistCol.ent S (h (M.d (TwistCol.gen S ⟨(b, i), hi⟩))) ⟨(a, j), hj⟩ at hgid
          rw [TwistCol.ent_gen, TwistCol.ent_d, TwistCol.d_gen, map_sum, TwistCol.ent_sum,
            Finset.sum_apply] at hgid
          have hdh_sum : ∑ q : { p : Fin t.size × ι // v p.2 = t.vert p.1 },
              S.δ ⟨(a, j), hj⟩ q * TwistCol.ent S (h (TwistCol.gen S ⟨(b, i), hi⟩)) q =
              ((t.deg a).negOnePow : ℤ) • (∑ l, T.δ j l * TwistEnd.val T (H a b) l i) +
              ∑ c, TwistEnd.val T (φM (t.delta a c) * H c b) j i := by
            have h1 : ∀ q : { p : Fin t.size × ι // v p.2 = t.vert p.1 },
                S.δ ⟨(a, j), hj⟩ q * TwistCol.ent S (h (TwistCol.gen S ⟨(b, i), hi⟩)) q =
                (fdInduceTest T φ t).δ (a, j) q.1 * TwistEnd.val T (H q.1.1 b) q.1.2 i := by
              rintro ⟨⟨c, l⟩, hcl⟩
              change _ = _ * (if _ : v l = t.vert c then if _ : v i = t.vert b then _ else 0 else 0)
              rw [dite_eq_left hcl, dite_eq_left hi]; rfl
            simp_rw [h1]
            refine (Finset.sum_subtype (Finset.univ.filter fun q : Fin t.size × ι ↦ v q.2 = t.vert q.1)
              (fun _ ↦ by simp) (fun q ↦ (fdInduceTest T φ t).δ (a, j) q * TwistEnd.val T (H q.1 b) q.2 i)).symm.trans ?_
            rw [Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq ↦ by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                  rw [hzero_cross t (Or.inl ⟨hj, hq⟩), zero_mul],
              Fintype.sum_prod_type]
            have hδ_def : ∀ c l, (fdInduceTest T φ t).δ (a, j) (c, l) =
                (if a = c then ((t.deg a).negOnePow : ℤ) • T.δ j l else 0) +
                  TwistEnd.val T (φM (t.delta a c)) j l := fun _ _ ↦ rfl
            simp only [hδ_def, add_mul, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single a (fun c _ hc ↦ Finset.sum_eq_zero fun _ _ ↦ by
                rw [ite_eq_right hc.symm, zero_mul]) (by simp)]
            simp only [ite_true, smul_mul_assoc, ← Finset.smul_sum]
          have hhd_sum : ∑ q : { p : Fin t.size × ι // v p.2 = t.vert p.1 },
              TwistCol.ent S (h (op (S.δ q ⟨(b, i), hi⟩) • TwistCol.gen S q)) ⟨(a, j), hj⟩ =
              ((t.deg b).negOnePow : ℤ) • (∑ l, TwistEnd.val T (H a b) j l * T.δ l i) +
              ∑ c, TwistEnd.val T (H a c * φM (t.delta c b)) j i := by
            have h1 : ∀ q : { p : Fin t.size × ι // v p.2 = t.vert p.1 },
                TwistCol.ent S (h (op (S.δ q ⟨(b, i), hi⟩) • TwistCol.gen S q)) ⟨(a, j), hj⟩ =
                TwistEnd.val T (H a q.1.1) j q.1.2 * (fdInduceTest T φ t).δ q.1 (b, i) := by
              rintro ⟨⟨c, l⟩, hcl⟩
              rw [h.map_smul]
              change _ = (if _ : v j = t.vert a then if _ : v l = t.vert c then _ else 0 else 0) * _
              rw [dite_eq_left hj, dite_eq_left hcl]; rfl
            simp_rw [h1]
            refine (Finset.sum_subtype (Finset.univ.filter fun q : Fin t.size × ι ↦ v q.2 = t.vert q.1)
              (fun _ ↦ by simp) (fun q ↦ TwistEnd.val T (H a q.1) j q.2 * (fdInduceTest T φ t).δ q (b, i))).symm.trans ?_
            rw [Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq ↦ by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                  rw [hzero_cross t (Or.inr ⟨hq, hi⟩), mul_zero],
              Fintype.sum_prod_type]
            have hδ_def : ∀ c l, (fdInduceTest T φ t).δ (c, l) (b, i) =
                (if c = b then ((t.deg c).negOnePow : ℤ) • T.δ l i else 0) +
                  TwistEnd.val T (φM (t.delta c b)) l i := fun _ _ ↦ rfl
            simp only [hδ_def, mul_add, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single b (fun c _ hc ↦ Finset.sum_eq_zero fun _ _ ↦ by
                rw [ite_eq_right hc, mul_zero]) (by simp)]
            simp only [ite_true, mul_smul_comm, ← Finset.smul_sum]
          have hHab : TwistCol.ent S (h (TwistCol.gen S ⟨(b, i), hi⟩)) ⟨(a, j), hj⟩ =
              TwistEnd.val T (H a b) j i := by
            change _ = if _ : v j = t.vert a then if _ : v i = t.vert b then _ else 0 else 0
            rw [dite_eq_left hj, dite_eq_left hi]
          have hsingle_eq : (Pi.single ⟨(b, i), hi⟩ (S.f ⟨(b, i), hi⟩) :
              { p : Fin t.size × ι // v p.2 = t.vert p.1 } → A.A) ⟨(a, j), hj⟩ =
              if a = b then TwistEnd.val T (φ.toAlgebraHom (B.idem (t.vert a))) j i else 0 := by
            by_cases hab : a = b
            · subst hab; rw [ite_eq_left rfl, hv]
              by_cases hji : j = i
              · subst hji; rw [ite_eq_left ⟨rfl, hj⟩, Pi.single_eq_same]; rfl
              · rw [ite_eq_right (by intro ⟨h, _⟩; exact hji h),
                  Pi.single_eq_of_ne (fun h ↦ hji (congrArg (fun z ↦ z.1.2) h))]
            · rw [ite_eq_right hab,
                Pi.single_eq_of_ne (fun h ↦ hab (congrArg (fun z ↦ z.1.1) h))]
          rw [hdh_sum, hhd_sum, hHab, hsingle_eq] at hgid
          change TwistEnd.val T (TwistEnd.dLin T (H a b)) j i =
            TwistEnd.val T (if a = b then fdSign t a • φM (B.idem (t.vert a)) else 0) j i -
            TwistEnd.val T (fdSign t a • ∑ c, φM (t.delta a c) * H c b) j i -
            TwistEnd.val T (fdSign t a • ∑ c, H a c * φM (t.delta c b)) j i
          rw [TwistEnd.val_dLin_homog T hHmem, TwistEnd.val_zsmul, TwistEnd.val_zsmul,
            TwistEnd.val_sum, TwistEnd.val_sum,
            show TwistEnd.val T (if a = b then fdSign t a • φM (B.idem (t.vert a)) else 0) j i =
              fdSign t a • (if a = b then TwistEnd.val T (φ.toAlgebraHom (B.idem (t.vert a))) j i else 0) by
              split_ifs
              · exact TwistEnd.val_zsmul _ _ _ _ _
              · rw [smul_zero]; rfl,
            hgid, smul_add, smul_add, smul_add, smul_add, smul_smul, dSign_sq, one_smul,
            smul_smul, smul_smul,
            show fdSign t a * TwistCol.sgn S ⟨(a, j), hj⟩ = TwistCol.sgn T j by
              change (t.deg a).negOnePow.val * ((t.deg a + T.deg j).negOnePow : ℤ) = (T.deg j).negOnePow.val
              rw [Int.negOnePow_add, Units.val_mul, ← mul_assoc, dSign_sq, one_mul],
            show fdSign t a * (t.deg b).negOnePow.val = -((t.deg b - t.deg a - 1).negOnePow : ℤ) by
              rw [fdSign, Int.negOnePow_sub, Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul,
                Units.val_mul, Units.val_neg, Units.val_one]; ring,
            neg_smul]
          abel
        · have hzH : ∀ c l, TwistEnd.val T (H c b) l i = 0 := fun _ _ ↦ by
            change (if _ : v _ = t.vert _ then if _ : v i = t.vert b then _ else 0 else 0) = 0
            split_ifs <;> rfl
          change TwistEnd.val T (TwistEnd.dLin T (H a b)) j i =
            TwistEnd.val T (if a = b then fdSign t a • φM (B.idem (t.vert a)) else 0) j i -
            TwistEnd.val T (fdSign t a • ∑ c, φM (t.delta a c) * H c b) j i -
            TwistEnd.val T (fdSign t a • ∑ c, H a c * φM (t.delta c b)) j i
          rw [TwistEnd.val_dLin_homog T hHmem, hzH, map_zero, smul_zero, add_zero,
            Finset.sum_eq_zero fun l _ ↦ by rw [hzH, mul_zero],
            Finset.sum_eq_zero fun l _ ↦ by
              by_cases hl : v l = t.vert b
              · rw [fdDiagVertexMap_delta_eq_zero T v φ hv (hl ▸ Ne.symm hi), mul_zero]
              · change (if _ : v j = t.vert a then if _ : v l = t.vert b then _ else 0 else 0) * _ = 0
                split_ifs <;> simp,
            smul_zero, sub_zero, TwistEnd.val_zsmul, TwistEnd.val_zsmul,
            TwistEnd.val_sum, TwistEnd.val_sum,
            show TwistEnd.val T (if a = b then fdSign t a • φM (B.idem (t.vert a)) else 0) j i = 0 by
              split_ifs with hab
              · subst hab; rw [TwistEnd.val_zsmul, show TwistEnd.val T (φM _) j i = _ from hv _ _ _,
                  ite_eq_right (fun ⟨h1, h2⟩ ↦ hi (h1 ▸ h2)), smul_zero]
              · rfl,
            Finset.sum_eq_zero fun c _ ↦ by
              change ∑ l, TwistEnd.val T (φM (t.delta a c)) j l * TwistEnd.val T (H c b) l i = 0
              exact Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_right _ (hzH c l),
            Finset.sum_eq_zero fun c _ ↦ by
              change ∑ l, TwistEnd.val T (H a c) j l * TwistEnd.val T (φM (t.delta c b)) l i = 0
              exact Finset.sum_eq_zero fun _ _ ↦
                mul_eq_zero_of_right _ (fdDiagVertexMap_entry_eq_zero T v φ hv
                  (t.delta_left c b) (t.delta_right c b) (Or.inr hi))]
          simp
      · have hzH : ∀ c l, TwistEnd.val T (H a c) j l = 0 := fun _ _ ↦ by
          change (if _ : v j = t.vert a then if _ : v _ = t.vert _ then _ else 0 else 0) = 0
          rw [dite_eq_right hj]
        change TwistEnd.val T (TwistEnd.dLin T (H a b)) j i =
          TwistEnd.val T (if a = b then fdSign t a • φM (B.idem (t.vert a)) else 0) j i -
          TwistEnd.val T (fdSign t a • ∑ c, φM (t.delta a c) * H c b) j i -
          TwistEnd.val T (fdSign t a • ∑ c, H a c * φM (t.delta c b)) j i
        rw [TwistEnd.val_dLin_homog T hHmem, hzH, map_zero, smul_zero, add_zero,
          Finset.sum_eq_zero fun l _ ↦ by
            by_cases hl : v l = t.vert a
            · rw [fdDiagVertexMap_delta_eq_zero T v φ hv (hl ▸ hj), zero_mul]
            · change _ * (if _ : v l = t.vert a then if _ : v i = t.vert b then _ else 0 else 0) = 0
              rw [dite_eq_right hl, mul_zero],
          Finset.sum_eq_zero fun l _ ↦ by rw [hzH, zero_mul],
          smul_zero, sub_zero, TwistEnd.val_zsmul, TwistEnd.val_zsmul,
          TwistEnd.val_sum, TwistEnd.val_sum,
          show TwistEnd.val T (if a = b then fdSign t a • φM (B.idem (t.vert a)) else 0) j i = 0 by
            split_ifs with hab
            · subst hab; rw [TwistEnd.val_zsmul, show TwistEnd.val T (φM _) j i = _ from hv _ _ _,
                ite_eq_right (fun ⟨_, h2⟩ ↦ hj h2), smul_zero]
            · rfl,
          Finset.sum_eq_zero fun c _ ↦ by
            change ∑ l, TwistEnd.val T (φM (t.delta a c)) j l * TwistEnd.val T (H c b) l i = 0
            exact Finset.sum_eq_zero fun _ _ ↦
              mul_eq_zero_of_left (fdDiagVertexMap_entry_eq_zero T v φ hv
                (t.delta_left a c) (t.delta_right a c) (Or.inl hj)) _,
          Finset.sum_eq_zero fun c _ ↦ by
            change ∑ l, TwistEnd.val T (H a c) j l * TwistEnd.val T (φM (t.delta c b)) l i = 0
            exact Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_left (hzH c l) _]
        simp
  choose H hmem hl hr hd using fun k ↦ hsingle (P k) (hacyc k)
  exact ⟨⟨H, hmem, hl, hr, hd⟩⟩

end DrinExtend

end IntegralARC.Kernel
