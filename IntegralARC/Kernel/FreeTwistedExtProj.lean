/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.FreeTwistedExt
public import IntegralARC.Kernel.CompactLocalization
public import IntegralARC.Kernel.AntiLocalization
public import IntegralARC.Kernel.HomologicalEpiComp
public import IntegralARC.Kernel.HomologicalEpiRestriction
public import IntegralARC.Kernel.ProjectiveRestriction
public import IntegralARC.Kernel.ConeMaps
public import IntegralARC.Kernel.BaseChangeAdj
public import IntegralARC.Kernel.RegradeEquivalence
public import IntegralARC.Kernel.FDDrinfeldCompact
public import StacksFrontier.Algebra.DifferentialGraded.Module.CanonicalDeltaFunctorStacksSign

/-! # Homotopical projectivity helpers for twisted free extensions `freeExtDGA`

Helper lemmas supporting `IntegralARC.Kernel.FreeTwistedExtCompact`:
1. Sign, ground-projectivity (`kProj_ground_of_homogeneous_basis`, `kProj_ground_of_fd`,
   `kProj_ground_of_kProj_fd`, `kProj_ground_opp`), idempotent-corner, and homotopy-lifting helpers.
2. Word-length / weight filtration showing `freeExtDGA BS F` is homotopically projective over `S`
   (`leftOrthogonal_restrictScalars_freeExt`) and over `groundDGA R` (`kProj_ground_freeExt`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.Line
open scoped BigOperators DirectSum TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

set_option backward.isDefEq.respectTransparency false

/-! ## Section 1: Sign, ground-projectivity, idempotent-corner, and homotopy-lifting helpers -/

section BasicHelpers

variable {R : Type} [CommRing R]

lemma fte_negOnePow_sq (a : ℤ) : (a.negOnePow : ℤ) * (a.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

lemma fte_negOnePow_add (a b : ℤ) :
    ((a + b).negOnePow : ℤ) = (a.negOnePow : ℤ) * (b.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Units.val_mul]

lemma fte_negOnePow_sub (a b : ℤ) :
    ((a - b).negOnePow : ℤ) = (a.negOnePow : ℤ) * (b.negOnePow : ℤ) := by
  rw [Int.negOnePow_sub, Units.val_mul]

lemma fte_negOnePow_succ (a : ℤ) : ((a + 1).negOnePow : ℤ) = -(a.negOnePow : ℤ) := by
  rw [Int.negOnePow_succ, Units.val_neg]

lemma fte_negOnePow_sub_one (a : ℤ) : ((a - 1).negOnePow : ℤ) = -(a.negOnePow : ℤ) := by
  rw [fte_negOnePow_sub, Int.negOnePow_one, Units.val_neg, Units.val_one, mul_neg_one]

lemma fte_negOnePow_neg (a : ℤ) : ((-a).negOnePow : ℤ) = (a.negOnePow : ℤ) :=
  congrArg Units.val (Int.negOnePow_neg a)

lemma fte_negOnePow_two_mul (a : ℤ) : ((2 * a).negOnePow : ℤ) = 1 := by
  rw [Int.negOnePow_two_mul, Units.val_one]

/-- Construct a `groundDGA R`-module right-action from an `R`-module. -/
@[instance_reducible]
def groundRMod (M : Type) [AddCommGroup M] [Module R M] : Module (groundDGA R).Aᵐᵒᵖ M :=
  Module.compHom M
    { toFun := fun r ↦ Algebra.lsmul R R M (show R from r.unop)
      map_one' := by ext m; exact one_smul R m
      map_mul' := fun a b ↦ by
        ext m
        have ha : (show R from (a * b).unop) = (show R from a.unop) * (show R from b.unop) :=
          mul_comm (show R from b.unop) (show R from a.unop)
        change (show R from (a * b).unop) • m = (show R from a.unop) • (show R from b.unop) • m
        rw [ha, mul_smul]
      map_zero' := by ext m; exact zero_smul R m
      map_add' := fun a b ↦ by
        ext m
        change ((show R from a.unop) + (show R from b.unop)) • m = _
        exact add_smul _ _ m }

/-- Construct a `DifferentialGradedModule (groundDGA R)` from a graded `R`-module with differential. -/
def mkGroundDGMod (M : Type) [AddCommGroup M] [Module R M]
    (gr : ℤ → Submodule R M) [DirectSum.Decomposition gr]
    (d : M →ₗ[R] M) (hd2 : d.comp d = 0)
    (hd_mem : ∀ n m, m ∈ gr n → d m ∈ gr (n + 1)) :
    DifferentialGradedModule.{0, 0, 0} (groundDGA R) :=
  letI rmod : Module (groundDGA R).Aᵐᵒᵖ M := groundRMod M
  haveI : IsScalarTower R (groundDGA R).Aᵐᵒᵖ M :=
    { smul_assoc := fun r a m ↦ by
        change (r * (show R from a.unop)) • m = r • ((show R from a.unop) • m)
        exact mul_smul r (show R from a.unop) m }
  { M := M
    rmodule := rmod
    grading := gr
    d := d
    d_comp_d := hd2
    d_mem := hd_mem
    smul_mem := fun n q m r hm hr ↦ by
      by_cases hq : q = 0
      · subst hq; rw [add_zero]; exact Submodule.smul_mem _ (show R from r) hm
      · have hr0 : r = 0 := ground_eq_zero hq hr
        subst hr0
        change (0 : R) • m ∈ gr (n + q)
        rw [zero_smul]; exact Submodule.zero_mem _
    leibniz := fun n q m r hm hr ↦ by
      change d ((show R from r) • m) = (show R from r) • d m +
        (n.negOnePow : ℤ) • ((0 : R) • m)
      rw [zero_smul, smul_zero, add_zero, map_smul] }

/-- A bounded-above homogeneous `R`-basis makes any `groundDGA R`-module homotopically projective
over an arbitrary commutative ring `R`. -/
private def bddAboveHomStage (N : DifferentialGradedModule.{0, 0, 0} (groundDGA R))
    {ι : Type} (b : ι → ℤ) (hi : ℤ) (c : ι → (groundDGA R).Aᵐᵒᵖ →ₗ[R] R)
    (g : ι → N.M) (db : ι → ι →₀ R) : ℕ → ι → N.M
  | 0 => fun _ ↦ 0
  | k + 1 => fun i ↦
      if b i = hi - k then
        bound N (hi - k) (g i - (db i).sum fun j r ↦ r • bddAboveHomStage N b hi c g db k j)
      else bddAboveHomStage N b hi c g db k i

theorem kProj_ground_of_homogeneous_basis
    (M : DifferentialGradedModule.{0, 0, 0} (groundDGA R))
    {ι : Type} (bas : Module.Basis ι R M.M) (deg : ι → ℤ)
    (hmem : ∀ i, bas i ∈ M.grading (deg i))
    {hi : ℤ} (hhi : ∀ i, deg i ≤ hi) :
    kProj (groundDGA R) M := by
  classical
  have hrepr_deg : ∀ {m : ℤ} {x : M.M}, x ∈ M.grading m →
      ∀ i, bas.repr x i ≠ 0 → deg i = m := by
    intro m x hx i hi0
    by_contra hne
    have hsum : ∑ j ∈ (bas.repr x).support, bas.repr x j • bas j = x := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using bas.linearCombination_repr x
    let proj : M.M →ₗ[R] M.M :=
      (M.grading (deg i)).subtype.comp
        ((DirectSum.component R ℤ (fun q ↦ M.grading q) (deg i)).comp
          (DirectSum.decomposeLinearEquiv M.grading).toLinearMap)
    have hpm : ∀ q (y : M.M), y ∈ M.grading q → proj y = if q = deg i then y else 0 := by
      intro q y hy
      change ((DirectSum.decompose M.grading y (deg i) : M.grading (deg i)) : M.M) = _
      split_ifs with hq
      · subst hq; exact DirectSum.decompose_of_mem_same M.grading hy
      · exact DirectSum.decompose_of_mem_ne M.grading hy hq
    have hz : proj x = 0 := by rw [hpm m x hx, if_neg (Ne.symm hne)]
    rw [← hsum, map_sum] at hz
    have hc := congrArg (fun z ↦ bas.repr z i) hz
    rw [map_zero, Finsupp.zero_apply, map_sum, GradedVertexBasis.finsupp_sum_apply] at hc
    have ht : ∀ j ∈ (bas.repr x).support,
        bas.repr (proj (bas.repr x j • bas j)) i = if j = i then bas.repr x i else 0 := by
      intro j _
      rw [map_smul, hpm (deg j) (bas j) (hmem j)]
      by_cases hji : j = i
      · subst hji; simp [bas.repr_self]
      · rw [if_neg hji]; split_ifs <;> simp [bas.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji)]
    rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', if_pos (Finsupp.mem_support_iff.mpr hi0)] at hc
    exact hi0 hc
  refine (General.leftOrthogonal_acyclic_iff _).2 fun N hN g ↦ ?_
  have hd_bound : ∀ (m : ℤ) {y : N.M}, y ∈ N.grading m → N.d y = 0 → N.d (bound N m y) = y := by
    intro m y hy hdy
    by_cases h0 : y = 0
    · subst h0; rw [bound_zero, map_zero]
    · unfold bound
      have hex := (FiniteDirectedDGA.acyclic_iff_exists_d_eq N).mp hN (m - 1) y
        (by rwa [sub_add_cancel]) hdy
      rw [dite_eq_left ⟨h0, hex⟩]
      exact hex.choose_spec.2
  let db : ι → ι →₀ R := fun i ↦ bas.repr (M.d (bas i))
  let st : ℕ → ι → N.M := fun k ↦
    bddAboveHomStage N deg hi (fun _ ↦ 0) (fun i ↦ g.toFun (bas i)) db k
  have hst_ge : ∀ {i : ι} {j : ℕ}, deg i = hi - j → ∀ k, j + 1 ≤ k → st k i = st (j + 1) i := by
    intro i j hj k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases hk.eq_or_lt with heq | hlt
      · rw [heq]
      · change (if deg i = hi - k then _ else st k i) = _
        rw [if_neg (by omega), ih (by omega)]
  let hv : ι → N.M := fun i ↦ st ((hi - deg i).toNat + 1) i
  have hst_eq : ∀ {i : ι} {k : ℕ}, hi - k < deg i → st k i = hv i := by
    intro i k hk
    have := hhi i
    exact hst_ge (j := (hi - deg i).toNat) (by omega) k (by omega)
  have hhv_mem : ∀ i, hv i ∈ N.grading (deg i - 1) := by
    intro i
    have := hhi i
    set j := (hi - deg i).toNat
    have hj : deg i = hi - j := by omega
    have hst1 : hv i = bound N (hi - j)
        (g.toFun (bas i) - (db i).sum fun l r ↦ r • st j l) := by
      change (if deg i = hi - j then _ else _) = _
      rw [if_pos hj]
    rw [hst1, hj]
    exact bound_mem N (hi - j) _
  let hL : M.M →ₗ[R] N.M := bas.constr R hv
  have hhv_d : ∀ (j : ℕ) (i : ι), deg i = hi - j →
      N.d (hv i) = g.toFun (bas i) - hL (M.d (bas i)) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro i hj
    have hd_mem : M.d (bas i) ∈ M.grading (deg i + 1) := M.d_mem _ _ (hmem i)
    have hdb_eq : (db i).sum (fun l r ↦ r • st j l) = hL (M.d (bas i)) := by
      have hhl : hL (M.d (bas i)) = ∑ l ∈ (db i).support, db i l • hv l := by
        conv_lhs => rw [show M.d (bas i) = ∑ l ∈ (db i).support, db i l • bas l by
          simpa [db, Finsupp.linearCombination_apply, Finsupp.sum] using
            (bas.linearCombination_repr (M.d (bas i))).symm]
        simp [hL, map_sum, map_smul]
      rw [Finsupp.sum, hhl]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hdl : deg l = deg i + 1 := hrepr_deg hd_mem l (Finsupp.mem_support_iff.mp hl)
      rw [hst_eq (by omega)]
    have hvi : hv i = bound N (hi - j) (g.toFun (bas i) - hL (M.d (bas i))) := by
      have hto : (hi - deg i).toNat = j := by omega
      dsimp only [hv]; rw [hto]
      change (if deg i = hi - j then _ else _) = _
      rw [if_pos hj, hdb_eq]
    have hdhL : ∀ l ∈ (db i).support, N.d (hv l) = g.toFun (bas l) - hL (M.d (bas l)) := by
      intro l hl
      have hdl : deg l = deg i + 1 := hrepr_deg hd_mem l (Finsupp.mem_support_iff.mp hl)
      have := hhi l
      exact ih (j - 1) (by omega) l (by omega)
    have hdd : N.d (hL (M.d (bas i))) = g.toFun (M.d (bas i)) := by
      have hsum : M.d (bas i) = ∑ l ∈ (db i).support, db i l • bas l := by
        simpa [db, Finsupp.linearCombination_apply, Finsupp.sum] using
          (bas.linearCombination_repr (M.d (bas i))).symm
      have h1 : N.d (hL (M.d (bas i))) = ∑ l ∈ (db i).support, db i l • N.d (hv l) := by
        conv_lhs => rw [hsum]
        simp [hL, map_sum, map_smul]
      have h2 : ∑ l ∈ (db i).support, db i l • (g.toFun (bas l) - hL (M.d (bas l))) =
          g.toFun (M.d (bas i)) - hL (M.d (M.d (bas i))) := by
        simp only [smul_sub, Finset.sum_sub_distrib]
        congr 1
        · conv_rhs => rw [hsum]
          simp [map_sum, map_smul]
        · conv_rhs => rw [hsum]
          simp [map_sum, map_smul]
      rw [h1, Finset.sum_congr rfl (fun l hl ↦ congrArg (db i l • ·) (hdhL l hl)), h2,
        show M.d (M.d (bas i)) = 0 from LinearMap.congr_fun M.d_comp_d (bas i),
        map_zero, sub_zero]
    have hcl : N.d (g.toFun (bas i) - hL (M.d (bas i))) = 0 := by
      rw [map_sub, hdd, show g.toFun (M.d (bas i)) = N.d (g.toFun (bas i)) from
        LinearMap.congr_fun g.map_d (bas i), sub_self]
    have hzm : g.toFun (bas i) - hL (M.d (bas i)) ∈ N.grading (hi - j) := by
      refine Submodule.sub_mem _ (hj ▸ g.map_grading _ _ (hmem i)) ?_
      rw [show M.d (bas i) = ∑ l ∈ (db i).support, db i l • bas l by
        simpa [db, Finsupp.linearCombination_apply, Finsupp.sum] using
          (bas.linearCombination_repr (M.d (bas i))).symm, map_sum]
      refine Submodule.sum_mem _ fun l hl ↦ ?_
      have hdl : deg l = deg i + 1 := hrepr_deg hd_mem l (Finsupp.mem_support_iff.mp hl)
      rw [map_smul, show hL (bas l) = hv l by simp [hL]]
      exact Submodule.smul_mem _ _ (N.mem_grading_congr (by omega) (hhv_mem l))
    rw [hvi, hd_bound (hi - j) hzm hcl]
  let h : M.M →ₗ[(groundDGA R).Aᵐᵒᵖ] N.M :=
    { toFun := hL
      map_add' := map_add hL
      map_smul' := fun a x ↦ by
        let r : R := a.unop
        have ha : a = op (algebraMap R (groundDGA R).A r) := rfl
        rw [ha, op_algebraMap_smul, map_smul, RingHom.id_apply, op_algebraMap_smul] }
  refine (General.isNullHomotopic_iff_homotopic_zero g).mp ⟨h, fun m x hx ↦ ?_, fun x ↦ ?_⟩
  · change hL x ∈ N.grading (m - 1)
    rw [show x = ∑ i ∈ (bas.repr x).support, bas.repr x i • bas i by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (bas.linearCombination_repr x).symm,
      map_sum]
    refine Submodule.sum_mem _ fun i hi0 ↦ ?_
    have hdi := hrepr_deg hx i (Finsupp.mem_support_iff.mp hi0)
    rw [map_smul, show hL (bas i) = hv i by simp [hL]]
    exact Submodule.smul_mem _ _ (hdi ▸ hhv_mem i)
  · change g.toFun x = N.d (hL x) + hL (M.d x)
    have hext : g.toFun = N.d.comp hL + hL.comp M.d := bas.ext fun i ↦ by
      have := hhi i
      have hd := hhv_d (hi - deg i).toNat i (by omega)
      change g.toFun (bas i) = N.d (hL (bas i)) + hL (M.d (bas i))
      rw [show hL (bas i) = hv i by simp [hL], hd, sub_add_cancel]
    exact LinearMap.congr_fun hext x

/-- Every `FiniteDirectedDGA R` is homotopically projective over `groundDGA R` (for any `CommRing R`). -/
theorem kProj_ground_of_fd (C : FiniteDirectedDGA R) :
    kProj (groundDGA R) (restrictScalars (baseHom C.toDGA) (regularModule C.toDGA)) :=
  kProj_ground_of_homogeneous_basis _ C.basis C.basisDeg C.basis_mem
    (hi := C.maxDeg) C.basisDeg_le_maxDeg

/-- If `S` is homotopically projective over `C : FiniteDirectedDGA R`, then `S` is homotopically
projective over `groundDGA R`. -/
theorem kProj_ground_of_kProj_fd {C : FiniteDirectedDGA R} {S : DifferentialGradedAlgebra.{0, 0} R}
    (φ : C.toDGA.Hom S) (hS : kProj C.toDGA (restrictScalars φ (regularModule S))) :
    kProj (groundDGA R) (restrictScalars (baseHom S) (regularModule S)) := by
  have heq : φ.comp (baseHom C.toDGA) = baseHom S := dgaHom_ext fun r ↦ by
    change φ.toAlgebraHom (algebraMap R C.toDGA.A r) = algebraMap R S.A r
    exact AlgHom.commutes _ r
  let e : restrictScalars (baseHom C.toDGA) (restrictScalars φ (regularModule S)) ≅
      restrictScalars (baseHom S) (regularModule S) :=
    { hom :=
        { toFun := LinearMap.id
          map_smul := fun x r ↦ by
            let xS : S.A := x
            change xS * φ.toAlgebraHom (algebraMap R C.toDGA.A (show R from r)) =
              xS * algebraMap R S.A (show R from r)
            rw [AlgHom.commutes]
          map_grading := fun _ _ hx ↦ hx
          map_d := rfl }
      inv :=
        { toFun := LinearMap.id
          map_smul := fun x r ↦ by
            let xS : S.A := x
            change xS * algebraMap R S.A (show R from r) =
              xS * φ.toAlgebraHom (algebraMap R C.toDGA.A (show R from r))
            rw [AlgHom.commutes]
          map_grading := fun _ _ hx ↦ hx
          map_d := rfl } }
  exact (acyclic' (groundDGA R)).leftOrthogonal.prop_of_iso ((toHomotopyCategory _).mapIso e)
    (kProj_restrict (baseHom C.toDGA) (kProj_ground_of_fd C) hS)

/-- Homotopical projectivity over `groundDGA R` is preserved by `oppAlgebra`. -/
theorem kProj_ground_opp {S : DifferentialGradedAlgebra.{0, 0} R}
    (hS : kProj (groundDGA R) (restrictScalars (baseHom S) (regularModule S))) :
    kProj (groundDGA R) (restrictScalars (baseHom (oppAlgebra S)) (regularModule (oppAlgebra S))) := by
  let e : restrictScalars (baseHom S) (regularModule S) ≅
      restrictScalars (baseHom (oppAlgebra S)) (regularModule (oppAlgebra S)) :=
    { hom :=
        { toFun := (rev S).toLinearMap
          map_smul := fun x r ↦ by
            let xS : S.A := x
            let rR : R := r
            change rev S (xS * algebraMap R S.A rR) =
              rev S xS * algebraMap R (oppAlgebra S).A rR
            rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul,
              Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
          map_grading := fun m x hx ↦ (rev_mem S m x).mpr hx
          map_d := LinearMap.ext fun x ↦ rev_d S x }
      inv :=
        { toFun := (rev S).symm.toLinearMap
          map_smul := fun x r ↦ by
            let xO : (oppAlgebra S).A := x
            let rR : R := r
            change (rev S).symm (xO * algebraMap R (oppAlgebra S).A rR) =
              (rev S).symm xO * algebraMap R S.A rR
            rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul,
              Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
          map_grading := fun m x hx ↦ by
            have := (rev_mem S m ((rev S).symm x)).mp (by
              rwa [LinearEquiv.apply_symm_apply])
            exact this
          map_d := LinearMap.ext fun x ↦ by
            apply (rev S).injective
            change rev S ((rev S).symm ((oppAlgebra S).d x)) = rev S (S.d ((rev S).symm x))
            rw [LinearEquiv.apply_symm_apply, rev_d, LinearEquiv.apply_symm_apply] }
      hom_inv_id := Hom.ext (LinearMap.ext fun x ↦ (rev S).symm_apply_apply x)
      inv_hom_id := Hom.ext (LinearMap.ext fun x ↦ (rev S).apply_symm_apply x) }
  exact (acyclic' (groundDGA R)).leftOrthogonal.prop_of_iso ((toHomotopyCategory _).mapIso e) hS

/-- Retracts preserve `kProj`. -/
theorem kProj_of_retract {A : DifferentialGradedAlgebra.{0, 0} R}
    {P Q : DifferentialGradedModule.{0, 0, 0} A}
    (i : P ⟶ Q) (r : Q ⟶ P) (hir : i ≫ r = 𝟙 P) (hQ : kProj A Q) : kProj A P := by
  intro Y f hY
  have hrf : (toHomotopyCategory A).map r ≫ f = 0 := hQ _ hY
  calc f = 𝟙 _ ≫ f := (Category.id_comp f).symm
    _ = (toHomotopyCategory A).map (i ≫ r) ≫ f := by
      rw [hir, CategoryTheory.Functor.map_id]
    _ = (toHomotopyCategory A).map i ≫ (toHomotopyCategory A).map r ≫ f := by
      rw [Functor.map_comp, Category.assoc]
    _ = 0 := by rw [hrf, Limits.comp_zero]

/-- Shifts preserve `kProj`. -/
theorem kProj_shift {A : DifferentialGradedAlgebra.{0, 0} R}
    {P : DifferentialGradedModule.{0, 0, 0} A} (hP : kProj A P) (k : ℤ) :
    kProj A (P.shift k) := by
  intro Y f hY
  let e : (toHomotopyCategory A).obj (P.shift k) ≅ ((toHomotopyCategory A).obj P)⟦k⟧ :=
    eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ P k).symm
  apply (cancel_epi e.inv).mp
  rw [Limits.comp_zero]
  let g := (CategoryTheory.shiftFunctor (HomotopyCategory A) (-k)).map (e.inv ≫ f)
  let e0 : (((toHomotopyCategory A).obj P)⟦k⟧)⟦-k⟧ ≅ (toHomotopyCategory A).obj P :=
    (shiftFunctorCompIsoId (HomotopyCategory A) k (-k) (add_neg_cancel k)).app _
  have hg : e0.inv ≫ g = 0 := hP _ ((acyclic' A).le_shift (-k) Y hY)
  have hg0 : g = 0 := (cancel_epi e0.inv).mp (by rwa [Limits.comp_zero])
  exact (CategoryTheory.shiftFunctor (HomotopyCategory A) (-k)).map_injective
    (by rwa [Functor.map_zero])

/-- Finite direct products (biproducts) of `kProj` modules are `kProj`. -/
theorem kProj_pi {A : DifferentialGradedAlgebra.{0, 0} R} {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : κ → DifferentialGradedModule.{0, 0, 0} A) (hP : ∀ i, kProj A (P i))
    {Q : DifferentialGradedModule.{0, 0, 0} A}
    (incl : ∀ i, P i ⟶ Q) (proj : ∀ i, Q ⟶ P i)
    (htot : ∀ x : Q.M, ∑ i, (incl i).toFun ((proj i).toFun x) = x) :
    kProj A Q := by
  intro Y f hY
  have h1 : ∀ i, (toHomotopyCategory A).map (incl i) ≫ f = 0 := fun i ↦ hP i _ hY
  have hid : ∑ i, (toHomotopyCategory A).map (proj i) ≫ (toHomotopyCategory A).map (incl i) =
      𝟙 ((toHomotopyCategory A).obj Q) := by
    simp_rw [← Functor.map_comp, ← Functor.map_sum, ← CategoryTheory.Functor.map_id]
    congr 1; apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
    have hsum : ∀ s : Finset κ, (∑ i ∈ s, proj i ≫ incl i).toFun x =
        ∑ i ∈ s, (incl i).toFun ((proj i).toFun x) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact (congrArg₂ (· + ·) rfl ih)
    exact (hsum Finset.univ).trans (htot x)
  calc f = 𝟙 _ ≫ f := (Category.id_comp f).symm
    _ = ∑ i, (toHomotopyCategory A).map (proj i) ≫ (toHomotopyCategory A).map (incl i) ≫ f := by
      rw [← hid, Preadditive.sum_comp]; simp only [Category.assoc]
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [h1 i, Limits.comp_zero]

/-- Internal grading on the fixed-point submodule of a degree-0 linear endomorphism. -/
lemma isInternal_fixed_comap {M : Type} [AddCommGroup M] [Module R M]
    (gr : ℤ → Submodule R M) [DirectSum.Decomposition gr]
    (sub : Submodule R M) (p : M →ₗ[R] M)
    (hmem_sub : ∀ x, x ∈ sub ↔ p x = x)
    (hp_mem : ∀ n x, x ∈ gr n → p x ∈ gr n) :
    DirectSum.IsInternal (fun n ↦ (gr n).comap sub.subtype) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s z hz hsum m hm
    apply Subtype.ext
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      (DirectSum.Decomposition.isInternal gr).submodule_iSupIndep s
      (fun i ↦ (z i : M)) hz (by simpa using congrArg Subtype.val hsum) m hm
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hpx : p x = x := (hmem_sub x).mp hx
    let s := (DFinsupp.support (DirectSum.decompose gr x))
    have hsum_x : ∑ m ∈ s, (DirectSum.decompose gr x m : M) = x :=
      DirectSum.sum_support_decompose gr x
    have hmem : ∀ m ∈ s, p (DirectSum.decompose gr x m : M) = (DirectSum.decompose gr x m : M) := by
      intro m hm
      have h0 : ∑ q ∈ s, (p (DirectSum.decompose gr x q : M) -
          (DirectSum.decompose gr x q : M)) = 0 := by
        rw [Finset.sum_sub_distrib, ← map_sum, hsum_x, hpx, sub_self]
      exact sub_eq_zero.mp ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
        (DirectSum.Decomposition.isInternal gr).submodule_iSupIndep s _ (fun q _ ↦
          Submodule.sub_mem _ (hp_mem q _ (SetLike.coe_mem _)) (SetLike.coe_mem _)) h0 m hm)
    have hsub : (⟨x, hx⟩ : sub) = ∑ m ∈ s.attach,
        (⟨(DirectSum.decompose gr x m.1 : M), (hmem_sub _).mpr (hmem m.1 m.2)⟩ : sub) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum,
        Finset.sum_attach (f := fun m ↦ (DirectSum.decompose gr x m : M))]
      exact hsum_x.symm
    rw [hsub]
    exact Submodule.sum_mem _ fun m _ ↦ Submodule.mem_iSup_of_mem m.1 (SetLike.coe_mem _)

/-- Underlying submodule `{ m ∈ M | m · e = m }`. -/
def idemCornerSub {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (e : A.A) : Submodule R M.M where
  carrier := { m | op e • m = m }
  add_mem' hx hy := by change op e • _ = _; rw [smul_add, hx, hy]
  zero_mem' := smul_zero _
  smul_mem' r _ hx := by change op e • _ = _; rw [smul_comm, hx]

lemma d_op_idem_smul {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) {e : A.A}
    (he_mem : e ∈ A.grading 0) (he_d : A.d e = 0) (x : M.M) :
    M.d (op e • x) = op e • M.d x := by
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp
  | add u v hu hv =>
    have h1 : op e • (u + v) = op e • u + op e • v := smul_add _ u v
    rw [h1, map_add, map_add, smul_add, hu, hv]
  | @homogeneous q u =>
    rw [M.leibniz q 0 u.1 e u.2 he_mem, he_d, MulOpposite.op_zero, zero_smul, smul_zero, add_zero]

/-- For a right DG `A`-module `M` and closed degree-0 idempotent `e`, the corner `M e` as a
`groundDGA R`-module. -/
def idemCorner {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (e : A.A)
    (he_mem : e ∈ A.grading 0) (he_d : A.d e = 0) :
    DifferentialGradedModule.{0, 0, 0} (groundDGA R) :=
  let p : M.M →ₗ[R] M.M :=
    { toFun := fun x ↦ op e • x, map_add' := smul_add _, map_smul' := fun r x ↦ smul_comm _ r x }
  letI : DirectSum.Decomposition (fun n ↦ (M.grading n).comap (idemCornerSub M e).subtype) :=
    (isInternal_fixed_comap M.grading (idemCornerSub M e) p (fun _ ↦ Iff.rfl) fun n x hx ↦ by
      change op e • x ∈ M.grading n
      simpa using M.smul_mem n 0 x e hx he_mem).chooseDecomposition
  let d : idemCornerSub M e →ₗ[R] idemCornerSub M e :=
    { toFun := fun x ↦ ⟨M.d x.1, by
        change op e • M.d x.1 = M.d x.1
        rw [← d_op_idem_smul M he_mem he_d, x.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add M.d _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul M.d r _) }
  mkGroundDGMod (idemCornerSub M e) (fun n ↦ (M.grading n).comap (idemCornerSub M e).subtype) d
    (LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun M.d_comp_d x.1))
    (fun n x hx ↦ M.d_mem n x.1 hx)

/-- `idemCorner M e` is a retract of `restrictScalars (baseHom A) M`, hence `kProj (groundDGA R)`. -/
theorem kProj_idemCorner {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (e : A.A)
    (he_mem : e ∈ A.grading 0) (he_d : A.d e = 0) (he_idem : e * e = e)
    (hM : kProj (groundDGA R) (restrictScalars (baseHom A) M)) :
    kProj (groundDGA R) (idemCorner M e he_mem he_d) := by
  let i : idemCorner M e he_mem he_d ⟶ restrictScalars (baseHom A) M :=
    { toFun := { toFun := fun (x : idemCornerSub M e) ↦ x.1
                 map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_smul := fun (x : idemCornerSub M e) r ↦ by
        change (show R from r) • x.1 = op (algebraMap R A.A (show R from r)) • x.1
        rw [op_algebraMap_smul]
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }
  let r : restrictScalars (baseHom A) M ⟶ idemCorner M e he_mem he_d :=
    { toFun :=
        { toFun := fun (x : M.M) ↦ (⟨op e • x, by
            change op e • op e • x = _; rw [← mul_smul, ← op_mul, he_idem]⟩ : idemCornerSub M e)
          map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
          map_smul' := fun c _ ↦ Subtype.ext (smul_comm _ c _) }
      map_smul := fun (x : M.M) c ↦ Subtype.ext (by
        change op e • (op (algebraMap R A.A (show R from c)) • x) = (show R from c) • (op e • x)
        rw [op_algebraMap_smul, smul_comm])
      map_grading := fun n (x : M.M) hx ↦ by
        change op e • x ∈ M.grading n
        simpa using M.smul_mem n 0 x e hx he_mem
      map_d := LinearMap.ext fun (x : M.M) ↦ Subtype.ext (d_op_idem_smul M he_mem he_d x).symm }
  exact kProj_of_retract i r
    (DifferentialGradedModule.Hom.ext (LinearMap.ext fun (x : idemCornerSub M e) ↦ Subtype.ext x.2))
    hM

/-- Underlying submodule `{ a ∈ A | e * a = a }`. -/
def idemRightProjSub (A : DifferentialGradedAlgebra.{0, 0} R) (e : A.A) : Submodule R A.A where
  carrier := { a | e * a = a }
  add_mem' hx hy := by change e * _ = _; rw [mul_add, hx, hy]
  zero_mem' := mul_zero _
  smul_mem' r _ hx := by change e * _ = _; rw [mul_smul_comm, hx]

/-- For a DG algebra `A` and closed degree-0 idempotent `e`, the summand `e A` as a right DG
`A`-module. -/
def idemRightProj (A : DifferentialGradedAlgebra.{0, 0} R) (e : A.A)
    (he_mem : e ∈ A.grading 0) (he_d : A.d e = 0) :
    DifferentialGradedModule.{0, 0, 0} A :=
  letI : DirectSum.Decomposition (fun n ↦ (A.grading n).comap (idemRightProjSub A e).subtype) :=
    (isInternal_fixed_comap A.grading (idemRightProjSub A e) (LinearMap.mulLeft R e)
      (fun _ ↦ Iff.rfl) fun n x hx ↦ by
        simpa using SetLike.mul_mem_graded he_mem hx).chooseDecomposition
  let rmod : Module A.Aᵐᵒᵖ (idemRightProjSub A e) :=
    { smul := fun a x ↦ ⟨x.1 * a.unop, by change e * _ = _; rw [← mul_assoc, x.2]⟩
      one_smul := fun x ↦ Subtype.ext (mul_one _)
      mul_smul := fun a b x ↦ Subtype.ext (by
        change x.1 * (a * b).unop = x.1 * b.unop * a.unop; rw [unop_mul, mul_assoc])
      smul_zero := fun a ↦ Subtype.ext (zero_mul _)
      smul_add := fun a x y ↦ Subtype.ext (add_mul _ _ _)
      add_smul := fun a b x ↦ Subtype.ext (by
        change x.1 * MulOpposite.unop (a + b) = x.1 * a.unop + x.1 * b.unop
        rw [MulOpposite.unop_add, mul_add])
      zero_smul := fun x ↦ Subtype.ext (by
        change x.1 * MulOpposite.unop (0 : A.Aᵐᵒᵖ) = 0
        rw [MulOpposite.unop_zero, mul_zero]) }
  haveI : IsScalarTower R A.Aᵐᵒᵖ (idemRightProjSub A e) := ⟨fun r a x ↦ Subtype.ext (by
    change x.1 * (r • a).unop = r • (x.1 * a.unop); rw [unop_smul, mul_smul_comm])⟩
  have hd_sub : ∀ x : A.A, e * x = x → e * A.d x = A.d x := fun x hx ↦ by
    have h : A.d (e * x) = A.d e * x + ((0 : ℤ).negOnePow : ℤ) • (e * A.d x) :=
      DGA.leibniz_left A he_mem x
    rw [he_d, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul, hx] at h
    exact h.symm
  { M := idemRightProjSub A e
    rmodule := rmod
    grading := fun n ↦ (A.grading n).comap (idemRightProjSub A e).subtype
    smul_mem := fun n m x a hx ha ↦ SetLike.mul_mem_graded hx ha
    d :=
      { toFun := fun x ↦ ⟨A.d x.1, hd_sub x.1 x.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add A.d _ _)
        map_smul' := fun r _ ↦ Subtype.ext (map_smul A.d r _) }
    d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun A.d_comp_d x.1)
    d_mem := fun n x hx ↦ A.d_mem n x.1 hx
    leibniz := fun n m x a hx ha ↦ Subtype.ext (A.leibniz n m x.1 a hx ha) }

theorem kProj_idemRightProj (A : DifferentialGradedAlgebra.{0, 0} R) (e : A.A)
    (he_mem : e ∈ A.grading 0) (he_d : A.d e = 0) (he_idem : e * e = e) :
    kProj A (idemRightProj A e he_mem he_d) := by
  let i : idemRightProj A e he_mem he_d ⟶ regularModule A :=
    { toFun := { toFun := fun x ↦ x.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }
  let r : regularModule A ⟶ idemRightProj A e he_mem he_d :=
    { toFun :=
        { toFun := fun x ↦ ⟨e * x, by change e * _ = _; rw [← mul_assoc, he_idem]⟩
          map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
          map_smul' := fun c _ ↦ Subtype.ext (mul_smul_comm c _ _) }
      map_smul := fun _ _ ↦ Subtype.ext (mul_assoc _ _ _).symm
      map_grading := fun n x hx ↦ by
        change e * x ∈ A.grading n
        simpa using SetLike.mul_mem_graded he_mem hx
      map_d := LinearMap.ext fun x ↦ Subtype.ext (by
        have h := DGA.leibniz_left A he_mem x
        rw [he_d, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
        exact h.symm) }
  exact kProj_of_retract i r
    (DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext x.2))
    (leftOrthogonal_acyclic_toHomotopyCategory_regularModule A)

/-- A degree-0 map `g : L ⟶ M` forming a graded-`R`-split exact sequence with `f : K ⟶ L`
induces a quasi-isomorphism `coneModule f ⟶ M`. -/
def coneToQuotHom {A : DifferentialGradedAlgebra.{0, 0} R}
    {K L M : DifferentialGradedModule.{0, 0, 0} A} (f : K ⟶ L) (g : L ⟶ M)
    (hgf : ∀ k, g.toFun (f.toFun k) = 0) : coneModule f ⟶ M where
  toFun := g.toFun.comp (LinearMap.fst R L.M K.M)
  map_smul x a := g.map_smul x.1 a
  map_grading n x hx := g.map_grading n x.1 ((coneGrading_mem n x).mp hx).1
  map_d := LinearMap.ext fun x ↦ by
    change g.toFun (L.d x.1 + f.toFun x.2) = M.d (g.toFun x.1)
    rw [map_add, hgf, add_zero]
    exact LinearMap.congr_fun g.map_d x.1

theorem isIso_Q_coneToQuotHom {A : DifferentialGradedAlgebra.{0, 0} R}
    {K L M : DifferentialGradedModule.{0, 0, 0} A} (f : K ⟶ L) (g : L ⟶ M)
    (hgf : ∀ k, g.toFun (f.toFun k) = 0)
    (s : M.M →ₗ[R] L.M) (h : L.M →ₗ[R] K.M)
    (hs_mem : ∀ n m, m ∈ M.grading n → s m ∈ L.grading n)
    (hh_mem : ∀ n l, l ∈ L.grading n → h l ∈ K.grading n)
    (hgs : ∀ m, g.toFun (s m) = m)
    (hhf : ∀ k, h (f.toFun k) = k)
    (htot : ∀ l, f.toFun (h l) + s (g.toFun l) = l) :
    IsIso ((quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map (coneToQuotHom f g hgf))) := by
  have hf_inj : Function.Injective f.toFun := fun k₁ k₂ hk ↦ by
    rw [← hhf k₁, ← hhf k₂, hk]
  have hfd : ∀ k, f.toFun (K.d k) = L.d (f.toFun k) := fun k ↦ LinearMap.congr_fun f.map_d k
  have hgd : ∀ l, g.toFun (L.d l) = M.d (g.toFun l) := fun l ↦ LinearMap.congr_fun g.map_d l
  rw [isIso_Q_map_iff_isZero_cone, isZero_dQ_iff, FiniteDirectedDGA.acyclic_iff_exists_d_eq]
  intro n ⟨m, ⟨l, k⟩⟩ hmem hd
  let lk : (coneModule f).M := (l, k)
  let mlk : (coneModule (coneToQuotHom f g hgf)).M := (m, lk)
  have hm_mem : m ∈ M.grading (n + 1) := ((coneGrading_mem (n + 1) mlk).mp hmem).1
  have hlk_mem := (coneGrading_mem (n + 1 + 1) lk).mp
    ((coneGrading_mem (n + 1) mlk).mp hmem).2
  have hl_mem : l ∈ L.grading (n + 1 + 1) := hlk_mem.1
  have hd_m : M.d m + g.toFun l = 0 := congrArg Prod.fst hd
  have hd_l : L.d l + f.toFun k = 0 := neg_eq_zero.mp (congrArg (Prod.fst ∘ Prod.snd) hd)
  let l' : L.M := l + L.d (s m)
  have hgl' : g.toFun l' = 0 := by
    simp only [l', map_add, hgd, hgs]; rwa [add_comm]
  let k' : K.M := -h l'
  have hfk' : f.toFun k' = -l' := by
    have := htot l'; rw [hgl', map_zero, add_zero] at this
    simp [k', this]
  have hdk' : K.d k' = k := hf_inj (by
    rw [hfd, hfk', map_neg, map_add (L.d), show L.d (L.d (s m)) = 0 from
      LinearMap.congr_fun L.d_comp_d (s m), add_zero]
    exact eq_neg_of_add_eq_zero_right hd_l |>.symm)
  let lk0 : (coneModule f).M := (s m, k')
  let mlk0 : (coneModule (coneToQuotHom f g hgf)).M := (0, lk0)
  refine ⟨mlk0, ?_, ?_⟩
  · exact (coneGrading_mem n mlk0).mpr
      ⟨Submodule.zero_mem _, (coneGrading_mem (n + 1) lk0).mpr
        ⟨hs_mem _ _ hm_mem, Submodule.neg_mem _ (hh_mem _ _
          (Submodule.add_mem _ hl_mem (L.d_mem _ _ (hs_mem _ _ hm_mem))))⟩⟩
  · apply Prod.ext
    · change M.d 0 + g.toFun (s m) = m; rw [map_zero, zero_add, hgs]
    · apply Prod.ext
      · change -(L.d (s m) + f.toFun k') = l
        rw [hfk']; simp only [l']; abel
      · change -(-K.d k') = k; rw [neg_neg, hdk']

/-- A `B`-linear map `u` whose restriction to `groundDGA R` is an isomorphism in `D(R)` yields
an isomorphism in `D(B)`. -/
theorem isIso_Q_of_map_restrictScalars {A B : DifferentialGradedAlgebra.{0, 0} R} (ρ : A.Hom B)
    {X Y : DifferentialGradedModule.{0, 0, 0} B} (f : X ⟶ Y)
    (hf : IsIso ((quasiIsomorphisms' A).Q.map
      ((toHomotopyCategory A).map ((restrictScalarsFunctor ρ).map f)))) :
    IsIso ((quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map f)) := by
  rw [isIso_Q_map_iff_isZero_cone, isZero_dQ_iff] at hf ⊢
  exact hf

/-- Restriction of scalars preserves `IsIso` in the derived category. -/
theorem isIso_Q_restrictScalars {A B : DifferentialGradedAlgebra.{0, 0} R} (ρ : A.Hom B)
    {X Y : DifferentialGradedModule.{0, 0, 0} B} (f : X ⟶ Y)
    (hf : IsIso ((quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map f))) :
    IsIso ((quasiIsomorphisms' A).Q.map
      ((toHomotopyCategory A).map ((restrictScalarsFunctor ρ).map f))) := by
  rw [isIso_Q_map_iff_isZero_cone, isZero_dQ_iff] at hf ⊢
  exact hf

/-- A left adjoint whose right adjoint preserves small coproducts preserves `IsCompactObject`. -/
theorem isCompactObject_of_leftAdjoint {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [F.Additive] [G.Additive]
    (hG : ∀ (I : Type), PreservesColimitsOfShape (Discrete I) G)
    {X : C} [HasCoproducts.{0} C] (hX : IsCompactObject.{0} X) : IsCompactObject.{0} (F.obj X) := by
  classical
  refine ⟨fun {I} _ E _ ↦ ?_⟩
  haveI : PreservesColimitsOfShape (Discrete I) G := hG I
  let sc : (∐ fun i ↦ G.obj (E i)) ≅ G.obj (∐ E) := asIso (sigmaComparison G E)
  let eHom (i : I) : (F.obj X ⟶ E i) ≃+ (X ⟶ G.obj (E i)) :=
    { toEquiv := adj.homEquiv X (E i)
      map_add' := fun f g ↦ by simp [Adjunction.homEquiv_unit, Preadditive.comp_add] }
  let α : (⨁ i, (F.obj X ⟶ E i)) ≃ (⨁ i, (X ⟶ G.obj (E i))) :=
    { toFun := DirectSum.map fun i ↦ (eHom i).toAddMonoidHom
      invFun := DirectSum.map fun i ↦ (eHom i).symm.toAddMonoidHom
      left_inv := fun z ↦ by
        induction z using DirectSum.induction_on with
        | zero => simp
        | of i f => simp
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      right_inv := fun z ↦ by
        induction z using DirectSum.induction_on with
        | zero => simp
        | of i f => simp
        | add x y hx hy => rw [map_add, map_add, hx, hy] }
  let β : (F.obj X ⟶ ∐ E) ≃ (X ⟶ ∐ fun i ↦ G.obj (E i)) :=
    (adj.homEquiv X (∐ E)).trans sc.symm.homToEquiv
  let φF : (⨁ i, (F.obj X ⟶ E i)) → (F.obj X ⟶ ∐ E) :=
    DirectSum.toAddMonoid fun i ↦ Preadditive.rightComp (F.obj X) (Limits.Sigma.ι E i)
  let φG : (⨁ i, (X ⟶ G.obj (E i))) → (X ⟶ ∐ fun i ↦ G.obj (E i)) :=
    DirectSum.toAddMonoid fun i ↦ Preadditive.rightComp X (Limits.Sigma.ι (fun j ↦ G.obj (E j)) i)
  have hcomm : ∀ z, φG (α z) = β (φF z) := by
    intro z
    induction z using DirectSum.induction_on with
    | zero =>
      change DirectSum.toAddMonoid _ (DirectSum.map _ 0) =
        adj.homEquiv X (∐ E) (DirectSum.toAddMonoid _ 0) ≫ sc.inv
      rw [map_zero, map_zero, map_zero]; simp [Adjunction.homEquiv_unit]
    | add x y hx hy =>
      change DirectSum.toAddMonoid _ (DirectSum.map _ (x + y)) =
        β (DirectSum.toAddMonoid _ (x + y))
      rw [map_add, map_add, map_add]
      change φG (α x) + φG (α y) = _
      rw [hx, hy]
      simp only [β, Equiv.trans_apply, Iso.homToEquiv_apply, Adjunction.homEquiv_unit,
        Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]
      rfl
    | of i f =>
      simp only [α, φG, φF, Equiv.coe_fn_mk, DirectSum.map_of, DirectSum.toAddMonoid_of]
      change (adj.homEquiv X (E i) f) ≫ Limits.Sigma.ι (fun j ↦ G.obj (E j)) i =
        adj.homEquiv X (∐ E) (f ≫ Limits.Sigma.ι E i) ≫ inv (sigmaComparison G E)
      apply (cancel_mono (sigmaComparison G E)).mp
      rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
        ι_comp_sigmaComparison, Adjunction.homEquiv_naturality_right]
  have hφG : Function.Bijective φG := hX.bijective_toAddMonoid_rightComp_sigmaι (fun i ↦ G.obj (E i))
  refine ⟨fun a b hab ↦ α.injective (hφG.1 (by rw [hcomm, hcomm]; exact congrArg β hab)), fun b ↦ ?_⟩
  obtain ⟨a', ha'⟩ := hφG.2 (β b)
  obtain ⟨a, rfl⟩ := α.surjective a'
  exact ⟨a, β.injective (by rw [← hcomm, ha'])⟩

/-- Construct a `Hom` out of a shifted `extG` / check `kProj` of a finite weighted twisted
product: used for both `K_term_B`, `K_term_T`, and `B_dga` over `C`. -/
lemma fte_d_bound {A : DifferentialGradedAlgebra.{0, 0} R}
    (N : DifferentialGradedModule.{0, 0, 0} A) (hN : N.toCochainComplex.Acyclic)
    {m : ℤ} {y : N.M} (hy : y ∈ N.grading m) (hdy : N.d y = 0) : N.d (bound N m y) = y := by
  by_cases h0 : y = 0
  · subst h0; rw [bound_zero, map_zero]
  · unfold bound
    have hex := (FiniteDirectedDGA.acyclic_iff_exists_d_eq N).mp hN (m - 1) y
      (by rwa [sub_add_cancel]) hdy
    rw [dite_eq_left ⟨h0, hex⟩]
    exact hex.choose_spec.2

/-- A strict left-Leibniz-free Hom differential on `R`-linear maps `M → N` between DG `R`-modules:
`dRight M N θ (m) = (-1)^|m| (d_N (θ m) - θ (d_M m))`. It satisfies `dRight θ = η` iff
`d_N (θ m) = θ (d_M m) + (-1)^|m| η m` for all homogeneous `m`, independent of the degree of `θ`. -/
def dRight {A B : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (N : DifferentialGradedModule.{0, 0, 0} B)
    (θ : M.M →ₗ[R] N.M) : M.M →ₗ[R] N.M :=
  (N.d.comp θ - θ.comp M.d).comp (fdParity M)

lemma dRight_of_mem {A B : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (N : DifferentialGradedModule.{0, 0, 0} B)
    (θ : M.M →ₗ[R] N.M) {p : ℤ} {m : M.M} (hm : m ∈ M.grading p) :
    dRight M N θ m = (p.negOnePow : ℤ) • (N.d (θ m) - θ (M.d m)) := by
  simp only [dRight, LinearMap.comp_apply, LinearMap.sub_apply, fdParity_of_mem M hm,
    map_zsmul, smul_sub]

lemma dRight_eq_iff {A B : DifferentialGradedAlgebra.{0, 0} R}
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    {θ η : M.M →ₗ[R] N.M} :
    dRight M N θ = η ↔
      ∀ (p : ℤ) (m : M.M), m ∈ M.grading p → N.d (θ m) = θ (M.d m) + (p.negOnePow : ℤ) • η m := by
  constructor
  · intro h p m hm
    have h1 := congrArg (((p.negOnePow : ℤ)) • ·) ((dRight_of_mem M N θ hm).symm.trans
      (LinearMap.congr_fun h m))
    rw [smul_smul, fte_negOnePow_sq, one_smul] at h1
    exact eq_add_of_sub_eq' h1
  · intro h
    refine LinearMap.ext fun m ↦ ?_
    induction m using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | @homogeneous p x =>
      rw [dRight_of_mem M N θ x.2, h p x.1 x.2, add_sub_cancel_left, smul_smul,
        fte_negOnePow_sq, one_smul]

lemma dRight_add {A B : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (N : DifferentialGradedModule.{0, 0, 0} B)
    (θ₁ θ₂ : M.M →ₗ[R] N.M) : dRight M N (θ₁ + θ₂) = dRight M N θ₁ + dRight M N θ₂ := by
  ext m
  simp only [dRight, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, map_add]
  abel

lemma dRight_sub {A B : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (N : DifferentialGradedModule.{0, 0, 0} B)
    (θ₁ θ₂ : M.M →ₗ[R] N.M) : dRight M N (θ₁ - θ₂) = dRight M N θ₁ - dRight M N θ₂ := by
  ext m
  simp only [dRight, LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
  abel

lemma dRight_zero {A B : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (N : DifferentialGradedModule.{0, 0, 0} B) :
    dRight M N 0 = 0 := by
  ext m; simp [dRight]

lemma dRight_sum {A B : DifferentialGradedAlgebra.{0, 0} R} {κ : Type*}
    (M : DifferentialGradedModule.{0, 0, 0} A) (N : DifferentialGradedModule.{0, 0, 0} B)
    (s : Finset κ) (θ : κ → M.M →ₗ[R] N.M) :
    dRight M N (∑ i ∈ s, θ i) = ∑ i ∈ s, dRight M N (θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dRight_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dRight_add, ih]

lemma dRight_zsmul {A B : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (N : DifferentialGradedModule.{0, 0, 0} B)
    (c : ℤ) (θ : M.M →ₗ[R] N.M) : dRight M N (c • θ) = c • dRight M N θ := by
  ext m
  simp only [dRight, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_zsmul,
    smul_sub]

lemma dRight_mem {A B : DifferentialGradedAlgebra.{0, 0} R}
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    {θ : M.M →ₗ[R] N.M} {k : ℤ}
    (hθ : ∀ p m, m ∈ M.grading p → θ m ∈ N.grading (p + k))
    (p : ℤ) (m : M.M) (hm : m ∈ M.grading p) :
    dRight M N θ m ∈ N.grading (p + (k + 1)) := by
  rw [dRight_of_mem M N θ hm]
  refine Submodule.smul_of_tower_mem _ _ (Submodule.sub_mem _
    (N.mem_grading_congr (by omega) (N.d_mem _ _ (hθ p m hm)))
    (N.mem_grading_congr (by omega) (hθ (p + 1) _ (M.d_mem p m hm))))

lemma dRight_dRight {A B : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (N : DifferentialGradedModule.{0, 0, 0} B)
    (θ : M.M →ₗ[R] N.M) : dRight M N (dRight M N θ) = 0 := by
  rw [dRight_eq_iff]
  intro p m hm
  rw [LinearMap.zero_apply, smul_zero, add_zero, dRight_of_mem M N θ hm,
    dRight_of_mem M N θ (M.d_mem p m hm), map_zsmul, map_sub,
    show N.d (N.d (θ m)) = 0 from LinearMap.congr_fun N.d_comp_d (θ m),
    show M.d (M.d m) = 0 from LinearMap.congr_fun M.d_comp_d m, map_zero,
    zero_sub, sub_zero, smul_neg, fte_negOnePow_succ, neg_smul]

lemma dRight_comp_chain {A B C : DifferentialGradedAlgebra.{0, 0} R}
    {L : DifferentialGradedModule.{0, 0, 0} C} {M : DifferentialGradedModule.{0, 0, 0} A}
    {N : DifferentialGradedModule.{0, 0, 0} B}
    (θ : M.M →ₗ[R] N.M) (f : L.M →ₗ[R] M.M)
    (hf_mem : ∀ p l, l ∈ L.grading p → f l ∈ M.grading p)
    (hf_d : ∀ l, f (L.d l) = M.d (f l)) :
    dRight L N (θ.comp f) = (dRight M N θ).comp f := by
  rw [dRight_eq_iff]
  intro p l hl
  have h := dRight_eq_iff.mp (rfl : dRight M N θ = dRight M N θ) p (f l) (hf_mem p l hl)
  simpa only [LinearMap.comp_apply, ← hf_d] using h

lemma chain_comp_dRight {A B C : DifferentialGradedAlgebra.{0, 0} R}
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    {P : DifferentialGradedModule.{0, 0, 0} C}
    (f : N.M →ₗ[R] P.M) (hf_d : ∀ n, f (N.d n) = P.d (f n)) (θ : M.M →ₗ[R] N.M) :
    dRight M P (f.comp θ) = f.comp (dRight M N θ) := by
  rw [dRight_eq_iff]
  intro p m hm
  have h := congrArg f (dRight_eq_iff.mp (rfl : dRight M N θ = dRight M N θ) p m hm)
  simpa only [LinearMap.comp_apply, map_add, map_zsmul, hf_d] using h

lemma dRight_comp_homotopy {A B C : DifferentialGradedAlgebra.{0, 0} R}
    {L : DifferentialGradedModule.{0, 0, 0} C} {M : DifferentialGradedModule.{0, 0, 0} A}
    {N : DifferentialGradedModule.{0, 0, 0} B}
    (θ : M.M →ₗ[R] N.M) (hθ : dRight M N θ = 0)
    (H : L.M →ₗ[R] M.M) (hH_mem : ∀ p l, l ∈ L.grading p → H l ∈ M.grading (p - 1))
    {g : L.M →ₗ[R] M.M} (hg : ∀ l, M.d (H l) + H (L.d l) = g l) :
    dRight L N ((θ.comp H).comp (fdParity L)) = θ.comp g := by
  rw [dRight_eq_iff]
  intro p l hl
  have hθ_d := dRight_eq_iff.mp hθ (p - 1) (H l) (hH_mem p l hl)
  simp only [LinearMap.zero_apply, smul_zero, add_zero] at hθ_d
  change N.d (θ (H (fdParity L l))) =
    θ (H (fdParity L (L.d l))) + (p.negOnePow : ℤ) • θ (g l)
  rw [fdParity_of_mem L hl, fdParity_of_mem L (L.d_mem p l hl), map_zsmul, map_zsmul, map_zsmul,
    map_zsmul, map_zsmul, hθ_d, fte_negOnePow_succ, neg_smul, ← hg l, map_add, smul_add,
    neg_add_cancel_comm_assoc]

/-- Elementary cocycle lifting along an `R`-homotopy equivalence `u : Q ⟶ Y`: given a `dRight`-closed
map `c : Y → W` of degree `k + 1` and `y : Q → W` of degree `k` with `dRight y = c ∘ u`, there exist
`x : Y → W` (degree `k`) and `h : Q → W` (degree `k - 1`) with `dRight x = c` and
`dRight h = x ∘ u - y`. -/
theorem exists_lift_of_homotopyEquiv
    {A : DifferentialGradedAlgebra.{0, 0} R}
    {Q Y W : DifferentialGradedModule.{0, 0, 0} A}
    (u : Q ⟶ Y) (v : Y ⟶ Q)
    (hvu : Homotopic (u ≫ v) (𝟙 Q)) (huv : Homotopic (v ≫ u) (𝟙 Y))
    {k : ℤ} {c : Y.M →ₗ[R] W.M} {y : Q.M →ₗ[R] W.M}
    (hc_mem : ∀ p z, z ∈ Y.grading p → c z ∈ W.grading (p + (k + 1)))
    (hc_cl : dRight Y W c = 0)
    (hy_mem : ∀ p q, q ∈ Q.grading p → y q ∈ W.grading (p + k))
    (hy_d : dRight Q W y = c.comp u.toFun) :
    ∃ (x : Y.M →ₗ[R] W.M) (h : Q.M →ₗ[R] W.M),
      (∀ p z, z ∈ Y.grading p → x z ∈ W.grading (p + k)) ∧
      (∀ p q, q ∈ Q.grading p → h q ∈ W.grading (p + (k - 1))) ∧
      dRight Y W x = c ∧
      dRight Q W h = x.comp u.toFun - y := by
  obtain ⟨H₁⟩ := hvu
  obtain ⟨H₂⟩ := huv
  let H₁L : Q.M →ₗ[R] Q.M :=
    { toFun := fun q ↦ H₁.toLinearMap q
      map_add' := H₁.toLinearMap.map_add
      map_smul' := fun r q ↦ by
        have := H₁.toLinearMap.map_smul (op (algebraMap R A.A r)) q
        simpa [op_algebraMap_smul] using this }
  let H₂L : Y.M →ₗ[R] Y.M :=
    { toFun := fun z ↦ H₂.toLinearMap z
      map_add' := H₂.toLinearMap.map_add
      map_smul' := fun r z ↦ by
        have := H₂.toLinearMap.map_smul (op (algebraMap R A.A r)) z
        simpa [op_algebraMap_smul] using this }
  have hu_d : ∀ q, u.toFun (Q.d q) = Y.d (u.toFun q) := fun q ↦ LinearMap.congr_fun u.map_d q
  have hv_d : ∀ z, v.toFun (Y.d z) = Q.d (v.toFun z) := fun z ↦ LinearMap.congr_fun v.map_d z
  have hH₂_eq : ∀ z, Y.d (H₂L z) + H₂L (Y.d z) =
      (u.toFun.comp v.toFun - LinearMap.id (R := R) (M := Y.M)) z :=
    fun z ↦ (H₂.homotopy_eq z).symm
  have hH₁_eq : ∀ q, Q.d (H₁L q) + H₁L (Q.d q) =
      (v.toFun.comp u.toFun - LinearMap.id (R := R) (M := Q.M)) q :=
    fun q ↦ (H₁.homotopy_eq q).symm
  let x₀ : Y.M →ₗ[R] W.M := y.comp v.toFun - (c.comp H₂L).comp (fdParity Y)
  have hx₀_d : dRight Y W x₀ = c := by
    rw [dRight_sub, dRight_comp_chain y v.toFun v.map_grading hv_d, hy_d,
      dRight_comp_homotopy c hc_cl H₂L (fun p z hz ↦ by
        have := H₂.map_grading p z hz; rwa [sub_eq_add_neg]) hH₂_eq]
    ext z; simp [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
  let z : Q.M →ₗ[R] W.M := x₀.comp u.toFun - y
  have hz_d : dRight Q W z = 0 := by
    rw [dRight_sub, dRight_comp_chain x₀ u.toFun u.map_grading hu_d, hx₀_d, hy_d, sub_self]
  let w : Y.M →ₗ[R] W.M := z.comp v.toFun
  have hw_d : dRight Y W w = 0 := by
    rw [dRight_comp_chain z v.toFun v.map_grading hv_d, hz_d, LinearMap.zero_comp]
  let x : Y.M →ₗ[R] W.M := x₀ - w
  let h : Q.M →ₗ[R] W.M := -((z.comp H₁L).comp (fdParity Q))
  have hx₀_mem : ∀ p q, q ∈ Y.grading p → x₀ q ∈ W.grading (p + k) := fun p q hq ↦
    Submodule.sub_mem _ (hy_mem p _ (v.map_grading p q hq))
      (W.mem_grading_congr (by omega) (hc_mem (p - 1) _ (by
        have := H₂.map_grading p _ (fdParity_mem Y hq); rwa [sub_eq_add_neg])))
  have hz_mem : ∀ p q, q ∈ Q.grading p → z q ∈ W.grading (p + k) := fun p q hq ↦
    Submodule.sub_mem _ (hx₀_mem p _ (u.map_grading p q hq)) (hy_mem p q hq)
  refine ⟨x, h, fun p q hq ↦ Submodule.sub_mem _ (hx₀_mem p q hq)
      (hz_mem p _ (v.map_grading p q hq)),
    fun p q hq ↦ Submodule.neg_mem _ (W.mem_grading_congr (by omega)
      (hz_mem (p - 1) _ (by
        have := H₁.map_grading p _ (fdParity_mem Q hq); rwa [sub_eq_add_neg]))),
    by rw [dRight_sub, hx₀_d, hw_d, sub_zero], ?_⟩
  have hh_d : dRight Q W ((z.comp H₁L).comp (fdParity Q)) =
      z.comp (v.toFun.comp u.toFun - LinearMap.id (R := R) (M := Q.M)) :=
    dRight_comp_homotopy z hz_d H₁L (fun p q hq ↦ by
      have := H₁.map_grading p q hq; rwa [sub_eq_add_neg]) hH₁_eq
  rw [show h = (-1 : ℤ) • ((z.comp H₁L).comp (fdParity Q)) by simp [h], dRight_zsmul, hh_d]
  ext q
  rw [LinearMap.smul_apply, neg_one_zsmul]
  simp only [x, w, z, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub]
  abel

/-- Every quasi-isomorphism between `kProj (groundDGA R)` modules is a homotopy equivalence. -/
theorem exists_homotopyInverse_of_kProj {A : DifferentialGradedAlgebra.{0, 0} R}
    {P Q : DifferentialGradedModule.{0, 0, 0} A} (hP : kProj A P) (hQ : kProj A Q)
    (u : P ⟶ Q)
    (hu : IsIso ((quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map u))) :
    ∃ v : Q ⟶ P, Homotopic (u ≫ v) (𝟙 P) ∧ Homotopic (v ≫ u) (𝟙 Q) := by
  let Qu := (quasiIsomorphisms' A).Q
  let K := toHomotopyCategory A
  obtain ⟨vK, hvK⟩ := (bijective_q_map_of_leftOrthogonal hQ (K.obj P)).2 (inv (Qu.map (K.map u)))
  obtain ⟨v, rfl⟩ := K.map_surjective vK
  have huv_q : Qu.map (K.map (u ≫ v)) = Qu.map (K.map (𝟙 P)) := by
    rw [K.map_comp, Qu.map_comp, hvK, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  have hvu_q : Qu.map (K.map (v ≫ u)) = Qu.map (K.map (𝟙 Q)) := by
    rw [K.map_comp, Qu.map_comp, hvK, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  exact ⟨v,
    (Quotient.functor_map_eq_iff (homotopyRel A) _ _).1
      ((bijective_q_map_of_leftOrthogonal hP _).1 huv_q),
    (Quotient.functor_map_eq_iff (homotopyRel A) _ _).1
      ((bijective_q_map_of_leftOrthogonal hQ _).1 hvu_q)⟩

/-- Signed sandwich action of `Env.E A` on an `R`-linear map `θ : M → N` of degree `d`,
where `M` is a right DG `A`-module and `N` is a right DG `B`-module along `φ : A.Hom B`:
sends `pt A r s` (with `r ∈ A^a`) to `m ↦ (-1)^{a * d} • (op (φ s) • θ (op r • m))`. -/
def sandMap {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    (d : ℤ) (θ : M.M →ₗ[R] N.M) : (Env.E A).A →ₗ[R] (M.M →ₗ[R] N.M) :=
  Env.liftE A
    { toFun := fun r ↦
        { toFun := fun s ↦
            { toFun := fun m ↦ op (φ.toAlgebraHom s) • θ (op (Env.tw A d r) • m)
              map_add' := fun _ _ ↦ by simp [smul_add, map_add]
              map_smul' := fun c _ ↦ by simp [smul_comm _ c, map_smul] }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            simp [map_add, MulOpposite.op_add, add_smul]
          map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ by
            simp [map_smul, MulOpposite.op_smul, smul_assoc] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        simp [map_add, MulOpposite.op_add, add_smul, smul_add]
      map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        simp [map_smul, MulOpposite.op_smul, smul_assoc, smul_comm _ c] }

lemma sandMap_pt {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    (d : ℤ) (θ : M.M →ₗ[R] N.M) (r s : A.A) (m : M.M) :
    sandMap φ d θ (Env.pt A r s) m = op (φ.toAlgebraHom s) • θ (op (Env.tw A d r) • m) :=
  congrArg (fun (f : M.M →ₗ[R] N.M) ↦ f m) (Env.liftE_pt A _ r s)

lemma sandMap_pt_of_mem {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    (d : ℤ) (θ : M.M →ₗ[R] N.M) {a : ℤ} {r : A.A} (hr : r ∈ A.grading a) (s : A.A) (m : M.M) :
    sandMap φ d θ (Env.pt A r s) m =
      ((a * d).negOnePow : ℤ) • (op (φ.toAlgebraHom s) • θ (op r • m)) := by
  rw [sandMap_pt, Env.tw_of_mem A d hr, show op (((a * d).negOnePow : ℤ) • r) =
      ((a * d).negOnePow : ℤ) • op r from rfl, smul_assoc, map_zsmul,
    smul_comm (op (φ.toAlgebraHom s))]

lemma sandMap_mul {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    (d : ℤ) (θ : M.M →ₗ[R] N.M) {m₀ : ℤ} {u : (Env.E A).A} (hu : u ∈ (Env.E A).grading m₀)
    (v : (Env.E A).A) :
    sandMap φ d θ (u * v) = sandMap φ (d + m₀) (sandMap φ d θ u) v := by
  change u ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra A) A m₀ at hu
  refine Submodule.span_induction
    (p := fun z _ ↦ sandMap φ d θ (z * v) = sandMap φ (d + m₀) (sandMap φ d θ z) v)
    ?_ (by
      rw [zero_mul, map_zero]
      ext m; simp only [LinearMap.zero_apply]
      induction v using Env.induction_pt A with
      | h0 => simp
      | hadd v₁ v₂ h₁ h₂ =>
        rw [map_add, LinearMap.add_apply, ← h₁, ← h₂, add_zero]
      | hpt _ _ r s _ _ => simp [sandMap_pt])
    (fun z₁ z₂ _ _ h₁ h₂ ↦ by
      rw [add_mul, map_add, map_add]
      ext m
      have hadd : ∀ z : (Env.E A).A,
          sandMap φ (d + m₀) (sandMap φ d θ z₁ + sandMap φ d θ z₂) z m =
            sandMap φ (d + m₀) (sandMap φ d θ z₁) z m +
              sandMap φ (d + m₀) (sandMap φ d θ z₂) z m := fun z ↦ by
        induction z using Env.induction_pt A with
        | h0 => simp
        | hadd w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]; abel
        | hpt _ _ r s _ _ => simp [sandMap_pt, smul_add]
      rw [hadd, ← LinearMap.congr_fun h₁ m, ← LinearMap.congr_fun h₂ m]; rfl)
    (fun c z _ hz ↦ by
      rw [smul_mul_assoc, map_smul, map_smul]
      ext m
      have hsm : ∀ w : (Env.E A).A,
          sandMap φ (d + m₀) (c • sandMap φ d θ z) w m =
            c • sandMap φ (d + m₀) (sandMap φ d θ z) w m := fun w ↦ by
        induction w using Env.induction_pt A with
        | h0 => simp
        | hadd w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂, smul_add]
        | hpt _ _ r s _ _ => simp [sandMap_pt, smul_comm _ c]
      rw [hsm, ← LinearMap.congr_fun hz m]; rfl) hu
  rintro _ ⟨p₁, q₁, r₁', s₁, hr₁', hs₁, hpq, rfl⟩
  obtain ⟨r₁, rfl⟩ := (Env.lo A).surjective r₁'
  have hr₁ : r₁ ∈ A.grading p₁ := by
    have := ((opposite R A).mem_grading_iff p₁ (Env.lo A r₁)).mp hr₁'
    rwa [Env.equiv_lo] at this
  change sandMap φ d θ (Env.pt A r₁ s₁ * v) =
    sandMap φ (d + m₀) (sandMap φ d θ (Env.pt A r₁ s₁)) v
  induction v using Env.induction_pt A with
  | h0 => simp [mul_zero, map_zero]
  | hadd v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
  | hpt p₂ q₂ r₂ s₂ hr₂ hs₂ =>
    ext m
    rw [Env.pt_mul A hr₁ hs₁ hr₂ hs₂, Units.smul_def, map_zsmul, LinearMap.smul_apply,
      sandMap_pt_of_mem φ d θ (SetLike.mul_mem_graded hr₂ hr₁),
      sandMap_pt_of_mem φ (d + m₀) _ hr₂, sandMap_pt_of_mem φ d θ hr₁,
      map_mul, MulOpposite.op_mul, mul_smul, MulOpposite.op_mul, mul_smul,
      smul_comm (op (φ.toAlgebraHom s₂)) ((p₁ * d).negOnePow : ℤ)]
    rw [smul_smul ((q₁ * p₂ + p₁ * p₂).negOnePow : ℤ), smul_smul ((p₂ * (d + m₀)).negOnePow : ℤ)]
    congr 1
    rw [show ((q₁ * p₂ + p₁ * p₂).negOnePow : ℤ) * (((p₂ + p₁) * d).negOnePow : ℤ) =
        (((q₁ * p₂ + p₁ * p₂) + (p₂ + p₁) * d).negOnePow : ℤ) from (fte_negOnePow_add _ _).symm,
      show ((p₂ * (d + m₀)).negOnePow : ℤ) * ((p₁ * d).negOnePow : ℤ) =
        ((p₂ * (d + m₀) + p₁ * d).negOnePow : ℤ) from (fte_negOnePow_add _ _).symm]
    exact env_negOnePow_val_eq ⟨0, by rw [← hpq]; ring⟩

lemma sandMap_mem {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    {d m₀ : ℤ} {θ : M.M →ₗ[R] N.M}
    (hθ : ∀ p m, m ∈ M.grading p → θ m ∈ N.grading (p + d))
    {u : (Env.E A).A} (hu : u ∈ (Env.E A).grading m₀)
    (p : ℤ) (m : M.M) (hm : m ∈ M.grading p) :
    sandMap φ d θ u m ∈ N.grading (p + (d + m₀)) := by
  change u ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra A) A m₀ at hu
  refine Submodule.span_induction
    (p := fun z _ ↦ sandMap φ d θ z m ∈ N.grading (p + (d + m₀)))
    ?_ (by simp) (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun c z _ hz ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hz) hu
  rintro _ ⟨a, b, r', s, hr', hs, hab, rfl⟩
  obtain ⟨r, rfl⟩ := (Env.lo A).surjective r'
  have hr : r ∈ A.grading a := by
    have := ((opposite R A).mem_grading_iff a (Env.lo A r)).mp hr'
    rwa [Env.equiv_lo] at this
  change sandMap φ d θ (Env.pt A r s) m ∈ _
  rw [sandMap_pt_of_mem φ d θ hr s m]
  refine Submodule.smul_of_tower_mem _ _ ?_
  have h1 := N.smul_mem _ _ _ _ (hθ _ _ (M.smul_mem p a m r hm hr)) (φ.map_grading b s hs)
  exact N.mem_grading_congr (by omega) h1

lemma dRight_sandMap {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    {d : ℤ} {θ : M.M →ₗ[R] N.M}
    (hθ : ∀ p m, m ∈ M.grading p → θ m ∈ N.grading (p + d)) (u : (Env.E A).A) :
    dRight M N (sandMap φ d θ u) =
      sandMap φ (d + 1) (dRight M N θ) u + (d.negOnePow : ℤ) • sandMap φ d θ ((Env.E A).d u) := by
  induction u using Env.induction_pt A with
  | h0 => simp [dRight_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, dRight_add, smul_add, h₁, h₂]; abel
  | hpt a b r s hr hs =>
    rw [dRight_eq_iff]
    intro p m hm
    have hmr := M.smul_mem p a m r hm hr
    have hθd := dRight_eq_iff.mp (rfl : dRight M N θ = dRight M N θ) (p + a) _ hmr
    have hmd : M.d (op r • m) = op r • M.d m + (p.negOnePow : ℤ) • (op (A.d r) • m) :=
      M.leibniz p a m r hm hr
    rw [Env.pt_d A hr s]
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
      sandMap_pt_of_mem φ d θ hr s, sandMap_pt_of_mem φ (d + 1) (dRight M N θ) hr s,
      sandMap_pt_of_mem φ d θ (A.d_mem a r hr) s, sandMap_pt_of_mem φ d θ hr (A.d s),
      map_zsmul, N.leibniz (p + a + d) b _ _ (hθ _ _ hmr) (φ.map_grading b s hs),
      hθd, hmd, map_add, smul_add, smul_comm (op (φ.toAlgebraHom s)), φ.map_d]
    simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have s1 : ((a * d + (p + a)).negOnePow : ℤ) = ((p + a * (d + 1)).negOnePow : ℤ) :=
      env_negOnePow_val_eq ⟨0, by ring⟩
    have s2 : ((a * d + p).negOnePow : ℤ) = ((p + (d + (a + 1) * d)).negOnePow : ℤ) :=
      env_negOnePow_val_eq ⟨-d, by ring⟩
    have s3 : ((a * d + (p + a + d)).negOnePow : ℤ) = ((p + (d + (a + a * d))).negOnePow : ℤ) :=
      env_negOnePow_val_eq ⟨0, by ring⟩
    rw [s1, s2, s3]
    abel

end BasicHelpers

/-! ## Section 2: `freeExtDGA BS F` is homotopically projective over `S` -/

section FreeExtKProj

variable {R : Type} [CommRing R] {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β : Type}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {BS : GradedVertexBasis S n β} {F : FreeExtData S BS.idem ι}

/-- Positive weight `∑ (wt i_m + 1)` of a composable alternating word. -/
def ExtWord.weight (wt : ι → ℕ) : ∀ {u v : Fin n}, ExtWord BS F u v → ℕ
  | _, _, .base _ => 0
  | _, _, .cons _ i _ rest => wt i + 1 + rest.weight wt

abbrev ExtIdx.weight (wt : ι → ℕ) (w : ExtIdx BS F) : ℕ := w.2.2.weight wt

lemma support_weight_of_add {P : ℕ → Prop} {wt : ι → ℕ} {x y : ExtCarrier BS F}
    (hx : ∀ w ∈ x.support, P (w.weight wt)) (hy : ∀ w ∈ y.support, P (w.weight wt)) :
    ∀ w ∈ (x + y).support, P (w.weight wt) := by
  classical
  intro w hw
  exact (Finset.mem_union.mp (Finsupp.support_add hw)).elim (hx w) (hy w)

lemma support_weight_of_smul {P : ℕ → Prop} {wt : ι → ℕ} {x : ExtCarrier BS F} (r : R)
    (hx : ∀ w ∈ x.support, P (w.weight wt)) :
    ∀ w ∈ (r • x).support, P (w.weight wt) :=
  fun w hw ↦ hx w (Finsupp.support_smul hw)

lemma support_weight_of_zsmul {P : ℕ → Prop} {wt : ι → ℕ} {x : ExtCarrier BS F} (c : ℤ)
    (hx : ∀ w ∈ x.support, P (w.weight wt)) :
    ∀ w ∈ (c • x).support, P (w.weight wt) := by
  rw [← Int.cast_smul_eq_zsmul R]; exact support_weight_of_smul _ hx

lemma support_weight_of_sum {κ : Type*} {P : ℕ → Prop} {wt : ι → ℕ}
    (s : Finset κ) (f : κ → ExtCarrier BS F)
    (hf : ∀ i ∈ s, ∀ w ∈ (f i).support, P (w.weight wt)) :
    ∀ w ∈ (∑ i ∈ s, f i).support, P (w.weight wt) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact support_weight_of_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma support_ofWord_eq (w : ExtIdx BS F) :
    ∀ z ∈ (freeExtOfWord BS F w).support, z = w := by
  classical
  intro z hz
  rw [freeExtOfWord, Finsupp.mem_support_iff, Finsupp.single_apply] at hz
  split_ifs at hz with h
  · exact h.symm
  · exact absurd rfl hz

lemma support_freeExtOfS_weight (wt : ι → ℕ) (a : S.A) :
    ∀ w ∈ (freeExtOfS BS F a).support, w.weight wt = 0 := by
  rw [← BS.sum_repr_support a, map_sum]
  apply support_weight_of_sum (P := (· = 0))
  intro b _
  rw [map_smul, freeExtOfS_basis]
  apply support_weight_of_smul (P := (· = 0))
  intro z hz
  rw [support_ofWord_eq _ z hz]; rfl

lemma support_freeExtConsS_weight {wt : ι → ℕ} {P : ℕ → Prop} (i : ι) (a : S.A)
    {x : ExtCarrier BS F} (hx : ∀ w ∈ x.support, P (wt i + 1 + w.weight wt)) :
    ∀ w ∈ (freeExtConsS BS F i a x).support, P (w.weight wt) := by
  rw [← BS.sum_repr_support a, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine support_weight_of_sum _ _ fun b _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply]
  refine support_weight_of_smul _ ?_
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine support_weight_of_sum _ _ fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord],
    map_smul, freeExtConsS_basis_ofWord]
  refine support_weight_of_smul _ ?_
  rcases w with ⟨u, v, rest⟩
  dsimp only [freeExtConsSingle]
  split_ifs with hb hu
  · subst hu
    intro z hz
    rw [support_ofWord_eq _ z hz]
    exact hx _ hw
  · intro z hz; simp at hz
  · intro z hz; simp at hz

lemma support_freeExtMulLeftS_weight {wt : ι → ℕ} {P : ℕ → Prop} (a : S.A)
    {x : ExtCarrier BS F} (hx : ∀ w ∈ x.support, P (w.weight wt)) :
    ∀ w ∈ (freeExtMulLeftS BS F a x).support, P (w.weight wt) := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine support_weight_of_sum _ _ fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord], map_smul]
  refine support_weight_of_smul _ ?_
  rcases w with ⟨u, v, ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
  · rw [freeExtMulLeftS_base]
    intro z hz
    rw [support_freeExtOfS_weight wt _ z hz]
    exact hx _ hw
  · rw [freeExtMulLeftS_cons]
    refine support_freeExtConsS_weight i _ fun z hz ↦ ?_
    rw [support_ofWord_eq _ z hz]
    exact hx _ hw

lemma support_freeExtMulWordLeft_weight {wt : ι → ℕ} {u v : Fin n} (w : ExtWord BS F u v)
    {k : ℕ} {x : ExtCarrier BS F} (hx : ∀ z ∈ x.support, z.weight wt = k) :
    ∀ z ∈ (freeExtMulWordLeft BS F w x).support, z.weight wt = w.weight wt + k := by
  induction w with
  | base b =>
    intro z hz
    have h1 := support_freeExtMulLeftS_weight (P := (· = k)) (BS.basis b) hx z hz
    simpa [ExtWord.weight] using h1
  | cons b i _ rest ih =>
    intro z hz
    have h1 := support_freeExtConsS_weight (P := (· = wt i + 1 + (rest.weight wt + k)))
      i (BS.basis b) (fun z' hz' ↦ by rw [ih z' hz']) z hz
    change z.weight wt = wt i + 1 + rest.weight wt + k
    omega

lemma support_freeExtMulLin_weight_lt {wt : ι → ℕ} {k₁ k₂ : ℕ} {x y : ExtCarrier BS F}
    (hx : ∀ w ∈ x.support, w.weight wt < k₁) (hy : ∀ w ∈ y.support, w.weight wt ≤ k₂) :
    ∀ z ∈ (freeExtMulLin BS F x y).support, z.weight wt < k₁ + k₂ := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  apply support_weight_of_sum (P := (· < k₁ + k₂))
  intro w hw
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord],
    map_smul, LinearMap.smul_apply, freeExtMulLin_ofWord]
  apply support_weight_of_smul (P := (· < k₁ + k₂))
  rw [← Finsupp.sum_single y, Finsupp.sum, map_sum]
  apply support_weight_of_sum (P := (· < k₁ + k₂))
  intro w' hw'
  rw [show Finsupp.single w' (y w') = y w' • freeExtOfWord BS F w' by simp [freeExtOfWord],
    map_smul]
  apply support_weight_of_smul (P := (· < k₁ + k₂))
  intro z hz
  have h1 := support_freeExtMulWordLeft_weight (wt := wt) (k := w'.weight wt) w.2.2
    (fun z' hz' ↦ by rw [support_ofWord_eq w' z' hz']) z hz
  have h2 : w.2.2.weight wt < k₁ := hx w hw
  have h3 : w'.weight wt ≤ k₂ := hy w' hw'
  change z.weight wt < k₁ + k₂; omega

lemma support_freeExtMulLin_ofS_right {wt : ι → ℕ} {P : ℕ → Prop} {x : ExtCarrier BS F}
    (hx : ∀ w ∈ x.support, P (w.weight wt)) (a : S.A) :
    ∀ z ∈ (freeExtMulLin BS F x (freeExtOfS BS F a)).support, P (z.weight wt) := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  apply support_weight_of_sum (P := P)
  intro w hw
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord],
    map_smul, LinearMap.smul_apply, freeExtMulLin_ofWord]
  apply support_weight_of_smul (P := P)
  intro z hz
  have h1 := support_freeExtMulWordLeft_weight w.2.2 (support_freeExtOfS_weight wt a) z hz
  rw [h1, add_zero]; exact hx w hw

lemma support_freeExtGenBoundary_weight {wt : ι → ℕ}
    (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) (i : ι) :
    ∀ z ∈ (freeExtGenBoundary BS F i).support, z.weight wt < wt i + 1 := by
  apply support_weight_of_add (P := (· < wt i + 1))
  · intro z hz; rw [support_freeExtOfS_weight wt (F.ω i) z hz]; omega
  · apply support_weight_of_sum (P := (· < wt i + 1))
    intro j _
    by_cases h0 : F.K.δ j i = 0
    · rw [h0, map_zero]; intro z hz; simp at hz
    · have hlt := hwt j i h0
      letI := freeExtRing BS F
      letI := freeExtAlgebra BS F
      induction F.K.δ j i using Env.induction_pt S with
      | h0 => intro z hz; simp at hz
      | hadd u₁ u₂ h₁ h₂ => rw [map_add]; exact support_weight_of_add (P := (· < wt i + 1)) h₁ h₂
      | hpt _ _ r s _ _ =>
        rw [envActAlong_pt]
        have hg : freeExtOfSAlgHom BS F (Env.tw S (F.K.deg j) r) * freeExtOfGen BS F j *
            freeExtOfSAlgHom BS F s =
            freeExtConsS BS F j (Env.tw S (F.K.deg j) r)
              (freeExtMulLeftS BS F (BS.idem (F.vR j)) (freeExtOfS BS F s)) := by
          change freeExtOfS BS F (Env.tw S (F.K.deg j) r) * freeExtOfGen BS F j *
            freeExtOfS BS F s = _
          rw [← freeExtConsS_eq_mul, freeExtConsS_mulLeftS_idem]
        rw [hg]
        refine support_freeExtConsS_weight (P := (· < wt i + 1)) j _ fun z hz ↦ ?_
        have h0' := support_freeExtMulLeftS_weight (P := (· = 0)) (BS.idem (F.vR j))
          (support_freeExtOfS_weight wt s) z hz
        omega

lemma support_freeExtDWord_weight {wt : ι → ℕ}
    (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) {u v : Fin n} (w : ExtWord BS F u v) :
    ∀ z ∈ (freeExtDWord BS F w).support, z.weight wt ≤ w.weight wt := by
  induction w with
  | base b =>
    intro z hz; rw [support_freeExtOfS_weight wt _ z hz]; exact Nat.zero_le _
  | cons b i hb rest ih =>
    dsimp only [freeExtDWord, ExtWord.weight]
    apply support_weight_of_add (P := (· ≤ wt i + 1 + rest.weight wt))
    · apply support_weight_of_add (P := (· ≤ wt i + 1 + rest.weight wt))
      · refine support_freeExtConsS_weight (P := (· ≤ wt i + 1 + rest.weight wt)) i _ fun z hz ↦ ?_
        rw [support_ofWord_eq _ z hz]
      · apply support_weight_of_zsmul (P := (· ≤ wt i + 1 + rest.weight wt))
        have h1 := support_freeExtMulLin_weight_lt (k₁ := wt i + 1) (k₂ := rest.weight wt)
          (x := freeExtMulLeftS BS F (BS.basis b) (freeExtGenBoundary BS F i))
          (y := freeExtOfWord BS F ⟨F.vR i, _, rest⟩)
          (support_freeExtMulLeftS_weight (P := (· < wt i + 1)) (BS.basis b)
            (support_freeExtGenBoundary_weight hwt i))
          (fun z hz ↦ by rw [support_ofWord_eq ⟨F.vR i, _, rest⟩ z hz])
        intro z hz; exact Nat.le_of_lt (h1 z hz)
    · apply support_weight_of_zsmul (P := (· ≤ wt i + 1 + rest.weight wt))
      refine support_freeExtConsS_weight (P := (· ≤ wt i + 1 + rest.weight wt)) i _ fun z hz ↦ ?_
      have := ih z hz; omega

lemma support_freeExtD_weight_le {wt : ι → ℕ}
    (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) {K : ℕ} {x : ExtCarrier BS F}
    (hx : ∀ w ∈ x.support, w.weight wt ≤ K) :
    ∀ z ∈ (freeExtD BS F x).support, z.weight wt ≤ K := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  apply support_weight_of_sum (P := (· ≤ K))
  intro w hw
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord],
    map_smul, freeExtD_ofWord]
  apply support_weight_of_smul (P := (· ≤ K))
  intro z hz
  exact (support_freeExtDWord_weight hwt w.2.2 z hz).trans (hx w hw)

lemma support_freeExtD_weight_lt {wt : ι → ℕ}
    (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) {K : ℕ} {x : ExtCarrier BS F}
    (hx : ∀ w ∈ x.support, w.weight wt < K) :
    ∀ z ∈ (freeExtD BS F x).support, z.weight wt < K := by
  cases K with
  | zero =>
    have hx0 : x = 0 := Finsupp.support_eq_empty.mp
      (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ Nat.not_lt_zero _ (hx w hw))
    rw [hx0, map_zero]; intro z hz; simp at hz
  | succ K =>
    exact fun z hz ↦ Nat.lt_succ_of_le
      (support_freeExtD_weight_le hwt (fun w hw ↦ Nat.le_of_lt_succ (hx w hw)) z hz)

/-- Projection onto the exact-weight-`K` summand of `ExtCarrier BS F`. -/
def wtProj (wt : ι → ℕ) (K : ℕ) : ExtCarrier BS F →ₗ[R] ExtCarrier BS F :=
  freeExtLiftWord BS F fun w ↦ if w.weight wt = K then freeExtOfWord BS F w else 0

lemma wtProj_ofWord (wt : ι → ℕ) (K : ℕ) (w : ExtIdx BS F) :
    wtProj wt K (freeExtOfWord BS F w) = if w.weight wt = K then freeExtOfWord BS F w else 0 :=
  freeExtLiftWord_ofWord BS F _ w

lemma wtProj_eq_self {wt : ι → ℕ} {K : ℕ} {x : ExtCarrier BS F}
    (hx : ∀ w ∈ x.support, w.weight wt = K) : wtProj wt K x = x := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord],
    map_smul, wtProj_ofWord, ite_eq_left (hx w hw)]

lemma wtProj_eq_zero {wt : ι → ℕ} {K : ℕ} {x : ExtCarrier BS F}
    (hx : ∀ w ∈ x.support, w.weight wt ≠ K) : wtProj wt K x = 0 := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord],
    map_smul, wtProj_ofWord, ite_eq_right (hx w hw), smul_zero]

lemma support_wtProj (wt : ι → ℕ) (K : ℕ) (x : ExtCarrier BS F) :
    ∀ w ∈ (wtProj wt K x).support, w.weight wt = K := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  apply support_weight_of_sum (P := (· = K))
  intro w _
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord],
    map_smul, wtProj_ofWord]
  split_ifs with h
  · apply support_weight_of_smul (P := (· = K))
    intro z hz; exact (support_ofWord_eq w z hz).symm ▸ h
  · intro z hz; simp at hz

lemma wtProj_mem_grading (wt : ι → ℕ) (K : ℕ) {m : ℤ} {x : ExtCarrier BS F}
    (hx : x ∈ freeExtGrading BS F m) : wtProj wt K x ∈ freeExtGrading BS F m := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord],
    map_smul, wtProj_ofWord]
  split_ifs
  · exact Submodule.smul_mem _ _ (hx w hw ▸ freeExtOfWord_mem w)
  · simp

lemma wtProj_mul_ofS (wt : ι → ℕ) (K : ℕ) (x : ExtCarrier BS F) (a : S.A) :
    wtProj wt K (freeExtMulLin BS F x (freeExtOfS BS F a)) =
      freeExtMulLin BS F (wtProj wt K x) (freeExtOfS BS F a) := by
  rw [← Finsupp.sum_single x, Finsupp.sum]
  simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord]]
  simp only [map_smul, LinearMap.smul_apply, wtProj_ofWord]
  congr 1
  split_ifs with h
  · exact wtProj_eq_self (support_freeExtMulLin_ofS_right (P := (· = K))
      (fun z hz ↦ (support_ofWord_eq w z hz).symm ▸ h) a)
  · rw [map_zero, LinearMap.zero_apply]
    exact wtProj_eq_zero (support_freeExtMulLin_ofS_right (P := (· ≠ K))
      (fun z hz ↦ (support_ofWord_eq w z hz).symm ▸ h) a)

lemma wtProj_apply_eq (wt : ι → ℕ) (K : ℕ) (x : ExtCarrier BS F) (w : ExtIdx BS F) :
    wtProj wt K x w = if w.weight wt = K then x w else 0 := by
  classical
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, GradedVertexBasis.finsupp_sum_apply]
  by_cases hK : w.weight wt = K
  · rw [ite_eq_left hK]
    rw [show (∑ a ∈ x.support, Finsupp.single a (x a)) w =
        ∑ z ∈ x.support, (Finsupp.single z (x z)) w from GradedVertexBasis.finsupp_sum_apply _ _ _]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [show Finsupp.single z (x z) = x z • freeExtOfWord BS F z by simp [freeExtOfWord],
      map_smul, wtProj_ofWord, Finsupp.smul_apply]
    by_cases hzw : z = w
    · subst hzw; simp [freeExtOfWord, hK]
    · split_ifs <;> simp [freeExtOfWord, Finsupp.single_apply, ite_eq_right hzw]
  · rw [ite_eq_right hK]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [show Finsupp.single z (x z) = x z • freeExtOfWord BS F z by simp [freeExtOfWord],
      map_smul, wtProj_ofWord, Finsupp.smul_apply]
    by_cases hzw : z = w
    · subst hzw; simp [freeExtOfWord, hK]
    · split_ifs <;> simp [freeExtOfWord, Finsupp.single_apply, ite_eq_right hzw]

lemma support_sub_wtProj_lt {wt : ι → ℕ} {K : ℕ} {x : ExtCarrier BS F}
    (hx : ∀ w ∈ x.support, w.weight wt ≤ K) :
    ∀ w ∈ (x - wtProj wt K x).support, w.weight wt < K := by
  intro w hw
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply, wtProj_apply_eq] at hw
  by_cases hK : w.weight wt = K
  · rw [ite_eq_left hK, sub_self] at hw; exact absurd rfl hw
  · rw [ite_eq_right hK, sub_zero] at hw
    have := hx w (Finsupp.mem_support_iff.mpr hw); omega

/-- Submodule of `ExtCarrier BS F` spanned by words of exact weight `K`. -/
def wtSub (BS : GradedVertexBasis S n β) (F : FreeExtData S BS.idem ι) (wt : ι → ℕ) (K : ℕ) :
    Submodule R (ExtCarrier BS F) where
  carrier := { x | wtProj (BS := BS) (F := F) wt K x = x }
  add_mem' hx hy := by change wtProj wt K _ = _; rw [map_add, hx, hy]
  zero_mem' := map_zero _
  smul_mem' r _ hx := by change wtProj wt K _ = _; rw [map_smul, hx]

lemma mem_wtSub_iff {wt : ι → ℕ} {K : ℕ} {x : ExtCarrier BS F} :
    x ∈ wtSub BS F wt K ↔ ∀ w ∈ x.support, w.weight wt = K :=
  ⟨fun hx w hw ↦ by
    have heq : wtProj wt K x = x := hx
    rw [← heq] at hw; exact support_wtProj wt K x w hw, wtProj_eq_self⟩

/-- Associated graded piece `gr_K (freeExtDGA BS F)` of exact weight `K`, as a right DG `S`-module. -/
def wtMod (BS : GradedVertexBasis S n β) (F : FreeExtData S BS.idem ι) (wt : ι → ℕ)
    (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) (K : ℕ) :
    DifferentialGradedModule.{0, 0, 0} S :=
  letI := freeExtRing BS F
  letI := freeExtAlgebra BS F
  letI := freeExtDecomposition BS F
  letI := freeExtGradedAlgebra BS F
  letI : DirectSum.Decomposition
      (fun m ↦ (freeExtGrading BS F m).comap (wtSub BS F wt K).subtype) :=
    (isInternal_fixed_comap (freeExtGrading BS F) (wtSub BS F wt K) (wtProj wt K)
      (fun _ ↦ Iff.rfl) (fun _ _ hx ↦ wtProj_mem_grading wt K hx)).chooseDecomposition
  let rmod : Module S.Aᵐᵒᵖ (wtSub BS F wt K) :=
    { smul := fun s x ↦ ⟨freeExtMulLin BS F x.1 (freeExtOfS BS F s.unop), by
        change wtProj wt K _ = _
        rw [wtProj_mul_ofS, x.2]⟩
      one_smul := fun x ↦ Subtype.ext (freeExtMulLin_one_right x.1)
      mul_smul := fun a b x ↦ Subtype.ext (by
        change freeExtMulLin BS F x.1 (freeExtOfS BS F (b.unop * a.unop)) =
          freeExtMulLin BS F (freeExtMulLin BS F x.1 (freeExtOfS BS F b.unop))
            (freeExtOfS BS F a.unop)
        rw [freeExtMulLin_assoc, freeExtMulLin_ofS, freeExtMulLeftS_ofS])
      smul_zero := fun _ ↦ Subtype.ext (by
        change freeExtMulLin BS F 0 _ = 0; simp)
      smul_add := fun a x y ↦ Subtype.ext (by
        change freeExtMulLin BS F (x.1 + y.1) _ = freeExtMulLin BS F x.1 _ + freeExtMulLin BS F y.1 _
        rw [map_add, LinearMap.add_apply])
      add_smul := fun a b x ↦ Subtype.ext (by
        change freeExtMulLin BS F x.1 (freeExtOfS BS F (MulOpposite.unop (a + b))) =
          freeExtMulLin BS F x.1 (freeExtOfS BS F a.unop) +
            freeExtMulLin BS F x.1 (freeExtOfS BS F b.unop)
        rw [MulOpposite.unop_add, map_add, map_add])
      zero_smul := fun x ↦ Subtype.ext (by
        change freeExtMulLin BS F x.1 (freeExtOfS BS F (MulOpposite.unop (0 : S.Aᵐᵒᵖ))) = 0
        rw [MulOpposite.unop_zero, map_zero, map_zero]) }
  haveI : IsScalarTower R S.Aᵐᵒᵖ (wtSub BS F wt K) := ⟨fun r a x ↦ Subtype.ext (by
    change freeExtMulLin BS F x.1 (freeExtOfS BS F (MulOpposite.unop (r • a))) = _
    rw [MulOpposite.unop_smul, map_smul, map_smul]; rfl)⟩
  { M := wtSub BS F wt K
    rmodule := rmod
    grading := fun m ↦ (freeExtGrading BS F m).comap (wtSub BS F wt K).subtype
    smul_mem := fun m p x s hx hs ↦ freeExtMulLin_mem hx (freeExtOfS_mem hs)
    d :=
      { toFun := fun x ↦ ⟨wtProj wt K (freeExtD BS F x.1),
          wtProj_eq_self (support_wtProj wt K _)⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
        map_smul' := fun r _ ↦ Subtype.ext (by simp [map_smul]) }
    d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (by
      change wtProj wt K (freeExtD BS F (wtProj wt K (freeExtD BS F x.1))) = 0
      have hx_le : ∀ w ∈ (freeExtD BS F x.1).support, w.weight wt ≤ K :=
        support_freeExtD_weight_le hwt (fun w hw ↦ (mem_wtSub_iff.mp x.2 w hw).le)
      have hrem : wtProj wt K (freeExtD BS F
          (freeExtD BS F x.1 - wtProj wt K (freeExtD BS F x.1))) = 0 :=
        wtProj_eq_zero fun w hw ↦
          Nat.ne_of_lt (support_freeExtD_weight_lt hwt (support_sub_wtProj_lt hx_le) w hw)
      have hdd : freeExtD BS F (freeExtD BS F x.1) = 0 :=
        LinearMap.congr_fun (freeExtD_comp_d BS F) x.1
      rw [map_sub, hdd, zero_sub, map_neg, neg_eq_zero] at hrem
      exact hrem)
    d_mem := fun m x hx ↦ wtProj_mem_grading wt K (freeExtD_mem BS F m x.1 hx)
    leibniz := fun m p x s hx hs ↦ Subtype.ext (by
      change wtProj wt K (freeExtD BS F (freeExtMulLin BS F x.1 (freeExtOfS BS F s))) =
        freeExtMulLin BS F (wtProj wt K (freeExtD BS F x.1)) (freeExtOfS BS F s) +
          (m.negOnePow : ℤ) • freeExtMulLin BS F x.1 (freeExtOfS BS F (S.d s))
      have hl := freeExtD_leibniz BS F m p x.1 (freeExtOfS BS F s) hx (freeExtOfS_mem hs)
      change freeExtD BS F (freeExtMulLin BS F x.1 (freeExtOfS BS F s)) =
        freeExtMulLin BS F (freeExtD BS F x.1) (freeExtOfS BS F s) +
          (m.negOnePow : ℤ) • freeExtMulLin BS F x.1 (freeExtD BS F (freeExtOfS BS F s)) at hl
      rw [hl, map_add, map_zsmul, freeExtD_ofS, wtProj_mul_ofS, wtProj_mul_ofS, x.2]) }

lemma wtMod_zero_kProj (BS : GradedVertexBasis S n β) (F : FreeExtData S BS.idem ι) (wt : ι → ℕ)
    (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) :
    kProj S (wtMod BS F wt hwt 0) := by
  let invL : ExtCarrier BS F →ₗ[R] S.A :=
    freeExtLiftWord BS F fun w ↦ match w with
      | ⟨_, _, .base b⟩ => BS.basis b
      | ⟨_, _, .cons _ _ _ _⟩ => 0
  let i : wtMod BS F wt hwt 0 ⟶ regularModule S :=
    { toFun :=
        { toFun := fun (x : wtSub BS F wt 0) ↦ invL x.1
          map_add' := fun _ _ ↦ map_add invL _ _
          map_smul' := fun r _ ↦ map_smul invL r _ }
      map_smul := fun (x : wtSub BS F wt 0) s ↦ by
        rcases x with ⟨x, hx⟩
        change invL (freeExtMulLin BS F x (freeExtOfS BS F s)) = invL x * s
        rw [← Finsupp.sum_single x, Finsupp.sum]
        simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord]]
        simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc]
        congr 1
        have hw0 : w.weight wt = 0 := mem_wtSub_iff.mp hx w hw
        rcases w with ⟨u, v, ⟨b⟩ | ⟨b, j, hb, rest⟩⟩
        · rw [freeExtMulLin_ofWord, freeExtMulWordLeft, freeExtMulLeftS_ofS]
          refine BS.linear_ext
            (f := invL.comp ((freeExtOfS BS F).comp (LinearMap.mulLeft R (BS.basis b))))
            (g := LinearMap.mulLeft R (invL (freeExtOfWord BS F ⟨_, _, .base b⟩)))
            (fun c ↦ ?_) s
          simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, invL,
            freeExtLiftWord_ofWord]
          rw [← BS.sum_repr_support (BS.basis b * BS.basis c), map_sum, map_sum]
          refine Finset.sum_congr rfl fun d _ ↦ by
            simp [map_smul, freeExtOfS_basis, freeExtLiftWord_ofWord]
        · exfalso; change wt j + 1 + rest.weight wt = 0 at hw0; omega
      map_grading := fun m (x : wtSub BS F wt 0) hx ↦ by
        rcases x with ⟨x, hxw⟩
        change invL x ∈ S.grading m
        rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun w hw ↦ ?_
        rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord],
          map_smul]
        refine Submodule.smul_mem _ _ ?_
        have hwd := hx w hw
        rcases w with ⟨u, v, ⟨b⟩ | ⟨b, j, hb, rest⟩⟩
        · have hb' : BS.bDeg b = m := hwd
          simpa [invL, freeExtLiftWord_ofWord, ← hb'] using BS.basis_mem b
        · simp [invL, freeExtLiftWord_ofWord]
      map_d := LinearMap.ext fun (x : wtSub BS F wt 0) ↦ by
        rcases x with ⟨x, hx⟩
        change invL (wtProj wt 0 (freeExtD BS F x)) = S.d (invL x)
        rw [← Finsupp.sum_single x, Finsupp.sum]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord]]
        simp only [map_smul]
        congr 1
        have hw0 : w.weight wt = 0 := mem_wtSub_iff.mp hx w hw
        rcases w with ⟨u, v, ⟨b⟩ | ⟨b, j, hb, rest⟩⟩
        · rw [freeExtD_ofWord]
          change invL (wtProj wt 0 (freeExtOfS BS F (S.d (BS.basis b)))) =
            S.d (invL (freeExtOfWord BS F ⟨_, _, .base b⟩))
          rw [wtProj_eq_self (support_freeExtOfS_weight wt _)]
          simp only [invL, freeExtLiftWord_ofWord]
          rw [← BS.sum_repr_support (S.d (BS.basis b)), map_sum, map_sum]
          refine Finset.sum_congr rfl fun d _ ↦ by
            simp [map_smul, freeExtOfS_basis, freeExtLiftWord_ofWord]
        · exfalso; change wt j + 1 + rest.weight wt = 0 at hw0; omega }
  let r : regularModule S ⟶ wtMod BS F wt hwt 0 :=
    { toFun :=
        { toFun := fun (a : S.A) ↦ ⟨freeExtOfS BS F a,
            mem_wtSub_iff.mpr (support_freeExtOfS_weight wt a)⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun c _ ↦ Subtype.ext (map_smul _ c _) }
      map_smul := fun (a : S.A) s ↦ Subtype.ext (by
        change freeExtOfS BS F (a * s) = freeExtMulLin BS F (freeExtOfS BS F a) (freeExtOfS BS F s)
        rw [freeExtMulLin_ofS, freeExtMulLeftS_ofS])
      map_grading := fun m (a : S.A) ha ↦ freeExtOfS_mem ha
      map_d := LinearMap.ext fun (a : S.A) ↦ Subtype.ext (by
        change freeExtOfS BS F (S.d a) = wtProj wt 0 (freeExtD BS F (freeExtOfS BS F a))
        rw [freeExtD_ofS, wtProj_eq_self (support_freeExtOfS_weight wt _)]) }
  refine kProj_of_retract i r ?_ (leftOrthogonal_acyclic_toHomotopyCategory_regularModule S)
  refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun (x : wtSub BS F wt 0) ↦ Subtype.ext ?_)
  rcases x with ⟨x, hx⟩
  change freeExtOfS BS F (invL x) = x
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord],
    map_smul, map_smul]
  congr 1
  have hw0 : w.weight wt = 0 := mem_wtSub_iff.mp hx w hw
  rcases w with ⟨u, v, ⟨b⟩ | ⟨b, j, hb, rest⟩⟩
  · simp [invL, freeExtLiftWord_ofWord, freeExtOfS_basis]
  · exfalso; change wt j + 1 + rest.weight wt = 0 at hw0; omega

lemma kProj_wtMod (BS : GradedVertexBasis S n β)
    (hS : kProj (groundDGA R) (restrictScalars (baseHom S) (regularModule S)))
    (F : FreeExtData S BS.idem ι) (wt : ι → ℕ)
    (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) (K : ℕ) :
    kProj S (wtMod BS F wt hwt K) := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
  cases K with
  | zero => exact wtMod_zero_kProj BS F wt hwt
  | succ K =>
    let κ := { i : ι // wt i + 1 ≤ K + 1 }
    let L (i : ι) := idemCorner (regularModule S) (BS.idem (F.vL i))
      (BS.idem_mem (F.vL i)) (BS.idem_d (F.vL i))
    let hL (i : ι) : kProj (groundDGA R) (L i) :=
      kProj_idemCorner (regularModule S) _ _ _ (BS.idem_self _) hS
    let stepMod (c : κ) : DifferentialGradedModule.{0, 0, 0} S :=
      extG (L c.1) ((wtMod BS F wt hwt (K + 1 - (wt c.1 + 1))).shift (-F.K.deg c.1))
    have hstep (c : κ) : kProj S (stepMod c) :=
      kProj_extG (hL c.1) (kProj_shift (ih (K + 1 - (wt c.1 + 1)) (by omega)) _)
    let bil (c : κ) : (L c.1).M →ₗ[R]
        ((wtMod BS F wt hwt (K + 1 - (wt c.1 + 1))).shift (-F.K.deg c.1)).M →ₗ[R]
        wtSub BS F wt (K + 1) :=
      { toFun := fun (a : idemCornerSub (regularModule S) (BS.idem (F.vL c.1))) ↦
          { toFun := fun (x : wtSub BS F wt (K + 1 - (wt c.1 + 1))) ↦
              ⟨freeExtConsS BS F c.1 a.1 x.1, mem_wtSub_iff.mpr
                (support_freeExtConsS_weight (P := (· = K + 1)) c.1 a.1 fun w hw ↦ by
                  have h := mem_wtSub_iff.mp x.2 w hw; have := c.2; omega)⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
            map_smul' := fun r _ ↦ Subtype.ext (map_smul _ r _) }
        map_add' := fun a₁ a₂ ↦ LinearMap.ext fun x ↦ Subtype.ext (by
          change freeExtConsS BS F c.1 (a₁.1 + a₂.1) x.1 =
            freeExtConsS BS F c.1 a₁.1 x.1 + freeExtConsS BS F c.1 a₂.1 x.1
          rw [map_add, LinearMap.add_apply])
        map_smul' := fun r a ↦ LinearMap.ext fun x ↦ Subtype.ext (by
          change freeExtConsS BS F c.1 (r • a.1) x.1 = r • freeExtConsS BS F c.1 a.1 x.1
          rw [map_smul, LinearMap.smul_apply]) }
    let incl (c : κ) : stepMod c ⟶ wtMod BS F wt hwt (K + 1) :=
      { toFun := TensorProduct.lift (bil c)
        map_smul := fun z s ↦ by
          induction z using TensorProduct.inductionOn with
          | add x y hx hy =>
            rw [smul_add, map_add, map_add, smul_add, hx, hy]
          | tmul a x =>
            induction x using DirectSum.Decomposition.inductionOn
                ((wtMod BS F wt hwt (K + 1 - (wt c.1 + 1))).shift (-F.K.deg c.1)).grading with
            | zero =>
              rw [TensorProduct.tmul_zero, smul_zero, map_zero, smul_zero]
            | add u v hu hv =>
              rw [TensorProduct.tmul_add, smul_add, map_add, map_add, smul_add, hu, hv]
            | @homogeneous q x =>
              have hact : dgExtAct (L c.1)
                  ((wtMod BS F wt hwt (K + 1 - (wt c.1 + 1))).shift (-F.K.deg c.1))
                  (GradedTensorProduct.of R (groundDGA R).grading S.grading (1 ⊗ₜ[R] s))
                  (a ⊗ₜ[R] x.1) = a ⊗ₜ[R] (op s • x.1) := by
                have h := dgExtAct_tmul (L c.1)
                  ((wtMod BS F wt hwt (K + 1 - (wt c.1 + 1))).shift (-F.K.deg c.1))
                  ⟨1, ground_mem 1⟩ s a x
                simpa using h
              change TensorProduct.lift (bil c) (dgExtAct (L c.1)
                ((wtMod BS F wt hwt (K + 1 - (wt c.1 + 1))).shift (-F.K.deg c.1))
                (GradedTensorProduct.of R (groundDGA R).grading S.grading (1 ⊗ₜ[R] s))
                (a ⊗ₜ[R] x.1)) = _
              rw [hact]
              let yw : (wtMod BS F wt hwt (K + 1)).M := bil c a x.1
              change bil c a (op s • x.1) = op s • yw
              apply Subtype.ext
              exact (freeExtMulLin_consS c.1 a.1 x.1.1 (freeExtOfS BS F s)).symm
        map_grading := fun m z hz ↦ by
          refine Submodule.span_induction
            (p := fun t _ ↦ TensorProduct.lift (bil c) t ∈ (wtMod BS F wt hwt (K + 1)).grading m)
            ?_ (by simp) (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
            (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hz
          rintro _ ⟨p, q, a, x, ha, hx, hpq, rfl⟩
          rw [TensorProduct.lift.tmul]
          have hmem := freeExtConsS_mem (F := F) c.1 ha hx
          exact (show p + F.K.deg c.1 + (q + -F.K.deg c.1) = m by omega) ▸ hmem
        map_d := by
          apply TensorProduct.ext'
          intro a x
          induction a using DirectSum.Decomposition.inductionOn (L c.1).grading with
          | zero =>
            rw [TensorProduct.zero_tmul]
            simp only [LinearMap.comp_apply, map_zero]
          | add u v hu hv =>
            simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢
            exact congrArg₂ (· + ·) hu hv
          | @homogeneous p a =>
            simp only [LinearMap.comp_apply]
            change TensorProduct.lift (bil c) (dgExtDifferential (L c.1)
                ((wtMod BS F wt hwt (K + 1 - (wt c.1 + 1))).shift (-F.K.deg c.1)) (a.1 ⊗ₜ[R] x)) = _
            rw [dgExtDifferential_tmul, map_add, map_zsmul, TensorProduct.lift.tmul,
              TensorProduct.lift.tmul, TensorProduct.lift.tmul]
            apply Subtype.ext
            let K' := K + 1 - (wt c.1 + 1)
            let xS : wtSub BS F wt K' := x
            let av : S.A := a.1.1
            have hcons_d := freeExtD_consS BS F (a := av) a.2 c.1 xS.1
            have hcons_d' : freeExtD BS F (freeExtConsS BS F c.1 av xS.1) =
                freeExtConsS BS F c.1 (S.d av) xS.1 +
                (p.negOnePow : ℤ) • freeExtMulLin BS F
                  (freeExtMulLeftS BS F av (freeExtGenBoundary BS F c.1)) xS.1 +
                ((p + F.K.deg c.1).negOnePow : ℤ) •
                  freeExtConsS BS F c.1 av (freeExtD BS F xS.1) := by
              rw [hcons_d, freeExtOfS_mul_eq]; rfl
            have hmid : wtProj wt (K + 1) (freeExtMulLin BS F
                (freeExtMulLeftS BS F a.1.1 (freeExtGenBoundary BS F c.1)) xS.1) = 0 := by
              refine wtProj_eq_zero fun w hw ↦ ?_
              have hlt := support_freeExtMulLin_weight_lt (k₁ := wt c.1 + 1) (k₂ := K')
                (support_freeExtMulLeftS_weight (P := (· < wt c.1 + 1)) a.1.1
                  (support_freeExtGenBoundary_weight hwt c.1))
                (fun z hz ↦ (mem_wtSub_iff.mp xS.2 z hz).le) w hw
              have := c.2; omega
            have hwt_cons : wtProj wt (K + 1) (freeExtConsS BS F c.1 a.1.1 (freeExtD BS F xS.1)) =
                freeExtConsS BS F c.1 a.1.1 (wtProj wt K' (freeExtD BS F xS.1)) := by
              have hle : ∀ w ∈ (freeExtD BS F xS.1).support, w.weight wt ≤ K' :=
                support_freeExtD_weight_le hwt (fun w hw ↦ (mem_wtSub_iff.mp xS.2 w hw).le)
              have hrem : wtProj wt (K + 1) (freeExtConsS BS F c.1 a.1.1
                  (freeExtD BS F xS.1 - wtProj wt K' (freeExtD BS F xS.1))) = 0 :=
                wtProj_eq_zero fun w hw ↦ Nat.ne_of_lt
                  (support_freeExtConsS_weight (P := (· < K + 1)) c.1 a.1.1 (fun z hz ↦ by
                    have := support_sub_wtProj_lt hle z hz; have := c.2; omega) w hw)
              rw [map_sub, map_sub, sub_eq_zero] at hrem
              exact hrem.trans (wtProj_eq_self (support_freeExtConsS_weight (P := (· = K + 1))
                c.1 a.1.1 fun z hz ↦ by
                  rw [support_wtProj wt K' _ z hz]; have := c.2; omega))
            change freeExtConsS BS F c.1 (S.d a.1.1) xS.1 +
                (p.negOnePow : ℤ) • freeExtConsS BS F c.1 a.1.1
                  ((-F.K.deg c.1).negOnePow • wtProj wt K' (freeExtD BS F xS.1)) =
              wtProj wt (K + 1) (freeExtD BS F (freeExtConsS BS F c.1 a.1.1 xS.1))
            rw [hcons_d', map_add (wtProj wt (K + 1)), map_add (wtProj wt (K + 1)),
              map_zsmul (wtProj wt (K + 1)), map_zsmul (wtProj wt (K + 1)), hmid, smul_zero,
              add_zero,
              wtProj_eq_self (support_freeExtConsS_weight (P := (· = K + 1)) c.1 (S.d a.1.1)
                fun z hz ↦ by rw [mem_wtSub_iff.mp xS.2 z hz]; have := c.2; omega),
              hwt_cons, Units.smul_def, map_zsmul, smul_smul, fte_negOnePow_neg, ← fte_negOnePow_add] }
    let projL (c : κ) : ExtCarrier BS F →ₗ[R] (stepMod c).M :=
      freeExtLiftWord BS F fun w ↦ match w with
        | ⟨_, _, .base _⟩ => 0
        | ⟨_, v, .cons b i hb rest⟩ =>
          if hi : i = c.1 then
            if hr : rest.weight wt = K + 1 - (wt c.1 + 1) then
              (⟨BS.basis b, by change BS.basis b * BS.idem (F.vL c.1) = BS.basis b
                               rw [← hi, ← hb, BS.basis_right]⟩ :
                idemCornerSub (regularModule S) (BS.idem (F.vL c.1))) ⊗ₜ[R]
              (⟨freeExtOfWord BS F ⟨F.vR c.1, v, hi ▸ rest⟩, mem_wtSub_iff.mpr fun z hz ↦ by
                subst hi; rw [support_ofWord_eq _ z hz]; exact hr⟩ :
                wtSub BS F wt (K + 1 - (wt c.1 + 1)))
            else 0
          else 0
    have hproj_cons : ∀ (c : κ) (b : β) (i : ι) (hb : BS.bRight b = F.vL i) {v : Fin n}
        (rest : ExtWord BS F (F.vR i) v)
        (hr : rest.weight wt = K + 1 - (wt i + 1)),
        projL c (freeExtOfWord BS F ⟨BS.bLeft b, v, .cons b i hb rest⟩) =
          if hi : i = c.1 then
            (⟨BS.basis b, by change BS.basis b * BS.idem (F.vL c.1) = BS.basis b
                             rw [← hi, ← hb, BS.basis_right]⟩ :
              idemCornerSub (regularModule S) (BS.idem (F.vL c.1))) ⊗ₜ[R]
            (⟨freeExtOfWord BS F ⟨F.vR c.1, v, hi ▸ rest⟩, mem_wtSub_iff.mpr fun z hz ↦ by
              subst hi
              rw [show z = ⟨F.vR c.1, v, rest⟩ from support_ofWord_eq _ z hz]
              exact hr⟩ :
              wtSub BS F wt (K + 1 - (wt c.1 + 1)))
          else 0 := by
      intro c b i hb v rest hr
      simp only [projL, freeExtLiftWord_ofWord]
      split_ifs with hi hr'
      · rfl
      · subst hi; exact absurd hr hr'
      · rfl
    let proj (c : κ) : wtMod BS F wt hwt (K + 1) ⟶ stepMod c :=
      { toFun := (projL c).comp (wtSub BS F wt (K + 1)).subtype
        map_smul := fun (x : wtSub BS F wt (K + 1)) s ↦ by
          rcases x with ⟨x, hx⟩
          change projL c (freeExtMulLin BS F x (freeExtOfS BS F s)) = op s • projL c x
          rw [← Finsupp.sum_single x, Finsupp.sum]
          simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord]]
          simp only [map_smul, LinearMap.smul_apply, smul_comm _ (x w)]
          congr 1
          have hwk : w.weight wt = K + 1 := mem_wtSub_iff.mp hx w hw
          rcases w with ⟨u, v, ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
          · exfalso; change (0 : ℕ) = K + 1 at hwk; omega
          · have hrw : rest.weight wt = K + 1 - (wt i + 1) := by
              change wt i + 1 + rest.weight wt = K + 1 at hwk; omega
            rw [freeExtOfWord_cons_eq b i hb rest, freeExtMulLin_consS]
            let y : ExtCarrier BS F := freeExtMulLin BS F
              (freeExtOfWord BS F ⟨F.vR i, v, rest⟩) (freeExtOfS BS F s)
            have hy_w : ∀ z ∈ y.support, z.weight wt = K + 1 - (wt i + 1) :=
              support_freeExtMulLin_ofS_right (P := (· = K + 1 - (wt i + 1))) (fun z hz ↦ by
                rw [support_ofWord_eq _ z hz]; exact hrw) s
            have hy_v : ∀ z ∈ y.support, z.1 = F.vR i :=
              freeExtMulLin_support_leftV BS F (fun z hz ↦ by
                rw [support_ofWord_eq _ z hz]) _
            have hact : ∀ (a : (L c.1).M)
                (t : ((wtMod BS F wt hwt (K + 1 - (wt c.1 + 1))).shift (-F.K.deg c.1)).M),
                let att : (stepMod c).M := a ⊗ₜ[R] t
                op s • att =
                  a ⊗ₜ[R] (⟨freeExtMulLin BS F t.1 (freeExtOfS BS F s),
                    mem_wtSub_iff.mpr (support_freeExtMulLin_ofS_right
                      (P := (· = K + 1 - (wt c.1 + 1)))
                      (mem_wtSub_iff.mp t.2) s)⟩ : wtSub BS F wt (K + 1 - (wt c.1 + 1))) := by
              intro a t
              change dgExtAct (L c.1)
                ((wtMod BS F wt hwt (K + 1 - (wt c.1 + 1))).shift (-F.K.deg c.1))
                (GradedTensorProduct.of R (groundDGA R).grading S.grading (1 ⊗ₜ[R] s))
                (a ⊗ₜ[R] t) = _
              induction t using DirectSum.Decomposition.inductionOn
                  ((wtMod BS F wt hwt (K + 1 - (wt c.1 + 1))).shift (-F.K.deg c.1)).grading with
              | zero =>
                rw [TensorProduct.tmul_zero, map_zero]
                have h0 : (⟨freeExtMulLin BS F 0 (freeExtOfS BS F s),
                    mem_wtSub_iff.mpr (support_freeExtMulLin_ofS_right
                      (P := (· = K + 1 - (wt c.1 + 1))) (by simp) s)⟩ :
                    wtSub BS F wt (K + 1 - (wt c.1 + 1))) = 0 := Subtype.ext (by simp)
                rw [show (⟨freeExtMulLin BS F (0 : wtSub BS F wt (K + 1 - (wt c.1 + 1))).1
                    (freeExtOfS BS F s), _⟩ : wtSub BS F wt (K + 1 - (wt c.1 + 1))) = 0 from h0,
                  TensorProduct.tmul_zero]
              | add t₁ t₂ h₁ h₂ =>
                rw [TensorProduct.tmul_add, map_add, h₁, h₂, ← TensorProduct.tmul_add]
                congr 1; apply Subtype.ext
                change freeExtMulLin BS F t₁.1 (freeExtOfS BS F s) +
                    freeExtMulLin BS F t₂.1 (freeExtOfS BS F s) =
                  freeExtMulLin BS F (t₁.1 + t₂.1) (freeExtOfS BS F s)
                rw [map_add, LinearMap.add_apply]
              | @homogeneous q t =>
                have h := dgExtAct_tmul (L c.1)
                  ((wtMod BS F wt hwt (K + 1 - (wt c.1 + 1))).shift (-F.K.deg c.1))
                  ⟨1, ground_mem 1⟩ s a t
                exact (by simpa using h : dgExtAct _ _ _ (a ⊗ₜ[R] t.1) = a ⊗ₜ[R] (op s • t.1)).trans
                  (congrArg (a ⊗ₜ[R] ·) (Subtype.ext rfl))
            rw [← freeExtOfWord_cons_eq b i hb rest, hproj_cons c b i hb rest hrw]
            change projL c (freeExtConsS BS F i (BS.basis b) y) = _
            rw [← Finsupp.sum_single y, Finsupp.sum, map_sum, map_sum]
            dsimp only; split_ifs with hi
            · subst hi
              rw [hact]
              have hsum_t : (⟨freeExtMulLin BS F (freeExtOfWord BS F ⟨F.vR c.1, v, rest⟩)
                    (freeExtOfS BS F s), mem_wtSub_iff.mpr hy_w⟩ :
                    wtSub BS F wt (K + 1 - (wt c.1 + 1))) =
                  ∑ z ∈ y.support.attach,
                    y z.1 • ⟨freeExtOfWord BS F z.1, mem_wtSub_iff.mpr fun w' hw' ↦ by
                      rw [support_ofWord_eq _ w' hw']; exact hy_w z.1 z.2⟩ := by
                apply Subtype.ext; simp only [Submodule.coe_sum, SetLike.val_smul]
                rw [Finset.sum_attach (f := fun z ↦ y z • freeExtOfWord BS F z)]
                change y = _; conv_lhs => rw [← Finsupp.sum_single y]
                rw [Finsupp.sum]; exact Finset.sum_congr rfl fun z _ ↦ by simp [freeExtOfWord]
              rw [hsum_t, TensorProduct.tmul_sum, ← Finset.sum_attach]
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              rcases z with ⟨⟨u', v', rest'⟩, hz⟩
              have hu' : u' = F.vR c.1 := hy_v ⟨u', v', rest'⟩ hz
              have hr' : rest'.weight wt = K + 1 - (wt c.1 + 1) := hy_w ⟨u', v', rest'⟩ hz
              subst hu'
              rw [show Finsupp.single ⟨F.vR c.1, v', rest'⟩ (y ⟨F.vR c.1, v', rest'⟩) =
                    y ⟨F.vR c.1, v', rest'⟩ • freeExtOfWord BS F ⟨F.vR c.1, v', rest'⟩ by
                      simp [freeExtOfWord],
                map_smul, map_smul, TensorProduct.tmul_smul, ← freeExtOfWord_cons_eq b c.1 hb rest',
                hproj_cons c b c.1 hb rest' hr', dif_pos rfl]
            · rw [smul_zero]
              refine Finset.sum_eq_zero fun z hz ↦ ?_
              rcases z with ⟨u', v', rest'⟩
              have hu' : u' = F.vR i := hy_v ⟨u', v', rest'⟩ hz
              have hr' : rest'.weight wt = K + 1 - (wt i + 1) := hy_w ⟨u', v', rest'⟩ hz
              subst hu'
              rw [show Finsupp.single ⟨F.vR i, v', rest'⟩ (y ⟨F.vR i, v', rest'⟩) =
                    y ⟨F.vR i, v', rest'⟩ • freeExtOfWord BS F ⟨F.vR i, v', rest'⟩ by
                      simp [freeExtOfWord],
                map_smul, map_smul, ← freeExtOfWord_cons_eq b i hb rest',
                hproj_cons c b i hb rest' hr', dif_neg hi, smul_zero]
        map_grading := fun m (x : wtSub BS F wt (K + 1)) hx ↦ by
          rcases x with ⟨x, hxw⟩
          change projL c x ∈ dgExtGrading _ _ m
          rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
          refine Submodule.sum_mem _ fun w hw ↦ ?_
          rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord],
            map_smul]
          refine Submodule.smul_mem _ _ ?_
          have hwk := mem_wtSub_iff.mp hxw w hw
          have hwd := hx w hw
          rcases w with ⟨u, v, ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
          · exfalso; change (0 : ℕ) = K + 1 at hwk; omega
          · have hrw : rest.weight wt = K + 1 - (wt i + 1) := by
              change wt i + 1 + rest.weight wt = K + 1 at hwk; omega
            rw [hproj_cons c b i hb rest hrw]
            dsimp only; split_ifs with hi
            · subst hi
              exact Submodule.subset_span ⟨BS.bDeg b, rest.deg + F.K.deg c.1, _, _, BS.basis_mem b,
                by change freeExtOfWord BS F ⟨F.vR c.1, v, rest⟩ ∈
                     freeExtGrading BS F (rest.deg + F.K.deg c.1 + -F.K.deg c.1)
                   rw [show rest.deg + F.K.deg c.1 + -F.K.deg c.1 = rest.deg by omega]
                   exact freeExtOfWord_mem ⟨F.vR c.1, v, rest⟩,
                by change BS.bDeg b + F.K.deg c.1 + rest.deg = m at hwd; omega, rfl⟩
            · exact Submodule.zero_mem _
        map_d := LinearMap.ext fun (x : wtSub BS F wt (K + 1)) ↦ by
          rcases x with ⟨x, hx⟩
          change projL c (wtProj wt (K + 1) (freeExtD BS F x)) = (stepMod c).d (projL c x)
          rw [← Finsupp.sum_single x, Finsupp.sum]
          simp only [map_sum]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord]]
          simp only [map_smul]
          congr 1
          have hwk := mem_wtSub_iff.mp hx w hw
          rcases w with ⟨u, v, ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
          · exfalso; change (0 : ℕ) = K + 1 at hwk; omega
          · have hrw : rest.weight wt = K + 1 - (wt i + 1) := by
              change wt i + 1 + rest.weight wt = K + 1 at hwk; omega
            have hcons_d := freeExtD_consS BS F (BS.basis_mem b) i
              (freeExtOfWord BS F ⟨F.vR i, v, rest⟩)
            have hmid : wtProj wt (K + 1) (freeExtMulLin BS F
                (freeExtMulLeftS BS F (BS.basis b) (freeExtGenBoundary BS F i))
                (freeExtOfWord BS F ⟨F.vR i, v, rest⟩)) = 0 := by
              refine wtProj_eq_zero fun z hz ↦ Nat.ne_of_lt ?_
              have hlt := support_freeExtMulLin_weight_lt (k₁ := wt i + 1) (k₂ := rest.weight wt)
                (support_freeExtMulLeftS_weight (P := (· < wt i + 1)) (BS.basis b)
                  (support_freeExtGenBoundary_weight hwt i))
                (fun w' hw' ↦ by rw [support_ofWord_eq _ w' hw']) z hz
              change wt i + 1 + rest.weight wt = K + 1 at hwk; omega
            have hp_consS : ∀ (a : S.A) (ha : a * BS.idem (F.vL i) = a) (y : ExtCarrier BS F)
                (hy : ∀ z ∈ y.support, z.weight wt = K + 1 - (wt i + 1))
                (hyv : ∀ z ∈ y.support, z.1 = F.vR i),
                projL c (freeExtConsS BS F i a y) =
                  if hi : i = c.1 then
                    (⟨a, by change a * BS.idem (F.vL c.1) = a; rwa [← hi]⟩ :
                      idemCornerSub (regularModule S) (BS.idem (F.vL c.1))) ⊗ₜ[R]
                    (⟨y, mem_wtSub_iff.mpr fun z hz ↦ by rw [hy z hz, hi]⟩ :
                      wtSub BS F wt (K + 1 - (wt c.1 + 1)))
                  else 0 := by
              intro a ha y hy hyv
              conv_lhs => rw [← BS.sum_repr_support a]
              simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply]
              split_ifs with hi
              · subst hi
                have hsum_a : (⟨a, by change a * BS.idem (F.vL c.1) = a; exact ha⟩ :
                    idemCornerSub (regularModule S) (BS.idem (F.vL c.1))) =
                    ∑ b' ∈ (BS.basis.repr a).support.attach,
                      BS.basis.repr a b'.1 • ⟨BS.basis b'.1, by
                        change BS.basis b'.1 * BS.idem (F.vL c.1) = BS.basis b'.1
                        rw [← BS.repr_right_eq_of_mul_idem ha
                          (Finsupp.mem_support_iff.mp b'.2), BS.basis_right]⟩ := by
                  apply Subtype.ext
                  simp only [Submodule.coe_sum, SetLike.val_smul]
                  rw [Finset.sum_attach (f := fun b' ↦ BS.basis.repr a b' • BS.basis b')]
                  exact (BS.sum_repr_support a).symm
                have hsum_y : (⟨y, mem_wtSub_iff.mpr fun z hz ↦ hy z hz⟩ :
                    wtSub BS F wt (K + 1 - (wt c.1 + 1))) =
                    ∑ z ∈ y.support.attach, y z.1 • ⟨freeExtOfWord BS F z.1,
                      mem_wtSub_iff.mpr fun w' hw' ↦ by
                        rw [support_ofWord_eq _ w' hw']; exact hy z.1 z.2⟩ := by
                  apply Subtype.ext; simp only [Submodule.coe_sum, SetLike.val_smul]
                  rw [Finset.sum_attach (f := fun z ↦ y z • freeExtOfWord BS F z)]
                  conv_lhs => rw [← Finsupp.sum_single y]
                  rw [Finsupp.sum]; exact Finset.sum_congr rfl fun z _ ↦ by simp [freeExtOfWord]
                rw [hsum_a, hsum_y, TensorProduct.sum_tmul, ← Finset.sum_attach]
                refine Finset.sum_congr rfl fun b' _ ↦ ?_
                have hb' : BS.bRight b'.1 = F.vL c.1 :=
                  BS.repr_right_eq_of_mul_idem ha (Finsupp.mem_support_iff.mp b'.2)
                rw [map_smul, LinearMap.smul_apply, map_smul, ← TensorProduct.smul_tmul',
                  TensorProduct.tmul_sum]
                conv_lhs => rw [← Finsupp.sum_single y, Finsupp.sum, map_sum, map_sum,
                  ← Finset.sum_attach (s := y.support)]
                congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
                rcases z with ⟨⟨u', v', rest'⟩, hz⟩
                have hu' := hyv ⟨u', v', rest'⟩ hz; have hr' := hy ⟨u', v', rest'⟩ hz
                subst hu'
                rw [show Finsupp.single ⟨F.vR c.1, v', rest'⟩ (y ⟨F.vR c.1, v', rest'⟩) =
                      y ⟨F.vR c.1, v', rest'⟩ • freeExtOfWord BS F ⟨F.vR c.1, v', rest'⟩ by
                        simp [freeExtOfWord],
                  map_smul, map_smul, TensorProduct.tmul_smul,
                  ← freeExtOfWord_cons_eq b'.1 c.1 hb' rest',
                  hproj_cons c b'.1 c.1 hb' rest' hr', dif_pos rfl]
              · refine Finset.sum_eq_zero fun b' hb' ↦ ?_
                have hbr : BS.bRight b' = F.vL i :=
                  BS.repr_right_eq_of_mul_idem ha (Finsupp.mem_support_iff.mp hb')
                rw [map_smul, LinearMap.smul_apply, map_smul]
                refine smul_eq_zero_of_right _ ?_
                rw [← Finsupp.sum_single y, Finsupp.sum, map_sum, map_sum]
                refine Finset.sum_eq_zero fun z hz ↦ ?_
                rcases z with ⟨u', v', rest'⟩
                have hu' := hyv ⟨u', v', rest'⟩ hz; have hr' := hy ⟨u', v', rest'⟩ hz
                subst hu'
                rw [show Finsupp.single ⟨F.vR i, v', rest'⟩ (y ⟨F.vR i, v', rest'⟩) =
                      y ⟨F.vR i, v', rest'⟩ • freeExtOfWord BS F ⟨F.vR i, v', rest'⟩ by
                        simp [freeExtOfWord],
                  map_smul, map_smul, ← freeExtOfWord_cons_eq b' i hbr rest',
                  hproj_cons c b' i hbr rest' hr', dif_neg hi, smul_zero]
            have hle_r : ∀ z ∈ (freeExtD BS F (freeExtOfWord BS F ⟨F.vR i, v, rest⟩)).support,
                z.weight wt ≤ K + 1 - (wt i + 1) :=
              support_freeExtD_weight_le hwt (fun z hz ↦ by
                rw [support_ofWord_eq _ z hz]; exact hrw.le)
            have hwt_r : wtProj wt (K + 1) (freeExtConsS BS F i (BS.basis b)
                (freeExtD BS F (freeExtOfWord BS F ⟨F.vR i, v, rest⟩))) =
                freeExtConsS BS F i (BS.basis b)
                  (wtProj wt (K + 1 - (wt i + 1))
                    (freeExtD BS F (freeExtOfWord BS F ⟨F.vR i, v, rest⟩))) := by
              have hrem : wtProj wt (K + 1) (freeExtConsS BS F i (BS.basis b)
                  (freeExtD BS F (freeExtOfWord BS F ⟨F.vR i, v, rest⟩) -
                    wtProj wt (K + 1 - (wt i + 1))
                      (freeExtD BS F (freeExtOfWord BS F ⟨F.vR i, v, rest⟩)))) = 0 :=
                wtProj_eq_zero fun z hz ↦ Nat.ne_of_lt
                  (support_freeExtConsS_weight (P := (· < K + 1)) i (BS.basis b) (fun w' hw' ↦ by
                    have := support_sub_wtProj_lt hle_r w' hw'
                    change wt i + 1 + rest.weight wt = K + 1 at hwk; omega) z hz)
              rw [map_sub, map_sub, sub_eq_zero] at hrem
              exact hrem.trans (wtProj_eq_self (support_freeExtConsS_weight (P := (· = K + 1))
                i (BS.basis b) fun w' hw' ↦ by
                  rw [support_wtProj wt _ _ w' hw']
                  change wt i + 1 + rest.weight wt = K + 1 at hwk; omega))
            have hdv : ∀ z ∈ (wtProj wt (K + 1 - (wt i + 1))
                (freeExtD BS F (freeExtOfWord BS F ⟨F.vR i, v, rest⟩))).support, z.1 = F.vR i := by
              intro z hz
              rw [Finsupp.mem_support_iff, wtProj_apply_eq] at hz
              split_ifs at hz with hzw
              · rw [freeExtD_ofWord] at hz
                exact freeExtDWord_support_leftV BS F rest z (Finsupp.mem_support_iff.mpr hz)
              · exact absurd rfl hz
            have hdb_r : S.d (BS.basis b) * BS.idem (F.vL i) = S.d (BS.basis b) := by
              rw [← BS.d_mul_idem, ← hb, BS.basis_right]
            change projL c (wtProj wt (K + 1) (freeExtD BS F _)) = _
            rw [hproj_cons c b i hb rest hrw]
            conv_lhs => rw [freeExtOfWord_cons_eq b i hb rest]
            change projL c (wtProj wt (K + 1)
              (freeExtD BS F (freeExtConsS BS F i (BS.basis b)
                (freeExtOfWord BS F ⟨F.vR i, v, rest⟩)))) = _
            have hcons_d' : freeExtD BS F (freeExtConsS BS F i (BS.basis b)
                (freeExtOfWord BS F ⟨F.vR i, v, rest⟩)) =
              freeExtConsS BS F i (S.d (BS.basis b)) (freeExtOfWord BS F ⟨F.vR i, v, rest⟩) +
              ((BS.bDeg b).negOnePow : ℤ) • freeExtMulLin BS F
                (freeExtMulLeftS BS F (BS.basis b) (freeExtGenBoundary BS F i))
                (freeExtOfWord BS F ⟨F.vR i, v, rest⟩) +
              ((BS.bDeg b + F.K.deg i).negOnePow : ℤ) • freeExtConsS BS F i (BS.basis b)
                (freeExtD BS F (freeExtOfWord BS F ⟨F.vR i, v, rest⟩)) := by
              rw [hcons_d, freeExtOfS_mul_eq]; rfl
            rw [hcons_d', map_add (wtProj wt (K + 1)), map_add (wtProj wt (K + 1)),
              map_zsmul (wtProj wt (K + 1)), map_zsmul (wtProj wt (K + 1)), hmid, smul_zero,
              add_zero,
              wtProj_eq_self (support_freeExtConsS_weight (P := (· = K + 1)) i (S.d (BS.basis b))
                fun z hz ↦ by rw [support_ofWord_eq _ z hz]; exact hwk),
              hwt_r, map_add, map_zsmul,
              hp_consS (S.d (BS.basis b)) hdb_r _ (fun z hz ↦ by
                rw [support_ofWord_eq _ z hz]; exact hrw) (fun z hz ↦ by
                rw [support_ofWord_eq _ z hz]),
              hp_consS (BS.basis b) (by rw [← hb, BS.basis_right]) _ (support_wtProj wt _ _) hdv]
            dsimp only; split_ifs with hi
            · subst hi
              have hd_t := dgExtDifferential_tmul (L c.1)
                ((wtMod BS F wt hwt (K + 1 - (wt c.1 + 1))).shift (-F.K.deg c.1))
                (BS.bDeg b) ⟨⟨BS.basis b, by change BS.basis b * BS.idem (F.vL c.1) = BS.basis b
                                             rw [← hb, BS.basis_right]⟩, BS.basis_mem b⟩
                ⟨freeExtOfWord BS F ⟨F.vR c.1, v, rest⟩, mem_wtSub_iff.mpr fun z hz ↦ by
                  rw [support_ofWord_eq _ z hz]; exact hrw⟩
              change _ = (stepMod c).d _
              erw [hd_t]
              congr 1
              change _ = ((BS.bDeg b).negOnePow : ℤ) • _ ⊗ₜ[R]
                (((-F.K.deg c.1).negOnePow : ℤ) •
                  (⟨wtProj wt (K + 1 - (wt c.1 + 1)) (freeExtD BS F
                    (freeExtOfWord BS F ⟨F.vR c.1, v, rest⟩)), _⟩ :
                    wtSub BS F wt (K + 1 - (wt c.1 + 1))))
              rw [TensorProduct.tmul_smul, smul_smul, fte_negOnePow_neg, ← fte_negOnePow_add]
            · simp }
    refine kProj_pi stepMod hstep incl proj fun (x : wtSub BS F wt (K + 1)) ↦ Subtype.ext ?_
    rcases x with ⟨x, hx⟩
    change (∑ c : κ, (incl c).toFun (projL c x)).1 = x
    have hcoe : (∑ c : κ, (incl c).toFun (projL c x) : wtSub BS F wt (K + 1)).1 =
        ∑ c : κ, ((incl c).toFun (projL c x)).1 := Submodule.coe_sum (wtSub BS F wt (K + 1)) _ _
    rw [hcoe, ← Finsupp.sum_single x, Finsupp.sum]
    simp only [map_sum]
    rw [show (∑ c : κ, ((∑ a ∈ x.support, (incl c).toFun (projL c (Finsupp.single a (x a)))) :
          wtSub BS F wt (K + 1)).1) =
        ∑ c : κ, ∑ a ∈ x.support, ((incl c).toFun (projL c (Finsupp.single a (x a)))).1 from
      Finset.sum_congr rfl fun c _ ↦ Submodule.coe_sum (wtSub BS F wt (K + 1)) _ _]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord]]
    simp only [map_smul, SetLike.val_smul, ← Finset.smul_sum]
    congr 1
    have hwk := mem_wtSub_iff.mp hx w hw
    rcases w with ⟨u, v, ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
    · exfalso; change (0 : ℕ) = K + 1 at hwk; omega
    · have hi_le : wt i + 1 ≤ K + 1 := by change wt i + 1 + rest.weight wt = K + 1 at hwk; omega
      have hrw : rest.weight wt = K + 1 - (wt i + 1) := by
        change wt i + 1 + rest.weight wt = K + 1 at hwk; omega
      rw [Finset.sum_eq_single (⟨i, hi_le⟩ : κ)]
      · rw [hproj_cons ⟨i, hi_le⟩ b i hb rest hrw, dite_eq_left rfl, SetLike.val_smul]
        congr 1
        exact (freeExtOfWord_cons_eq b i hb rest).symm
      · intro c _ hci
        rw [hproj_cons c b i hb rest hrw, dite_eq_right (fun h ↦ hci (Subtype.ext h.symm)),
          map_zero, smul_zero, ZeroMemClass.coe_zero]
      · simp

/-- Step homotopy killing a chain map `f : T|_S ⟶ N` on exact weight `K` when `f` vanishes on
weights `< K`. -/
private theorem exists_wtStep_homotopy (BS : GradedVertexBasis S n β)
    (hS : kProj (groundDGA R) (restrictScalars (baseHom S) (regularModule S)))
    (F : FreeExtData S BS.idem ι) (wt : ι → ℕ)
    (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i)
    {N : DifferentialGradedModule.{0, 0, 0} S} (hN : N.toCochainComplex.Acyclic)
    (K : ℕ) (f : restrictScalars (freeExtIncl BS F) (regularModule (freeExtDGA BS F)) ⟶ N)
    (hf : ∀ x : ExtCarrier BS F, (∀ w ∈ x.support, w.weight wt < K) → f.toFun x = 0) :
    ∃ s : ExtCarrier BS F →ₗ[R] N.M,
      (∀ (x : ExtCarrier BS F) (a : S.A),
        s (freeExtMulLin BS F x (freeExtOfS BS F a)) = op a • s x) ∧
      (∀ w : ExtIdx BS F, w.weight wt ≠ K → s (freeExtOfWord BS F w) = 0) ∧
      (∀ m x, x ∈ freeExtGrading BS F m → s x ∈ N.grading (m - 1)) ∧
      ∀ x : ExtCarrier BS F, (∀ w ∈ x.support, w.weight wt ≤ K) →
        f.toFun x = N.d (s x) + s (freeExtD BS F x) := by
  let fK : wtMod BS F wt hwt K ⟶ N :=
    { toFun := f.toFun.comp (wtSub BS F wt K).subtype
      map_smul := fun (x : wtSub BS F wt K) a ↦ f.map_smul x.1 a
      map_grading := fun m (x : wtSub BS F wt K) hx ↦ f.map_grading m x.1 hx
      map_d := LinearMap.ext fun (x : wtSub BS F wt K) ↦ by
        change f.toFun (wtProj wt K (freeExtD BS F x.1)) = N.d (f.toFun x.1)
        have hle := support_freeExtD_weight_le hwt (fun w hw ↦ (mem_wtSub_iff.mp x.2 w hw).le)
        have h0 := hf _ (support_sub_wtProj_lt hle)
        rw [map_sub, sub_eq_zero] at h0
        rw [← h0]; exact LinearMap.congr_fun f.map_d x.1 }
  obtain ⟨t, ht_mem, ht_eq⟩ := (General.isNullHomotopic_iff_homotopic_zero fK).mpr
      ((General.leftOrthogonal_acyclic_iff _).mp (kProj_wtMod BS hS F wt hwt K) N hN fK)
  let mkK (x : ExtCarrier BS F) : (wtMod BS F wt hwt K).M :=
    ⟨wtProj wt K x, wtProj_eq_self (support_wtProj wt K x)⟩
  let s : ExtCarrier BS F →ₗ[R] N.M :=
    { toFun := fun x ↦ t (mkK x)
      map_add' := fun x y ↦ by
        have : mkK (x + y) = mkK x + mkK y := Subtype.ext (map_add _ x y)
        rw [this, t.map_add]
      map_smul' := fun r x ↦ by
        have : mkK (r • x) = op (algebraMap R S.A r) • mkK x := Subtype.ext (by
          change wtProj wt K (r • x) =
            freeExtMulLin BS F (wtProj wt K x) (freeExtOfS BS F (algebraMap R S.A r))
          rw [Algebra.algebraMap_eq_smul_one, map_smul (freeExtOfS BS F),
            map_smul (freeExtMulLin BS F _), freeExtMulLin_one_right, map_smul])
        rw [this, t.map_smul, op_algebraMap_smul]; rfl }
  refine ⟨s, fun x a ↦ ?_, fun w hw ↦ ?_,
    fun m x hx ↦ ht_mem m (mkK x) (wtProj_mem_grading wt K hx), fun x hx ↦ ?_⟩
  · have : mkK (freeExtMulLin BS F x (freeExtOfS BS F a)) = op a • mkK x :=
      Subtype.ext (wtProj_mul_ofS wt K x a)
    exact (congrArg t this).trans (t.map_smul (op a) (mkK x))
  · have : mkK (freeExtOfWord BS F w) = 0 :=
      Subtype.ext (by change wtProj wt K (freeExtOfWord BS F w) = 0
                      rw [wtProj_ofWord, ite_eq_right hw])
    exact (congrArg t this).trans t.map_zero
  · have hrem : f.toFun (x - wtProj wt K x) = 0 := hf _ (support_sub_wtProj_lt hx)
    rw [map_sub, sub_eq_zero] at hrem
    have hrem_d : wtProj wt K (freeExtD BS F (x - wtProj wt K x)) = 0 :=
      wtProj_eq_zero fun w hw ↦
        Nat.ne_of_lt (support_freeExtD_weight_lt hwt (support_sub_wtProj_lt hx) w hw)
    rw [map_sub, map_sub, sub_eq_zero] at hrem_d
    rw [hrem]
    have ht := ht_eq (mkK x)
    have ht' : f.toFun (wtProj wt K x) = N.d (s x) +
        t ⟨wtProj wt K (freeExtD BS F (wtProj wt K x)),
          wtProj_eq_self (support_wtProj wt K _)⟩ := ht
    rw [ht']
    congr 1; exact congrArg t (Subtype.ext hrem_d.symm)

private def fteNextHom {BS : GradedVertexBasis S n β} {F : FreeExtData S BS.idem ι}
    {N : DifferentialGradedModule.{0, 0, 0} S}
    (f : restrictScalars (freeExtIncl BS F) (regularModule (freeExtDGA BS F)) ⟶ N)
    (s : ExtCarrier BS F →ₗ[R] N.M)
    (hs_smul : ∀ (x : ExtCarrier BS F) (a : S.A),
      s (freeExtMulLin BS F x (freeExtOfS BS F a)) = op a • s x)
    (hs_mem : ∀ m x, x ∈ freeExtGrading BS F m → s x ∈ N.grading (m - 1)) :
    restrictScalars (freeExtIncl BS F) (regularModule (freeExtDGA BS F)) ⟶ N :=
  letI := freeExtDecomposition BS F
  let fL : ExtCarrier BS F →ₗ[R] N.M := f.toFun
  { toFun := fL - (N.d.comp s + s.comp (freeExtD BS F))
    map_smul := fun (x : ExtCarrier BS F) a ↦ by
      change fL (freeExtMulLin BS F x (freeExtOfS BS F a)) -
          (N.d (s (freeExtMulLin BS F x (freeExtOfS BS F a))) +
            s (freeExtD BS F (freeExtMulLin BS F x (freeExtOfS BS F a)))) =
        op a • (fL x - (N.d (s x) + s (freeExtD BS F x)))
      have hfm : fL (freeExtMulLin BS F x (freeExtOfS BS F a)) = op a • fL x := f.map_smul x a
      rw [hfm, hs_smul, smul_sub, smul_add]; clear hfm; congr 1
      induction x using DirectSum.Decomposition.inductionOn (freeExtGrading BS F) with
      | zero =>
        change N.d (op a • s 0) + s (freeExtD BS F (freeExtMulLin BS F 0 (freeExtOfS BS F a))) =
          op a • N.d (s 0) + op a • s (freeExtD BS F 0)
        simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
      | add x₁ x₂ h₁ h₂ =>
        simp only [map_add, LinearMap.add_apply, smul_add]
        calc _ = (N.d (op a • s x₁) + s (freeExtD BS F (freeExtMulLin BS F x₁ (freeExtOfS BS F a)))) +
              (N.d (op a • s x₂) + s (freeExtD BS F (freeExtMulLin BS F x₂ (freeExtOfS BS F a)))) := by abel
          _ = _ := by rw [h₁, h₂]; abel
      | @homogeneous m x =>
        induction a using DirectSum.Decomposition.inductionOn S.grading with
        | zero =>
          change N.d (op 0 • s x.1) + s (freeExtD BS F (freeExtMulLin BS F x.1 (freeExtOfS BS F 0))) =
            op 0 • N.d (s x.1) + op 0 • s (freeExtD BS F x.1)
          simp only [map_zero, MulOpposite.op_zero, zero_smul, add_zero]
        | add a₁ a₂ h₁ h₂ =>
          simp only [map_add, MulOpposite.op_add, add_smul]
          calc _ = (N.d (op a₁ • s x.1) + s (freeExtD BS F (freeExtMulLin BS F x.1 (freeExtOfS BS F a₁)))) +
                (N.d (op a₂ • s x.1) + s (freeExtD BS F (freeExtMulLin BS F x.1 (freeExtOfS BS F a₂)))) := by abel
            _ = _ := by rw [h₁, h₂]; abel
        | @homogeneous p a =>
          have hl := freeExtD_leibniz BS F m p x.1 (freeExtOfS BS F a.1) x.2 (freeExtOfS_mem a.2)
          change freeExtD BS F (freeExtMulLin BS F x.1 (freeExtOfS BS F a.1)) =
            freeExtMulLin BS F (freeExtD BS F x.1) (freeExtOfS BS F a.1) +
              (m.negOnePow : ℤ) • freeExtMulLin BS F x.1 (freeExtD BS F (freeExtOfS BS F a.1)) at hl
          rw [hl, map_add, map_zsmul, freeExtD_ofS, hs_smul, hs_smul,
            N.leibniz (m - 1) p (s x.1) a.1 (hs_mem m x.1 x.2) a.2, fte_negOnePow_sub_one,
            neg_smul]
          abel
    map_grading := fun m (x : ExtCarrier BS F) hx ↦
      Submodule.sub_mem _ (f.map_grading m x hx) (Submodule.add_mem _
        (N.mem_grading_congr (by omega) (N.d_mem _ _ (hs_mem m x hx)))
        (N.mem_grading_congr (by omega) (hs_mem (m + 1) _ (freeExtD_mem BS F m x hx))))
    map_d := LinearMap.ext fun (x : ExtCarrier BS F) ↦ by
      change fL (freeExtD BS F x) -
          (N.d (s (freeExtD BS F x)) + s (freeExtD BS F (freeExtD BS F x))) =
        N.d (fL x - (N.d (s x) + s (freeExtD BS F x)))
      rw [show freeExtD BS F (freeExtD BS F x) = 0 from
          LinearMap.congr_fun (freeExtD_comp_d BS F) x,
        show fL (freeExtD BS F x) = N.d (fL x) from LinearMap.congr_fun f.map_d x,
        map_zero, add_zero, map_sub, map_add,
        show N.d (N.d (s x)) = 0 from LinearMap.congr_fun N.d_comp_d _, zero_add] }

/-- **`freeExtDGA BS F` restricted to `S` is homotopically projective** whenever `S` is homotopically
projective over `groundDGA R` and `F.K.δ` strictly lowers a weight `wt : ι → ℕ`. -/
theorem leftOrthogonal_restrictScalars_freeExt (BS : GradedVertexBasis S n β)
    (hS : kProj (groundDGA R) (restrictScalars (baseHom S) (regularModule S)))
    (F : FreeExtData S BS.idem ι) (wt : ι → ℕ)
    (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) :
    kProj S (restrictScalars (freeExtIncl BS F) (regularModule (freeExtDGA BS F))) := by
  let Tmod := restrictScalars (freeExtIncl BS F) (regularModule (freeExtDGA BS F))
  refine (General.leftOrthogonal_acyclic_iff _).2 fun N hN g ↦ ?_
  let State (K : ℕ) :=
    { f : Tmod ⟶ N //
      ∀ x : ExtCarrier BS F, (∀ w ∈ x.support, w.weight wt < K) → f.toFun x = 0 }
  let seq : ∀ K, State K := fun K ↦ Nat.rec
    ⟨g, fun x hx ↦ by
      have hx0 : x = 0 := Finsupp.support_eq_empty.mp
        (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ Nat.not_lt_zero _ (hx w hw))
      change g.toFun x = 0; rw [hx0]; exact g.toFun.map_zero⟩
    (fun K st ↦
      let h := exists_wtStep_homotopy BS hS F wt hwt hN K st.1 st.2
      ⟨fteNextHom st.1 h.choose h.choose_spec.1 h.choose_spec.2.2.1, fun x hx ↦
        sub_eq_zero.mpr (h.choose_spec.2.2.2 x (fun w hw ↦ Nat.le_of_lt_succ (hx w hw)))⟩) K
  let hstep (K : ℕ) := exists_wtStep_homotopy BS hS F wt hwt hN K (seq K).1 (seq K).2
  let sk (K : ℕ) : ExtCarrier BS F →ₗ[R] N.M := (hstep K).choose
  let HL : ExtCarrier BS F →ₗ[R] N.M :=
    freeExtLiftWord BS F fun w ↦ sk (w.weight wt) (freeExtOfWord BS F w)
  have hHL_sum : ∀ (K : ℕ) (x : ExtCarrier BS F), (∀ w ∈ x.support, w.weight wt ≤ K) →
      HL x = ∑ j ∈ Finset.range (K + 1), sk j x := by
    intro K x hx
    rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord],
      map_smul, freeExtLiftWord_ofWord]
    simp_rw [map_smul, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_eq_single (w.weight wt)]
    · intro j _ hj; exact (hstep j).choose_spec.2.1 w (Ne.symm hj)
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hx w hw))) hm
  let H : Tmod.M →ₗ[S.Aᵐᵒᵖ] N.M :=
    { toFun := fun (x : ExtCarrier BS F) ↦ HL x
      map_add' := fun (x y : ExtCarrier BS F) ↦ HL.map_add x y
      map_smul' := fun a (x : ExtCarrier BS F) ↦ by
        set K := x.support.sup (ExtIdx.weight wt)
        have hK : ∀ w ∈ x.support, w.weight wt ≤ K := fun w hw ↦ Finset.le_sup hw
        have hxa : ∀ z ∈ (freeExtMulLin BS F x (freeExtOfS BS F a.unop)).support, z.weight wt ≤ K :=
          support_freeExtMulLin_ofS_right (P := (· ≤ K)) hK a.unop
        change HL (freeExtMulLin BS F x (freeExtOfS BS F a.unop)) = a • HL x
        rw [hHL_sum K _ hxa, hHL_sum K x hK, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ (hstep j).choose_spec.1 x a.unop }
  refine (General.isNullHomotopic_iff_homotopic_zero g).mp ⟨H, fun m (x : ExtCarrier BS F) hx ↦ ?_,
    fun (x : ExtCarrier BS F) ↦ ?_⟩
  · exact (show HL x ∈ N.grading (m - 1) from by
      rw [hHL_sum (x.support.sup (ExtIdx.weight wt)) x (fun w hw ↦ Finset.le_sup hw)]
      exact Submodule.sum_mem _ fun j _ ↦ (hstep j).choose_spec.2.2.1 m x hx)
  · set K := x.support.sup (ExtIdx.weight wt)
    have hK : ∀ w ∈ x.support, w.weight wt ≤ K := fun w hw ↦ Finset.le_sup hw
    have hKd := support_freeExtD_weight_le hwt hK
    have hsum_t : ∀ M, (seq M).1.toFun x + ∑ j ∈ Finset.range M,
        (N.d (sk j x) + sk j (freeExtD BS F x)) = g.toFun x := by
      intro M; induction M with
      | zero => simp [seq]; rfl
      | succ M ih =>
        rw [Finset.sum_range_succ]
        change ((seq M).1.toFun x - (N.d (sk M x) + sk M (freeExtD BS F x))) +
            (∑ j ∈ Finset.range M, (N.d (sk j x) + sk j (freeExtD BS F x)) +
              (N.d (sk M x) + sk M (freeExtD BS F x))) = g.toFun x
        calc _ = (seq M).1.toFun x + ∑ j ∈ Finset.range M,
              (N.d (sk j x) + sk j (freeExtD BS F x)) := by abel
          _ = g.toFun x := ih
    have h0 : (seq (K + 1)).1.toFun x = 0 :=
      (seq (K + 1)).2 x (fun w hw ↦ Nat.lt_succ_of_le (hK w hw))
    change g.toFun x = N.d (HL x) + HL (freeExtD BS F x)
    rw [← hsum_t (K + 1), h0, zero_add, hHL_sum K x hK, hHL_sum K _ hKd, map_sum,
      Finset.sum_add_distrib]

/-- `freeExtDGA BS F` preserves homotopical projectivity over `groundDGA R`. -/
theorem kProj_ground_freeExt (BS : GradedVertexBasis S n β)
    (hS : kProj (groundDGA R) (restrictScalars (baseHom S) (regularModule S)))
    (F : FreeExtData S BS.idem ι) (wt : ι → ℕ)
    (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) :
    kProj (groundDGA R)
      (restrictScalars (baseHom (freeExtDGA BS F)) (regularModule (freeExtDGA BS F))) := by
  let e : restrictScalars (baseHom S)
        (restrictScalars (freeExtIncl BS F) (regularModule (freeExtDGA BS F))) ≅
      restrictScalars (baseHom (freeExtDGA BS F)) (regularModule (freeExtDGA BS F)) :=
    { hom :=
        { toFun := LinearMap.id
          map_smul := fun x r ↦ by
            let xT : (freeExtDGA BS F).A := x
            change xT * (freeExtIncl BS F).toAlgebraHom (algebraMap R S.A (show R from r)) =
              xT * algebraMap R (freeExtDGA BS F).A (show R from r)
            rw [AlgHom.commutes]
          map_grading := fun _ _ hx ↦ hx
          map_d := rfl }
      inv :=
        { toFun := LinearMap.id
          map_smul := fun x r ↦ by
            let xT : (freeExtDGA BS F).A := x
            change xT * algebraMap R (freeExtDGA BS F).A (show R from r) =
              xT * (freeExtIncl BS F).toAlgebraHom (algebraMap R S.A (show R from r))
            rw [AlgHom.commutes]
          map_grading := fun _ _ hx ↦ hx
          map_d := rfl } }
  exact (acyclic' (groundDGA R)).leftOrthogonal.prop_of_iso ((toHomotopyCategory _).mapIso e)
    (kProj_restrict (baseHom S) hS (leftOrthogonal_restrictScalars_freeExt BS hS F wt hwt))

end FreeExtKProj

end IntegralARC.Kernel
