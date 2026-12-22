/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.ExtendGraphUnique
public import IntegralARC.Kernel.TwistedPairKernelFwd
public import IntegralARC.Kernel.MatrixMorita
public import IntegralARC.Kernel.TensorQuasiIso
public import IntegralARC.Kernel.StrictUnit
public import IntegralARC.Kernel.AntiLocalization
public import StacksFrontier.Algebra.DifferentialGraded.Module.BaseChangePlainComparison
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleRestrictLeft
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorFlip
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorAssocIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorRegularRight
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorBimoduleMap

/-! # Core extension theorems for `crossingSuccHomOf` (Step 3 of Proposition 4.8)

Over an arbitrary commutative ring `R`, provides reusable infrastructure for passing from
`psSuccBim R : Bimodule (psShuffleV R) (psShuffleU R)` to the twisted-extension bimodule
`M_B := TwistEnd.bimodule (crossingSuccDataU R) (crossingSuccHomOf L)` for any
`L : CrossingKLift R`:

1. `crossingGraphMod_unique_of_restrict` (re-exported from `IntegralARC.Crossing.ExtendGraphUnique`).
2. `TwistRow` internal-Hom presentation of `TwistEnd.bimodule T ρ` into any right DG module `N`,
   pushforward tensor isomorphism `twistColPushTensorIso`, and `crossingSuccBim_isIso_counit`.
3. Word-length filtration (`extWordLen`, `IsLen1Lift`, `crossingSuccGr1Map`, `IsWordLen1QI`),
   `crossingSucc_leftIdemCut_iso`, and `crossingSuccHomOf_bijective_cohomology`.
4. `crossingSucc_hLeftCorner_of_twistCol`, discharging the `hLeftCorner` hypothesis of
   `pairKernel_of_twisted_equiv_fwd` from a finite strictly weighted `TwistCol` model on
   `oppAlgebra (psShuffleV R)`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Kernel IntegralARC.Lift
  IntegralARC.Line IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
  IntegralARC.WindowLift
open scoped BigOperators DirectSum TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

set_option backward.isDefEq.respectTransparency false

/-! ## Section 0: DGA cohomology vs derived-category isomorphisms -/

section CohomologyBridge

variable {R : Type} [CommRing R]

private def dgaHomToRegMod {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B) :
    regularModule A ⟶ restrictScalars φ (regularModule B) where
  toFun := φ.toAlgebraHom.toLinearMap
  map_smul a b := by
    change φ.toAlgebraHom ((show A.A from a) * b) = φ.toAlgebraHom (show A.A from a) * φ.toAlgebraHom b
    exact map_mul φ.toAlgebraHom _ _
  map_grading n a ha := φ.map_grading n a ha
  map_d := LinearMap.ext fun a ↦ φ.map_d a

private lemma isIso_dgaHomToRegMod_of_bijective {A B : DifferentialGradedAlgebra.{0, 0} R}
    (φ : A.Hom B) (hφ : ∀ m : ℤ, Function.Bijective (φ.cohomologyMap m)) :
    QuasiIso ((forgetToCochainComplex A).map (dgaHomToRegMod φ)) := by
  refine DifferentialGradedModule.quasiIso_of_isQuasiIsomorphism (dgaHomToRegMod φ) fun m ↦ ⟨?_, ?_⟩
  · intro b hb hdb
    obtain ⟨c, hc⟩ := (hφ m).2 (Quotient.mk _ ⟨⟨b, hb⟩, hdb⟩)
    obtain ⟨⟨⟨a, ha⟩, hda⟩, rfl⟩ := Quotient.exists_rep c
    rw [Hom.cohomologyMap_mk, Cohomology.mk_eq_mk_iff B m] at hc
    obtain ⟨z, hz⟩ := hc
    let b' : B.A := b
    let z' : B.A := -z.1
    refine ⟨a, ha, hda, (z' : (restrictScalars φ (regularModule B)).M), neg_mem z.property, ?_⟩
    rw [Hom.cocycleMap_val] at hz
    change B.d (-z.1) = b' - φ.toAlgebraHom a
    rw [map_neg, ← hz, neg_sub]
  · intro a ha hda ⟨z, hz, hdz⟩
    have hmk : φ.cohomologyMap m (Quotient.mk _ ⟨⟨a, ha⟩, hda⟩) =
        φ.cohomologyMap m (Quotient.mk _ ⟨⟨0, Submodule.zero_mem _⟩, map_zero _⟩) := by
      rw [Hom.cohomologyMap_mk, Hom.cohomologyMap_mk, Cohomology.mk_eq_mk_iff B m]
      refine ⟨⟨z, hz⟩, ?_⟩
      rw [Hom.cocycleMap_val, Hom.cocycleMap_val]
      have hdz' : B.d (z : B.A) = φ.toAlgebraHom a := hdz
      change φ.toAlgebraHom a - φ.toAlgebraHom 0 = B.d (z : B.A)
      rw [map_zero, sub_zero, hdz']
    have heq := (hφ m).1 hmk
    rw [Cohomology.mk_eq_mk_iff A m] at heq
    obtain ⟨w, hw⟩ := heq
    exact ⟨w.1, w.2, by simpa using hw.symm⟩

private lemma bijective_cohomologyMap_of_isIso_reg {A B : DifferentialGradedAlgebra.{0, 0} R}
    (φ : A.Hom B)
    (hφ : IsIso ((toDerivedCategory' A).map (dgaHomToRegMod φ))) (m : ℤ) :
    Function.Bijective (φ.cohomologyMap m) := by
  have hqi : QuasiIso ((forgetToCochainComplex A).map (dgaHomToRegMod φ)) :=
    (isIso_q_map_toHomotopyCategory_map_iff A (dgaHomToRegMod φ)).mp hφ
  obtain ⟨hsurj, hinj⟩ :=
    DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso (dgaHomToRegMod φ) hqi m
  constructor
  · refine Quotient.ind₂ fun a b hab ↦ ?_
    rw [Hom.cohomologyMap_mk, Hom.cohomologyMap_mk, Cohomology.mk_eq_mk_iff B m] at hab
    obtain ⟨c, hc⟩ := hab
    obtain ⟨z, hz, hdz⟩ := hinj ((a.val : A.A) - b.val) (sub_mem a.val.property b.val.property)
      (by rw [map_sub, show A.d a.val.1 = 0 from a.property, show A.d b.val.1 = 0 from b.property, sub_self])
      ⟨c.1, c.2, by
        rw [Hom.cocycleMap_val, Hom.cocycleMap_val] at hc
        change B.d (c.1 : B.A) = φ.toAlgebraHom ((a.val : A.A) - b.val)
        rw [map_sub, ← hc]⟩
    rw [Cohomology.mk_eq_mk_iff A m]; exact ⟨⟨z, hz⟩, hdz.symm⟩
  · refine Quotient.ind fun b ↦ ?_
    obtain ⟨a, ha, hda, z, hz, hdz⟩ := hsurj b.val.1 b.val.2 b.property
    refine ⟨Quotient.mk _ ⟨⟨a, ha⟩, hda⟩, ?_⟩
    rw [Hom.cohomologyMap_mk, Cohomology.mk_eq_mk_iff B m]
    exact ⟨⟨-z, neg_mem hz⟩, by rw [Hom.cocycleMap_val, map_neg]; change φ.toAlgebraHom a - b.val.1 = -(B.d z); rw [show B.d z = b.val.1 - φ.toAlgebraHom a from hdz, neg_sub]⟩

end CohomologyBridge

/-! ## Section 1: Internal Hom of `TwistEnd.bimodule`, pushforward tensor, and counit -/

section TwistRowHom

variable {R : Type} [CommRing R]

def twistRowSub {B : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α]
    (T : TwistCol.Data B α) (N : DifferentialGradedModule.{0, 0, 0} B) :
    Submodule R (α → N.M) where
  carrier := { f | ∀ i, op (T.f i) • f i = f i }
  zero_mem' _ := smul_zero _
  add_mem' hf hg i := by simp only [Pi.add_apply, smul_add, hf i, hg i]
  smul_mem' c _ hf i := by simp only [Pi.smul_apply, smul_comm _ c, hf i]

def twistRowGr {B : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α]
    (T : TwistCol.Data B α) (N : DifferentialGradedModule.{0, 0, 0} B) (n : ℤ) :
    Submodule R (twistRowSub T N) where
  carrier := { f | ∀ i, f.1 i ∈ N.grading (n + T.deg i) }
  zero_mem' _ := Submodule.zero_mem _
  add_mem' hf hg i := add_mem (hf i) (hg i)
  smul_mem' c _ hf i := Submodule.smul_mem _ c (hf i)

lemma twistRowGr_isInternal {B : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data B α)
    (N : DifferentialGradedModule.{0, 0, 0} B) :
    DirectSum.IsInternal (twistRowGr T N) := by
  classical
  have hcomp : ∀ (j : α) (d : ℤ) (x : N.M),
      (DirectSum.decompose N.grading (op (T.f j) • x) d : N.M) =
        op (T.f j) • (DirectSum.decompose N.grading x d : N.M) := by
    intro j d x
    induction x using DirectSum.Decomposition.inductionOn N.grading with
    | zero => simp [smul_zero]
    | add _ _ h1 h2 =>
      rw [smul_add, DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply,
        DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add, smul_add, h1, h2]
    | @homogeneous q x =>
      have hqx : op (T.f j) • x.1 ∈ N.grading q := by
        simpa using N.smul_mem q 0 x.1 (T.f j) x.2 (T.f_mem j)
      by_cases hqd : q = d
      · subst hqd
        simp only [DirectSum.decompose_of_mem_same N.grading hqx,
          DirectSum.decompose_of_mem_same N.grading x.2]
      · simp only [DirectSum.decompose_of_mem_ne N.grading hqx hqd,
          DirectSum.decompose_of_mem_ne N.grading x.2 hqd, smul_zero]
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · intro n
    rw [Submodule.disjoint_def]
    intro f hfn hfne
    refine Subtype.ext (funext fun j ↦ ?_)
    have hdisj := DirectSum.Decomposition.isInternal N.grading
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hdisj
    have hd := Submodule.disjoint_def.mp (hdisj.1 (n + T.deg j))
    refine hd (f.1 j) (hfn j) ?_
    let ev : twistRowSub T N →ₗ[R] N.M :=
      { toFun := fun g ↦ g.1 j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hle : (⨆ m, ⨆ (_ : m ≠ n), twistRowGr T N m) ≤
        (⨆ m, ⨆ (_ : m ≠ n + T.deg j), N.grading m).comap ev := by
      refine iSup₂_le fun m hmn g hg ↦ ?_
      exact Submodule.mem_iSup_of_mem (m + T.deg j)
        (Submodule.mem_iSup_of_mem (by omega) (hg j))
    exact hle hfne
  · rw [eq_top_iff]
    intro f _
    let mk (i : α) (d : ℤ) : twistRowSub T N :=
      ⟨Pi.single i (DirectSum.decompose N.grading (f.1 i) d : N.M), fun j ↦ by
        by_cases hji : j = i
        · subst hji; rw [Pi.single_eq_same, ← hcomp, f.2 j]
        · rw [Pi.single_eq_of_ne hji, smul_zero]⟩
    have hmk_mem (i : α) (d : ℤ) : mk i d ∈ twistRowGr T N (d - T.deg i) := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [mk, Pi.single_eq_same]
        exact N.mem_grading_congr (by omega) (DirectSum.decompose N.grading (f.1 j) d).2
      · simp only [mk, Pi.single_eq_of_ne hji]; exact Submodule.zero_mem _
    have hsum : f = ∑ i : α, ∑ d ∈ (DirectSum.decompose N.grading (f.1 i)).support, mk i d := by
      refine Subtype.ext (funext fun j ↦ ?_)
      simp only [Submodule.coe_sum, Finset.sum_apply, mk]
      rw [Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same]
        have h : ∑ d ∈ (DirectSum.decompose N.grading (f.1 j)).support,
            (DirectSum.decompose N.grading (f.1 j) d : N.M) = f.1 j := by
          have := DirectSum.Decomposition.left_inv (ℳ := N.grading) (f.1 j)
          simpa [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] using this
        exact h.symm
      · intro i _ hij; exact Finset.sum_eq_zero fun _ _ ↦ Pi.single_eq_of_ne (Ne.symm hij) _
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun d _ ↦
      Submodule.mem_iSup_of_mem (d - T.deg i) (hmk_mem i d)

lemma dga_mem_congr {B : DifferentialGradedAlgebra.{0, 0} R} {m n : ℤ} {x : B.A}
    (h : m = n) (hx : x ∈ B.grading m) : x ∈ B.grading n := h ▸ hx
def twistRowMod {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data B α) (ρ : A.Hom (TwistEnd.dga T))
    (N : DifferentialGradedModule.{0, 0, 0} B) :
    DifferentialGradedModule.{0, 0, 0} A :=
  let decomp := (twistRowGr_isInternal T N).chooseDecomposition
  let act : Module A.Aᵐᵒᵖ (twistRowSub T N) :=
    { smul := fun a f ↦ ⟨fun i ↦ ∑ j, op (TwistEnd.val T (ρ.toAlgebraHom a.unop) j i) • f.1 j,
        fun i ↦ by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← mul_smul, ← MulOpposite.op_mul, ((ρ.toAlgebraHom a.unop : TwistEnd.Mat T).cut j i).2]⟩
      one_smul := fun f ↦ Subtype.ext (funext fun i ↦ by
        change ∑ j, op (TwistEnd.val T (ρ.toAlgebraHom (1 : A.A)) j i) • f.1 j = f.1 i
        rw [map_one]
        change ∑ j, op (Matrix.diagonal T.f j i) • f.1 j = f.1 i
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Matrix.diagonal_apply_ne _ hj, MulOpposite.op_zero, zero_smul])
          (by simp), Matrix.diagonal_apply_eq, f.2 i])
      mul_smul := fun a b f ↦ Subtype.ext (funext fun i ↦ by
        change ∑ j, op (TwistEnd.val T (ρ.toAlgebraHom (b.unop * a.unop)) j i) • f.1 j =
          ∑ l, op (TwistEnd.val T (ρ.toAlgebraHom a.unop) l i) •
            ∑ j, op (TwistEnd.val T (ρ.toAlgebraHom b.unop) j l) • f.1 j
        rw [map_mul]
        change ∑ j, op (∑ l, TwistEnd.val T (ρ.toAlgebraHom b.unop) j l *
            TwistEnd.val T (ρ.toAlgebraHom a.unop) l i) • f.1 j = _
        simp only [Finset.op_sum, Finset.sum_smul, Finset.smul_sum, MulOpposite.op_mul, mul_smul]
        exact Finset.sum_comm)
      smul_zero := fun _ ↦ Subtype.ext (funext fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ smul_zero _)
      smul_add := fun a f g ↦ Subtype.ext (funext fun i ↦ by
        change ∑ j, op (TwistEnd.val T (ρ.toAlgebraHom a.unop) j i) • (f.1 j + g.1 j) =
          ∑ j, op (TwistEnd.val T (ρ.toAlgebraHom a.unop) j i) • f.1 j +
          ∑ j, op (TwistEnd.val T (ρ.toAlgebraHom a.unop) j i) • g.1 j
        simp only [smul_add, Finset.sum_add_distrib])
      add_smul := fun a b f ↦ Subtype.ext (funext fun i ↦ by
        change ∑ j, op (TwistEnd.val T (ρ.toAlgebraHom (a.unop + b.unop)) j i) • f.1 j = _
        rw [map_add]
        change ∑ j, op (TwistEnd.val T (ρ.toAlgebraHom a.unop) j i +
            TwistEnd.val T (ρ.toAlgebraHom b.unop) j i) • f.1 j = _
        simp only [MulOpposite.op_add, add_smul, Finset.sum_add_distrib]; rfl)
      zero_smul := fun f ↦ Subtype.ext (funext fun i ↦ Finset.sum_eq_zero fun j _ ↦ by
        change op (TwistEnd.val T (ρ.toAlgebraHom (0 : A.A)) j i) • f.1 j = 0
        rw [map_zero]; exact zero_smul _ _) }
  let dFun : twistRowSub T N →ₗ[R] twistRowSub T N :=
    { toFun := fun f ↦
        ⟨fun i ↦ N.d (f.1 i) - ∑ j, ((T.deg j).negOnePow : ℤ) • (op (T.δ j i) • fdParity N (f.1 j)),
         fun i ↦ by
          rw [smul_sub, ← d_op_idem_smul N (T.f_mem i) (T.f_d i), f.2 i, Finset.smul_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [smul_comm _ ((T.deg j).negOnePow : ℤ), ← mul_smul, ← MulOpposite.op_mul, T.δ_right]⟩
      map_add' := fun f g ↦ Subtype.ext (funext fun i ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]; abel)
      map_smul' := fun c f ↦ Subtype.ext (funext fun i ↦ by
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, map_smul, smul_comm _ c,
          Finset.smul_sum, smul_sub, RingHom.id_apply]) }
  have hd_homog : ∀ {n : ℤ} {f : twistRowSub T N}, f ∈ twistRowGr T N n → ∀ i,
      (dFun f).1 i = N.d (f.1 i) - (n.negOnePow : ℤ) • ∑ j, op (T.δ j i) • f.1 j := by
    intro n f hf i
    change N.d (f.1 i) - ∑ j, ((T.deg j).negOnePow : ℤ) • (op (T.δ j i) • fdParity N (f.1 j)) = _
    rw [Finset.smul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fdParity_of_mem N (hf j), smul_comm (op (T.δ j i)) (((n + T.deg j).negOnePow : ℤ)),
      smul_smul, ← fte_negOnePow_add, show T.deg j + (n + T.deg j) = n + 2 * T.deg j by ring,
      fte_negOnePow_add, fte_negOnePow_two_mul, mul_one]
  letI : Module A.Aᵐᵒᵖ (twistRowSub T N) := act
  letI : DirectSum.Decomposition (twistRowGr T N) := decomp
  { M := twistRowSub T N
    rmodule := act
    isScalarTower := ⟨fun c a f ↦ Subtype.ext (funext fun i ↦ by
      change ∑ j, op (TwistEnd.val T (ρ.toAlgebraHom (c • a.unop)) j i) • f.1 j =
        c • ∑ j, op (TwistEnd.val T (ρ.toAlgebraHom a.unop) j i) • f.1 j
      rw [map_smul, Finset.smul_sum]
      change ∑ j, op (c • TwistEnd.val T (ρ.toAlgebraHom a.unop) j i) • f.1 j = _
      exact Finset.sum_congr rfl fun j _ ↦ by rw [MulOpposite.op_smul, smul_assoc])⟩
    grading := twistRowGr T N
    decomposition := decomp
    smul_mem := fun n m f a hf ha i ↦ Submodule.sum_mem _ fun j _ ↦
      N.mem_grading_congr (by omega) (N.smul_mem _ _ _ _ (hf j) (ρ.map_grading m a ha j i))
    d := dFun
    d_mem := fun n f hf i ↦ by
      rw [hd_homog hf i]
      exact sub_mem (N.mem_grading_congr (by omega) (N.d_mem _ _ (hf i)))
        (zsmul_mem (Submodule.sum_mem _ fun j _ ↦
          N.mem_grading_congr (by omega) (N.smul_mem _ _ _ _ (hf j) (T.δ_mem j i))) _)
    d_comp_d := LinearMap.ext fun f ↦ by
      induction f using DirectSum.Decomposition.inductionOn (twistRowGr T N) with
      | zero => simp
      | add _ _ h1 h2 => simp only [LinearMap.comp_apply, map_add, LinearMap.zero_apply] at h1 h2 ⊢; rw [h1, h2, add_zero]
      | @homogeneous n f =>
        refine Subtype.ext (funext fun i ↦ ?_)
        have hdf_mem : dFun f.1 ∈ twistRowGr T N (n + 1) := fun j ↦ by
          rw [hd_homog f.2 j]
          exact sub_mem (N.mem_grading_congr (by omega) (N.d_mem _ _ (f.2 j)))
            (zsmul_mem (Submodule.sum_mem _ fun l _ ↦
              N.mem_grading_congr (by omega) (N.smul_mem _ _ _ _ (f.2 l) (T.δ_mem l j))) _)
        change (dFun (dFun f.1)).1 i = 0
        rw [hd_homog hdf_mem i, hd_homog f.2 i]
        simp only [hd_homog f.2, map_sub, map_zsmul, map_sum,
          show N.d (N.d (f.1.1 i)) = 0 from LinearMap.congr_fun N.d_comp_d _, zero_sub,
          fte_negOnePow_succ, neg_smul, sub_neg_eq_add, Finset.smul_sum, Finset.sum_sub_distrib,
          smul_sub]
        have hleib : ∀ j, N.d (op (T.δ j i) • f.1.1 j) =
            op (T.δ j i) • N.d (f.1.1 j) + ((n + T.deg j).negOnePow : ℤ) • (op (B.d (T.δ j i)) • f.1.1 j) :=
          fun j ↦ N.leibniz (n + T.deg j) _ (f.1.1 j) (T.δ j i) (f.2 j) (T.δ_mem j i)
        simp only [hleib, Finset.sum_add_distrib, smul_add, smul_smul]
        have hsgn1 : ∀ j, (n.negOnePow : ℤ) * ((n + T.deg j).negOnePow : ℤ) =
            ((T.deg j).negOnePow : ℤ) := fun j ↦ by
          rw [← fte_negOnePow_add, show n + (n + T.deg j) = 2 * n + T.deg j by ring,
            fte_negOnePow_add, fte_negOnePow_two_mul, one_mul]
        simp only [hsgn1, smul_comm (op (T.δ _ i)) (n.negOnePow : ℤ), smul_smul,
          fte_negOnePow_sq, one_zsmul, Finset.sum_neg_distrib, ← mul_smul]
        rw [show -(∑ j, (n.negOnePow : ℤ) • (op (T.δ j i) • N.d (f.1.1 j)) +
              ∑ j, ((T.deg j).negOnePow : ℤ) • (op (B.d (T.δ j i)) • f.1.1 j)) -
            (-(∑ j, (n.negOnePow : ℤ) • (op (T.δ j i) • N.d (f.1.1 j))) -
              -(∑ j, ∑ l, (op (T.δ j i) * op (T.δ l j)) • f.1.1 l)) =
            -(∑ j, ((T.deg j).negOnePow : ℤ) • (op (B.d (T.δ j i)) • f.1.1 j) +
              ∑ j, ∑ l, (op (T.δ j i) * op (T.δ l j)) • f.1.1 l) by abel]
        rw [neg_eq_zero]
        have hswap : ∑ j, ∑ l, (op (T.δ j i) * op (T.δ l j)) • f.1.1 l =
            ∑ l, (∑ j, op (T.δ l j * T.δ j i)) • f.1.1 l := by
          simp only [← MulOpposite.op_mul, Finset.sum_smul]
          exact Finset.sum_comm
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hmc := congrArg (fun x ↦ op x • f.1.1 j) (T.mc j i)
        simp only [MulOpposite.op_add, add_smul, Finset.op_sum, MulOpposite.op_smul, smul_assoc,
          MulOpposite.op_zero, zero_smul] at hmc
        rw [add_comm]; exact hmc
    leibniz := fun n m f a hf ha ↦ Subtype.ext (funext fun i ↦ by
      have hfa : act.smul (op a) f ∈ twistRowGr T N (n + m) := fun l ↦ Submodule.sum_mem _ fun j _ ↦
        N.mem_grading_congr (by omega) (N.smul_mem _ _ _ _ (hf j) (ρ.map_grading m a ha j l))
      change (dFun (act.smul (op a) f)).1 i =
        (act.smul (op a) (dFun f)).1 i + (n.negOnePow : ℤ) • (act.smul (op (A.d a)) f).1 i
      rw [hd_homog hfa i]
      change N.d (∑ j, op (TwistEnd.val T (ρ.toAlgebraHom a) j i) • f.1 j) -
          ((n + m).negOnePow : ℤ) • ∑ l, op (T.δ l i) •
            ∑ j, op (TwistEnd.val T (ρ.toAlgebraHom a) j l) • f.1 j =
        ∑ j, op (TwistEnd.val T (ρ.toAlgebraHom a) j i) • (dFun f).1 j +
          (n.negOnePow : ℤ) • ∑ j, op (TwistEnd.val T (ρ.toAlgebraHom (A.d a)) j i) • f.1 j
      rw [map_sum]
      have hda : ρ.toAlgebraHom (A.d a) = TwistEnd.dLin T (ρ.toAlgebraHom a) := ρ.map_d a
      simp only [hd_homog hf, smul_sub, Finset.sum_sub_distrib, hda,
        TwistEnd.val_dLin_homog T (ρ.map_grading m a ha), MulOpposite.op_sub, sub_smul,
        MulOpposite.op_add, add_smul, Finset.op_sum, Finset.sum_smul, Finset.smul_sum,
        MulOpposite.op_smul, smul_assoc, Finset.sum_add_distrib, smul_add]
      have hleib : ∀ j, N.d (op (TwistEnd.val T (ρ.toAlgebraHom a) j i) • f.1 j) =
          op (TwistEnd.val T (ρ.toAlgebraHom a) j i) • N.d (f.1 j) +
          ((n + T.deg j).negOnePow : ℤ) • (op (B.d (TwistEnd.val T (ρ.toAlgebraHom a) j i)) • f.1 j) :=
        fun j ↦ N.leibniz (n + T.deg j) _ (f.1 j) _ (hf j) (ρ.map_grading m a ha j i)
      simp only [hleib, Finset.sum_add_distrib, ← mul_smul, ← MulOpposite.op_mul,
        smul_comm (op (TwistEnd.val T (ρ.toAlgebraHom a) _ _)) (n.negOnePow : ℤ),
        smul_smul, ← fte_negOnePow_add]
      have hs1 : ∑ l, ∑ j, ((n + m).negOnePow : ℤ) •
          (op (TwistEnd.val T (ρ.toAlgebraHom a) j l * T.δ l i) • f.1 j) =
          ∑ j, ∑ l, ((n + m).negOnePow : ℤ) •
          (op (TwistEnd.val T (ρ.toAlgebraHom a) j l * T.δ l i) • f.1 j) := Finset.sum_comm
      have hs2 : ∑ j, ∑ l, (n.negOnePow : ℤ) •
          (op (T.δ l j * TwistEnd.val T (ρ.toAlgebraHom a) j i) • f.1 l) =
          ∑ j, ∑ l, (n.negOnePow : ℤ) •
          (op (T.δ j l * TwistEnd.val T (ρ.toAlgebraHom a) l i) • f.1 j) := Finset.sum_comm
      rw [hs1, hs2]; abel) }

private def twistRowHomData {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data B α) (ρ : A.Hom (TwistEnd.dga T))
    (N : DifferentialGradedModule.{0, 0, 0} B) :
    HomModuleData A B (TwistCol.module T) N (TwistEnd.bimodule T ρ).leftAction where
  module := twistRowMod T ρ N
  homogeneousEquiv n :=
    { toFun := fun f ↦
        ⟨{ toFun := fun y ↦ ∑ i, op (TwistCol.ent T y i) • f.1.1 i
           map_add' := fun _ _ ↦ by simp only [TwistCol.ent_add, Pi.add_apply, MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
           map_smul' := fun c _ ↦ by
            change ∑ i, op (c • TwistCol.ent T _ i) • f.1.1 i = _
            simp only [MulOpposite.op_smul, smul_assoc, Finset.smul_sum, RingHom.id_apply] },
         fun m y hy ↦ Submodule.sum_mem _ fun i _ ↦
          N.mem_grading_congr (by omega) (N.smul_mem _ _ _ _ (f.2 i) (hy i)),
         fun b y ↦ by
          change ∑ i, op (TwistCol.ent T y i * b) • f.1.1 i = op b • ∑ i, op (TwistCol.ent T y i) • f.1.1 i
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [MulOpposite.op_mul, mul_smul]⟩
      invFun := fun θ ↦
        ⟨⟨fun i ↦ θ.1 (TwistCol.gen T i), fun i ↦ by
          rw [← θ.2.2 (T.f i) (TwistCol.gen T i)]
          exact congrArg θ.1 ((TwistCol.basis T).gen_f i)⟩,
         fun i ↦ N.mem_grading_congr (by omega) (θ.2.1 (T.deg i) _ ((TwistCol.basis T).gen_mem i))⟩
      left_inv := fun f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        change ∑ j, op (TwistCol.ent T (TwistCol.gen T i) j) • f.1.1 j = f.1.1 i
        rw [TwistCol.ent_gen, Finset.sum_eq_single i
          (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, MulOpposite.op_zero, zero_smul]) (by simp),
          Pi.single_eq_same, f.1.2 i]))
      right_inv := fun θ ↦ Subtype.ext (LinearMap.ext fun y ↦ by
        change ∑ i, op (TwistCol.ent T y i) • θ.1 (TwistCol.gen T i) = θ.1 y
        conv_rhs => rw [← (TwistCol.basis T).expand y]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (θ.2.2 _ _).symm)
      map_add' := fun f₁ f₂ ↦ Subtype.ext (LinearMap.ext fun y ↦ by
        change ∑ i, op (TwistCol.ent T y i) • (f₁.1.1 i + f₂.1.1 i) =
          ∑ i, op (TwistCol.ent T y i) • f₁.1.1 i + ∑ i, op (TwistCol.ent T y i) • f₂.1.1 i
        simp only [smul_add, Finset.sum_add_distrib])
      map_smul' := fun c f₁ ↦ Subtype.ext (LinearMap.ext fun y ↦ by
        change ∑ i, op (TwistCol.ent T y i) • (c • f₁.1.1 i) =
          c • ∑ i, op (TwistCol.ent T y i) • f₁.1.1 i
        simp only [smul_comm _ c, Finset.smul_sum]) }
  map_d n f := Subtype.ext (LinearMap.ext fun y ↦ by
    rw [homogeneousMapDifferential_val]
    change ∑ i, op (TwistCol.ent T y i) •
        (N.d (f.1.1 i) - ∑ j, ((T.deg j).negOnePow : ℤ) • (op (T.δ j i) • fdParity N (f.1.1 j))) =
      N.d (∑ i, op (TwistCol.ent T y i) • f.1.1 i) -
        gradedSign R n • ∑ j, op (TwistCol.ent T ((TwistCol.module T).d y) j) • f.1.1 j
    rw [← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul, map_sum]
    have hleib : ∀ i, N.d (op (TwistCol.ent T y i) • f.1.1 i) =
        op (TwistCol.ent T y i) • N.d (f.1.1 i) +
        ((n + T.deg i).negOnePow : ℤ) • (op (B.d (TwistCol.ent T y i)) • f.1.1 i) :=
      fun i ↦ DGModule.leibniz_any N (f.2 i) (TwistCol.ent T y i)
    have hfd : ∀ i j, ((T.deg j).negOnePow : ℤ) • (op (T.δ j i) • fdParity N (f.1.1 j)) =
        (n.negOnePow : ℤ) • (op (T.δ j i) • f.1.1 j) := fun i j ↦ by
      rw [fdParity_of_mem N (f.2 j), smul_comm (op (T.δ j i)), smul_smul, ← fte_negOnePow_add,
        show T.deg j + (n + T.deg j) = n + 2 * T.deg j by ring, fte_negOnePow_add,
        fte_negOnePow_two_mul, mul_one]
    have hterm_l : ∀ i, op (TwistCol.ent T y i) • (N.d (f.1.1 i) -
          ∑ j, ((T.deg j).negOnePow : ℤ) • (op (T.δ j i) • fdParity N (f.1.1 j))) =
        op (TwistCol.ent T y i) • N.d (f.1.1 i) -
          ∑ j, (n.negOnePow : ℤ) • (op (T.δ j i * TwistCol.ent T y i) • f.1.1 j) := fun i ↦ by
      rw [smul_sub, Finset.smul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hfd i j, smul_comm (op (TwistCol.ent T y i)), ← mul_smul, ← MulOpposite.op_mul]
    have hterm_r : ∀ j, op (TwistCol.ent T ((TwistCol.module T).d y) j) • f.1.1 j =
        ∑ i, op (T.δ j i * TwistCol.ent T y i) • f.1.1 j +
          ((T.deg j).negOnePow : ℤ) • (op (B.d (TwistCol.ent T y j)) • f.1.1 j) := fun j ↦ by
      rw [TwistCol.ent_d T y j, MulOpposite.op_add, add_smul, Finset.op_sum, Finset.sum_smul,
        MulOpposite.op_smul, smul_assoc]
    simp_rw [hterm_l, hleib, hterm_r]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum, smul_add,
      smul_smul, ← fte_negOnePow_add]
    have hswap : ∑ i, ∑ j, (n.negOnePow : ℤ) • (op (T.δ j i * TwistCol.ent T y i) • f.1.1 j) =
        ∑ j, ∑ i, (n.negOnePow : ℤ) • (op (T.δ j i * TwistCol.ent T y i) • f.1.1 j) := Finset.sum_comm
    erw [hswap]; abel)
  map_smul n m p f a x := by
    change ∑ i, op (TwistCol.ent T x.1 i) •
        ∑ j, op (TwistEnd.val T (ρ.toAlgebraHom a.1) j i) • f.1.1 j =
      ∑ j, op (TwistCol.ent T (TwistEnd.mulVec T (ρ.toAlgebraHom a.1) x.1) j) • f.1.1 j
    simp only [TwistEnd.ent_mulVec, Finset.smul_sum, Finset.op_sum, Finset.sum_smul,
      ← mul_smul, ← MulOpposite.op_mul]
    exact Finset.sum_comm

private def twistRowHomIso {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data B α) (ρ : A.Hom (TwistEnd.dga T))
    (N : DifferentialGradedModule.{0, 0, 0} B) :
    twistRowMod T ρ N ≅ (homPresentation (TwistEnd.bimodule T ρ) N).module :=
  HomModuleData.compare (twistRowHomData T ρ N) (homPresentation (TwistEnd.bimodule T ρ) N)

private def twistEndToRowIso {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data B α) (ρ : A.Hom (TwistEnd.dga T)) :
    restrictScalars ρ (regularModule (TwistEnd.dga T)) ≅ twistRowMod T ρ (TwistCol.module T) where
  hom :=
    { toFun :=
        { toFun := fun M ↦ ⟨fun i ↦ ⟨fun j ↦ TwistEnd.val T M j i, fun j ↦ (M.cut j i).1⟩,
            fun i ↦ TwistCol.ent_ext T (funext fun j ↦ (M.cut j i).2)⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_smul := fun M a ↦ Subtype.ext (funext fun i ↦ TwistCol.ent_ext T (funext fun j ↦ by
        let col : α → (TwistCol.module T).M := fun l ↦ ⟨fun j' ↦ TwistEnd.val T M j' l, fun j' ↦ (M.cut j' l).1⟩
        change ∑ l, TwistEnd.val T M j l * TwistEnd.val T (ρ.toAlgebraHom a) l i =
          TwistCol.ent T (∑ l, op (TwistEnd.val T (ρ.toAlgebraHom a) l i) • col l) j
        simp only [TwistCol.ent_sum, Finset.sum_apply]; rfl))
      map_grading := fun n M hM i j ↦ hM j i
      map_d := LinearMap.ext fun M ↦ by
        have hzero : (⟨fun i ↦ ⟨fun j ↦ TwistEnd.val T 0 j i, fun j ↦ ((0 : TwistEnd.Mat T).cut j i).1⟩,
            fun i ↦ TwistCol.ent_ext T (funext fun j ↦ ((0 : TwistEnd.Mat T).cut j i).2)⟩ :
            twistRowSub T (TwistCol.module T)) = 0 := Subtype.ext (funext fun _ ↦ TwistCol.ent_ext T rfl)
        induction M using DirectSum.Decomposition.inductionOn (TwistEnd.dga T).grading with
        | zero =>
          simp only [LinearMap.comp_apply, map_zero, LinearMap.coe_mk, AddHom.coe_mk, hzero]
        | add _ _ h1 h2 => simp only [LinearMap.comp_apply, map_add] at h1 h2 ⊢; rw [h1, h2]
        | @homogeneous n M =>
          refine Subtype.ext (funext fun i ↦ TwistCol.ent_ext T (funext fun j ↦ ?_))
          have hcol : ∀ l, (⟨fun j' ↦ TwistEnd.val T M.1 j' l, fun j' ↦ (M.1.cut j' l).1⟩ :
              (TwistCol.module T).M) ∈ (TwistCol.module T).grading (n + T.deg l) :=
            fun l j' ↦ dga_mem_congr (by omega) (M.2 j' l)
          dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, twistRowMod,
            restrictScalars, regularModule, TwistCol.ent, Submodule.coe_mk]
          change TwistEnd.val T (TwistEnd.dLin T M.1) j i =
            TwistCol.ent T ((TwistCol.module T).d ⟨fun j' ↦ TwistEnd.val T M.1 j' i, fun j' ↦ (M.1.cut j' i).1⟩ -
              ∑ l, ((T.deg l).negOnePow : ℤ) • (op (T.δ l i) •
                fdParity (TwistCol.module T) ⟨fun j' ↦ TwistEnd.val T M.1 j' l, fun j' ↦ (M.1.cut j' l).1⟩)) j
          rw [TwistEnd.val_dLin_homog T M.2 j i, Finset.smul_sum, show ∀ (u v : (TwistCol.module T).M),
              TwistCol.ent T (u - v) j = TwistCol.ent T u j - TwistCol.ent T v j from fun _ _ ↦ rfl,
            TwistCol.ent_sum, Finset.sum_apply]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [TwistCol.ent_zsmul, Pi.smul_apply, TwistCol.ent_smul,
            fdParity_of_mem (TwistCol.module T) (hcol l), TwistCol.ent_zsmul, Pi.smul_apply,
            smul_mul_assoc, smul_smul, ← fte_negOnePow_add,
            show T.deg l + (n + T.deg l) = n + 2 * T.deg l by ring,
            fte_negOnePow_add, fte_negOnePow_two_mul, mul_one]; rfl }
  inv :=
    { toFun :=
        { toFun := fun f ↦ ⟨Matrix.of fun j i ↦ TwistCol.ent T (f.1 i) j,
            fun j i ↦ ⟨TwistCol.f_ent T (f.1 i) j,
              by change TwistCol.ent T (op (T.f i) • f.1 i) j = _; rw [f.2 i]; rfl⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_smul := fun f a ↦ TwistEnd.ext T fun j i ↦ by
        change TwistCol.ent T (∑ l, op (TwistEnd.val T (ρ.toAlgebraHom a) l i) • f.1 l) j =
          ∑ l, TwistCol.ent T (f.1 l) j * TwistEnd.val T (ρ.toAlgebraHom a) l i
        simp only [TwistCol.ent_sum, Finset.sum_apply]; rfl
      map_grading := fun n f hf j i ↦ dga_mem_congr (by omega) (hf i j)
      map_d := LinearMap.ext fun f ↦ by
        have hzero : (⟨Matrix.of fun j i ↦ TwistCol.ent T ((0 : twistRowSub T (TwistCol.module T)).1 i) j,
            fun j i ↦ ⟨TwistCol.f_ent T 0 j, by change (0 : B.A) * T.f i = 0; simp⟩⟩ :
            TwistEnd.Mat T) = 0 := TwistEnd.ext T fun _ _ ↦ rfl
        induction f using DirectSum.Decomposition.inductionOn (twistRowMod T ρ (TwistCol.module T)).grading with
        | zero =>
          simp only [LinearMap.comp_apply, map_zero, LinearMap.coe_mk, AddHom.coe_mk, hzero]
        | add _ _ h1 h2 => simp only [LinearMap.comp_apply, map_add] at h1 h2 ⊢; rw [h1, h2]
        | @homogeneous n f =>
          refine TwistEnd.ext T fun j i ↦ ?_
          let M : TwistEnd.Mat T := ⟨Matrix.of fun j' i' ↦ TwistCol.ent T (f.1.1 i') j',
            fun j' i' ↦ ⟨TwistCol.f_ent T (f.1.1 i') j',
              by change TwistCol.ent T (op (T.f i') • f.1.1 i') j' = _; rw [f.1.2 i']; rfl⟩⟩
          have hM : M ∈ TwistEnd.gr T n := fun j' i' ↦ dga_mem_congr (by omega) (f.2 i' j')
          dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
          change TwistCol.ent T ((TwistCol.module T).d (f.1.1 i) -
              ∑ l, ((T.deg l).negOnePow : ℤ) • (op (T.δ l i) • fdParity (TwistCol.module T) (f.1.1 l))) j =
            TwistEnd.val T (TwistEnd.dLin T M) j i
          rw [TwistEnd.val_dLin_homog T hM j i, Finset.smul_sum, show ∀ (u v : (TwistCol.module T).M),
              TwistCol.ent T (u - v) j = TwistCol.ent T u j - TwistCol.ent T v j from fun _ _ ↦ rfl,
            TwistCol.ent_sum, Finset.sum_apply]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [TwistCol.ent_zsmul, Pi.smul_apply, TwistCol.ent_smul,
            fdParity_of_mem (TwistCol.module T) (f.2 l), TwistCol.ent_zsmul, Pi.smul_apply,
            smul_mul_assoc, smul_smul, ← fte_negOnePow_add,
            show T.deg l + (n + T.deg l) = n + 2 * T.deg l by ring,
            fte_negOnePow_add, fte_negOnePow_two_mul, mul_one]; rfl }
  hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)
  inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)

private lemma regularUnit_comp_twistEndHomIso {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data B α) (ρ : A.Hom (TwistEnd.dga T)) :
    regularUnit (TwistEnd.bimodule T ρ) ≫
        (twistEndToRowIso T ρ ≪≫ twistRowHomIso T ρ (TwistCol.module T)).inv =
      dgaHomToRegMod ρ := by
  let P := TwistEnd.bimodule T ρ
  let e1 := twistEndToRowIso T ρ
  let e2 := twistRowHomIso T ρ (TwistCol.module T)
  rw [Iso.trans_inv, ← Category.assoc, Iso.comp_inv_eq]
  refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun a ↦ ?_)
  induction a using DirectSum.Decomposition.inductionOn (regularModule A).grading with
  | zero => simp
  | add _ _ h1 h2 => simp only [map_add] at h1 h2 ⊢; rw [h1, h2]
  | @homogeneous n a =>
    have hsub : (⟨(regularUnit P ≫ (twistRowHomIso T ρ (TwistCol.module T)).inv).toFun a.1,
        (regularUnit P ≫ (twistRowHomIso T ρ (TwistCol.module T)).inv).map_grading n a.1 a.2⟩ :
        (twistRowMod T ρ (TwistCol.module T)).grading n) =
        ⟨(dgaHomToRegMod ρ ≫ (twistEndToRowIso T ρ).hom).toFun a.1,
        (dgaHomToRegMod ρ ≫ (twistEndToRowIso T ρ).hom).map_grading n a.1 a.2⟩ := by
      apply ((twistRowHomData T ρ (TwistCol.module T)).homogeneousEquiv n).injective
      have hc := HomModuleData.compare_homogeneousEquiv
        (homPresentation P (TwistCol.module T)) (twistRowHomData T ρ (TwistCol.module T)) n
        ⟨(regularUnit P).toFun a.1, (regularUnit P).map_grading n a.1 a.2⟩
      refine Subtype.ext (LinearMap.ext fun y ↦ ?_)
      have h1 := congrArg (fun θ ↦ θ.1 y) hc
      erw [regularUnit_apply P n a y] at h1
      exact h1.trans (TwistCol.ent_ext T (funext fun j ↦ by
        have hact : leftActionTotal A B P.rightModule P.leftAction.val a.1 y =
            TwistEnd.mulVec T (ρ.toAlgebraHom a.1) y := by
          clear h1 hc
          induction y using DirectSum.Decomposition.inductionOn P.rightModule.grading with
          | zero =>
            rw [map_zero]
            exact TwistCol.ent_ext T (funext fun k ↦ by
              change (0 : B.A) = ∑ l, TwistEnd.val T (ρ.toAlgebraHom a.1) k l * TwistCol.ent T 0 l
              exact (Finset.sum_eq_zero fun l _ ↦ mul_zero _).symm)
          | add y₁ y₂ hy₁ hy₂ =>
            rw [map_add, hy₁, hy₂]
            exact TwistCol.ent_ext T (funext fun k ↦ by
              change TwistCol.ent T (TwistEnd.mulVec T (ρ.toAlgebraHom a.1) y₁) k +
                  TwistCol.ent T (TwistEnd.mulVec T (ρ.toAlgebraHom a.1) y₂) k =
                ∑ l, TwistEnd.val T (ρ.toAlgebraHom a.1) k l * TwistCol.ent T (y₁ + y₂) l
              simp only [TwistEnd.ent_mulVec, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun l _ ↦ (mul_add _ _ _).symm)
          | @homogeneous p y =>
            rw [leftActionTotal_apply A B P.rightModule P.leftAction.val n a,
              totalizeCochain_apply_of_eq B P.rightModule n p (p + n) rfl _ y]
            rfl
        rw [hact]
        let col : α → (TwistCol.module T).M := fun l ↦
          ⟨fun j' ↦ TwistEnd.val T (ρ.toAlgebraHom a.1) j' l, fun j' ↦ ((ρ.toAlgebraHom a.1).cut j' l).1⟩
        change ∑ l, TwistEnd.val T (ρ.toAlgebraHom a.1) j l * TwistCol.ent T y l =
          TwistCol.ent T (∑ l, op (TwistCol.ent T y l) • col l) j
        simp only [TwistCol.ent_sum, Finset.sum_apply]; rfl))
    exact congrArg Subtype.val hsub

private lemma lact_reg_any {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (a : A.A) (b : B.A) : lact (regular φ) a b = (φ.toAlgebraHom a * b : B.A) := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp only [lact, map_zero, zero_mul]; rfl
  | add x y hx hy => simp only [lact, map_add, add_mul] at hx hy ⊢; exact congrArg₂ (· + ·) hx hy
  | homogeneous x => exact lact_regular φ x b

private lemma pureT_balance_any {A B : DifferentialGradedAlgebra.{0, 0} R}
    (J : Bimodule A B) (M : DifferentialGradedModule.{0, 0, 0} A) (x : M.M) (a : A.A)
    (y : J.rightModule.M) :
    pureT (J := J) M (op a • x) y = pureT (J := J) M x (lact J a y) := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp only [MulOpposite.op_zero, zero_smul, map_zero, LinearMap.zero_apply, lact]
  | add a₁ a₂ h₁ h₂ =>
    simp only [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, lact, h₁, h₂]
  | @homogeneous m a =>
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp only [smul_zero, map_zero, LinearMap.zero_apply]
    | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add, LinearMap.add_apply, h₁, h₂]
    | @homogeneous p x =>
      induction y using DirectSum.Decomposition.inductionOn J.rightModule.grading with
      | zero => simp only [map_zero, lact]
      | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | @homogeneous q y =>
        have hl : lact J (a : A.A) (y : J.rightModule.M) =
            ((show J.rightModule.grading (q + m) from
              ((J.leftAction.val.action m a).v q (q + m) (by omega)) y) : J.rightModule.M) := by
          rw [lact, leftActionTotal_apply]
          exact totalizeCochain_apply_of_eq _ _ m q (q + m) rfl _ y
        rw [hl]
        exact (tensorPure J M).balance p q m x y a

/-- Strict scalar-extension isomorphism for `TwistCol.push`:
`TwistCol.module T ⊗_A B ≅ TwistCol.module (TwistCol.push φ T)`. -/
private def twistColPushTensorIso {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    {α : Type} [Fintype α] [DecidableEq α] (T : TwistCol.Data A α) :
    tensorObj (regular φ) (TwistCol.module T) ≅ TwistCol.module (TwistCol.push φ T) := by
  let T' := TwistCol.push φ T
  let η : TwistCol.module T ⟶ restrictScalars φ (TwistCol.module T') :=
    { toFun :=
        { toFun := fun x ↦ ⟨fun j ↦ φ.toAlgebraHom (TwistCol.ent T x j), fun j ↦ by
            change φ.toAlgebraHom (T.f j) * φ.toAlgebraHom (TwistCol.ent T x j) = _
            rw [← map_mul, TwistCol.f_ent]⟩
          map_add' := fun _ _ ↦ TwistCol.ent_ext T' (funext fun _ ↦ map_add _ _ _)
          map_smul' := fun _ _ ↦ TwistCol.ent_ext T' (funext fun _ ↦ map_smul _ _ _) }
      map_smul := fun x a ↦ TwistCol.ent_ext T' (funext fun _ ↦ map_mul _ _ _)
      map_grading := fun n x hx j ↦ φ.map_grading _ _ (hx j)
      map_d := LinearMap.ext fun x ↦ TwistCol.ent_ext T' (funext fun j ↦ by
        change φ.toAlgebraHom (∑ i, T.δ j i * TwistCol.ent T x i + TwistCol.sgn T j • A.d (TwistCol.ent T x j)) =
          ∑ i, φ.toAlgebraHom (T.δ j i) * φ.toAlgebraHom (TwistCol.ent T x i) +
            TwistCol.sgn T j • B.d (φ.toAlgebraHom (TwistCol.ent T x j))
        simp only [map_add, map_sum, map_mul, map_zsmul, φ.map_d]) }
  let hom : tensorObj (regular φ) (TwistCol.module T) ⟶ TwistCol.module T' :=
    (tensorHomEquiv (regular φ) (TwistCol.module T) (TwistCol.module T')).symm
      (η ≫ (homModuleRegularIso φ (TwistCol.module T')).inv)
  let inv : TwistCol.module T' ⟶ tensorObj (regular φ) (TwistCol.module T) :=
    { toFun :=
        { toFun := fun y ↦ ∑ i, pureT (J := regular φ) (TwistCol.module T) (TwistCol.gen T i) (TwistCol.ent T' y i)
          map_add' := fun _ _ ↦ by
            simp only [TwistCol.ent_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
          map_smul' := fun c _ ↦ by
            change ∑ i, pureT (J := regular φ) (TwistCol.module T) (TwistCol.gen T i) (c • TwistCol.ent T' _ i) = _
            simp only [map_smul, Finset.smul_sum, RingHom.id_apply] }
      map_smul := fun y b ↦ by
        change ∑ i, pureT (J := regular φ) (TwistCol.module T) (TwistCol.gen T i) (TwistCol.ent T' y i * b) =
          op b • ∑ i, pureT (J := regular φ) (TwistCol.module T) (TwistCol.gen T i) (TwistCol.ent T' y i)
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ ((tensorPure (regular φ) (TwistCol.module T)).map_right _ _ b)
      map_grading := fun n y hy ↦ Submodule.sum_mem _ fun i _ ↦
        (tensorObj (regular φ) (TwistCol.module T)).mem_grading_congr (by omega)
          ((tensorPure (regular φ) (TwistCol.module T)).map_grading (T.deg i) (n - T.deg i)
            ⟨TwistCol.gen T i, (TwistCol.basis T).gen_mem i⟩ ⟨TwistCol.ent T' y i, hy i⟩)
      map_d := LinearMap.ext fun y ↦ by
        change ∑ j, pureT (J := regular φ) (TwistCol.module T) (TwistCol.gen T j)
            (∑ i, φ.toAlgebraHom (T.δ j i) * TwistCol.ent T' y i +
              TwistCol.sgn T j • B.d (TwistCol.ent T' y j)) =
          (tensorObj (regular φ) (TwistCol.module T)).d
            (∑ i, pureT (J := regular φ) (TwistCol.module T) (TwistCol.gen T i) (TwistCol.ent T' y i))
        rw [map_sum]
        have hd_term : ∀ i, (tensorObj (regular φ) (TwistCol.module T)).d
            (pureT (J := regular φ) (TwistCol.module T) (TwistCol.gen T i) (TwistCol.ent T' y i)) =
            ∑ j, pureT (J := regular φ) (TwistCol.module T) (TwistCol.gen T j)
              (φ.toAlgebraHom (T.δ j i) * TwistCol.ent T' y i) +
            ((T.deg i).negOnePow : ℤ) • pureT (J := regular φ) (TwistCol.module T)
              (TwistCol.gen T i) (B.d (TwistCol.ent T' y i)) := fun i ↦ by
          rw [show (tensorObj (regular φ) (TwistCol.module T)).d
              (pureT (J := regular φ) (TwistCol.module T) (TwistCol.gen T i) (TwistCol.ent T' y i)) =
              pureT (J := regular φ) (TwistCol.module T) ((TwistCol.module T).d (TwistCol.gen T i)) (TwistCol.ent T' y i) +
              ((T.deg i).negOnePow : ℤ) • pureT (J := regular φ) (TwistCol.module T)
                (TwistCol.gen T i) (B.d (TwistCol.ent T' y i)) from by
            exact (tensorPure (regular φ) (TwistCol.module T)).map_d (T.deg i)
              ⟨TwistCol.gen T i, (TwistCol.basis T).gen_mem i⟩ (TwistCol.ent T' y i)]
          rw [TwistCol.d_gen T i]
          simp only [map_sum, LinearMap.sum_apply, pureT_balance_any, lact_reg_any φ]
        simp only [hd_term, map_add, map_sum, map_zsmul, Finset.sum_add_distrib, TwistCol.sgn]
        congr 1; exact Finset.sum_comm }
  have hhom_pure : ∀ x (b : B.A), hom.toFun (pureT (J := regular φ) (TwistCol.module T) x b) =
      op b • (show (TwistCol.module T').M from η.toFun x) := fun x b ↦ by
    induction x using DirectSum.Decomposition.inductionOn (TwistCol.module T).grading with
    | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero]
    | add _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, smul_add, h1, h2]
    | @homogeneous n x =>
      erw [tensorHomEquiv_symm_pure (regular φ) (TwistCol.module T) _ n x b]
      let g := (homModuleRegularIso φ (TwistCol.module T')).inv.toFun (η.toFun x.1)
      have hg : g ∈ (homPresentation (regular φ) (TwistCol.module T')).module.grading n :=
        (homModuleRegularIso φ (TwistCol.module T')).inv.map_grading n _ (η.map_grading n x.1 x.2)
      have h1 := homModuleRegularIso_hom_apply φ (TwistCol.module T') n ⟨g, hg⟩
      have h2 := ((homPresentation (regular φ) (TwistCol.module T')).homogeneousEquiv n ⟨g, hg⟩).2.2 b (1 : B.A)
      have h1b : (show (TwistCol.module T').M from η.toFun x.1) =
          ((homPresentation (regular φ) (TwistCol.module T')).homogeneousEquiv n ⟨g, hg⟩).1 (1 : B.A) := by
        have hinv := LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun
          (homModuleRegularIso φ (TwistCol.module T')).inv_hom_id) (η.toFun x.1)
        exact (hinv.symm.trans h1.symm)
      change ((homPresentation (regular φ) (TwistCol.module T')).homogeneousEquiv n ⟨g, hg⟩).1 b = _
      conv_lhs => rw [show b = op b • (1 : B.A) from (one_mul b).symm]
      rw [h2, ← h1b]
  exact
    { hom := hom, inv := inv
      hom_inv_id := DifferentialGradedModule.Hom.ext (tensorObj_linearMap_ext (regular φ) (TwistCol.module T) _ _
        fun x b ↦ by
          change ∑ i, pureT (J := regular φ) (TwistCol.module T) (TwistCol.gen T i)
              (TwistCol.ent T' (hom.toFun (pureT (J := regular φ) (TwistCol.module T) x b)) i) =
            pureT (J := regular φ) (TwistCol.module T) x b
          rw [hhom_pure]
          conv_rhs => rw [← (TwistCol.basis T).expand x]
          rw [map_sum, LinearMap.sum_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [pureT_balance_any, lact_reg_any φ]; rfl)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ by
        change hom.toFun (∑ i, pureT (J := regular φ) (TwistCol.module T) (TwistCol.gen T i) (TwistCol.ent T' y i)) = y
        rw [map_sum]
        refine TwistCol.ent_ext T' (funext fun j ↦ ?_)
        simp only [hhom_pure, TwistCol.ent_sum, Finset.sum_apply, TwistCol.ent_smul]
        change ∑ i, φ.toAlgebraHom (TwistCol.ent T (TwistCol.gen T i) j) * TwistCol.ent T' y i = _
        rw [Finset.sum_eq_single j
          (fun i _ hi ↦ by rw [TwistCol.ent_gen, Pi.single_eq_of_ne hi.symm, map_zero, zero_mul]) (by simp),
          TwistCol.ent_gen, Pi.single_eq_same]
        exact TwistCol.f_ent T' y j) }

/-- General counit transfer for `TwistEnd.bimodule (TwistCol.push ι_U T) ρ`:
if `IsIso (adjD (TwistEnd.bimodule T ρ₀)).counit` and `ρ` is a quasi-isomorphism, then
`IsIso (adjD (TwistEnd.bimodule (TwistCol.push ι_U T) ρ)).counit`. -/
private theorem twistEndPush_isIso_counit
    {S_V S_U T_V T_U : DifferentialGradedAlgebra.{0, 0} R}
    (ι_U : S_U.Hom T_U) {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data S_U α) (w : α → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i)
    (ρ₀ : S_V.Hom (TwistEnd.dga T))
    [IsIso (adjD (TwistEnd.bimodule T ρ₀)).counit]
    (ρ : T_V.Hom (TwistEnd.dga (TwistCol.push ι_U T)))
    (hρ : ∀ m : ℤ, Function.Bijective (ρ.cohomologyMap m)) :
    IsIso (adjD (TwistEnd.bimodule (TwistCol.push ι_U T) ρ)).counit := by
  let T' := TwistCol.push ι_U T
  have hw' : ∀ j i, T'.δ j i ≠ 0 → w j < w i := fun j i h ↦
    hw j i fun h0 ↦ h (by change ι_U.toAlgebraHom (T.δ j i) = 0; rw [h0, map_zero])
  let P := TwistEnd.bimodule T ρ₀
  let M := TwistEnd.bimodule T' ρ
  have hM_proj : kProj T_U M.rightModule := TwistCol.leftOrthogonal T' w hw'
  have hM_comp : IsCompactObject.{0} ((toDerivedCategory' T_U).obj M.rightModule) :=
    TwistCol.isCompact T' w hw'
  have hP_proj : kProj S_U P.rightModule := TwistCol.leftOrthogonal T w hw
  have hFTV_comp : IsCompactObject.{0} ((derivedTensorFunctor M).obj
      ((toDerivedCategory' T_V).obj (regularModule T_V))) :=
    isCompactObject_of_iso (derivedTensorRegularIso M) hM_comp
  have hu_reg : IsIso ((adjD M).unit.app ((quasiIsomorphisms' T_V).Q.obj (regK T_V))) :=
    unit_regular_of_strict M hM_proj (twistEndToRowIso T' ρ ≪≫ twistRowHomIso T' ρ (TwistCol.module T'))
      (by
        have h := regularUnit_comp_twistEndHomIso T' ρ
        rw [h]; exact isIso_dgaHomToRegMod_of_bijective ρ hρ)
  have hc_M : IsIso ((adjD M).counit.app ((toDerivedCategory' T_U).obj M.rightModule)) := by
    let X := (quasiIsomorphisms' T_V).Q.obj (regK T_V)
    have hFX : IsIso ((adjD M).counit.app ((derivedTensorFunctor M).obj X)) := by
      have htri := (adjD M).left_triangle_components X
      have : IsIso ((derivedTensorFunctor M).map ((adjD M).unit.app X) ≫
          (adjD M).counit.app ((derivedTensorFunctor M).obj X)) := by
        rw [htri]; exact IsIso.id _
      exact IsIso.of_isIso_comp_left ((derivedTensorFunctor M).map ((adjD M).unit.app X)) _
    let e := derivedTensorRegularIso M
    have hnat := (adjD M).counit.naturality e.hom
    have hFX' : IsIso ((adjD M).counit.app ((derivedTensorFunctor M).obj
        ((toDerivedCategory' T_V).obj (regularModule T_V)))) := hFX
    have : IsIso ((derivedTensorFunctor M).map ((rHomD M).map e.hom) ≫
        (adjD M).counit.app ((toDerivedCategory' T_U).obj M.rightModule)) := by
      change IsIso ((rHomD M ⋙ derivedTensorFunctor M).map e.hom ≫
        (adjD M).counit.app ((toDerivedCategory' T_U).obj M.rightModule))
      rw [hnat, Functor.id_map]; exact inferInstance
    exact IsIso.of_isIso_comp_left ((derivedTensorFunctor M).map ((rHomD M).map e.hom)) _
  -- Localizing subcategory of `D(T_U)` where `(adjD M).counit` is invertible
  let 𝒞 (X : derivedCategory' T_U) : Prop := IsIso ((adjD M).counit.app X)
  have h𝒞_iso : ∀ {X Y}, (X ≅ Y) → 𝒞 X → 𝒞 Y := fun {X Y} e hX ↦ by
    haveI : IsIso ((adjD M).counit.app X) := hX
    have hnat : (derivedTensorFunctor M).map ((rHomD M).map e.hom) ≫
        (adjD M).counit.app Y = (adjD M).counit.app X ≫ e.hom := by
      simpa using (adjD M).counit.naturality e.hom
    haveI : IsIso ((derivedTensorFunctor M).map ((rHomD M).map e.hom) ≫
        (adjD M).counit.app Y) := by
      rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_left ((derivedTensorFunctor M).map ((rHomD M).map e.hom)) _
  have h𝒞_M : 𝒞 ((toDerivedCategory' T_U).obj M.rightModule) := hc_M
  letI : IsCompactObject.{0} ((toDerivedCategory' T_V).obj (regularModule T_V)) :=
    isCompactObject_q_regularModule T_V
  haveI : (rHomD M).Additive := (adjD M).right_adjoint_additive
  letI : (rHomD M).CommShift ℤ := (adjD M).rightAdjointCommShift ℤ
  haveI : (adjD M).CommShift ℤ := (adjD M).commShift_of_leftAdjoint ℤ
  haveI : (rHomD M).IsTriangulated := (adjD M).isTriangulated_rightAdjoint
  have hcop := preservesColimitsOfShape_discrete_derivedHomFunctor M
  -- Pull back `𝒞` to `D(S_V)` along `derivedTensorFunctor P ⋙ derivedTensorFunctor (regular ι_U)`
  let L₁ := derivedTensorFunctor P
  let L₂ := derivedTensorFunctor (regular ι_U)
  letI : L₁.CommShift ℤ := inferInstance
  letI : L₂.CommShift ℤ := inferInstance
  let 𝒟 (W : derivedCategory' S_V) : Prop := 𝒞 (L₂.obj (L₁.obj W))
  have h𝒟_base : 𝒟 ((toDerivedCategory' S_V).obj (regularModule S_V)) := by
    let e : (toDerivedCategory' T_U).obj M.rightModule ≅
        L₂.obj (L₁.obj ((toDerivedCategory' S_V).obj (regularModule S_V))) :=
      (toDerivedCategory' T_U).mapIso (twistColPushTensorIso ι_U T).symm ≪≫
        (tensorDerivedIso (regular ι_U) hP_proj).symm ≪≫
        L₂.mapIso (derivedTensorRegularIso P).symm
    exact h𝒞_iso e h𝒞_M
  have h𝒟_all : ∀ W : derivedCategory' S_V, 𝒟 W := by
    refine property_of_coproducts_of_two_out_of_three_of_shifts S_V 𝒟 ?_ ?_ ?_
    · intro κ K hK
      haveI := hcop κ
      haveI := (adjD P).leftAdjoint_preservesColimits
      haveI := (adjD (regular ι_U)).leftAdjoint_preservesColimits
      let e₁ : ∐ (fun i ↦ L₁.obj (K i)) ≅ L₁.obj (∐ K) :=
        asIso (sigmaComparison L₁ K)
      let e₂ : ∐ (fun i ↦ L₂.obj (L₁.obj (K i))) ≅ L₂.obj (∐ (fun i ↦ L₁.obj (K i))) :=
        asIso (sigmaComparison L₂ (fun i ↦ L₁.obj (K i)))
      exact h𝒞_iso (e₂ ≪≫ L₂.mapIso e₁) (isIso_counit_app_sigma (adjD M) _ hK)
    · intro Δ hΔ
      exact isIso_counit_app_of_mem_distTriang (adjD M) (L₂.mapTriangle.obj (L₁.mapTriangle.obj Δ))
        (L₂.map_distinguished _ (L₁.map_distinguished Δ hΔ))
    · intro k
      let e : (L₂.obj (L₁.obj ((toDerivedCategory' S_V).obj (regularModule S_V))))⟦k⟧ ≅
          L₂.obj (L₁.obj (((toDerivedCategory' S_V).obj (regularModule S_V))⟦k⟧)) :=
        ((L₂.commShiftIso k).app _).symm ≪≫ L₂.mapIso ((L₁.commShiftIso k).app _).symm
      exact h𝒞_iso e (isIso_counit_app_shift (adjD M) _ h𝒟_base k)
  have h𝒞_TU : 𝒞 ((toDerivedCategory' T_U).obj (regularModule T_U)) := by
    let W := (rHomD P).obj ((toDerivedCategory' S_U).obj (regularModule S_U))
    have hW := h𝒟_all W
    let e : L₂.obj (L₁.obj W) ≅ (toDerivedCategory' T_U).obj (regularModule T_U) :=
      L₂.mapIso (asIso ((adjD P).counit.app ((toDerivedCategory' S_U).obj (regularModule S_U)))) ≪≫
        derivedTensorRegularIso (regular ι_U)
    exact h𝒞_iso e hW
  exact isIso_counit_of_regular M h𝒞_TU

/-- **Counit invertibility for `crossingSuccHomOf L`**: whenever `crossingSuccHomOf L` is a
quasi-isomorphism and `(adjD (psSuccBim R)).counit` is invertible, the counit of the derived
tensor-Hom adjunction for `TwistEnd.bimodule (crossingSuccDataU R) (crossingSuccHomOf L)` is
invertible. -/
theorem crossingSuccBim_isIso_counit {R : Type} [CommRing R] (L : CrossingKLift R)
    (hρ : ∀ m : ℤ, Function.Bijective ((crossingSuccHomOf L).cohomologyMap m))
    [IsIso (adjD (psSuccBim R)).counit] :
    IsIso (adjD (TwistEnd.bimodule (crossingSuccDataU R) (crossingSuccHomOf L))).counit := by
  letI : IsIso (adjD (TwistEnd.bimodule (psSuccDataU R) (psSuccHom R))).counit := ‹_›
  exact twistEndPush_isIso_counit (crossingShuffleUInclC R) (psSuccDataU R) psSuccWeight
    (psSuccDataU_weight_lt R) (psSuccHom R) (crossingSuccHomOf L) hρ

end TwistRowHom

/-! ## Section 1b: Bimodule-map tensor quasi-isomorphisms, `twistRowEval`, and filtration tools -/

section TensorEvalTools

variable {R : Type} [CommRing R]

/-- Tensoring a K-projective right DG `A`-module with a bimodule quasi-isomorphism preserves
quasi-isomorphisms (Tag 09S3, second assertion, via `TensorQuasiIso.tensor_inverts_quasiIso`). -/
private lemma quasiIso_tensorHomOfBimoduleHom_of_kProj
    {A B : DifferentialGradedAlgebra.{0, 0} R}
    (X : DifferentialGradedModule.{0, 0, 0} A)
    {N N' : Bimodule A B} (g : N ⟶ N')
    (hg : QuasiIso ((forgetToCochainComplex B).map g.rightHom))
    (hX : kProj A X) :
    QuasiIso ((forgetToCochainComplex B).map (tensorHomOfBimoduleHom g X)) := by
  haveI : IsIso (derivedTensorNatTrans g) := tensor_inverts_quasiIso A B g hg
  have hc (M : Bimodule A B) : IsIso ((derivedTensorFunctorCounit M).app
      ((toHomotopyCategory A).obj X)) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal M _ hX
  haveI := hc N
  haveI := hc N'
  haveI : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj X) ≫
      (ordinaryTensorNatTrans g).app ((toHomotopyCategory A).obj X)) := by
    rw [← derivedTensorNatTrans_app_comp_counit]; infer_instance
  haveI hord : IsIso ((ordinaryTensorNatTrans g).app ((toHomotopyCategory A).obj X)) :=
    IsIso.of_isIso_comp_left ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj X)) _
  rw [← isIso_q_map_toHomotopyCategory_map_iff B (tensorHomOfBimoduleHom g X)]
  rw [ordinaryTensorNatTrans_app, tensorHomotopyNatTrans_app, Functor.map_comp,
    Functor.map_comp] at hord
  haveI : IsIso ((quasiIsomorphisms' B).Q.map
      ((toHomotopyCategory B).map ((tensorModuleNatTrans g).app X)) ≫
      (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N').hom.app X)) :=
    IsIso.of_isIso_comp_left ((quasiIsomorphisms' B).Q.map
      ((tensorCompFunctor_quotient N).inv.app X)) _
  exact IsIso.of_isIso_comp_right
    ((quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map ((tensorModuleNatTrans g).app X)))
    ((quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N').hom.app X))

/-- Evaluation map `twistRowMod T ρ N ⊗_A TwistEnd.bimodule T ρ ⟶ N`. -/
private def twistRowEval {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data B α) (ρ : A.Hom (TwistEnd.dga T))
    (N : DifferentialGradedModule.{0, 0, 0} B) :
    tensorObj (TwistEnd.bimodule T ρ) (twistRowMod T ρ N) ⟶ N :=
  (tensorHomEquiv (TwistEnd.bimodule T ρ) (twistRowMod T ρ N) N).symm (twistRowHomIso T ρ N).hom

/-- Formula for `twistRowEval` on a pure tensor `f ⊗ y`. -/
private lemma twistRowEval_pure {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data B α) (ρ : A.Hom (TwistEnd.dga T))
    (N : DifferentialGradedModule.{0, 0, 0} B)
    (f : (twistRowMod T ρ N).M) (y : (TwistEnd.bimodule T ρ).rightModule.M) :
    (twistRowEval T ρ N).toFun (pureT (J := TwistEnd.bimodule T ρ) (twistRowMod T ρ N) f y) =
      ∑ i, op (TwistCol.ent T y i) • f.1 i := by
  induction f using DirectSum.Decomposition.inductionOn (twistRowMod T ρ N).grading with
  | zero =>
    simp only [map_zero, LinearMap.zero_apply]
    exact (Finset.sum_eq_zero fun _ _ ↦ smul_zero _).symm
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (smul_add _ _ _).symm
  | @homogeneous n f =>
    erw [tensorHomEquiv_symm_pure (TwistEnd.bimodule T ρ) (twistRowMod T ρ N)
      (twistRowHomIso T ρ N).hom n f y]
    have hc := HomModuleData.compare_homogeneousEquiv
      (twistRowHomData T ρ N) (homPresentation (TwistEnd.bimodule T ρ) N) n f
    exact congrArg (fun θ ↦ θ.1 y) hc

/-- If `P = TwistEnd.bimodule T ρ` is K-projective over `B` and has invertible derived counit,
then for any strict quasi-isomorphism `q : Q ⟶ twistRowMod T ρ N` from a K-projective right DG
`A`-module `Q`, the adjunct `(tensorCompFunctor P).map q ≫ twistRowEval T ρ N : Q ⊗_A P ⟶ N` is a
quasi-isomorphism. -/
private lemma twistRowEval_qi {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data B α) (ρ : A.Hom (TwistEnd.dga T))
    (hP : kProj B (TwistEnd.bimodule T ρ).rightModule)
    [IsIso (adjD (TwistEnd.bimodule T ρ)).counit]
    {Q : DifferentialGradedModule.{0, 0, 0} A} (hQ : kProj A Q)
    (N : DifferentialGradedModule.{0, 0, 0} B)
    (q : Q ⟶ twistRowMod T ρ N)
    (hq : QuasiIso ((forgetToCochainComplex A).map q)) :
    QuasiIso ((forgetToCochainComplex B).map
      ((tensorCompFunctor (TwistEnd.bimodule T ρ)).map q ≫ twistRowEval T ρ N)) := by
  let P := TwistEnd.bimodule T ρ
  let HA := toHomotopyCategory A
  let HB := toHomotopyCategory B
  let QA := (quasiIsomorphisms' A).Q
  let QB := (quasiIsomorphisms' B).Q
  let g : Q ⟶ (homPresentation P N).module := q ≫ (twistRowHomIso T ρ N).hom
  let s : HA.obj Q ⟶ (homK P).obj (HB.obj N) :=
    HA.map g ≫ (homHomotopyDescent P.rightModule P.leftAction).inv.app N
  have hs_eq : ((tensorHomEquiv P Q N).symm g) =
      (tensorCompFunctor P).map q ≫ twistRowEval T ρ N := by
    change ((tensorCompFunctor_adj_homModuleFunctor P).homEquiv Q N).symm
        (q ≫ (twistRowHomIso T ρ N).hom) = _
    rw [Adjunction.homEquiv_naturality_left_symm]
    rfl
  have hadj : ((adjK P).homEquiv (HA.obj Q) (HB.obj N)).symm s =
      (tensorCompFunctor_quotient P).inv.app Q ≫ HB.map ((tensorHomEquiv P Q N).symm g) := by
    rw [Adjunction.homEquiv_counit]
    dsimp only [s]
    rw [tensorHomotopyAdj_counit_app P N, Category.comp_id, Category.comp_id,
      ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
      Category.assoc (HA.map g), Iso.inv_hom_id_app]
    rw [show HA.map g ≫ 𝟙 ((homModuleFunctor A B P.rightModule P.leftAction ⋙ toHomotopyCategory A).obj N) =
        HA.map g from Category.comp_id _]
    have hnat := (tensorCompFunctor_quotient P).inv.naturality g
    rw [Functor.comp_map, Functor.comp_map] at hnat
    erw [hnat, Category.assoc, ← Functor.map_comp]
    rfl
  have hfac := derived_adj_fac P (HA.obj Q) (HB.obj N) s
  haveI hβ : IsIso ((derivedHomData A B P.rightModule P.leftAction).comparison.app (HB.obj N)) := by
    haveI := DerivedHomData.isIso_comparison_of_bijective_q_map A B P.rightModule P.leftAction
      (derivedHomData A B P.rightModule P.leftAction)
      (fun X ↦ bijective_q_map_of_leftOrthogonal hP X)
    infer_instance
  haveI : IsIso (QA.map s) := by
    haveI : IsIso (QA.map (HA.map q)) := (isIso_q_map_toHomotopyCategory_map_iff A q).mpr hq
    dsimp only [s, g]; rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]; infer_instance
  haveI : IsIso ((derivedTensorFunctorCounit P).app (HA.obj Q)) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal P _ hQ
  have hcomp_eq : (derivedTensorFunctorCounit P).app (HA.obj Q) ≫
      QB.map (((adjK P).homEquiv (HA.obj Q) (HB.obj N)).symm s) =
      (derivedTensorFunctor P).map (QA.map s ≫
        (derivedHomData A B P.rightModule P.leftAction).comparison.app (HB.obj N)) ≫
      (adjD P).counit.app (QB.obj (HB.obj N)) := by
    apply ((adjD P).homEquiv (QA.obj (HA.obj Q)) (QB.obj (HB.obj N))).injective
    rw [Adjunction.homEquiv_unit, hfac]
    exact ((adjD P).homEquiv _ _).apply_symm_apply _ |>.symm
  haveI : IsIso ((derivedTensorFunctorCounit P).app (HA.obj Q) ≫
      QB.map (((adjK P).homEquiv (HA.obj Q) (HB.obj N)).symm s)) := by
    rw [hcomp_eq]; infer_instance
  haveI : IsIso (QB.map (((adjK P).homEquiv (HA.obj Q) (HB.obj N)).symm s)) :=
    IsIso.of_isIso_comp_left ((derivedTensorFunctorCounit P).app (HA.obj Q)) _
  rw [hadj, Functor.map_comp] at this
  haveI : IsIso (QB.map (HB.map ((tensorHomEquiv P Q N).symm g))) :=
    IsIso.of_isIso_comp_left (QB.map ((tensorCompFunctor_quotient P).inv.app Q)) _
  rw [hs_eq] at this
  exact (isIso_q_map_toHomotopyCategory_map_iff B _).mp this

/-- A strict morphism of right DG modules that is a quasi-isomorphism induces a quasi-isomorphism
after replacing the target by the source via `tensorObj` with `regular (oppHom φ)` when
`restrictScalars φ (regularModule B)` is K-projective over `A`. -/
private abbrev unflipMod {A : DifferentialGradedAlgebra.{0, 0} R}
    (Y : DifferentialGradedModule.{0, 0, 0} (oppAlgebra A)) : Bimodule A (degreeZero R R) :=
  restrictLeft (AntiHom.doubleRev A) (flip Y)

private def unflipModHom {A : DifferentialGradedAlgebra.{0, 0} R}
    {Y Y' : DifferentialGradedModule.{0, 0, 0} (oppAlgebra A)} (f : Y ⟶ Y') :
    unflipMod Y ⟶ unflipMod Y' where
  rightHom := (flipMap f).rightHom
  map_left n p a x := (flipMap f).map_left n p ((AntiHom.doubleRev A).gradingMap n a) x

private def unflipEquiv {A : DifferentialGradedAlgebra.{0, 0} R}
    (Y : DifferentialGradedModule.{0, 0, 0} (oppAlgebra A)) :
    (flipModule (unflipMod Y)).M ≃ₗ[R] Y.M :=
  flipUnderlying (unflipMod Y)

private lemma flipModule_unflipMod_smul {A : DifferentialGradedAlgebra.{0, 0} R}
    (Y : DifferentialGradedModule.{0, 0, 0} (oppAlgebra A))
    (a : (oppAlgebra A).A) (x : (flipModule (unflipMod Y)).M) :
    unflipEquiv Y (MulOpposite.op a • x) = MulOpposite.op a • unflipEquiv Y x := by
  induction a using DirectSum.Decomposition.inductionOn (oppAlgebra A).grading with
  | zero => simp only [MulOpposite.op_zero, zero_smul, map_zero]
  | add a b hA hB => rw [MulOpposite.op_add, add_smul, map_add, hA, hB, add_smul]
  | @homogeneous m a =>
    induction x using DirectSum.Decomposition.inductionOn (flipModule (unflipMod Y)).grading with
    | zero => simp only [smul_zero, map_zero]
    | add x y hX hY => rw [smul_add, map_add, hX, hY, map_add, smul_add]
    | @homogeneous n x =>
      have hx' : flipUnderlying (unflipMod Y) x.1 ∈ Y.grading n :=
        (flipUnderlying_grading (unflipMod Y) n x.1).1 x.2
      have haA : (opposite R A).equiv a.1 ∈ A.grading m :=
        ((opposite R A).mem_grading_iff m a.1).1 a.2
      have h := flipUnderlying_action' (unflipMod Y) a.2 x.2
      have hlu : leftActionTotal A (degreeZero R R) (unflipMod Y).rightModule
          (unflipMod Y).leftAction.val ((opposite R A).equiv a.1)
          (flipUnderlying (unflipMod Y) x.1) =
          oppLeftActionRingHom Y ((AntiHom.doubleRev A).toAlgebraHom ((opposite R A).equiv a.1))
            (flipUnderlying (unflipMod Y) x.1) := by
        rw [leftActionTotal_eq_action_v (unflipMod Y) (⟨_, haA⟩ : A.grading m)
          (⟨_, hx'⟩ : (unflipMod Y).rightModule.grading n), Bimodule.restrictLeft_action]
        exact flip_leftAction Y ((AntiHom.doubleRev A).gradingMap m ⟨_, haA⟩)
          (⟨_, hx'⟩ : (flip Y).rightModule.grading n)
      rw [hlu] at h
      refine h.trans ?_
      change (((m * n).negOnePow : ℤ) : R) •
          oppLeftActionRingHom Y ((AntiHom.doubleRev A).toAlgebraHom ((opposite R A).equiv a.1))
            (flipUnderlying (unflipMod Y) x.1) = _
      have hdr : (opposite R (oppAlgebra A)).equiv
          ((AntiHom.doubleRev A).toAlgebraHom ((opposite R A).equiv a.1)) = a.1 := by
        change (rev (oppAlgebra A)).symm (rev (oppAlgebra A) (rev A ((rev A).symm a.1))) = a.1
        simp
      rw [oppLeftActionRingHom_apply_mem Y ((AntiHom.doubleRev A).map_grading m _ haA) hx',
        hdr, smul_smul, negOnePowR_self_mul, one_smul]; rfl

private def flipModuleUnflipModIso {A : DifferentialGradedAlgebra.{0, 0} R}
    (Y : DifferentialGradedModule.{0, 0, 0} (oppAlgebra A)) :
    flipModule (unflipMod Y) ≅ Y where
  hom :=
    { toFun := (flipUnderlying (unflipMod Y)).toLinearMap
      map_smul := fun x a ↦ flipModule_unflipMod_smul Y a x
      map_grading := fun n x hx ↦ (flipUnderlying_grading (unflipMod Y) n x).1 hx
      map_d := LinearMap.ext fun x ↦ flipUnderlying_d (unflipMod Y) x }
  inv :=
    { toFun := (flipUnderlying (unflipMod Y)).symm.toLinearMap
      map_smul := fun y a ↦ by
        apply (unflipEquiv Y).injective
        change unflipEquiv Y ((unflipEquiv Y).symm _) =
          unflipEquiv Y (MulOpposite.op a • (unflipEquiv Y).symm y)
        rw [flipModule_unflipMod_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      map_grading := fun n y hy ↦ flipUnderlying_symm_grading (unflipMod Y) hy
      map_d := LinearMap.ext fun y ↦ (flipUnderlying_symm_d (unflipMod Y) y).symm }
  hom_inv_id := DifferentialGradedModule.Hom.ext
    (LinearMap.ext fun x ↦ (flipUnderlying (unflipMod Y)).symm_apply_apply x)
  inv_hom_id := DifferentialGradedModule.Hom.ext
    (LinearMap.ext fun y ↦ (flipUnderlying (unflipMod Y)).apply_symm_apply y)

private def tensorUnflipModIso {A : DifferentialGradedAlgebra.{0, 0} R}
    (X : DifferentialGradedModule.{0, 0, 0} A)
    (Y : DifferentialGradedModule.{0, 0, 0} (oppAlgebra A)) :
    tensorObj (flip X) Y ≅ tensorObj (unflipMod Y) X :=
  (tensorCompFunctor (flip X)).mapIso (flipModuleUnflipModIso Y).symm ≪≫
    (tensorFlipIso (unflipMod Y) X).symm

private lemma tensorUnflipModIso_hom_pure {A : DifferentialGradedAlgebra.{0, 0} R}
    (X : DifferentialGradedModule.{0, 0, 0} A)
    (Y : DifferentialGradedModule.{0, 0, 0} (oppAlgebra A))
    {p q : ℤ} {y : Y.M} (hy : y ∈ Y.grading q) {x : X.M} (hx : x ∈ X.grading p) :
    (tensorUnflipModIso X Y).hom.toFun (pureT (J := flip X) Y y x) =
      (((q * p).negOnePow : ℤ) : R) • pureT (J := unflipMod Y) X x y := by
  change (phi (unflipMod Y) X).toFun (((tensorCompFunctor (flip X)).map
      (flipModuleUnflipModIso Y).inv).toFun (pureT (J := flip X) Y y x)) = _
  rw [tensorCompFunctor_map_pure' (flip X) (flipModuleUnflipModIso Y).inv y x]
  change (phi (unflipMod Y) X).toFun (pureT (J := flip X) (flipModule (unflipMod Y))
      ((flipUnderlying (unflipMod Y)).symm y) x) = _
  rw [phi_pure, phiLinear_apply_mem (unflipMod Y) X (flipUnderlying_symm_grading (unflipMod Y) hy) hx,
    tensorPureFlip_apply]
  exact congrArg (fun z ↦ (((q * p).negOnePow : ℤ) : R) • pureT (J := unflipMod Y) X x z)
    ((flipUnderlying (unflipMod Y)).apply_symm_apply y)

private lemma tensorUnflipModIso_naturality {A : DifferentialGradedAlgebra.{0, 0} R}
    (X : DifferentialGradedModule.{0, 0, 0} A)
    {Y Y' : DifferentialGradedModule.{0, 0, 0} (oppAlgebra A)} (f : Y ⟶ Y') :
    (tensorCompFunctor (flip X)).map f ≫ (tensorUnflipModIso X Y').hom =
      (tensorUnflipModIso X Y).hom ≫ tensorHomOfBimoduleHom (unflipModHom f) X := by
  refine tensorObj_hom_ext' (flip X) Y _ _ fun y x ↦ ?_
  change (tensorUnflipModIso X Y').hom.toFun (((tensorCompFunctor (flip X)).map f).toFun
      (pureT (J := flip X) Y y x)) =
    (tensorHomOfBimoduleHom (unflipModHom f) X).toFun ((tensorUnflipModIso X Y).hom.toFun
      (pureT (J := flip X) Y y x))
  rw [tensorCompFunctor_map_pure' (flip X) f y x]
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
  | @homogeneous q y =>
    induction x using DirectSum.Decomposition.inductionOn X.grading with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | @homogeneous p x =>
      rw [tensorUnflipModIso_hom_pure X Y' (f.map_grading q _ y.2) x.2,
        tensorUnflipModIso_hom_pure X Y y.2 x.2, map_smul]
      exact congrArg (fun z ↦ (((q * p).negOnePow : ℤ) : R) • z)
        (tensorHomOfBimoduleHom_pure (unflipModHom f) X x.1 y.1).symm

/-- `rev B` identifies `compTensor (regular (oppHom φ)) (regularRight (baseHom (oppAlgebra B)))`
with `flip (restrictScalars φ (regularModule B))` as `(Aᵒᵖ, R)`-bimodules, so restricting
`tensorObj (regular (oppHom φ)) Y` to `R` is naturally isomorphic to
`tensorObj (unflipMod Y) (restrictScalars φ (regularModule B))`. -/
private def regOppFlipBimIso {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B) :
    compTensor (regular (oppHom φ)) (regularRight (baseHom (oppAlgebra B))) ≅
      flip (restrictScalars φ (regularModule B)) := by
  let X := restrictScalars φ (regularModule B)
  let N := compTensor (regular (oppHom φ)) (regularRight (baseHom (oppAlgebra B)))
  let M₁ := (restrictScalarsFunctor (baseHom (oppAlgebra B))).obj (regular (oppHom φ)).rightModule
  let M₂ := (flip X).rightModule
  let eR : N.rightModule ≅ M₂ :=
    tensorRegularRightIso (baseHom (oppAlgebra B)) (regular (oppHom φ)).rightModule ≪≫
    { hom :=
        { toFun := (rev B).symm.toLinearMap
          map_smul := fun (b : M₁.M) r ↦ by
            have hr : r = (r : R) • (1 : (degreeZero R R).A) := (smul_eq_mul _ _).trans (mul_one _) |>.symm
            rw [op_smul_eq_smul_of_smul_one M₁ hr b]
            have h2 := op_smul_eq_smul_of_smul_one M₂ hr ((rev B).symm b)
            exact (map_smul (rev B).symm (r : R) b).trans h2.symm
          map_grading := fun m b hb ↦ ((opposite R B).mem_grading_iff m b).1 hb
          map_d := LinearMap.ext fun b ↦ by
            let b' : (oppAlgebra B).A := b
            change (rev B).symm ((oppAlgebra B).d b') = B.d ((rev B).symm b')
            apply (rev B).injective
            rw [LinearEquiv.apply_symm_apply, rev_d B, LinearEquiv.apply_symm_apply] }
      inv :=
        { toFun := (rev B).toLinearMap
          map_smul := fun (b : M₂.M) r ↦ by
            have hr : r = (r : R) • (1 : (degreeZero R R).A) := (smul_eq_mul _ _).trans (mul_one _) |>.symm
            rw [op_smul_eq_smul_of_smul_one M₂ hr b]
            have h2 := op_smul_eq_smul_of_smul_one M₁ hr (rev B b)
            exact (map_smul (rev B) (r : R) b).trans h2.symm
          map_grading := fun m b hb ↦ (rev_mem B m b).mpr hb
          map_d := LinearMap.ext fun b ↦ by
            let b' : B.A := b
            change rev B (B.d b') = (oppAlgebra B).d (rev B b')
            exact (rev_d B b') }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun b ↦ (rev B).apply_symm_apply b)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun b ↦ (rev B).symm_apply_apply b) }
  have hact : ∀ (m p : ℤ) (a : (oppAlgebra A).grading m) (x : N.rightModule.grading p),
      eR.hom.toFun (leftActionTotal (oppAlgebra A) (degreeZero R R) N.rightModule N.leftAction.val a.1 x.1) =
        leftActionTotal (oppAlgebra A) (degreeZero R R) (flip X).rightModule (flip X).leftAction.val a.1
          (eR.hom.toFun x.1) := by
    intro m p a x
    have hmul : ∀ (q : ℤ) (b : (oppAlgebra B).grading q),
        (rev B).symm ((oppHom φ).toAlgebraHom a.1 * b.1) =
          leftActionTotal (oppAlgebra A) (degreeZero R R) (flip X).rightModule
            (flip X).leftAction.val a.1 ((rev B).symm b.1) := by
      intro q b
      have hbB : (rev B).symm b.1 ∈ B.grading q := ((opposite R B).mem_grading_iff q b.1).1 b.2
      rw [leftActionTotal_eq_action_v (flip X) a (⟨(rev B).symm b.1, hbB⟩ : (flip X).rightModule.grading q),
        flip_leftAction X a ⟨(rev B).symm b.1, hbB⟩, oppLeftActionRingHom_apply_mem X a.2 hbB]
      have ho : (opposite R B).equiv ((oppHom φ).toAlgebraHom a.1 * b.1) =
          (m * q).negOnePow • ((opposite R B).equiv b.1 * (opposite R B).equiv ((oppHom φ).toAlgebraHom a.1)) :=
        (opposite R B).map_mul_of_mem m q _ _ ((oppHom φ).map_grading m _ a.2) b.2
      have hφo : (opposite R B).equiv ((oppHom φ).toAlgebraHom a.1) =
          φ.toAlgebraHom ((opposite R A).equiv a.1) := by
        change (rev B).symm ((rev B) (φ.toAlgebraHom ((rev A).symm a.1))) = _
        exact LinearEquiv.symm_apply_apply (rev B) _
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R, hφo] at ho
      exact ho
    have htot : eR.hom.toFun.comp (leftActionTotal (oppAlgebra A) (degreeZero R R) N.rightModule N.leftAction.val a.1) =
          (leftActionTotal (oppAlgebra A) (degreeZero R R) (flip X).rightModule (flip X).leftAction.val a.1).comp eR.hom.toFun := by
      refine tensorObj_linearMap_ext
        (regularRight (baseHom (oppAlgebra B))) (regular (oppHom φ)).rightModule _ _ fun b s ↦ ?_
      let b0 : (oppAlgebra B).A := b
      let s0 : (oppAlgebra B).A := s
      change (rev B).symm ((tensorRegularRightIso (baseHom (oppAlgebra B))
          (regular (oppHom φ)).rightModule).hom.toFun
        (leftActionTotal (oppAlgebra A) (degreeZero R R) N.rightModule N.leftAction.val a.1
          (pureT (J := regularRight (baseHom (oppAlgebra B))) (regular (oppHom φ)).rightModule b s))) = _
      rw [compTensor_leftActionTotal_tensorPure, tensorRegularRightIso_hom_pure,
        show leftActionTotal (oppAlgebra A) (oppAlgebra B) (regular (oppHom φ)).rightModule
          (regular (oppHom φ)).leftAction.val a.1 b = (oppHom φ).toAlgebraHom a.1 * b0 from
          lact_regular (oppHom φ) a b0]
      change (rev B).symm (((oppHom φ).toAlgebraHom a.1 * b0) * s0) =
        leftActionTotal (oppAlgebra A) (degreeZero R R) (flip X).rightModule (flip X).leftAction.val a.1
          ((rev B).symm ((tensorRegularRightIso (baseHom (oppAlgebra B))
            (regular (oppHom φ)).rightModule).hom.toFun
              (pureT (J := regularRight (baseHom (oppAlgebra B))) (regular (oppHom φ)).rightModule b s)))
      rw [tensorRegularRightIso_hom_pure]
      change (rev B).symm (((oppHom φ).toAlgebraHom a.1 * b0) * s0) =
        leftActionTotal (oppAlgebra A) (degreeZero R R) (flip X).rightModule (flip X).leftAction.val a.1
          ((rev B).symm (b0 * s0))
      rw [mul_assoc]
      have hbs : ∀ c : (oppAlgebra B).A, (rev B).symm ((oppHom φ).toAlgebraHom a.1 * c) =
          leftActionTotal (oppAlgebra A) (degreeZero R R) (flip X).rightModule (flip X).leftAction.val a.1
            ((rev B).symm c) := fun c ↦ by
        induction c using DirectSum.Decomposition.inductionOn (oppAlgebra B).grading with
        | zero => simp [mul_zero, map_zero]
        | add c₁ c₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
        | @homogeneous q c => exact hmul q c
      exact hbs (b0 * s0)
    exact LinearMap.congr_fun htot x.1
  have heR_inj : ∀ {u v : N.rightModule.M}, eR.hom.toFun u = eR.hom.toFun v → u = v := by
    intro u v huv
    have h1 := congrArg eR.inv.toFun huv
    have hcomp : ∀ w, eR.inv.toFun (eR.hom.toFun w) = w := fun w ↦
      LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun eR.hom_inv_id) w
    rwa [hcomp, hcomp] at h1
  refine
    { hom :=
        { rightHom := eR.hom
          map_left := fun m p a x ↦ by
            have h1 := leftActionTotal_eq_action_v N a x
            have h2 := leftActionTotal_eq_action_v (flip X) a (eR.hom.gradedMap p x)
            rw [← h1, hact m p a x]; exact h2 }
      inv :=
        { rightHom := eR.inv
          map_left := fun m p a y ↦ heR_inj (by
            have hinv : ∀ w, eR.hom.toFun (eR.inv.toFun w) = w := fun w ↦
              LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun eR.inv_hom_id) w
            have h1 := leftActionTotal_eq_action_v N a (eR.inv.gradedMap p y)
            have h2 := leftActionTotal_eq_action_v (flip X) a y
            have h3 := hact m p a (eR.inv.gradedMap p y)
            change eR.hom.toFun (eR.inv.toFun _) = eR.hom.toFun _
            rw [hinv, ← h2, ← h1, h3]
            exact congrArg _ (hinv y.1).symm) }
      hom_inv_id := Bimodule.Hom.ext eR.hom_inv_id
      inv_hom_id := Bimodule.Hom.ext eR.inv_hom_id }

private def tensorRegOppUnflipIso {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (Y : DifferentialGradedModule.{0, 0, 0} (oppAlgebra A)) :
    restrictScalars (baseHom (oppAlgebra B)) (tensorObj (regular (oppHom φ)) Y) ≅
      tensorObj (unflipMod Y) (restrictScalars φ (regularModule B)) :=
  (tensorRegularRightIso (baseHom (oppAlgebra B)) (tensorObj (regular (oppHom φ)) Y)).symm ≪≫
    (assocIso (regular (oppHom φ)) (regularRight (baseHom (oppAlgebra B))) Y).symm ≪≫
    { hom := tensorHomOfBimoduleHom (regOppFlipBimIso φ).hom Y
      inv := tensorHomOfBimoduleHom (regOppFlipBimIso φ).inv Y
      hom_inv_id := tensorObj_hom_ext' _ Y _ _ fun y x ↦ by
        change (tensorHomOfBimoduleHom (regOppFlipBimIso φ).inv Y).toFun
          ((tensorHomOfBimoduleHom (regOppFlipBimIso φ).hom Y).toFun _) = _
        rw [tensorHomOfBimoduleHom_pure, tensorHomOfBimoduleHom_pure,
          show (regOppFlipBimIso φ).inv.rightHom.toFun ((regOppFlipBimIso φ).hom.rightHom.toFun x) = x from
            LinearMap.congr_fun (congrArg (fun h ↦ h.rightHom.toFun) (regOppFlipBimIso φ).hom_inv_id) x]
        rfl
      inv_hom_id := tensorObj_hom_ext' _ Y _ _ fun y x ↦ by
        change (tensorHomOfBimoduleHom (regOppFlipBimIso φ).hom Y).toFun
          ((tensorHomOfBimoduleHom (regOppFlipBimIso φ).inv Y).toFun _) = _
        rw [tensorHomOfBimoduleHom_pure, tensorHomOfBimoduleHom_pure,
          show (regOppFlipBimIso φ).hom.rightHom.toFun ((regOppFlipBimIso φ).inv.rightHom.toFun x) = x from
            LinearMap.congr_fun (congrArg (fun h ↦ h.rightHom.toFun) (regOppFlipBimIso φ).inv_hom_id) x]
        rfl } ≪≫
    tensorUnflipModIso (restrictScalars φ (regularModule B)) Y

/-- If `restrictScalars φ (regularModule B)` is K-projective over `A`, then tensoring with
`regular (oppHom φ)` preserves quasi-isomorphisms of right DG `Aᵒᵖ`-modules. -/
private lemma tensorPreservesQuasiIso_regular_opp_of_kProj
    {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (hB : kProj A (restrictScalars φ (regularModule B)))
    {Y Y' : DifferentialGradedModule.{0, 0, 0} (oppAlgebra A)} (f : Y ⟶ Y')
    (hf : QuasiIso ((forgetToCochainComplex (oppAlgebra A)).map f)) :
    QuasiIso ((forgetToCochainComplex (oppAlgebra B)).map
      ((tensorCompFunctor (regular (oppHom φ))).map f)) := by
  let X := restrictScalars φ (regularModule B)
  have huf : QuasiIso ((forgetToCochainComplex (degreeZero R R)).map (unflipModHom f).rightHom) := by
    have h := restrictScalarsHom_toCochainMap (baseHom (oppAlgebra A)) f
    change QuasiIso (restrictScalarsHom (baseHom (oppAlgebra A)) f).toCochainMap
    rwa [h]
  have hplain := quasiIso_tensorHomOfBimoduleHom_of_kProj X (unflipModHom f) huf hB
  have hnat : restrictScalarsHom (baseHom (oppAlgebra B))
        ((tensorCompFunctor (regular (oppHom φ))).map f) ≫
        (tensorRegOppUnflipIso φ Y').hom =
      (tensorRegOppUnflipIso φ Y).hom ≫ tensorHomOfBimoduleHom (unflipModHom f) X := by
    let ψ := baseHom (oppAlgebra B)
    let N₁ := regular (oppHom φ)
    let N₂ := regularRight ψ
    have h1 := (tensorRegularRightNatIso ψ).inv.naturality ((tensorCompFunctor N₁).map f)
    have h2 := (tensorCompFunctorAssocIso N₁ N₂).hom.naturality f
    have h3 := (tensorModuleNatTrans (regOppFlipBimIso φ).hom).naturality f
    have h4 := tensorUnflipModIso_naturality X f
    dsimp only [tensorRegOppUnflipIso, Iso.trans_hom, Iso.symm_hom]
    have h1' : restrictScalarsHom ψ ((tensorCompFunctor N₁).map f) ≫
          (tensorRegularRightIso ψ (tensorObj N₁ Y')).inv =
        (tensorRegularRightIso ψ (tensorObj N₁ Y)).inv ≫
          (tensorCompFunctor N₂).map ((tensorCompFunctor N₁).map f) := h1
    have h2' : (tensorCompFunctor N₂).map ((tensorCompFunctor N₁).map f) ≫
          (assocIso N₁ N₂ Y').inv =
        (assocIso N₁ N₂ Y).inv ≫ (tensorCompFunctor (compTensor N₁ N₂)).map f :=
      (tensorCompFunctorAssocIso N₁ N₂).inv.naturality f
    have h3' : (tensorCompFunctor (compTensor N₁ N₂)).map f ≫
          tensorHomOfBimoduleHom (regOppFlipBimIso φ).hom Y' =
        tensorHomOfBimoduleHom (regOppFlipBimIso φ).hom Y ≫ (tensorCompFunctor (flip X)).map f :=
      (tensorModuleNatTrans (regOppFlipBimIso φ).hom).naturality f
    rw [← Category.assoc, h1', Category.assoc, ← Category.assoc ((tensorCompFunctor N₂).map _),
      h2', Category.assoc, Category.assoc, ← Category.assoc ((tensorCompFunctor (compTensor N₁ N₂)).map f),
      h3', Category.assoc]
    exact congrArg _ (congrArg _ (congrArg _ h4))
  have harr : Arrow.mk (restrictScalarsHom (baseHom (oppAlgebra B))
        ((tensorCompFunctor (regular (oppHom φ))).map f)) ≅
      Arrow.mk (tensorHomOfBimoduleHom (unflipModHom f) X) :=
    Arrow.isoMk (tensorRegOppUnflipIso φ Y) (tensorRegOppUnflipIso φ Y') hnat.symm
  have hqr := (quasiIso_iff_of_arrow_mk_iso _ _
    ((forgetToCochainComplex (degreeZero R R)).mapArrow.mapIso harr)).2 hplain
  have hcoch := restrictScalarsHom_toCochainMap (baseHom (oppAlgebra B))
    ((tensorCompFunctor (regular (oppHom φ))).map f)
  change QuasiIso ((tensorCompFunctor (regular (oppHom φ))).map f).toCochainMap
  rwa [← hcoch]

/-- Consequence of `tensorPreservesQuasiIso_regular_opp_of_kProj`: when `B|_A` is K-projective
over `A`, `derivedTensorFunctor (regular (oppHom φ))` on `Q Y` is computed by the plain tensor
product `Q (tensorObj (regular (oppHom φ)) Y)`. -/
private def derivedTensorRegularOppIso {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (hB : kProj A (restrictScalars φ (regularModule B)))
    (Y : DifferentialGradedModule.{0, 0, 0} (oppAlgebra A)) :
    (derivedTensorFunctor (regular (oppHom φ))).obj ((toDerivedCategory' (oppAlgebra A)).obj Y) ≅
      (toDerivedCategory' (oppAlgebra B)).obj (tensorObj (regular (oppHom φ)) Y) := by
  haveI : IsIso ((derivedTensorFunctorCounit (regular (oppHom φ))).app
      ((toHomotopyCategory (oppAlgebra A)).obj Y)) := by
    obtain ⟨P, q, hq, ⟨hP_filt⟩⟩ := exists_propertyP_resolution (oppAlgebra A) Y
    haveI : IsIso ((derivedTensorFunctorCounit (regular (oppHom φ))).app
        ((toHomotopyCategory (oppAlgebra A)).obj P)) :=
      isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal _ _
        (leftOrthogonal_acyclic_of_propertyP hP_filt)
    haveI : IsIso ((toDerivedCategory' (oppAlgebra A)).map q) :=
      (isIso_q_map_toHomotopyCategory_map_iff (oppAlgebra A) q).mpr hq
    haveI : IsIso ((quasiIsomorphisms' (oppAlgebra B)).Q.map
        ((toHomotopyCategory (oppAlgebra B)).map
          ((tensorCompFunctor (regular (oppHom φ))).map q))) :=
      (isIso_q_map_toHomotopyCategory_map_iff (oppAlgebra B) _).mpr
        (tensorPreservesQuasiIso_regular_opp_of_kProj φ hB q hq)
    have hnat := (derivedTensorFunctorCounit (regular (oppHom φ))).naturality
      ((toHomotopyCategory (oppAlgebra A)).map q)
    haveI : IsIso (((quasiIsomorphisms' (oppAlgebra A)).Q ⋙ derivedTensorFunctor (regular (oppHom φ))).map
          ((toHomotopyCategory (oppAlgebra A)).map q) ≫
        (derivedTensorFunctorCounit (regular (oppHom φ))).app
          ((toHomotopyCategory (oppAlgebra A)).obj Y)) := by
      rw [hnat]
      have hsq : (tensorHomotopyFunctor (regular (oppHom φ))).map
            ((toHomotopyCategory (oppAlgebra A)).map q) ≫
          (tensorCompFunctor_quotient (regular (oppHom φ))).inv.app Y =
          (tensorCompFunctor_quotient (regular (oppHom φ))).inv.app P ≫
          (toHomotopyCategory (oppAlgebra B)).map
            ((tensorCompFunctor (regular (oppHom φ))).map q) := by
        simpa [Functor.comp_map] using
          (tensorCompFunctor_quotient (regular (oppHom φ))).inv.naturality q
      rw [Functor.comp_map]
      haveI : IsIso ((quasiIsomorphisms' (oppAlgebra B)).Q.map
          ((tensorCompFunctor_quotient (regular (oppHom φ))).inv.app P)) :=
        Functor.map_isIso _ _
      haveI : IsIso ((quasiIsomorphisms' (oppAlgebra B)).Q.map
          ((tensorCompFunctor_quotient (regular (oppHom φ))).inv.app Y)) :=
        Functor.map_isIso _ _
      haveI : IsIso ((quasiIsomorphisms' (oppAlgebra B)).Q.map
          ((tensorHomotopyFunctor (regular (oppHom φ))).map
            ((toHomotopyCategory (oppAlgebra A)).map q))) := by
        have hq2 := congrArg (quasiIsomorphisms' (oppAlgebra B)).Q.map hsq
        simp only [Functor.map_comp] at hq2
        haveI : IsIso ((quasiIsomorphisms' (oppAlgebra B)).Q.map
            ((tensorHomotopyFunctor (regular (oppHom φ))).map
              ((toHomotopyCategory (oppAlgebra A)).map q)) ≫
            (quasiIsomorphisms' (oppAlgebra B)).Q.map
              ((tensorCompFunctor_quotient (regular (oppHom φ))).inv.app Y)) := by
          rw [hq2]; exact IsIso.comp_isIso
        exact IsIso.of_isIso_comp_right _
          ((quasiIsomorphisms' (oppAlgebra B)).Q.map
            ((tensorCompFunctor_quotient (regular (oppHom φ))).inv.app Y))
      exact IsIso.comp_isIso
    haveI : IsIso (((quasiIsomorphisms' (oppAlgebra A)).Q ⋙
        derivedTensorFunctor (regular (oppHom φ))).map
          ((toHomotopyCategory (oppAlgebra A)).map q)) := by
      haveI : IsIso ((toDerivedCategory' (oppAlgebra A)).map q) := inferInstance
      change IsIso ((derivedTensorFunctor (regular (oppHom φ))).map
        ((toDerivedCategory' (oppAlgebra A)).map q))
      exact Functor.map_isIso _ _
    exact IsIso.of_isIso_comp_left
      (((quasiIsomorphisms' (oppAlgebra A)).Q ⋙ derivedTensorFunctor (regular (oppHom φ))).map
        ((toHomotopyCategory (oppAlgebra A)).map q)) _
  exact asIso ((derivedTensorFunctorCounit (regular (oppHom φ))).app
      ((toHomotopyCategory (oppAlgebra A)).obj Y)) ≪≫
    (quasiIsomorphisms' (oppAlgebra B)).Q.mapIso
      ((tensorCompFunctor_quotient (regular (oppHom φ))).symm.app Y)

/-- Exactness criterion for a chain map filtered by `ℕ`: if `M = ⋃_r F_r` and `N = ⋃_r G_r`
(both ascending exhaustions of `d`-closed graded submodules), `f` maps `F_r` into `G_r`, and
each induced map `F_r → G_r` is a quasi-isomorphism, then `f` is a quasi-isomorphism. -/
private lemma isQuasiIso_of_exhaustion {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (f : M ⟶ N)
    (FM : ℕ → DifferentialGradedModule.{0, 0, 0} A)
    (FN : ℕ → DifferentialGradedModule.{0, 0, 0} A)
    (iM : ∀ r, FM r ⟶ M) (iN : ∀ r, FN r ⟶ N)
    (g : ∀ r, FM r ⟶ FN r)
    (hcomm : ∀ r, g r ≫ iN r = iM r ≫ f)
    (hqi : ∀ r, QuasiIso ((forgetToCochainComplex A).map (g r)))
    (hinjM : ∀ r {x₁ x₂}, (iM r).toFun x₁ = (iM r).toFun x₂ → x₁ = x₂)
    (hinjN : ∀ r {y₁ y₂}, (iN r).toFun y₁ = (iN r).toFun y₂ → y₁ = y₂)
    (hexhM : ∀ (m : ℤ) (x : M.M), x ∈ M.grading m → ∃ r, ∃ x' : (FM r).M, x' ∈ (FM r).grading m ∧ (iM r).toFun x' = x)
    (hexhN : ∀ (m : ℤ) (y : N.M), y ∈ N.grading m → ∃ r, ∃ y' : (FN r).M, y' ∈ (FN r).grading m ∧ (iN r).toFun y' = y)
    (hmonoM : ∀ {r s : ℕ}, r ≤ s → ∀ (m : ℤ) (x : (FM r).M), x ∈ (FM r).grading m →
      ∃ x' : (FM s).M, x' ∈ (FM s).grading m ∧ (iM s).toFun x' = (iM r).toFun x)
    (hmonoN : ∀ {r s : ℕ}, r ≤ s → ∀ (m : ℤ) (y : (FN r).M), y ∈ (FN r).grading m →
      ∃ y' : (FN s).M, y' ∈ (FN s).grading m ∧ (iN s).toFun y' = (iN r).toFun y) :
    QuasiIso ((forgetToCochainComplex A).map f) := by
  refine DifferentialGradedModule.quasiIso_of_isQuasiIsomorphism f fun m ↦ ⟨?_, ?_⟩
  · intro y hy hdy
    obtain ⟨r, y', hy', rfl⟩ := hexhN m y hy
    have hdy' : (FN r).d y' = 0 := hinjN r (by
      have := LinearMap.congr_fun (iN r).map_d y'
      simpa [LinearMap.comp_apply, hdy] using this)
    obtain ⟨x', hx', hdx', z', hz', hdz'⟩ :=
      (DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso (g r) (hqi r) m).1 y' hy' hdy'
    refine ⟨(iM r).toFun x', (iM r).map_grading m x' hx',
      by have := LinearMap.congr_fun (iM r).map_d x'; simp only [LinearMap.comp_apply, hdx', map_zero] at this; exact this.symm,
      (iN r).toFun z', (iN r).map_grading _ z' hz', ?_⟩
    have hd : (iN r).toFun ((FN r).d z') = N.d ((iN r).toFun z') := LinearMap.congr_fun (iN r).map_d z'
    have hc : (iN r).toFun ((g r).toFun x') = f.toFun ((iM r).toFun x') :=
      LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (hcomm r)) x'
    rw [← hd, hdz', map_sub, hc]
  · intro x hx hdx ⟨z, hz, hdz⟩
    obtain ⟨r₁, x₁, hx₁, rfl⟩ := hexhM m x hx
    obtain ⟨r₂, z₂, hz₂, rfl⟩ := hexhN (m - 1) z hz
    let r := max r₁ r₂
    obtain ⟨x', hx', hx'eq⟩ := hmonoM (le_max_left r₁ r₂) m x₁ hx₁
    obtain ⟨z', hz', hz'eq⟩ := hmonoN (le_max_right r₁ r₂) (m - 1) z₂ hz₂
    have hdx' : (FM r).d x' = 0 := hinjM r (by
      have hd : (iM r).toFun ((FM r).d x') = M.d ((iM r).toFun x') := LinearMap.congr_fun (iM r).map_d x'
      rw [hd, hx'eq, hdx, map_zero])
    have hdz' : (FN r).d z' = (g r).toFun x' := hinjN r (by
      have hd : (iN r).toFun ((FN r).d z') = N.d ((iN r).toFun z') := LinearMap.congr_fun (iN r).map_d z'
      have hc : (iN r).toFun ((g r).toFun x') = f.toFun ((iM r).toFun x') :=
        LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (hcomm r)) x'
      rw [hd, hz'eq, hdz, ← hx'eq, ← hc])
    obtain ⟨w', hw', hdw'⟩ :=
      (DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso (g r) (hqi r) m).2 x' hx' hdx' ⟨z', hz', hdz'⟩
    refine ⟨(iM r).toFun w', (iM r).map_grading _ w' hw', ?_⟩
    have hd := LinearMap.congr_fun (iM r).map_d w'
    simp only [LinearMap.comp_apply, hdw'] at hd
    exact hd.symm.trans hx'eq

/-- Degreewise short-exact 5-lemma for strict morphisms of right DG modules:
if `0 → A₁ → A₂ → A₃ → 0` and `0 → B₁ → B₂ → B₃ → 0` are strict short exact sequences (exact in
every degree) and `f₁, f₃` are quasi-isomorphisms, then `f₂` is a quasi-isomorphism. -/
private lemma isQuasiIso_of_ses {A : DifferentialGradedAlgebra.{0, 0} R}
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : DifferentialGradedModule.{0, 0, 0} A}
    (iX : X₁ ⟶ X₂) (pX : X₂ ⟶ X₃) (iY : Y₁ ⟶ Y₂) (pY : Y₂ ⟶ Y₃)
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃)
    (h12 : iX ≫ f₂ = f₁ ≫ iY) (h23 : pX ≫ f₃ = f₂ ≫ pY)
    (hpX_iX : ∀ x, pX.toFun (iX.toFun x) = 0)
    (hpY_iY : ∀ y, pY.toFun (iY.toFun y) = 0)
    (hiX_inj : ∀ {x x'}, iX.toFun x = iX.toFun x' → x = x')
    (hiY_inj : ∀ {y y'}, iY.toFun y = iY.toFun y' → y = y')
    (hpX_surj : ∀ (m : ℤ) (z : X₃.M), z ∈ X₃.grading m → ∃ x : X₂.M, x ∈ X₂.grading m ∧ pX.toFun x = z)
    (hpY_surj : ∀ (m : ℤ) (z : Y₃.M), z ∈ Y₃.grading m → ∃ y : Y₂.M, y ∈ Y₂.grading m ∧ pY.toFun y = z)
    (hX_ex : ∀ (m : ℤ) (x : X₂.M), x ∈ X₂.grading m → pX.toFun x = 0 →
      ∃ a : X₁.M, a ∈ X₁.grading m ∧ iX.toFun a = x)
    (hY_ex : ∀ (m : ℤ) (y : Y₂.M), y ∈ Y₂.grading m → pY.toFun y = 0 →
      ∃ b : Y₁.M, b ∈ Y₁.grading m ∧ iY.toFun b = y)
    (hf₁ : QuasiIso ((forgetToCochainComplex A).map f₁))
    (hf₃ : QuasiIso ((forgetToCochainComplex A).map f₃)) :
    QuasiIso ((forgetToCochainComplex A).map f₂) := by
  have hd_comm : ∀ {U V : DifferentialGradedModule.{0, 0, 0} A} (u : U ⟶ V) (x : U.M),
      u.toFun (U.d x) = V.d (u.toFun x) := fun u x ↦ LinearMap.congr_fun u.map_d x
  have hd2 : ∀ {U : DifferentialGradedModule.{0, 0, 0} A} (x : U.M), U.d (U.d x) = 0 :=
    fun {U} x ↦ LinearMap.congr_fun U.d_comp_d x
  have h12' : ∀ x, f₂.toFun (iX.toFun x) = iY.toFun (f₁.toFun x) := fun x ↦
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun h12) x
  have h23' : ∀ x, f₃.toFun (pX.toFun x) = pY.toFun (f₂.toFun x) := fun x ↦
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun h23) x
  refine DifferentialGradedModule.quasiIso_of_isQuasiIsomorphism f₂ fun m ↦ ⟨?_, ?_⟩
  · -- Surjectivity on `H^m`
    intro y hy hdy
    have hpy : pY.toFun y ∈ Y₃.grading m := pY.map_grading m y hy
    have hdpy : Y₃.d (pY.toFun y) = 0 := by rw [← hd_comm, hdy, map_zero]
    obtain ⟨z₃, hz₃, hdz₃, w₃, hw₃, hdw₃⟩ :=
      (DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso f₃ hf₃ m).1 _ hpy hdpy
    obtain ⟨x₂, hx₂, hpx₂⟩ := hpX_surj m z₃ hz₃
    obtain ⟨v₂, hv₂, hpv₂⟩ := hpY_surj (m - 1) w₃ hw₃
    -- `pX (d x₂) = d z₃ = 0`, so `d x₂ = iX a₁`
    obtain ⟨a₁, ha₁, hia₁⟩ := hX_ex (m + 1) (X₂.d x₂) (X₂.d_mem m x₂ hx₂)
      (by rw [hd_comm, hpx₂, hdz₃])
    have hda₁ : X₁.d a₁ = 0 := hiX_inj (by rw [hd_comm, hia₁, map_zero]; exact LinearMap.congr_fun X₂.d_comp_d x₂)
    -- `pY (f₂ x₂ + d v₂ - y) = f₃ z₃ + d w₃ - pY y = 0`
    have hdiff_p : pY.toFun (f₂.toFun x₂ + Y₂.d v₂ - y) = 0 := by
      rw [map_sub, map_add, hd_comm, ← h23', hpx₂, hpv₂, hdw₃]; abel
    obtain ⟨b₁, hb₁, hib₁⟩ := hY_ex m (f₂.toFun x₂ + Y₂.d v₂ - y)
      (sub_mem (add_mem (f₂.map_grading m x₂ hx₂) (Y₂.mem_grading_congr (by omega) (Y₂.d_mem _ v₂ hv₂))) hy)
      hdiff_p
    have hdb₁ : Y₁.d b₁ = f₁.toFun a₁ := hiY_inj (by
      rw [hd_comm, hib₁, map_sub, map_add, hd2 v₂, hdy, add_zero, sub_zero,
        ← hd_comm, ← hia₁, h12'])
    -- `f₁ a₁ = d b₁` ⇒ `a₁ = d c₁` by injectivity on `H^{m+1}`
    obtain ⟨c₁, hc₁, hdc₁⟩ :=
      (DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso f₁ hf₁ (m + 1)).2 a₁ ha₁ hda₁
        ⟨b₁, Y₁.mem_grading_congr (by omega) hb₁, hdb₁⟩
    -- `b₁ - f₁ c₁` is closed in `Y₁^m` ⇒ `b₁ - f₁ c₁ = f₁ c₁' + d u₁`
    have hc₁_m : c₁ ∈ X₁.grading m := X₁.mem_grading_congr (by omega) hc₁
    have hcl : Y₁.d (b₁ - f₁.toFun c₁) = 0 := by rw [map_sub, hdb₁, ← hd_comm, hdc₁, sub_self]
    obtain ⟨c₁', hc₁', hdc₁', u₁, hu₁, hdu₁⟩ :=
      (DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso f₁ hf₁ m).1 (b₁ - f₁.toFun c₁)
        (sub_mem hb₁ (f₁.map_grading m c₁ hc₁_m)) hcl
    refine ⟨x₂ - iX.toFun (c₁ + c₁'),
      sub_mem hx₂ (iX.map_grading m _ (add_mem hc₁_m hc₁')),
      by rw [map_sub, map_add, map_add, ← hd_comm, ← hd_comm, hdc₁, hdc₁', map_zero, add_zero, hia₁, sub_self],
      v₂ - iY.toFun u₁,
      sub_mem hv₂ (iY.map_grading _ u₁ hu₁), ?_⟩
    have hstep : Y₂.d (v₂ - iY.toFun u₁) = Y₂.d v₂ - iY.toFun (b₁ - f₁.toFun c₁ - f₁.toFun c₁') := by
      rw [map_sub, ← hd_comm, hdu₁]
    rw [hstep]
    simp only [map_sub, map_add, h12', hib₁]
    abel
  · -- Injectivity on `H^m`
    intro x hx hdx ⟨y, hy, hdy⟩
    have hpy : pY.toFun y ∈ Y₃.grading (m - 1) := pY.map_grading _ y hy
    have hdpy : Y₃.d (pY.toFun y) = f₃.toFun (pX.toFun x) := by rw [← hd_comm, hdy, h23']
    obtain ⟨z₃, hz₃, hdz₃⟩ :=
      (DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso f₃ hf₃ m).2 (pX.toFun x)
        (pX.map_grading m x hx) (by rw [← hd_comm, hdx, map_zero]) ⟨pY.toFun y, hpy, hdpy⟩
    obtain ⟨u₂, hu₂, hpu₂⟩ := hpX_surj (m - 1) z₃ hz₃
    -- `pX (x - d u₂) = 0` ⇒ `x - d u₂ = iX a₁`
    obtain ⟨a₁, ha₁, hia₁⟩ := hX_ex m (x - X₂.d u₂)
      (sub_mem hx (X₂.mem_grading_congr (by omega) (X₂.d_mem _ u₂ hu₂)))
      (by rw [map_sub, hd_comm, hpu₂, hdz₃, sub_self])
    have hda₁ : X₁.d a₁ = 0 := hiX_inj (by
      rw [hd_comm, hia₁, map_sub, hdx, hd2 u₂, sub_self, map_zero])
    -- `y - f₂ u₂` has `d(y - f₂ u₂) = iY (f₁ a₁)`, so `pY (y - f₂ u₂)` is closed in `Y₃^{m-1}`
    have hd_yf : Y₃.d (pY.toFun (y - f₂.toFun u₂)) = 0 := by
      rw [← hd_comm, map_sub, hdy, ← hd_comm, ← map_sub, ← hia₁, h12', hpY_iY]
    obtain ⟨c₃, hc₃, hdc₃, w₃, hw₃, hdw₃⟩ :=
      (DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso f₃ hf₃ (m - 1)).1
        (pY.toFun (y - f₂.toFun u₂))
        (pY.map_grading _ _ (sub_mem hy (f₂.map_grading _ u₂ hu₂))) hd_yf
    obtain ⟨v₂, hv₂, hpv₂⟩ := hpX_surj (m - 1) c₃ hc₃
    obtain ⟨q₂, hq₂, hpq₂⟩ := hpY_surj (m - 1 - 1) w₃ hw₃
    obtain ⟨r₁, hr₁, hir₁⟩ := hX_ex m (X₂.d v₂)
      (X₂.mem_grading_congr (by omega) (X₂.d_mem _ v₂ hv₂)) (by rw [hd_comm, hpv₂, hdc₃])
    have hpy_rem : pY.toFun (y - f₂.toFun (u₂ + v₂) - Y₂.d q₂) = 0 := by
      rw [map_sub, map_sub, map_add, map_add, ← h23' v₂, hpv₂, hd_comm pY q₂, hpq₂, hdw₃]
      rw [map_sub]; abel
    obtain ⟨b₁, hb₁, hib₁⟩ := hY_ex (m - 1) (y - f₂.toFun (u₂ + v₂) - Y₂.d q₂)
      (sub_mem (sub_mem hy (f₂.map_grading _ _ (add_mem hu₂ hv₂)))
        (Y₂.mem_grading_congr (by omega) (Y₂.d_mem _ q₂ hq₂))) hpy_rem
    have hdb₁ : Y₁.d b₁ = f₁.toFun (a₁ - r₁) := hiY_inj (by
      have hsub : f₂.toFun (x - X₂.d u₂) - f₂.toFun (X₂.d v₂) = iY.toFun (f₁.toFun a₁) - iY.toFun (f₁.toFun r₁) := by
        rw [← hia₁, ← hir₁, h12', h12']
      rw [hd_comm, hib₁, map_sub, map_sub, hdy, hd2 q₂, sub_zero, map_add, map_add,
        ← hd_comm f₂ u₂, ← hd_comm f₂ v₂, map_sub, map_sub]
      rw [map_sub] at hsub
      rw [← hsub]; abel)
    have hdar : X₁.d (a₁ - r₁) = 0 := hiX_inj (by
      rw [hd_comm, map_sub, hia₁, hir₁]
      simp only [map_sub, hdx, hd2 u₂, hd2 v₂, sub_self, map_zero])
    obtain ⟨t₁, ht₁, hdt₁⟩ :=
      (DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso f₁ hf₁ m).2 (a₁ - r₁)
        (sub_mem ha₁ hr₁) hdar ⟨b₁, hb₁, hdb₁⟩
    refine ⟨u₂ + v₂ + iX.toFun t₁, add_mem (add_mem hu₂ hv₂) (iX.map_grading _ t₁ ht₁), ?_⟩
    rw [map_add, map_add, ← hd_comm, hdt₁, map_sub, hia₁, hir₁]; abel

end TensorEvalTools

/-! ## Section 2: Word-length filtration on `freeExtDGA` and transfer of `leftIdemCut` / QI -/

section WordLengthFiltration

variable {R : Type} [CommRing R]

/-- Number of free-extension generators `g_i` appearing in an `ExtWord` (`ExtWord.weight` with
zero vertex weights). -/
abbrev extWordLen {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β ι : Type}
    [Fintype ι] [DecidableEq ι]
    {BS : GradedVertexBasis S n β} {F : FreeExtData S BS.idem ι}
    {u v : Fin n} (w : ExtWord BS F u v) : ℕ :=
  w.weight (fun _ ↦ 0)

/-- Number of free-extension generators in an `ExtIdx`. -/
abbrev extIdxLen {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β ι : Type}
    [Fintype ι] [DecidableEq ι]
    {BS : GradedVertexBasis S n β} {F : FreeExtData S BS.idem ι}
    (w : ExtIdx BS F) : ℕ :=
  w.2.2.weight (fun _ ↦ 0)

section GenericFreeExt

variable {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β ι : Type}
  [Fintype ι] [DecidableEq ι]
  (BS : GradedVertexBasis S n β) (F : FreeExtData S BS.idem ι)

private lemma support_freeExtMulLin_weight_le {wt : ι → ℕ} {k₁ k₂ : ℕ} {x y : ExtCarrier BS F}
    (hx : ∀ w ∈ x.support, w.weight wt ≤ k₁) (hy : ∀ w ∈ y.support, w.weight wt ≤ k₂) :
    ∀ z ∈ (freeExtMulLin BS F x y).support, z.weight wt ≤ k₁ + k₂ := by
  have h := support_freeExtMulLin_weight_lt (wt := wt) (k₁ := k₁ + 1) (k₂ := k₂)
    (fun w hw ↦ Nat.lt_succ_of_le (hx w hw)) hy
  intro z hz; exact Nat.le_of_lt_succ (by simpa [Nat.add_right_comm] using h z hz)

private lemma support_freeExtGenBoundary_len (i : ι) :
    ∀ z ∈ (freeExtGenBoundary BS F i).support, extIdxLen z ≤ 1 := by
  apply support_weight_of_add (wt := fun _ ↦ 0) (P := (· ≤ 1))
  · intro z hz; rw [support_freeExtOfS_weight (fun _ ↦ 0) (F.ω i) z hz]; omega
  · apply support_weight_of_sum (wt := fun _ ↦ 0) (P := (· ≤ 1))
    intro j _
    letI := freeExtRing BS F
    letI := freeExtAlgebra BS F
    induction F.K.δ j i using Env.induction_pt S with
    | h0 => intro z hz; simp at hz
    | hadd _ _ h₁ h₂ => rw [map_add]; exact support_weight_of_add (wt := fun _ ↦ 0) (P := (· ≤ 1)) h₁ h₂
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
      refine support_freeExtConsS_weight (wt := fun _ ↦ 0) (P := (· ≤ 1)) j _ fun z hz ↦ ?_
      have h0' := support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) (P := (· = 0))
        (BS.idem (F.vR j)) (support_freeExtOfS_weight (fun _ ↦ 0) s) z hz
      omega

private lemma support_freeExtDWord_len_le {u v : Fin n} (w : ExtWord BS F u v) :
    ∀ z ∈ (freeExtDWord BS F w).support, z.weight (fun _ ↦ 0) ≤ w.weight (fun _ ↦ 0) := by
  induction w with
  | base b =>
    intro z hz
    change z.weight (fun _ ↦ 0) ≤ 0
    rw [support_freeExtOfS_weight (fun _ ↦ 0) _ z hz]
  | cons b i _ rest ih =>
    dsimp only [freeExtDWord, ExtWord.weight]
    apply support_weight_of_add (wt := fun _ ↦ 0) (P := (· ≤ 0 + 1 + rest.weight (fun _ ↦ 0)))
    · apply support_weight_of_add (wt := fun _ ↦ 0) (P := (· ≤ 0 + 1 + rest.weight (fun _ ↦ 0)))
      · refine support_freeExtConsS_weight (wt := fun _ ↦ 0)
          (P := (· ≤ 0 + 1 + rest.weight (fun _ ↦ 0))) i (S.d (BS.basis b))
          (fun z hz ↦ ?_)
        rw [support_ofWord_eq ⟨F.vR i, _, rest⟩ z hz]
      · apply support_weight_of_zsmul (wt := fun _ ↦ 0)
          (P := (· ≤ 0 + 1 + rest.weight (fun _ ↦ 0)))
        have h := support_freeExtMulLin_weight_le BS F (wt := fun _ ↦ 0) (k₁ := 1)
          (k₂ := rest.weight (fun _ ↦ 0))
          (support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) (P := (· ≤ 1)) (BS.basis b)
            (support_freeExtGenBoundary_len BS F i))
          (fun z hz ↦ by rw [support_ofWord_eq ⟨F.vR i, _, rest⟩ z hz])
        intro z hz; have := h z hz; omega
    · apply support_weight_of_zsmul (wt := fun _ ↦ 0)
        (P := (· ≤ 0 + 1 + rest.weight (fun _ ↦ 0)))
      refine support_freeExtConsS_weight (wt := fun _ ↦ 0)
        (P := (· ≤ 0 + 1 + rest.weight (fun _ ↦ 0))) i _ fun z hz ↦ ?_
      have := ih z hz; omega

private lemma support_freeExtD_len_le {r : ℕ} {x : ExtCarrier BS F}
    (hx : ∀ w ∈ x.support, extIdxLen w ≤ r) :
    ∀ z ∈ (freeExtD BS F x).support, extIdxLen z ≤ r := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine support_weight_of_sum (wt := fun _ ↦ 0) (P := (· ≤ r)) _ _ fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord],
    map_smul, freeExtD_ofWord]
  exact support_weight_of_smul (wt := fun _ ↦ 0) (P := (· ≤ r)) _ fun z hz ↦
    (support_freeExtDWord_len_le BS F w.2.2 z hz).trans (hx w hw)

private lemma support_freeExtD_len_lt {r : ℕ} {x : ExtCarrier BS F}
    (hx : ∀ w ∈ x.support, extIdxLen w < r) :
    ∀ z ∈ (freeExtD BS F x).support, extIdxLen z < r := by
  cases r with
  | zero =>
    have hx0 : x = 0 := Finsupp.support_eq_empty.mp
      (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ Nat.not_lt_zero _ (hx w hw))
    rw [hx0, map_zero]; intro z hz; simp at hz
  | succ r =>
    exact fun z hz ↦ Nat.lt_succ_of_le
      (support_freeExtD_len_le BS F (fun w hw ↦ Nat.le_of_lt_succ (hx w hw)) z hz)

/-- Projection onto words of exact word length `r`. -/
abbrev lenProj (r : ℕ) : ExtCarrier BS F →ₗ[R] ExtCarrier BS F :=
  wtProj (fun _ ↦ 0) r

private lemma lenProj_mulLeftS (r : ℕ) (a : S.A) (x : ExtCarrier BS F) :
    lenProj BS F r (freeExtMulLeftS BS F a x) =
      freeExtMulLeftS BS F a (lenProj BS F r x) := by
  classical
  have heq : (lenProj BS F r).comp (freeExtMulLeftS BS F a) =
      (freeExtMulLeftS BS F a).comp (lenProj BS F r) :=
    freeExtCarrier_ext fun w ↦ by
      simp only [LinearMap.comp_apply, lenProj, wtProj_ofWord]
      by_cases hw : extIdxLen w = r
      · rw [if_pos hw]
        exact wtProj_eq_self (wt := fun _ ↦ 0) (K := r)
          (support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) (P := (· = r)) a
            (fun z hz ↦ by rw [support_ofWord_eq w z hz]; exact hw))
      · rw [if_neg hw, map_zero]
        exact wtProj_eq_zero (wt := fun _ ↦ 0) (K := r)
          (support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) (P := (· ≠ r)) a
            (fun z hz ↦ by rw [support_ofWord_eq w z hz]; exact hw))
  exact LinearMap.congr_fun heq x

private lemma lenProj_mul_eq (r₁ r₂ : ℕ) {x y : ExtCarrier BS F}
    (hx : ∀ w ∈ x.support, extIdxLen w = r₁) (hy : ∀ w ∈ y.support, extIdxLen w = r₂) :
    ∀ z ∈ (freeExtMulLin BS F x y).support, extIdxLen z = r₁ + r₂ := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine support_weight_of_sum (wt := fun _ ↦ 0) (P := (· = r₁ + r₂)) _ _ fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord],
    map_smul, LinearMap.smul_apply, freeExtMulLin_ofWord]
  exact support_weight_of_smul (wt := fun _ ↦ 0) (P := (· = r₁ + r₂)) _ fun z hz ↦ by
    rw [support_freeExtMulWordLeft_weight (wt := fun _ ↦ 0) w.2.2 hy z hz]
    exact congrArg (· + r₂) (hx w hw)

/-- `F_r (freeExtDGA BS F)`: submodule of elements supported on words of length `≤ r`. -/
def extFiltSub (r : ℕ) : Submodule R (ExtCarrier BS F) where
  carrier := { x | ∀ w ∈ x.support, extIdxLen w ≤ r }
  zero_mem' := fun _ h ↦ by simp at h
  add_mem' := fun hx hy w hw ↦ by
    classical exact (Finset.mem_union.mp (Finsupp.support_add hw)).elim (hx w) (hy w)
  smul_mem' := fun _ _ hx w hw ↦ hx w (Finsupp.support_smul hw)

def extSupportSub (P : ExtIdx BS F → Prop) : Submodule R (ExtCarrier BS F) where
  carrier := { x | ∀ w ∈ x.support, P w }
  zero_mem' := fun _ h ↦ by simp at h
  add_mem' := fun hx hy w hw ↦ by
    classical exact (Finset.mem_union.mp (Finsupp.support_add hw)).elim (hx w) (hy w)
  smul_mem' := fun _ _ hx w hw ↦ hx w (Finsupp.support_smul hw)

lemma extSupportGr_isInternal (P : ExtIdx BS F → Prop) :
    DirectSum.IsInternal (fun m : ℤ ↦ (freeExtGrading BS F m).comap (extSupportSub BS F P).subtype) := by
  classical
  letI : DirectSum.Decomposition (freeExtGrading BS F) := freeExtDecomposition BS F
  let proj : ExtCarrier BS F →ₗ[R] ExtCarrier BS F :=
    freeExtLiftWord BS F fun w ↦ if P w then freeExtOfWord BS F w else 0
  have hproj_apply : ∀ (x : ExtCarrier BS F) (w : ExtIdx BS F),
      proj x w = if P w then x w else 0 := fun x w ↦ by
    conv_lhs => rw [← Finsupp.sum_single x, Finsupp.sum, map_sum,
      GradedVertexBasis.finsupp_sum_apply]
    have hterm : ∀ u ∈ x.support, proj (Finsupp.single u (x u)) w =
        if u = w ∧ P w then x u else 0 := fun u _ ↦ by
      rw [show Finsupp.single u (x u) = x u • freeExtOfWord BS F u by simp [freeExtOfWord],
        map_smul, Finsupp.smul_apply, freeExtLiftWord_ofWord]
      by_cases huw : u = w
      · subst huw; by_cases hP : P u <;> simp [freeExtOfWord, hP]
      · by_cases hP : P u <;> simp [freeExtOfWord, hP, huw, Finsupp.single_eq_of_ne huw]
    rw [Finset.sum_congr rfl hterm]
    by_cases hwx : w ∈ x.support
    · rw [Finset.sum_eq_single w (fun u _ hu ↦ by simp [hu]) (fun h ↦ absurd hwx h)]; simp
    · rw [Finsupp.notMem_support_iff.mp hwx, ite_self]
      exact Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ w from fun h ↦ hwx (h ▸ hu)]
  refine isInternal_fixed_comap (freeExtGrading BS F) (extSupportSub BS F P) proj ?_ ?_
  · intro x
    refine ⟨fun hx ↦ Finsupp.ext fun w ↦ ?_, fun hx w hw ↦ ?_⟩
    · rw [hproj_apply]; by_cases hwx : w ∈ x.support
      · rw [if_pos (hx w hwx)]
      · rw [Finsupp.notMem_support_iff.mp hwx, ite_self]
    · by_contra hPw
      have := congrArg (fun f : ExtCarrier BS F ↦ f w) hx
      rw [hproj_apply, if_neg hPw] at this
      exact Finsupp.mem_support_iff.mp hw this.symm
  · intro m x hx w hw
    have hwx : w ∈ x.support := by
      rw [Finsupp.mem_support_iff, hproj_apply] at hw
      exact Finsupp.mem_support_iff.mpr fun h0 ↦ hw (by simp [h0])
    exact hx w hwx

private lemma extFiltGr_isInternal (r : ℕ) :
    DirectSum.IsInternal (fun m : ℤ ↦ (freeExtGrading BS F m).comap (extFiltSub BS F r).subtype) :=
  extSupportGr_isInternal BS F (fun w ↦ extIdxLen w ≤ r)

lemma wtSubGr_isInternal (wt : ι → ℕ) (r : ℕ) :
    DirectSum.IsInternal (fun m : ℤ ↦ (freeExtGrading BS F m).comap (wtSub BS F wt r).subtype) := by
  have heq : wtSub BS F wt r = extSupportSub BS F (fun w ↦ w.weight wt = r) :=
    Submodule.ext fun x ↦ mem_wtSub_iff
  rw [heq]; exact extSupportGr_isInternal BS F (fun w ↦ w.weight wt = r)

/-- `F_r (freeExtDGA BS F)` as a right DG `S`-module. -/
private def extFiltMod (r : ℕ) : DifferentialGradedModule.{0, 0, 0} S :=
  let decomp := (extFiltGr_isInternal BS F r).chooseDecomposition
  let rmod : Module S.Aᵐᵒᵖ (extFiltSub BS F r) :=
    { smul := fun s x ↦ ⟨freeExtMulLin BS F x.1 (freeExtOfS BS F s.unop),
        support_freeExtMulLin_ofS_right (wt := fun _ ↦ 0) (P := (· ≤ r)) (fun w hw ↦ x.2 w hw) s.unop⟩
      one_smul := fun x ↦ Subtype.ext (freeExtMulLin_one_right x.1)
      mul_smul := fun a b x ↦ Subtype.ext (by
        change freeExtMulLin BS F x.1 (freeExtOfS BS F (b.unop * a.unop)) =
          freeExtMulLin BS F (freeExtMulLin BS F x.1 (freeExtOfS BS F b.unop)) (freeExtOfS BS F a.unop)
        rw [freeExtMulLin_assoc, freeExtMulLin_ofS, freeExtMulLeftS_ofS])
      smul_zero := fun _ ↦ Subtype.ext (by change freeExtMulLin BS F 0 _ = 0; simp)
      smul_add := fun a x y ↦ Subtype.ext (by
        change freeExtMulLin BS F (x.1 + y.1) (freeExtOfS BS F a.unop) =
          freeExtMulLin BS F x.1 (freeExtOfS BS F a.unop) + freeExtMulLin BS F y.1 (freeExtOfS BS F a.unop)
        rw [map_add, LinearMap.add_apply])
      add_smul := fun a b x ↦ Subtype.ext (by
        change freeExtMulLin BS F x.1 (freeExtOfS BS F (a.unop + b.unop)) =
          freeExtMulLin BS F x.1 (freeExtOfS BS F a.unop) + freeExtMulLin BS F x.1 (freeExtOfS BS F b.unop)
        rw [map_add, map_add])
      zero_smul := fun x ↦ Subtype.ext (by
        change freeExtMulLin BS F x.1 (freeExtOfS BS F (0 : S.A)) = 0; simp) }
  letI : Module S.Aᵐᵒᵖ (extFiltSub BS F r) := rmod
  letI : DirectSum.Decomposition (fun m : ℤ ↦ (freeExtGrading BS F m).comap (extFiltSub BS F r).subtype) := decomp
  { M := extFiltSub BS F r
    rmodule := rmod
    isScalarTower := ⟨fun c a x ↦ Subtype.ext (by
      change freeExtMulLin BS F x.1 (freeExtOfS BS F (c • a.unop)) = _
      rw [map_smul, map_smul]; rfl)⟩
    grading := fun m ↦ (freeExtGrading BS F m).comap (extFiltSub BS F r).subtype
    decomposition := decomp
    smul_mem := fun _ _ _ _ hx hs ↦ freeExtMulLin_mem hx (freeExtOfS_mem hs)
    d :=
      { toFun := fun x ↦ ⟨freeExtD BS F x.1, support_freeExtD_len_le BS F x.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun c _ ↦ Subtype.ext (map_smul _ c _) }
    d_mem := fun m (x : extFiltSub BS F r) hx ↦ by
      have hx' : x.1 ∈ freeExtGrading BS F m := hx
      exact freeExtD_mem BS F m x.1 hx'
    d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (freeExtD_comp_d BS F) x.1)
    leibniz := fun m p x s hx hs ↦ Subtype.ext (by
      change freeExtD BS F (freeExtMulLin BS F x.1 (freeExtOfS BS F s)) =
        freeExtMulLin BS F (freeExtD BS F x.1) (freeExtOfS BS F s) +
          (m.negOnePow : ℤ) • freeExtMulLin BS F x.1 (freeExtOfS BS F (S.d s))
      have hl := freeExtD_leibniz BS F m p x.1 (freeExtOfS BS F s) hx (freeExtOfS_mem hs)
      change freeExtD BS F (freeExtMulLin BS F x.1 (freeExtOfS BS F s)) =
        freeExtMulLin BS F (freeExtD BS F x.1) (freeExtOfS BS F s) +
          (m.negOnePow : ℤ) • freeExtMulLin BS F x.1 (freeExtD BS F (freeExtOfS BS F s)) at hl
      rwa [freeExtD_ofS] at hl) }

/-- `gr_r (freeExtDGA BS F)`: exact word-length `r` graded piece as a right DG `S`-module. -/
def extGrMod (r : ℕ) : DifferentialGradedModule.{0, 0, 0} S :=
  letI decomp : DirectSum.Decomposition (fun m ↦ (freeExtGrading BS F m).comap (wtSub BS F (fun _ ↦ 0) r).subtype) :=
    (wtSubGr_isInternal BS F (fun _ ↦ 0) r).chooseDecomposition
  let rmod : Module S.Aᵐᵒᵖ (wtSub BS F (fun _ ↦ 0) r) :=
    { smul := fun s x ↦ ⟨freeExtMulLin BS F x.1 (freeExtOfS BS F s.unop), by
        change wtProj (fun _ ↦ 0) r _ = _; rw [wtProj_mul_ofS, x.2]⟩
      one_smul := fun x ↦ Subtype.ext (freeExtMulLin_one_right x.1)
      mul_smul := fun a b x ↦ Subtype.ext (by
        change freeExtMulLin BS F x.1 (freeExtOfS BS F (b.unop * a.unop)) =
          freeExtMulLin BS F (freeExtMulLin BS F x.1 (freeExtOfS BS F b.unop)) (freeExtOfS BS F a.unop)
        rw [freeExtMulLin_assoc, freeExtMulLin_ofS, freeExtMulLeftS_ofS])
      smul_zero := fun _ ↦ Subtype.ext (by change freeExtMulLin BS F 0 _ = 0; simp)
      smul_add := fun a x y ↦ Subtype.ext (by
        change freeExtMulLin BS F (x.1 + y.1) (freeExtOfS BS F a.unop) =
          freeExtMulLin BS F x.1 (freeExtOfS BS F a.unop) + freeExtMulLin BS F y.1 (freeExtOfS BS F a.unop)
        rw [map_add, LinearMap.add_apply])
      add_smul := fun a b x ↦ Subtype.ext (by
        change freeExtMulLin BS F x.1 (freeExtOfS BS F (a.unop + b.unop)) =
          freeExtMulLin BS F x.1 (freeExtOfS BS F a.unop) + freeExtMulLin BS F x.1 (freeExtOfS BS F b.unop)
        rw [map_add, map_add])
      zero_smul := fun x ↦ Subtype.ext (by
        change freeExtMulLin BS F x.1 (freeExtOfS BS F (0 : S.A)) = 0; simp) }
  letI : Module S.Aᵐᵒᵖ (wtSub BS F (fun _ ↦ 0) r) := rmod
  haveI : IsScalarTower R S.Aᵐᵒᵖ (wtSub BS F (fun _ ↦ 0) r) := ⟨fun c a x ↦ Subtype.ext (by
    change freeExtMulLin BS F x.1 (freeExtOfS BS F (c • a.unop)) = _
    rw [map_smul, map_smul]; rfl)⟩
  { M := wtSub BS F (fun _ ↦ 0) r
    rmodule := rmod
    grading := fun m ↦ (freeExtGrading BS F m).comap (wtSub BS F (fun _ ↦ 0) r).subtype
    decomposition := decomp
    smul_mem := fun _ _ _ _ hx hs ↦ freeExtMulLin_mem hx (freeExtOfS_mem hs)
    d :=
      { toFun := fun x ↦ ⟨wtProj (fun _ ↦ 0) r (freeExtD BS F x.1),
          wtProj_eq_self (support_wtProj (fun _ ↦ 0) r _)⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
        map_smul' := fun c _ ↦ Subtype.ext (by simp [map_smul]) }
    d_mem := fun m (x : wtSub BS F (fun _ ↦ 0) r) hx ↦ by
      have hx' : x.1 ∈ freeExtGrading BS F m := hx
      exact wtProj_mem_grading (fun _ ↦ 0) r (freeExtD_mem BS F m x.1 hx')
    d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (by
      change wtProj (fun _ ↦ 0) r (freeExtD BS F (wtProj (fun _ ↦ 0) r (freeExtD BS F x.1))) = 0
      have hx_le : ∀ w ∈ (freeExtD BS F x.1).support, extIdxLen w ≤ r :=
        support_freeExtD_len_le BS F (fun w hw ↦ (mem_wtSub_iff.mp x.2 w hw).le)
      have hrem : wtProj (fun _ ↦ 0) r (freeExtD BS F
          (freeExtD BS F x.1 - wtProj (fun _ ↦ 0) r (freeExtD BS F x.1))) = 0 :=
        wtProj_eq_zero fun w hw ↦
          Nat.ne_of_lt (support_freeExtD_len_lt BS F (support_sub_wtProj_lt hx_le) w hw)
      have hdd : freeExtD BS F (freeExtD BS F x.1) = 0 :=
        LinearMap.congr_fun (freeExtD_comp_d BS F) x.1
      rw [map_sub, hdd, zero_sub, map_neg, neg_eq_zero] at hrem
      exact hrem)
    leibniz := fun m p x s hx hs ↦ Subtype.ext (by
      change wtProj (fun _ ↦ 0) r (freeExtD BS F (freeExtMulLin BS F x.1 (freeExtOfS BS F s))) =
        freeExtMulLin BS F (wtProj (fun _ ↦ 0) r (freeExtD BS F x.1)) (freeExtOfS BS F s) +
          (m.negOnePow : ℤ) • freeExtMulLin BS F x.1 (freeExtOfS BS F (S.d s))
      have hl := freeExtD_leibniz BS F m p x.1 (freeExtOfS BS F s) hx (freeExtOfS_mem hs)
      change freeExtD BS F (freeExtMulLin BS F x.1 (freeExtOfS BS F s)) =
        freeExtMulLin BS F (freeExtD BS F x.1) (freeExtOfS BS F s) +
          (m.negOnePow : ℤ) • freeExtMulLin BS F x.1 (freeExtD BS F (freeExtOfS BS F s)) at hl
      rw [hl, map_add, map_zsmul, freeExtD_ofS, wtProj_mul_ofS, wtProj_mul_ofS, x.2]) }

/-- `gr_r (freeExtDGA BS F)` as a DG `(S, S)`-bimodule via left multiplication `freeExtMulLeftS`. -/
private def extGrBim (r : ℕ) : Bimodule S S :=
  letI lmod : Module S.A (extGrMod BS F r).M :=
    { smul := fun s x ↦ ⟨freeExtMulLeftS BS F s x.1, mem_wtSub_iff.mpr
        (support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) (P := (· = r)) s (mem_wtSub_iff.mp x.2))⟩
      one_smul := fun x ↦ Subtype.ext (freeExtMulLeftS_one x.1)
      mul_smul := fun a b x ↦ Subtype.ext (freeExtMulLeftS_assoc a b x.1).symm
      smul_zero := fun _ ↦ Subtype.ext (map_zero _)
      smul_add := fun a x y ↦ Subtype.ext (by
        change freeExtMulLeftS BS F a (x.1 + y.1) = freeExtMulLeftS BS F a x.1 + freeExtMulLeftS BS F a y.1
        rw [map_add])
      add_smul := fun a b x ↦ Subtype.ext (by
        change freeExtMulLeftS BS F (a + b) x.1 = freeExtMulLeftS BS F a x.1 + freeExtMulLeftS BS F b x.1
        rw [map_add, LinearMap.add_apply])
      zero_smul := fun _ ↦ Subtype.ext (by change freeExtMulLeftS BS F 0 _ = 0; simp) }
  haveI : IsScalarTower R S.A (extGrMod BS F r).M := ⟨fun c a x ↦ Subtype.ext (by
    change freeExtMulLeftS BS F (c • a) x.1 = c • freeExtMulLeftS BS F a x.1
    rw [map_smul, LinearMap.smul_apply])⟩
  bimoduleOfAction (extGrMod BS F r)
    (fun m p s x hs hx ↦ show freeExtMulLeftS BS F s x.1 ∈ freeExtGrading BS F (m + p) from by
      rw [← freeExtMulLin_ofS s x.1]
      exact freeExtMulLin_mem (freeExtOfS_mem hs) hx)
    (fun m p s x hs hx ↦ Subtype.ext (by
      change lenProj BS F r (freeExtD BS F (freeExtMulLeftS BS F s x.1)) =
        freeExtMulLeftS BS F (S.d s) x.1 +
          (m.negOnePow : ℤ) • freeExtMulLeftS BS F s (lenProj BS F r (freeExtD BS F x.1))
      rw [← freeExtMulLin_ofS s x.1,
        show freeExtD BS F (freeExtMulLin BS F (freeExtOfS BS F s) x.1) =
          freeExtMulLin BS F (freeExtOfS BS F (S.d s)) x.1 +
            (m.negOnePow : ℤ) • freeExtMulLin BS F (freeExtOfS BS F s) (freeExtD BS F x.1) from by
          have hl := freeExtD_leibniz BS F m p (freeExtOfS BS F s) x.1 (freeExtOfS_mem hs) hx
          change freeExtD BS F (freeExtMulLin BS F (freeExtOfS BS F s) x.1) =
            freeExtMulLin BS F (freeExtD BS F (freeExtOfS BS F s)) x.1 +
              (m.negOnePow : ℤ) • freeExtMulLin BS F (freeExtOfS BS F s) (freeExtD BS F x.1) at hl
          rwa [freeExtD_ofS] at hl,
        map_add, map_zsmul, freeExtMulLin_ofS, freeExtMulLin_ofS, lenProj_mulLeftS, lenProj_mulLeftS,
        show lenProj BS F r x.1 = x.1 from x.2]))
    (fun s a x ↦ Subtype.ext (by
      change freeExtMulLeftS BS F s (freeExtMulLin BS F x.1 (freeExtOfS BS F a)) =
        freeExtMulLin BS F (freeExtMulLeftS BS F s x.1) (freeExtOfS BS F a)
      rw [← freeExtMulLin_ofS, ← freeExtMulLin_ofS, freeExtMulLin_assoc]))

/-- Strict right DG `S`-module isomorphism `regularModule S ≅ extGrMod BS F 0`. -/
private def extGrZeroIso : regularModule S ≅ extGrMod BS F 0 := by
  let invL : ExtCarrier BS F →ₗ[R] S.A :=
    freeExtLiftWord BS F fun w ↦ match w with
      | ⟨_, _, .base b⟩ => BS.basis b
      | ⟨_, _, .cons _ _ _ _⟩ => 0
  have hinv_ofS : ∀ a : S.A, invL (freeExtOfS BS F a) = a := fun a ↦ by
    rw [← BS.sum_repr_support a, map_sum, map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [map_smul, freeExtOfS_basis, invL, freeExtLiftWord_ofWord]
  have hofS_inv : ∀ x : (extGrMod BS F 0).M, freeExtOfS BS F (invL x.1) = x.1 := fun x ↦ by
    rw [← Finsupp.sum_single x.1, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [show Finsupp.single w (x.1 w) = x.1 w • freeExtOfWord BS F w by simp [freeExtOfWord], map_smul, map_smul]
    congr 1
    have hw0 := mem_wtSub_iff.mp x.2 w hw
    rcases w with ⟨u, v, ⟨b⟩ | ⟨b, j, hb, rest⟩⟩
    · simp [invL, freeExtLiftWord_ofWord, freeExtOfS_basis]
    · exfalso; change 0 + 1 + rest.weight (fun _ ↦ 0) = 0 at hw0; omega
  let hom : regularModule S ⟶ extGrMod BS F 0 :=
    { toFun :=
        { toFun := fun a ↦ ⟨freeExtOfS BS F a, mem_wtSub_iff.mpr (support_freeExtOfS_weight _ a)⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun c _ ↦ Subtype.ext (map_smul _ c _) }
      map_smul := fun a s ↦ Subtype.ext (by
        change freeExtOfS BS F ((a : S.A) * s) = freeExtMulLin BS F (freeExtOfS BS F a) (freeExtOfS BS F s)
        rw [freeExtMulLin_ofS, freeExtMulLeftS_ofS])
      map_grading := fun _ _ ha ↦ freeExtOfS_mem ha
      map_d := LinearMap.ext fun a ↦ Subtype.ext (by
        change freeExtOfS BS F (S.d a) = wtProj (fun _ ↦ 0) 0 (freeExtD BS F (freeExtOfS BS F a))
        rw [freeExtD_ofS, wtProj_eq_self (support_freeExtOfS_weight _ _)]) }
  exact
    { hom := hom
      inv :=
        { toFun := invL.comp (wtSub BS F (fun _ ↦ 0) 0).subtype
          map_smul := fun x s ↦ by
            have := congrArg invL (show freeExtMulLin BS F x.1 (freeExtOfS BS F s) =
                freeExtOfS BS F (invL x.1 * s) by
              conv_lhs => rw [← hofS_inv x]
              rw [freeExtMulLin_ofS, freeExtMulLeftS_ofS])
            exact this.trans (hinv_ofS _)
          map_grading := fun m x hx ↦ show invL x.1 ∈ S.grading m from by
            have hx' : x.1 ∈ freeExtGrading BS F m := hx
            rw [← hofS_inv x] at hx'
            rw [← BS.sum_repr_support (invL x.1)]
            refine Submodule.sum_mem _ fun b hb ↦ ?_
            have hsup : ⟨BS.bLeft b, BS.bRight b, .base b⟩ ∈ (freeExtOfS BS F (invL x.1)).support := by
              rw [← BS.sum_repr_support (invL x.1), map_sum, Finsupp.mem_support_iff,
                GradedVertexBasis.finsupp_sum_apply]
              rw [Finset.sum_eq_single b]
              · simp [freeExtOfS_basis, freeExtOfWord, Finsupp.mem_support_iff.mp hb]
              · intro c _ hcb
                rw [map_smul, freeExtOfS_basis, freeExtOfWord, Finsupp.smul_apply,
                  Finsupp.single_eq_of_ne (fun h ↦ hcb.symm (Option.some.inj (congrArg
                    (fun t : ExtIdx BS F ↦ match t with | ⟨_, _, .base e⟩ => some e | _ => none) h))),
                  smul_zero]
              · intro h; exact absurd hb h
            have hdeg := hx' _ hsup
            exact Submodule.smul_mem _ _ (dga_mem_congr hdeg (BS.basis_mem b))
          map_d := LinearMap.ext fun x ↦ by
            change invL (wtProj (fun _ ↦ 0) 0 (freeExtD BS F x.1)) = S.d (invL x.1)
            conv_lhs => rw [← hofS_inv x]
            rw [freeExtD_ofS, wtProj_eq_self (support_freeExtOfS_weight _ _), hinv_ofS] }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun a ↦ hinv_ofS a)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext (hofS_inv x)) }

/-- Strict filtration inclusion `extFiltMod BS F r ⟶ extFiltMod BS F (r + 1)`. -/
private def extFiltIncl (r : ℕ) : extFiltMod BS F r ⟶ extFiltMod BS F (r + 1) where
  toFun :=
    { toFun := fun x ↦ ⟨x.1, fun w hw ↦ Nat.le_succ_of_le (x.2 w hw)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_smul := fun _ _ ↦ rfl
  map_grading := fun _ _ hx ↦ hx
  map_d := rfl

/-- Strict filtration projection `extFiltMod BS F (r + 1) ⟶ extGrMod BS F (r + 1)`. -/
private def extFiltProj (r : ℕ) : extFiltMod BS F (r + 1) ⟶ extGrMod BS F (r + 1) where
  toFun :=
    { toFun := fun x ↦ ⟨wtProj (fun _ ↦ 0) (r + 1) x.1,
        wtProj_eq_self (support_wtProj (fun _ ↦ 0) (r + 1) _)⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul _ c _) }
  map_smul := fun x s ↦ Subtype.ext (wtProj_mul_ofS (fun _ ↦ 0) (r + 1) x.1 s)
  map_grading := fun _ _ hx ↦ wtProj_mem_grading (fun _ ↦ 0) (r + 1) hx
  map_d := LinearMap.ext fun x ↦ Subtype.ext (by
    change wtProj (fun _ ↦ 0) (r + 1) (freeExtD BS F x.1) =
      wtProj (fun _ ↦ 0) (r + 1) (freeExtD BS F (wtProj (fun _ ↦ 0) (r + 1) x.1))
    have hrem : wtProj (fun _ ↦ 0) (r + 1) (freeExtD BS F
        (x.1 - wtProj (fun _ ↦ 0) (r + 1) x.1)) = 0 :=
      wtProj_eq_zero fun w hw ↦
        Nat.ne_of_lt (support_freeExtD_len_lt BS F (support_sub_wtProj_lt x.2) w hw)
    rw [map_sub, map_sub, sub_eq_zero] at hrem
    exact hrem)

/-- Strict inclusion `extFiltMod BS F r ⟶ restrictScalars (freeExtIncl BS F) (regularModule (freeExtDGA BS F))`. -/
private def extFiltToReg (r : ℕ) :
    extFiltMod BS F r ⟶ restrictScalars (freeExtIncl BS F) (regularModule (freeExtDGA BS F)) where
  toFun := (extFiltSub BS F r).subtype
  map_smul := fun _ _ ↦ rfl
  map_grading := fun _ _ hx ↦ hx
  map_d := rfl

/-- Descend a `BalancedBilinearMap` along the universal property of `tensorObj`. -/
private def descBalanced {A B : DifferentialGradedAlgebra.{0, 0} R}
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : Bimodule A B}
    {P : DifferentialGradedModule.{0, 0, 0} B} (t : BalancedBilinearMap M N P) :
    tensorObj N M ⟶ P :=
  ((tensorDGFunctor N).universal M P t).choose

private lemma descBalanced_pure {A B : DifferentialGradedAlgebra.{0, 0} R}
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : Bimodule A B}
    {P : DifferentialGradedModule.{0, 0, 0} B} (t : BalancedBilinearMap M N P)
    (x : M.M) (y : N.rightModule.M) :
    (descBalanced t).toFun (pureT (J := N) M x y) = t.toLinearMap x y :=
  ((tensorDGFunctor N).universal M P t).choose_spec.1 x y

/-- Upgrade a bijective grading-preserving strict morphism of right DG modules to an isomorphism. -/
private def dgIsoOfInv {A : DifferentialGradedAlgebra.{0, 0} R}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (f : X ⟶ Y) (g : Y.M →ₗ[R] X.M)
    (hfg : ∀ x, g (f.toFun x) = x) (hgf : ∀ y, f.toFun (g y) = y)
    (hgr : ∀ n y, y ∈ Y.grading n → g y ∈ X.grading n) : X ≅ Y where
  hom := f
  inv :=
    { toFun := g
      map_smul := fun y a ↦ by
        have h := f.map_smul (g y) a
        rw [hgf] at h
        rw [← hfg (op a • g y), h]
      map_grading := hgr
      map_d := LinearMap.ext fun y ↦ by
        change g (Y.d y) = X.d (g y)
        have hd := LinearMap.congr_fun f.map_d (g y)
        simp only [LinearMap.comp_apply, hgf] at hd
        rw [← hfg (X.d (g y)), hd] }
  hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hfg)
  inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hgf)

/-- Homotopical projectivity is preserved by graded right-`A`-linearly split short exact sequences. -/
private lemma kProj_of_splitSes {A : DifferentialGradedAlgebra.{0, 0} R}
    {X₁ X₂ X₃ : DifferentialGradedModule.{0, 0, 0} A}
    (i : X₁ ⟶ X₂) (p : X₂ ⟶ X₃)
    (r : X₂.M →ₗ[A.Aᵐᵒᵖ] X₁.M) (s : X₃.M →ₗ[A.Aᵐᵒᵖ] X₂.M)
    (hr_gr : ∀ m x, x ∈ X₂.grading m → r x ∈ X₁.grading m)
    (hs_gr : ∀ m z, z ∈ X₃.grading m → s z ∈ X₂.grading m)
    (hri : ∀ a, r (i.toFun a) = a) (hps : ∀ z, p.toFun (s z) = z)
    (hpi : ∀ a, p.toFun (i.toFun a) = 0)
    (hsplit : ∀ x, i.toFun (r x) + s (p.toFun x) = x)
    (h1 : kProj A X₁) (h3 : kProj A X₃) : kProj A X₂ := by
  refine (General.leftOrthogonal_acyclic_iff X₂).2 fun N hN f ↦ ?_
  obtain ⟨H₁, hH₁_gr, hH₁_eq⟩ := (General.isNullHomotopic_iff_homotopic_zero (i ≫ f)).mpr
    ((General.leftOrthogonal_acyclic_iff X₁).1 h1 N hN (i ≫ f))
  let h₁ : X₂.M →ₗ[A.Aᵐᵒᵖ] N.M := H₁.comp r
  let g_fun : X₂.M →ₗ[R] N.M :=
    { toFun := fun x ↦ f.toFun x - (N.d (h₁ x) + h₁ (X₂.d x))
      map_add' := fun _ _ ↦ by simp only [map_add]; abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, map_smul, smul_add, smul_sub, LinearMap.map_smul_of_tower] }
  have hg_zero : ∀ a, g_fun (i.toFun a) = 0 := fun a ↦ by
    change f.toFun (i.toFun a) - (N.d (H₁ (r (i.toFun a))) + H₁ (r (X₂.d (i.toFun a)))) = 0
    have hd : X₂.d (i.toFun a) = i.toFun (X₁.d a) := (LinearMap.congr_fun i.map_d a).symm
    rw [hri, hd, hri]
    exact sub_eq_zero.mpr (hH₁_eq a)
  let g₃ : X₃ ⟶ N :=
    { toFun :=
        { toFun := fun z ↦ g_fun (s z)
          map_add' := fun _ _ ↦ by rw [map_add, map_add]
          map_smul' := fun c z ↦ by
            simp only [RingHom.id_apply, LinearMap.map_smul_of_tower, map_smul] }
      map_smul := fun z a ↦ by
        change f.toFun (s (op a • z)) - (N.d (h₁ (s (op a • z))) + h₁ (X₂.d (s (op a • z)))) =
          op a • (f.toFun (s z) - (N.d (h₁ (s z)) + h₁ (X₂.d (s z))))
        induction z using DirectSum.Decomposition.inductionOn X₃.grading with
        | zero => simp only [smul_zero, map_zero, add_zero, sub_self]
        | add z₁ z₂ hz₁ hz₂ =>
          simp only [smul_add, map_add] at hz₁ hz₂ ⊢
          calc _ = (f.toFun (s (op a • z₁)) - (N.d (h₁ (s (op a • z₁))) + h₁ (X₂.d (s (op a • z₁))))) +
                (f.toFun (s (op a • z₂)) - (N.d (h₁ (s (op a • z₂))) + h₁ (X₂.d (s (op a • z₂))))) := by abel
            _ = _ := by rw [hz₁, hz₂, ← smul_add]; congr 1; abel
        | @homogeneous m z =>
          rw [map_smul s (op a) z.1, f.map_smul, map_smul h₁ (op a)]
          have hmem_h1 : h₁ (s z.1) ∈ N.grading (m - 1) := hH₁_gr m _ (hr_gr m _ (hs_gr m z.1 z.2))
          rw [DGModule.leibniz_any X₂ (hs_gr m z.1 z.2) a,
            DGModule.leibniz_any N hmem_h1 a,
            map_add h₁, map_smul h₁, map_zsmul h₁, smul_sub, smul_add]
          rw [map_smul h₁ (op (A.d a)), show ((m - 1).negOnePow : ℤ) = -(m.negOnePow : ℤ) from by
            have h := fte_negOnePow_succ (m - 1); rw [sub_add_cancel] at h; omega, neg_smul]
          abel
      map_grading := fun m z hz ↦ by
        refine sub_mem (f.map_grading m _ (hs_gr m z hz)) (add_mem ?_ ?_)
        · have h1 := N.d_mem (m - 1) _ (hH₁_gr m _ (hr_gr m _ (hs_gr m z hz)))
          exact N.mem_grading_congr (by omega) h1
        · have h2 := hH₁_gr (m + 1) _ (hr_gr (m + 1) _ (X₂.d_mem m _ (hs_gr m z hz)))
          exact N.mem_grading_congr (by omega) h2
      map_d := LinearMap.ext fun z ↦ by
        have hfac : ∀ x, g_fun (s (p.toFun x)) = g_fun x := fun x ↦ by
          have := congrArg g_fun (hsplit x)
          rw [map_add, hg_zero, zero_add] at this
          exact this
        have hps_d : s (p.toFun (X₂.d (s z))) = s (X₃.d z) := by
          have hd : p.toFun (X₂.d (s z)) = X₃.d (p.toFun (s z)) := LinearMap.congr_fun p.map_d (s z)
          rw [hd, hps]
        change g_fun (s (X₃.d z)) = N.d (g_fun (s z))
        rw [← hps_d, hfac]
        change f.toFun (X₂.d (s z)) - (N.d (h₁ (X₂.d (s z))) + h₁ (X₂.d (X₂.d (s z)))) =
          N.d (f.toFun (s z) - (N.d (h₁ (s z)) + h₁ (X₂.d (s z))))
        rw [map_sub, map_add, show X₂.d (X₂.d (s z)) = 0 from LinearMap.congr_fun X₂.d_comp_d _,
          show N.d (N.d (h₁ (s z))) = 0 from LinearMap.congr_fun N.d_comp_d _, map_zero,
          show f.toFun (X₂.d (s z)) = N.d (f.toFun (s z)) from LinearMap.congr_fun f.map_d (s z)]
        abel }
  obtain ⟨H₃, hH₃_gr, hH₃_eq⟩ := (General.isNullHomotopic_iff_homotopic_zero g₃).mpr
    ((General.leftOrthogonal_acyclic_iff X₃).1 h3 N hN g₃)
  let pA : X₂.M →ₗ[A.Aᵐᵒᵖ] X₃.M :=
    { toFun := p.toFun, map_add' := p.toFun.map_add, map_smul' := fun a x ↦ p.map_smul x a.unop }
  refine (General.isNullHomotopic_iff_homotopic_zero f).mp
    ⟨h₁ + H₃.comp pA, fun m x hx ↦ add_mem (hH₁_gr m _ (hr_gr m x hx)) (hH₃_gr m _ (p.map_grading m x hx)),
      fun x ↦ ?_⟩
  have hfac : g_fun x = g₃.toFun (p.toFun x) := by
    have := congrArg g_fun (hsplit x)
    rw [map_add, hg_zero, zero_add] at this
    exact this.symm
  have hd_p : pA (X₂.d x) = X₃.d (p.toFun x) := LinearMap.congr_fun p.map_d x
  have h3x := hH₃_eq (p.toFun x)
  change f.toFun x = N.d (h₁ x + H₃ (pA x)) + (h₁ (X₂.d x) + H₃ (pA (X₂.d x)))
  rw [map_add, hd_p]
  change f.toFun x - (N.d (h₁ x) + h₁ (X₂.d x)) = g₃.toFun (p.toFun x) at hfac
  have h3x' : g₃.toFun (p.toFun x) = N.d (H₃ (pA x)) + H₃ (X₃.d (p.toFun x)) := h3x
  rw [h3x'] at hfac
  refine eq_of_sub_eq_zero ?_
  calc f.toFun x - (N.d (h₁ x) + N.d (H₃ (pA x)) + (h₁ (X₂.d x) + H₃ (X₃.d (p.toFun x))))
      = (f.toFun x - (N.d (h₁ x) + h₁ (X₂.d x))) - (N.d (H₃ (pA x)) + H₃ (X₃.d (p.toFun x))) := by abel
    _ = 0 := by rw [hfac, sub_self]

private lemma lact_extGrBim (k : ℕ) {m : ℤ} {a : S.A} (ha : a ∈ S.grading m)
    (u : (extGrMod BS F k).M) :
    lact (extGrBim BS F k) a u =
      ⟨freeExtMulLeftS BS F a u.1, mem_wtSub_iff.mpr
        (support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) (P := (· = k)) a (mem_wtSub_iff.mp u.2))⟩ := by
  induction u using DirectSum.Decomposition.inductionOn (extGrMod BS F k).grading with
  | zero => rw [map_zero]; exact Subtype.ext (by change (0 : ExtCarrier BS F) = freeExtMulLeftS BS F a 0; simp)
  | add u₁ u₂ h₁ h₂ =>
    rw [map_add, h₁, h₂]
    exact Subtype.ext (by
      change freeExtMulLeftS BS F a u₁.1 + freeExtMulLeftS BS F a u₂.1 =
        freeExtMulLeftS BS F a (u₁.1 + u₂.1)
      rw [map_add])
  | @homogeneous q u =>
    rw [lact, leftActionTotal_apply S S (extGrBim BS F k).rightModule (extGrBim BS F k).leftAction.val m ⟨a, ha⟩,
      totalizeCochain_apply_of_eq S (extGrBim BS F k).rightModule m q (q + m) rfl _ u]
    rfl

private lemma lact_eq_v {A B : DifferentialGradedAlgebra.{0, 0} R} (M : Bimodule A B)
    {m p : ℤ} (a : A.grading m) (z : M.rightModule.grading p) :
    lact M a.1 z.1 = ((M.leftAction.val.action m a).v p (p + m) (by omega) z).1 := by
  rw [lact, leftActionTotal_apply A B M.rightModule M.leftAction.val m a,
    totalizeCochain_apply_of_eq B M.rightModule m p (p + m) (by omega) _ z]
  rfl

private lemma lact_extGrBim_any (k : ℕ) (a : S.A) (u : (extGrMod BS F k).M) :
    lact (extGrBim BS F k) a u =
      ⟨freeExtMulLeftS BS F a u.1, mem_wtSub_iff.mpr
        (support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) (P := (· = k)) a (mem_wtSub_iff.mp u.2))⟩ := by
  induction a using DirectSum.Decomposition.inductionOn S.grading with
  | zero =>
    rw [lact, map_zero, LinearMap.zero_apply]
    exact Subtype.ext (by change (0 : ExtCarrier BS F) = freeExtMulLeftS BS F 0 u.1; simp)
  | add a₁ a₂ h₁ h₂ =>
    have ha : lact (extGrBim BS F k) (a₁ + a₂) u = lact (extGrBim BS F k) a₁ u + lact (extGrBim BS F k) a₂ u := by
      simp [lact]
    rw [ha, h₁, h₂]; exact Subtype.ext (by
      change freeExtMulLeftS BS F a₁ u.1 + freeExtMulLeftS BS F a₂ u.1 = freeExtMulLeftS BS F (a₁ + a₂) u.1
      rw [map_add, LinearMap.add_apply])
  | @homogeneous m a => exact lact_extGrBim BS F k a.2 u

/-- Strict right DG `S`-module isomorphism `extGrMod BS F 1 ⊗_S extGrMod BS F r ≅ extGrMod BS F (r + 1)`. -/
private def extGrSuccIso (r : ℕ) :
    tensorObj (extGrBim BS F r) (extGrMod BS F 1) ≅ extGrMod BS F (r + 1) := by
  let bil : BalancedBilinearMap (extGrMod BS F 1) (extGrBim BS F r) (extGrMod BS F (r + 1)) :=
    { toLinearMap :=
        { toFun := fun x ↦
            { toFun := fun y ↦ ⟨freeExtMulLin BS F x.1 y.1, mem_wtSub_iff.mpr (by
                have h := lenProj_mul_eq BS F 1 r (mem_wtSub_iff.mp x.2) (mem_wtSub_iff.mp y.2)
                intro z hz; exact (h z hz).trans (Nat.add_comm 1 r))⟩
              map_add' := fun y₁ y₂ ↦ Subtype.ext (by
                change freeExtMulLin BS F x.1 (y₁.1 + y₂.1) =
                  freeExtMulLin BS F x.1 y₁.1 + freeExtMulLin BS F x.1 y₂.1
                rw [map_add])
              map_smul' := fun c y₁ ↦ Subtype.ext (by
                change freeExtMulLin BS F x.1 (c • y₁.1) = c • freeExtMulLin BS F x.1 y₁.1
                rw [map_smul]) }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Subtype.ext (by
            change freeExtMulLin BS F (x₁.1 + x₂.1) y.1 =
              freeExtMulLin BS F x₁.1 y.1 + freeExtMulLin BS F x₂.1 y.1
            rw [map_add, LinearMap.add_apply])
          map_smul' := fun c x₁ ↦ LinearMap.ext fun y ↦ Subtype.ext (by
            change freeExtMulLin BS F (c • x₁.1) y.1 = c • freeExtMulLin BS F x₁.1 y.1
            rw [map_smul, LinearMap.smul_apply]) }
      map_grading := fun p q x y ↦ freeExtMulLin_mem x.2 y.2
      map_d := fun p x y ↦ Subtype.ext (by
        change lenProj BS F (r + 1) (freeExtD BS F (freeExtMulLin BS F x.1.1 y.1)) =
          freeExtMulLin BS F (lenProj BS F 1 (freeExtD BS F x.1.1)) y.1 +
            (p.negOnePow : ℤ) • freeExtMulLin BS F x.1.1 (lenProj BS F r (freeExtD BS F y.1))
        have hd_y : ∀ q (u : (extGrMod BS F r).grading q),
            lenProj BS F (r + 1) (freeExtD BS F (freeExtMulLin BS F x.1.1 u.1.1)) =
              freeExtMulLin BS F (lenProj BS F 1 (freeExtD BS F x.1.1)) u.1.1 +
                (p.negOnePow : ℤ) • freeExtMulLin BS F x.1.1 (lenProj BS F r (freeExtD BS F u.1.1)) := by
          intro q u
          have hl := freeExtD_leibniz BS F p q x.1.1 u.1.1 x.2 u.2
          change freeExtD BS F (freeExtMulLin BS F x.1.1 u.1.1) =
            freeExtMulLin BS F (freeExtD BS F x.1.1) u.1.1 +
              (p.negOnePow : ℤ) • freeExtMulLin BS F x.1.1 (freeExtD BS F u.1.1) at hl
          rw [hl, map_add, map_zsmul]
          have h1 : lenProj BS F (r + 1) (freeExtMulLin BS F (freeExtD BS F x.1.1) u.1.1) =
              freeExtMulLin BS F (lenProj BS F 1 (freeExtD BS F x.1.1)) u.1.1 := by
            have hle : ∀ w ∈ (freeExtD BS F x.1.1).support, extIdxLen w ≤ 1 :=
              support_freeExtD_len_le BS F (fun w hw ↦ (mem_wtSub_iff.mp x.1.2 w hw).le)
            have hrem : lenProj BS F (r + 1) (freeExtMulLin BS F
                (freeExtD BS F x.1.1 - lenProj BS F 1 (freeExtD BS F x.1.1)) u.1.1) = 0 :=
              wtProj_eq_zero fun w hw ↦ by
                have := support_freeExtMulLin_weight_lt (wt := fun _ ↦ 0) (k₁ := 1) (k₂ := r)
                  (support_sub_wtProj_lt hle) (fun z hz ↦ (mem_wtSub_iff.mp u.1.2 z hz).le) w hw
                omega
            rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at hrem
            exact hrem.trans (wtProj_eq_self (fun w hw ↦
              (lenProj_mul_eq BS F 1 r (support_wtProj (fun _ ↦ 0) 1 _) (mem_wtSub_iff.mp u.1.2) w hw).trans
                (Nat.add_comm 1 r)))
          have h2 : lenProj BS F (r + 1) (freeExtMulLin BS F x.1.1 (freeExtD BS F u.1.1)) =
              freeExtMulLin BS F x.1.1 (lenProj BS F r (freeExtD BS F u.1.1)) := by
            have hle : ∀ w ∈ (freeExtD BS F u.1.1).support, extIdxLen w ≤ r :=
              support_freeExtD_len_le BS F (fun w hw ↦ (mem_wtSub_iff.mp u.1.2 w hw).le)
            have hrem : lenProj BS F (r + 1) (freeExtMulLin BS F x.1.1
                (freeExtD BS F u.1.1 - lenProj BS F r (freeExtD BS F u.1.1))) = 0 := by
              cases r with
              | zero =>
                have h0 : freeExtD BS F u.1.1 - lenProj BS F 0 (freeExtD BS F u.1.1) = 0 :=
                  Finsupp.support_eq_empty.mp (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
                    Nat.not_lt_zero _ (support_sub_wtProj_lt hle w hw))
                rw [h0, map_zero, map_zero]
              | succ r' =>
                refine wtProj_eq_zero fun w hw ↦ ?_
                have := support_freeExtMulLin_weight_le BS F (wt := fun _ ↦ 0) (k₁ := 1) (k₂ := r')
                  (fun z hz ↦ (mem_wtSub_iff.mp x.1.2 z hz).le)
                  (fun z hz ↦ Nat.le_of_lt_succ (support_sub_wtProj_lt hle z hz)) w hw
                omega
            rw [map_sub, map_sub, sub_eq_zero] at hrem
            exact hrem.trans (wtProj_eq_self (fun w hw ↦
              (lenProj_mul_eq BS F 1 r (mem_wtSub_iff.mp x.1.2) (support_wtProj (fun _ ↦ 0) r _) w hw).trans
                (Nat.add_comm 1 r)))
          rw [h1, h2]
        induction y using DirectSum.Decomposition.inductionOn (extGrMod BS F r).grading with
        | zero =>
          change lenProj BS F (r + 1) (freeExtD BS F (freeExtMulLin BS F x.1.1 0)) =
            freeExtMulLin BS F (lenProj BS F 1 (freeExtD BS F x.1.1)) 0 +
              (p.negOnePow : ℤ) • freeExtMulLin BS F x.1.1 (lenProj BS F r (freeExtD BS F 0))
          simp only [LinearMap.map_zero, smul_zero, add_zero]
        | add y₁ y₂ hy₁ hy₂ =>
          change lenProj BS F (r + 1) (freeExtD BS F (freeExtMulLin BS F x.1.1 (y₁.1 + y₂.1))) =
            freeExtMulLin BS F (lenProj BS F 1 (freeExtD BS F x.1.1)) (y₁.1 + y₂.1) +
              (p.negOnePow : ℤ) • freeExtMulLin BS F x.1.1 (lenProj BS F r (freeExtD BS F (y₁.1 + y₂.1)))
          simp only [map_add, smul_add]
          rw [hy₁, hy₂]; abel
        | @homogeneous q u => exact hd_y q u)
      balance := fun p q m x y a ↦ Subtype.ext (by
        change freeExtMulLin BS F (freeExtMulLin BS F x.1.1 (freeExtOfS BS F a.1)) y.1.1 =
          freeExtMulLin BS F x.1.1 (freeExtMulLeftS BS F a.1 y.1.1)
        rw [freeExtMulLin_assoc, freeExtMulLin_ofS])
      map_right := fun x y b ↦ Subtype.ext (by
        change freeExtMulLin BS F x.1 (freeExtMulLin BS F y.1 (freeExtOfS BS F b)) =
          freeExtMulLin BS F (freeExtMulLin BS F x.1 y.1) (freeExtOfS BS F b)
        exact (freeExtMulLin_assoc x.1 y.1 (freeExtOfS BS F b)).symm) }
  let hom := descBalanced bil
  let genLeft (b : β) (i : ι) : (extGrMod BS F 1).M :=
    ⟨freeExtConsS BS F i (BS.basis b) (freeExtOfS BS F (BS.idem (F.vR i))), mem_wtSub_iff.mpr
      (support_freeExtConsS_weight (wt := fun _ ↦ 0) (P := (· = 1)) i _
        (fun z hz ↦ by rw [support_freeExtOfS_weight _ _ z hz]))⟩
  let splitWord : ExtCarrier BS F →ₗ[R] (tensorObj (extGrBim BS F r) (extGrMod BS F 1)).M :=
    freeExtLiftWord BS F fun w ↦ match w with
      | ⟨_, _, .base _⟩ => 0
      | ⟨_, v, .cons b i _ rest⟩ =>
        if hr : rest.weight (fun _ ↦ 0) = r then
          pureT (J := extGrBim BS F r) (extGrMod BS F 1) (genLeft b i)
            ⟨freeExtOfWord BS F ⟨F.vR i, v, rest⟩, mem_wtSub_iff.mpr
              (fun z hz ↦ by rw [support_ofWord_eq ⟨F.vR i, v, rest⟩ z hz]; exact hr)⟩
        else 0
  have hsplit_consS : ∀ (i : ι) (b : β) (hb : BS.bRight b = F.vL i)
      (z : (extGrMod BS F r).M) (hz : ∀ w ∈ z.1.support, w.1 = F.vR i),
      splitWord (freeExtConsS BS F i (BS.basis b) z.1) =
        pureT (J := extGrBim BS F r) (extGrMod BS F 1) (genLeft b i) z := by
    classical
    intro i b hb z hz
    conv_lhs => rw [← Finsupp.sum_single z.1, Finsupp.sum]
    rw [map_sum, map_sum]
    conv_rhs =>
      rw [show z = ∑ w ∈ z.1.support, (if hw : w ∈ z.1.support then
          (⟨z.1 w • freeExtOfWord BS F w, mem_wtSub_iff.mpr
            (support_weight_of_smul (wt := fun _ ↦ 0) (P := (· = r)) _
              (fun u hu ↦ by rw [support_ofWord_eq w u hu]; exact mem_wtSub_iff.mp z.2 w hw))⟩ :
            (extGrMod BS F r).M) else 0) from Subtype.ext (by
          rw [Submodule.coe_sum]; conv_lhs => rw [← Finsupp.sum_single z.1, Finsupp.sum]
          exact Finset.sum_congr rfl fun w hw ↦ by simp [hw, freeExtOfWord])]
      rw [map_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp only [dif_pos hw, show Finsupp.single w (z.1 w) = z.1 w • freeExtOfWord BS F w by simp [freeExtOfWord],
      map_smul, SetLike.val_smul]
    congr 1
    rcases w with ⟨u, v, rest⟩
    have hu : u = F.vR i := hz ⟨u, v, rest⟩ hw
    subst hu
    rw [freeExtConsS_basis_ofWord, show freeExtConsSingle BS F i b ⟨F.vR i, v, rest⟩ =
        freeExtOfWord BS F ⟨BS.bLeft b, v, .cons b i hb rest⟩ from by simp [freeExtConsSingle, hb],
      freeExtLiftWord_ofWord]
    have hr : rest.weight (fun _ ↦ 0) = r := mem_wtSub_iff.mp z.2 ⟨F.vR i, v, rest⟩ hw
    dsimp only
    rw [dif_pos hr]
    exact (LinearMap.map_smul _ (z.1 ⟨F.vR i, v, rest⟩) _).symm
  refine dgIsoOfInv hom (splitWord.comp (wtSub BS F (fun _ ↦ 0) (r + 1)).subtype) ?_ ?_ ?_
  · intro t
    classical
    refine LinearMap.congr_fun (tensorObj_linearMap_ext (extGrBim BS F r) (extGrMod BS F 1)
      ((splitWord.comp (wtSub BS F (fun _ ↦ 0) (r + 1)).subtype).comp hom.toFun) LinearMap.id
      fun x y ↦ ?_) t
    change splitWord (hom.toFun (pureT (J := extGrBim BS F r) (extGrMod BS F 1) x y)).1 =
      pureT (J := extGrBim BS F r) (extGrMod BS F 1) x y
    rw [descBalanced_pure]
    change splitWord (freeExtMulLin BS F x.1 y.1) = pureT (J := extGrBim BS F r) (extGrMod BS F 1) x y
    -- expand `x` on words of length 1
    have hlen1 : ∀ {u v : Fin n} (w : ExtWord BS F u v), w.weight (fun _ ↦ 0) = 1 →
        ∃ (b c : β) (i : ι) (hb : BS.bRight b = F.vL i) (hc : BS.bLeft c = F.vR i),
          freeExtOfWord BS F ⟨u, v, w⟩ = freeExtConsS BS F i (BS.basis b) (freeExtOfS BS F (BS.basis c)) := by
      have hlen0 : ∀ {u v : Fin n} (w : ExtWord BS F u v), w.weight (fun _ ↦ 0) = 0 →
          ∃ (c : β) (hc : BS.bLeft c = u), freeExtOfWord BS F ⟨u, v, w⟩ = freeExtOfS BS F (BS.basis c) := by
        intro u v w hw0
        cases w with
        | base c => exact ⟨c, rfl, (freeExtOfS_basis c).symm⟩
        | cons _ _ _ rest' => exfalso; change 0 + 1 + rest'.weight (fun _ ↦ 0) = 0 at hw0; omega
      intro u v w hw1
      cases w with
      | base _ => exfalso; change 0 = 1 at hw1; omega
      | cons b i hb rest =>
        obtain ⟨c, hc, hrest⟩ := hlen0 rest (by change 0 + 1 + rest.weight (fun _ ↦ 0) = 1 at hw1; omega)
        refine ⟨b, c, i, hb, hc, ?_⟩
        rw [← hrest, freeExtConsS_basis_ofWord]; simp [freeExtConsSingle, hb]
    have hx_eq : ∀ (w : ExtIdx BS F) (hw : extIdxLen w = 1),
        splitWord (freeExtMulLin BS F (freeExtOfWord BS F w) y.1) =
          pureT (J := extGrBim BS F r) (extGrMod BS F 1)
            ⟨freeExtOfWord BS F w, mem_wtSub_iff.mpr (fun z hz ↦ by rw [support_ofWord_eq w z hz]; exact hw)⟩ y := by
      intro w hw
      obtain ⟨b, c, i, hb, hc, hcons⟩ := hlen1 w.2.2 hw
      have hsub : (⟨freeExtOfWord BS F w, mem_wtSub_iff.mpr (fun z hz ↦ by rw [support_ofWord_eq w z hz]; exact hw)⟩ :
          (extGrMod BS F 1).M) =
          ⟨freeExtConsS BS F i (BS.basis b) (freeExtOfS BS F (BS.basis c)),
            mem_wtSub_iff.mpr (support_freeExtConsS_weight (wt := fun _ ↦ 0) (P := (· = 1)) i _
              (fun z hz ↦ by rw [support_freeExtOfS_weight _ _ z hz]))⟩ := Subtype.ext hcons
      rw [hsub]
      rw [show freeExtMulLin BS F (freeExtOfWord BS F w) y.1 =
          freeExtMulLin BS F (freeExtConsS BS F i (BS.basis b) (freeExtOfS BS F (BS.basis c))) y.1 from
        congrArg (fun t ↦ freeExtMulLin BS F t y.1) hcons, freeExtMulLin_consS, freeExtMulLin_ofS]
      have hcz : ∀ z ∈ (freeExtMulLeftS BS F (BS.basis c) y.1).support, z.1 = F.vR i :=
        fun z hz ↦ (freeExtMulLeftS_support_leftV c y.1 z hz).trans hc
      rw [hsplit_consS i b hb ⟨freeExtMulLeftS BS F (BS.basis c) y.1, mem_wtSub_iff.mpr
        (support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) (P := (· = r)) (BS.basis c)
          (mem_wtSub_iff.mp y.2))⟩ hcz]
      rw [← lact_extGrBim BS F r (BS.basis_mem c) y,
        ← pureT_balance_any (extGrBim BS F r) (extGrMod BS F 1) (genLeft b i) (BS.basis c) y]
      refine congrArg (fun u ↦ pureT (J := extGrBim BS F r) (extGrMod BS F 1) u y) (Subtype.ext ?_)
      change freeExtMulLin BS F (freeExtConsS BS F i (BS.basis b) (freeExtOfS BS F (BS.idem (F.vR i))))
          (freeExtOfS BS F (BS.basis c)) =
        freeExtConsS BS F i (BS.basis b) (freeExtOfS BS F (BS.basis c))
      rw [freeExtMulLin_consS, freeExtMulLin_ofS, freeExtMulLeftS_ofS, ← hc, BS.basis_left]
    conv_lhs => rw [← Finsupp.sum_single x.1, Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply, map_sum]
    conv_rhs =>
      rw [show x = ∑ w ∈ x.1.support, (if hw : w ∈ x.1.support then
          (⟨x.1 w • freeExtOfWord BS F w, mem_wtSub_iff.mpr
            (support_weight_of_smul (wt := fun _ ↦ 0) (P := (· = 1)) _
              (fun u hu ↦ by rw [support_ofWord_eq w u hu]; exact mem_wtSub_iff.mp x.2 w hw))⟩ :
            (extGrMod BS F 1).M) else 0) from Subtype.ext (by
          rw [Submodule.coe_sum]; conv_lhs => rw [← Finsupp.sum_single x.1, Finsupp.sum]
          exact Finset.sum_congr rfl fun w hw ↦ by simp [hw, freeExtOfWord])]
      rw [map_sum, LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp only [dif_pos hw, show Finsupp.single w (x.1 w) = x.1 w • freeExtOfWord BS F w by simp [freeExtOfWord],
      map_smul, LinearMap.smul_apply]
    rw [show (⟨x.1 w • freeExtOfWord BS F w, _⟩ : (extGrMod BS F 1).M) =
        x.1 w • (⟨freeExtOfWord BS F w, mem_wtSub_iff.mpr
          (fun u hu ↦ by rw [support_ofWord_eq w u hu]; exact mem_wtSub_iff.mp x.2 w hw)⟩ : (extGrMod BS F 1).M) from rfl,
      map_smul, LinearMap.smul_apply]
    exact congrArg (x.1 w • ·) (hx_eq w (mem_wtSub_iff.mp x.2 w hw))
  · intro y
    refine Subtype.ext ?_
    change (hom.toFun (splitWord y.1)).1 = y.1
    conv_lhs => rw [← Finsupp.sum_single y.1, Finsupp.sum, map_sum, map_sum, Submodule.coe_sum]
    conv_rhs => rw [← Finsupp.sum_single y.1, Finsupp.sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [show Finsupp.single w (y.1 w) = y.1 w • freeExtOfWord BS F w by simp [freeExtOfWord],
      map_smul, map_smul]
    congr 1
    have hwl := mem_wtSub_iff.mp y.2 w hw
    rcases w with ⟨u, v, ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
    · exfalso; change 0 = r + 1 at hwl; omega
    · have hr : rest.weight (fun _ ↦ 0) = r := by change 0 + 1 + rest.weight (fun _ ↦ 0) = r + 1 at hwl; omega
      rw [freeExtLiftWord_ofWord]
      dsimp only
      rw [dif_pos hr, descBalanced_pure]
      change y.1 _ • freeExtMulLin BS F (freeExtConsS BS F i (BS.basis b) (freeExtOfS BS F (BS.idem (F.vR i))))
          (freeExtOfWord BS F ⟨F.vR i, v, rest⟩) =
        y.1 _ • freeExtOfWord BS F ⟨BS.bLeft b, v, .cons b i hb rest⟩
      congr 1
      rw [freeExtMulLin_consS, freeExtMulLin_ofS, freeExtMulLeftS_idem_ofWord, if_pos rfl,
        freeExtConsS_basis_ofWord]; simp [freeExtConsSingle, hb]
  · intro m y hy
    change splitWord y.1 ∈ (tensorObj (extGrBim BS F r) (extGrMod BS F 1)).grading m
    rw [← Finsupp.sum_single y.1, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun w hw ↦ ?_
    rw [show Finsupp.single w (y.1 w) = y.1 w • freeExtOfWord BS F w by simp [freeExtOfWord], map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hwl := mem_wtSub_iff.mp y.2 w hw
    have hdeg : w.2.2.deg = m := hy w hw
    rcases w with ⟨u, v, ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
    · exfalso; change 0 = r + 1 at hwl; omega
    · have hr : rest.weight (fun _ ↦ 0) = r := by change 0 + 1 + rest.weight (fun _ ↦ 0) = r + 1 at hwl; omega
      rw [freeExtLiftWord_ofWord]; simp only [dif_pos hr]
      have hg1 : genLeft b i ∈ (extGrMod BS F 1).grading (BS.bDeg b + F.K.deg i) :=
        show freeExtConsS BS F i (BS.basis b) (freeExtOfS BS F (BS.idem (F.vR i))) ∈
            freeExtGrading BS F (BS.bDeg b + F.K.deg i) from by
          simpa [add_zero] using freeExtConsS_mem i (BS.basis_mem b) (freeExtOfS_mem (BS.idem_mem (F.vR i)))
      have hg2 : (⟨freeExtOfWord BS F ⟨F.vR i, v, rest⟩, mem_wtSub_iff.mpr
          (fun z hz ↦ by rw [support_ofWord_eq ⟨F.vR i, v, rest⟩ z hz]; exact hr)⟩ :
          (extGrMod BS F r).M) ∈ (extGrMod BS F r).grading rest.deg := freeExtOfWord_mem _
      exact (tensorObj (extGrBim BS F r) (extGrMod BS F 1)).mem_grading_congr (by
        change BS.bDeg b + F.K.deg i + rest.deg = m; exact hdeg)
        ((tensorPure (extGrBim BS F r) (extGrMod BS F 1)).map_grading _ _ ⟨_, hg1⟩ ⟨_, hg2⟩)

/-- `(S, S)`-bimodule isomorphism `compTensor (extGrBim BS F 1) (extGrBim BS F r) ≅ extGrBim BS F (r + 1)`. -/
private def extGrSuccBimIso (r : ℕ) :
    compTensor (extGrBim BS F 1) (extGrBim BS F r) ≅ extGrBim BS F (r + 1) := by
  have hact : ∀ (m : ℤ) (a : S.grading m) (z : (tensorObj (extGrBim BS F r) (extGrMod BS F 1)).M),
      (extGrSuccIso BS F r).hom.toFun (lact (compTensor (extGrBim BS F 1) (extGrBim BS F r)) a.1 z) =
        lact (extGrBim BS F (r + 1)) a.1 ((extGrSuccIso BS F r).hom.toFun z) := by
    intro m a z
    refine LinearMap.congr_fun (tensorObj_linearMap_ext (extGrBim BS F r) (extGrMod BS F 1)
      ((extGrSuccIso BS F r).hom.toFun.comp (lact (compTensor (extGrBim BS F 1) (extGrBim BS F r)) a.1))
      ((lact (extGrBim BS F (r + 1)) a.1).comp (extGrSuccIso BS F r).hom.toFun) fun x y ↦ ?_) z
    change (extGrSuccIso BS F r).hom.toFun
        (leftActionTotal S S (compTensor (extGrBim BS F 1) (extGrBim BS F r)).rightModule
          (compTensor (extGrBim BS F 1) (extGrBim BS F r)).leftAction.val a.1
          (pureT (J := extGrBim BS F r) (extGrMod BS F 1) x y)) = _
    erw [compTensor_leftActionTotal_tensorPure]
    have hmul : ∀ (u : (extGrMod BS F 1).M) (v : (extGrMod BS F r).M),
        ((extGrSuccIso BS F r).hom.toFun (pureT (J := extGrBim BS F r) (extGrMod BS F 1) u v)).1 =
          freeExtMulLin BS F u.1 v.1 := fun u v ↦ by
      dsimp only [extGrSuccIso, dgIsoOfInv]; rw [descBalanced_pure]; rfl
    have hl_ext : ∀ (k : ℕ) (u : (extGrMod BS F k).M),
        (lact (extGrBim BS F k) a.1 u).1 = freeExtMulLeftS BS F a.1 u.1 := fun k u ↦
      congrArg Subtype.val (lact_extGrBim BS F k a.2 u)
    apply Subtype.ext
    change ((extGrSuccIso BS F r).hom.toFun
      (pureT (J := extGrBim BS F r) (extGrMod BS F 1) (lact (extGrBim BS F 1) a.1 x) y)).1 = _
    rw [hmul]
    have hR : ((lact (extGrBim BS F (r + 1)) a.1)
        ((extGrSuccIso BS F r).hom.toFun (pureT (J := extGrBim BS F r) (extGrMod BS F 1) x y))).1 =
        freeExtMulLeftS BS F a.1 (freeExtMulLin BS F x.1 y.1) := by
      rw [hl_ext (r + 1), hmul]
    exact (congrArg (fun t ↦ freeExtMulLin BS F t y.1) (hl_ext 1 x)).trans
      (by rw [← freeExtMulLin_ofS, freeExtMulLin_assoc, freeExtMulLin_ofS, ← hR]; rfl)
  refine
    { hom :=
        { rightHom := (extGrSuccIso BS F r).hom
          map_left := fun m p a z ↦ by
            rw [← lact_eq_v (compTensor (extGrBim BS F 1) (extGrBim BS F r)) a z]
            exact (hact m a z.1).trans
              (lact_eq_v (extGrBim BS F (r + 1)) a ((extGrSuccIso BS F r).hom.gradedMap p z)) }
      inv :=
        { rightHom := (extGrSuccIso BS F r).inv
          map_left := fun m p a w ↦ by
            have hinj : ∀ {u v : (tensorObj (extGrBim BS F r) (extGrMod BS F 1)).M},
                (extGrSuccIso BS F r).hom.toFun u = (extGrSuccIso BS F r).hom.toFun v → u = v := fun huv ↦ by
              have h1 : ∀ t, (extGrSuccIso BS F r).inv.toFun ((extGrSuccIso BS F r).hom.toFun t) = t := fun t ↦
                LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (extGrSuccIso BS F r).hom_inv_id) t
              have := congrArg (extGrSuccIso BS F r).inv.toFun huv; rwa [h1, h1] at this
            have h2 : ∀ t, (extGrSuccIso BS F r).hom.toFun ((extGrSuccIso BS F r).inv.toFun t) = t := fun t ↦
              LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (extGrSuccIso BS F r).inv_hom_id) t
            refine hinj ?_
            have h1 := lact_eq_v (extGrBim BS F (r + 1)) a w
            have h3 := lact_eq_v (compTensor (extGrBim BS F 1) (extGrBim BS F r)) a
              ((extGrSuccIso BS F r).inv.gradedMap p w)
            change (extGrSuccIso BS F r).hom.toFun ((extGrSuccIso BS F r).inv.toFun _) = _
            rw [h2, ← h1]
            exact (congrArg (lact (extGrBim BS F (r + 1)) a.1) (h2 w.1).symm).trans
              ((hact m a ((extGrSuccIso BS F r).inv.toFun w.1)).symm.trans (congrArg _ h3)) }
      hom_inv_id := Bimodule.Hom.ext (extGrSuccIso BS F r).hom_inv_id
      inv_hom_id := Bimodule.Hom.ext (extGrSuccIso BS F r).inv_hom_id }

/-- Sub-module of `extGrMod BS F 1` supported on words of weight `≤ k` (for `wt : ι → ℕ`). -/
private def extGr1FiltMod (wt : ι → ℕ) (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) (k : ℕ) :
    DifferentialGradedModule.{0, 0, 0} S :=
  let sub := extSupportSub BS F (fun w ↦ extIdxLen w = 1 ∧ w.weight wt ≤ k)
  letI decomp : DirectSum.Decomposition (fun m ↦ (freeExtGrading BS F m).comap sub.subtype) :=
    (extSupportGr_isInternal BS F _).chooseDecomposition
  let rmod : Module S.Aᵐᵒᵖ sub :=
    { smul := fun s x ↦ ⟨freeExtMulLin BS F x.1 (freeExtOfS BS F s.unop), fun w hw ↦
        ⟨support_freeExtMulLin_ofS_right (wt := fun _ ↦ 0) (P := (· = 1)) (fun z hz ↦ (x.2 z hz).1) s.unop w hw,
         support_freeExtMulLin_ofS_right (wt := wt) (P := (· ≤ k)) (fun z hz ↦ (x.2 z hz).2) s.unop w hw⟩⟩
      one_smul := fun x ↦ Subtype.ext (freeExtMulLin_one_right x.1)
      mul_smul := fun a b x ↦ Subtype.ext (by
        change freeExtMulLin BS F x.1 (freeExtOfS BS F (b.unop * a.unop)) =
          freeExtMulLin BS F (freeExtMulLin BS F x.1 (freeExtOfS BS F b.unop)) (freeExtOfS BS F a.unop)
        rw [freeExtMulLin_assoc, freeExtMulLin_ofS, freeExtMulLeftS_ofS])
      smul_zero := fun _ ↦ Subtype.ext (by change freeExtMulLin BS F 0 _ = 0; simp)
      smul_add := fun a x y ↦ Subtype.ext (by
        change freeExtMulLin BS F (x.1 + y.1) (freeExtOfS BS F a.unop) =
          freeExtMulLin BS F x.1 (freeExtOfS BS F a.unop) + freeExtMulLin BS F y.1 (freeExtOfS BS F a.unop)
        rw [map_add, LinearMap.add_apply])
      add_smul := fun a b x ↦ Subtype.ext (by
        change freeExtMulLin BS F x.1 (freeExtOfS BS F (a.unop + b.unop)) =
          freeExtMulLin BS F x.1 (freeExtOfS BS F a.unop) + freeExtMulLin BS F x.1 (freeExtOfS BS F b.unop)
        rw [map_add, map_add])
      zero_smul := fun x ↦ Subtype.ext (by change freeExtMulLin BS F x.1 (freeExtOfS BS F (0 : S.A)) = 0; simp) }
  letI : Module S.Aᵐᵒᵖ sub := rmod
  haveI : IsScalarTower R S.Aᵐᵒᵖ sub := ⟨fun c a x ↦ Subtype.ext (by
    change freeExtMulLin BS F x.1 (freeExtOfS BS F (c • a.unop)) = c • freeExtMulLin BS F x.1 (freeExtOfS BS F a.unop)
    rw [map_smul, map_smul])⟩
  have hd_mem_sub : ∀ x : sub, lenProj BS F 1 (freeExtD BS F x.1) ∈ sub := fun x w hw ↦
    ⟨support_wtProj (fun _ ↦ 0) 1 _ w hw,
     support_freeExtD_weight_le hwt (fun z hz ↦ (x.2 z hz).2) w (by
      rw [Finsupp.mem_support_iff, lenProj, wtProj_apply_eq] at hw
      exact Finsupp.mem_support_iff.mpr fun h0 ↦ hw (by simp [h0]))⟩
  { M := sub
    rmodule := rmod
    grading := fun m ↦ (freeExtGrading BS F m).comap sub.subtype
    decomposition := decomp
    smul_mem := fun _ _ _ _ hx hs ↦ freeExtMulLin_mem hx (freeExtOfS_mem hs)
    d :=
      { toFun := fun x ↦ ⟨lenProj BS F 1 (freeExtD BS F x.1), hd_mem_sub x⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
        map_smul' := fun c _ ↦ Subtype.ext (by simp [map_smul]) }
    d_mem := fun m x hx ↦ by
      have hx' : x.1 ∈ freeExtGrading BS F m := hx
      exact wtProj_mem_grading (fun _ ↦ 0) 1 (freeExtD_mem BS F m x.1 hx')
    d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (by
      have hx1 : x.1 ∈ wtSub BS F (fun _ ↦ 0) 1 := mem_wtSub_iff.mpr (fun w hw ↦ (x.2 w hw).1)
      have h := LinearMap.congr_fun (extGrMod BS F 1).d_comp_d ⟨x.1, hx1⟩
      exact congrArg (Subtype.val (p := fun y ↦ y ∈ wtSub BS F (fun _ ↦ 0) 1)) h)
    leibniz := fun m p x s hx hs ↦ Subtype.ext (by
      have hx1 : x.1 ∈ wtSub BS F (fun _ ↦ 0) 1 := mem_wtSub_iff.mpr (fun w hw ↦ (x.2 w hw).1)
      have h := (extGrMod BS F 1).leibniz m p ⟨x.1, hx1⟩ s hx hs
      exact congrArg (Subtype.val (p := fun y ↦ y ∈ wtSub BS F (fun _ ↦ 0) 1)) h) }

/-- Associated graded piece of `extGr1FiltMod` at weight `k + 1` (exact length `1`, exact weight `k + 1`). -/
private def extGr1PieceMod (wt : ι → ℕ) (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) (k : ℕ) :
    DifferentialGradedModule.{0, 0, 0} S :=
  let sub := extSupportSub BS F (fun w ↦ extIdxLen w = 1 ∧ w.weight wt = k + 1)
  letI decomp : DirectSum.Decomposition (fun m ↦ (freeExtGrading BS F m).comap sub.subtype) :=
    (extSupportGr_isInternal BS F _).chooseDecomposition
  let rmod : Module S.Aᵐᵒᵖ sub :=
    { smul := fun s x ↦ ⟨freeExtMulLin BS F x.1 (freeExtOfS BS F s.unop), fun w hw ↦
        ⟨support_freeExtMulLin_ofS_right (wt := fun _ ↦ 0) (P := (· = 1)) (fun z hz ↦ (x.2 z hz).1) s.unop w hw,
         support_freeExtMulLin_ofS_right (wt := wt) (P := (· = k + 1)) (fun z hz ↦ (x.2 z hz).2) s.unop w hw⟩⟩
      one_smul := fun x ↦ Subtype.ext (freeExtMulLin_one_right x.1)
      mul_smul := fun a b x ↦ Subtype.ext (by
        change freeExtMulLin BS F x.1 (freeExtOfS BS F (b.unop * a.unop)) =
          freeExtMulLin BS F (freeExtMulLin BS F x.1 (freeExtOfS BS F b.unop)) (freeExtOfS BS F a.unop)
        rw [freeExtMulLin_assoc, freeExtMulLin_ofS, freeExtMulLeftS_ofS])
      smul_zero := fun _ ↦ Subtype.ext (by change freeExtMulLin BS F 0 _ = 0; simp)
      smul_add := fun a x y ↦ Subtype.ext (by
        change freeExtMulLin BS F (x.1 + y.1) (freeExtOfS BS F a.unop) =
          freeExtMulLin BS F x.1 (freeExtOfS BS F a.unop) + freeExtMulLin BS F y.1 (freeExtOfS BS F a.unop)
        rw [map_add, LinearMap.add_apply])
      add_smul := fun a b x ↦ Subtype.ext (by
        change freeExtMulLin BS F x.1 (freeExtOfS BS F (a.unop + b.unop)) =
          freeExtMulLin BS F x.1 (freeExtOfS BS F a.unop) + freeExtMulLin BS F x.1 (freeExtOfS BS F b.unop)
        rw [map_add, map_add])
      zero_smul := fun x ↦ Subtype.ext (by change freeExtMulLin BS F x.1 (freeExtOfS BS F (0 : S.A)) = 0; simp) }
  letI : Module S.Aᵐᵒᵖ sub := rmod
  haveI : IsScalarTower R S.Aᵐᵒᵖ sub := ⟨fun c a x ↦ Subtype.ext (by
    change freeExtMulLin BS F x.1 (freeExtOfS BS F (c • a.unop)) = c • freeExtMulLin BS F x.1 (freeExtOfS BS F a.unop)
    rw [map_smul, map_smul])⟩
  have hwt_comm : ∀ (y : ExtCarrier BS F), wtProj wt (k + 1) (lenProj BS F 1 y) =
      lenProj BS F 1 (wtProj wt (k + 1) y) := fun y ↦ Finsupp.ext fun w ↦ by
    simp only [lenProj, wtProj_apply_eq]; split_ifs <;> rfl
  have hpiece_mem : ∀ x : sub, wtProj wt (k + 1) (freeExtD BS F x.1) ∈ sub := fun x w hw ↦
    ⟨support_wtProj (fun _ ↦ 0) 1 _ w (by
        have hlen_le := support_freeExtD_len_le BS F (fun z hz ↦ (x.2 z hz).1.le)
        rw [Finsupp.mem_support_iff, wtProj_apply_eq] at hw
        have hne : freeExtD BS F x.1 w ≠ 0 := fun h0 ↦ hw (by simp [h0])
        have hwk : w.weight wt = k + 1 := by by_contra h; exact hw (by simp [h])
        have hle1 := hlen_le w (Finsupp.mem_support_iff.mpr hne)
        have hpos : extIdxLen w ≠ 0 := fun h0 ↦ by
          rcases w with ⟨u, v, ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
          · change 0 = k + 1 at hwk; omega
          · change 0 + 1 + rest.weight (fun _ ↦ 0) = 0 at h0; omega
        have h1 : w.weight (fun _ ↦ 0) = 1 := by
          change w.weight (fun _ ↦ 0) ≤ 1 at hle1; change w.weight (fun _ ↦ 0) ≠ 0 at hpos; omega
        rw [Finsupp.mem_support_iff, wtProj_apply_eq, if_pos h1]; exact hne),
     support_wtProj wt (k + 1) _ w hw⟩
  { M := sub
    rmodule := rmod
    grading := fun m ↦ (freeExtGrading BS F m).comap sub.subtype
    decomposition := decomp
    smul_mem := fun _ _ _ _ hx hs ↦ freeExtMulLin_mem hx (freeExtOfS_mem hs)
    d :=
      { toFun := fun x ↦ ⟨wtProj wt (k + 1) (freeExtD BS F x.1), hpiece_mem x⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
        map_smul' := fun c _ ↦ Subtype.ext (by simp [map_smul]) }
    d_mem := fun m x hx ↦ by
      have hx' : x.1 ∈ freeExtGrading BS F m := hx
      exact wtProj_mem_grading wt (k + 1) (freeExtD_mem BS F m x.1 hx')
    d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (by
      have hxk : x.1 ∈ wtSub BS F wt (k + 1) := mem_wtSub_iff.mpr (fun w hw ↦ (x.2 w hw).2)
      have h := LinearMap.congr_fun (wtMod BS F wt hwt (k + 1)).d_comp_d ⟨x.1, hxk⟩
      exact congrArg (Subtype.val (p := fun y ↦ y ∈ wtSub BS F wt (k + 1))) h)
    leibniz := fun m p x s hx hs ↦ Subtype.ext (by
      have hxk : x.1 ∈ wtSub BS F wt (k + 1) := mem_wtSub_iff.mpr (fun w hw ↦ (x.2 w hw).2)
      have h := (wtMod BS F wt hwt (k + 1)).leibniz m p ⟨x.1, hxk⟩ s hx hs
      exact congrArg (Subtype.val (p := fun y ↦ y ∈ wtSub BS F wt (k + 1))) h) }

/-- `extGr1PieceMod BS F wt hwt k` is K-projective over `S` whenever `S` is K-projective over `R`. -/
private lemma kProj_extGr1PieceMod
    (hS : kProj (groundDGA R) (restrictScalars (baseHom S) (regularModule S)))
    (wt : ι → ℕ) (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) (k : ℕ) :
    kProj S (extGr1PieceMod BS F wt hwt k) := by
  classical
  let κ := { i : ι // wt i = k }
  let L (i : ι) := idemCorner (regularModule S) (BS.idem (F.vL i))
    (BS.idem_mem (F.vL i)) (BS.idem_d (F.vL i))
  let Rt (i : ι) := (idemRightProj S (BS.idem (F.vR i))
    (BS.idem_mem (F.vR i)) (BS.idem_d (F.vR i))).shift (-F.K.deg i)
  let atom (c : κ) := extG (L c.1) (Rt c.1)
  have hatom (c : κ) : kProj S (atom c) :=
    kProj_extG (kProj_idemCorner (regularModule S) _ _ _ (BS.idem_self _) hS)
      (kProj_shift (kProj_idemRightProj S _ _ _ (BS.idem_self _)) _)
  let bil (c : κ) : (L c.1).M →ₗ[R] (Rt c.1).M →ₗ[R] (extGr1PieceMod BS F wt hwt k).M :=
    { toFun := fun a ↦
        { toFun := fun b ↦ ⟨freeExtConsS BS F c.1 a.1 (freeExtOfS BS F b.1), fun w hw ↦
            ⟨support_freeExtConsS_weight (wt := fun _ ↦ 0) (P := (· = 1)) c.1 a.1
                (fun z hz ↦ by rw [support_freeExtOfS_weight _ _ z hz]) w hw,
             support_freeExtConsS_weight (wt := wt) (P := (· = k + 1)) c.1 a.1
                (fun z hz ↦ by rw [support_freeExtOfS_weight _ _ z hz, c.2]) w hw⟩⟩
          map_add' := fun b₁ b₂ ↦ Subtype.ext (by
            change freeExtConsS BS F c.1 a.1 (freeExtOfS BS F (b₁.1 + b₂.1)) =
              freeExtConsS BS F c.1 a.1 (freeExtOfS BS F b₁.1) + freeExtConsS BS F c.1 a.1 (freeExtOfS BS F b₂.1)
            rw [map_add, map_add])
          map_smul' := fun r b₁ ↦ Subtype.ext (by
            change freeExtConsS BS F c.1 a.1 (freeExtOfS BS F (r • b₁.1)) =
              r • freeExtConsS BS F c.1 a.1 (freeExtOfS BS F b₁.1)
            rw [map_smul, map_smul]) }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ Subtype.ext (by
        change freeExtConsS BS F c.1 (a₁.1 + a₂.1) (freeExtOfS BS F b.1) =
          freeExtConsS BS F c.1 a₁.1 (freeExtOfS BS F b.1) + freeExtConsS BS F c.1 a₂.1 (freeExtOfS BS F b.1)
        rw [map_add, LinearMap.add_apply])
      map_smul' := fun r a ↦ LinearMap.ext fun b ↦ Subtype.ext (by
        change freeExtConsS BS F c.1 (r • a.1) (freeExtOfS BS F b.1) =
          r • freeExtConsS BS F c.1 a.1 (freeExtOfS BS F b.1)
        rw [map_smul, LinearMap.smul_apply]) }
  let incl (c : κ) : atom c ⟶ extGr1PieceMod BS F wt hwt k :=
    { toFun := TensorProduct.lift (bil c)
      map_smul := fun z s ↦ by
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
        | tmul a b =>
          induction b using DirectSum.Decomposition.inductionOn (Rt c.1).grading with
          | zero => rw [TensorProduct.tmul_zero, smul_zero, map_zero, smul_zero]
          | add u v hu hv => rw [TensorProduct.tmul_add, smul_add, map_add, map_add, smul_add, hu, hv]
          | @homogeneous q b =>
            have hact : dgExtAct (L c.1) (Rt c.1)
                (GradedTensorProduct.of R (groundDGA R).grading S.grading (1 ⊗ₜ[R] s))
                (a ⊗ₜ[R] b.1) = a ⊗ₜ[R] (op s • b.1) := by
              simpa using dgExtAct_tmul (L c.1) (Rt c.1) ⟨1, ground_mem 1⟩ s a b
            change TensorProduct.lift (bil c) (dgExtAct (L c.1) (Rt c.1)
              (GradedTensorProduct.of R (groundDGA R).grading S.grading (1 ⊗ₜ[R] s)) (a ⊗ₜ[R] b.1)) = _
            rw [hact]
            apply Subtype.ext
            change freeExtConsS BS F c.1 a.1 (freeExtOfS BS F (b.1.1 * s)) =
              freeExtMulLin BS F (freeExtConsS BS F c.1 a.1 (freeExtOfS BS F b.1.1)) (freeExtOfS BS F s)
            rw [freeExtMulLin_consS, freeExtMulLin_ofS, freeExtMulLeftS_ofS]
      map_grading := fun m z hz ↦ Submodule.span_induction (fun t ht ↦ by
          rcases ht with ⟨p, q, a, b, ha, hb, hpq, rfl⟩
          change bil c a b ∈ (extGr1PieceMod BS F wt hwt k).grading m
          have hm : p + F.K.deg c.1 + (q + -F.K.deg c.1) = m := by omega
          exact hm ▸ freeExtConsS_mem c.1 ha (freeExtOfS_mem hb))
        (Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ ↦ by
          change TensorProduct.lift (bil c) (_ + _) ∈ (extGr1PieceMod BS F wt hwt k).grading m
          rw [map_add]; exact add_mem h₁ h₂)
        (fun r _ _ h ↦ by
          change TensorProduct.lift (bil c) (r • _) ∈ (extGr1PieceMod BS F wt hwt k).grading m
          rw [map_smul]; exact Submodule.smul_mem _ r h) hz
      map_d := LinearMap.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => simp only [LinearMap.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
        | tmul a b =>
          induction a using DirectSum.Decomposition.inductionOn (L c.1).grading with
          | zero => simp
          | add u v hu hv => simp only [TensorProduct.add_tmul, LinearMap.comp_apply, map_add] at hu hv ⊢; rw [hu, hv]
          | @homogeneous p a =>
            simp only [LinearMap.comp_apply]
            change TensorProduct.lift (bil c) (dgExtDifferential (L c.1) (Rt c.1) (a.1 ⊗ₜ[R] b)) = _
            rw [dgExtDifferential_tmul, map_add, map_zsmul, TensorProduct.lift.tmul,
              TensorProduct.lift.tmul]
            apply Subtype.ext
            let bv : S.A := b.1
            have hcons_d := freeExtD_consS BS F (a := a.1.1) a.2 c.1 (freeExtOfS BS F bv)
            have hmid : wtProj wt (k + 1) (freeExtMulLin BS F
                (freeExtMulLeftS BS F a.1.1 (freeExtGenBoundary BS F c.1)) (freeExtOfS BS F bv)) = 0 :=
              wtProj_eq_zero fun w hw ↦ Nat.ne_of_lt (by
                have h := support_freeExtMulLin_weight_lt (wt := wt) (k₁ := k + 1) (k₂ := 0)
                  (support_freeExtMulLeftS_weight (wt := wt) (P := (· < k + 1)) a.1.1
                    (fun z hz ↦ c.2 ▸ support_freeExtGenBoundary_weight hwt c.1 z hz))
                  (fun z hz ↦ (support_freeExtOfS_weight wt bv z hz).le) w hw
                omega)
            have h1 : wtProj wt (k + 1) (freeExtConsS BS F c.1 (S.d a.1.1) (freeExtOfS BS F bv)) =
                freeExtConsS BS F c.1 (S.d a.1.1) (freeExtOfS BS F bv) :=
              wtProj_eq_self (support_freeExtConsS_weight (wt := wt) (P := (· = k + 1)) c.1 _
                (fun z hz ↦ by rw [support_freeExtOfS_weight _ _ z hz, c.2]))
            have h3 : wtProj wt (k + 1) (freeExtConsS BS F c.1 a.1.1 (freeExtOfS BS F (S.d bv))) =
                freeExtConsS BS F c.1 a.1.1 (freeExtOfS BS F (S.d bv)) :=
              wtProj_eq_self (support_freeExtConsS_weight (wt := wt) (P := (· = k + 1)) c.1 _
                (fun z hz ↦ by rw [support_freeExtOfS_weight _ _ z hz, c.2]))
            change freeExtConsS BS F c.1 (S.d a.1.1) (freeExtOfS BS F bv) +
                (p.negOnePow : ℤ) • freeExtConsS BS F c.1 a.1.1
                  (freeExtOfS BS F (((-F.K.deg c.1).negOnePow : ℤ) • S.d bv)) =
              wtProj wt (k + 1) (freeExtD BS F (freeExtConsS BS F c.1 a.1.1 (freeExtOfS BS F bv)))
            rw [hcons_d, freeExtD_ofS, freeExtOfS_mul_eq]
            change _ = wtProj wt (k + 1) (freeExtConsS BS F c.1 (S.d a.1.1) (freeExtOfS BS F bv) +
              (p.negOnePow : ℤ) • freeExtMulLin BS F (freeExtMulLeftS BS F a.1.1 (freeExtGenBoundary BS F c.1))
                (freeExtOfS BS F bv) +
              ((p + F.K.deg c.1).negOnePow : ℤ) • freeExtConsS BS F c.1 a.1.1 (freeExtOfS BS F (S.d bv)))
            rw [map_add, map_add, map_zsmul (wtProj wt (k + 1)), map_zsmul (wtProj wt (k + 1)), hmid, smul_zero,
              add_zero, h1, h3, map_zsmul, map_zsmul, smul_smul, ← fte_negOnePow_add,
              show p + -F.K.deg c.1 = p + F.K.deg c.1 + 2 * (-F.K.deg c.1) by ring,
              fte_negOnePow_add, fte_negOnePow_two_mul, mul_one] }
  have hrest0 : ∀ {u' v : Fin n} (rest : ExtWord BS F u' v), rest.weight (fun _ ↦ 0) = 0 →
      ∃ (b' : β) (hu : u' = BS.bLeft b'), rest.weight wt = 0 ∧ rest.deg = BS.bDeg b' ∧
        freeExtOfWord BS F ⟨u', v, rest⟩ = freeExtOfS BS F (BS.basis b') := by
    rintro u' v (_ | _) h
    · exact ⟨_, rfl, rfl, rfl, (freeExtOfS_basis _).symm⟩
    · exfalso; change 0 + 1 + _ = 0 at h; omega
  have hword1 : ∀ (w : ExtIdx BS F), extIdxLen w = 1 →
      ∃ (b b' : β) (i : ι) (_ : BS.bRight b = F.vL i) (_ : BS.bLeft b' = F.vR i),
        w.weight wt = wt i + 1 ∧ w.2.2.deg = BS.bDeg b + F.K.deg i + BS.bDeg b' ∧
        freeExtOfWord BS F w = freeExtConsS BS F i (BS.basis b) (freeExtOfS BS F (BS.basis b')) := by
    rintro ⟨u, v, _ | ⟨b, i, hb, rest⟩⟩ h
    · exfalso; change 0 = 1 at h; omega
    · have hr : rest.weight (fun _ ↦ 0) = 0 := by change 0 + 1 + rest.weight (fun _ ↦ 0) = 1 at h; omega
      obtain ⟨b', hu, hwt0, hdeg0, hrest_eq⟩ := hrest0 rest hr
      refine ⟨b, b', i, hb, hu.symm, ?_, ?_, ?_⟩
      · change wt i + 1 + rest.weight wt = wt i + 1; omega
      · change BS.bDeg b + F.K.deg i + rest.deg = _; omega
      · rw [freeExtOfWord_cons_eq, hrest_eq]
  let projTail (c : κ) : ∀ {u' v : Fin n}, ExtWord BS F u' v → u' = F.vR c.1 → (Rt c.1).M
    | _, _, .base b', hu => ⟨BS.basis b', by change BS.idem (F.vR c.1) * _ = _; rw [← hu, BS.basis_left]⟩
    | _, _, .cons _ _ _ _, _ => 0
  let projWord (c : κ) : ExtCarrier BS F →ₗ[R] (atom c).M :=
    freeExtLiftWord BS F fun w ↦ match w with
      | ⟨_, _, .cons b i hb rest⟩ =>
        if hic : i = c.1 then
          ⟨BS.basis b, by change BS.basis b * BS.idem (F.vL c.1) = BS.basis b
                          rw [← hic, ← hb, BS.basis_right]⟩ ⊗ₜ[R]
          projTail c rest (congrArg F.vR hic)
        else 0
      | _ => 0
  have hpw_consS : ∀ (c : κ) (i : ι) (a y : S.A)
      (ha : a * BS.idem (F.vL i) = a) (hy : BS.idem (F.vR i) * y = y),
      projWord c (freeExtConsS BS F i a (freeExtOfS BS F y)) =
        if hic : i = c.1 then
          ⟨a, by change a * BS.idem (F.vL c.1) = a; rw [← hic]; exact ha⟩ ⊗ₜ[R]
          ⟨y, by change BS.idem (F.vR c.1) * y = y; rw [← hic]; exact hy⟩
        else 0 := by
    intro c i a y ha hy
    have hbasis : ∀ (e₁ e₂ : β),
        projWord c (freeExtConsS BS F i (BS.basis e₁) (freeExtOfS BS F (BS.basis e₂))) =
          if hic : i = c.1 then
            if h1 : BS.bRight e₁ = F.vL i then
              if h2 : BS.bLeft e₂ = F.vR i then
                ⟨BS.basis e₁, by change BS.basis e₁ * BS.idem (F.vL c.1) = _; rw [← hic, ← h1, BS.basis_right]⟩ ⊗ₜ[R]
                ⟨BS.basis e₂, by change BS.idem (F.vR c.1) * _ = _; rw [← hic, ← h2, BS.basis_left]⟩
              else 0
            else 0
          else 0 := by
      intro e₁ e₂
      rw [freeExtOfS_basis, freeExtConsS_basis_ofWord]
      by_cases h1 : BS.bRight e₁ = F.vL i
      · by_cases h2 : BS.bLeft e₂ = F.vR i
        · simp only [freeExtConsSingle, dif_pos h1, dif_pos h2, projWord, freeExtLiftWord_ofWord]
          split_ifs with hic
          · congr 1
            have hcast : ∀ (u' : Fin n) (hu : BS.bLeft e₂ = u') (hu' : u' = F.vR c.1),
                projTail c (hu ▸ ExtWord.base e₂) hu' =
                  ⟨BS.basis e₂, by change BS.idem (F.vR c.1) * _ = _; rw [← hic, ← h2, BS.basis_left]⟩ := by
              rintro _ rfl _; rfl
            exact hcast (F.vR i) h2 (congrArg F.vR hic)
          · rfl
        · simp [freeExtConsSingle, h1, h2]
      · simp [freeExtConsSingle, h1]
    have ha_sum := BS.basis.linearCombination_repr a
    have hy_sum := BS.basis.linearCombination_repr y
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at ha_sum hy_sum
    conv_lhs => rw [← ha_sum, ← hy_sum, map_sum, LinearMap.coe_sum, Finset.sum_apply, map_sum]
    split_ifs with hic
    · have ha_eq : (⟨a, by change a * BS.idem (F.vL c.1) = a; rwa [← hic]⟩ : (L c.1).M) =
          ∑ e₁ ∈ (BS.basis.repr a).support, if h1 : BS.bRight e₁ = F.vL i then
            (BS.basis.repr a) e₁ • (⟨BS.basis e₁, by change BS.basis e₁ * BS.idem (F.vL c.1) = _; rw [← hic, ← h1, BS.basis_right]⟩ : (L c.1).M)
          else 0 := Subtype.ext (by
        change a = _
        rw [Submodule.coe_sum]
        conv_lhs => rw [← ha, ← ha_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
        rw [smul_mul_assoc]
        conv_lhs => rw [BS.basis_mul_idem]
        by_cases h1 : BS.bRight e₁ = F.vL i
        · rw [if_pos h1, dif_pos h1]; rfl
        · rw [if_neg h1, dif_neg h1, smul_zero]; rfl)
      have hy_eq : (⟨y, by change BS.idem (F.vR c.1) * y = y; rwa [← hic]⟩ : (Rt c.1).M) =
          ∑ e₂ ∈ (BS.basis.repr y).support, if h2 : BS.bLeft e₂ = F.vR i then
            (BS.basis.repr y) e₂ • (⟨BS.basis e₂, by change BS.idem (F.vR c.1) * _ = _; rw [← hic, ← h2, BS.basis_left]⟩ : (Rt c.1).M)
          else 0 := Subtype.ext (by
        change y = _
        rw [Submodule.coe_sum]
        conv_lhs => rw [← hy, ← hy_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
        rw [mul_smul_comm]
        conv_lhs => rw [BS.idem_mul_basis]
        by_cases h2 : BS.bLeft e₂ = F.vR i
        · rw [if_pos h2.symm, dif_pos h2]; rfl
        · rw [if_neg (Ne.symm h2), dif_neg h2, smul_zero]; rfl)
      rw [ha_eq, hy_eq, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      simp only [map_sum, map_smul, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
        TensorProduct.tmul_sum]
      split_ifs with h1
      · refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
        rw [hbasis, dif_pos hic, dif_pos h1]
        split_ifs with h2
        · rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul]
        · simp
      · simp only [TensorProduct.zero_tmul, smul_zero, Finset.sum_const_zero]
        exact Finset.sum_eq_zero fun e₂ _ ↦ by
          rw [hbasis, dif_pos hic, dif_neg h1, smul_zero, smul_zero]
    · refine Finset.sum_eq_zero fun e₁ _ ↦ ?_
      simp only [map_sum, map_smul, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
        hbasis, dif_neg hic, smul_zero, Finset.sum_const_zero]
  have htot : ∀ y : (extGr1PieceMod BS F wt hwt k).M,
      ∑ c' : κ, (incl c').toFun (projWord c' y.1) = y := fun y ↦ Subtype.ext (by
    rw [Submodule.coe_sum]
    conv_lhs =>
      arg 2; ext c'
      rw [← Finsupp.sum_single y.1, Finsupp.sum, map_sum, map_sum, Submodule.coe_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [← Finsupp.sum_single y.1, Finsupp.sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    obtain ⟨b, b', i, hb, hb', hwk_eq, _, hweq⟩ := hword1 w (y.2 w hw).1
    have hwi : wt i = k := by have := (y.2 w hw).2; omega
    rw [show Finsupp.single w (y.1 w) = y.1 w • freeExtOfWord BS F w by simp [freeExtOfWord], hweq]
    have ha_i : BS.basis b * BS.idem (F.vL i) = BS.basis b := by rw [← hb, BS.basis_right]
    have hy_i : BS.idem (F.vR i) * BS.basis b' = BS.basis b' := by rw [← hb', BS.basis_left]
    rw [Finset.sum_eq_single ⟨i, hwi⟩]
    · rw [map_smul, map_smul, SetLike.val_smul, hpw_consS ⟨i, hwi⟩ i _ _ ha_i hy_i, dif_pos rfl]; rfl
    · intro c' _ hc'
      have hne : i ≠ c'.1 := fun h ↦ hc' (Subtype.ext h.symm)
      rw [map_smul, map_smul, SetLike.val_smul, hpw_consS c' i _ _ ha_i hy_i, dif_neg hne]; simp
    · intro h; exact absurd (Finset.mem_univ (⟨i, hwi⟩ : κ)) h)
  let proj (c : κ) : extGr1PieceMod BS F wt hwt k ⟶ atom c :=
    { toFun := (projWord c).comp (extSupportSub BS F _).subtype
      map_smul := fun x s ↦ by
        change projWord c (freeExtMulLin BS F x.1 (freeExtOfS BS F s)) = op s • projWord c x.1
        rw [← Finsupp.sum_single x.1, Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply,
          map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [show Finsupp.single w (x.1 w) = x.1 w • freeExtOfWord BS F w by simp [freeExtOfWord],
          map_smul, LinearMap.smul_apply, map_smul, map_smul, smul_comm]
        congr 1
        obtain ⟨b, b', i, hb, hb', _, _, hcons⟩ := hword1 w (x.2 w hw).1
        rw [hcons, freeExtMulLin_consS, freeExtMulLin_ofS, freeExtMulLeftS_ofS,
          hpw_consS c i _ _ (by rw [← hb, BS.basis_right]) (by rw [← mul_assoc, ← hb', BS.basis_left]),
          hpw_consS c i _ _ (by rw [← hb, BS.basis_right]) (by rw [← hb', BS.basis_left])]
        split_ifs with hic
        · have hb'_mem : (⟨BS.basis b', by change BS.idem (F.vR c.1) * _ = _; rw [← hic, ← hb', BS.basis_left]⟩ :
              (Rt c.1).M) ∈ (Rt c.1).grading (BS.bDeg b' + F.K.deg c.1) := by
            show BS.basis b' ∈ S.grading (BS.bDeg b' + F.K.deg c.1 + -F.K.deg c.1)
            exact dga_mem_congr (by ring) (BS.basis_mem b')
          let a0 : (L c.1).M := ⟨BS.basis b, by change BS.basis b * BS.idem (F.vL c.1) = _; rw [← hic, ← hb, BS.basis_right]⟩
          let b0 : (Rt c.1).M := ⟨BS.basis b', by change BS.idem (F.vR c.1) * _ = _; rw [← hic, ← hb', BS.basis_left]⟩
          have hact : dgExtAct (L c.1) (Rt c.1)
              (GradedTensorProduct.of R (groundDGA R).grading S.grading (1 ⊗ₜ[R] s))
              (a0 ⊗ₜ[R] b0) = a0 ⊗ₜ[R] (op s • b0) := by
            simpa using dgExtAct_tmul (L c.1) (Rt c.1) ⟨1, ground_mem 1⟩ s a0 ⟨b0, hb'_mem⟩
          exact hact.symm
        · exact (smul_zero _).symm
      map_grading := fun m x hx ↦ by
        change projWord c x.1 ∈ (atom c).grading m
        rw [← Finsupp.sum_single x.1, Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun w hw ↦ ?_
        rw [show Finsupp.single w (x.1 w) = x.1 w • freeExtOfWord BS F w by simp [freeExtOfWord], map_smul]
        refine Submodule.smul_mem _ _ ?_
        obtain ⟨b, b', i, hb, hb', _, hdeg_eq, hcons⟩ := hword1 w (x.2 w hw).1
        rw [hcons, hpw_consS c i _ _ (by rw [← hb, BS.basis_right]) (by rw [← hb', BS.basis_left])]
        have hdeg : BS.bDeg b + F.K.deg i + BS.bDeg b' = m := hdeg_eq.symm.trans (hx _ hw)
        split_ifs with hic
        · subst hic
          refine Submodule.subset_span ⟨BS.bDeg b, BS.bDeg b' + F.K.deg c.1,
            ⟨BS.basis b, by change BS.basis b * BS.idem (F.vL c.1) = _; rw [← hb, BS.basis_right]⟩,
            ⟨BS.basis b', by change BS.idem (F.vR c.1) * _ = _; rw [← hb', BS.basis_left]⟩,
            BS.basis_mem b, dga_mem_congr (by omega) (BS.basis_mem b'), by omega, rfl⟩
        · exact Submodule.zero_mem _
      map_d := LinearMap.ext fun x ↦ by
        have hproj_incl : ∀ (c' : κ) (t : (atom c').M),
            projWord c ((incl c').toFun t).1 = if hcc : c' = c then hcc ▸ t else 0 := fun c' t ↦ by
          induction t using TensorProduct.inductionOn with
          | add u v hu hv =>
            rw [map_add, Submodule.coe_add, map_add, hu, hv]; split_ifs with hcc <;> [subst hcc; skip] <;> simp
          | tmul a b =>
            change projWord c (freeExtConsS BS F c'.1 a.1 (freeExtOfS BS F b.1)) = _
            rw [hpw_consS c c'.1 a.1 b.1 a.2 b.2]
            split_ifs with hic hcc hcc
            · subst hcc; rfl
            · exact absurd (Subtype.ext hic) hcc
            · exact absurd (congrArg Subtype.val hcc) hic
            · rfl
        change projWord c ((extGr1PieceMod BS F wt hwt k).d x).1 = (atom c).d (projWord c x.1)
        conv_lhs => rw [← htot x]
        rw [map_sum, Submodule.coe_sum, map_sum, Finset.sum_eq_single c]
        · rw [show (extGr1PieceMod BS F wt hwt k).d ((incl c).toFun (projWord c x.1)) =
              (incl c).toFun ((atom c).d (projWord c x.1)) from (LinearMap.congr_fun (incl c).map_d _).symm,
            hproj_incl, dif_pos rfl]
        · intro c' _ hc'
          rw [show (extGr1PieceMod BS F wt hwt k).d ((incl c').toFun (projWord c' x.1)) =
              (incl c').toFun ((atom c').d (projWord c' x.1)) from (LinearMap.congr_fun (incl c').map_d _).symm,
            hproj_incl, dif_neg hc']
        · intro h; exact absurd (Finset.mem_univ c) h }
  exact kProj_pi atom hatom incl proj htot

set_option maxHeartbeats 800000 in
/-- `extGr1FiltMod BS F wt hwt k` is K-projective over `S` for every `k : ℕ`. -/
private lemma kProj_extGr1FiltMod
    (hS : kProj (groundDGA R) (restrictScalars (baseHom S) (regularModule S)))
    (wt : ι → ℕ) (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) (k : ℕ) :
    kProj S (extGr1FiltMod BS F wt hwt k) := by
  induction k with
  | zero =>
    refine (General.leftOrthogonal_acyclic_iff _).2 fun N _ f ↦
      (General.isNullHomotopic_iff_homotopic_zero f).mp
        ⟨0, fun _ _ _ ↦ Submodule.zero_mem _, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subtype.ext (Finsupp.support_eq_empty.mp
      (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        have h1 := (x.2 w hw).1; have h2 := (x.2 w hw).2
        rcases w with ⟨u, v, ⟨_⟩ | ⟨_, i, _, rest⟩⟩
        · change 0 = 1 at h1; omega
        · change wt i + 1 + rest.weight wt ≤ 0 at h2; omega))
    rw [hx0, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, add_zero]
  | succ k ih =>
    let incl : extGr1FiltMod BS F wt hwt k ⟶ extGr1FiltMod BS F wt hwt (k + 1) :=
      { toFun := { toFun := fun x ↦ ⟨x.1, fun w hw ↦ ⟨(x.2 w hw).1, Nat.le_succ_of_le (x.2 w hw).2⟩⟩
                   map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
    let proj : extGr1FiltMod BS F wt hwt (k + 1) ⟶ extGr1PieceMod BS F wt hwt k :=
      { toFun := { toFun := fun x ↦ ⟨wtProj wt (k + 1) x.1, fun w hw ↦
                     ⟨by rw [Finsupp.mem_support_iff, wtProj_apply_eq] at hw
                         exact (x.2 w (Finsupp.mem_support_iff.mpr fun h0 ↦ hw (by simp [h0]))).1,
                      support_wtProj wt (k + 1) _ w hw⟩⟩
                   map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
                   map_smul' := fun c _ ↦ Subtype.ext (map_smul _ c _) }
        map_smul := fun x s ↦ Subtype.ext (wtProj_mul_ofS wt (k + 1) x.1 s)
        map_grading := fun _ _ h ↦ wtProj_mem_grading wt (k + 1) h
        map_d := LinearMap.ext fun x ↦ Subtype.ext (by
          change wtProj wt (k + 1) (lenProj BS F 1 (freeExtD BS F x.1)) =
            wtProj wt (k + 1) (freeExtD BS F (wtProj wt (k + 1) x.1))
          have hrem : wtProj wt (k + 1) (freeExtD BS F (x.1 - wtProj wt (k + 1) x.1)) = 0 :=
            wtProj_eq_zero fun w hw ↦ Nat.ne_of_lt
              (support_freeExtD_weight_lt hwt (support_sub_wtProj_lt (fun z hz ↦ (x.2 z hz).2)) w hw)
          rw [map_sub, map_sub, sub_eq_zero] at hrem
          rw [← hrem]
          refine Finsupp.ext fun w ↦ ?_
          simp only [lenProj, wtProj_apply_eq]
          by_cases hwk : w.weight wt = k + 1
          · rw [if_pos hwk, if_pos hwk]
            by_cases hne : freeExtD BS F x.1 w = 0
            · simp [hne]
            · have hle1 := support_freeExtD_len_le BS F (fun z hz ↦ (x.2 z hz).1.le) w
                (Finsupp.mem_support_iff.mpr hne)
              have h1 : w.weight (fun _ ↦ 0) = 1 := by
                rcases w with ⟨u, v, ⟨_⟩ | ⟨_, _, _, rest⟩⟩
                · change 0 = k + 1 at hwk; omega
                · change 0 + 1 + rest.weight (fun _ ↦ 0) ≤ 1 at hle1
                  change 0 + 1 + rest.weight (fun _ ↦ 0) = 1; omega
              rw [if_pos h1]
          · rw [if_neg hwk, if_neg hwk]) }
    let ret : (extGr1FiltMod BS F wt hwt (k + 1)).M →ₗ[S.Aᵐᵒᵖ] (extGr1FiltMod BS F wt hwt k).M :=
      { toFun := fun x ↦ ⟨x.1 - wtProj wt (k + 1) x.1, fun w hw ↦
          ⟨by classical
              rcases Finset.mem_union.mp (Finsupp.support_sub hw) with h | h
              · exact (x.2 w h).1
              · rw [Finsupp.mem_support_iff, wtProj_apply_eq] at h
                exact (x.2 w (Finsupp.mem_support_iff.mpr fun h0 ↦ h (by simp [h0]))).1,
           Nat.le_of_lt_succ (support_sub_wtProj_lt (fun z hz ↦ (x.2 z hz).2) w hw)⟩⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (by
          change (x₁.1 + x₂.1) - wtProj wt (k + 1) (x₁.1 + x₂.1) =
            (x₁.1 - wtProj wt (k + 1) x₁.1) + (x₂.1 - wtProj wt (k + 1) x₂.1)
          rw [map_add]; abel)
        map_smul' := fun s x ↦ Subtype.ext (by
          change freeExtMulLin BS F x.1 (freeExtOfS BS F s.unop) -
              wtProj wt (k + 1) (freeExtMulLin BS F x.1 (freeExtOfS BS F s.unop)) =
            freeExtMulLin BS F (x.1 - wtProj wt (k + 1) x.1) (freeExtOfS BS F s.unop)
          rw [wtProj_mul_ofS wt (k + 1) x.1 s.unop, map_sub, LinearMap.sub_apply]) }
    let sec : (extGr1PieceMod BS F wt hwt k).M →ₗ[S.Aᵐᵒᵖ] (extGr1FiltMod BS F wt hwt (k + 1)).M :=
      { toFun := fun z ↦ ⟨z.1, fun w hw ↦ ⟨(z.2 w hw).1, (z.2 w hw).2.le⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hri : ∀ a, ret (incl.toFun a) = a := fun a ↦ Subtype.ext (by
      change a.1 - wtProj wt (k + 1) a.1 = a.1
      rw [wtProj_eq_zero (fun w hw ↦ Nat.ne_of_lt (Nat.lt_succ_of_le (a.2 w hw).2)), sub_zero])
    have hps : ∀ z, proj.toFun (sec z) = z := fun z ↦ Subtype.ext (by
      change wtProj wt (k + 1) z.1 = z.1
      exact wtProj_eq_self (fun w hw ↦ (z.2 w hw).2))
    have hpi : ∀ a, proj.toFun (incl.toFun a) = 0 := fun a ↦ Subtype.ext (by
      change wtProj wt (k + 1) a.1 = 0
      exact wtProj_eq_zero (fun w hw ↦ Nat.ne_of_lt (Nat.lt_succ_of_le (a.2 w hw).2)))
    have hsplit : ∀ x, incl.toFun (ret x) + sec (proj.toFun x) = x := fun x ↦ Subtype.ext (by
      change (x.1 - wtProj wt (k + 1) x.1) + wtProj wt (k + 1) x.1 = x.1
      exact sub_add_cancel x.1 _)
    have hr_gr : ∀ m (x : (extGr1FiltMod BS F wt hwt (k + 1)).M),
        x ∈ (extGr1FiltMod BS F wt hwt (k + 1)).grading m →
        ret x ∈ (extGr1FiltMod BS F wt hwt k).grading m := fun m x hx ↦ by
      have hx' : x.1 ∈ freeExtGrading BS F m := hx
      exact sub_mem hx' (wtProj_mem_grading wt (k + 1) hx')
    exact kProj_of_splitSes incl proj ret sec hr_gr (fun _ _ h ↦ h)
      hri hps hpi hsplit ih (kProj_extGr1PieceMod BS F hS wt hwt k)

/-- `extGrMod BS F r` is K-projective over `S` for every `r : ℕ`. -/
private lemma kProj_extGrMod
    (hS : kProj (groundDGA R) (restrictScalars (baseHom S) (regularModule S)))
    (wt : ι → ℕ) (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) (r : ℕ) :
    kProj S (extGrMod BS F r) := by
  have hlen0_wt : ∀ {u v : Fin n} (w : ExtWord BS F u v), w.weight (fun _ ↦ 0) = 0 → w.weight wt = 0 := by
    intro u v w hw0
    cases w with
    | base _ => rfl
    | cons _ _ _ rest' => exfalso; change 0 + 1 + rest'.weight (fun _ ↦ 0) = 0 at hw0; omega
  have h1 : kProj S (extGrMod BS F 1) := by
    let M := Finset.univ.sup fun i : ι ↦ wt i + 1
    let i : extGrMod BS F 1 ⟶ extGr1FiltMod BS F wt hwt M :=
      { toFun := { toFun := fun x ↦ ⟨x.1, fun w hw ↦ by
                     have hwl := mem_wtSub_iff.mp x.2 w hw
                     refine ⟨hwl, ?_⟩
                     rcases w with ⟨u, v, ⟨_⟩ | ⟨_, j, _, rest⟩⟩
                     · exfalso; change 0 = 1 at hwl; omega
                     · have hr0 : rest.weight (fun _ ↦ 0) = 0 := by
                         change 0 + 1 + rest.weight (fun _ ↦ 0) = 1 at hwl; omega
                       change wt j + 1 + rest.weight wt ≤ M
                       rw [hlen0_wt rest hr0, add_zero]
                       exact Finset.le_sup (f := fun i : ι ↦ wt i + 1) (Finset.mem_univ j)⟩
                   map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
    let r' : extGr1FiltMod BS F wt hwt M ⟶ extGrMod BS F 1 :=
      { toFun := { toFun := fun x ↦ ⟨x.1, mem_wtSub_iff.mpr fun w hw ↦ (x.2 w hw).1⟩
                   map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
    exact kProj_of_retract i r' (DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl))
      (kProj_extGr1FiltMod BS F hS wt hwt M)
  induction r with
  | zero =>
    exact (acyclic' S).leftOrthogonal.prop_of_iso
      ((toHomotopyCategory S).mapIso (extGrZeroIso BS F))
      (leftOrthogonal_acyclic_toHomotopyCategory_regularModule S)
  | succ r ih =>
    have ht := tensorHomotopy_leftOrthogonal (extGrBim BS F r) ih h1
    exact (acyclic' S).leftOrthogonal.prop_of_iso
      ((tensorCompFunctor_quotient (extGrBim BS F r)).symm.app (extGrMod BS F 1) ≪≫
        (toHomotopyCategory S).mapIso (extGrSuccIso BS F r)) ht

/-- If `flipModule (compTensor N (regularRight (baseHom B)))` is K-projective over `oppAlgebra A`,
then `tensorCompFunctor N` preserves quasi-isomorphisms. -/
private lemma tensorPreservesQuasiIso_of_flip_kProj {A B : DifferentialGradedAlgebra.{0, 0} R}
    (N : Bimodule A B)
    (hN : kProj (oppAlgebra A) (flipModule (compTensor N (regularRight (baseHom B)))))
    {X X' : DifferentialGradedModule.{0, 0, 0} A} (f : X ⟶ X')
    (hf : QuasiIso ((forgetToCochainComplex A).map f)) :
    QuasiIso ((forgetToCochainComplex B).map ((tensorCompFunctor N).map f)) := by
  let ψ := baseHom B
  let NR := compTensor N (regularRight ψ)
  have hfm : QuasiIso ((forgetToCochainComplex (degreeZero R R)).map (flipMap f).rightHom) := by
    have h := restrictScalarsHom_toCochainMap (baseHom A) f
    change QuasiIso (restrictScalarsHom (baseHom A) f).toCochainMap
    rwa [h]
  have hplain := quasiIso_tensorHomOfBimoduleHom_of_kProj (flipModule NR) (flipMap f) hfm hN
  let iso (Y : DifferentialGradedModule.{0, 0, 0} A) :
      restrictScalars ψ (tensorObj N Y) ≅ tensorObj (flip Y) (flipModule NR) :=
    (tensorRegularRightIso ψ (tensorObj N Y)).symm ≪≫
      (assocIso N (regularRight ψ) Y).symm ≪≫
      tensorFlipIso NR Y
  have hnat : restrictScalarsHom ψ ((tensorCompFunctor N).map f) ≫ (iso X').hom =
      (iso X).hom ≫ tensorHomOfBimoduleHom (flipMap f) (flipModule NR) := by
    have h1 := (tensorRegularRightNatIso ψ).inv.naturality ((tensorCompFunctor N).map f)
    have h2 := (tensorCompFunctorAssocIso N (regularRight ψ)).inv.naturality f
    have h3 := tensorFlipIso_naturality NR f
    dsimp only [iso, Iso.trans_hom, Iso.symm_hom]
    have h1' : restrictScalarsHom ψ ((tensorCompFunctor N).map f) ≫
          (tensorRegularRightIso ψ (tensorObj N X')).inv =
        (tensorRegularRightIso ψ (tensorObj N X)).inv ≫
          (tensorCompFunctor (regularRight ψ)).map ((tensorCompFunctor N).map f) := h1
    have h2' : (tensorCompFunctor (regularRight ψ)).map ((tensorCompFunctor N).map f) ≫
          (assocIso N (regularRight ψ) X').inv =
        (assocIso N (regularRight ψ) X).inv ≫ (tensorCompFunctor (compTensor N (regularRight ψ))).map f :=
      (tensorCompFunctorAssocIso N (regularRight ψ)).inv.naturality f
    rw [← Category.assoc, h1', Category.assoc, ← Category.assoc ((tensorCompFunctor (regularRight ψ)).map _),
      h2', Category.assoc]
    exact congrArg _ (congrArg _ h3)
  have harr : Arrow.mk (restrictScalarsHom ψ ((tensorCompFunctor N).map f)) ≅
      Arrow.mk (tensorHomOfBimoduleHom (flipMap f) (flipModule NR)) :=
    Arrow.isoMk (iso X) (iso X') hnat.symm
  have hqr := (quasiIso_iff_of_arrow_mk_iso _ _
    ((forgetToCochainComplex (degreeZero R R)).mapArrow.mapIso harr)).2 hplain
  have hcoch := restrictScalarsHom_toCochainMap ψ ((tensorCompFunctor N).map f)
  change QuasiIso ((tensorCompFunctor N).map f).toCochainMap
  rwa [← hcoch]

/-- Canonical opposite-DGA isomorphism `freeExtDGA BS.opp (F.opp BS.idem_mem) ⟶ oppAlgebra (freeExtDGA BS F)`
preserving the word-length filtration, yielding `extGr_tensorPreservesQuasiIso`. -/
private lemma extGr_tensorPreservesQuasiIso
    (hS : kProj (groundDGA R) (restrictScalars (baseHom S) (regularModule S)))
    (wt : ι → ℕ) (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) (r : ℕ)
    {X X' : DifferentialGradedModule.{0, 0, 0} S} (f : X ⟶ X')
    (hf : QuasiIso ((forgetToCochainComplex S).map f)) :
    QuasiIso ((forgetToCochainComplex S).map ((tensorCompFunctor (extGrBim BS F r)).map f)) := by
  let S' := oppAlgebra S
  let BS' := BS.opp
  let F' : FreeExtData S' BS'.idem ι := F.opp BS.idem_mem
  let T := freeExtDGA BS F
  let T' := freeExtDGA BS' F'
  let φ_T : S.Hom (oppAlgebra T') := (AntiHom.ofRead (freeExtIncl BS' F')).hom
  have hφ_T : ∀ a : S.A, φ_T.toAlgebraHom a = rev T' ((freeExtIncl BS' F').toAlgebraHom (rev S a)) := fun a ↦
    ((AntiHom.ofRead (freeExtIncl BS' F')).apply a).trans (congrArg (rev T') (AntiHom.ofRead_val _ a))
  let φ_T' : S'.Hom (oppAlgebra T) := DifferentialGradedAlgebra.oppHom (freeExtIncl BS F)
  have hφ_T' : ∀ a : S.A, φ_T'.toAlgebraHom (rev S a) = rev T ((freeExtIncl BS F).toAlgebraHom a) := fun a ↦ by
    change rev T ((freeExtIncl BS F).toAlgebraHom ((rev S).symm (rev S a))) = _
    rw [LinearEquiv.symm_apply_apply]
  let aT : AntiHom T T' :=
    { hom := freeExtLift (B := BS) (F := F) φ_T (fun i ↦ rev T' (freeExtGen BS' F' i))
        (fun i ↦ (rev_mem T' _ _).mpr (freeExtGen_mem BS' F' i))
        (fun i ↦ by
          rw [hφ_T, rev_mul_right T' ((freeExtIncl BS' F').map_grading 0 _ ((rev_mem S 0 _).mpr (BS.idem_mem _)))]
          refine congrArg (rev T') ?_
          rw [show rev S (BS.idem (F.vL i)) = BS'.idem (F'.vR i) from by
            change rev S (BS.idem (F.vL i)) = rev S (BS.idem (F.vL i).rev.rev); rw [Fin.rev_rev]]
          exact freeExtGen_right BS' F' i)
        (fun i ↦ by
          rw [hφ_T, rev_mul_left T' ((freeExtIncl BS' F').map_grading 0 _ ((rev_mem S 0 _).mpr (BS.idem_mem _)))]
          refine congrArg (rev T') ?_
          rw [show rev S (BS.idem (F.vR i)) = BS'.idem (F'.vL i) from by
            change rev S (BS.idem (F.vR i)) = rev S (BS.idem (F.vR i).rev.rev); rw [Fin.rev_rev]]
          exact freeExtGen_left BS' F' i)
        (fun i ↦ by
          rw [← rev_d T', freeExtGen_d BS' F' i, map_add, map_sum, hφ_T]
          refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [rev_envAct T' (freeExtGen_mem BS' F' j)]
          congr 1
          have h1 := congrArg (fun g : (Env.E S').Hom (Env.E (oppAlgebra T')) ↦
              g.toAlgebraHom ((envOpp S).toAlgebraHom (F.K.δ j i))) (envOpp_comp_envMap (freeExtIncl BS' F'))
          have h3 := congrArg (fun g : (Env.E S).Hom (Env.E (oppAlgebra S')) ↦
              g.toAlgebraHom (F.K.δ j i)) (envOpp_comp_oppOppInv S)
          change ((envOpp T').comp (envMap (freeExtIncl BS' F'))).toAlgebraHom ((envOpp S).toAlgebraHom (F.K.δ j i)) =
            (envMap ((DifferentialGradedAlgebra.oppHom (freeExtIncl BS' F')).comp (AntiHom.doubleRev S))).toAlgebraHom (F.K.δ j i)
          rw [h1, envMap_comp]
          exact congrArg (envMap (DifferentialGradedAlgebra.oppHom (freeExtIncl BS' F'))).toAlgebraHom h3) }
  let bT : AntiHom T' T :=
    { hom := freeExtLift (B := BS') (F := F') φ_T' (fun i ↦ rev T (freeExtGen BS F i))
        (fun i ↦ (rev_mem T _ _).mpr (freeExtGen_mem BS F i))
        (fun i ↦ by
          change φ_T'.toAlgebraHom (rev S (BS.idem (F.vR i).rev.rev)) * _ = _
          rw [Fin.rev_rev, hφ_T', rev_mul_right T ((freeExtIncl BS F).map_grading 0 _ (BS.idem_mem _))]
          exact congrArg (rev T) (freeExtGen_right BS F i))
        (fun i ↦ by
          change _ * φ_T'.toAlgebraHom (rev S (BS.idem (F.vL i).rev.rev)) = _
          rw [Fin.rev_rev, hφ_T', rev_mul_left T ((freeExtIncl BS F).map_grading 0 _ (BS.idem_mem _))]
          exact congrArg (rev T) (freeExtGen_left BS F i))
        (fun i ↦ by
          rw [← rev_d T, freeExtGen_d BS F i, map_add, map_sum]
          refine congrArg₂ (· + ·) (hφ_T' (F.ω i)).symm (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [rev_envAct T (freeExtGen_mem BS F j)]
          congr 1
          exact congrArg (fun g : (Env.E S).Hom (Env.E (oppAlgebra T)) ↦ g.toAlgebraHom (F.K.δ j i))
            (envOpp_comp_envMap (freeExtIncl BS F))) }
  have haT_incl : ∀ a : S.A, aT.val ((freeExtIncl BS F).toAlgebraHom a) =
      (freeExtIncl BS' F').toAlgebraHom (rev S a) := fun a ↦ by
    apply (rev T').injective; rw [← aT.apply]; dsimp only [aT]
    exact (freeExtLift_incl _ _ _ _ _ _ a).trans (hφ_T a)
  have haT_gen : ∀ i : ι, aT.val (freeExtGen BS F i) = freeExtGen BS' F' i := fun i ↦ by
    apply (rev T').injective; rw [← aT.apply]; dsimp only [aT]
    exact freeExtLift_gen _ _ _ _ _ _ i
  have hbT_incl : ∀ a : S.A, bT.val ((freeExtIncl BS' F').toAlgebraHom (rev S a)) =
      (freeExtIncl BS F).toAlgebraHom a := fun a ↦ by
    apply (rev T).injective; rw [← bT.apply]; dsimp only [bT]
    exact (freeExtLift_incl _ _ _ _ _ _ (rev S a)).trans (hφ_T' a)
  have hbT_gen : ∀ i : ι, bT.val (freeExtGen BS' F' i) = freeExtGen BS F i := fun i ↦ by
    apply (rev T).injective; rw [← bT.apply]; dsimp only [bT]
    exact freeExtLift_gen _ _ _ _ _ _ i
  have hba : ∀ x : T.A, bT.val (aT.val x) = x := fun x ↦ by
    have h1 : bT.read.comp aT.hom = T.idHom := freeExtHom_ext
      (fun a ↦ by change bT.read.toAlgebraHom (aT.hom.toAlgebraHom _) = _; rw [aT.apply, AntiHom.read_rev, haT_incl, hbT_incl]; rfl)
      (fun i ↦ by change bT.read.toAlgebraHom (aT.hom.toAlgebraHom _) = _; rw [aT.apply, AntiHom.read_rev, haT_gen, hbT_gen]; rfl)
    have := congrArg (fun g : T.Hom T ↦ g.toAlgebraHom x) h1
    change bT.read.toAlgebraHom (aT.hom.toAlgebraHom x) = x at this
    rwa [aT.apply, AntiHom.read_rev] at this
  have hab : ∀ y : T'.A, aT.val (bT.val y) = y := fun y ↦ by
    have h2 : aT.read.comp bT.hom = T'.idHom := freeExtHom_ext
      (fun a' ↦ by obtain ⟨a, rfl⟩ := (rev S).surjective a'
                   change aT.read.toAlgebraHom (bT.hom.toAlgebraHom _) = _; rw [bT.apply, AntiHom.read_rev, hbT_incl, haT_incl]; rfl)
      (fun i ↦ by change aT.read.toAlgebraHom (bT.hom.toAlgebraHom _) = _; rw [bT.apply, AntiHom.read_rev, hbT_gen, haT_gen]; rfl)
    have := congrArg (fun g : T'.Hom T' ↦ g.toAlgebraHom y) h2
    change aT.read.toAlgebraHom (bT.hom.toAlgebraHom y) = y at this
    rwa [bT.apply, AntiHom.read_rev] at this
  -- `aT.val` and `bT.val` preserve word-length exactness
  have haT_mul : ∀ {p q : ℤ} {x y : T.A}, x ∈ T.grading p → y ∈ T.grading q →
      aT.val (x * y) = ((p * q).negOnePow : ℤ) • (aT.val y * aT.val x) := fun {p q x y} hx hy ↦ by
    apply (rev T').injective
    have hx' : aT.val x ∈ T'.grading p := (rev_mem T' p _).mp (by rw [← aT.apply]; exact aT.hom.map_grading p x hx)
    have hy' : aT.val y ∈ T'.grading q := (rev_mem T' q _).mp (by rw [← aT.apply]; exact aT.hom.map_grading q y hy)
    rw [← aT.apply, map_mul, aT.apply, aT.apply, rev_mul T' hy' hx', map_zsmul, Units.smul_def, mul_comm q p]
  have hbT_mul : ∀ {p q : ℤ} {x y : T'.A}, x ∈ T'.grading p → y ∈ T'.grading q →
      bT.val (x * y) = ((p * q).negOnePow : ℤ) • (bT.val y * bT.val x) := fun {p q x y} hx hy ↦ by
    apply (rev T).injective
    have hx' : bT.val x ∈ T.grading p := (rev_mem T p _).mp (by rw [← bT.apply]; exact bT.hom.map_grading p x hx)
    have hy' : bT.val y ∈ T.grading q := (rev_mem T q _).mp (by rw [← bT.apply]; exact bT.hom.map_grading q y hy)
    rw [← bT.apply, map_mul, bT.apply, bT.apply, rev_mul T hy' hx', map_zsmul, Units.smul_def, mul_comm q p]
  have haT_len : ∀ {u v : Fin n} (w : ExtWord BS F u v),
      ∀ z ∈ (aT.val (freeExtOfWord BS F ⟨u, v, w⟩) : ExtCarrier BS' F').support,
        extIdxLen z = w.weight (fun _ ↦ 0) := by
    intro u v w
    induction w with
    | base b =>
      rw [← freeExtOfS_basis b]
      change ∀ z ∈ (aT.val ((freeExtIncl BS F).toAlgebraHom (BS.basis b))).support, _
      rw [haT_incl]
      exact support_freeExtOfS_weight (fun _ ↦ 0) _
    | cons b i hb rest ih =>
      let a₁ : T.A := freeExtOfS BS F (BS.basis b)
      let a₂ : T.A := freeExtGen BS F i
      let a₃ : T.A := freeExtOfWord BS F ⟨F.vR i, _, rest⟩
      have hw : (freeExtOfWord BS F ⟨BS.bLeft b, _, .cons b i hb rest⟩ : T.A) = a₁ * a₂ * a₃ :=
        (freeExtOfWord_cons_eq b i hb rest).trans (freeExtConsS_eq_mul BS F i _ _)
      rw [hw, haT_mul (SetLike.mul_mem_graded (freeExtOfS_mem (BS.basis_mem b)) (freeExtGen_mem BS F i))
        (freeExtOfWord_mem _), haT_mul (freeExtOfS_mem (BS.basis_mem b)) (freeExtGen_mem BS F i),
        haT_gen]
      have hbi : aT.val (freeExtOfS BS F (BS.basis b)) = freeExtOfS BS' F' (rev S (BS.basis b)) := haT_incl _
      change ∀ z ∈ ((((BS.bDeg b + F.K.deg i) * rest.deg).negOnePow : ℤ) •
        ((aT.val (freeExtOfWord BS F ⟨F.vR i, _, rest⟩) : T'.A) *
          (((BS.bDeg b * F.K.deg i).negOnePow : ℤ) • (freeExtGen BS' F' i *
            aT.val (freeExtOfS BS F (BS.basis b))))) : ExtCarrier BS' F').support, _
      rw [hbi, mul_smul_comm]
      apply support_weight_of_zsmul (wt := fun _ ↦ 0) (P := (· = ExtWord.weight (fun _ ↦ 0) (.cons b i hb rest)))
      apply support_weight_of_zsmul (wt := fun _ ↦ 0) (P := (· = ExtWord.weight (fun _ ↦ 0) (.cons b i hb rest)))
      have hg : ∀ z ∈ (freeExtMulLin BS' F' (freeExtGen BS' F' i) (freeExtOfS BS' F' (rev S (BS.basis b)))).support,
          extIdxLen z = 1 :=
        support_freeExtMulLin_ofS_right (wt := fun _ ↦ 0) (P := (· = 1))
          (support_freeExtConsS_weight (wt := fun _ ↦ 0) (P := (· = 1)) i _
            (fun z hz ↦ by rw [support_freeExtOfS_weight _ _ z hz])) _
      intro z hz
      have h := lenProj_mul_eq BS' F' (rest.weight (fun _ ↦ 0)) 1 ih hg z hz
      exact h.trans (by change rest.weight (fun _ ↦ 0) + 1 = 0 + 1 + rest.weight (fun _ ↦ 0); omega)
  have hbT_len : ∀ {u v : Fin n} (w : ExtWord BS' F' u v),
      ∀ z ∈ (bT.val (freeExtOfWord BS' F' ⟨u, v, w⟩) : ExtCarrier BS F).support,
        extIdxLen z = w.weight (fun _ ↦ 0) := by
    intro u v w
    induction w with
    | base b =>
      rw [← freeExtOfS_basis b]
      change ∀ z ∈ (bT.val ((freeExtIncl BS' F').toAlgebraHom (rev S (BS.basis b)))).support, _
      rw [hbT_incl]
      exact support_freeExtOfS_weight (fun _ ↦ 0) _
    | cons b i hb rest ih =>
      let a₁ : T'.A := freeExtOfS BS' F' (BS'.basis b)
      let a₂ : T'.A := freeExtGen BS' F' i
      let a₃ : T'.A := freeExtOfWord BS' F' ⟨F'.vR i, _, rest⟩
      have hw : (freeExtOfWord BS' F' ⟨BS'.bLeft b, _, .cons b i hb rest⟩ : T'.A) = a₁ * a₂ * a₃ :=
        (freeExtOfWord_cons_eq b i hb rest).trans (freeExtConsS_eq_mul BS' F' i _ _)
      rw [hw, hbT_mul (SetLike.mul_mem_graded (freeExtOfS_mem (BS'.basis_mem b)) (freeExtGen_mem BS' F' i))
        (freeExtOfWord_mem _), hbT_mul (freeExtOfS_mem (BS'.basis_mem b)) (freeExtGen_mem BS' F' i),
        hbT_gen]
      have hbi : bT.val (freeExtOfS BS' F' (BS'.basis b)) = freeExtOfS BS F (BS.basis b) := hbT_incl _
      change ∀ z ∈ ((((BS'.bDeg b + F'.K.deg i) * rest.deg).negOnePow : ℤ) •
        ((bT.val (freeExtOfWord BS' F' ⟨F'.vR i, _, rest⟩) : T.A) *
          (((BS'.bDeg b * F'.K.deg i).negOnePow : ℤ) • (freeExtGen BS F i *
            bT.val (freeExtOfS BS' F' (BS'.basis b))))) : ExtCarrier BS F).support, _
      rw [hbi, mul_smul_comm]
      apply support_weight_of_zsmul (wt := fun _ ↦ 0) (P := (· = ExtWord.weight (fun _ ↦ 0) (.cons b i hb rest)))
      apply support_weight_of_zsmul (wt := fun _ ↦ 0) (P := (· = ExtWord.weight (fun _ ↦ 0) (.cons b i hb rest)))
      have hg : ∀ z ∈ (freeExtMulLin BS F (freeExtGen BS F i) (freeExtOfS BS F (BS.basis b))).support,
          extIdxLen z = 1 :=
        support_freeExtMulLin_ofS_right (wt := fun _ ↦ 0) (P := (· = 1))
          (support_freeExtConsS_weight (wt := fun _ ↦ 0) (P := (· = 1)) i _
            (fun z hz ↦ by rw [support_freeExtOfS_weight _ _ z hz])) _
      intro z hz
      have h := lenProj_mul_eq BS F (rest.weight (fun _ ↦ 0)) 1 ih hg z hz
      exact h.trans (by change rest.weight (fun _ ↦ 0) + 1 = 0 + 1 + rest.weight (fun _ ↦ 0); omega)
  have hbT_sub : ∀ (x : ExtCarrier BS' F'), (∀ w ∈ x.support, extIdxLen w = r) →
      ∀ z ∈ (bT.val x : ExtCarrier BS F).support, extIdxLen z = r := fun x hx ↦ by
    rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
    refine support_weight_of_sum (wt := fun _ ↦ 0) (P := (· = r)) _ _ fun w hw ↦ ?_
    rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS' F' w by simp [freeExtOfWord], map_smul]
    exact support_weight_of_smul (wt := fun _ ↦ 0) (P := (· = r)) _ fun z hz ↦
      (hbT_len w.2.2 z hz).trans (hx w hw)
  have haT_sub : ∀ (x : ExtCarrier BS F), (∀ w ∈ x.support, extIdxLen w = r) →
      ∀ z ∈ (aT.val x : ExtCarrier BS' F').support, extIdxLen z = r := fun x hx ↦ by
    rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
    refine support_weight_of_sum (wt := fun _ ↦ 0) (P := (· = r)) _ _ fun w hw ↦ ?_
    rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS F w by simp [freeExtOfWord], map_smul]
    exact support_weight_of_smul (wt := fun _ ↦ 0) (P := (· = r)) _ fun z hz ↦
      (haT_len w.2.2 z hz).trans (hx w hw)
  have hbT_proj : ∀ (k : ℕ) (x : ExtCarrier BS' F'),
      bT.val (lenProj BS' F' k x) = lenProj BS F k (bT.val x) := fun k x ↦ by
    conv_rhs => rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, map_sum]
    conv_lhs => rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show Finsupp.single w (x w) = x w • freeExtOfWord BS' F' w by simp [freeExtOfWord],
      map_smul, map_smul, map_smul, map_smul, lenProj, wtProj_ofWord]
    congr 1
    by_cases hw : extIdxLen w = k
    · rw [if_pos hw, wtProj_eq_self (wt := fun _ ↦ 0) (fun z hz ↦ (hbT_len w.2.2 z hz).trans hw)]
    · rw [if_neg hw, map_zero, wtProj_eq_zero (wt := fun _ ↦ 0) (fun z hz h ↦ hw ((hbT_len w.2.2 z hz).symm.trans h))]
  have hbT_d : ∀ x : T'.A, bT.val (T'.d x) = T.d (bT.val x) := fun x ↦ by
    apply (rev T).injective
    rw [← bT.apply, bT.hom.map_d, bT.apply, rev_d T]
  let NR := compTensor (extGrBim BS F r) (regularRight (baseHom S))
  let eRR := tensorRegularRightIso (baseHom S) (extGrMod BS F r)
  let toNR : (extGrMod BS F r).M ≃ₗ[R] (flipModule NR).M :=
    ({ toFun := eRR.inv.toFun
       invFun := eRR.hom.toFun
       map_add' := map_add eRR.inv.toFun
       map_smul' := map_smul eRR.inv.toFun
       left_inv := LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun eRR.inv_hom_id)
       right_inv := LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun eRR.hom_inv_id) } :
      (extGrMod BS F r).M ≃ₗ[R] NR.rightModule.M).trans (flipUnderlying NR).symm
  have hiso : extGrMod BS' F' r ≅ flipModule NR := by
    let fwd : extGrMod BS' F' r ⟶ flipModule NR :=
      { toFun :=
          { toFun := fun x ↦ toNR ⟨bT.val x.1, mem_wtSub_iff.mpr (hbT_sub x.1 (mem_wtSub_iff.mp x.2))⟩
            map_add' := fun _ _ ↦ by
              rw [← map_add]; congr 1; exact Subtype.ext (map_add bT.val _ _)
            map_smul' := fun c _ ↦ by
              rw [← map_smul]; congr 1; exact Subtype.ext (map_smul bT.val c _) }
        map_smul := fun x a' ↦ by
          induction x using DirectSum.Decomposition.inductionOn (extGrMod BS' F' r).grading with
          | zero => simp [smul_zero, map_zero]
          | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add] at h₁ h₂ ⊢; exact congrArg₂ (· + ·) h₁ h₂
          | @homogeneous q x =>
            induction a' using DirectSum.Decomposition.inductionOn S'.grading with
            | zero => simp [MulOpposite.op_zero, zero_smul, map_zero]
            | add a₁ a₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add] at h₁ h₂ ⊢; exact congrArg₂ (· + ·) h₁ h₂
            | @homogeneous m a' =>
              have haS : (rev S).symm a'.1 ∈ S.grading m := ((opposite R S).mem_grading_iff m a'.1).1 a'.2
              have hxT : bT.val x.1.1 ∈ T.grading q :=
                (rev_mem T q _).mp (by rw [← bT.apply]; exact bT.hom.map_grading q x.1.1 x.2)
              let y : (extGrMod BS F r).M := ⟨bT.val x.1.1, mem_wtSub_iff.mpr (hbT_sub x.1.1 (mem_wtSub_iff.mp x.1.2))⟩
              have hy : y ∈ (extGrMod BS F r).grading q := hxT
              have hrev_a : a'.1 = rev S ((rev S).symm a'.1) := ((rev S).apply_symm_apply a'.1).symm
              let x' : T'.A := x.1.1
              let a0 : T'.A := freeExtOfS BS' F' a'.1
              have hmul : bT.val (x' * a0) =
                  ((q * m).negOnePow : ℤ) • freeExtMulLeftS BS F ((rev S).symm a'.1) (bT.val x.1.1) := by
                rw [hbT_mul (show x' ∈ T'.grading q from x.2) (show a0 ∈ T'.grading m from freeExtOfS_mem a'.2)]
                congr 1
                have ha0_eq : bT.val a0 = (freeExtIncl BS F).toAlgebraHom ((rev S).symm a'.1) := by
                  change bT.val ((freeExtIncl BS' F').toAlgebraHom a'.1) = _
                  conv_lhs => rw [hrev_a]
                  exact hbT_incl ((rev S).symm a'.1)
                rw [ha0_eq]; exact freeExtMulLin_ofS _ _
              have hfl := flipUnderlying_action' NR a'.2
                (flipUnderlying_symm_grading NR
                  ((tensorRegularRightIso (baseHom S) (extGrMod BS F r)).inv.map_grading q y hy))
              apply (flipUnderlying NR).injective
              change (flipUnderlying NR) (toNR ⟨bT.val (x' * a0), _⟩) =
                (flipUnderlying NR) (op a'.1 • (flipUnderlying NR).symm (eRR.inv.toFun y))
              rw [hfl]
              dsimp only [toNR, eRR, LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
              rw [(flipUnderlying NR).apply_symm_apply, (flipUnderlying NR).apply_symm_apply]
              rw [show leftActionTotal S (degreeZero R R) NR.rightModule NR.leftAction.val
                  ((opposite R S).equiv a'.1) (eRR.inv.toFun y) =
                  ((NR.leftAction.val.action m ⟨(rev S).symm a'.1, haS⟩).v q (q + m) rfl
                    ⟨eRR.inv.toFun y, eRR.inv.map_grading q y hy⟩).1 from
                leftActionTotal_eq_action_v NR ⟨(rev S).symm a'.1, haS⟩ ⟨eRR.inv.toFun y, eRR.inv.map_grading q y hy⟩]
              apply (show Function.Injective (tensorRegularRightIso (baseHom S) (extGrMod BS F r)).hom.toFun from
                fun u v huv ↦ by
                  have h1 : ∀ t, (tensorRegularRightIso (baseHom S) (extGrMod BS F r)).inv.toFun
                      ((tensorRegularRightIso (baseHom S) (extGrMod BS F r)).hom.toFun t) = t := fun t ↦
                    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun
                      (tensorRegularRightIso (baseHom S) (extGrMod BS F r)).hom_inv_id) t
                  have := congrArg (tensorRegularRightIso (baseHom S) (extGrMod BS F r)).inv.toFun huv
                  rwa [h1, h1] at this)
              have hinv : ∀ t, (tensorRegularRightIso (baseHom S) (extGrMod BS F r)).hom.toFun
                  ((tensorRegularRightIso (baseHom S) (extGrMod BS F r)).inv.toFun t) = t := fun t ↦
                LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun
                  (tensorRegularRightIso (baseHom S) (extGrMod BS F r)).inv_hom_id) t
              rw [hinv, map_smul]
              have hlNR : ∀ z : NR.rightModule.M,
                  (tensorRegularRightIso (baseHom S) (extGrMod BS F r)).hom.toFun
                    (leftActionTotal S (degreeZero R R) NR.rightModule NR.leftAction.val ((rev S).symm a'.1) z) =
                  leftActionTotal S S (extGrBim BS F r).rightModule (extGrBim BS F r).leftAction.val ((rev S).symm a'.1)
                    ((tensorRegularRightIso (baseHom S) (extGrMod BS F r)).hom.toFun z) := by
                intro z
                refine LinearMap.congr_fun (tensorObj_linearMap_ext (regularRight (baseHom S)) (extGrMod BS F r)
                  ((tensorRegularRightIso (baseHom S) (extGrMod BS F r)).hom.toFun.comp
                    (leftActionTotal S (degreeZero R R) NR.rightModule NR.leftAction.val ((rev S).symm a'.1)))
                  ((leftActionTotal S S (extGrBim BS F r).rightModule (extGrBim BS F r).leftAction.val ((rev S).symm a'.1)).comp
                    (tensorRegularRightIso (baseHom S) (extGrMod BS F r)).hom.toFun) fun u s ↦ ?_) z
                simp only [LinearMap.comp_apply]
                have hct := compTensor_leftActionTotal_tensorPure (extGrBim BS F r) (regularRight (baseHom S))
                  ⟨(rev S).symm a'.1, haS⟩ u s
                change (tensorRegularRightIso (baseHom S) (extGrMod BS F r)).hom.toFun
                    (leftActionTotal S (degreeZero R R) NR.rightModule NR.leftAction.val
                      (⟨(rev S).symm a'.1, haS⟩ : S.grading m).1
                      ((tensorPure (regularRight (baseHom S)) (extGrBim BS F r).rightModule).toLinearMap u s)) = _
                rw [hct]
                dsimp only [LinearMap.comp_apply]
                exact (tensorRegularRightIso_hom_pure (baseHom S) (extGrMod BS F r)
                    (lact (extGrBim BS F r) ((rev S).symm a'.1) u) s).trans
                  (by
                    change op (show S.A from s) • lact (extGrBim BS F r) ((rev S).symm a'.1) u =
                      lact (extGrBim BS F r) ((rev S).symm a'.1)
                        ((tensorRegularRightIso (baseHom S) (extGrMod BS F r)).hom.toFun
                          ((tensorPure (regularRight (baseHom S)) (extGrMod BS F r)).toLinearMap u s))
                    rw [tensorRegularRightIso_hom_pure (baseHom S) (extGrMod BS F r) u s]
                    apply Subtype.ext
                    change freeExtMulLin BS F (lact (extGrBim BS F r) ((rev S).symm a'.1) u).1 (freeExtOfS BS F s) =
                      (lact (extGrBim BS F r) ((rev S).symm a'.1) (op (show S.A from s) • u)).1
                    rw [congrArg Subtype.val (lact_extGrBim BS F r haS u),
                      congrArg Subtype.val (lact_extGrBim BS F r haS (op (show S.A from s) • u))]
                    change freeExtMulLin BS F (freeExtMulLeftS BS F ((rev S).symm a'.1) u.1) (freeExtOfS BS F s) =
                      freeExtMulLeftS BS F ((rev S).symm a'.1) (freeExtMulLin BS F u.1 (freeExtOfS BS F s))
                    rw [← freeExtMulLin_ofS, ← freeExtMulLin_ofS, freeExtMulLin_assoc])
              rw [← leftActionTotal_eq_action_v NR ⟨_, haS⟩ ⟨_, _⟩, hlNR, hinv,
                leftActionTotal_apply S S (extGrBim BS F r).rightModule (extGrBim BS F r).leftAction.val m ⟨_, haS⟩,
                totalizeCochain_apply_of_eq S (extGrBim BS F r).rightModule m q (q + m) rfl _ ⟨y, hy⟩]
              apply Subtype.ext
              rw [Int.cast_smul_eq_zsmul R, mul_comm m q]
              exact hmul
        map_grading := fun m x hx ↦ flipUnderlying_symm_grading NR
          ((tensorRegularRightIso (baseHom S) (extGrMod BS F r)).inv.map_grading m _
            ((rev_mem T m _).mp (by change rev T (bT.val x.1) ∈ _; rw [← bT.apply]; exact bT.hom.map_grading m x.1 hx)))
        map_d := LinearMap.ext fun x ↦ by
          apply (flipUnderlying NR).injective
          let hx' : (extGrMod BS F r).M := ⟨bT.val x.1, mem_wtSub_iff.mpr (hbT_sub x.1 (mem_wtSub_iff.mp x.2))⟩
          change (flipUnderlying NR) ((flipUnderlying NR).symm (eRR.inv.toFun ⟨bT.val (lenProj BS' F' r (T'.d x.1)), _⟩)) =
            (flipUnderlying NR) ((flipModule NR).d ((flipUnderlying NR).symm (eRR.inv.toFun hx')))
          rw [flipUnderlying_d NR, (flipUnderlying NR).apply_symm_apply, (flipUnderlying NR).apply_symm_apply,
            show NR.rightModule.d (eRR.inv.toFun hx') = eRR.inv.toFun ((extGrMod BS F r).d hx') from
              (LinearMap.congr_fun eRR.inv.map_d hx').symm]
          congr 1; apply Subtype.ext
          change bT.val (lenProj BS' F' r (T'.d x.1)) = lenProj BS F r (T.d (bT.val x.1))
          rw [hbT_proj, hbT_d] }
    let invL : (flipModule NR).M →ₗ[R] (extGrMod BS' F' r).M :=
      { toFun := fun z ↦ ⟨aT.val (toNR.symm z).1, mem_wtSub_iff.mpr (haT_sub _ (mem_wtSub_iff.mp (toNR.symm z).2))⟩
        map_add' := fun z₁ z₂ ↦ Subtype.ext (by
          change aT.val (toNR.symm (z₁ + z₂)).1 = aT.val (toNR.symm z₁).1 + aT.val (toNR.symm z₂).1
          rw [map_add]; exact map_add aT.val _ _)
        map_smul' := fun c z₁ ↦ Subtype.ext (by
          change aT.val (toNR.symm (c • z₁)).1 = c • aT.val (toNR.symm z₁).1
          rw [map_smul]; exact map_smul aT.val c _) }
    exact dgIsoOfInv fwd invL
      (fun x ↦ Subtype.ext (by
        change aT.val (toNR.symm (toNR ⟨bT.val x.1, _⟩)).1 = x.1
        rw [toNR.symm_apply_apply]; exact hab x.1))
      (fun z ↦ by
        apply toNR.symm.injective
        change toNR.symm (toNR ⟨bT.val (aT.val (toNR.symm z).1), _⟩) = toNR.symm z
        rw [toNR.symm_apply_apply]; exact Subtype.ext (hba _))
      (fun m z hz ↦ (rev_mem T' m _).mp (by
        change rev T' (aT.val (toNR.symm z).1) ∈ _
        rw [← aT.apply]
        exact aT.hom.map_grading m _ ((tensorRegularRightIso (baseHom S) (extGrMod BS F r)).hom.map_grading m _
          ((flipUnderlying_grading NR m z).1 hz))))
  have hwt' : ∀ j i, F'.K.δ j i ≠ 0 → wt j < wt i := fun j i h ↦
    hwt j i fun h0 ↦ h (by change (envOpp S).toAlgebraHom (F.K.δ j i) = 0; rw [h0, map_zero])
  have hFlip_proj : kProj S' (flipModule NR) :=
    (acyclic' S').leftOrthogonal.prop_of_iso ((toHomotopyCategory S').mapIso hiso)
      (kProj_extGrMod BS' F' (kProj_ground_opp hS) wt hwt' r)
  exact tensorPreservesQuasiIso_of_flip_kProj (extGrBim BS F r) hFlip_proj f hf

/-- Submodule of `α → ExtCarrier BS F` cut on the left by `T.f` and supported on words satisfying `P`. -/
def extColSub {α : Type} [Fintype α] (T : TwistCol.Data S α) (P : ExtIdx BS F → Prop) :
    Submodule R (α → ExtCarrier BS F) where
  carrier := { y | (∀ j, ∀ w ∈ (y j).support, P w) ∧ ∀ j, freeExtMulLeftS BS F (T.f j) (y j) = y j }
  zero_mem' := ⟨fun _ _ h ↦ by simp at h, fun _ ↦ map_zero _⟩
  add_mem' hx hy :=
    ⟨fun j w hw ↦ by classical exact (Finset.mem_union.mp (Finsupp.support_add hw)).elim (hx.1 j w) (hy.1 j w),
     fun j ↦ by simp only [Pi.add_apply, map_add, hx.2 j, hy.2 j]⟩
  smul_mem' c _ hx :=
    ⟨fun j w hw ↦ hx.1 j w (Finsupp.support_smul hw),
     fun j ↦ by simp only [Pi.smul_apply, map_smul, hx.2 j]⟩

/-- Grading on `extColSub BS F T P` matching `TwistCol.module (TwistCol.push (freeExtIncl BS F) T)`. -/
def extColGr {α : Type} [Fintype α] (T : TwistCol.Data S α) (P : ExtIdx BS F → Prop) (m : ℤ) :
    Submodule R (extColSub BS F T P) where
  carrier := { y | ∀ j, y.1 j ∈ freeExtGrading BS F (m - T.deg j) }
  zero_mem' _ := Submodule.zero_mem _
  add_mem' hx hy j := add_mem (hx j) (hy j)
  smul_mem' c _ hx j := Submodule.smul_mem _ c (hx j)

lemma extColGr_isInternal {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data S α) (P : ExtIdx BS F → Prop)
    (hP_left : ∀ (a : S.A) (x : ExtCarrier BS F), (∀ w ∈ x.support, P w) →
      ∀ z ∈ (freeExtMulLeftS BS F a x).support, P z) :
    DirectSum.IsInternal (extColGr BS F T P) := by
  classical
  let Tp := TwistCol.push (freeExtIncl BS F) T
  let proj : ExtCarrier BS F →ₗ[R] ExtCarrier BS F :=
    freeExtLiftWord BS F fun w ↦ if P w then freeExtOfWord BS F w else 0
  have hproj_apply : ∀ (x : ExtCarrier BS F) (w : ExtIdx BS F), proj x w = if P w then x w else 0 := fun x w ↦ by
    conv_lhs => rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, GradedVertexBasis.finsupp_sum_apply]
    have hterm : ∀ u ∈ x.support, proj (Finsupp.single u (x u)) w = if u = w ∧ P w then x u else 0 := fun u _ ↦ by
      rw [show Finsupp.single u (x u) = x u • freeExtOfWord BS F u by simp [freeExtOfWord],
        map_smul, Finsupp.smul_apply, freeExtLiftWord_ofWord]
      by_cases huw : u = w
      · subst huw; by_cases hP : P u <;> simp [freeExtOfWord, hP]
      · by_cases hP : P u <;> simp [freeExtOfWord, hP, huw, Finsupp.single_eq_of_ne huw]
    rw [Finset.sum_congr rfl hterm]
    by_cases hwx : w ∈ x.support
    · rw [Finset.sum_eq_single w (fun u _ hu ↦ by simp [hu]) (fun h ↦ absurd hwx h)]; simp
    · rw [Finsupp.notMem_support_iff.mp hwx, ite_self]
      exact Finset.sum_eq_zero fun u hu ↦ by simp [show u ≠ w from fun h ↦ hwx (h ▸ hu)]
  have hproj_mem : ∀ m (x : ExtCarrier BS F), x ∈ freeExtGrading BS F m → proj x ∈ freeExtGrading BS F m :=
    fun m x hx w hw ↦ hx w (by rw [Finsupp.mem_support_iff, hproj_apply] at hw
                               exact Finsupp.mem_support_iff.mpr fun h0 ↦ hw (by simp [h0]))
  have hproj_sup : ∀ x w, w ∈ (proj x).support → P w := fun x w hw ↦ by
    rw [Finsupp.mem_support_iff, hproj_apply] at hw; by_contra h; exact hw (by simp [h])
  have hproj_left : ∀ (x : ExtCarrier BS F), (∀ w ∈ x.support, P w) → proj x = x := fun x hx ↦ Finsupp.ext fun w ↦ by
    rw [hproj_apply]; by_cases hwx : w ∈ x.support
    · exact if_pos (hx w hwx)
    · rw [Finsupp.notMem_support_iff.mp hwx, ite_self]
  let grTp (m : ℤ) : Submodule R (α → ExtCarrier BS F) :=
    { carrier := { y | ∀ j, y j ∈ freeExtGrading BS F (m - T.deg j) }
      zero_mem' := fun _ ↦ Submodule.zero_mem _
      add_mem' := fun hx hy j ↦ add_mem (hx j) (hy j)
      smul_mem' := fun c _ hx j ↦ Submodule.smul_mem _ c (hx j) }
  letI : DirectSum.Decomposition (freeExtGrading BS F) := freeExtDecomposition BS F
  let mkPiece (j : α) (m : ℤ) (x : ExtCarrier BS F) : grTp m :=
    ⟨Pi.single j (DirectSum.decompose (freeExtGrading BS F) x (m - T.deg j) : ExtCarrier BS F), fun l ↦ by
      by_cases hlj : l = j
      · subst hlj; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hlj]⟩
  have hgrTp_int : DirectSum.IsInternal grTp := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun m ↦ ?_, eq_top_iff.mpr fun y _ ↦ ?_⟩
    · rw [Submodule.disjoint_def]
      intro y hym hyne
      refine funext fun j ↦ ?_
      have hdisj := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (freeExtGrading BS F)).mp
        (DirectSum.Decomposition.isInternal (freeExtGrading BS F))
      refine Submodule.disjoint_def.mp (hdisj.1 (m - T.deg j)) (y j) (hym j) ?_
      let ev : (α → ExtCarrier BS F) →ₗ[R] ExtCarrier BS F := LinearMap.proj j
      exact (iSup₂_le fun k hk g hg ↦ Submodule.mem_iSup_of_mem (k - T.deg j)
        (Submodule.mem_iSup_of_mem (by omega) (hg j)) :
        (⨆ k, ⨆ (_ : k ≠ m), grTp k) ≤ (⨆ k, ⨆ (_ : k ≠ m - T.deg j), freeExtGrading BS F k).comap ev) hyne
    · have hsum : y = ∑ j : α, ∑ d ∈ (DirectSum.decompose (freeExtGrading BS F) (y j)).support,
          (mkPiece j (d + T.deg j) (y j) : α → ExtCarrier BS F) := funext fun j ↦ by
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp only [Finset.sum_apply, mkPiece, Pi.single_eq_same]
          have hinv := DirectSum.Decomposition.left_inv (ℳ := freeExtGrading BS F) (y j)
          rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] at hinv
          conv_lhs => rw [← hinv]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          exact congrArg (fun k ↦ (DirectSum.decompose (freeExtGrading BS F) (y j) k : ExtCarrier BS F))
            (add_sub_cancel_right d (T.deg j)).symm
        · intro l _ hlj; simp [mkPiece, Pi.single_eq_of_ne (Ne.symm hlj)]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsum]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun d _ ↦
        Submodule.mem_iSup_of_mem (d + T.deg j) (mkPiece j (d + T.deg j) (y j)).2
  letI : DirectSum.Decomposition grTp := hgrTp_int.chooseDecomposition
  let pAll : (α → ExtCarrier BS F) →ₗ[R] (α → ExtCarrier BS F) :=
    { toFun := fun y j ↦ freeExtMulLeftS BS F (T.f j) (proj (y j))
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [map_add]
      map_smul' := fun c _ ↦ funext fun _ ↦ by simp [map_smul] }
  refine isInternal_fixed_comap grTp (extColSub BS F T P) pAll (fun y ↦ ⟨fun hy ↦ funext fun j ↦ ?_, fun hy ↦ ?_⟩)
    (fun m y hy j ↦ ?_)
  · change freeExtMulLeftS BS F (T.f j) (proj (y j)) = y j
    rw [hproj_left (y j) (hy.1 j), hy.2 j]
  · refine ⟨fun j w hw ↦ ?_, fun j ↦ ?_⟩
    · have hj : freeExtMulLeftS BS F (T.f j) (proj (y j)) = y j := congrFun hy j
      rw [← hj] at hw; exact hP_left (T.f j) (proj (y j)) (hproj_sup (y j)) w hw
    · have hj : freeExtMulLeftS BS F (T.f j) (proj (y j)) = y j := congrFun hy j
      conv_lhs => rw [← hj]
      rw [freeExtMulLeftS_assoc, T.f_idem j, hj]
  · change freeExtMulLeftS BS F (T.f j) (proj (y j)) ∈ freeExtGrading BS F (m - T.deg j)
    rw [← freeExtMulLin_ofS]
    simpa [zero_add] using freeExtMulLin_mem (freeExtOfS_mem (T.f_mem j)) (hproj_mem _ _ (hy j))

/-- Word-length `r` associated graded column module `extColMod BS F T r` as a right DG `S`-module. -/
def extColMod {α : Type} [Fintype α] [DecidableEq α] (T : TwistCol.Data S α) (r : ℕ) :
    DifferentialGradedModule.{0, 0, 0} S :=
  letI decomp : DirectSum.Decomposition (extColGr BS F T (fun w ↦ extIdxLen w = r)) :=
    (extColGr_isInternal BS F T (fun w ↦ extIdxLen w = r) fun a _ hx ↦
      support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) (P := (· = r)) a hx).chooseDecomposition
  let rmod : Module S.Aᵐᵒᵖ (extColSub BS F T (fun w ↦ extIdxLen w = r)) :=
    { smul := fun s y ↦ ⟨fun j ↦ freeExtMulLin BS F (y.1 j) (freeExtOfS BS F s.unop),
        ⟨fun j ↦ support_freeExtMulLin_ofS_right (wt := fun _ ↦ 0) (P := (· = r)) (y.2.1 j) s.unop,
         fun j ↦ by rw [← freeExtMulLin_ofS, ← freeExtMulLin_assoc, freeExtMulLin_ofS, y.2.2 j]⟩⟩
      one_smul := fun y ↦ Subtype.ext (funext fun j ↦ freeExtMulLin_one_right (y.1 j))
      mul_smul := fun a b y ↦ Subtype.ext (funext fun j ↦ by
        change freeExtMulLin BS F (y.1 j) (freeExtOfS BS F (b.unop * a.unop)) =
          freeExtMulLin BS F (freeExtMulLin BS F (y.1 j) (freeExtOfS BS F b.unop)) (freeExtOfS BS F a.unop)
        rw [freeExtMulLin_assoc, freeExtMulLin_ofS, freeExtMulLeftS_ofS])
      smul_zero := fun _ ↦ Subtype.ext (funext fun _ ↦ by change freeExtMulLin BS F 0 _ = 0; simp)
      smul_add := fun a x y ↦ Subtype.ext (funext fun j ↦ by
        change freeExtMulLin BS F (x.1 j + y.1 j) (freeExtOfS BS F a.unop) =
          freeExtMulLin BS F (x.1 j) (freeExtOfS BS F a.unop) + freeExtMulLin BS F (y.1 j) (freeExtOfS BS F a.unop)
        rw [map_add, LinearMap.add_apply])
      add_smul := fun a b y ↦ Subtype.ext (funext fun j ↦ by
        change freeExtMulLin BS F (y.1 j) (freeExtOfS BS F (a.unop + b.unop)) =
          freeExtMulLin BS F (y.1 j) (freeExtOfS BS F a.unop) + freeExtMulLin BS F (y.1 j) (freeExtOfS BS F b.unop)
        rw [map_add, map_add])
      zero_smul := fun y ↦ Subtype.ext (funext fun j ↦ by
        change freeExtMulLin BS F (y.1 j) (freeExtOfS BS F (0 : S.A)) = 0; simp) }
  letI : Module S.Aᵐᵒᵖ (extColSub BS F T (fun w ↦ extIdxLen w = r)) := rmod
  haveI : IsScalarTower R S.Aᵐᵒᵖ (extColSub BS F T (fun w ↦ extIdxLen w = r)) := ⟨fun c a y ↦
    Subtype.ext (funext fun j ↦ by
      change freeExtMulLin BS F (y.1 j) (freeExtOfS BS F (c • a.unop)) =
        c • freeExtMulLin BS F (y.1 j) (freeExtOfS BS F a.unop)
      rw [map_smul, map_smul])⟩
  let Tp := TwistCol.push (freeExtIncl BS F) T
  let dFun (y : extColSub BS F T (fun w ↦ extIdxLen w = r)) : α → ExtCarrier BS F :=
    fun j ↦ ∑ i, freeExtMulLeftS BS F (T.δ j i) (y.1 i) +
      TwistCol.sgn T j • lenProj BS F r (freeExtD BS F (y.1 j))
  have hd_mem_sub : ∀ y, dFun y ∈ extColSub BS F T (fun w ↦ extIdxLen w = r) := fun y ↦
    ⟨fun j ↦ support_weight_of_add (wt := fun _ ↦ 0) (P := (· = r))
      (support_weight_of_sum (wt := fun _ ↦ 0) (P := (· = r)) Finset.univ _ fun i _ ↦
        support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) (P := (· = r)) (T.δ j i) (y.2.1 i))
      (support_weight_of_zsmul (wt := fun _ ↦ 0) (P := (· = r)) _ (support_wtProj (fun _ ↦ 0) r _)),
     fun j ↦ by
      change freeExtMulLeftS BS F (T.f j) (∑ i, freeExtMulLeftS BS F (T.δ j i) (y.1 i) +
        TwistCol.sgn T j • lenProj BS F r (freeExtD BS F (y.1 j))) = _
      rw [map_add, map_sum, map_zsmul]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [freeExtMulLeftS_assoc, T.δ_left]
      · congr 1
        rw [← lenProj_mulLeftS, ← freeExtMulLin_ofS]
        have hl : freeExtD BS F (freeExtMulLin BS F (freeExtOfS BS F (T.f j)) (y.1 j)) =
            freeExtMulLin BS F (freeExtOfS BS F (T.f j)) (freeExtD BS F (y.1 j)) := by
          have h := DGA.leibniz_left (freeExtDGA BS F) (freeExtOfS_mem (T.f_mem j)) (y.1 j)
          change freeExtD BS F (freeExtMulLin BS F (freeExtOfS BS F (T.f j)) (y.1 j)) =
            freeExtMulLin BS F (freeExtD BS F (freeExtOfS BS F (T.f j))) (y.1 j) +
              ((0 : ℤ).negOnePow : ℤ) • freeExtMulLin BS F (freeExtOfS BS F (T.f j)) (freeExtD BS F (y.1 j)) at h
          rw [freeExtD_ofS, T.f_d, LinearMap.map_zero, LinearMap.map_zero, LinearMap.zero_apply,
            zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
          exact h
        rw [← hl, freeExtMulLin_ofS, y.2.2 j]⟩
  { M := extColSub BS F T (fun w ↦ extIdxLen w = r)
    rmodule := rmod
    grading := extColGr BS F T (fun w ↦ extIdxLen w = r)
    decomposition := decomp
    smul_mem := fun m p y s (hy : y ∈ extColGr BS F T (fun w ↦ extIdxLen w = r) m) hs j ↦
      dga_mem_congr (B := freeExtDGA BS F) (by omega) (freeExtMulLin_mem (hy j) (freeExtOfS_mem hs))
    d :=
      { toFun := fun y ↦ ⟨dFun y, hd_mem_sub y⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext (funext fun j ↦ by
          change ∑ i, freeExtMulLeftS BS F (T.δ j i) (y₁.1 i + y₂.1 i) +
              TwistCol.sgn T j • lenProj BS F r (freeExtD BS F (y₁.1 j + y₂.1 j)) =
            (∑ i, freeExtMulLeftS BS F (T.δ j i) (y₁.1 i) + TwistCol.sgn T j • lenProj BS F r (freeExtD BS F (y₁.1 j))) +
            (∑ i, freeExtMulLeftS BS F (T.δ j i) (y₂.1 i) + TwistCol.sgn T j • lenProj BS F r (freeExtD BS F (y₂.1 j)))
          simp only [map_add, Finset.sum_add_distrib, smul_add]; abel)
        map_smul' := fun c y₁ ↦ Subtype.ext (funext fun j ↦ by
          change ∑ i, freeExtMulLeftS BS F (T.δ j i) (c • y₁.1 i) +
              TwistCol.sgn T j • lenProj BS F r (freeExtD BS F (c • y₁.1 j)) =
            c • (∑ i, freeExtMulLeftS BS F (T.δ j i) (y₁.1 i) + TwistCol.sgn T j • lenProj BS F r (freeExtD BS F (y₁.1 j)))
          simp only [map_smul, Finset.smul_sum, smul_comm _ c, smul_add]) }
    d_mem := fun m y (hy : y ∈ extColGr BS F T (fun w ↦ extIdxLen w = r) m) j ↦ by
      change (∑ i, freeExtMulLeftS BS F (T.δ j i) (y.1 i) +
          TwistCol.sgn T j • lenProj BS F r (freeExtD BS F (y.1 j))) ∈ freeExtGrading BS F (m + 1 - T.deg j)
      refine add_mem (Submodule.sum_mem _ fun i _ ↦ ?_) ?_
      · rw [← freeExtMulLin_ofS]
        exact dga_mem_congr (B := freeExtDGA BS F) (by omega)
          (freeExtMulLin_mem (freeExtOfS_mem (T.δ_mem j i)) (hy i))
      · exact zsmul_mem (dga_mem_congr (B := freeExtDGA BS F) (by omega)
          (wtProj_mem_grading (fun _ ↦ 0) r (freeExtD_mem BS F _ _ (hy j)))) _
    d_comp_d := LinearMap.ext fun y ↦ Subtype.ext (funext fun j ↦ by
      let yT : (TwistCol.module Tp).M := ⟨y.1, fun l ↦ by
        change freeExtMulLin BS F (freeExtOfS BS F (T.f l)) (y.1 l) = y.1 l
        rw [freeExtMulLin_ofS]; exact y.2.2 l⟩
      have hdd : lenProj BS F r (TwistCol.ent Tp ((TwistCol.module Tp).d ((TwistCol.module Tp).d yT)) j) = 0 := by
        rw [show (TwistCol.module Tp).d ((TwistCol.module Tp).d yT) = 0 from LinearMap.congr_fun (TwistCol.module Tp).d_comp_d yT]
        exact map_zero _
      have hd_eq : ∀ z : (TwistCol.module Tp).M, (∀ l, ∀ w ∈ (TwistCol.ent Tp z l).support, extIdxLen w ≤ r) →
          lenProj BS F r (TwistCol.ent Tp ((TwistCol.module Tp).d z) j) =
            ∑ i, freeExtMulLeftS BS F (T.δ j i) (lenProj BS F r (TwistCol.ent Tp z i)) +
              TwistCol.sgn T j • lenProj BS F r (freeExtD BS F (lenProj BS F r (TwistCol.ent Tp z j))) := by
        intro z hz
        rw [TwistCol.ent_d Tp z j]
        have htp : ∀ i, Tp.δ j i * TwistCol.ent Tp z i = freeExtMulLeftS BS F (T.δ j i) (TwistCol.ent Tp z i) :=
          fun i ↦ freeExtMulLin_ofS _ _
        simp_rw [htp]
        change lenProj BS F r (∑ i, freeExtMulLeftS BS F (T.δ j i) (TwistCol.ent Tp z i) +
            TwistCol.sgn T j • freeExtD BS F (TwistCol.ent Tp z j)) = _
        rw [map_add, map_sum, map_zsmul]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ lenProj_mulLeftS BS F r _ _
        · congr 1
          let zj : ExtCarrier BS F := TwistCol.ent Tp z j
          have hrem : lenProj BS F r (freeExtD BS F (zj - lenProj BS F r zj)) = 0 :=
            wtProj_eq_zero fun w hw ↦ Nat.ne_of_lt
              (support_freeExtD_len_lt BS F (support_sub_wtProj_lt (hz j)) w hw)
          rw [map_sub, map_sub, sub_eq_zero] at hrem; exact hrem
      have hdy_le : ∀ l, ∀ w ∈ (TwistCol.ent Tp ((TwistCol.module Tp).d yT) l).support, extIdxLen w ≤ r := fun l ↦ by
        rw [TwistCol.ent_d Tp yT l]
        have htp : ∀ i, Tp.δ l i * TwistCol.ent Tp yT i = freeExtMulLeftS BS F (T.δ l i) (y.1 i) :=
          fun i ↦ freeExtMulLin_ofS _ _
        simp_rw [htp]
        exact support_weight_of_add (wt := fun _ ↦ 0) (P := (· ≤ r))
          (support_weight_of_sum (wt := fun _ ↦ 0) (P := (· ≤ r)) _ _ fun i _ ↦
            support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) (P := (· ≤ r)) (T.δ l i) (fun w hw ↦ (y.2.1 i w hw).le))
          (support_weight_of_zsmul (wt := fun _ ↦ 0) (P := (· ≤ r)) _
            (support_freeExtD_len_le BS F (fun w hw ↦ (y.2.1 l w hw).le)))
      have hdy_proj : ∀ l, lenProj BS F r (TwistCol.ent Tp ((TwistCol.module Tp).d yT) l) = dFun y l := fun l ↦ by
        rw [TwistCol.ent_d Tp yT l]
        have htp : ∀ i, Tp.δ l i * TwistCol.ent Tp yT i = freeExtMulLeftS BS F (T.δ l i) (y.1 i) :=
          fun i ↦ freeExtMulLin_ofS _ _
        simp_rw [htp]
        change lenProj BS F r (∑ i, freeExtMulLeftS BS F (T.δ l i) (y.1 i) +
            TwistCol.sgn T l • freeExtD BS F (y.1 l)) = _
        rw [map_add, map_sum, map_zsmul]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [lenProj_mulLeftS, wtProj_eq_self (y.2.1 i)]
      rw [hd_eq ((TwistCol.module Tp).d yT) hdy_le] at hdd
      simp only [hdy_proj] at hdd
      exact hdd)
    leibniz := fun m p y s hy hs ↦ Subtype.ext (funext fun j ↦ by
      change ∑ i, freeExtMulLeftS BS F (T.δ j i) (freeExtMulLin BS F (y.1 i) (freeExtOfS BS F s)) +
          TwistCol.sgn T j • lenProj BS F r (freeExtD BS F (freeExtMulLin BS F (y.1 j) (freeExtOfS BS F s))) =
        freeExtMulLin BS F (dFun y j) (freeExtOfS BS F s) +
          (m.negOnePow : ℤ) • freeExtMulLin BS F (y.1 j) (freeExtOfS BS F (S.d s))
      dsimp only [dFun]
      have hl := freeExtD_leibniz BS F (m - T.deg j) p (y.1 j) (freeExtOfS BS F s) (hy j) (freeExtOfS_mem hs)
      change freeExtD BS F (freeExtMulLin BS F (y.1 j) (freeExtOfS BS F s)) =
        freeExtMulLin BS F (freeExtD BS F (y.1 j)) (freeExtOfS BS F s) +
          ((m - T.deg j).negOnePow : ℤ) • freeExtMulLin BS F (y.1 j) (freeExtD BS F (freeExtOfS BS F s)) at hl
      rw [hl, freeExtD_ofS, map_add, map_zsmul, lenProj, wtProj_mul_ofS, wtProj_mul_ofS,
        wtProj_eq_self (y.2.1 j), map_add, LinearMap.add_apply, map_sum, LinearMap.coe_sum, Finset.sum_apply,
        map_zsmul, LinearMap.smul_apply, smul_add, smul_smul]
      have hsum_eq : ∑ i, freeExtMulLeftS BS F (T.δ j i) (freeExtMulLin BS F (y.1 i) (freeExtOfS BS F s)) =
          ∑ i, freeExtMulLin BS F (freeExtMulLeftS BS F (T.δ j i) (y.1 i)) (freeExtOfS BS F s) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← freeExtMulLin_ofS, ← freeExtMulLin_ofS, freeExtMulLin_assoc]
      rw [hsum_eq,
        show TwistCol.sgn T j * ((m - T.deg j).negOnePow : ℤ) = (m.negOnePow : ℤ) from by
          change ((T.deg j).negOnePow : ℤ) * ((m - T.deg j).negOnePow : ℤ) = (m.negOnePow : ℤ)
          rw [← fte_negOnePow_add, add_sub_cancel], add_assoc]) }

/-- Strict word-length `≤ r` filtered column submodule `extColFilt BS F T r` as a right DG `S`-module. -/
private def extColFilt {α : Type} [Fintype α] [DecidableEq α] (T : TwistCol.Data S α) (r : ℕ) :
    DifferentialGradedModule.{0, 0, 0} S :=
  letI decomp : DirectSum.Decomposition (extColGr BS F T (fun w ↦ extIdxLen w ≤ r)) :=
    (extColGr_isInternal BS F T (fun w ↦ extIdxLen w ≤ r) fun a _ hx ↦
      support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) (P := (· ≤ r)) a hx).chooseDecomposition
  let rmod : Module S.Aᵐᵒᵖ (extColSub BS F T (fun w ↦ extIdxLen w ≤ r)) :=
    { smul := fun s y ↦ ⟨fun j ↦ freeExtMulLin BS F (y.1 j) (freeExtOfS BS F s.unop),
        ⟨fun j ↦ support_freeExtMulLin_ofS_right (wt := fun _ ↦ 0) (P := (· ≤ r)) (y.2.1 j) s.unop,
         fun j ↦ by rw [← freeExtMulLin_ofS, ← freeExtMulLin_assoc, freeExtMulLin_ofS, y.2.2 j]⟩⟩
      one_smul := fun y ↦ Subtype.ext (funext fun j ↦ freeExtMulLin_one_right (y.1 j))
      mul_smul := fun a b y ↦ Subtype.ext (funext fun j ↦ by
        change freeExtMulLin BS F (y.1 j) (freeExtOfS BS F (b.unop * a.unop)) =
          freeExtMulLin BS F (freeExtMulLin BS F (y.1 j) (freeExtOfS BS F b.unop)) (freeExtOfS BS F a.unop)
        rw [freeExtMulLin_assoc, freeExtMulLin_ofS, freeExtMulLeftS_ofS])
      smul_zero := fun _ ↦ Subtype.ext (funext fun _ ↦ by change freeExtMulLin BS F 0 _ = 0; simp)
      smul_add := fun a x y ↦ Subtype.ext (funext fun j ↦ by
        change freeExtMulLin BS F (x.1 j + y.1 j) (freeExtOfS BS F a.unop) =
          freeExtMulLin BS F (x.1 j) (freeExtOfS BS F a.unop) + freeExtMulLin BS F (y.1 j) (freeExtOfS BS F a.unop)
        rw [map_add, LinearMap.add_apply])
      add_smul := fun a b y ↦ Subtype.ext (funext fun j ↦ by
        change freeExtMulLin BS F (y.1 j) (freeExtOfS BS F (a.unop + b.unop)) =
          freeExtMulLin BS F (y.1 j) (freeExtOfS BS F a.unop) + freeExtMulLin BS F (y.1 j) (freeExtOfS BS F b.unop)
        rw [map_add, map_add])
      zero_smul := fun y ↦ Subtype.ext (funext fun j ↦ by
        change freeExtMulLin BS F (y.1 j) (freeExtOfS BS F (0 : S.A)) = 0; simp) }
  letI : Module S.Aᵐᵒᵖ (extColSub BS F T (fun w ↦ extIdxLen w ≤ r)) := rmod
  haveI : IsScalarTower R S.Aᵐᵒᵖ (extColSub BS F T (fun w ↦ extIdxLen w ≤ r)) := ⟨fun c a y ↦
    Subtype.ext (funext fun j ↦ by
      change freeExtMulLin BS F (y.1 j) (freeExtOfS BS F (c • a.unop)) =
        c • freeExtMulLin BS F (y.1 j) (freeExtOfS BS F a.unop)
      rw [map_smul, map_smul])⟩
  let Tp := TwistCol.push (freeExtIncl BS F) T
  let toTp (y : extColSub BS F T (fun w ↦ extIdxLen w ≤ r)) : (TwistCol.module Tp).M :=
    ⟨y.1, fun l ↦ by
      change freeExtMulLin BS F (freeExtOfS BS F (T.f l)) (y.1 l) = y.1 l
      rw [freeExtMulLin_ofS]; exact y.2.2 l⟩
  { M := extColSub BS F T (fun w ↦ extIdxLen w ≤ r)
    rmodule := rmod
    grading := extColGr BS F T (fun w ↦ extIdxLen w ≤ r)
    decomposition := decomp
    smul_mem := fun m p y s (hy : y ∈ extColGr BS F T (fun w ↦ extIdxLen w ≤ r) m) hs j ↦
      dga_mem_congr (B := freeExtDGA BS F) (by omega) (freeExtMulLin_mem (hy j) (freeExtOfS_mem hs))
    d :=
      { toFun := fun y ↦ ⟨fun j ↦ TwistCol.ent Tp ((TwistCol.module Tp).d (toTp y)) j,
          ⟨fun j ↦ by
            have hd := TwistCol.ent_d Tp (toTp y) j
            have htp : ∀ i, Tp.δ j i * TwistCol.ent Tp (toTp y) i = freeExtMulLeftS BS F (T.δ j i) (y.1 i) :=
              fun i ↦ freeExtMulLin_ofS _ _
            simp_rw [htp] at hd
            change ∀ w ∈ (show ExtCarrier BS F from TwistCol.ent Tp ((TwistCol.module Tp).d (toTp y)) j).support, _
            rw [hd]
            exact support_weight_of_add (wt := fun _ ↦ 0) (P := (· ≤ r))
              (support_weight_of_sum (wt := fun _ ↦ 0) (P := (· ≤ r)) _ _ fun i _ ↦
                support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) (P := (· ≤ r)) (T.δ j i) (y.2.1 i))
              (support_weight_of_zsmul (wt := fun _ ↦ 0) (P := (· ≤ r)) _ (support_freeExtD_len_le BS F (y.2.1 j))),
           fun j ↦ by
            exact (freeExtMulLin_ofS _ _).symm.trans (TwistCol.f_ent Tp ((TwistCol.module Tp).d (toTp y)) j)⟩⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext (funext fun j ↦ by
          change TwistCol.ent Tp ((TwistCol.module Tp).d (toTp y₁ + toTp y₂)) j =
            TwistCol.ent Tp ((TwistCol.module Tp).d (toTp y₁)) j + TwistCol.ent Tp ((TwistCol.module Tp).d (toTp y₂)) j
          rw [map_add, TwistCol.ent_add, Pi.add_apply])
        map_smul' := fun c _ ↦ Subtype.ext (funext fun j ↦ by
          change TwistCol.ent Tp ((TwistCol.module Tp).d (c • toTp _)) j = _
          rw [map_smul]; rfl) }
    d_mem := fun m y hy j ↦ (TwistCol.module Tp).d_mem m (toTp y) hy j
    d_comp_d := LinearMap.ext fun y ↦ Subtype.ext (funext fun j ↦ by
      have := LinearMap.congr_fun (TwistCol.module Tp).d_comp_d (toTp y)
      exact congrArg (fun z ↦ TwistCol.ent Tp z j) this)
    leibniz := fun m p y s hy hs ↦ Subtype.ext (funext fun j ↦ by
      have := (TwistCol.module Tp).leibniz m p (toTp y) (freeExtOfS BS F s) hy (freeExtOfS_mem hs)
      rw [show (freeExtDGA BS F).d (freeExtOfS BS F s) = freeExtOfS BS F (S.d s) from freeExtD_ofS BS F s] at this
      exact congrArg (fun z ↦ TwistCol.ent Tp z j) this) }

/-- Strict right DG `S`-module isomorphism `TwistCol.module T ≅ extColMod BS F T 0`. -/
private def extColZeroIso {α : Type} [Fintype α] [DecidableEq α] (T : TwistCol.Data S α) :
    TwistCol.module T ≅ extColMod BS F T 0 := by
  let e0 := extGrZeroIso BS F
  let hom : TwistCol.module T ⟶ extColMod BS F T 0 :=
    { toFun :=
        { toFun := fun y ↦ ⟨fun j ↦ freeExtOfS BS F (TwistCol.ent T y j),
            ⟨fun j ↦ support_freeExtOfS_weight _ _,
             fun j ↦ by rw [freeExtMulLeftS_ofS, TwistCol.f_ent]⟩⟩
          map_add' := fun y₁ y₂ ↦ Subtype.ext (funext fun j ↦ by
            change freeExtOfS BS F (TwistCol.ent T (y₁ + y₂) j) =
              freeExtOfS BS F (TwistCol.ent T y₁ j) + freeExtOfS BS F (TwistCol.ent T y₂ j)
            rw [TwistCol.ent_add, Pi.add_apply, map_add])
          map_smul' := fun c y₁ ↦ Subtype.ext (funext fun j ↦ by
            change freeExtOfS BS F (TwistCol.ent T (c • y₁) j) = c • freeExtOfS BS F (TwistCol.ent T y₁ j)
            rw [show TwistCol.ent T (c • y₁) j = c • TwistCol.ent T y₁ j from rfl, map_smul]) }
      map_smul := fun y s ↦ Subtype.ext (funext fun j ↦ by
        change freeExtOfS BS F (TwistCol.ent T y j * s) = freeExtMulLin BS F (freeExtOfS BS F (TwistCol.ent T y j)) (freeExtOfS BS F s)
        rw [freeExtMulLin_ofS, freeExtMulLeftS_ofS])
      map_grading := fun m y hy j ↦ freeExtOfS_mem (hy j)
      map_d := LinearMap.ext fun y ↦ Subtype.ext (funext fun j ↦ by
        change freeExtOfS BS F (TwistCol.ent T ((TwistCol.module T).d y) j) =
          ∑ i, freeExtMulLeftS BS F (T.δ j i) (freeExtOfS BS F (TwistCol.ent T y i)) +
            TwistCol.sgn T j • lenProj BS F 0 (freeExtD BS F (freeExtOfS BS F (TwistCol.ent T y j)))
        rw [TwistCol.ent_d T y j, map_add, map_sum, map_zsmul, freeExtD_ofS,
          wtProj_eq_self (support_freeExtOfS_weight _ _)]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ (freeExtMulLeftS_ofS _ _).symm) }
  have he0_hom : ∀ a : S.A, (e0.hom.toFun a).1 = freeExtOfS BS F a := fun _ ↦ rfl
  have he0_inv_hom : ∀ z : (extGrMod BS F 0).M, (e0.hom.toFun (e0.inv.toFun z)).1 = z.1 := fun z ↦
    congrArg Subtype.val (LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun e0.inv_hom_id) z)
  have he0_hom_inv : ∀ a : S.A, e0.inv.toFun (e0.hom.toFun a) = a := fun a ↦
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun e0.hom_inv_id) a
  have hofS_inj : Function.Injective (freeExtOfS BS F) := fun u v huv ↦ by
    have h1 : e0.hom.toFun u = e0.hom.toFun v := Subtype.ext huv
    have h2 := congrArg e0.inv.toFun h1
    rwa [he0_hom_inv, he0_hom_inv] at h2
  let invL : (extColMod BS F T 0).M →ₗ[R] (TwistCol.module T).M :=
    { toFun := fun y ↦ ⟨fun j ↦ e0.inv.toFun ⟨y.1 j, mem_wtSub_iff.mpr (y.2.1 j)⟩, fun j ↦ by
        apply hofS_inj
        change freeExtOfS BS F (T.f j * e0.inv.toFun ⟨y.1 j, mem_wtSub_iff.mpr (y.2.1 j)⟩) =
          freeExtOfS BS F (e0.inv.toFun ⟨y.1 j, mem_wtSub_iff.mpr (y.2.1 j)⟩)
        rw [← freeExtMulLeftS_ofS, ← he0_hom, he0_inv_hom, y.2.2 j]⟩
      map_add' := fun y₁ y₂ ↦ TwistCol.ent_ext T (funext fun j ↦ by
        have h : (⟨(y₁ + y₂).1 j, mem_wtSub_iff.mpr ((y₁ + y₂).2.1 j)⟩ : (extGrMod BS F 0).M) =
            ⟨y₁.1 j, mem_wtSub_iff.mpr (y₁.2.1 j)⟩ + ⟨y₂.1 j, mem_wtSub_iff.mpr (y₂.2.1 j)⟩ := rfl
        change e0.inv.toFun _ = e0.inv.toFun _ + e0.inv.toFun _
        rw [h, map_add])
      map_smul' := fun c y₁ ↦ TwistCol.ent_ext T (funext fun j ↦ by
        have h : (⟨(c • y₁).1 j, mem_wtSub_iff.mpr ((c • y₁).2.1 j)⟩ : (extGrMod BS F 0).M) =
            c • ⟨y₁.1 j, mem_wtSub_iff.mpr (y₁.2.1 j)⟩ := rfl
        change e0.inv.toFun _ = c • e0.inv.toFun _
        rw [h, map_smul]) }
  exact dgIsoOfInv hom invL
    (fun y ↦ TwistCol.ent_ext T (funext fun j ↦
      LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun e0.hom_inv_id) (TwistCol.ent T y j)))
    (fun y ↦ Subtype.ext (funext fun j ↦ congrArg Subtype.val
      (LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun e0.inv_hom_id)
        ⟨y.1 j, mem_wtSub_iff.mpr (y.2.1 j)⟩)))
    (fun m y hy j ↦ e0.inv.map_grading _ _ (hy j))

/-- Strict right DG `S`-module isomorphism `TwistCol.module T ⊗_S extGrBim BS F r ≅ extColMod BS F T r`. -/
private def extColTensorIso {α : Type} [Fintype α] [DecidableEq α] (T : TwistCol.Data S α) (r : ℕ) :
    tensorObj (extGrBim BS F r) (TwistCol.module T) ≅ extColMod BS F T r := by
  let bil : BalancedBilinearMap (TwistCol.module T) (extGrBim BS F r) (extColMod BS F T r) :=
    { toLinearMap :=
        { toFun := fun x ↦
            { toFun := fun y ↦ ⟨fun j ↦ freeExtMulLeftS BS F (TwistCol.ent T x j) y.1,
                ⟨fun j ↦ support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) (P := (· = r)) _ (mem_wtSub_iff.mp y.2),
                 fun j ↦ by rw [freeExtMulLeftS_assoc, TwistCol.f_ent]⟩⟩
              map_add' := fun y₁ y₂ ↦ Subtype.ext (funext fun j ↦ by
                change freeExtMulLeftS BS F (TwistCol.ent T x j) (y₁.1 + y₂.1) =
                  freeExtMulLeftS BS F (TwistCol.ent T x j) y₁.1 + freeExtMulLeftS BS F (TwistCol.ent T x j) y₂.1
                rw [map_add])
              map_smul' := fun c y₁ ↦ Subtype.ext (funext fun j ↦ by
                change freeExtMulLeftS BS F (TwistCol.ent T x j) (c • y₁.1) =
                  c • freeExtMulLeftS BS F (TwistCol.ent T x j) y₁.1
                rw [map_smul]) }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Subtype.ext (funext fun j ↦ by
            change freeExtMulLeftS BS F (TwistCol.ent T x₁ j + TwistCol.ent T x₂ j) y.1 =
              freeExtMulLeftS BS F (TwistCol.ent T x₁ j) y.1 + freeExtMulLeftS BS F (TwistCol.ent T x₂ j) y.1
            rw [map_add, LinearMap.add_apply])
          map_smul' := fun c x₁ ↦ LinearMap.ext fun y ↦ Subtype.ext (funext fun j ↦ by
            change freeExtMulLeftS BS F (c • TwistCol.ent T x₁ j) y.1 =
              c • freeExtMulLeftS BS F (TwistCol.ent T x₁ j) y.1
            rw [map_smul, LinearMap.smul_apply]) }
      map_grading := fun p q x y j ↦ by
        change freeExtMulLeftS BS F (TwistCol.ent T x.1 j) y.1.1 ∈ freeExtGrading BS F (p + q - T.deg j)
        rw [← freeExtMulLin_ofS]
        exact dga_mem_congr (B := freeExtDGA BS F) (by omega) (freeExtMulLin_mem (freeExtOfS_mem (x.2 j)) y.2)
      map_d := fun p x y ↦ Subtype.ext (funext fun j ↦ by
        change ∑ i, freeExtMulLeftS BS F (T.δ j i) (freeExtMulLeftS BS F (TwistCol.ent T x.1 i) y.1) +
            TwistCol.sgn T j • lenProj BS F r (freeExtD BS F (freeExtMulLeftS BS F (TwistCol.ent T x.1 j) y.1)) =
          freeExtMulLeftS BS F (TwistCol.ent T ((TwistCol.module T).d x.1) j) y.1 +
            (p.negOnePow : ℤ) • freeExtMulLeftS BS F (TwistCol.ent T x.1 j) (lenProj BS F r (freeExtD BS F y.1))
        have hl : lenProj BS F r (freeExtD BS F (freeExtMulLeftS BS F (TwistCol.ent T x.1 j) y.1)) =
            freeExtMulLeftS BS F (S.d (TwistCol.ent T x.1 j)) y.1 +
              ((p - T.deg j).negOnePow : ℤ) • freeExtMulLeftS BS F (TwistCol.ent T x.1 j) (lenProj BS F r (freeExtD BS F y.1)) := by
          rw [← freeExtMulLin_ofS]
          have h := DGA.leibniz_left (freeExtDGA BS F) (freeExtOfS_mem (x.2 j)) y.1
          change freeExtD BS F (freeExtMulLin BS F (freeExtOfS BS F (TwistCol.ent T x.1 j)) y.1) =
            freeExtMulLin BS F (freeExtD BS F (freeExtOfS BS F (TwistCol.ent T x.1 j))) y.1 +
              ((p - T.deg j).negOnePow : ℤ) • freeExtMulLin BS F (freeExtOfS BS F (TwistCol.ent T x.1 j)) (freeExtD BS F y.1) at h
          rw [h, freeExtD_ofS, map_add, map_zsmul, freeExtMulLin_ofS, freeExtMulLin_ofS,
            lenProj_mulLeftS, lenProj_mulLeftS, show lenProj BS F r y.1 = y.1 from y.2]
        rw [hl, TwistCol.ent_d T x.1 j, map_add, map_sum, map_zsmul, LinearMap.add_apply,
          LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_add, smul_smul,
          show TwistCol.sgn T j * ((p - T.deg j).negOnePow : ℤ) = (p.negOnePow : ℤ) from by
            change ((T.deg j).negOnePow : ℤ) * ((p - T.deg j).negOnePow : ℤ) = _
            rw [← fte_negOnePow_add, add_sub_cancel], ← add_assoc]
        congr 1; congr 1; exact Finset.sum_congr rfl fun i _ ↦ freeExtMulLeftS_assoc _ _ _)
      balance := fun _ _ _ x y a ↦ Subtype.ext (funext fun j ↦ by
        change freeExtMulLeftS BS F (TwistCol.ent T x.1 j * a.1) y.1.1 =
          freeExtMulLeftS BS F (TwistCol.ent T x.1 j) (freeExtMulLeftS BS F a.1 y.1.1)
        exact (freeExtMulLeftS_assoc _ _ _).symm)
      map_right := fun x y b ↦ Subtype.ext (funext fun j ↦ by
        change freeExtMulLeftS BS F (TwistCol.ent T x j) (freeExtMulLin BS F y.1 (freeExtOfS BS F b)) =
          freeExtMulLin BS F (freeExtMulLeftS BS F (TwistCol.ent T x j) y.1) (freeExtOfS BS F b)
        rw [← freeExtMulLin_ofS, ← freeExtMulLin_ofS, freeExtMulLin_assoc]) }
  let hom := descBalanced bil
  let invL : (extColMod BS F T r).M →ₗ[R] (tensorObj (extGrBim BS F r) (TwistCol.module T)).M :=
    { toFun := fun z ↦ ∑ i, pureT (J := extGrBim BS F r) (TwistCol.module T) (TwistCol.gen T i)
        ⟨z.1 i, mem_wtSub_iff.mpr (z.2.1 i)⟩
      map_add' := fun z₁ z₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          have h : (⟨(z₁ + z₂).1 i, mem_wtSub_iff.mpr ((z₁ + z₂).2.1 i)⟩ : (extGrMod BS F r).M) =
              ⟨z₁.1 i, mem_wtSub_iff.mpr (z₁.2.1 i)⟩ + ⟨z₂.1 i, mem_wtSub_iff.mpr (z₂.2.1 i)⟩ := rfl
          rw [h, map_add]
      map_smul' := fun c z₁ ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          have h : (⟨(c • z₁).1 i, mem_wtSub_iff.mpr ((c • z₁).2.1 i)⟩ : (extGrMod BS F r).M) =
              c • ⟨z₁.1 i, mem_wtSub_iff.mpr (z₁.2.1 i)⟩ := rfl
          rw [h, map_smul] }
  refine dgIsoOfInv hom invL ?_ ?_ ?_
  · intro t
    refine LinearMap.congr_fun (tensorObj_linearMap_ext (extGrBim BS F r) (TwistCol.module T)
      (invL.comp hom.toFun) LinearMap.id fun x y ↦ ?_) t
    change ∑ i, pureT (J := extGrBim BS F r) (TwistCol.module T) (TwistCol.gen T i)
        ⟨(hom.toFun (pureT (J := extGrBim BS F r) (TwistCol.module T) x y)).1 i, _⟩ =
      pureT (J := extGrBim BS F r) (TwistCol.module T) x y
    have hhom : ∀ j, (hom.toFun (pureT (J := extGrBim BS F r) (TwistCol.module T) x y)).1 j =
        freeExtMulLeftS BS F (TwistCol.ent T x j) y.1 := fun j ↦ by
      dsimp only [hom]; rw [descBalanced_pure]; rfl
    simp_rw [hhom]
    conv_rhs => rw [← (TwistCol.basis T).expand x, map_sum, LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [pureT_balance_any (extGrBim BS F r) (TwistCol.module T)]
      congr 1; apply Subtype.ext
      exact (congrArg Subtype.val (lact_extGrBim_any BS F r (TwistCol.ent T x i) y)).symm
  · intro z
    refine Subtype.ext (funext fun j ↦ ?_)
    change (hom.toFun (∑ i, pureT (J := extGrBim BS F r) (TwistCol.module T) (TwistCol.gen T i) _)).1 j = z.1 j
    rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · rw [descBalanced_pure]; change freeExtMulLeftS BS F (TwistCol.ent T (TwistCol.gen T j) j) (z.1 j) = z.1 j
      rw [TwistCol.ent_gen, Pi.single_eq_same, z.2.2 j]
    · intro i _ hij; rw [descBalanced_pure]
      change freeExtMulLeftS BS F (TwistCol.ent T (TwistCol.gen T i) j) (z.1 i) = 0
      rw [TwistCol.ent_gen, Pi.single_eq_of_ne hij.symm, map_zero, LinearMap.zero_apply]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro m z hz
    refine Submodule.sum_mem _ fun i _ ↦
      (tensorObj (extGrBim BS F r) (TwistCol.module T)).mem_grading_congr (by omega)
        ((tensorPure (extGrBim BS F r) (TwistCol.module T)).map_grading (T.deg i) (m - T.deg i)
          ⟨TwistCol.gen T i, (TwistCol.basis T).gen_mem i⟩ ⟨⟨z.1 i, _⟩, hz i⟩)

end GenericFreeExt

/-! ## Section 2c: `IsLen1Lift`, `crossingSuccGr1Map`, `IsWordLen1QI`, and core transfer theorems -/

section CrossingWordLength

variable {R : Type} [CommRing R]

private lemma crossingFreeExtData_hwt (j i : CrossingKIdx)
    (h : (crossingFreeExtData R).K.δ j i ≠ 0) :
    crossingKRank j < crossingKRank i :=
  p1ConeData_delta_rank R j i fun h0 ↦ h (by
    change (p1SliceEnv R).toLinearMap ((p1ConeData R).δ j i) = 0
    rw [h0, map_zero])

private lemma crossingFreeExtDataU_hwt (j i : CrossingKIdx)
    (h : (crossingFreeExtDataU R).K.δ j i ≠ 0) :
    crossingKRank j < crossingKRank i :=
  crossingFreeExtData_hwt j i fun h0 ↦ h (by
    change (envMap (psShuffleUHom R)).toAlgebraHom ((crossingFreeExtData R).K.δ j i) = 0
    rw [h0, map_zero])

private lemma crossingFreeExtDataV_hwt (j i : CrossingKIdx)
    (h : (crossingFreeExtDataV R).K.δ j i ≠ 0) :
    crossingKRank j < crossingKRank i :=
  crossingFreeExtData_hwt j i fun h0 ↦ h (by
    change (envMap (psShuffleVHom R)).toAlgebraHom ((crossingFreeExtData R).K.δ j i) = 0
    rw [h0, map_zero])

/-- A generator lift `L : CrossingKLift R` is length-`≤ 1` if every matrix entry of every `L.κ i`
is supported on `ExtWord`s of length `≤ 1`. -/
def IsLen1Lift (L : CrossingKLift R) : Prop :=
  ∀ (i : CrossingKIdx) (j l : SuccIdx × SuccIdx)
    (w : ExtIdx (psShuffleUBasis R) (crossingFreeExtDataU R)),
    w ∈ (TwistEnd.val (crossingSuccDataU R) (L.κ i) j l).support → extIdxLen w ≤ 1

lemma crossingSuccHomOf_len_le (L : CrossingKLift R) (hL1 : IsLen1Lift L)
    {r : ℕ} {x : (crossingShuffleV R).A} (hx : ∀ w ∈ x.support, extIdxLen w ≤ r)
    (j l : SuccIdx × SuccIdx) :
    ∀ w ∈ (TwistEnd.val (crossingSuccDataU R) ((crossingSuccHomOf L).toAlgebraHom x) j l).support,
      extIdxLen w ≤ r := by
  have hmul : ∀ {r₁ r₂ : ℕ} {M₁ M₂ : (TwistEnd.dga (crossingSuccDataU R)).A},
      (∀ a b w, w ∈ (TwistEnd.val (crossingSuccDataU R) M₁ a b).support → extIdxLen w ≤ r₁) →
      (∀ a b w, w ∈ (TwistEnd.val (crossingSuccDataU R) M₂ a b).support → extIdxLen w ≤ r₂) →
      ∀ a b w, w ∈ (TwistEnd.val (crossingSuccDataU R) (M₁ * M₂) a b).support → extIdxLen w ≤ r₁ + r₂ := by
    intro r₁ r₂ M₁ M₂ h₁ h₂ a b
    have hval : (TwistEnd.val (crossingSuccDataU R) (M₁ * M₂) a b :
        ExtCarrier (psShuffleUBasis R) (crossingFreeExtDataU R)) =
        ∑ c, freeExtMulLin (psShuffleUBasis R) (crossingFreeExtDataU R)
          (TwistEnd.val (crossingSuccDataU R) M₁ a c) (TwistEnd.val (crossingSuccDataU R) M₂ c b) := rfl
    intro w hw
    rw [hval] at hw
    exact support_weight_of_sum (wt := fun _ ↦ 0) (P := (· ≤ r₁ + r₂)) Finset.univ _
      (fun c _ ↦ support_freeExtMulLin_weight_le (psShuffleUBasis R) (crossingFreeExtDataU R)
        (wt := fun _ ↦ 0) (h₁ a c) (h₂ c b)) w hw
  have hbase : ∀ (s : (psShuffleV R).A) (a b : SuccIdx × SuccIdx),
      ∀ w ∈ (TwistEnd.val (crossingSuccDataU R)
        ((crossingSuccHomOf L).toAlgebraHom (freeExtOfS (psShuffleVBasis R) (crossingFreeExtDataV R) s)) a b).support,
        extIdxLen w ≤ 0 := by
    intro s a b
    have hcomp := congrArg (fun g : (psShuffleV R).Hom (TwistEnd.dga (crossingSuccDataU R)) ↦ g.toAlgebraHom s)
      (crossingSuccHomOf_comp_inclC L)
    rw [show (crossingSuccHomOf L).toAlgebraHom (freeExtOfS (psShuffleVBasis R) (crossingFreeExtDataV R) s) =
        (crossingSuccBaseHom R).toAlgebraHom s from hcomp, crossingSuccBaseHom_val]
    intro w hw; exact (support_freeExtOfS_weight (fun _ ↦ 0) _ w hw).le
  have hword : ∀ {u v : Fin 64} (w : ExtWord (psShuffleVBasis R) (crossingFreeExtDataV R) u v)
      (a b : SuccIdx × SuccIdx),
      ∀ z ∈ (TwistEnd.val (crossingSuccDataU R)
        ((crossingSuccHomOf L).toAlgebraHom (freeExtOfWord (psShuffleVBasis R) (crossingFreeExtDataV R) ⟨u, v, w⟩)) a b).support,
        extIdxLen z ≤ w.weight (fun _ ↦ 0) := by
    intro u v w
    induction w with
    | base c =>
      rw [← freeExtOfS_basis c]; exact hbase ((psShuffleVBasis R).basis c)
    | cons c i hc rest ih =>
      let a₁ : (crossingShuffleV R).A := freeExtOfS (psShuffleVBasis R) (crossingFreeExtDataV R) ((psShuffleVBasis R).basis c)
      let a₂ : (crossingShuffleV R).A := crossingGenV R i
      let a₃ : (crossingShuffleV R).A := freeExtOfWord (psShuffleVBasis R) (crossingFreeExtDataV R) ⟨_, _, rest⟩
      have hw : (freeExtOfWord (psShuffleVBasis R) (crossingFreeExtDataV R) ⟨_, _, .cons c i hc rest⟩ : (crossingShuffleV R).A) =
          a₁ * a₂ * a₃ :=
        (freeExtOfWord_cons_eq c i hc rest).trans
          (freeExtConsS_eq_mul (psShuffleVBasis R) (crossingFreeExtDataV R) i _ _)
      intro a b
      rw [hw, map_mul, map_mul, crossingSuccHomOf_gen]
      have h1 : ∀ u' v' w, w ∈ (TwistEnd.val (crossingSuccDataU R) ((crossingSuccHomOf L).toAlgebraHom a₁ *
          (crossingSuccHomOf L).toAlgebraHom a₂) u' v').support → extIdxLen w ≤ 0 + 1 :=
        hmul (hbase ((psShuffleVBasis R).basis c)) (by simpa [a₂, crossingSuccHomOf_gen] using hL1 i)
      exact fun z hz ↦ by
        have := hmul h1 ih a b z (by simpa [a₁, a₂, a₃, crossingSuccHomOf_gen] using hz)
        change z.weight (fun _ ↦ 0) ≤ 0 + 1 + rest.weight (fun _ ↦ 0)
        dsimp only [extIdxLen] at this; omega
  classical
  let x' : ExtCarrier (psShuffleVBasis R) (crossingFreeExtDataV R) := x
  intro w hw
  have hx_sum : (crossingSuccHomOf L).toAlgebraHom x' =
      ∑ u ∈ x'.support, (crossingSuccHomOf L).toAlgebraHom (Finsupp.single u (x' u)) := by
    conv_lhs => rw [← Finsupp.sum_single x']
    exact map_sum _ _ _
  have hval_sum : TwistEnd.val (crossingSuccDataU R) ((crossingSuccHomOf L).toAlgebraHom x') j l =
      ∑ u ∈ x'.support, TwistEnd.val (crossingSuccDataU R)
        ((crossingSuccHomOf L).toAlgebraHom (Finsupp.single u (x' u))) j l := by
    rw [hx_sum]
    induction x'.support using Finset.induction_on with
    | empty => rfl
    | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ihs
  rw [hval_sum] at hw
  refine support_weight_of_sum (wt := fun _ ↦ 0) (P := (· ≤ r)) x'.support _ (fun u hu ↦ ?_) w hw
  rw [show Finsupp.single u (x' u) = x' u • freeExtOfWord (psShuffleVBasis R) (crossingFreeExtDataV R) u by simp [freeExtOfWord],
    map_smul, TwistEnd.val_smul]
  exact support_weight_of_smul (wt := fun _ ↦ 0) (P := (· ≤ r)) _ fun z hz ↦
    (hword u.2.2 j l z hz).trans (hx u hu)


end CrossingWordLength

/-! ## Section 2c': Parametric graded transfer for free twisted extensions into `TwistEnd` -/

section GenericFreeExtTwist

private lemma extColMod_sum_apply_aux {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β ι : Type}
    [Fintype ι] [DecidableEq ι] (BS : GradedVertexBasis S n β) (F : FreeExtData S BS.idem ι)
    {α γ : Type} [Fintype α] [DecidableEq α] (T : TwistCol.Data S α) (r : ℕ)
    (s : Finset γ) (g : γ → (extColMod BS F T r).M) (j : α) :
    (∑ l ∈ s, g l).1 j = ∑ l ∈ s, (g l).1 j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih

private lemma lact_twistEnd_eq_mulVec {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data B α) (ρ : A.Hom (TwistEnd.dga T))
    (s : A.A) (y : (TwistCol.module T).M) :
    lact (TwistEnd.bimodule T ρ) s y = TwistEnd.mulVec T (ρ.toAlgebraHom s) y := by
  induction s using DirectSum.Decomposition.inductionOn A.grading with
  | zero =>
    simp only [lact, map_zero, LinearMap.zero_apply]
    exact TwistCol.ent_ext T (funext fun k ↦ by
      simp only [TwistEnd.ent_mulVec, show ∀ l, TwistCol.ent T 0 l = 0 from fun _ ↦ rfl,
        show ∀ l, TwistEnd.val T 0 k l = 0 from fun _ ↦ rfl, zero_mul, Finset.sum_const_zero])
  | add s₁ s₂ h₁ h₂ =>
    have hadd : lact (TwistEnd.bimodule T ρ) (s₁ + s₂) y =
        lact (TwistEnd.bimodule T ρ) s₁ y + lact (TwistEnd.bimodule T ρ) s₂ y := by
      simp only [lact, map_add, LinearMap.add_apply]
    rw [hadd, h₁, h₂, map_add]
    exact TwistCol.ent_ext T (funext fun k ↦ by
      change (∑ l, TwistEnd.val T (ρ.toAlgebraHom s₁) k l * TwistCol.ent T y l) +
          (∑ l, TwistEnd.val T (ρ.toAlgebraHom s₂) k l * TwistCol.ent T y l) =
        ∑ l, (TwistEnd.val T (ρ.toAlgebraHom s₁) k l + TwistEnd.val T (ρ.toAlgebraHom s₂) k l) *
          TwistCol.ent T y l
      simp only [add_mul, Finset.sum_add_distrib])
  | @homogeneous m s =>
    induction y using DirectSum.Decomposition.inductionOn (TwistCol.module T).grading with
    | zero =>
      rw [map_zero]
      exact TwistCol.ent_ext T (funext fun k ↦ by
        simp only [TwistEnd.ent_mulVec, show ∀ l, TwistCol.ent T 0 l = 0 from fun _ ↦ rfl,
          mul_zero, Finset.sum_const_zero])
    | add y₁ y₂ h₁ h₂ =>
      rw [map_add, h₁, h₂]
      exact TwistCol.ent_ext T (funext fun k ↦ by
        change (∑ l, TwistEnd.val T (ρ.toAlgebraHom s.1) k l * TwistCol.ent T y₁ l) +
            (∑ l, TwistEnd.val T (ρ.toAlgebraHom s.1) k l * TwistCol.ent T y₂ l) =
          ∑ l, TwistEnd.val T (ρ.toAlgebraHom s.1) k l * (TwistCol.ent T y₁ l + TwistCol.ent T y₂ l)
        simp only [mul_add, Finset.sum_add_distrib])
    | @homogeneous q y =>
      rw [lact_eq_v (TwistEnd.bimodule T ρ) s y]; rfl

/-- Generic strict right DG `S_V`-module map induced on the `r`-th word-length graded piece by a
length-preserving DG algebra homomorphism `ρ : freeExtDGA BS_V F_V → TwistEnd.dga (TwistCol.push ι_U T)`
extending `ρ₀ : S_V → TwistEnd.dga T`. -/
def freeExtTwistGrMap {S_V S_U : DifferentialGradedAlgebra.{0, 0} R}
    {n_V n_U : ℕ} {β_V β_U ι_V ι_U : Type}
    [Fintype ι_V] [DecidableEq ι_V] [Fintype ι_U] [DecidableEq ι_U]
    (BS_V : GradedVertexBasis S_V n_V β_V) (F_V : FreeExtData S_V BS_V.idem ι_V)
    (BS_U : GradedVertexBasis S_U n_U β_U) (F_U : FreeExtData S_U BS_U.idem ι_U)
    {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data S_U α) (ρ₀ : S_V.Hom (TwistEnd.dga T))
    (ρ : (freeExtDGA BS_V F_V).Hom (TwistEnd.dga (TwistCol.push (freeExtIncl BS_U F_U) T)))
    (hρ_base : ∀ (s : S_V.A) (j i : α),
      TwistEnd.val (TwistCol.push (freeExtIncl BS_U F_U) T) (ρ.toAlgebraHom (freeExtOfS BS_V F_V s)) j i =
        freeExtOfS BS_U F_U (TwistEnd.val T (ρ₀.toAlgebraHom s) j i))
    (hρ_len : ∀ {r : ℕ} {x : (freeExtDGA BS_V F_V).A}, (∀ w ∈ x.support, extIdxLen w ≤ r) →
      ∀ j i, ∀ w ∈ (TwistEnd.val (TwistCol.push (freeExtIncl BS_U F_U) T) (ρ.toAlgebraHom x) j i).support,
        extIdxLen w ≤ r)
    (r : ℕ) :
    extGrMod BS_V F_V r ⟶ twistRowMod T ρ₀ (extColMod BS_U F_U T r) :=
  let Tp := TwistCol.push (freeExtIncl BS_U F_U) T
  let colMod := extColMod BS_U F_U T r
  let toCol (x : (extGrMod BS_V F_V r).M) (i : α) : colMod.M :=
    ⟨fun j ↦ lenProj BS_U F_U r (TwistEnd.val Tp (ρ.toAlgebraHom x.1) j i),
     ⟨fun _ ↦ support_wtProj (fun _ ↦ 0) r _, fun j ↦ by
        rw [← lenProj_mulLeftS, ← freeExtMulLin_ofS]
        exact congrArg (lenProj BS_U F_U r) ((ρ.toAlgebraHom x.1).cut j i).1⟩⟩
  let toRow (x : (extGrMod BS_V F_V r).M) : (twistRowMod T ρ₀ colMod).M :=
    ⟨toCol x, fun i ↦ Subtype.ext (funext fun j ↦ by
      change freeExtMulLin BS_U F_U (lenProj BS_U F_U r _) (freeExtOfS BS_U F_U (T.f i)) = _
      rw [← wtProj_mul_ofS (fun _ ↦ 0) r]
      exact congrArg (wtProj (fun _ ↦ 0) r) ((ρ.toAlgebraHom x.1).cut j i).2)⟩
  { toFun :=
      { toFun := toRow
        map_add' := fun x₁ x₂ ↦ Subtype.ext (funext fun i ↦ Subtype.ext (funext fun j ↦ by
          change lenProj BS_U F_U r (TwistEnd.val Tp (ρ.toAlgebraHom (x₁.1 + x₂.1)) j i) =
            lenProj BS_U F_U r (TwistEnd.val Tp (ρ.toAlgebraHom x₁.1) j i) +
            lenProj BS_U F_U r (TwistEnd.val Tp (ρ.toAlgebraHom x₂.1) j i)
          rw [map_add, TwistEnd.val_add, map_add]))
        map_smul' := fun c x₁ ↦ Subtype.ext (funext fun i ↦ Subtype.ext (funext fun j ↦ by
          change lenProj BS_U F_U r (TwistEnd.val Tp (ρ.toAlgebraHom (c • x₁.1)) j i) =
            c • lenProj BS_U F_U r (TwistEnd.val Tp (ρ.toAlgebraHom x₁.1) j i)
          rw [map_smul, TwistEnd.val_smul, map_smul])) }
    map_smul := fun x s ↦ Subtype.ext (funext fun i ↦ Subtype.ext (funext fun j ↦ by
      let xv : (freeExtDGA BS_V F_V).A := x.1
      let sv : (freeExtDGA BS_V F_V).A := freeExtOfS BS_V F_V s
      have hlhs : ((toRow (op s • x)).1 i).1 j =
          ∑ l, freeExtMulLin BS_U F_U (lenProj BS_U F_U r (TwistEnd.val Tp (ρ.toAlgebraHom xv) j l))
            (freeExtOfS BS_U F_U (TwistEnd.val T (ρ₀.toAlgebraHom s) l i)) := by
        change lenProj BS_U F_U r (TwistEnd.val Tp (ρ.toAlgebraHom (xv * sv)) j i) = _
        rw [map_mul]
        have hvm : (TwistEnd.val Tp (ρ.toAlgebraHom xv * ρ.toAlgebraHom sv) j i : ExtCarrier BS_U F_U) =
            ∑ l, freeExtMulLin BS_U F_U (TwistEnd.val Tp (ρ.toAlgebraHom xv) j l)
              (freeExtOfS BS_U F_U (TwistEnd.val T (ρ₀.toAlgebraHom s) l i)) :=
          Finset.sum_congr rfl fun l _ ↦ congrArg (freeExtMulLin BS_U F_U _) (hρ_base s l i)
        rw [hvm, map_sum]
        exact Finset.sum_congr rfl fun l _ ↦ wtProj_mul_ofS (fun _ ↦ 0) r _ _
      exact hlhs.trans (extColMod_sum_apply_aux BS_U F_U T r Finset.univ
        (fun l ↦ op (TwistEnd.val T (ρ₀.toAlgebraHom s) l i) • toCol x l) j).symm))
    map_grading := fun m x hx i j ↦
      wtProj_mem_grading (fun _ ↦ 0) r (ρ.map_grading m x.1 hx j i)
    map_d := LinearMap.ext fun x ↦ by
      have hd_proj : ∀ y : (freeExtDGA BS_V F_V).A, (∀ w ∈ y.support, extIdxLen w ≤ r) →
          ∀ j i, lenProj BS_U F_U r (TwistEnd.val Tp (ρ.toAlgebraHom (lenProj BS_V F_V r y)) j i) =
            lenProj BS_U F_U r (TwistEnd.val Tp (ρ.toAlgebraHom y) j i) := by
        intro y hy j i
        cases r with
        | zero => rw [wtProj_eq_self (wt := fun _ ↦ 0) (fun w hw ↦ Nat.eq_zero_of_le_zero (hy w hw))]
        | succ r' =>
          let y' : ExtCarrier BS_V F_V := y
          have hrem : lenProj BS_U F_U (r' + 1)
              (TwistEnd.val Tp (ρ.toAlgebraHom (y' - lenProj BS_V F_V (r' + 1) y')) j i) = 0 :=
            wtProj_eq_zero fun w hw ↦ Nat.ne_of_lt (Nat.lt_succ_of_le
              (hρ_len (fun z hz ↦ Nat.le_of_lt_succ (support_sub_wtProj_lt hy z hz)) j i w hw))
          rw [map_sub, show ∀ A B : TwistEnd.Mat Tp,
              TwistEnd.val Tp (A - B) j i = TwistEnd.val Tp A j i - TwistEnd.val Tp B j i from fun _ _ ↦ rfl,
            map_sub, sub_eq_zero] at hrem
          exact hrem.symm
      induction x using DirectSum.Decomposition.inductionOn (extGrMod BS_V F_V r).grading with
      | zero =>
        refine Subtype.ext (funext fun i ↦ Subtype.ext (funext fun j ↦ ?_))
        have h0 : toRow 0 = 0 := Subtype.ext (funext fun _ ↦ Subtype.ext (funext fun _ ↦ by
          change lenProj BS_U F_U r (TwistEnd.val Tp (ρ.toAlgebraHom 0) _ _) = 0
          rw [map_zero, show TwistEnd.val Tp 0 _ _ = 0 from rfl, map_zero]))
        change ((toRow ((extGrMod BS_V F_V r).d 0)).1 i).1 j = (((twistRowMod T ρ₀ colMod).d (toRow 0)).1 i).1 j
        rw [map_zero, h0, map_zero]
      | add x₁ x₂ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | @homogeneous m x =>
        refine Subtype.ext (funext fun i ↦ Subtype.ext (funext fun j ↦ ?_))
        have hx_le : ∀ w ∈ (freeExtD BS_V F_V x.1.1).support, extIdxLen w ≤ r :=
          support_freeExtD_len_le BS_V F_V (fun w hw ↦ (mem_wtSub_iff.mp x.1.2 w hw).le)
        change ((toRow ((extGrMod BS_V F_V r).d x.1)).1 i).1 j =
          (colMod.d (toCol x.1 i) - ∑ l, ((T.deg l).negOnePow : ℤ) • (op (T.δ l i) • fdParity colMod (toCol x.1 l))).1 j
        rw [Submodule.coe_sub, Pi.sub_apply, extColMod_sum_apply_aux BS_U F_U T r Finset.univ
          (fun l ↦ ((T.deg l).negOnePow : ℤ) • (op (T.δ l i) • fdParity colMod (toCol x.1 l))) j]
        have hstep : ((toRow ((extGrMod BS_V F_V r).d x.1)).1 i).1 j =
            lenProj BS_U F_U r (TwistEnd.val Tp ((TwistEnd.dga Tp).d (ρ.toAlgebraHom x.1.1)) j i) := by
          change lenProj BS_U F_U r (TwistEnd.val Tp (ρ.toAlgebraHom (lenProj BS_V F_V r (freeExtD BS_V F_V x.1.1))) j i) = _
          rw [hd_proj _ hx_le j i, ← ρ.map_d x.1.1]; rfl
        rw [hstep, show (TwistEnd.dga Tp).d (ρ.toAlgebraHom x.1.1) = TwistEnd.dLin Tp (ρ.toAlgebraHom x.1.1) from rfl,
          TwistEnd.val_dLin_homog Tp (ρ.map_grading m x.1.1 x.2) j i,
          map_sub, map_add, map_sum, map_zsmul, map_zsmul, map_sum, Finset.smul_sum]
        refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ ↦ ?_) ?_) (Finset.sum_congr rfl fun l _ ↦ ?_)
        · rw [show Tp.δ j l * TwistEnd.val Tp (ρ.toAlgebraHom x.1.1) l i =
              freeExtMulLeftS BS_U F_U (T.δ j l) (TwistEnd.val Tp (ρ.toAlgebraHom x.1.1) l i) from freeExtMulLin_ofS _ _,
            lenProj_mulLeftS]
        · congr 1
          have hle_M := hρ_len (fun w hw ↦ (mem_wtSub_iff.mp x.1.2 w hw).le) j i
          let mji : ExtCarrier BS_U F_U := TwistEnd.val Tp (ρ.toAlgebraHom x.1.1) j i
          have hrem : lenProj BS_U F_U r (freeExtD BS_U F_U (mji - lenProj BS_U F_U r mji)) = 0 :=
            wtProj_eq_zero fun w hw ↦ Nat.ne_of_lt (support_freeExtD_len_lt BS_U F_U (support_sub_wtProj_lt hle_M) w hw)
          rw [map_sub, map_sub, sub_eq_zero] at hrem; exact hrem
        · have hcol_mem : toCol x.1 l ∈ colMod.grading (m + T.deg l) :=
            fun j' ↦ wtProj_mem_grading (fun _ ↦ 0) r (ρ.map_grading m x.1.1 x.2 j' l)
          change (m.negOnePow : ℤ) • wtProj (fun _ ↦ 0) r (freeExtMulLin BS_U F_U _ (freeExtOfS BS_U F_U (T.δ l i))) =
            ((T.deg l).negOnePow : ℤ) • freeExtMulLin BS_U F_U ((fdParity colMod (toCol x.1 l)).1 j) (freeExtOfS BS_U F_U (T.δ l i))
          rw [fdParity_of_mem colMod hcol_mem, wtProj_mul_ofS]
          change (m.negOnePow : ℤ) • freeExtMulLin BS_U F_U _ _ =
            ((T.deg l).negOnePow : ℤ) • freeExtMulLin BS_U F_U (((m + T.deg l).negOnePow : ℤ) • _) _
          rw [map_zsmul, LinearMap.smul_apply, smul_smul, ← fte_negOnePow_add,
            show T.deg l + (m + T.deg l) = m + 2 * T.deg l by ring,
            fte_negOnePow_add, fte_negOnePow_two_mul, mul_one] }

section FreeExtTwistProps

variable {S_V S_U : DifferentialGradedAlgebra.{0, 0} R}
  {n_V n_U : ℕ} {β_V β_U ι_V ι_U : Type}
  [Fintype ι_V] [DecidableEq ι_V] [Fintype ι_U] [DecidableEq ι_U]
  (BS_V : GradedVertexBasis S_V n_V β_V) (F_V : FreeExtData S_V BS_V.idem ι_V)
  (BS_U : GradedVertexBasis S_U n_U β_U) (F_U : FreeExtData S_U BS_U.idem ι_U)
  {α : Type} [Fintype α] [DecidableEq α]
  (T : TwistCol.Data S_U α) (ρ₀ : S_V.Hom (TwistEnd.dga T))
  (ρ : (freeExtDGA BS_V F_V).Hom (TwistEnd.dga (TwistCol.push (freeExtIncl BS_U F_U) T)))
  (hρ_base : ∀ (s : S_V.A) (j i : α),
    TwistEnd.val (TwistCol.push (freeExtIncl BS_U F_U) T) (ρ.toAlgebraHom (freeExtOfS BS_V F_V s)) j i =
      freeExtOfS BS_U F_U (TwistEnd.val T (ρ₀.toAlgebraHom s) j i))
  (hρ_len : ∀ {r : ℕ} {x : (freeExtDGA BS_V F_V).A}, (∀ w ∈ x.support, extIdxLen w ≤ r) →
    ∀ j i, ∀ w ∈ (TwistEnd.val (TwistCol.push (freeExtIncl BS_U F_U) T) (ρ.toAlgebraHom x) j i).support,
      extIdxLen w ≤ r)

private def freeExtTwistColGrMap (r : ℕ) :
    tensorObj (TwistEnd.bimodule T ρ₀) (extGrMod BS_V F_V r) ⟶ extColMod BS_U F_U T r :=
  (tensorCompFunctor (TwistEnd.bimodule T ρ₀)).map
      (freeExtTwistGrMap BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len r) ≫
    twistRowEval T ρ₀ (extColMod BS_U F_U T r)

private lemma freeExtTwistColGrMap_pure (r : ℕ)
    (x : (extGrMod BS_V F_V r).M) (y : (TwistCol.module T).M) (j : α) :
    ((freeExtTwistColGrMap BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len r).toFun
      (pureT (J := TwistEnd.bimodule T ρ₀) (extGrMod BS_V F_V r) x y)).1 j =
      lenProj BS_U F_U r
        (∑ i, freeExtMulLin BS_U F_U
          (TwistEnd.val (TwistCol.push (freeExtIncl BS_U F_U) T) (ρ.toAlgebraHom x.1) j i)
          (freeExtOfS BS_U F_U (TwistCol.ent T y i))) := by
  let g := freeExtTwistGrMap BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len r
  change ((twistRowEval T ρ₀ (extColMod BS_U F_U T r)).toFun
      (((tensorCompFunctor (TwistEnd.bimodule T ρ₀)).map g).toFun
        (pureT (J := TwistEnd.bimodule T ρ₀) (extGrMod BS_V F_V r) x y))).1 j = _
  rw [tensorCompFunctor_map_pure' (TwistEnd.bimodule T ρ₀) g x y, twistRowEval_pure]
  rw [extColMod_sum_apply_aux BS_U F_U T r Finset.univ (fun i ↦ op (TwistCol.ent T y i) • (g.toFun x).1 i) j, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (wtProj_mul_ofS (fun _ ↦ 0) r _ _).symm

private lemma extColTensorIso_hom_pure (r : ℕ) (q : (TwistCol.module T).M) (u : (extGrMod BS_U F_U r).M) (j : α) :
    ((extColTensorIso BS_U F_U T r).hom.toFun (pureT (J := extGrBim BS_U F_U r) (TwistCol.module T) q u)).1 j =
      freeExtMulLeftS BS_U F_U (TwistCol.ent T q j) u.1 := by
  dsimp only [extColTensorIso, dgIsoOfInv]; rw [descBalanced_pure]; rfl

private lemma extGrSuccIso_hom_pure (r : ℕ) (u₁ : (extGrMod BS_U F_U 1).M) (ur : (extGrMod BS_U F_U r).M) :
    ((extGrSuccIso BS_U F_U r).hom.toFun (pureT (J := extGrBim BS_U F_U r) (extGrMod BS_U F_U 1) u₁ ur)).1 =
      freeExtMulLin BS_U F_U u₁.1 ur.1 := by
  dsimp only [extGrSuccIso, dgIsoOfInv]; rw [descBalanced_pure]; rfl

set_option maxHeartbeats 800000 in
private lemma freeExtTwistColGr_qi
    (hS_V : kProj (groundDGA R) (restrictScalars (baseHom S_V) (regularModule S_V)))
    (hS_U : kProj (groundDGA R) (restrictScalars (baseHom S_U) (regularModule S_U)))
    (wt_V : ι_V → ℕ) (hwt_V : ∀ j i, F_V.K.δ j i ≠ 0 → wt_V j < wt_V i)
    (wt_U : ι_U → ℕ) (hwt_U : ∀ j i, F_U.K.δ j i ≠ 0 → wt_U j < wt_U i)
    (w_T : α → ℕ) (hw_T : ∀ j i, T.δ j i ≠ 0 → w_T j < w_T i)
    [IsIso (adjD (TwistEnd.bimodule T ρ₀)).counit]
    (hgr1 : QuasiIso ((forgetToCochainComplex S_V).map
      (freeExtTwistGrMap BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len 1)))
    (r : ℕ) :
    QuasiIso ((forgetToCochainComplex S_U).map
      (freeExtTwistColGrMap BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len r)) := by
  let P := TwistEnd.bimodule T ρ₀
  let Tp := TwistCol.push (freeExtIncl BS_U F_U) T
  let μ := freeExtTwistColGrMap BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len
  have hP_proj : kProj S_U P.rightModule := TwistCol.leftOrthogonal T w_T hw_T
  have hV1_proj : kProj S_V (extGrMod BS_V F_V 1) := kProj_extGrMod BS_V F_V hS_V wt_V hwt_V 1
  have hμ0 : QuasiIso ((forgetToCochainComplex S_U).map (μ 0)) := by
    let eV := extGrZeroIso BS_V F_V
    let eReg := (tensorRegularIso P).val
    let eCol := extColZeroIso BS_U F_U T
    have hsq : (tensorCompFunctor P).map eV.hom ≫ μ 0 = eReg.hom ≫ eCol.hom := by
      refine tensorObj_hom_ext' P (regularModule S_V) _ _ fun s y ↦ Subtype.ext (funext fun j ↦ ?_)
      change ((μ 0).toFun (((tensorCompFunctor P).map eV.hom).toFun
          (pureT (J := P) (regularModule S_V) s y))).1 j =
        (eCol.hom.toFun (eReg.hom.toFun (pureT (J := P) (regularModule S_V) s y))).1 j
      rw [tensorCompFunctor_map_pure' P, freeExtTwistColGrMap_pure, (tensorRegularIso P).property s y,
        lact_twistEnd_eq_mulVec T ρ₀ s y]
      have hl : (∑ i, freeExtMulLin BS_U F_U (TwistEnd.val Tp (ρ.toAlgebraHom (eV.hom.toFun s).1) j i)
            (freeExtOfS BS_U F_U (TwistCol.ent T y i))) =
          freeExtOfS BS_U F_U (∑ i, TwistEnd.val T (ρ₀.toAlgebraHom s) j i * TwistCol.ent T y i) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show TwistEnd.val Tp (ρ.toAlgebraHom (eV.hom.toFun s).1) j i =
            freeExtOfS BS_U F_U (TwistEnd.val T (ρ₀.toAlgebraHom s) j i) from hρ_base s j i,
          freeExtMulLin_ofS, freeExtMulLeftS_ofS]
      rw [hl, wtProj_eq_self (wt := fun _ ↦ 0) (support_freeExtOfS_weight _ _)]; rfl
    haveI : IsIso ((toDerivedCategory' S_U).map ((tensorCompFunctor P).map eV.hom) ≫
        (toDerivedCategory' S_U).map (μ 0)) := by
      rw [← Functor.map_comp, hsq, Functor.map_comp]; exact IsIso.comp_isIso
    have hV0 : IsIso ((toDerivedCategory' S_U).map ((tensorCompFunctor P).map eV.hom)) := Functor.map_isIso _ _
    have hμ0_iso : IsIso ((toDerivedCategory' S_U).map (μ 0)) :=
      IsIso.of_isIso_comp_left ((toDerivedCategory' S_U).map ((tensorCompFunctor P).map eV.hom)) _
    exact (isIso_q_map_toHomotopyCategory_map_iff S_U _).mp hμ0_iso
  have hμ1 : QuasiIso ((forgetToCochainComplex S_U).map (μ 1)) :=
    twistRowEval_qi T ρ₀ hP_proj hV1_proj (extColMod BS_U F_U T 1)
      (freeExtTwistGrMap BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len 1) hgr1
  let μBim (k : ℕ) : compTensor (extGrBim BS_V F_V k) P ⟶ compTensor P (extGrBim BS_U F_U k) :=
    { rightHom := μ k ≫ (extColTensorIso BS_U F_U T k).inv
      map_left := fun m p a z ↦ by
        let eC := extColTensorIso BS_U F_U T k
        have h2 : ∀ t, eC.hom.toFun (eC.inv.toFun t) = t := fun t ↦
          LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun eC.inv_hom_id) t
        have hinj : ∀ u v : (tensorObj (extGrBim BS_U F_U k) (TwistCol.module T)).M,
            eC.hom.toFun u = eC.hom.toFun v → u = v := fun u v huv ↦ by
          have h1 : ∀ t, eC.inv.toFun (eC.hom.toFun t) = t := fun t ↦
            LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun eC.hom_inv_id) t
          have := congrArg eC.inv.toFun huv; rwa [h1, h1] at this
        have heC_lact : ∀ (w : (tensorObj (extGrBim BS_U F_U k) (TwistCol.module T)).M) (j : α),
            (eC.hom.toFun (lact (compTensor P (extGrBim BS_U F_U k)) a.1 w)).1 j =
              ∑ l, freeExtMulLeftS BS_U F_U (TwistEnd.val T (ρ₀.toAlgebraHom a.1) j l) ((eC.hom.toFun w).1 l) := by
          intro w j
          let lhs : (tensorObj (extGrBim BS_U F_U k) (TwistCol.module T)).M →ₗ[R] ExtCarrier BS_U F_U :=
            (LinearMap.proj j).comp ((extColSub BS_U F_U T (fun w ↦ extIdxLen w = k)).subtype.comp
              (eC.hom.toFun.comp (lact (compTensor P (extGrBim BS_U F_U k)) a.1)))
          let rhs : (tensorObj (extGrBim BS_U F_U k) (TwistCol.module T)).M →ₗ[R] ExtCarrier BS_U F_U :=
            ∑ l, (freeExtMulLeftS BS_U F_U (TwistEnd.val T (ρ₀.toAlgebraHom a.1) j l)).comp
              ((LinearMap.proj l).comp ((extColSub BS_U F_U T (fun w ↦ extIdxLen w = k)).subtype.comp eC.hom.toFun))
          have hlr : lhs = rhs := tensorObj_linearMap_ext (extGrBim BS_U F_U k) (TwistCol.module T) lhs rhs fun q u ↦ by
            have hct := compTensor_leftActionTotal_tensorPure P (extGrBim BS_U F_U k) a q u
            have hl : lhs ((tensorPure (extGrBim BS_U F_U k) (TwistCol.module T)).toLinearMap q u) =
                freeExtMulLeftS BS_U F_U (TwistCol.ent T (lact P a.1 q) j) u.1 := by
              change (eC.hom.toFun (leftActionTotal S_V S_U (compTensor P (extGrBim BS_U F_U k)).rightModule
                (compTensor P (extGrBim BS_U F_U k)).leftAction.val a.1
                ((tensorPure (extGrBim BS_U F_U k) P.rightModule).toLinearMap q u))).1 j = _
              rw [hct]; exact extColTensorIso_hom_pure BS_U F_U T k (lact P a.1 q) u j
            have hr : rhs ((tensorPure (extGrBim BS_U F_U k) (TwistCol.module T)).toLinearMap q u) =
                ∑ l, freeExtMulLeftS BS_U F_U (TwistEnd.val T (ρ₀.toAlgebraHom a.1) j l)
                  (freeExtMulLeftS BS_U F_U (TwistCol.ent T q l) u.1) := by
              dsimp only [rhs]; rw [LinearMap.coe_sum, Finset.sum_apply]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              change freeExtMulLeftS BS_U F_U (TwistEnd.val T (ρ₀.toAlgebraHom a.1) j l)
                ((eC.hom.toFun (pureT (J := extGrBim BS_U F_U k) (TwistCol.module T) q u)).1 l) = _
              exact congrArg _ (extColTensorIso_hom_pure BS_U F_U T k q u l)
            rw [hl, hr, lact_twistEnd_eq_mulVec T ρ₀ a.1 q, TwistEnd.ent_mulVec, map_sum, LinearMap.coe_sum, Finset.sum_apply]
            exact Finset.sum_congr rfl fun l _ ↦ (freeExtMulLeftS_assoc _ _ _).symm
          exact (LinearMap.congr_fun hlr w).trans (by dsimp only [rhs]; rw [LinearMap.coe_sum, Finset.sum_apply]; rfl)
        have htot : ∀ (w : (tensorObj P (extGrMod BS_V F_V k)).M),
            (μ k).toFun (lact (compTensor (extGrBim BS_V F_V k) P) a.1 w) =
              eC.hom.toFun (lact (compTensor P (extGrBim BS_U F_U k)) a.1 (eC.inv.toFun ((μ k).toFun w))) := by
          intro w
          let lmap : (tensorObj P (extGrMod BS_V F_V k)).M →ₗ[R] (extColMod BS_U F_U T k).M :=
            (μ k).toFun.comp (lact (compTensor (extGrBim BS_V F_V k) P) a.1)
          let rmap : (tensorObj P (extGrMod BS_V F_V k)).M →ₗ[R] (extColMod BS_U F_U T k).M :=
            eC.hom.toFun.comp ((lact (compTensor P (extGrBim BS_U F_U k)) a.1).comp (eC.inv.toFun.comp (μ k).toFun))
          refine LinearMap.congr_fun (tensorObj_linearMap_ext P (extGrMod BS_V F_V k) lmap rmap fun x y ↦ Subtype.ext (funext fun j ↦ ?_)) w
          have hct := compTensor_leftActionTotal_tensorPure (extGrBim BS_V F_V k) P a x y
          change ((μ k).toFun (leftActionTotal S_V S_U (compTensor (extGrBim BS_V F_V k) P).rightModule
              (compTensor (extGrBim BS_V F_V k) P).leftAction.val a.1
              ((tensorPure P (extGrBim BS_V F_V k).rightModule).toLinearMap x y))).1 j =
            (eC.hom.toFun (lact (compTensor P (extGrBim BS_U F_U k)) a.1 (eC.inv.toFun ((μ k).toFun
              (pureT (J := P) (extGrMod BS_V F_V k) x y))))).1 j
          rw [hct, heC_lact, h2]
          change ((μ k).toFun (pureT (J := P) (extGrMod BS_V F_V k) (lact (extGrBim BS_V F_V k) a.1 x) y)).1 j = _
          rw [freeExtTwistColGrMap_pure]
          have hr_eq : ∑ l, freeExtMulLeftS BS_U F_U (TwistEnd.val T (ρ₀.toAlgebraHom a.1) j l)
                (((μ k).toFun (pureT (J := P) (extGrMod BS_V F_V k) x y)).1 l) =
              ∑ l, freeExtMulLeftS BS_U F_U (TwistEnd.val T (ρ₀.toAlgebraHom a.1) j l)
                (lenProj BS_U F_U k (∑ i, freeExtMulLin BS_U F_U (TwistEnd.val Tp (ρ.toAlgebraHom x.1) l i)
                  (freeExtOfS BS_U F_U (TwistCol.ent T y i)))) :=
            Finset.sum_congr rfl fun l _ ↦ congrArg _ (freeExtTwistColGrMap_pure BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len k x y l)
          rw [hr_eq, congrArg Subtype.val (lact_extGrBim BS_V F_V k a.2 x)]
          have hax : ∀ i, (TwistEnd.val Tp (ρ.toAlgebraHom (freeExtMulLeftS BS_V F_V a.1 x.1)) j i : ExtCarrier BS_U F_U) =
              ∑ l, freeExtMulLeftS BS_U F_U (TwistEnd.val T (ρ₀.toAlgebraHom a.1) j l)
                (TwistEnd.val Tp (ρ.toAlgebraHom x.1) l i) := fun i ↦ by
            let av : (freeExtDGA BS_V F_V).A := freeExtOfS BS_V F_V a.1
            let xv : (freeExtDGA BS_V F_V).A := x.1
            rw [show freeExtMulLeftS BS_V F_V a.1 x.1 = av * xv from (freeExtMulLin_ofS a.1 x.1).symm, map_mul]
            refine Finset.sum_congr rfl fun l _ ↦ by
              change freeExtMulLin BS_U F_U (TwistEnd.val Tp (ρ.toAlgebraHom av) j l) _ = _
              rw [hρ_base a.1 j l, freeExtMulLin_ofS]
          simp_rw [hax, ← lenProj_mulLeftS, ← map_sum]
          congr 1
          simp_rw [map_sum, LinearMap.coe_sum, Finset.sum_apply, ← freeExtMulLin_ofS, freeExtMulLin_assoc]
          exact Finset.sum_comm
        refine hinj _ _ ?_
        rw [← lact_eq_v (compTensor (extGrBim BS_V F_V k) P) a z,
          ← lact_eq_v (compTensor P (extGrBim BS_U F_U k)) a _]
        change eC.hom.toFun (eC.inv.toFun ((μ k).toFun (lact (compTensor (extGrBim BS_V F_V k) P) a.1 z.1))) = _
        rw [h2]; exact htot z.1 }
  induction r with
  | zero => exact hμ0
  | succ r ih =>
    let V1 := extGrMod BS_V F_V 1
    let Vr := extGrBim BS_V F_V r
    let Ur := extGrBim BS_U F_U r
    let U1 := extGrBim BS_U F_U 1
    let eC1 := extColTensorIso BS_U F_U T 1
    let eCr := extColTensorIso BS_U F_U T r
    let eCr1 := extColTensorIso BS_U F_U T (r + 1)
    let lhs := (tensorCompFunctor P).map (extGrSuccIso BS_V F_V r).hom ≫ μ (r + 1)
    let step1 := (assocIso Vr P V1).inv
    let step2 := tensorHomOfBimoduleHom (μBim r) V1
    let step3 := (assocIso P Ur V1).hom
    let step4 := (tensorCompFunctor Ur).map (μ 1 ≫ eC1.inv)
    let step5 := (assocIso U1 Ur (TwistCol.module T)).inv ≫
      tensorHomOfBimoduleHom (extGrSuccBimIso BS_U F_U r).hom (TwistCol.module T) ≫ eCr1.hom
    have hcomp_eq : lhs = step1 ≫ step2 ≫ step3 ≫ step4 ≫ step5 := by
      refine tensorObj_hom_ext' P (tensorObj Vr V1) lhs (step1 ≫ step2 ≫ step3 ≫ step4 ≫ step5) fun t p ↦ ?_
      let lmap : (tensorObj Vr V1).M →ₗ[R] (extColMod BS_U F_U T (r + 1)).M :=
        lhs.toFun.comp ((tensorPure P (tensorObj Vr V1)).toLinearMap.flip p)
      let rmap : (tensorObj Vr V1).M →ₗ[R] (extColMod BS_U F_U T (r + 1)).M :=
        (step1 ≫ step2 ≫ step3 ≫ step4 ≫ step5).toFun.comp ((tensorPure P (tensorObj Vr V1)).toLinearMap.flip p)
      refine LinearMap.congr_fun (tensorObj_linearMap_ext Vr V1 lmap rmap fun x₁ xr ↦ Subtype.ext (funext fun j ↦ ?_)) t
      have hl_s : lmap ((tensorPure Vr V1).toLinearMap x₁ xr) =
          (μ (r + 1)).toFun (pureT (J := P) (extGrMod BS_V F_V (r + 1))
            ((extGrSuccIso BS_V F_V r).hom.toFun (pureT (J := Vr) V1 x₁ xr)) p) := by
        change (μ (r + 1)).toFun (((tensorCompFunctor P).map (extGrSuccIso BS_V F_V r).hom).toFun
          (pureT (J := P) (tensorObj Vr V1) (pureT (J := Vr) V1 x₁ xr) p)) = _
        rw [tensorCompFunctor_map_pure' P]
      rw [hl_s, freeExtTwistColGrMap_pure, extGrSuccIso_hom_pure BS_V F_V r x₁ xr]
      have hrhs_s5 : ∀ (q : (TwistCol.module T).M) (u₁ : (extGrMod BS_U F_U 1).M) (ur : (extGrMod BS_U F_U r).M),
          (step5.toFun (pureT (J := Ur) (tensorObj U1 (TwistCol.module T))
            (pureT (J := U1) (TwistCol.module T) q u₁) ur)).1 j =
            freeExtMulLeftS BS_U F_U (TwistCol.ent T q j) (freeExtMulLin BS_U F_U u₁.1 ur.1) := fun q u₁ ur ↦ by
        change (eCr1.hom.toFun ((tensorHomOfBimoduleHom (extGrSuccBimIso BS_U F_U r).hom (TwistCol.module T)).toFun
          ((assocIso U1 Ur (TwistCol.module T)).inv.toFun
            (pureT (J := Ur) (tensorObj U1 (TwistCol.module T)) (pureT (J := U1) (TwistCol.module T) q u₁) ur)))).1 j = _
        rw [show (assocIso U1 Ur (TwistCol.module T)).inv.toFun
              (pureT (J := Ur) (tensorObj U1 (TwistCol.module T)) (pureT (J := U1) (TwistCol.module T) q u₁) ur) =
            pureT (J := compTensor U1 Ur) (TwistCol.module T) q (pureT (J := Ur) U1.rightModule u₁ ur) from
            assocInverse_pure U1 Ur (TwistCol.module T) q u₁ ur,
          tensorHomOfBimoduleHom_pure, extColTensorIso_hom_pure BS_U F_U T (r + 1),
          show ((extGrSuccBimIso BS_U F_U r).hom.rightHom.toFun (pureT (J := Ur) U1.rightModule u₁ ur)).1 =
            freeExtMulLin BS_U F_U u₁.1 ur.1 from extGrSuccIso_hom_pure BS_U F_U r u₁ ur]
      let z_r := (μ r).toFun (pureT (J := P) (extGrMod BS_V F_V r) xr p)
      have hr_s : (rmap ((tensorPure Vr V1).toLinearMap x₁ xr)).1 j =
          ∑ l, (step5.toFun (step4.toFun (step3.toFun (pureT (J := compTensor P Ur) V1 x₁
            (pureT (J := Ur) (TwistCol.module T) (TwistCol.gen T l) ⟨z_r.1 l, mem_wtSub_iff.mpr (z_r.2.1 l)⟩))))).1 j := by
        change (step5.toFun (step4.toFun (step3.toFun (step2.toFun (step1.toFun
          (pureT (J := P) (tensorObj Vr V1) (pureT (J := Vr) V1 x₁ xr) p)))))).1 j = _
        rw [show step1.toFun _ = pureT (J := compTensor Vr P) V1 x₁ (pureT (J := P) (extGrMod BS_V F_V r) xr p) from
              assocInverse_pure Vr P V1 x₁ xr p,
          show step2.toFun _ = pureT (J := compTensor P Ur) V1 x₁ (eCr.inv.toFun z_r) from
              tensorHomOfBimoduleHom_pure (μBim r) V1 x₁ _,
          show eCr.inv.toFun z_r = ∑ l, pureT (J := Ur) (TwistCol.module T) (TwistCol.gen T l)
              ⟨z_r.1 l, mem_wtSub_iff.mpr (z_r.2.1 l)⟩ from rfl,
          map_sum, map_sum, map_sum, map_sum]
        exact extColMod_sum_apply_aux BS_U F_U T (r + 1) Finset.univ _ j
      rw [hr_s]
      have hterm : ∀ l : α,
          (step5.toFun (step4.toFun (step3.toFun (pureT (J := compTensor P Ur) V1 x₁
            (pureT (J := Ur) (TwistCol.module T) (TwistCol.gen T l) ⟨z_r.1 l, mem_wtSub_iff.mpr (z_r.2.1 l)⟩))))).1 j =
          freeExtMulLin BS_U F_U (lenProj BS_U F_U 1 (TwistEnd.val Tp (ρ.toAlgebraHom x₁.1) j l)) (z_r.1 l) := fun l ↦ by
        rw [show step3.toFun (pureT (J := compTensor P Ur) V1 x₁
              (pureT (J := Ur) (TwistCol.module T) (TwistCol.gen T l) ⟨z_r.1 l, mem_wtSub_iff.mpr (z_r.2.1 l)⟩)) =
            pureT (J := Ur) (tensorObj P V1) (pureT (J := P) V1 x₁ (TwistCol.gen T l))
              ⟨z_r.1 l, mem_wtSub_iff.mpr (z_r.2.1 l)⟩ from
            assocForward_pure P Ur V1 x₁ (TwistCol.gen T l) ⟨z_r.1 l, mem_wtSub_iff.mpr (z_r.2.1 l)⟩]
        change (step5.toFun (((tensorCompFunctor Ur).map (μ 1 ≫ eC1.inv)).toFun _)).1 j = _
        rw [tensorCompFunctor_map_pure' Ur]
        let z_1 := (μ 1).toFun (pureT (J := P) V1 x₁ (TwistCol.gen T l))
        rw [show (μ 1 ≫ eC1.inv).toFun (pureT (J := P) V1 x₁ (TwistCol.gen T l)) =
              ∑ t', pureT (J := U1) (TwistCol.module T) (TwistCol.gen T t') ⟨z_1.1 t', mem_wtSub_iff.mpr (z_1.2.1 t')⟩ from rfl,
          map_sum, LinearMap.coe_sum, Finset.sum_apply, map_sum]
        rw [extColMod_sum_apply_aux BS_U F_U T (r + 1) Finset.univ _ j, Finset.sum_eq_single j]
        · rw [hrhs_s5, TwistCol.ent_gen, Pi.single_eq_same, ← freeExtMulLin_ofS, ← freeExtMulLin_assoc,
            freeExtMulLin_ofS, z_1.2.2 j,
            show z_1.1 j = _ from freeExtTwistColGrMap_pure BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len 1 x₁ (TwistCol.gen T l) j]
          congr 2; rw [Finset.sum_eq_single l]
          · rw [TwistCol.ent_gen, Pi.single_eq_same]
            exact congrArg (lenProj BS_U F_U 1) ((ρ.toAlgebraHom x₁.1).cut j l).2
          · intro t' _ ht'; rw [TwistCol.ent_gen, Pi.single_eq_of_ne ht', map_zero, map_zero]
          · intro h; exact absurd (Finset.mem_univ l) h
        · intro t' _ ht'; rw [hrhs_s5, TwistCol.ent_gen, Pi.single_eq_of_ne ht'.symm, map_zero, LinearMap.zero_apply]
        · intro h; exact absurd (Finset.mem_univ j) h
      simp_rw [hterm]
      have hz_r : ∀ l, z_r.1 l = lenProj BS_U F_U r (∑ i, freeExtMulLin BS_U F_U
          (TwistEnd.val Tp (ρ.toAlgebraHom xr.1) l i) (freeExtOfS BS_U F_U (TwistCol.ent T p i))) := fun l ↦
        freeExtTwistColGrMap_pure BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len r xr p l
      simp_rw [hz_r]
      have hdrop : ∀ l : α,
          lenProj BS_U F_U (r + 1) (freeExtMulLin BS_U F_U
              (TwistEnd.val Tp (ρ.toAlgebraHom x₁.1) j l)
              (∑ i, freeExtMulLin BS_U F_U (TwistEnd.val Tp (ρ.toAlgebraHom xr.1) l i)
                (freeExtOfS BS_U F_U (TwistCol.ent T p i)))) =
          freeExtMulLin BS_U F_U (lenProj BS_U F_U 1 (TwistEnd.val Tp (ρ.toAlgebraHom x₁.1) j l))
              (lenProj BS_U F_U r (∑ i, freeExtMulLin BS_U F_U (TwistEnd.val Tp (ρ.toAlgebraHom xr.1) l i)
                (freeExtOfS BS_U F_U (TwistCol.ent T p i)))) := by
        intro l
        set A₁ := TwistEnd.val Tp (ρ.toAlgebraHom x₁.1) j l
        set B_r := ∑ i, freeExtMulLin BS_U F_U (TwistEnd.val Tp (ρ.toAlgebraHom xr.1) l i)
          (freeExtOfS BS_U F_U (TwistCol.ent T p i))
        have hA_le : ∀ w ∈ A₁.support, extIdxLen w ≤ 1 := hρ_len (fun w hw ↦ (mem_wtSub_iff.mp x₁.2 w hw).le) j l
        have hB_le : ∀ w ∈ B_r.support, extIdxLen w ≤ r :=
          support_weight_of_sum (wt := fun _ ↦ 0) (P := (· ≤ r)) _ _ fun i _ ↦
            support_freeExtMulLin_ofS_right (wt := fun _ ↦ 0) (P := (· ≤ r))
              (hρ_len (fun w hw ↦ (mem_wtSub_iff.mp xr.2 w hw).le) l i) _
        let A₁' : ExtCarrier BS_U F_U := A₁
        have hrem1 : lenProj BS_U F_U (r + 1) (freeExtMulLin BS_U F_U (A₁' - lenProj BS_U F_U 1 A₁') B_r) = 0 :=
          wtProj_eq_zero fun w hw ↦ by
            have := support_freeExtMulLin_weight_lt (wt := fun _ ↦ 0) (k₁ := 1) (k₂ := r)
              (support_sub_wtProj_lt hA_le) hB_le w hw; omega
        have hrem2 : lenProj BS_U F_U (r + 1) (freeExtMulLin BS_U F_U (lenProj BS_U F_U 1 A₁') (B_r - lenProj BS_U F_U r B_r)) = 0 := by
          cases r with
          | zero =>
            have h0 : B_r - lenProj BS_U F_U 0 B_r = 0 := Finsupp.support_eq_empty.mp
              (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ Nat.not_lt_zero _ (support_sub_wtProj_lt hB_le w hw))
            rw [h0, map_zero, map_zero]
          | succ r' =>
            exact wtProj_eq_zero fun w hw ↦ by
              have := support_freeExtMulLin_weight_le BS_U F_U (wt := fun _ ↦ 0) (k₁ := 1) (k₂ := r')
                (fun z hz ↦ (support_wtProj (fun _ ↦ 0) 1 A₁' z hz).le)
                (fun z hz ↦ Nat.le_of_lt_succ (support_sub_wtProj_lt hB_le z hz)) w hw; omega
        rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at hrem1
        rw [map_sub, map_sub, sub_eq_zero] at hrem2
        rw [hrem1, hrem2, wtProj_eq_self (wt := fun _ ↦ 0) (fun w hw ↦
          (lenProj_mul_eq BS_U F_U 1 r (support_wtProj (fun _ ↦ 0) 1 _) (support_wtProj (fun _ ↦ 0) r _) w hw).trans (Nat.add_comm 1 r))]
      rw [← Finset.sum_congr rfl fun l _ ↦ hdrop l, ← map_sum]
      congr 1
      let v₁ : (freeExtDGA BS_V F_V).A := x₁.1
      let vr : (freeExtDGA BS_V F_V).A := xr.1
      rw [show freeExtMulLin BS_V F_V x₁.1 xr.1 = v₁ * vr from rfl, map_mul]
      have hvm : ∀ i, (TwistEnd.val Tp (ρ.toAlgebraHom v₁ * ρ.toAlgebraHom vr) j i : ExtCarrier BS_U F_U) =
          ∑ l, freeExtMulLin BS_U F_U (TwistEnd.val Tp (ρ.toAlgebraHom v₁) j l)
            (TwistEnd.val Tp (ρ.toAlgebraHom vr) l i) := fun _ ↦ rfl
      simp_rw [hvm, map_sum, LinearMap.coe_sum, Finset.sum_apply, freeExtMulLin_assoc]
      exact Finset.sum_comm
    have hq2 : QuasiIso ((forgetToCochainComplex S_U).map step2) :=
      quasiIso_tensorHomOfBimoduleHom_of_kProj V1 (μBim r)
        ((isIso_q_map_toHomotopyCategory_map_iff S_U _).mp (by
          change IsIso ((toDerivedCategory' S_U).map (μ r ≫ eCr.inv))
          have h1 : IsIso ((toDerivedCategory' S_U).map (μ r)) := (isIso_q_map_toHomotopyCategory_map_iff S_U _).mpr ih
          have h2 : IsIso ((toDerivedCategory' S_U).map eCr.inv) := Functor.map_isIso _ _
          rw [Functor.map_comp]; exact IsIso.comp_isIso)) hV1_proj
    have hq4 : QuasiIso ((forgetToCochainComplex S_U).map step4) :=
      extGr_tensorPreservesQuasiIso BS_U F_U hS_U wt_U hwt_U r _
        ((isIso_q_map_toHomotopyCategory_map_iff S_U _).mp (by
          change IsIso ((toDerivedCategory' S_U).map (μ 1 ≫ eC1.inv))
          have h1 : IsIso ((toDerivedCategory' S_U).map (μ 1)) := (isIso_q_map_toHomotopyCategory_map_iff S_U _).mpr hμ1
          have h2 : IsIso ((toDerivedCategory' S_U).map eC1.inv) := Functor.map_isIso _ _
          rw [Functor.map_comp]; exact IsIso.comp_isIso))
    have h1 : IsIso ((toDerivedCategory' S_U).map step1) := Functor.map_isIso _ _
    have h2 : IsIso ((toDerivedCategory' S_U).map step2) := (isIso_q_map_toHomotopyCategory_map_iff S_U _).mpr hq2
    have h3 : IsIso ((toDerivedCategory' S_U).map step3) := Functor.map_isIso _ _
    have h4 : IsIso ((toDerivedCategory' S_U).map step4) := (isIso_q_map_toHomotopyCategory_map_iff S_U _).mpr hq4
    have h5 : IsIso ((toDerivedCategory' S_U).map step5) := by
      let f5 : tensorObj (compTensor U1 Ur) (TwistCol.module T) ⟶ tensorObj (extGrBim BS_U F_U (r + 1)) (TwistCol.module T) :=
        tensorHomOfBimoduleHom (extGrSuccBimIso BS_U F_U r).hom (TwistCol.module T)
      let g5 : tensorObj (extGrBim BS_U F_U (r + 1)) (TwistCol.module T) ⟶ tensorObj (compTensor U1 Ur) (TwistCol.module T) :=
        tensorHomOfBimoduleHom (extGrSuccBimIso BS_U F_U r).inv (TwistCol.module T)
      have hf5_iso : IsIso f5 :=
        ⟨⟨g5,
          tensorObj_hom_ext' (compTensor U1 Ur) (TwistCol.module T) (f5 ≫ g5)
            (𝟙 (tensorObj (compTensor U1 Ur) (TwistCol.module T))) fun a b ↦ by
            change g5.toFun (f5.toFun (pureT (J := compTensor U1 Ur) (TwistCol.module T) a b)) = _
            dsimp only [f5, g5]; rw [tensorHomOfBimoduleHom_pure, tensorHomOfBimoduleHom_pure,
              show (extGrSuccBimIso BS_U F_U r).inv.rightHom.toFun ((extGrSuccBimIso BS_U F_U r).hom.rightHom.toFun b) = b from
                LinearMap.congr_fun (congrArg (fun h ↦ h.rightHom.toFun) (extGrSuccBimIso BS_U F_U r).hom_inv_id) b]; rfl,
          tensorObj_hom_ext' (extGrBim BS_U F_U (r + 1)) (TwistCol.module T) (g5 ≫ f5)
            (𝟙 (tensorObj (extGrBim BS_U F_U (r + 1)) (TwistCol.module T))) fun a b ↦ by
            change f5.toFun (g5.toFun (pureT (J := extGrBim BS_U F_U (r + 1)) (TwistCol.module T) a b)) = _
            dsimp only [f5, g5]; rw [tensorHomOfBimoduleHom_pure, tensorHomOfBimoduleHom_pure,
              show (extGrSuccBimIso BS_U F_U r).hom.rightHom.toFun ((extGrSuccBimIso BS_U F_U r).inv.rightHom.toFun b) = b from
                LinearMap.congr_fun (congrArg (fun h ↦ h.rightHom.toFun) (extGrSuccBimIso BS_U F_U r).inv_hom_id) b]; rfl⟩⟩
      dsimp only [step5]; rw [Functor.map_comp, Functor.map_comp]; exact IsIso.comp_isIso
    have hlhs : IsIso ((toDerivedCategory' S_U).map lhs) := by
      rw [hcomp_eq]; simp only [Functor.map_comp]; exact IsIso.comp_isIso
    have hlhs' : IsIso ((toDerivedCategory' S_U).map ((tensorCompFunctor P).map (extGrSuccIso BS_V F_V r).hom) ≫
        (toDerivedCategory' S_U).map (μ (r + 1))) := by rwa [← Functor.map_comp]
    have hV_iso : IsIso ((toDerivedCategory' S_U).map ((tensorCompFunctor P).map (extGrSuccIso BS_V F_V r).hom)) :=
      Functor.map_isIso _ _
    have hμr1_iso : IsIso ((toDerivedCategory' S_U).map (μ (r + 1))) :=
      IsIso.of_isIso_comp_left ((toDerivedCategory' S_U).map ((tensorCompFunctor P).map (extGrSuccIso BS_V F_V r).hom)) _
    exact (isIso_q_map_toHomotopyCategory_map_iff S_U _).mp hμr1_iso

end FreeExtTwistProps

end GenericFreeExtTwist

section LeftIdemCutAndBijective

private lemma isIso_derived_of_qi {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (f : M ⟶ N)
    (hf : QuasiIso ((forgetToCochainComplex A).map f)) :
    IsIso ((toDerivedCategory' A).map f) :=
  (isIso_q_map_toHomotopyCategory_map_iff A f).mpr hf

private lemma qi_of_isIso_derived {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (f : M ⟶ N)
    (hf : IsIso ((toDerivedCategory' A).map f)) :
    QuasiIso ((forgetToCochainComplex A).map f) :=
  (isIso_q_map_toHomotopyCategory_map_iff A f).mp hf

/-! ### Helper lemmas: `lact`, corners, split exact sequences under tensor, and exhaustion -/

private lemma lact_op_smul {A B : DifferentialGradedAlgebra.{0, 0} R} (P : Bimodule A B)
    (a : A.A) (b : B.A) (y : P.rightModule.M) :
    lact P a (op b • y) = op b • lact P a y := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp [lact, map_zero, smul_zero]
  | add a₁ a₂ h₁ h₂ =>
    simp only [lact, map_add, LinearMap.add_apply, smul_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | @homogeneous m a =>
    induction b using DirectSum.Decomposition.inductionOn B.grading with
    | zero => simp [MulOpposite.op_zero, zero_smul, map_zero]
    | add b₁ b₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
    | @homogeneous q b =>
      exact DifferentialGraded.leftActionTotal_commutes A B P.rightModule P.leftAction.val
        P.leftAction.property a b y

private lemma lact_one {A B : DifferentialGradedAlgebra.{0, 0} R} (P : Bimodule A B)
    (y : P.rightModule.M) : lact P 1 y = y :=
  LinearMap.congr_fun (DifferentialGraded.leftActionTotal_one A B P.rightModule P.leftAction.val) y

private lemma lact_mul {A B : DifferentialGradedAlgebra.{0, 0} R} (P : Bimodule A B)
    (a b : A.A) (y : P.rightModule.M) : lact P (a * b) y = lact P a (lact P b y) := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp [lact, map_zero]
  | add a₁ a₂ h₁ h₂ =>
    rw [add_mul]; simp only [lact, map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
  | @homogeneous m a =>
    induction b using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp [lact, map_zero]
    | add b₁ b₂ h₁ h₂ =>
      rw [mul_add]; simp only [lact, map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
    | @homogeneous n b =>
      have hm := LinearMap.congr_fun
        (DifferentialGraded.leftActionTotal_mul A B P.rightModule P.leftAction.val a b) y
      rw [Module.End.mul_apply,
        ← DifferentialGraded.leftActionTotal_apply A B P.rightModule P.leftAction.val n b,
        ← DifferentialGraded.leftActionTotal_apply A B P.rightModule P.leftAction.val m a] at hm
      exact hm

private lemma lact_leibniz {A B : DifferentialGradedAlgebra.{0, 0} R} (P : Bimodule A B)
    {m : ℤ} {a : A.A} (ha : a ∈ A.grading m) (y : P.rightModule.M) :
    P.rightModule.d (lact P a y) = lact P (A.d a) y + (m.negOnePow : ℤ) • lact P a (P.rightModule.d y) :=
  DifferentialGraded.leftActionTotal_leibniz A B P.rightModule P.leftAction.val ⟨a, ha⟩ y

private def idemCornerMap {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (f : M ⟶ N)
    (e : A.A) (he0 : e ∈ A.grading 0) (hed : A.d e = 0) :
    idemCorner M e he0 hed ⟶ idemCorner N e he0 hed where
  toFun :=
    { toFun := fun x ↦ ⟨f.toFun x.1, by
        change op e • f.toFun x.1 = f.toFun x.1
        rw [← f.map_smul x.1 e, x.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add f.toFun _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul f.toFun c _) }
  map_smul x r := Subtype.ext (by
    change f.toFun ((show R from r) • x.1) = (show R from r) • f.toFun x.1
    exact map_smul f.toFun (show R from r) x.1)
  map_grading m x hx := f.map_grading m x.1 hx
  map_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun f.map_d x.1)

private lemma isQuasiIso_idemCornerMap {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (f : M ⟶ N)
    (e : A.A) (he0 : e ∈ A.grading 0) (hed : A.d e = 0) (hei : e * e = e)
    (hf : QuasiIso ((forgetToCochainComplex A).map f)) :
    QuasiIso ((forgetToCochainComplex (groundDGA R)).map (idemCornerMap f e he0 hed)) := by
  refine DifferentialGradedModule.quasiIso_of_isQuasiIsomorphism (idemCornerMap f e he0 hed) fun m ↦ ⟨?_, ?_⟩
  · intro y hy hdy
    have hdy' : N.d y.1 = 0 := congrArg Subtype.val hdy
    obtain ⟨x, hx, hdx, z, hz, hdz⟩ :=
      (DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso f hf m).1 y.1 hy hdy'
    have hmem : ∀ {X : DifferentialGradedModule.{0, 0, 0} A} (u : X.M), op e • op e • u = op e • u :=
      fun u ↦ by rw [← mul_smul, ← MulOpposite.op_mul, hei]
    refine ⟨⟨op e • x, hmem x⟩, by change op e • x ∈ M.grading m; simpa using M.smul_mem m 0 x e hx he0,
      Subtype.ext (by change M.d (op e • x) = 0; rw [d_op_idem_smul M he0 hed, hdx, smul_zero]),
      ⟨op e • z, hmem z⟩, by change op e • z ∈ N.grading (m - 1); simpa using N.smul_mem (m - 1) 0 z e hz he0, Subtype.ext ?_⟩
    change N.d (op e • z) = y.1 - f.toFun (op e • x)
    rw [d_op_idem_smul N he0 hed, hdz, smul_sub, y.2, f.map_smul]
  · intro x hx hdx ⟨z, hz, hdz⟩
    obtain ⟨w, hw, hdw⟩ := (DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso f hf m).2
      x.1 hx (congrArg Subtype.val hdx) ⟨z.1, hz, congrArg Subtype.val hdz⟩
    refine ⟨⟨op e • w, by change op e • op e • w = op e • w; rw [← mul_smul, ← MulOpposite.op_mul, hei]⟩,
      by change op e • w ∈ M.grading (m - 1); simpa using M.smul_mem (m - 1) 0 w e hw he0, Subtype.ext ?_⟩
    change M.d (op e • w) = x.1
    rw [d_op_idem_smul M he0 hed, hdw, x.2]

private lemma isQuasiIso_shiftMap {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (f : M ⟶ N) (k : ℤ)
    (hf : QuasiIso ((forgetToCochainComplex A).map f)) :
    QuasiIso ((forgetToCochainComplex A).map (DifferentialGradedModule.shiftMap f k)) := by
  refine DifferentialGradedModule.quasiIso_of_isQuasiIsomorphism (DifferentialGradedModule.shiftMap f k) fun m ↦ ⟨?_, ?_⟩
  · intro y hy hdy
    have hdy' : N.d y = 0 := by
      have h := congrArg (k.negOnePow • ·) hdy
      change k.negOnePow • k.negOnePow • N.d y = k.negOnePow • 0 at h
      rwa [smul_smul, Int.units_mul_self, one_smul, smul_zero] at h
    obtain ⟨x, hx, hdx, z, hz, hdz⟩ :=
      (DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso f hf (m + k)).1 y hy hdy'
    refine ⟨x, hx, by change k.negOnePow • M.d x = 0; rw [hdx, smul_zero],
      k.negOnePow • z,
      by rw [Units.smul_def]; exact zsmul_mem (show z ∈ N.grading (m - 1 + k) from by rwa [show m - 1 + k = m + k - 1 by omega]) _, ?_⟩
    change k.negOnePow • N.d (k.negOnePow • z) = (show N.M from y) - f.toFun x
    rw [Units.smul_def, Units.smul_def, map_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul, hdz]
  · intro x hx hdx ⟨z, hz, hdz⟩
    have hdx' : M.d x = 0 := by
      have h := congrArg (k.negOnePow • ·) hdx
      change k.negOnePow • k.negOnePow • M.d x = k.negOnePow • 0 at h
      rwa [smul_smul, Int.units_mul_self, one_smul, smul_zero] at h
    have hdz' : N.d (k.negOnePow • z) = f.toFun x := by
      change k.negOnePow • N.d z = f.toFun x at hdz
      rw [Units.smul_def, map_zsmul, ← Units.smul_def, hdz]
    obtain ⟨w, hw, hdw⟩ := (DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso f hf (m + k)).2
      x hx hdx' ⟨k.negOnePow • z,
        by rw [Units.smul_def]; exact zsmul_mem (show z ∈ N.grading (m + k - 1) from by rwa [show m + k - 1 = m - 1 + k by omega]) _,
        hdz'⟩
    refine ⟨k.negOnePow • w,
      by rw [Units.smul_def]; exact zsmul_mem (show w ∈ M.grading (m - 1 + k) from by rwa [show m - 1 + k = m + k - 1 by omega]) _, ?_⟩
    change k.negOnePow • M.d (k.negOnePow • w) = x
    rw [Units.smul_def, Units.smul_def, map_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul, hdw]

private def mkDeg0Hom {A : DifferentialGradedAlgebra.{0, 0} R}
    {X Y : DifferentialGradedModule.{0, 0, 0} A}
    (f : X.M →ₗ[R] Y.M) (hgr : ∀ n x, x ∈ X.grading n → f x ∈ Y.grading n)
    (hsmul : ∀ (a : A.A) (x : X.M), f (op a • x) = op a • f x) :
    (dgCategory.{0, 0, 0} A).Hom X Y 0 :=
  ⟨f, (mem_homogeneousMapSubmodule A).mpr ⟨fun n x hx ↦ by simpa [add_zero] using hgr n x hx, hsmul⟩⟩

private lemma dgHom_decompose_apply {A : DifferentialGradedAlgebra.{0, 0} R}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (f : X ⟶ Y) (w : X.M) (m : ℤ) :
    f.toFun (DirectSum.decompose X.grading w m).1 = (DirectSum.decompose Y.grading (f.toFun w) m).1 := by
  induction w using DirectSum.Decomposition.inductionOn X.grading with
  | zero => simp
  | add w₁ w₂ h₁ h₂ => simp only [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, h₁, h₂]
  | @homogeneous p w =>
    rw [DirectSum.decompose_of_mem X.grading w.2,
      DirectSum.decompose_of_mem Y.grading (f.map_grading p w.1 w.2)]
    by_cases hpm : p = m
    · subst hpm; simp
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hpm), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hpm)]; simp

private lemma tensorComp_splitSes {A B : DifferentialGradedAlgebra.{0, 0} R}
    (J : Bimodule A B) {X₁ X₂ X₃ : DifferentialGradedModule.{0, 0, 0} A}
    (i : X₁ ⟶ X₂) (p : X₂ ⟶ X₃)
    (ret : (dgCategory.{0, 0, 0} A).Hom X₂ X₁ 0) (sec : (dgCategory.{0, 0, 0} A).Hom X₃ X₂ 0)
    (hri : ∀ x, ret.val (i.toFun x) = x) (hps : ∀ z, p.toFun (sec.val z) = z)
    (hpi : ∀ x, p.toFun (i.toFun x) = 0) (hsp : ∀ x, i.toFun (ret.val x) + sec.val (p.toFun x) = x) :
    (∀ x, ((tensorCompFunctor J).map p).toFun (((tensorCompFunctor J).map i).toFun x) = 0) ∧
    (∀ {x x'}, ((tensorCompFunctor J).map i).toFun x = ((tensorCompFunctor J).map i).toFun x' → x = x') ∧
    (∀ (m : ℤ) (z : (tensorObj J X₃).M), z ∈ (tensorObj J X₃).grading m →
      ∃ x : (tensorObj J X₂).M, x ∈ (tensorObj J X₂).grading m ∧ ((tensorCompFunctor J).map p).toFun x = z) ∧
    (∀ (m : ℤ) (x : (tensorObj J X₂).M), x ∈ (tensorObj J X₂).grading m →
      ((tensorCompFunctor J).map p).toFun x = 0 →
      ∃ a : (tensorObj J X₁).M, a ∈ (tensorObj J X₁).grading m ∧ ((tensorCompFunctor J).map i).toFun a = x) := by
  let iJ : tensorObj J X₁ ⟶ tensorObj J X₂ := (tensorCompFunctor J).map i
  let pJ : tensorObj J X₂ ⟶ tensorObj J X₃ := (tensorCompFunctor J).map p
  let retJ : (tensorObj J X₂).M →ₗ[R] (tensorObj J X₁).M := ((tensorDGFunctor J).functor.map ret).val
  let secJ : (tensorObj J X₃).M →ₗ[R] (tensorObj J X₂).M := ((tensorDGFunctor J).functor.map sec).val
  have hpiJ : ∀ x, pJ.toFun (iJ.toFun x) = 0 := LinearMap.congr_fun
    (tensorObj_linearMap_ext J X₁ (pJ.toFun.comp iJ.toFun) 0 fun x y ↦ by
      change ((tensorCompFunctor J).map p).toFun (((tensorCompFunctor J).map i).toFun (pureT (J := J) X₁ x y)) = 0
      rw [tensorCompFunctor_map_pure' J i x y, tensorCompFunctor_map_pure' J p (i.toFun x) y, hpi x, map_zero, LinearMap.zero_apply])
  have hriJ : ∀ x, retJ (iJ.toFun x) = x := LinearMap.congr_fun
    (tensorObj_linearMap_ext J X₁ (retJ.comp iJ.toFun) LinearMap.id fun x y ↦ by
      change ((tensorDGFunctor J).functor.map ret).val (((tensorCompFunctor J).map i).toFun (pureT (J := J) X₁ x y)) = pureT (J := J) X₁ x y
      rw [tensorCompFunctor_map_pure' J i x y, (tensorDGFunctor J).map_pure, hri x])
  have hpsJ : ∀ z, pJ.toFun (secJ z) = z := LinearMap.congr_fun
    (tensorObj_linearMap_ext J X₃ (pJ.toFun.comp secJ) LinearMap.id fun z y ↦ by
      change ((tensorCompFunctor J).map p).toFun (((tensorDGFunctor J).functor.map sec).val (pureT (J := J) X₃ z y)) = pureT (J := J) X₃ z y
      rw [show ((tensorDGFunctor J).functor.map sec).val (pureT (J := J) X₃ z y) = pureT (J := J) X₂ (sec.val z) y from
            (tensorDGFunctor J).map_pure _ _ _,
        tensorCompFunctor_map_pure' J p (sec.val z) y, hps z])
  have hspJ : ∀ x, iJ.toFun (retJ x) + secJ (pJ.toFun x) = x := LinearMap.congr_fun
    (tensorObj_linearMap_ext J X₂ (iJ.toFun.comp retJ + secJ.comp pJ.toFun) LinearMap.id fun x y ↦ by
      change (iJ.toFun (retJ (pureT (J := J) X₂ x y)) : (tensorObj J X₂).M) +
        (secJ (pJ.toFun (pureT (J := J) X₂ x y)) : (tensorObj J X₂).M) = pureT (J := J) X₂ x y
      have hr : retJ (pureT (J := J) X₂ x y) = pureT (J := J) X₁ (ret.val x) y := (tensorDGFunctor J).map_pure _ _ _
      have hi : iJ.toFun (pureT (J := J) X₁ (ret.val x) y) = pureT (J := J) X₂ (i.toFun (ret.val x)) y := tensorCompFunctor_map_pure' J i _ y
      have hp : pJ.toFun (pureT (J := J) X₂ x y) = pureT (J := J) X₃ (p.toFun x) y := tensorCompFunctor_map_pure' J p _ y
      have hs : secJ (pureT (J := J) X₃ (p.toFun x) y) = pureT (J := J) X₂ (sec.val (p.toFun x)) y := (tensorDGFunctor J).map_pure _ _ _
      rw [hr, hi, hp, hs, ← LinearMap.add_apply, ← map_add, hsp x])
  refine ⟨hpiJ, fun h ↦ by have := congrArg retJ h; rw [show retJ ((tensorCompFunctor J).map i |>.toFun _) = _ from hriJ _, show retJ ((tensorCompFunctor J).map i |>.toFun _) = _ from hriJ _] at this; exact this,
    fun m z hz ↦ ⟨secJ z, by
      simpa [add_zero] using ((mem_homogeneousMapSubmodule B).mp ((tensorDGFunctor J).functor.map sec).2).1 m z hz,
      hpsJ z⟩,
    fun m x hx hpx ↦ ⟨retJ x, by
      simpa [add_zero] using ((mem_homogeneousMapSubmodule B).mp ((tensorDGFunctor J).functor.map ret).2).1 m x hx,
      by have := hspJ x; change iJ.toFun (retJ x) + secJ ((tensorCompFunctor J).map p |>.toFun x) = x at this; rw [hpx, map_zero, add_zero] at this; exact this⟩⟩

private lemma tensorComp_exhaustion {A B : DifferentialGradedAlgebra.{0, 0} R}
    (J : Bimodule A B) (FM : ℕ → DifferentialGradedModule.{0, 0, 0} A)
    (M : DifferentialGradedModule.{0, 0, 0} A)
    (iM : ∀ r, FM r ⟶ M) (step : ∀ r, FM r ⟶ FM (r + 1))
    (hstep : ∀ r, step r ≫ iM (r + 1) = iM r)
    (ret : ∀ r, (dgCategory.{0, 0, 0} A).Hom M (FM r) 0)
    (hret : ∀ r x, (ret r).val ((iM r).toFun x) = x)
    (hexh : ∀ x : M.M, ∃ r x', (iM r).toFun x' = x) :
    (∀ r {x₁ x₂}, ((tensorCompFunctor J).map (iM r)).toFun x₁ = ((tensorCompFunctor J).map (iM r)).toFun x₂ → x₁ = x₂) ∧
    (∀ (m : ℤ) (x : (tensorObj J M).M), x ∈ (tensorObj J M).grading m →
      ∃ r, ∃ x' : (tensorObj J (FM r)).M, x' ∈ (tensorObj J (FM r)).grading m ∧
        ((tensorCompFunctor J).map (iM r)).toFun x' = x) ∧
    (∀ {r s : ℕ}, r ≤ s → ∀ (m : ℤ) (x : (tensorObj J (FM r)).M), x ∈ (tensorObj J (FM r)).grading m →
      ∃ x' : (tensorObj J (FM s)).M, x' ∈ (tensorObj J (FM s)).grading m ∧
        ((tensorCompFunctor J).map (iM s)).toFun x' = ((tensorCompFunctor J).map (iM r)).toFun x) := by
  have hmono_A : ∀ (r s : ℕ), r ≤ s → ∃ f : FM r ⟶ FM s, f ≫ iM s = iM r := by
    intro r s hrs
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
    clear hrs
    induction d with
    | zero => exact ⟨𝟙 (FM r), Category.id_comp _⟩
    | succ d ih =>
      obtain ⟨f, hf⟩ := ih
      exact ⟨f ≫ step (r + d), by rw [Category.assoc]; change f ≫ step (r + d) ≫ iM (r + d + 1) = iM r; rw [hstep, hf]⟩
  have hmono : ∀ {r s : ℕ}, r ≤ s → ∀ (x : (tensorObj J (FM r)).M),
      ∃ x' : (tensorObj J (FM s)).M,
        ((tensorCompFunctor J).map (iM s)).toFun x' = ((tensorCompFunctor J).map (iM r)).toFun x ∧
        (∀ m, x ∈ (tensorObj J (FM r)).grading m → x' ∈ (tensorObj J (FM s)).grading m) := by
    intro r s hrs x
    obtain ⟨f, hf⟩ := hmono_A r s hrs
    refine ⟨((tensorCompFunctor J).map f).toFun x, ?_, fun m hm ↦ ((tensorCompFunctor J).map f).map_grading m x hm⟩
    have hc := congrArg (tensorCompFunctor J).map hf
    rw [Functor.map_comp] at hc
    exact LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hc) x
  have hexh_raw : ∀ z : (tensorObj J M).M, ∃ r x', ((tensorCompFunctor J).map (iM r)).toFun x' = z := by
    intro z
    have hz : z ∈ pureSpan J M := by rw [pureSpan_eq_top]; exact Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨_, _, x, y, rfl⟩ := hw
      obtain ⟨r, x', hx'⟩ := hexh x.1
      exact ⟨r, pureT (J := J) (FM r) x' y.1, by rw [tensorCompFunctor_map_pure' J (iM r) x' y.1, hx']⟩
    | zero => exact ⟨0, 0, map_zero _⟩
    | add w₁ w₂ _ _ h₁ h₂ =>
      obtain ⟨r₁, x₁, rfl⟩ := h₁; obtain ⟨r₂, x₂, rfl⟩ := h₂
      obtain ⟨x₁', hx₁', _⟩ := hmono (le_max_left r₁ r₂) x₁
      obtain ⟨x₂', hx₂', _⟩ := hmono (le_max_right r₁ r₂) x₂
      exact ⟨max r₁ r₂, x₁' + x₂', by rw [map_add, hx₁', hx₂']⟩
    | smul c w _ hw =>
      obtain ⟨r, x', rfl⟩ := hw
      exact ⟨r, c • x', map_smul _ c x'⟩
  refine ⟨fun r {x₁ x₂} h ↦ ?_, fun m x hx ↦ ?_, fun hrs m x hx ↦ by
      obtain ⟨x', h1, h2⟩ := hmono hrs x; exact ⟨x', h2 m hx, h1⟩⟩
  · have hri : ∀ x, ((tensorDGFunctor J).functor.map (ret r)).val (((tensorCompFunctor J).map (iM r)).toFun x) = x :=
      LinearMap.congr_fun (tensorObj_linearMap_ext J (FM r)
        (((tensorDGFunctor J).functor.map (ret r)).val.comp ((tensorCompFunctor J).map (iM r)).toFun)
        LinearMap.id fun a b ↦ by
          change ((tensorDGFunctor J).functor.map (ret r)).val (((tensorCompFunctor J).map (iM r)).toFun (pureT (J := J) (FM r) a b)) = pureT (J := J) (FM r) a b
          rw [tensorCompFunctor_map_pure' J (iM r) a b, (tensorDGFunctor J).map_pure, hret r a])
    have := congrArg ((tensorDGFunctor J).functor.map (ret r)).val h; rwa [hri, hri] at this
  · obtain ⟨r, x', hx'⟩ := hexh_raw x
    let xm := DirectSum.decompose (tensorObj J (FM r)).grading x' m
    refine ⟨r, xm.1, xm.2, ?_⟩
    have hd := dgHom_decompose_apply ((tensorCompFunctor J).map (iM r)) x' m
    change ((tensorCompFunctor J).map (iM r)).toFun (DirectSum.decompose ((tensorCompFunctor J).obj (FM r)).grading x' m).1 = x
    have hx'm : x ∈ ((tensorCompFunctor J).obj M).grading m := hx
    have hdec : DirectSum.decompose ((tensorCompFunctor J).obj M).grading x = DirectSum.of _ m ⟨x, hx'm⟩ :=
      DirectSum.decompose_of_mem ((tensorCompFunctor J).obj M).grading hx'm
    rw [hd, hx', hdec, DirectSum.of_eq_same]

/-- Degree-0 filtration projection `x ↦ ∑_{k ≤ r} lenProj k x` as a right `S`-linear map. -/
private def extFiltRet {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β ι : Type}
    [Fintype ι] [DecidableEq ι] (BS : GradedVertexBasis S n β) (F : FreeExtData S BS.idem ι)
    (r : ℕ) : (dgCategory.{0, 0, 0} S).Hom
      (restrictScalars (freeExtIncl BS F) (regularModule (freeExtDGA BS F))) (extFiltMod BS F r) 0 :=
  let projL : ExtCarrier BS F →ₗ[R] ExtCarrier BS F := ∑ k ∈ Finset.range (r + 1), lenProj BS F k
  have hsup : ∀ x : ExtCarrier BS F, ∀ w ∈ (projL x).support, extIdxLen w ≤ r := fun x ↦ by
    dsimp only [projL]; rw [LinearMap.coe_sum, Finset.sum_apply]
    exact support_weight_of_sum (wt := fun _ ↦ 0) (P := (· ≤ r)) _ _ fun k hk w hw ↦ by
      have := support_wtProj (fun _ ↦ 0) k x w hw
      have := Finset.mem_range.mp hk; omega
  mkDeg0Hom
    { toFun := fun x ↦ ⟨projL x, hsup x⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add projL _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul projL c _) }
    (fun m x hx ↦ by
      let x' : ExtCarrier BS F := x
      change (∑ k ∈ Finset.range (r + 1), lenProj BS F k) x' ∈ (freeExtDGA BS F).grading m
      rw [LinearMap.coe_sum, Finset.sum_apply]
      exact Submodule.sum_mem _ fun k _ ↦ wtProj_mem_grading (fun _ ↦ 0) k hx)
    (fun s x ↦ Subtype.ext (by
      let x' : ExtCarrier BS F := x
      change (∑ k ∈ Finset.range (r + 1), lenProj BS F k) (freeExtMulLin BS F x' (freeExtOfS BS F s)) =
        freeExtMulLin BS F ((∑ k ∈ Finset.range (r + 1), lenProj BS F k) x') (freeExtOfS BS F s)
      rw [LinearMap.coe_sum, Finset.sum_apply, Finset.sum_apply, map_sum, LinearMap.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ wtProj_mul_ofS (fun _ ↦ 0) k x' s))

private lemma extFiltRet_eq_self {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β ι : Type}
    [Fintype ι] [DecidableEq ι] (BS : GradedVertexBasis S n β) (F : FreeExtData S BS.idem ι)
    (r : ℕ) (x : ExtCarrier BS F) (hx : ∀ w ∈ x.support, extIdxLen w ≤ r) :
    ((extFiltRet BS F r).val x).1 = x := by
  ext w
  change ((∑ k ∈ Finset.range (r + 1), (lenProj BS F k : ExtCarrier BS F →ₗ[R] ExtCarrier BS F)) x) w = x w
  rw [LinearMap.coe_sum, Finset.sum_apply,
    show (∑ k ∈ Finset.range (r + 1), lenProj BS F k x) w = ∑ k ∈ Finset.range (r + 1), (lenProj BS F k x) w from by
      generalize Finset.range (r + 1) = S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]]
  by_cases hxw : x w = 0
  · rw [hxw]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    change (wtProj (fun _ ↦ 0) k x) w = 0
    rw [wtProj_apply_eq]; split_ifs <;> simp [hxw]
  · have hle := hx w (Finsupp.mem_support_iff.mpr hxw)
    rw [Finset.sum_eq_single (extIdxLen w)]
    · rw [wtProj_apply_eq, if_pos rfl]
    · intro k _ hk; rw [wtProj_apply_eq, if_neg (Ne.symm hk)]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) h

private lemma extFilt_splitSes {A : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β ι : Type}
    [Fintype ι] [DecidableEq ι] (BS : GradedVertexBasis A n β) (F : FreeExtData A BS.idem ι)
    {B : DifferentialGradedAlgebra.{0, 0} R} (J : Bimodule A B) (r : ℕ) :
    (∀ x, ((tensorCompFunctor J).map (extFiltProj BS F r)).toFun (((tensorCompFunctor J).map (extFiltIncl BS F r)).toFun x) = 0) ∧
    (∀ {x x'}, ((tensorCompFunctor J).map (extFiltIncl BS F r)).toFun x = ((tensorCompFunctor J).map (extFiltIncl BS F r)).toFun x' → x = x') ∧
    (∀ (m : ℤ) (z : (tensorObj J (extGrMod BS F (r + 1))).M), z ∈ (tensorObj J (extGrMod BS F (r + 1))).grading m →
      ∃ x : (tensorObj J (extFiltMod BS F (r + 1))).M, x ∈ (tensorObj J (extFiltMod BS F (r + 1))).grading m ∧
        ((tensorCompFunctor J).map (extFiltProj BS F r)).toFun x = z) ∧
    (∀ (m : ℤ) (x : (tensorObj J (extFiltMod BS F (r + 1))).M), x ∈ (tensorObj J (extFiltMod BS F (r + 1))).grading m →
      ((tensorCompFunctor J).map (extFiltProj BS F r)).toFun x = 0 →
      ∃ a : (tensorObj J (extFiltMod BS F r)).M, a ∈ (tensorObj J (extFiltMod BS F r)).grading m ∧
        ((tensorCompFunctor J).map (extFiltIncl BS F r)).toFun a = x) := by
  let ret : (dgCategory.{0, 0, 0} A).Hom (extFiltMod BS F (r + 1)) (extFiltMod BS F r) 0 :=
    mkDeg0Hom
      { toFun := fun x ↦ ⟨x.1 - lenProj BS F (r + 1) x.1, fun w hw ↦ Nat.le_of_lt_succ (support_sub_wtProj_lt x.2 w hw)⟩
        map_add' := fun x y ↦ Subtype.ext (by
          change (x.1 + y.1) - lenProj BS F (r + 1) (x.1 + y.1) =
            (x.1 - lenProj BS F (r + 1) x.1) + (y.1 - lenProj BS F (r + 1) y.1)
          rw [map_add]; abel)
        map_smul' := fun c x ↦ Subtype.ext (by
          change (c • x.1) - lenProj BS F (r + 1) (c • x.1) = c • (x.1 - lenProj BS F (r + 1) x.1)
          rw [map_smul, smul_sub]) }
      (fun m x hx ↦ by
        change x.1 - lenProj BS F (r + 1) x.1 ∈ (freeExtDGA BS F).grading m
        exact sub_mem hx (wtProj_mem_grading (fun _ ↦ 0) (r + 1) hx))
      (fun s x ↦ Subtype.ext (by
        change freeExtMulLin BS F x.1 (freeExtOfS BS F s) - wtProj (fun _ ↦ 0) (r + 1) (freeExtMulLin BS F x.1 (freeExtOfS BS F s)) =
          freeExtMulLin BS F (x.1 - wtProj (fun _ ↦ 0) (r + 1) x.1) (freeExtOfS BS F s)
        rw [wtProj_mul_ofS, map_sub, LinearMap.sub_apply]))
  let sec : (dgCategory.{0, 0, 0} A).Hom (extGrMod BS F (r + 1)) (extFiltMod BS F (r + 1)) 0 :=
    mkDeg0Hom
      { toFun := fun z ↦ ⟨z.1, fun w hw ↦ (mem_wtSub_iff.mp z.2 w hw).le⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (fun _ _ hz ↦ hz) (fun _ _ ↦ rfl)
  refine tensorComp_splitSes J (extFiltIncl BS F r) (extFiltProj BS F r) ret sec
    (fun x ↦ Subtype.ext (by
      change x.1 - wtProj (fun _ ↦ 0) (r + 1) x.1 = x.1
      rw [wtProj_eq_zero fun w hw ↦ Nat.ne_of_lt (Nat.lt_succ_of_le (x.2 w hw)), sub_zero]))
    (fun z ↦ Subtype.ext (by change wtProj (fun _ ↦ 0) (r + 1) z.1 = z.1; exact z.2))
    (fun x ↦ Subtype.ext (wtProj_eq_zero fun w hw ↦ Nat.ne_of_lt (Nat.lt_succ_of_le (x.2 w hw))))
    (fun x ↦ Subtype.ext (by change (x.1 - wtProj (fun _ ↦ 0) (r + 1) x.1) + wtProj (fun _ ↦ 0) (r + 1) x.1 = x.1; abel))

private def extFiltZeroIso {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β ι : Type}
    [Fintype ι] [DecidableEq ι] (BS : GradedVertexBasis S n β) (F : FreeExtData S BS.idem ι) :
    extFiltMod BS F 0 ≅ extGrMod BS F 0 where
  hom :=
    { toFun :=
        { toFun := fun x ↦ ⟨x.1, mem_wtSub_iff.mpr fun w hw ↦ Nat.eq_zero_of_le_zero (x.2 w hw)⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hx ↦ hx
      map_d := LinearMap.ext fun x ↦ Subtype.ext
        (wtProj_eq_self (wt := fun _ ↦ 0) (fun w hw ↦ Nat.eq_zero_of_le_zero (support_freeExtD_len_le BS F x.2 w hw))).symm }
  inv :=
    { toFun :=
        { toFun := fun x ↦ ⟨x.1, fun w hw ↦ (mem_wtSub_iff.mp x.2 w hw).le⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hx ↦ hx
      map_d := LinearMap.ext fun x ↦ Subtype.ext
        (wtProj_eq_self (wt := fun _ ↦ 0) (fun w hw ↦ Nat.eq_zero_of_le_zero
          (support_freeExtD_len_le BS F (fun z hz ↦ (mem_wtSub_iff.mp x.2 z hz).le) w hw))) }
  hom_inv_id := rfl
  inv_hom_id := rfl

private lemma leftIdemCut_op_rev_smul {A B : DifferentialGradedAlgebra.{0, 0} R}
    (P : Bimodule A B) (e : B.A) (he0 : e ∈ B.grading 0) (hei : e * e = e) (hed : B.d e = 0)
    {m q : ℤ} {a : A.A} (ha : a ∈ A.grading m)
    {y : (leftIdemCut P e he0 hei hed).M} (hy : y ∈ (leftIdemCut P e he0 hei hed).grading q) :
    (op (rev A a) • y).1 = ((m * q).negOnePow : ℤ) • lact P a y.1 := by
  change tensorActionApply A B P (GradedTensorProduct.includeLeft (oppAlgebra A).grading B.grading (rev A a)) y.1 = _
  rw [tensorActionApply_includeLeft A B P ⟨rev A a, (rev_mem A m a).mpr ha⟩ ⟨y.1, hy⟩, Units.smul_def]
  congr 1
  change leftActionTotal A B P.rightModule P.leftAction.val ((rev A).symm (rev A a)) y.1 = _
  rw [LinearEquiv.symm_apply_apply]

private lemma lact_unflipMod_leftIdemCut {A B : DifferentialGradedAlgebra.{0, 0} R}
    (P : Bimodule A B) (e : B.A) (he0 : e ∈ B.grading 0) (hei : e * e = e) (hed : B.d e = 0)
    (a : A.A) (y : (leftIdemCut P e he0 hei hed).M) :
    (lact (unflipMod (leftIdemCut P e he0 hei hed)) a y).1 = lact P a y.1 := by
  let Y := leftIdemCut P e he0 hei hed
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero =>
    change (lact (unflipMod Y) 0 y).1 = lact P 0 y.1
    rw [show lact (unflipMod Y) 0 y = 0 from by simp only [lact, map_zero, LinearMap.zero_apply],
      show lact P 0 y.1 = 0 from by simp only [lact, map_zero, LinearMap.zero_apply]]; rfl
  | add a₁ a₂ h₁ h₂ =>
    change (lact (unflipMod Y) (a₁ + a₂) y).1 = _
    have l1 : lact (unflipMod Y) (a₁ + a₂) y = lact (unflipMod Y) a₁ y + lact (unflipMod Y) a₂ y := by
      simp only [lact, map_add, LinearMap.add_apply]
    have l2 : lact P (a₁ + a₂) y.1 = lact P a₁ y.1 + lact P a₂ y.1 := by
      simp only [lact, map_add, LinearMap.add_apply]
    rw [l1, l2]; exact congrArg₂ (· + ·) h₁ h₂
  | @homogeneous m a =>
    induction y using DirectSum.Decomposition.inductionOn Y.grading with
    | zero =>
      change (lact (unflipMod Y) a.1 0).1 = lact P a.1 0
      rw [map_zero, map_zero]; rfl
    | add y₁ y₂ h₁ h₂ =>
      rw [map_add]; change (lact (unflipMod Y) a.1 y₁).1 + (lact (unflipMod Y) a.1 y₂).1 = lact P a.1 (y₁.1 + y₂.1)
      rw [map_add, h₁, h₂]
    | @homogeneous q y =>
      rw [show (lact (unflipMod Y) a.1 y.1) =
          oppLeftActionRingHom Y ((AntiHom.doubleRev A).toAlgebraHom a.1) y.1 from by
        rw [lact_eq_v (unflipMod Y) a y, Bimodule.restrictLeft_action]
        exact flip_leftAction Y ((AntiHom.doubleRev A).gradingMap m a) y,
        oppLeftActionRingHom_apply_mem Y ((AntiHom.doubleRev A).map_grading m a.1 a.2) y.2]
      change (((m * q).negOnePow : ℤ) : R) • (op ((rev (oppAlgebra A)).symm (rev (oppAlgebra A) (rev A a.1))) • y.1).1 = _
      rw [LinearEquiv.symm_apply_apply, leftIdemCut_op_rev_smul P e he0 hei hed a.2 y.2,
        Int.cast_smul_eq_zsmul R, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]

/-- Strict `groundDGA R`-module isomorphism `W ⊗_A unflipMod (leftIdemCut P e) ≅ idemCorner (W ⊗_A P) e`. -/
private def unflipCornerIso {A B : DifferentialGradedAlgebra.{0, 0} R}
    (W : DifferentialGradedModule.{0, 0, 0} A) (P : Bimodule A B)
    (e : B.A) (he0 : e ∈ B.grading 0) (hei : e * e = e) (hed : B.d e = 0) :
    tensorObj (unflipMod (leftIdemCut P e he0 hei hed)) W ≅
      idemCorner (tensorObj P W) e he0 hed := by
  let Y := leftIdemCut P e he0 hei hed
  let bil : BalancedBilinearMap W (unflipMod Y) (idemCorner (tensorObj P W) e he0 hed) :=
    { toLinearMap :=
        { toFun := fun w ↦
            { toFun := fun y ↦ ⟨pureT (J := P) W w y.1, by
                change op e • pureT (J := P) W w y.1 = pureT (J := P) W w y.1
                rw [← (tensorPure P W).map_right w y.1 e, y.2]⟩
              map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
              map_smul' := fun c _ ↦ Subtype.ext (map_smul _ c _) }
          map_add' := fun _ _ ↦ LinearMap.ext fun y ↦ Subtype.ext (by
            change pureT (J := P) W (_ + _) y.1 = pureT (J := P) W _ y.1 + pureT (J := P) W _ y.1
            rw [map_add, LinearMap.add_apply])
          map_smul' := fun c _ ↦ LinearMap.ext fun y ↦ Subtype.ext (by
            change pureT (J := P) W (c • _) y.1 = c • pureT (J := P) W _ y.1
            rw [map_smul, LinearMap.smul_apply]) }
      map_grading := fun p q w y ↦ (tensorPure P W).map_grading p q w ⟨y.1.1, y.2⟩
      map_d := fun p w y ↦ Subtype.ext ((tensorPure P W).map_d p w y.1)
      balance := fun p q m w y a ↦ Subtype.ext (by
        have ha : (((unflipMod Y).leftAction.val.action m a).v q (q + m) (by omega) y).1 =
            lact (unflipMod Y) a.1 y.1 := (lact_eq_v (unflipMod Y) a y).symm
        change pureT (J := P) W (op a.1 • w.1) y.1.1 = pureT (J := P) W w.1 _
        rw [ha, lact_unflipMod_leftIdemCut P e he0 hei hed a.1 y.1]
        exact pureT_balance_any P W w.1 a.1 y.1.1)
      map_right := fun w y r ↦ Subtype.ext (by
        letI := (unflipMod Y).rightModule.rmodule
        have hr : r = (show R from r) • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
        change pureT (J := P) W w (op r • y).1 = (show R from r) • pureT (J := P) W w y.1
        rw [op_smul_eq_smul_of_smul_one (unflipMod Y).rightModule hr y]; exact map_smul _ (show R from r) _) }
  let hom := descBalanced bil
  let eRR := tensorRegularRightIso (baseHom B) P.rightModule
  let eRRv : (tensorObj (regularRight (baseHom B)) P.rightModule).M →ₗ[R] P.rightModule.M :=
    { toFun := fun t ↦ eRR.hom.toFun t, map_add' := fun _ _ ↦ map_add eRR.hom.toFun _ _, map_smul' := fun _ _ ↦ map_smul eRR.hom.toFun _ _ }
  let projP : compTensor P (regularRight (baseHom B)) ⟶ unflipMod Y :=
    { rightHom :=
        { toFun :=
            { toFun := fun t ↦ ⟨op e • eRRv t, by change op e • op e • eRRv t = _; rw [← mul_smul, ← MulOpposite.op_mul, hei]⟩
              map_add' := fun t₁ t₂ ↦ Subtype.ext (by change op e • eRRv (t₁ + t₂) = op e • eRRv t₁ + op e • eRRv t₂; rw [map_add, smul_add])
              map_smul' := fun c t ↦ Subtype.ext (by change op e • eRRv (c • t) = c • (op e • eRRv t); rw [map_smul, smul_comm]) }
          map_smul := fun t r ↦ Subtype.ext (by
            letI := (unflipMod Y).rightModule.rmodule
            letI := (compTensor P (regularRight (baseHom B))).rightModule.rmodule
            letI := (tensorObj (regularRight (baseHom B)) P.rightModule).rmodule
            have hr : r = (show R from r) • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            have h1 : op r • t = (show R from r) • t := op_smul_eq_smul_of_smul_one _ hr t
            rw [h1, map_smul, smul_comm (op e) (show R from r),
              op_smul_eq_smul_of_smul_one (unflipMod Y).rightModule hr]; rfl)
          map_grading := fun m t ht ↦ by
            change op e • eRRv t ∈ P.rightModule.grading m
            simpa [add_zero] using P.rightModule.smul_mem m 0 (eRRv t) e (eRR.hom.map_grading m t ht) he0
          map_d := LinearMap.ext fun t ↦ Subtype.ext (by
            change op e • eRRv ((tensorObj (regularRight (baseHom B)) P.rightModule).d t) = P.rightModule.d (op e • eRRv t)
            rw [d_op_idem_smul P.rightModule he0 hed, show eRRv _ = P.rightModule.d (eRRv t) from LinearMap.congr_fun eRR.hom.map_d t]) }
      map_left := fun m p a t ↦ Subtype.ext (by
        rw [← lact_eq_v (compTensor P (regularRight (baseHom B))) a t,
          ← lact_eq_v (unflipMod Y) a _, lact_unflipMod_leftIdemCut P e he0 hei hed a.1]
        have heRR_l : ∀ u : (tensorObj (regularRight (baseHom B)) P.rightModule).M,
            eRR.hom.toFun (lact (compTensor P (regularRight (baseHom B))) a.1 u) = lact P a.1 (eRR.hom.toFun u) :=
          LinearMap.congr_fun (tensorObj_linearMap_ext (regularRight (baseHom B)) P.rightModule
            (eRR.hom.toFun.comp (lact (compTensor P (regularRight (baseHom B))) a.1))
            ((lact P a.1).comp eRR.hom.toFun) fun p' s' ↦ by
              change eRR.hom.toFun (leftActionTotal A (degreeZero R R)
                (compTensor P (regularRight (baseHom B))).rightModule
                (compTensor P (regularRight (baseHom B))).leftAction.val a.1
                ((tensorPure (regularRight (baseHom B)) P.rightModule).toLinearMap p' s')) = _
              rw [compTensor_leftActionTotal_tensorPure P (regularRight (baseHom B)) a p' s']
              change eRR.hom.toFun (pureT (J := regularRight (baseHom B)) P.rightModule (lact P a.1 p') s') =
                lact P a.1 (eRR.hom.toFun (pureT (J := regularRight (baseHom B)) P.rightModule p' s'))
              rw [tensorRegularRightIso_hom_pure, tensorRegularRightIso_hom_pure]
              exact (lact_op_smul P a.1 s' p').symm)
        change op e • eRRv (lact (compTensor P (regularRight (baseHom B))) a.1 t.1) = lact P a.1 (op e • eRRv t.1)
        rw [show eRRv (lact (compTensor P (regularRight (baseHom B))) a.1 t.1) = lact P a.1 (eRRv t.1) from heRR_l t.1]
        exact (lact_op_smul P a.1 e _).symm) }
  let retFull : restrictScalars (baseHom B) (tensorObj P W) ⟶ tensorObj (unflipMod Y) W :=
    (tensorRegularRightIso (baseHom B) (tensorObj P W)).inv ≫
      (assocIso P (regularRight (baseHom B)) W).inv ≫
      tensorHomOfBimoduleHom projP W
  have hret_pure : ∀ (w : W.M) (p : P.rightModule.M),
      retFull.toFun (pureT (J := P) W w p) =
        pureT (J := unflipMod Y) W w ⟨op e • p, by change op e • op e • p = _; rw [← mul_smul, ← MulOpposite.op_mul, hei]⟩ := by
    intro w p
    have hinv_rr : (tensorRegularRightIso (baseHom B) (tensorObj P W)).inv.toFun (pureT (J := P) W w p) =
        pureT (J := regularRight (baseHom B)) (tensorObj P W) (pureT (J := P) W w p) (1 : B.A) := by
      let u0 : (tensorObj P W).M := pureT (J := P) W w p
      apply (show Function.Injective (tensorRegularRightIso (baseHom B) (tensorObj P W)).hom.toFun from fun u v huv ↦ by
        have h1 : ∀ t, (tensorRegularRightIso (baseHom B) (tensorObj P W)).inv.toFun
            ((tensorRegularRightIso (baseHom B) (tensorObj P W)).hom.toFun t) = t := fun t ↦
          LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (tensorRegularRightIso (baseHom B) (tensorObj P W)).hom_inv_id) t
        have := congrArg (tensorRegularRightIso (baseHom B) (tensorObj P W)).inv.toFun huv; rwa [h1, h1] at this)
      have hhi := LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (tensorRegularRightIso (baseHom B) (tensorObj P W)).inv_hom_id) u0
      exact hhi.trans (by
        rw [show (tensorRegularRightIso (baseHom B) (tensorObj P W)).hom.toFun
              (pureT (J := regularRight (baseHom B)) (tensorObj P W) u0 (1 : B.A)) = op (1 : B.A) • u0 from
            tensorRegularRightIso_hom_pure (baseHom B) (tensorObj P W) u0 1,
          MulOpposite.op_one, one_smul]; rfl)
    change (tensorHomOfBimoduleHom projP W).toFun ((assocIso P (regularRight (baseHom B)) W).inv.toFun
      ((tensorRegularRightIso (baseHom B) (tensorObj P W)).inv.toFun (pureT (J := P) W w p))) = _
    rw [hinv_rr, show (assocIso P (regularRight (baseHom B)) W).inv.toFun _ =
        pureT (J := compTensor P (regularRight (baseHom B))) W w (pureT (J := regularRight (baseHom B)) P.rightModule p (1 : B.A)) from
        assocInverse_pure P (regularRight (baseHom B)) W w p (1 : B.A),
      tensorHomOfBimoduleHom_pure]
    congr 1; apply Subtype.ext
    change op e • eRRv (pureT (J := regularRight (baseHom B)) P.rightModule p (1 : B.A)) = op e • p
    rw [show eRRv (pureT (J := regularRight (baseHom B)) P.rightModule p (1 : B.A)) = op (1 : B.A) • p from
          tensorRegularRightIso_hom_pure (baseHom B) P.rightModule p 1,
      MulOpposite.op_one, one_smul]
  refine dgIsoOfInv hom (retFull.toFun.comp (idemCornerSub (tensorObj P W) e).subtype) ?_ ?_
    (fun m z hz ↦ retFull.map_grading m z.1 hz)
  · intro t
    exact LinearMap.congr_fun (tensorObj_linearMap_ext (unflipMod Y) W
      ((retFull.toFun.comp (idemCornerSub (tensorObj P W) e).subtype).comp hom.toFun) LinearMap.id fun w y ↦ by
        change retFull.toFun (hom.toFun (pureT (J := unflipMod Y) W w y)).1 = pureT (J := unflipMod Y) W w y
        dsimp only [hom]; rw [descBalanced_pure]
        change retFull.toFun (pureT (J := P) W w y.1) = _
        rw [hret_pure]; congr 1; exact Subtype.ext y.2) t
  · intro z
    apply Subtype.ext
    have hproj : ∀ u : (tensorObj P W).M, (hom.toFun (retFull.toFun u)).1 = op e • u :=
      LinearMap.congr_fun (tensorObj_linearMap_ext P W
        ((idemCornerSub (tensorObj P W) e).subtype.comp (hom.toFun.comp retFull.toFun))
        { toFun := fun u ↦ op e • u, map_add' := smul_add _, map_smul' := fun c u ↦ smul_comm _ c u } fun w p ↦ by
          change (hom.toFun (retFull.toFun (pureT (J := P) W w p))).1 = op e • pureT (J := P) W w p
          rw [hret_pure]; dsimp only [hom]; rw [descBalanced_pure]
          exact (tensorPure P W).map_right w p e)
    exact (hproj z.1).trans z.2

/-- Tensoring with a left idempotent cut is the corresponding corner of the tensor product; on pure
tensors the comparison forgets the cut. -/
theorem exists_tensorCutIso {A B : DifferentialGradedAlgebra.{0, 0} R}
    (W : DifferentialGradedModule.{0, 0, 0} A) (P : Bimodule A B)
    (e : B.A) (he0 : e ∈ B.grading 0) (hei : e * e = e) (hed : B.d e = 0) :
    ∃ i : tensorObj (restrictLeft (AntiHom.doubleRev A) (flip (leftIdemCut P e he0 hei hed))) W ≅
        idemCorner (tensorObj P W) e he0 hed,
      ∀ (w : W.M) (y : (leftIdemCut P e he0 hei hed).M),
        (i.hom.toFun ((tensorPure (restrictLeft (AntiHom.doubleRev A)
          (flip (leftIdemCut P e he0 hei hed))) W).toLinearMap w y)).1 =
          (tensorPure P W).toLinearMap w y.1 :=
  ⟨unflipCornerIso W P e he0 hei hed, fun w y ↦ by
    change ((unflipCornerIso W P e he0 hei hed).hom.toFun
      (pureT (J := unflipMod (leftIdemCut P e he0 hei hed)) W w y)).1 = _
    dsimp only [unflipCornerIso, dgIsoOfInv]
    rw [descBalanced_pure]; rfl⟩

private lemma tensorRegOppUnflipIso_hom_pure {A B : DifferentialGradedAlgebra.{0, 0} R}
    (φ : A.Hom B) (Y : DifferentialGradedModule.{0, 0, 0} (oppAlgebra A))
    {p q : ℤ} {x : B.A} (hx : x ∈ B.grading p) {y : Y.M} (hy : y ∈ Y.grading q) :
    (tensorRegOppUnflipIso φ Y).hom.toFun (pureT (J := regular (oppHom φ)) Y y (rev B x)) =
      (((q * p).negOnePow : ℤ) : R) •
        pureT (J := unflipMod Y) (restrictScalars φ (regularModule B)) x y := by
  let ψ := baseHom (oppAlgebra B)
  let N₁ := regular (oppHom φ)
  let N₂ := regularRight ψ
  have hinv_rr : (tensorRegularRightIso ψ (tensorObj N₁ Y)).inv.toFun (pureT (J := N₁) Y y (rev B x)) =
      pureT (J := N₂) (tensorObj N₁ Y) (pureT (J := N₁) Y y (rev B x)) (1 : (oppAlgebra B).A) := by
    let u0 : (tensorObj N₁ Y).M := pureT (J := N₁) Y y (show N₁.rightModule.M from rev B x)
    apply (show Function.Injective (tensorRegularRightIso ψ (tensorObj N₁ Y)).hom.toFun from fun u v huv ↦ by
      have h1 : ∀ t, (tensorRegularRightIso ψ (tensorObj N₁ Y)).inv.toFun
          ((tensorRegularRightIso ψ (tensorObj N₁ Y)).hom.toFun t) = t := fun t ↦
        LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (tensorRegularRightIso ψ (tensorObj N₁ Y)).hom_inv_id) t
      have := congrArg (tensorRegularRightIso ψ (tensorObj N₁ Y)).inv.toFun huv; rwa [h1, h1] at this)
    have hhi := LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (tensorRegularRightIso ψ (tensorObj N₁ Y)).inv_hom_id) u0
    exact hhi.trans (by
      rw [show (tensorRegularRightIso ψ (tensorObj N₁ Y)).hom.toFun
            (pureT (J := N₂) (tensorObj N₁ Y) u0 (1 : (oppAlgebra B).A)) = op (1 : (oppAlgebra B).A) • u0 from
          tensorRegularRightIso_hom_pure ψ (tensorObj N₁ Y) u0 1,
        MulOpposite.op_one, one_smul]; rfl)
  dsimp only [tensorRegOppUnflipIso, Iso.trans_hom, Iso.symm_hom]
  change (tensorUnflipModIso (restrictScalars φ (regularModule B)) Y).hom.toFun
      ((tensorHomOfBimoduleHom (regOppFlipBimIso φ).hom Y).toFun
        ((assocIso N₁ N₂ Y).inv.toFun ((tensorRegularRightIso ψ (tensorObj N₁ Y)).inv.toFun
          (pureT (J := N₁) Y y (rev B x))))) = _
  rw [hinv_rr, show (assocIso N₁ N₂ Y).inv.toFun _ =
      pureT (J := compTensor N₁ N₂) Y y (pureT (J := N₂) N₁.rightModule (rev B x) (1 : (oppAlgebra B).A)) from
      assocInverse_pure N₁ N₂ Y y (rev B x) (1 : (oppAlgebra B).A),
    tensorHomOfBimoduleHom_pure]
  have hflip : (regOppFlipBimIso φ).hom.rightHom.toFun
      (pureT (J := N₂) N₁.rightModule (rev B x) (1 : (oppAlgebra B).A)) = x := by
    change (rev B).symm ((tensorRegularRightIso ψ N₁.rightModule).hom.toFun
      (pureT (J := N₂) N₁.rightModule (rev B x) (1 : (oppAlgebra B).A))) = x
    rw [tensorRegularRightIso_hom_pure, MulOpposite.op_one, one_smul, LinearEquiv.symm_apply_apply]
  rw [show (regOppFlipBimIso φ).hom.rightHom.toFun _ = x from hflip]
  exact tensorUnflipModIso_hom_pure (restrictScalars φ (regularModule B)) Y hy hx

set_option maxHeartbeats 800000 in
/-- Generic `leftIdemCut` transfer: for any closed degree-`0` idempotent `eC ∈ S_U`,
`T_Vᵒᵖ ⊗^L_{S_Vᵒᵖ} (P · eC) ≅ (M_B · ι_U(eC))` in `D(T_Vᵒᵖ)`. -/
private theorem freeExtTwist_leftIdemCut_iso
    {S_V S_U : DifferentialGradedAlgebra.{0, 0} R}
    {n_V n_U : ℕ} {β_V β_U ι_V ι_U : Type}
    [Fintype ι_V] [DecidableEq ι_V] [Fintype ι_U] [DecidableEq ι_U]
    (BS_V : GradedVertexBasis S_V n_V β_V) (F_V : FreeExtData S_V BS_V.idem ι_V)
    (BS_U : GradedVertexBasis S_U n_U β_U) (F_U : FreeExtData S_U BS_U.idem ι_U)
    {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data S_U α) (ρ₀ : S_V.Hom (TwistEnd.dga T))
    (ρ : (freeExtDGA BS_V F_V).Hom (TwistEnd.dga (TwistCol.push (freeExtIncl BS_U F_U) T)))
    (hρ_base : ∀ (s : S_V.A) (j i : α),
      TwistEnd.val (TwistCol.push (freeExtIncl BS_U F_U) T) (ρ.toAlgebraHom (freeExtOfS BS_V F_V s)) j i =
        freeExtOfS BS_U F_U (TwistEnd.val T (ρ₀.toAlgebraHom s) j i))
    (hρ_len : ∀ {r : ℕ} {x : (freeExtDGA BS_V F_V).A}, (∀ w ∈ x.support, extIdxLen w ≤ r) →
      ∀ j i, ∀ w ∈ (TwistEnd.val (TwistCol.push (freeExtIncl BS_U F_U) T) (ρ.toAlgebraHom x) j i).support,
        extIdxLen w ≤ r)
    (hS_V : kProj (groundDGA R) (restrictScalars (baseHom S_V) (regularModule S_V)))
    (hS_U : kProj (groundDGA R) (restrictScalars (baseHom S_U) (regularModule S_U)))
    (wt_V : ι_V → ℕ) (hwt_V : ∀ j i, F_V.K.δ j i ≠ 0 → wt_V j < wt_V i)
    (wt_U : ι_U → ℕ) (hwt_U : ∀ j i, F_U.K.δ j i ≠ 0 → wt_U j < wt_U i)
    (w_T : α → ℕ) (hw_T : ∀ j i, T.δ j i ≠ 0 → w_T j < w_T i)
    [IsIso (adjD (TwistEnd.bimodule T ρ₀)).counit]
    (hgr1 : QuasiIso ((forgetToCochainComplex S_V).map
      (freeExtTwistGrMap BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len 1)))
    (eC : S_U.A) (he0 : eC ∈ S_U.grading 0) (hei : eC * eC = eC) (hed : S_U.d eC = 0) :
    let ι_V' := freeExtIncl BS_V F_V
    let ι_U' := freeExtIncl BS_U F_U
    let eB := ι_U'.toAlgebraHom eC
    Nonempty ((derivedTensorFunctor (regular (oppHom ι_V'))).obj
        ((toDerivedCategory' (oppAlgebra S_V)).obj (leftIdemCut (TwistEnd.bimodule T ρ₀) eC he0 hei hed)) ≅
      (toDerivedCategory' (oppAlgebra (freeExtDGA BS_V F_V))).obj
        (leftIdemCut (TwistEnd.bimodule (TwistCol.push ι_U' T) ρ) eB
          (ι_U'.map_grading 0 eC he0) (by rw [← map_mul, hei]) (by rw [← ι_U'.map_d, hed, map_zero]))) := by
  let T_V := freeExtDGA BS_V F_V
  let T_U := freeExtDGA BS_U F_U
  let ι_V' := freeExtIncl BS_V F_V
  let ι_U' := freeExtIncl BS_U F_U
  let Tp := TwistCol.push ι_U' T
  let P := TwistEnd.bimodule T ρ₀
  let M_B := TwistEnd.bimodule Tp ρ
  let eB := ι_U'.toAlgebraHom eC
  have heB0 : eB ∈ T_U.grading 0 := ι_U'.map_grading 0 eC he0
  have heBi : eB * eB = eB := by rw [← map_mul, hei]
  have heBd : T_U.d eB = 0 := by rw [← ι_U'.map_d, hed, map_zero]
  let YC := leftIdemCut P eC he0 hei hed
  let YB := leftIdemCut M_B eB heB0 heBi heBd
  let pushCol : TwistCol.module T ⟶ restrictScalars ι_U' (TwistCol.module Tp) :=
    { toFun :=
        { toFun := fun y ↦ ⟨fun j ↦ freeExtOfS BS_U F_U (TwistCol.ent T y j), fun j ↦ by
            change freeExtMulLin BS_U F_U (freeExtOfS BS_U F_U (T.f j)) (freeExtOfS BS_U F_U (TwistCol.ent T y j)) = _
            rw [freeExtMulLin_ofS, freeExtMulLeftS_ofS, TwistCol.f_ent]⟩
          map_add' := fun _ _ ↦ TwistCol.ent_ext Tp (funext fun _ ↦ map_add _ _ _)
          map_smul' := fun _ _ ↦ TwistCol.ent_ext Tp (funext fun _ ↦ map_smul _ _ _) }
      map_smul := fun y s ↦ TwistCol.ent_ext Tp (funext fun j ↦ by
        change freeExtOfS BS_U F_U (TwistCol.ent T y j * s) =
          freeExtMulLin BS_U F_U (freeExtOfS BS_U F_U (TwistCol.ent T y j)) (freeExtOfS BS_U F_U s)
        rw [freeExtMulLin_ofS, freeExtMulLeftS_ofS])
      map_grading := fun m y hy j ↦ freeExtOfS_mem (hy j)
      map_d := LinearMap.ext fun y ↦ TwistCol.ent_ext Tp (funext fun j ↦ by
        change freeExtOfS BS_U F_U (TwistCol.ent T ((TwistCol.module T).d y) j) =
          TwistCol.ent Tp ((TwistCol.module Tp).d (⟨fun l ↦ freeExtOfS BS_U F_U (TwistCol.ent T y l), _⟩ : (TwistCol.module Tp).M)) j
        rw [TwistCol.ent_d T y j, TwistCol.ent_d Tp _ j, map_add, map_sum, map_zsmul]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ (freeExtMulLin_ofS _ _ |>.trans (freeExtMulLeftS_ofS _ _)).symm
        · exact congrArg _ (freeExtD_ofS BS_U F_U _).symm) }
  have hη_smul : ∀ (s : S_V.A) (y : (TwistCol.module T).M),
      pushCol.toFun (lact P s y) = lact M_B (ι_V'.toAlgebraHom s) (pushCol.toFun y) := fun s y ↦ by
    rw [lact_twistEnd_eq_mulVec T ρ₀ s y, lact_twistEnd_eq_mulVec Tp ρ (ι_V'.toAlgebraHom s) (pushCol.toFun y)]
    refine TwistCol.ent_ext Tp (funext fun j ↦ ?_)
    change freeExtOfS BS_U F_U (∑ i, TwistEnd.val T (ρ₀.toAlgebraHom s) j i * TwistCol.ent T y i) =
      ∑ i, freeExtMulLin BS_U F_U (TwistEnd.val Tp (ρ.toAlgebraHom (freeExtOfS BS_V F_V s)) j i)
        (freeExtOfS BS_U F_U (TwistCol.ent T y i))
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ by
      rw [hρ_base s j i, freeExtMulLin_ofS, freeExtMulLeftS_ofS]
  let pushV : (TwistCol.module T).M →ₗ[R] (TwistCol.module Tp).M :=
    { toFun := fun y ↦ pushCol.toFun y, map_add' := fun _ _ ↦ map_add pushCol.toFun _ _, map_smul' := fun _ _ ↦ map_smul pushCol.toFun _ _ }
  let toYB (y : YC.M) : YB.M := ⟨pushV y.1, by
    change op eB • pushV y.1 = pushV y.1
    rw [show op eB • pushV y.1 = pushV (op eC • y.1) from (pushCol.map_smul y.1 eC).symm, y.2]⟩
  let η : YC ⟶ restrictScalars (oppHom ι_V') YB :=
    { toFun :=
        { toFun := toYB
          map_add' := fun _ _ ↦ Subtype.ext (map_add pushV _ _)
          map_smul' := fun c _ ↦ Subtype.ext (map_smul pushV c _) }
      map_smul := fun y a ↦ by
        induction y using DirectSum.Decomposition.inductionOn YC.grading with
        | zero => simp [smul_zero, map_zero]
        | add y₁ y₂ h₁ h₂ =>
          have h1 : toYB (op a • y₁) = op ((oppHom ι_V').toAlgebraHom a) • toYB y₁ := h₁
          have h2 : toYB (op a • y₂) = op ((oppHom ι_V').toAlgebraHom a) • toYB y₂ := h₂
          have hadd : ∀ u v, toYB (u + v) = toYB u + toYB v := fun _ _ ↦ Subtype.ext (map_add pushV _ _)
          change toYB (op a • (y₁ + y₂)) = op ((oppHom ι_V').toAlgebraHom a) • toYB (y₁ + y₂)
          rw [smul_add, hadd, h1, h2, hadd, smul_add]
        | @homogeneous q y =>
          induction a using DirectSum.Decomposition.inductionOn (oppAlgebra S_V).grading with
          | zero => simp [MulOpposite.op_zero, zero_smul, map_zero]
          | add a₁ a₂ h₁ h₂ =>
            have h1 : toYB (op a₁ • y.1) = op ((oppHom ι_V').toAlgebraHom a₁) • toYB y.1 := h₁
            have h2 : toYB (op a₂ • y.1) = op ((oppHom ι_V').toAlgebraHom a₂) • toYB y.1 := h₂
            have hadd : ∀ u v, toYB (u + v) = toYB u + toYB v := fun _ _ ↦ Subtype.ext (map_add pushV _ _)
            change toYB (op (a₁ + a₂) • y.1) = op ((oppHom ι_V').toAlgebraHom (a₁ + a₂)) • toYB y.1
            rw [MulOpposite.op_add, add_smul, hadd, h1, h2, map_add, MulOpposite.op_add, add_smul]
          | @homogeneous m a =>
            have haS : (rev S_V).symm a.1 ∈ S_V.grading m := ((opposite R S_V).mem_grading_iff m a.1).1 a.2
            have ha_eq : a.1 = rev S_V ((rev S_V).symm a.1) := ((rev S_V).apply_symm_apply a.1).symm
            apply Subtype.ext
            change pushCol.toFun (op a.1 • y.1).1 = (op ((oppHom ι_V').toAlgebraHom a.1) • toYB y.1).1
            rw [ha_eq, leftIdemCut_op_rev_smul P eC he0 hei hed haS y.2, map_zsmul, hη_smul,
              show (oppHom ι_V').toAlgebraHom (rev S_V ((rev S_V).symm a.1)) =
                rev T_V (ι_V'.toAlgebraHom ((rev S_V).symm a.1)) from by
                change (opposite R T_V).equiv.symm (ι_V'.toAlgebraHom ((opposite R S_V).equiv ((opposite R S_V).equiv.symm ((rev S_V).symm a.1)))) = _
                rw [LinearEquiv.apply_symm_apply],
              leftIdemCut_op_rev_smul M_B eB heB0 heBi heBd (ι_V'.map_grading m _ haS)
                (pushCol.map_grading q y.1.1 y.2)]; rfl
      map_grading := fun m y hy ↦ pushCol.map_grading m y.1 hy
      map_d := LinearMap.ext fun y ↦ Subtype.ext (LinearMap.congr_fun pushCol.map_d y.1) }
  let ηV : YC.M →ₗ[R] YB.M :=
    { toFun := fun y ↦ η.toFun y, map_add' := fun _ _ ↦ map_add η.toFun _ _, map_smul' := fun _ _ ↦ map_smul η.toFun _ _ }
  let αMap : tensorObj (regular (oppHom ι_V')) YC ⟶ YB :=
    descBalanced
      { toLinearMap :=
          { toFun := fun y ↦
              { toFun := fun b ↦ op (show (oppAlgebra T_V).A from b) • ηV y
                map_add' := fun _ _ ↦ by rw [MulOpposite.op_add, add_smul]
                map_smul' := fun c _ ↦ by rw [MulOpposite.op_smul, smul_assoc]; rfl }
            map_add' := fun y₁ y₂ ↦ LinearMap.ext fun b ↦ by
              let b' : (oppAlgebra T_V).A := b
              change op b' • ηV (y₁ + y₂) = op b' • ηV y₁ + op b' • ηV y₂
              rw [map_add, smul_add]
            map_smul' := fun c y₁ ↦ LinearMap.ext fun b ↦ by
              let b' : (oppAlgebra T_V).A := b
              change op b' • ηV (c • y₁) = c • (op b' • ηV y₁)
              rw [map_smul, smul_comm] }
        map_grading := fun p q y b ↦ YB.smul_mem p q (ηV y.1) b.1 (η.map_grading p y.1 y.2) b.2
        map_d := fun p y b ↦ by
          let b' : (oppAlgebra T_V).A := b
          change YB.d (op b' • ηV y.1) = op b' • ηV (YC.d y.1) + (p.negOnePow : ℤ) • (op ((oppAlgebra T_V).d b') • ηV y.1)
          induction b' using DirectSum.Decomposition.inductionOn (oppAlgebra T_V).grading with
          | zero => simp [MulOpposite.op_zero, zero_smul, map_zero]
          | add b₁ b₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, smul_add, h₁, h₂]; abel
          | @homogeneous q b =>
            rw [YB.leibniz p q (ηV y.1) b.1 (η.map_grading p y.1 y.2) b.2,
              show ηV (YC.d y.1) = YB.d (ηV y.1) from LinearMap.congr_fun η.map_d y.1]
        balance := fun _ _ _ y b a ↦ by
          let b' : (oppAlgebra T_V).A := b.1
          change op b' • ηV (op a.1 • y.1) = op ((oppHom ι_V').toAlgebraHom a.1 * b') • ηV y.1
          rw [show ηV (op a.1 • y.1) = op ((oppHom ι_V').toAlgebraHom a.1) • ηV y.1 from η.map_smul y.1 a.1,
            ← mul_smul, ← MulOpposite.op_mul]
        map_right := fun y b c ↦ by
          let b' : (oppAlgebra T_V).A := b
          change op (b' * c) • ηV y = op c • (op b' • ηV y)
          rw [MulOpposite.op_mul, mul_smul] }
  let TV_mod := restrictScalars ι_V' (regularModule T_V)
  let tgt := idemCorner (restrictScalars ι_U' (TwistCol.module Tp)) eC he0 hed
  let eYB : restrictScalars (baseHom (oppAlgebra T_V)) YB ≅ tgt :=
    { hom :=
        { toFun :=
            { toFun := fun y ↦ ⟨y.1, y.2⟩
              map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          map_smul := fun y r ↦ Subtype.ext (by
            have hr : r = (show R from r) • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            rw [op_smul_eq_smul_of_smul_one (restrictScalars (baseHom (oppAlgebra T_V)) YB) hr y,
              op_smul_eq_smul_of_smul_one tgt hr]; rfl)
          map_grading := fun _ _ hy ↦ hy
          map_d := rfl }
      inv :=
        { toFun :=
            { toFun := fun y ↦ ⟨y.1, y.2⟩
              map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          map_smul := fun y r ↦ Subtype.ext (by
            have hr : r = (show R from r) • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            rw [op_smul_eq_smul_of_smul_one (restrictScalars (baseHom (oppAlgebra T_V)) YB) hr,
              op_smul_eq_smul_of_smul_one tgt hr y]; rfl)
          map_grading := fun _ _ hy ↦ hy
          map_d := rfl }
      hom_inv_id := rfl, inv_hom_id := rfl }
  let β : tensorObj (unflipMod YC) TV_mod ⟶ tgt :=
    (tensorRegOppUnflipIso ι_V' YC).inv ≫ restrictScalarsHom (baseHom (oppAlgebra T_V)) αMap ≫ eYB.hom
  have hβ_pure : ∀ (x : TV_mod.M) (y : YC.M) (j : α),
      TwistCol.ent Tp (β.toFun (pureT (J := unflipMod YC) TV_mod x y)).1 j =
        ∑ i, freeExtMulLin BS_U F_U (TwistEnd.val Tp (ρ.toAlgebraHom x) j i)
          (freeExtOfS BS_U F_U (TwistCol.ent T y.1 i)) := by
    intro x y j
    have hinv_inv : ∀ t, (tensorRegOppUnflipIso ι_V' YC).inv.toFun ((tensorRegOppUnflipIso ι_V' YC).hom.toFun t) = t :=
      fun t ↦ LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (tensorRegOppUnflipIso ι_V' YC).hom_inv_id) t
    have hmain : (β.toFun (pureT (J := unflipMod YC) TV_mod x y)).1 =
        lact M_B (show T_V.A from x) (pushCol.toFun y.1) := by
      induction x using DirectSum.Decomposition.inductionOn TV_mod.grading with
      | zero =>
        change (β.toFun (pureT (J := unflipMod YC) TV_mod 0 y)).1 = lact M_B 0 (pushCol.toFun y.1)
        rw [show pureT (J := unflipMod YC) TV_mod 0 y = 0 from by rw [map_zero, LinearMap.zero_apply], map_zero,
          show lact M_B 0 (pushCol.toFun y.1) = 0 from by simp only [lact, map_zero, LinearMap.zero_apply]]; rfl
      | add x₁ x₂ h₁ h₂ =>
        rw [map_add, LinearMap.add_apply, map_add, Submodule.coe_add, h₁, h₂]
        simp only [lact, map_add, LinearMap.add_apply]
      | @homogeneous p x =>
        induction y using DirectSum.Decomposition.inductionOn YC.grading with
        | zero =>
          change (β.toFun (pureT (J := unflipMod YC) TV_mod x.1 0)).1 = lact M_B (show T_V.A from x.1) (pushCol.toFun 0)
          rw [map_zero, map_zero, map_zero, map_zero]; rfl
        | add y₁ y₂ h₁ h₂ =>
          rw [map_add, map_add, Submodule.coe_add, h₁, h₂]
          change _ = lact M_B (show T_V.A from x.1) (pushCol.toFun (y₁.1 + y₂.1))
          rw [map_add, map_add]
        | @homogeneous q y =>
          have hpure := tensorRegOppUnflipIso_hom_pure ι_V' YC (show (x.1 : T_V.A) ∈ T_V.grading p from x.2) y.2
          have hrev_inv : (tensorRegOppUnflipIso ι_V' YC).inv.toFun (pureT (J := unflipMod YC) TV_mod x.1 y.1) =
              (((q * p).negOnePow : ℤ) : R) • pureT (J := regular (oppHom ι_V')) YC y.1 (rev T_V x.1) := by
            have := congrArg (tensorRegOppUnflipIso ι_V' YC).inv.toFun hpure
            rw [hinv_inv, map_smul] at this
            have h2 := congrArg ((((q * p).negOnePow : ℤ) : R) • ·) this.symm
            rwa [smul_smul, negOnePowR_self_mul, one_smul] at h2
          change (αMap.toFun ((tensorRegOppUnflipIso ι_V' YC).inv.toFun (pureT (J := unflipMod YC) TV_mod x.1 y.1))).1 = _
          rw [hrev_inv, map_smul, SetLike.val_smul]
          dsimp only [αMap]; rw [descBalanced_pure]
          change (((q * p).negOnePow : ℤ) : R) • (op (rev T_V x.1) • ηV y.1).1 = _
          rw [leftIdemCut_op_rev_smul M_B eB heB0 heBi heBd x.2 (pushCol.map_grading q y.1.1 y.2),
            Int.cast_smul_eq_zsmul R, smul_smul, mul_comm q p, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]
          rfl
    rw [hmain, lact_twistEnd_eq_mulVec Tp ρ x (pushCol.toFun y.1)]; rfl
  let iSrc (r : ℕ) := (tensorCompFunctor (unflipMod YC)).map (extFiltToReg BS_V F_V r)
  let tgtF (r : ℕ) := idemCorner (extColFilt BS_U F_U T r) eC he0 hed
  let iCol (r : ℕ) : extColFilt BS_U F_U T r ⟶ restrictScalars ι_U' (TwistCol.module Tp) :=
    { toFun :=
        { toFun := fun z ↦ ⟨z.1, fun j ↦ (freeExtMulLin_ofS _ _).trans (z.2.2 j)⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hz ↦ hz, map_d := rfl }
  let iTgt (r : ℕ) := idemCornerMap (iCol r) eC he0 hed
  let βF (r : ℕ) : tensorObj (unflipMod YC) (extFiltMod BS_V F_V r) ⟶ tgtF r :=
    descBalanced
      { toLinearMap :=
          { toFun := fun x ↦
              { toFun := fun y ↦ ⟨⟨fun j ↦ TwistCol.ent Tp (β.toFun (pureT (J := unflipMod YC) TV_mod x.1 y)).1 j,
                  ⟨fun j ↦ by
                    change ∀ w ∈ (TwistCol.ent Tp (β.toFun (pureT (J := unflipMod YC) TV_mod x.1 y)).1 j).support, extIdxLen w ≤ r
                    rw [hβ_pure]
                    exact support_weight_of_sum (wt := fun _ ↦ 0) (P := (· ≤ r)) _ _ fun i _ ↦
                      support_freeExtMulLin_ofS_right (wt := fun _ ↦ 0) (P := (· ≤ r)) (hρ_len x.2 j i) _,
                   fun j ↦ (freeExtMulLin_ofS _ _).symm.trans (TwistCol.f_ent Tp _ j)⟩⟩,
                  Subtype.ext (funext fun j ↦ congrArg (fun u ↦ TwistCol.ent Tp u j)
                    (β.toFun (pureT (J := unflipMod YC) TV_mod x.1 y)).2)⟩
                map_add' := fun y₁ y₂ ↦ Subtype.ext (Subtype.ext (funext fun j ↦ by
                  change TwistCol.ent Tp (β.toFun (pureT (J := unflipMod YC) TV_mod x.1 (y₁ + y₂))).1 j =
                    TwistCol.ent Tp (β.toFun (pureT (J := unflipMod YC) TV_mod x.1 y₁)).1 j +
                    TwistCol.ent Tp (β.toFun (pureT (J := unflipMod YC) TV_mod x.1 y₂)).1 j
                  rw [map_add, map_add, Submodule.coe_add, TwistCol.ent_add, Pi.add_apply]))
                map_smul' := fun c y₁ ↦ Subtype.ext (Subtype.ext (funext fun j ↦ by
                  change TwistCol.ent Tp (β.toFun (pureT (J := unflipMod YC) TV_mod x.1 (c • y₁))).1 j =
                    c • TwistCol.ent Tp (β.toFun (pureT (J := unflipMod YC) TV_mod x.1 y₁)).1 j
                  rw [map_smul, map_smul]; rfl)) }
            map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Subtype.ext (Subtype.ext (funext fun j ↦ by
              change TwistCol.ent Tp (β.toFun (pureT (J := unflipMod YC) TV_mod (x₁.1 + x₂.1) y)).1 j =
                TwistCol.ent Tp (β.toFun (pureT (J := unflipMod YC) TV_mod x₁.1 y)).1 j +
                TwistCol.ent Tp (β.toFun (pureT (J := unflipMod YC) TV_mod x₂.1 y)).1 j
              rw [map_add, LinearMap.add_apply, map_add, Submodule.coe_add, TwistCol.ent_add, Pi.add_apply]))
            map_smul' := fun c x₁ ↦ LinearMap.ext fun y ↦ Subtype.ext (Subtype.ext (funext fun j ↦ by
              change TwistCol.ent Tp (β.toFun (pureT (J := unflipMod YC) TV_mod (c • x₁.1) y)).1 j =
                c • TwistCol.ent Tp (β.toFun (pureT (J := unflipMod YC) TV_mod x₁.1 y)).1 j
              rw [map_smul, LinearMap.smul_apply, map_smul]; rfl)) }
        map_grading := fun p q x y j ↦
          (β.map_grading (p + q) _ ((tensorPure (unflipMod YC) TV_mod).map_grading p q ⟨x.1.1, x.2⟩ y)) j
        map_d := fun p x y ↦ Subtype.ext (Subtype.ext (funext fun j ↦ by
          have hd := LinearMap.congr_fun β.map_d (pureT (J := unflipMod YC) TV_mod x.1.1 y)
          rw [LinearMap.comp_apply, LinearMap.comp_apply, (tensorPure (unflipMod YC) TV_mod).map_d p ⟨x.1.1, x.2⟩ y,
            map_add, map_zsmul] at hd
          exact congrArg (fun u ↦ TwistCol.ent Tp u.1 j) hd.symm))
        balance := fun p q m x y a ↦ Subtype.ext (Subtype.ext (funext fun j ↦ by
          have hb := (tensorPure (unflipMod YC) TV_mod).balance p q m ⟨x.1.1, x.2⟩ y a
          exact congrArg (fun u ↦ TwistCol.ent Tp u.1 j) (congrArg β.toFun hb)))
        map_right := fun x y r' ↦ Subtype.ext (Subtype.ext (funext fun j ↦ by
          have hr' := (tensorPure (unflipMod YC) TV_mod).map_right x.1 y r'
          exact congrArg (fun u ↦ TwistCol.ent Tp u.1 j)
            ((congrArg β.toFun hr').trans (β.map_smul _ r')))) }
  have hβF_comm : ∀ r, βF r ≫ iTgt r = iSrc r ≫ β := fun r ↦
    tensorObj_hom_ext' (unflipMod YC) (extFiltMod BS_V F_V r) _ _ fun x y ↦ Subtype.ext (TwistCol.ent_ext Tp (funext fun j ↦ by
      change ((βF r).toFun (pureT (J := unflipMod YC) (extFiltMod BS_V F_V r) x y)).1.1 j =
        TwistCol.ent Tp (β.toFun (((tensorCompFunctor (unflipMod YC)).map (extFiltToReg BS_V F_V r)).toFun
          (pureT (J := unflipMod YC) (extFiltMod BS_V F_V r) x y))).1 j
      rw [tensorCompFunctor_map_pure' (unflipMod YC)]
      dsimp only [βF]; rw [descBalanced_pure]; rfl))
  let tgtGr (r : ℕ) := idemCorner (extColMod BS_U F_U T r) eC he0 hed
  let βGr (r : ℕ) : tensorObj (unflipMod YC) (extGrMod BS_V F_V r) ⟶ tgtGr r :=
    (unflipCornerIso (extGrMod BS_V F_V r) P eC he0 hei hed).hom ≫
      idemCornerMap (freeExtTwistColGrMap BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len r) eC he0 hed
  have hβGr_qi : ∀ r, QuasiIso ((forgetToCochainComplex (groundDGA R)).map (βGr r)) := fun r ↦ by
    have h1 : IsIso ((toDerivedCategory' (groundDGA R)).map
        (unflipCornerIso (extGrMod BS_V F_V r) P eC he0 hei hed).hom) := Functor.map_isIso _ _
    have h2 : IsIso ((toDerivedCategory' (groundDGA R)).map
        (idemCornerMap (freeExtTwistColGrMap BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len r) eC he0 hed)) :=
      (isIso_q_map_toHomotopyCategory_map_iff (groundDGA R) _).mpr
        (isQuasiIso_idemCornerMap _ eC he0 hed hei
          (freeExtTwistColGr_qi BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len hS_V hS_U wt_V hwt_V wt_U hwt_U w_T hw_T hgr1 r))
    have h3 : IsIso ((toDerivedCategory' (groundDGA R)).map (βGr r)) := by
      dsimp only [βGr]; rw [Functor.map_comp]; exact IsIso.comp_isIso
    exact (isIso_q_map_toHomotopyCategory_map_iff (groundDGA R) _).mp h3
  have hβF_qi : ∀ r, QuasiIso ((forgetToCochainComplex (groundDGA R)).map (βF r)) := fun r ↦ by
    induction r with
    | zero =>
      let eSrc0 := (tensorCompFunctor (unflipMod YC)).mapIso (extFiltZeroIso BS_V F_V)
      let eCol0 : extColFilt BS_U F_U T 0 ≅ extColMod BS_U F_U T 0 :=
        { hom :=
            { toFun :=
                { toFun := fun z ↦ ⟨z.1, ⟨fun j w hw ↦ Nat.eq_zero_of_le_zero (z.2.1 j w hw), z.2.2⟩⟩
                  map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
              map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hz ↦ hz
              map_d := LinearMap.ext fun z ↦ Subtype.ext (funext fun j ↦ by
                have hd := TwistCol.ent_d Tp (⟨z.1, fun l ↦ (freeExtMulLin_ofS _ _).trans (z.2.2 l)⟩ : (TwistCol.module Tp).M) j
                change TwistCol.ent Tp ((TwistCol.module Tp).d _) j = _
                rw [hd, show ∀ l, TwistCol.ent Tp (⟨z.1, fun l' ↦ (freeExtMulLin_ofS _ _).trans (z.2.2 l')⟩ : (TwistCol.module Tp).M) l = z.1 l from fun _ ↦ rfl]
                change _ = ∑ i, freeExtMulLeftS BS_U F_U (T.δ j i) (z.1 i) + TwistCol.sgn Tp j • lenProj BS_U F_U 0 (freeExtD BS_U F_U (z.1 j))
                rw [wtProj_eq_self (wt := fun _ ↦ 0) (fun w hw ↦ Nat.eq_zero_of_le_zero
                  (support_freeExtD_len_le BS_U F_U (z.2.1 j) w hw))]
                congr 1; exact Finset.sum_congr rfl fun i _ ↦ freeExtMulLin_ofS _ _) }
          inv :=
            { toFun :=
                { toFun := fun z ↦ ⟨z.1, ⟨fun j w hw ↦ (z.2.1 j w hw).le, z.2.2⟩⟩
                  map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
              map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hz ↦ hz
              map_d := LinearMap.ext fun z ↦ Subtype.ext (funext fun j ↦ by
                have hd := TwistCol.ent_d Tp (⟨z.1, fun l ↦ (freeExtMulLin_ofS _ _).trans (z.2.2 l)⟩ : (TwistCol.module Tp).M) j
                change ∑ i, freeExtMulLeftS BS_U F_U (T.δ j i) (z.1 i) + TwistCol.sgn Tp j • lenProj BS_U F_U 0 (freeExtD BS_U F_U (z.1 j)) =
                  TwistCol.ent Tp ((TwistCol.module Tp).d ⟨z.1, fun l ↦ (freeExtMulLin_ofS _ _).trans (z.2.2 l)⟩) j
                rw [hd, show ∀ l, TwistCol.ent Tp (⟨z.1, fun l' ↦ (freeExtMulLin_ofS _ _).trans (z.2.2 l')⟩ : (TwistCol.module Tp).M) l = z.1 l from fun _ ↦ rfl,
                  wtProj_eq_self (wt := fun _ ↦ 0) (fun w hw ↦ Nat.eq_zero_of_le_zero
                  (support_freeExtD_len_le BS_U F_U (fun u hu ↦ (z.2.1 j u hu).le) w hw))]
                congr 1; exact Finset.sum_congr rfl fun i _ ↦ (freeExtMulLin_ofS _ _).symm) }
          hom_inv_id := rfl, inv_hom_id := rfl }
      let eTgt0 : tgtF 0 ≅ tgtGr 0 :=
        { hom := idemCornerMap eCol0.hom eC he0 hed, inv := idemCornerMap eCol0.inv eC he0 hed
          hom_inv_id := rfl, inv_hom_id := rfl }
      have hsq : βF 0 ≫ eTgt0.hom = eSrc0.hom ≫ βGr 0 :=
        tensorObj_hom_ext' (unflipMod YC) (extFiltMod BS_V F_V 0) _ _ fun x y ↦ Subtype.ext (Subtype.ext (funext fun j ↦ by
          change ((βF 0).toFun (pureT (J := unflipMod YC) (extFiltMod BS_V F_V 0) x y)).1.1 j =
            ((βGr 0).toFun (((tensorCompFunctor (unflipMod YC)).map (extFiltZeroIso BS_V F_V).hom).toFun
              (pureT (J := unflipMod YC) (extFiltMod BS_V F_V 0) x y))).1.1 j
          rw [tensorCompFunctor_map_pure' (unflipMod YC)]
          dsimp only [βF, βGr, unflipCornerIso, dgIsoOfInv]; rw [descBalanced_pure]
          let eUC : tensorObj (unflipMod YC) (extGrMod BS_V F_V 0) ⟶ idemCorner (tensorObj P (extGrMod BS_V F_V 0)) eC he0 hed :=
            (unflipCornerIso (extGrMod BS_V F_V 0) P eC he0 hei hed).hom
          have heUC : (eUC.toFun (pureT (J := unflipMod YC) (extGrMod BS_V F_V 0) ⟨x.1, mem_wtSub_iff.mpr fun w hw ↦ Nat.eq_zero_of_le_zero (x.2 w hw)⟩ y)).1 =
              pureT (J := P) (extGrMod BS_V F_V 0) ⟨x.1, mem_wtSub_iff.mpr fun w hw ↦ Nat.eq_zero_of_le_zero (x.2 w hw)⟩ y.1 := by
            dsimp only [eUC, unflipCornerIso, dgIsoOfInv]; rw [descBalanced_pure]; rfl
          change TwistCol.ent Tp (β.toFun (pureT (J := unflipMod YC) TV_mod x.1 y)).1 j =
            ((freeExtTwistColGrMap BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len 0).toFun
              (eUC.toFun (pureT (J := unflipMod YC) (extGrMod BS_V F_V 0) ⟨x.1, mem_wtSub_iff.mpr fun w hw ↦ Nat.eq_zero_of_le_zero (x.2 w hw)⟩ y)).1).1 j
          rw [heUC, hβ_pure, freeExtTwistColGrMap_pure]
          exact (wtProj_eq_self (wt := fun _ ↦ 0) (support_weight_of_sum (wt := fun _ ↦ 0) (P := (· = 0)) _ _ fun i _ w hw ↦
            Nat.eq_zero_of_le_zero (support_freeExtMulLin_ofS_right (wt := fun _ ↦ 0) (P := (· ≤ 0)) (hρ_len x.2 j i) _ w hw))).symm))
      haveI : IsIso ((toDerivedCategory' (groundDGA R)).map eSrc0.hom) := ((toDerivedCategory' (groundDGA R)).mapIso eSrc0).isIso_hom
      haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (βGr 0)) := isIso_derived_of_qi _ (hβGr_qi 0)
      haveI : IsIso ((toDerivedCategory' (groundDGA R)).map eTgt0.hom) := ((toDerivedCategory' (groundDGA R)).mapIso eTgt0).isIso_hom
      haveI h2 : IsIso ((toDerivedCategory' (groundDGA R)).map (βF 0) ≫
          (toDerivedCategory' (groundDGA R)).map eTgt0.hom) := by
        rw [← Functor.map_comp, hsq, Functor.map_comp]; exact IsIso.comp_isIso
      haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (βF 0)) :=
        IsIso.of_isIso_comp_right _ ((toDerivedCategory' (groundDGA R)).map eTgt0.hom)
      exact qi_of_isIso_derived _ inferInstance
    | succ r ih =>
      let iColStep : extColFilt BS_U F_U T r ⟶ extColFilt BS_U F_U T (r + 1) :=
        { toFun :=
            { toFun := fun z ↦ ⟨z.1, ⟨fun j w hw ↦ Nat.le_succ_of_le (z.2.1 j w hw), z.2.2⟩⟩
              map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hz ↦ hz, map_d := rfl }
      let pColStep : extColFilt BS_U F_U T (r + 1) ⟶ extColMod BS_U F_U T (r + 1) :=
        { toFun :=
            { toFun := fun z ↦ ⟨fun j ↦ lenProj BS_U F_U (r + 1) (z.1 j),
                ⟨fun j ↦ support_wtProj (fun _ ↦ 0) (r + 1) _,
                 fun j ↦ by rw [← lenProj_mulLeftS, z.2.2 j]⟩⟩
              map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _)
              map_smul' := fun c _ ↦ Subtype.ext (funext fun _ ↦ map_smul _ c _) }
          map_smul := fun z s ↦ Subtype.ext (funext fun j ↦ wtProj_mul_ofS (fun _ ↦ 0) (r + 1) (z.1 j) s)
          map_grading := fun m z hz j ↦ wtProj_mem_grading (fun _ ↦ 0) (r + 1) (hz j)
          map_d := LinearMap.ext fun z ↦ Subtype.ext (funext fun j ↦ by
            have hd := TwistCol.ent_d Tp (⟨z.1, fun l ↦ (freeExtMulLin_ofS _ _).trans (z.2.2 l)⟩ : (TwistCol.module Tp).M) j
            change lenProj BS_U F_U (r + 1) (TwistCol.ent Tp ((TwistCol.module Tp).d _) j) = _
            rw [hd, map_add, map_sum, map_zsmul]
            refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by
              change lenProj BS_U F_U (r + 1) (freeExtMulLin BS_U F_U (freeExtOfS BS_U F_U (T.δ j i)) (z.1 i)) =
                freeExtMulLeftS BS_U F_U (T.δ j i) (lenProj BS_U F_U (r + 1) (z.1 i))
              rw [freeExtMulLin_ofS, lenProj_mulLeftS]) (congrArg _ ?_)
            have hrem : lenProj BS_U F_U (r + 1) (freeExtD BS_U F_U (z.1 j - lenProj BS_U F_U (r + 1) (z.1 j))) = 0 :=
              wtProj_eq_zero fun w hw ↦ Nat.ne_of_lt (support_freeExtD_len_lt BS_U F_U (support_sub_wtProj_lt (z.2.1 j)) w hw)
            rw [map_sub, map_sub, sub_eq_zero] at hrem; exact hrem) }
      let iY := idemCornerMap iColStep eC he0 hed
      let pY := idemCornerMap pColStep eC he0 hed
      obtain ⟨hpiX, hiX, hpX, hXex⟩ := extFilt_splitSes BS_V F_V (unflipMod YC) r
      refine isQuasiIso_of_ses ((tensorCompFunctor (unflipMod YC)).map (extFiltIncl BS_V F_V r))
        ((tensorCompFunctor (unflipMod YC)).map (extFiltProj BS_V F_V r))
        iY pY (βF r) (βF (r + 1)) (βGr (r + 1)) ?_ ?_ hpiX
        (fun y ↦ Subtype.ext (Subtype.ext (funext fun j ↦
          wtProj_eq_zero fun w hw ↦ Nat.ne_of_lt (Nat.lt_succ_of_le (y.1.2.1 j w hw)))))
        hiX (fun h ↦ Subtype.ext (Subtype.ext (congrArg (fun u ↦ u.1.1) h))) hpX
        (fun m z hz ↦ ⟨⟨⟨z.1.1, ⟨fun j w hw ↦ (z.1.2.1 j w hw).le, z.1.2.2⟩⟩,
            Subtype.ext (funext fun j ↦ congrArg (fun u ↦ u.1 j) z.2)⟩, hz,
          Subtype.ext (Subtype.ext (funext fun j ↦ wtProj_eq_self (wt := fun _ ↦ 0) (z.1.2.1 j)))⟩)
        hXex
        (fun m y hy hpy ↦ ⟨⟨⟨y.1.1, ⟨fun j w hw ↦ by
            have hle := y.1.2.1 j w hw
            have hne : extIdxLen w ≠ r + 1 := fun heq ↦ by
              have h0 := congrArg (fun u ↦ (u.1.1 j) w) hpy
              change (wtProj (fun _ ↦ 0) (r + 1) (y.1.1 j)) w = 0 at h0
              rw [wtProj_apply_eq, if_pos heq] at h0
              exact Finsupp.mem_support_iff.mp hw h0
            omega, y.1.2.2⟩⟩, Subtype.ext (funext fun j ↦ congrArg (fun u ↦ u.1 j) y.2)⟩, hy, rfl⟩)
        ih (hβGr_qi (r + 1))
      · refine tensorObj_hom_ext' (unflipMod YC) (extFiltMod BS_V F_V r) _ _ fun x y ↦ Subtype.ext (Subtype.ext (funext fun j ↦ by
          have hβF_p : ∀ (k : ℕ) (z : (extFiltMod BS_V F_V k).M),
              ((βF k).toFun (pureT (J := unflipMod YC) (extFiltMod BS_V F_V k) z y)).1.1 j =
                TwistCol.ent Tp (β.toFun (pureT (J := unflipMod YC) TV_mod z.1 y)).1 j := fun k z ↦ by
            dsimp only [βF]; rw [descBalanced_pure]; rfl
          change ((βF (r + 1)).toFun (((tensorCompFunctor (unflipMod YC)).map (extFiltIncl BS_V F_V r)).toFun
              (pureT (J := unflipMod YC) (extFiltMod BS_V F_V r) x y))).1.1 j =
            ((βF r).toFun (pureT (J := unflipMod YC) (extFiltMod BS_V F_V r) x y)).1.1 j
          rw [tensorCompFunctor_map_pure' (unflipMod YC), hβF_p (r + 1), hβF_p r]; rfl))
      · refine tensorObj_hom_ext' (unflipMod YC) (extFiltMod BS_V F_V (r + 1)) _ _ fun x y ↦ Subtype.ext (Subtype.ext (funext fun j ↦ by
          have hβF_p : ((βF (r + 1)).toFun (pureT (J := unflipMod YC) (extFiltMod BS_V F_V (r + 1)) x y)).1.1 j =
              TwistCol.ent Tp (β.toFun (pureT (J := unflipMod YC) TV_mod x.1 y)).1 j := by
            dsimp only [βF]; rw [descBalanced_pure]; rfl
          let eUC : tensorObj (unflipMod YC) (extGrMod BS_V F_V (r + 1)) ⟶ idemCorner (tensorObj P (extGrMod BS_V F_V (r + 1))) eC he0 hed :=
            (unflipCornerIso (extGrMod BS_V F_V (r + 1)) P eC he0 hei hed).hom
          have heUC : ∀ (z : (extGrMod BS_V F_V (r + 1)).M),
              (eUC.toFun (pureT (J := unflipMod YC) (extGrMod BS_V F_V (r + 1)) z y)).1 =
                pureT (J := P) (extGrMod BS_V F_V (r + 1)) z y.1 := fun z ↦ by
            dsimp only [eUC, unflipCornerIso, dgIsoOfInv]; rw [descBalanced_pure]; rfl
          change ((freeExtTwistColGrMap BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len (r + 1)).toFun
              (eUC.toFun (((tensorCompFunctor (unflipMod YC)).map (extFiltProj BS_V F_V r)).toFun
                (pureT (J := unflipMod YC) (extFiltMod BS_V F_V (r + 1)) x y))).1).1 j =
            lenProj BS_U F_U (r + 1) (((βF (r + 1)).toFun (pureT (J := unflipMod YC) (extFiltMod BS_V F_V (r + 1)) x y)).1.1 j)
          rw [tensorCompFunctor_map_pure' (unflipMod YC), heUC, hβF_p,
            freeExtTwistColGrMap_pure, hβ_pure, map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [wtProj_mul_ofS, wtProj_mul_ofS]; congr 1
          have hrem : lenProj BS_U F_U (r + 1) (TwistEnd.val Tp
              (ρ.toAlgebraHom (x.1 - lenProj BS_V F_V (r + 1) x.1)) j i) = 0 :=
            wtProj_eq_zero fun w hw ↦ Nat.ne_of_lt (Nat.lt_succ_of_le
              (hρ_len (fun z hz ↦ Nat.le_of_lt_succ (support_sub_wtProj_lt x.2 z hz)) j i w hw))
          rw [map_sub, show ∀ A B : TwistEnd.Mat Tp,
              TwistEnd.val Tp (A - B) j i = TwistEnd.val Tp A j i - TwistEnd.val Tp B j i from fun _ _ ↦ rfl,
            map_sub, sub_eq_zero] at hrem
          exact congrArg (freeExtMulLin BS_U F_U) hrem.symm))
  obtain ⟨hinjM, hexhM, hmonoM⟩ := tensorComp_exhaustion (unflipMod YC) (extFiltMod BS_V F_V) TV_mod
    (extFiltToReg BS_V F_V) (extFiltIncl BS_V F_V) (fun _ ↦ rfl) (extFiltRet BS_V F_V)
    (fun r x ↦ Subtype.ext (extFiltRet_eq_self BS_V F_V r x.1 x.2))
    (fun x ↦ ⟨(show ExtCarrier BS_V F_V from x).support.sup extIdxLen,
      ⟨x, fun w hw ↦ Finset.le_sup hw⟩, rfl⟩)
  have hβ_qi : QuasiIso ((forgetToCochainComplex (groundDGA R)).map β) :=
    isQuasiIso_of_exhaustion β _ tgtF iSrc iTgt βF hβF_comm hβF_qi hinjM
      (fun r {y₁ y₂} h ↦ Subtype.ext (Subtype.ext (funext fun j ↦ by
        have h' : ((iTgt r).toFun y₁).1 = ((iTgt r).toFun y₂).1 := congrArg Subtype.val h
        exact congrArg (fun u ↦ TwistCol.ent Tp u j) h')))
      hexhM
      (fun m y hy ↦ ⟨Finset.univ.sup fun j ↦ (show ExtCarrier BS_U F_U from TwistCol.ent Tp y.1 j).support.sup extIdxLen,
        ⟨⟨fun j ↦ TwistCol.ent Tp y.1 j,
          ⟨fun j w hw ↦ le_trans (Finset.le_sup (f := extIdxLen) hw) (Finset.le_sup (f := fun j ↦ (TwistCol.ent Tp y.1 j).support.sup extIdxLen) (Finset.mem_univ j)),
           fun j ↦ (freeExtMulLin_ofS _ _).symm.trans (TwistCol.f_ent Tp y.1 j)⟩⟩,
          Subtype.ext (funext fun j ↦ congrArg (fun u ↦ TwistCol.ent Tp u j) y.2)⟩, hy, rfl⟩)
      hmonoM
      (fun hrs m y hy ↦ ⟨⟨⟨y.1.1, ⟨fun j w hw ↦ (y.1.2.1 j w hw).trans hrs, y.1.2.2⟩⟩,
        Subtype.ext (funext fun j ↦ congrArg (fun u ↦ u.1 j) y.2)⟩, hy, rfl⟩)
  have hα_qi : QuasiIso ((forgetToCochainComplex (oppAlgebra T_V)).map αMap) := by
    have hβ_iso : IsIso ((toDerivedCategory' (groundDGA R)).map β) := isIso_derived_of_qi β hβ_qi
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (tensorRegOppUnflipIso ι_V' YC).inv) :=
      ((toDerivedCategory' (groundDGA R)).mapIso (tensorRegOppUnflipIso ι_V' YC).symm).isIso_hom
    haveI h1 : IsIso ((toDerivedCategory' (groundDGA R)).map (tensorRegOppUnflipIso ι_V' YC).inv ≫
        (toDerivedCategory' (groundDGA R)).map (restrictScalarsHom (baseHom (oppAlgebra T_V)) αMap ≫ eYB.hom)) := by
      rwa [← Functor.map_comp]
    haveI h2 : IsIso ((toDerivedCategory' (groundDGA R)).map (restrictScalarsHom (baseHom (oppAlgebra T_V)) αMap) ≫
        (toDerivedCategory' (groundDGA R)).map eYB.hom) := by
      rw [← Functor.map_comp]
      exact IsIso.of_isIso_comp_left ((toDerivedCategory' (groundDGA R)).map (tensorRegOppUnflipIso ι_V' YC).inv) _
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map eYB.hom) :=
      ((toDerivedCategory' (groundDGA R)).mapIso eYB).isIso_hom
    have h3 : IsIso ((toDerivedCategory' (groundDGA R)).map (restrictScalarsHom (baseHom (oppAlgebra T_V)) αMap)) :=
      IsIso.of_isIso_comp_right _ ((toDerivedCategory' (groundDGA R)).map eYB.hom)
    exact qi_of_isIso_derived (restrictScalarsHom (baseHom (oppAlgebra T_V)) αMap) h3
  haveI : IsIso ((toDerivedCategory' (oppAlgebra T_V)).map αMap) :=
    (isIso_q_map_toHomotopyCategory_map_iff (oppAlgebra T_V) αMap).mpr hα_qi
  have hTV_proj : kProj S_V TV_mod := leftOrthogonal_restrictScalars_freeExt BS_V hS_V F_V wt_V hwt_V
  exact ⟨derivedTensorRegularOppIso ι_V' hTV_proj YC ≪≫ asIso ((toDerivedCategory' (oppAlgebra T_V)).map αMap)⟩

end LeftIdemCutAndBijective

section BijectiveCohomology

/-! ### Helper: `degSignOp`, filtered `twistRow` bimodules, `evalFilt` QI, and cohomology bijection -/

private def degSignOp {A : DifferentialGradedAlgebra.{0, 0} R}
    (N : DifferentialGradedModule.{0, 0, 0} A) (d : ℤ) : N.M →ₗ[R] N.M :=
  (DirectSum.toModule R ℤ N.M fun m ↦ ((d * m).negOnePow : ℤ) • (N.grading m).subtype).comp
    (DirectSum.decomposeLinearEquiv N.grading).toLinearMap

private lemma degSignOp_of_mem {A : DifferentialGradedAlgebra.{0, 0} R}
    (N : DifferentialGradedModule.{0, 0, 0} A) (d : ℤ) {m : ℤ} {x : N.M} (hx : x ∈ N.grading m) :
    degSignOp N d x = ((d * m).negOnePow : ℤ) • x := by
  dsimp only [degSignOp, LinearMap.comp_apply]
  change (DirectSum.toModule R ℤ N.M fun m ↦ ((d * m).negOnePow : ℤ) • (N.grading m).subtype)
    (DirectSum.decompose N.grading x) = _
  rw [DirectSum.decompose_of_mem N.grading hx]
  change (DirectSum.toModule R ℤ N.M fun k ↦ ((d * k).negOnePow : ℤ) • (N.grading k).subtype)
    (DirectSum.lof R ℤ (fun k ↦ ↥(N.grading k)) m ⟨x, hx⟩) = _
  rw [DirectSum.toModule_lof]; rfl

private lemma degSignOp_invol {A : DifferentialGradedAlgebra.{0, 0} R}
    (N : DifferentialGradedModule.{0, 0, 0} A) (d : ℤ) (x : N.M) :
    degSignOp N d (degSignOp N d x) = x := by
  induction x using DirectSum.Decomposition.inductionOn N.grading with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | @homogeneous m x =>
    rw [degSignOp_of_mem N d x.2, map_zsmul, degSignOp_of_mem N d x.2, smul_smul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]

private lemma degSignOp_mem {A : DifferentialGradedAlgebra.{0, 0} R}
    (N : DifferentialGradedModule.{0, 0, 0} A) (d : ℤ) {m : ℤ} {x : N.M} (hx : x ∈ N.grading m) :
    degSignOp N d x ∈ N.grading m := by
  rw [degSignOp_of_mem N d hx]; exact zsmul_mem hx _

private lemma degSignOp_d {A : DifferentialGradedAlgebra.{0, 0} R}
    (N : DifferentialGradedModule.{0, 0, 0} A) (d : ℤ) (x : N.M) :
    degSignOp N d (N.d x) = (d.negOnePow : ℤ) • N.d (degSignOp N d x) := by
  induction x using DirectSum.Decomposition.inductionOn N.grading with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
  | @homogeneous m x =>
    rw [degSignOp_of_mem N d (N.d_mem m x.1 x.2), degSignOp_of_mem N d x.2, map_zsmul, smul_smul,
      ← fte_negOnePow_add, show d + d * m = d * (m + 1) by ring]

private def twistRowSubP {B : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α]
    (T : TwistCol.Data B α) (N : DifferentialGradedModule.{0, 0, 0} B) (Q : α → Prop) :
    Submodule R (twistRowSub T N) where
  carrier := { f | ∀ i, ¬ Q i → f.1 i = 0 }
  zero_mem' _ _ := rfl
  add_mem' hf hg i hi := by
    rename_i f g
    change f.1 i + g.1 i = 0; rw [hf i hi, hg i hi, add_zero]
  smul_mem' c f hf i hi := by change c • f.1 i = 0; rw [hf i hi, smul_zero]

private def twistRowGrP {B : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α]
    (T : TwistCol.Data B α) (N : DifferentialGradedModule.{0, 0, 0} B) (Q : α → Prop) (m : ℤ) :
    Submodule R (twistRowSubP T N Q) :=
  (twistRowGr T N m).comap (twistRowSubP T N Q).subtype

private lemma twistRowGrP_isInternal {B : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α]
    (T : TwistCol.Data B α) (N : DifferentialGradedModule.{0, 0, 0} B) (Q : α → Prop) [DecidablePred Q] :
    DirectSum.IsInternal (twistRowGrP T N Q) := by
  letI : DirectSum.Decomposition (twistRowGr T N) := (twistRowGr_isInternal T N).chooseDecomposition
  let p : twistRowSub T N →ₗ[R] twistRowSub T N :=
    { toFun := fun f ↦ ⟨fun i ↦ if Q i then f.1 i else 0, fun i ↦ by dsimp only; split_ifs; exact f.2 i; exact smul_zero _⟩
      map_add' := fun f g ↦ Subtype.ext (funext fun i ↦ by
        change (if Q i then f.1 i + g.1 i else 0) = (if Q i then f.1 i else 0) + (if Q i then g.1 i else 0)
        split_ifs <;> simp)
      map_smul' := fun c f ↦ Subtype.ext (funext fun i ↦ by
        change (if Q i then c • f.1 i else 0) = c • (if Q i then f.1 i else 0)
        split_ifs <;> simp) }
  refine isInternal_fixed_comap (twistRowGr T N) (twistRowSubP T N Q) p
    (fun f ↦ ⟨fun hf ↦ Subtype.ext (funext fun i ↦ by dsimp only [p, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs with hi; rfl; exact (hf i hi).symm),
      fun hf i hi ↦ by have := congrArg (fun u : twistRowSub T N ↦ u.1 i) hf; simpa [p, hi] using this.symm⟩)
    (fun m f hf i ↦ by change (if Q i then f.1 i else 0) ∈ N.grading (m + T.deg i); split_ifs; exact hf i; exact Submodule.zero_mem _)

private lemma twistRowMod_d_homog {B : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data B α) (N : DifferentialGradedModule.{0, 0, 0} B)
    {p : ℤ} {f : twistRowSub T N} (hf : f ∈ twistRowGr T N p) (i : α) :
    ((twistRowMod T (TwistEnd.dga T).idHom N).d f).1 i =
      N.d (f.1 i) - (p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • f.1 j := by
  change N.d (f.1 i) - ∑ j, ((T.deg j).negOnePow : ℤ) • (op (T.δ j i) • fdParity N (f.1 j)) = _
  rw [Finset.smul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fdParity_of_mem N (hf j), smul_comm (op (T.δ j i)) (((p + T.deg j).negOnePow : ℤ)),
    smul_smul, ← fte_negOnePow_add, show T.deg j + (p + T.deg j) = p + 2 * T.deg j by ring,
    fte_negOnePow_add, fte_negOnePow_two_mul, mul_one]

private def twistRowFiltMod {B : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data B α) (N : DifferentialGradedModule.{0, 0, 0} B)
    (w_T : α → ℕ) (hw_T : ∀ j i, T.δ j i ≠ 0 → w_T j < w_T i) (k : ℕ) :
    DifferentialGradedModule.{0, 0, 0} (groundDGA R) :=
  let dBase := (twistRowMod T (TwistEnd.dga T).idHom N).d
  let dSub : twistRowSubP T N (k ≤ w_T ·) →ₗ[R] twistRowSubP T N (k ≤ w_T ·) :=
    { toFun := fun f ↦ ⟨dBase f.1, fun i hi ↦ by
        change N.d (f.1.1 i) - ∑ j, ((T.deg j).negOnePow : ℤ) • (op (T.δ j i) • fdParity N (f.1.1 j)) = 0
        rw [f.2 i hi, map_zero, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hδ : T.δ j i = 0
        · rw [hδ, MulOpposite.op_zero, zero_smul, smul_zero]
        · have hj : ¬ k ≤ w_T j := by have := hw_T j i hδ; omega
          rw [f.2 j hj, map_zero, smul_zero, smul_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add dBase _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul dBase c _) }
  letI : DirectSum.Decomposition (twistRowGrP T N (k ≤ w_T ·)) := (twistRowGrP_isInternal T N (k ≤ w_T ·)).chooseDecomposition
  mkGroundDGMod (twistRowSubP T N (k ≤ w_T ·)) (twistRowGrP T N (k ≤ w_T ·)) dSub
    (LinearMap.ext fun f ↦ Subtype.ext (LinearMap.congr_fun (twistRowMod T (TwistEnd.dga T).idHom N).d_comp_d f.1))
    (fun m f hf ↦ (twistRowMod T (TwistEnd.dga T).idHom N).d_mem m f.1 hf)

private def twistRowSliceMod {B : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data B α) (N : DifferentialGradedModule.{0, 0, 0} B) (s : Finset α) :
    DifferentialGradedModule.{0, 0, 0} (groundDGA R) :=
  let dSub : twistRowSubP T N (· ∈ s) →ₗ[R] twistRowSubP T N (· ∈ s) :=
    { toFun := fun f ↦ ⟨⟨fun i ↦ N.d (f.1.1 i), fun i ↦ by
        rw [← d_op_idem_smul N (T.f_mem i) (T.f_d i), f.1.2 i]⟩,
        fun i hi ↦ by change N.d (f.1.1 i) = 0; rw [f.2 i hi, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (funext fun _ ↦ map_add N.d _ _))
      map_smul' := fun c _ ↦ Subtype.ext (Subtype.ext (funext fun _ ↦ map_smul N.d c _)) }
  letI : DirectSum.Decomposition (twistRowGrP T N (· ∈ s)) := (twistRowGrP_isInternal T N (· ∈ s)).chooseDecomposition
  mkGroundDGMod (twistRowSubP T N (· ∈ s)) (twistRowGrP T N (· ∈ s)) dSub
    (LinearMap.ext fun f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ LinearMap.congr_fun N.d_comp_d (f.1.1 i))))
    (fun m f hf i ↦ by
      change N.d (f.1.1 i) ∈ N.grading (m + 1 + T.deg i)
      exact N.mem_grading_congr (by omega) (N.d_mem _ _ (hf i)))

private def twistRowSubP_leftMod {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α]
    (T : TwistCol.Data B α) (P : Bimodule A B) (Q : α → Prop) :
    Module A.A (twistRowSubP T P.rightModule Q) where
  smul a f := ⟨⟨fun i ↦ lact P a (f.1.1 i), fun i ↦ by rw [← lact_op_smul, f.1.2 i]⟩,
    fun i hi ↦ by change lact P a (f.1.1 i) = 0; rw [f.2 i hi, map_zero]⟩
  one_smul f := Subtype.ext (Subtype.ext (funext fun i ↦ lact_one P (f.1.1 i)))
  mul_smul a b f := Subtype.ext (Subtype.ext (funext fun i ↦ lact_mul P a b (f.1.1 i)))
  smul_zero a := Subtype.ext (Subtype.ext (funext fun _ ↦ map_zero (lact P a)))
  smul_add a f g := Subtype.ext (Subtype.ext (funext fun i ↦ map_add (lact P a) (f.1.1 i) (g.1.1 i)))
  add_smul a b f := Subtype.ext (Subtype.ext (funext fun i ↦ by
    change lact P (a + b) (f.1.1 i) = lact P a (f.1.1 i) + lact P b (f.1.1 i)
    simp only [lact, map_add, LinearMap.add_apply]))
  zero_smul f := Subtype.ext (Subtype.ext (funext fun i ↦ by
    change lact P 0 (f.1.1 i) = 0
    simp only [lact, map_zero, LinearMap.zero_apply]))

private def twistRowFiltBim {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data B α) (ρ₀ : A.Hom (TwistEnd.dga T))
    (w_T : α → ℕ) (hw_T : ∀ j i, T.δ j i ≠ 0 → w_T j < w_T i) (k : ℕ) :
    Bimodule A (groundDGA R) :=
  let P := TwistEnd.bimodule T ρ₀
  let rm := twistRowFiltMod T P.rightModule w_T hw_T k
  letI : Module A.A rm.M := twistRowSubP_leftMod T P (k ≤ w_T ·)
  haveI : IsScalarTower R A.A rm.M := ⟨fun c a f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
    change lact P (c • a) (f.1.1 i) = c • lact P a (f.1.1 i); simp only [lact, map_smul, LinearMap.smul_apply]))⟩
  bimoduleOfAction rm
    (fun m p a f ha hf i ↦ by
      change lact P a (f.1.1 i) ∈ P.rightModule.grading (m + p + T.deg i)
      rw [lact_eq_v P ⟨a, ha⟩ ⟨f.1.1 i, hf i⟩]
      exact P.rightModule.mem_grading_congr (by omega) ((P.leftAction.val.action m ⟨a, ha⟩).v _ _ rfl _).2)
    (fun m p a f ha hf ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
      let afS : twistRowSub T P.rightModule := ⟨fun i' ↦ lact P a (f.1.1 i'), fun i' ↦ by rw [← lact_op_smul, f.1.2 i']⟩
      have haf : afS ∈ twistRowGr T P.rightModule (m + p) := fun i' ↦ by
        change lact P a (f.1.1 i') ∈ P.rightModule.grading (m + p + T.deg i')
        rw [lact_eq_v P ⟨a, ha⟩ ⟨f.1.1 i', hf i'⟩]
        exact P.rightModule.mem_grading_congr (by omega) ((P.leftAction.val.action m ⟨a, ha⟩).v _ _ (by omega) _).2
      change ((twistRowMod T (TwistEnd.dga T).idHom P.rightModule).d afS).1 i =
        lact P (A.d a) (f.1.1 i) + (m.negOnePow : ℤ) •
          lact P a (((twistRowMod T (TwistEnd.dga T).idHom P.rightModule).d f.1).1 i)
      have hf' : f.1 ∈ twistRowGr T P.rightModule p := hf
      rw [twistRowMod_d_homog T P.rightModule haf i, twistRowMod_d_homog T P.rightModule hf' i,
        lact_leibniz P ha (f.1.1 i), map_sub, map_zsmul, map_sum, smul_sub, smul_smul,
        ← fte_negOnePow_add, add_sub_assoc]
      congr 2; congr 1; exact Finset.sum_congr rfl fun j _ ↦ (lact_op_smul P a (T.δ j i) (f.1.1 j)).symm)))
    (fun a r f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
      have hr : r = (show R from r) • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
      rw [op_smul_eq_smul_of_smul_one rm hr, op_smul_eq_smul_of_smul_one rm hr]
      exact map_smul (lact P a) (show R from r) (f.1.1 i))))

private def twistRowSliceBim {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data B α) (ρ₀ : A.Hom (TwistEnd.dga T)) (s : Finset α) :
    Bimodule A (groundDGA R) :=
  let P := TwistEnd.bimodule T ρ₀
  let rm := twistRowSliceMod T P.rightModule s
  letI : Module A.A rm.M := twistRowSubP_leftMod T P (· ∈ s)
  haveI : IsScalarTower R A.A rm.M := ⟨fun c a f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
    change lact P (c • a) (f.1.1 i) = c • lact P a (f.1.1 i); simp only [lact, map_smul, LinearMap.smul_apply]))⟩
  bimoduleOfAction rm
    (fun m p a f ha hf i ↦ by
      change lact P a (f.1.1 i) ∈ P.rightModule.grading (m + p + T.deg i)
      rw [lact_eq_v P ⟨a, ha⟩ ⟨f.1.1 i, hf i⟩]
      exact P.rightModule.mem_grading_congr (by omega) ((P.leftAction.val.action m ⟨a, ha⟩).v _ _ rfl _).2)
    (fun m p a f ha _ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ lact_leibniz P ha (f.1.1 i))))
    (fun a r f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
      have hr : r = (show R from r) • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
      rw [op_smul_eq_smul_of_smul_one rm hr, op_smul_eq_smul_of_smul_one rm hr]
      exact map_smul (lact P a) (show R from r) (f.1.1 i))))

private lemma lact_twistRowFiltBim {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data B α) (ρ₀ : A.Hom (TwistEnd.dga T))
    (w_T : α → ℕ) (hw_T : ∀ j i, T.δ j i ≠ 0 → w_T j < w_T i) (k : ℕ)
    (a : A.A) (f : (twistRowFiltBim T ρ₀ w_T hw_T k).rightModule.M) (i : α) :
    (lact (twistRowFiltBim T ρ₀ w_T hw_T k) a f).1.1 i = lact (TwistEnd.bimodule T ρ₀) a (f.1.1 i) := by
  let J := twistRowFiltBim T ρ₀ w_T hw_T k
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp [lact, map_zero]
  | add a₁ a₂ h₁ h₂ => simp only [lact, map_add, LinearMap.add_apply] at h₁ h₂ ⊢; exact congrArg₂ (· + ·) h₁ h₂
  | @homogeneous m a =>
    induction f using DirectSum.Decomposition.inductionOn J.rightModule.grading with
    | zero => simp [lact, map_zero]
    | add f₁ f₂ h₁ h₂ => rw [map_add]; exact (congrArg₂ (· + ·) h₁ h₂).trans (map_add _ _ _).symm
    | @homogeneous q f =>
      letI : Module A.A J.rightModule.M := twistRowSubP_leftMod T (TwistEnd.bimodule T ρ₀) (k ≤ w_T ·)
      haveI : IsScalarTower R A.A J.rightModule.M := ⟨fun c a' f' ↦ Subtype.ext (Subtype.ext (funext fun i' ↦ by
        change lact (TwistEnd.bimodule T ρ₀) (c • a') (f'.1.1 i') = c • lact (TwistEnd.bimodule T ρ₀) a' (f'.1.1 i')
        simp only [lact, map_smul, LinearMap.smul_apply]))⟩
      rw [lact_eq_v J a f]
      exact congrArg (fun u ↦ u.1.1 i) (bimoduleOfAction_action _ _ _ (fun a' r' f' ↦ Subtype.ext (Subtype.ext (funext fun i' ↦ by
        have hr' : r' = (show R from r') • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
        rw [op_smul_eq_smul_of_smul_one J.rightModule hr', op_smul_eq_smul_of_smul_one J.rightModule hr']
        exact map_smul (lact (TwistEnd.bimodule T ρ₀) a') (show R from r') (f'.1.1 i')))) m q a f)

private lemma lact_twistRowSliceBim {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data B α) (ρ₀ : A.Hom (TwistEnd.dga T)) (s : Finset α)
    (a : A.A) (f : (twistRowSliceBim T ρ₀ s).rightModule.M) (i : α) :
    (lact (twistRowSliceBim T ρ₀ s) a f).1.1 i = lact (TwistEnd.bimodule T ρ₀) a (f.1.1 i) := by
  let J := twistRowSliceBim T ρ₀ s
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp [lact, map_zero]
  | add a₁ a₂ h₁ h₂ => simp only [lact, map_add, LinearMap.add_apply] at h₁ h₂ ⊢; exact congrArg₂ (· + ·) h₁ h₂
  | @homogeneous m a =>
    induction f using DirectSum.Decomposition.inductionOn J.rightModule.grading with
    | zero => simp [lact, map_zero]
    | add f₁ f₂ h₁ h₂ => rw [map_add]; exact (congrArg₂ (· + ·) h₁ h₂).trans (map_add _ _ _).symm
    | @homogeneous q f =>
      letI : Module A.A J.rightModule.M := twistRowSubP_leftMod T (TwistEnd.bimodule T ρ₀) (· ∈ s)
      haveI : IsScalarTower R A.A J.rightModule.M := ⟨fun c a' f' ↦ Subtype.ext (Subtype.ext (funext fun i' ↦ by
        change lact (TwistEnd.bimodule T ρ₀) (c • a') (f'.1.1 i') = c • lact (TwistEnd.bimodule T ρ₀) a' (f'.1.1 i')
        simp only [lact, map_smul, LinearMap.smul_apply]))⟩
      rw [lact_eq_v J a f]
      exact congrArg (fun u ↦ u.1.1 i) (bimoduleOfAction_action _ _ _ (fun a' r' f' ↦ Subtype.ext (Subtype.ext (funext fun i' ↦ by
        have hr' : r' = (show R from r') • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
        rw [op_smul_eq_smul_of_smul_one J.rightModule hr', op_smul_eq_smul_of_smul_one J.rightModule hr']
        exact map_smul (lact (TwistEnd.bimodule T ρ₀) a') (show R from r') (f'.1.1 i')))) m q a f)

private def twistRowFiltEval {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data B α) (ρ₀ : A.Hom (TwistEnd.dga T))
    (w_T : α → ℕ) (hw_T : ∀ j i, T.δ j i ≠ 0 → w_T j < w_T i) (k : ℕ)
    {W : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    (μ : tensorObj (TwistEnd.bimodule T ρ₀) W ⟶ N) :
    tensorObj (twistRowFiltBim T ρ₀ w_T hw_T k) W ⟶ twistRowFiltMod T N w_T hw_T k :=
  let P := TwistEnd.bimodule T ρ₀
  let J := twistRowFiltBim T ρ₀ w_T hw_T k
  descBalanced
    { toLinearMap :=
        { toFun := fun w ↦
            { toFun := fun f ↦ ⟨⟨fun i ↦ μ.toFun (pureT (J := P) W w (f.1.1 i)), fun i ↦ by
                rw [← μ.map_smul, ← (tensorPure P W).map_right w (f.1.1 i) (T.f i), f.1.2 i]⟩,
                fun i hi ↦ by change μ.toFun (pureT (J := P) W w (f.1.1 i)) = 0; rw [f.2 i hi, map_zero, map_zero]⟩
              map_add' := fun f₁ f₂ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
                change μ.toFun (pureT (J := P) W w (f₁.1.1 i + f₂.1.1 i)) =
                  μ.toFun (pureT (J := P) W w (f₁.1.1 i)) + μ.toFun (pureT (J := P) W w (f₂.1.1 i))
                rw [map_add, map_add]))
              map_smul' := fun c f₁ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
                change μ.toFun (pureT (J := P) W w (c • f₁.1.1 i)) = c • μ.toFun (pureT (J := P) W w (f₁.1.1 i))
                rw [map_smul, map_smul])) }
          map_add' := fun w₁ w₂ ↦ LinearMap.ext fun f₁ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
            change μ.toFun (pureT (J := P) W (w₁ + w₂) (f₁.1.1 i)) =
              μ.toFun (pureT (J := P) W w₁ (f₁.1.1 i)) + μ.toFun (pureT (J := P) W w₂ (f₁.1.1 i))
            rw [map_add, LinearMap.add_apply, map_add]))
          map_smul' := fun c w₁ ↦ LinearMap.ext fun f₁ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
            change μ.toFun (pureT (J := P) W (c • w₁) (f₁.1.1 i)) = c • μ.toFun (pureT (J := P) W w₁ (f₁.1.1 i))
            rw [map_smul, LinearMap.smul_apply, map_smul])) }
      map_grading := fun p q w f i ↦ N.mem_grading_congr (by omega)
        (μ.map_grading _ _ ((tensorPure P W).map_grading p (q + T.deg i) w ⟨f.1.1.1 i, f.2 i⟩))
      map_d := fun p w f ↦ by
        induction f using DirectSum.Decomposition.inductionOn J.rightModule.grading with
        | zero => simp [map_zero, smul_zero]
        | add f₁ f₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, smul_add] at h₁ h₂ ⊢; rw [h₁, h₂]; abel
        | @homogeneous q f =>
          refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
          let mfS : twistRowSub T N := ⟨fun i' ↦ μ.toFun (pureT (J := P) W w.1 (f.1.1.1 i')), fun i' ↦ by
            rw [← μ.map_smul, ← (tensorPure P W).map_right w.1 (f.1.1.1 i') (T.f i'), f.1.1.2 i']⟩
          have hmf : mfS ∈ twistRowGr T N (p + q) := fun i' ↦
            N.mem_grading_congr (by omega)
              (μ.map_grading _ _ ((tensorPure P W).map_grading p (q + T.deg i') w ⟨f.1.1.1 i', f.2 i'⟩))
          change ((twistRowMod T (TwistEnd.dga T).idHom N).d mfS).1 i =
            μ.toFun (pureT (J := P) W (W.d w.1) (f.1.1.1 i)) +
              (p.negOnePow : ℤ) • μ.toFun (pureT (J := P) W w.1 (((twistRowMod T (TwistEnd.dga T).idHom P.rightModule).d f.1.1).1 i))
          have hf' : f.1.1 ∈ twistRowGr T P.rightModule q := f.2
          have hdμ : N.d (mfS.1 i) = μ.toFun ((tensorObj P W).d (pureT (J := P) W w.1 (f.1.1.1 i))) :=
            (LinearMap.congr_fun μ.map_d (pureT (J := P) W w.1 (f.1.1.1 i))).symm
          rw [twistRowMod_d_homog T N hmf i, twistRowMod_d_homog T P.rightModule hf' i,
            map_sub, map_sub, map_zsmul, map_zsmul, map_sum, map_sum, smul_sub, smul_smul,
            ← fte_negOnePow_add, hdμ]
          simp only [LinearMap.comp_apply, (tensorPure P W).map_d p w (f.1.1.1 i), map_add, map_zsmul, add_sub_assoc]
          congr 2; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
            change op (T.δ j i) • μ.toFun (pureT (J := P) W w.1 (f.1.1.1 j)) =
              μ.toFun (pureT (J := P) W w.1 (op (T.δ j i) • f.1.1.1 j))
            rw [← μ.map_smul, (tensorPure P W).map_right w.1 (f.1.1.1 j) (T.δ j i)]
      balance := fun p q m w f a ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        have ha : ((J.leftAction.val.action m a).v q (q + m) (by omega) f).1 = lact J a.1 f.1 :=
          (lact_eq_v J a f).symm
        change μ.toFun (pureT (J := P) W (op a.1 • w.1) (f.1.1.1 i)) = μ.toFun (pureT (J := P) W w.1 _)
        rw [ha, lact_twistRowFiltBim, pureT_balance_any P W w.1 a.1 (f.1.1.1 i)]))
      map_right := fun w f r' ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        have hr' : r' = (show R from r') • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
        let z0 : (twistRowFiltMod T N w_T hw_T k).M :=
          ⟨⟨fun l ↦ μ.toFun (pureT (J := P) W w (f.1.1 l)), fun l ↦ by
              rw [← μ.map_smul, ← (tensorPure P W).map_right w (f.1.1 l) (T.f l), f.1.2 l]⟩,
           fun l hl ↦ by change μ.toFun (pureT (J := P) W w (f.1.1 l)) = 0; rw [f.2 l hl, map_zero, map_zero]⟩
        rw [op_smul_eq_smul_of_smul_one J.rightModule hr' f]
        change μ.toFun (pureT (J := P) W w ((show R from r') • f.1.1 i)) = (op r' • z0).1.1 i
        rw [op_smul_eq_smul_of_smul_one (twistRowFiltMod T N w_T hw_T k) hr' z0, map_smul, map_smul]; rfl)) }

private def twistRowSliceEval {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data B α) (ρ₀ : A.Hom (TwistEnd.dga T)) (s : Finset α)
    {W : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    (μ : tensorObj (TwistEnd.bimodule T ρ₀) W ⟶ N) :
    tensorObj (twistRowSliceBim T ρ₀ s) W ⟶ twistRowSliceMod T N s :=
  let P := TwistEnd.bimodule T ρ₀
  let J := twistRowSliceBim T ρ₀ s
  descBalanced
    { toLinearMap :=
        { toFun := fun w ↦
            { toFun := fun f ↦ ⟨⟨fun i ↦ μ.toFun (pureT (J := P) W w (f.1.1 i)), fun i ↦ by
                rw [← μ.map_smul, ← (tensorPure P W).map_right w (f.1.1 i) (T.f i), f.1.2 i]⟩,
                fun i hi ↦ by change μ.toFun (pureT (J := P) W w (f.1.1 i)) = 0; rw [f.2 i hi, map_zero, map_zero]⟩
              map_add' := fun f₁ f₂ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
                change μ.toFun (pureT (J := P) W w (f₁.1.1 i + f₂.1.1 i)) =
                  μ.toFun (pureT (J := P) W w (f₁.1.1 i)) + μ.toFun (pureT (J := P) W w (f₂.1.1 i))
                rw [map_add, map_add]))
              map_smul' := fun c f₁ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
                change μ.toFun (pureT (J := P) W w (c • f₁.1.1 i)) = c • μ.toFun (pureT (J := P) W w (f₁.1.1 i))
                rw [map_smul, map_smul])) }
          map_add' := fun w₁ w₂ ↦ LinearMap.ext fun f₁ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
            change μ.toFun (pureT (J := P) W (w₁ + w₂) (f₁.1.1 i)) =
              μ.toFun (pureT (J := P) W w₁ (f₁.1.1 i)) + μ.toFun (pureT (J := P) W w₂ (f₁.1.1 i))
            rw [map_add, LinearMap.add_apply, map_add]))
          map_smul' := fun c w₁ ↦ LinearMap.ext fun f₁ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
            change μ.toFun (pureT (J := P) W (c • w₁) (f₁.1.1 i)) = c • μ.toFun (pureT (J := P) W w₁ (f₁.1.1 i))
            rw [map_smul, LinearMap.smul_apply, map_smul])) }
      map_grading := fun p q w f i ↦ N.mem_grading_congr (by omega)
        (μ.map_grading _ _ ((tensorPure P W).map_grading p (q + T.deg i) w ⟨f.1.1.1 i, f.2 i⟩))
      map_d := fun p w f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        have hd := LinearMap.congr_fun μ.map_d (pureT (J := P) W w.1 (f.1.1 i))
        rw [LinearMap.comp_apply, LinearMap.comp_apply, (tensorPure P W).map_d p w (f.1.1 i), map_add, map_zsmul] at hd
        exact hd.symm))
      balance := fun p q m w f a ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        have ha : ((J.leftAction.val.action m a).v q (q + m) (by omega) f).1 = lact J a.1 f.1 :=
          (lact_eq_v J a f).symm
        change μ.toFun (pureT (J := P) W (op a.1 • w.1) (f.1.1.1 i)) = μ.toFun (pureT (J := P) W w.1 _)
        rw [ha, lact_twistRowSliceBim, pureT_balance_any P W w.1 a.1 (f.1.1.1 i)]))
      map_right := fun w f r' ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        have hr' : r' = (show R from r') • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
        let z0 : (twistRowSliceMod T N s).M :=
          ⟨⟨fun l ↦ μ.toFun (pureT (J := P) W w (f.1.1 l)), fun l ↦ by
              rw [← μ.map_smul, ← (tensorPure P W).map_right w (f.1.1 l) (T.f l), f.1.2 l]⟩,
           fun l hl ↦ by change μ.toFun (pureT (J := P) W w (f.1.1 l)) = 0; rw [f.2 l hl, map_zero, map_zero]⟩
        rw [op_smul_eq_smul_of_smul_one J.rightModule hr' f]
        change μ.toFun (pureT (J := P) W w ((show R from r') • f.1.1 i)) = (op r' • z0).1.1 i
        rw [op_smul_eq_smul_of_smul_one (twistRowSliceMod T N s) hr' z0, map_smul, map_smul]; rfl)) }

private def flipModuleHom {A : DifferentialGradedAlgebra.{0, 0} R}
    {V₁ V₂ : Bimodule A (degreeZero R R)} (φ : V₁ ⟶ V₂) :
    flipModule V₁ ⟶ flipModule V₂ where
  toFun := (flipUnderlying V₂).symm.toLinearMap.comp (φ.rightHom.toFun.comp (flipUnderlying V₁).toLinearMap)
  map_grading m x hx :=
    flipUnderlying_symm_grading V₂ (φ.rightHom.map_grading m _ ((flipUnderlying_grading V₁ m x).1 hx))
  map_d := LinearMap.ext fun x ↦ by
    change (flipUnderlying V₂).symm (φ.rightHom.toFun (flipUnderlying V₁ ((flipModule V₁).d x))) =
      (flipModule V₂).d ((flipUnderlying V₂).symm (φ.rightHom.toFun (flipUnderlying V₁ x)))
    rw [flipUnderlying_d V₁, flipUnderlying_symm_d V₂,
      show φ.rightHom.toFun (V₁.rightModule.d (flipUnderlying V₁ x)) = V₂.rightModule.d (φ.rightHom.toFun (flipUnderlying V₁ x)) from
        LinearMap.congr_fun φ.rightHom.map_d (flipUnderlying V₁ x)]
  map_smul x a := by
    induction a using DirectSum.Decomposition.inductionOn (oppAlgebra A).grading with
    | zero => simp [MulOpposite.op_zero, zero_smul, map_zero]
    | add a₁ a₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
    | @homogeneous m a =>
      induction x using DirectSum.Decomposition.inductionOn (flipModule V₁).grading with
      | zero => simp [smul_zero, map_zero]
      | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
      | @homogeneous n x =>
        apply (flipUnderlying V₂).injective
        have haA : (opposite R A).equiv a.1 ∈ A.grading m := ((opposite R A).mem_grading_iff m a.1).1 a.2
        have hx1 : flipUnderlying V₁ x.1 ∈ V₁.rightModule.grading n := (flipUnderlying_grading V₁ n x.1).1 x.2
        have hx2 : (flipUnderlying V₂).symm (φ.rightHom.toFun (flipUnderlying V₁ x.1)) ∈ (flipModule V₂).grading n :=
          flipUnderlying_symm_grading V₂ (φ.rightHom.map_grading n _ hx1)
        change φ.rightHom.toFun (flipUnderlying V₁ (op a.1 • x.1)) =
          flipUnderlying V₂ (op a.1 • (flipUnderlying V₂).symm (φ.rightHom.toFun (flipUnderlying V₁ x.1)))
        rw [flipUnderlying_action V₁ a.2 x.2, flipUnderlying_action V₂ a.2 hx2,
          LinearEquiv.apply_symm_apply, Units.smul_def, Units.smul_def, map_zsmul]
        congr 1
        change φ.rightHom.toFun (lact V₁ ((opposite R A).equiv a.1) (flipUnderlying V₁ x.1)) =
          lact V₂ ((opposite R A).equiv a.1) (φ.rightHom.toFun (flipUnderlying V₁ x.1))
        rw [lact_eq_v V₁ ⟨(opposite R A).equiv a.1, haA⟩ ⟨flipUnderlying V₁ x.1, hx1⟩,
          lact_eq_v V₂ ⟨(opposite R A).equiv a.1, haA⟩ ⟨φ.rightHom.toFun (flipUnderlying V₁ x.1), φ.rightHom.map_grading n _ hx1⟩]
        exact φ.map_left m n ⟨(opposite R A).equiv a.1, haA⟩ ⟨flipUnderlying V₁ x.1, hx1⟩

private lemma bimoduleTensor_splitSes {A : DifferentialGradedAlgebra.{0, 0} R}
    {V₁ V₂ V₃ : Bimodule A (degreeZero R R)} (W : DifferentialGradedModule.{0, 0, 0} A)
    (ι : V₁ ⟶ V₂) (π : V₂ ⟶ V₃)
    (ret : V₂.rightModule.M →ₗ[R] V₁.rightModule.M) (sec : V₃.rightModule.M →ₗ[R] V₂.rightModule.M)
    (hret_gr : ∀ m x, x ∈ V₂.rightModule.grading m → ret x ∈ V₁.rightModule.grading m)
    (hsec_gr : ∀ m z, z ∈ V₃.rightModule.grading m → sec z ∈ V₂.rightModule.grading m)
    (hret_l : ∀ a x, ret (lact V₂ a x) = lact V₁ a (ret x))
    (hsec_l : ∀ a z, sec (lact V₃ a z) = lact V₂ a (sec z))
    (hri : ∀ x, ret (ι.rightHom.toFun x) = x) (hps : ∀ z, π.rightHom.toFun (sec z) = z)
    (hpi : ∀ x, π.rightHom.toFun (ι.rightHom.toFun x) = 0)
    (hsp : ∀ x, ι.rightHom.toFun (ret x) + sec (π.rightHom.toFun x) = x) :
    let iW := tensorHomOfBimoduleHom ι W
    let pW := tensorHomOfBimoduleHom π W
    (∀ x, pW.toFun (iW.toFun x) = 0) ∧
    (∀ {x x'}, iW.toFun x = iW.toFun x' → x = x') ∧
    (∀ (m : ℤ) (z : (tensorObj V₃ W).M), z ∈ (tensorObj V₃ W).grading m →
      ∃ x : (tensorObj V₂ W).M, x ∈ (tensorObj V₂ W).grading m ∧ pW.toFun x = z) ∧
    (∀ (m : ℤ) (x : (tensorObj V₂ W).M), x ∈ (tensorObj V₂ W).grading m → pW.toFun x = 0 →
      ∃ a : (tensorObj V₁ W).M, a ∈ (tensorObj V₁ W).grading m ∧ iW.toFun a = x) := by
  let mkOpp : ∀ {U₁ U₂ : Bimodule A (degreeZero R R)} (g : U₁.rightModule.M →ₗ[R] U₂.rightModule.M),
      (∀ m x, x ∈ U₁.rightModule.grading m → g x ∈ U₂.rightModule.grading m) →
      (∀ a x, g (lact U₁ a x) = lact U₂ a (g x)) →
      (dgCategory.{0, 0, 0} (oppAlgebra A)).Hom (flipModule U₁) (flipModule U₂) 0 := by
    intro U₁ U₂ g hgr hl
    refine mkDeg0Hom ((flipUnderlying U₂).symm.toLinearMap.comp (g.comp (flipUnderlying U₁).toLinearMap))
      (fun m x hx ↦ flipUnderlying_symm_grading U₂ (hgr m _ ((flipUnderlying_grading U₁ m x).1 hx)))
      (fun a x ↦ ?_)
    induction a using DirectSum.Decomposition.inductionOn (oppAlgebra A).grading with
    | zero => simp [MulOpposite.op_zero, zero_smul, map_zero]
    | add a₁ a₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
    | @homogeneous m a =>
      induction x using DirectSum.Decomposition.inductionOn (flipModule U₁).grading with
      | zero => simp [smul_zero, map_zero]
      | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
      | @homogeneous n x =>
        apply (flipUnderlying U₂).injective
        have hx1 := (flipUnderlying_grading U₁ n x.1).1 x.2
        have hx2 := flipUnderlying_symm_grading U₂ (hgr n _ hx1)
        change g (flipUnderlying U₁ (op a.1 • x.1)) = flipUnderlying U₂ (op a.1 • (flipUnderlying U₂).symm (g (flipUnderlying U₁ x.1)))
        rw [flipUnderlying_action U₁ a.2 x.2, flipUnderlying_action U₂ a.2 hx2, LinearEquiv.apply_symm_apply, Units.smul_def, Units.smul_def, map_zsmul]
        exact congrArg _ (hl _ _)
  let retO := mkOpp ret hret_gr hret_l
  let secO := mkOpp sec hsec_gr hsec_l
  obtain ⟨h1, h2, h3, h4⟩ := tensorComp_splitSes (flip W) (flipModuleHom ι) (flipModuleHom π) retO secO
    (fun x ↦ by apply (flipUnderlying V₁).injective; simp [retO, mkOpp, mkDeg0Hom, flipModuleHom, hri])
    (fun z ↦ by apply (flipUnderlying V₃).injective; simp [secO, mkOpp, mkDeg0Hom, flipModuleHom, hps])
    (fun x ↦ by apply (flipUnderlying V₃).injective; simp [flipModuleHom, hpi])
    (fun x ↦ by apply (flipUnderlying V₂).injective; simp [retO, secO, mkOpp, mkDeg0Hom, flipModuleHom, hsp])
  have hnat : ∀ {U₁ U₂ : Bimodule A (degreeZero R R)} (φ : U₁ ⟶ U₂),
      tensorHomOfBimoduleHom φ W ≫ (tensorFlipIso U₂ W).hom =
        (tensorFlipIso U₁ W).hom ≫ (tensorCompFunctor (flip W)).map (flipModuleHom φ) := fun {U₁ U₂} φ ↦ by
    refine tensorObj_hom_ext' U₁ W _ _ fun w v ↦ ?_
    induction w using DirectSum.Decomposition.inductionOn W.grading with
    | zero => simp [map_zero, LinearMap.zero_apply]
    | add w₁ w₂ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | @homogeneous p w =>
      induction v using DirectSum.Decomposition.inductionOn U₁.rightModule.grading with
      | zero => simp [map_zero]
      | add v₁ v₂ ha hb => simp only [map_add, ha, hb]
      | @homogeneous q v =>
        change (psi U₂ W).toFun ((tensorHomOfBimoduleHom φ W).toFun (pureT (J := U₁) W w.1 v.1)) =
          ((tensorCompFunctor (flip W)).map (flipModuleHom φ)).toFun ((psi U₁ W).toFun (pureT (J := U₁) W w.1 v.1))
        rw [tensorHomOfBimoduleHom_pure, psi_pure, psi_pure, psiLinear_apply_mem U₁ W w.2 v.2,
          psiLinear_apply_mem U₂ W w.2 (φ.rightHom.map_grading q v.1 v.2),
          flipTensorPure_apply, flipTensorPure_apply, map_smul, tensorCompFunctor_map_pure' (flip W)]
        exact congrArg (fun u ↦ (((p * q).negOnePow : ℤ) : R) • pureT (J := flip W) (flipModule U₂) u w.1) (by
          apply (flipUnderlying U₂).injective
          change φ.rightHom.toFun v.1 = φ.rightHom.toFun (flipUnderlying U₁ ((flipUnderlying U₁).symm v.1))
          rw [LinearEquiv.apply_symm_apply])
  have hn1 : ∀ x, (tensorFlipIso V₂ W).hom.toFun ((tensorHomOfBimoduleHom ι W).toFun x) =
      ((tensorCompFunctor (flip W)).map (flipModuleHom ι)).toFun ((tensorFlipIso V₁ W).hom.toFun x) :=
    fun x ↦ LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (hnat ι)) x
  have hn2 : ∀ x, (tensorFlipIso V₃ W).hom.toFun ((tensorHomOfBimoduleHom π W).toFun x) =
      ((tensorCompFunctor (flip W)).map (flipModuleHom π)).toFun ((tensorFlipIso V₂ W).hom.toFun x) :=
    fun x ↦ LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (hnat π)) x
  have he_inv_hom : ∀ {U : Bimodule A (degreeZero R R)} (t : (tensorObj U W).M),
      (tensorFlipIso U W).inv.toFun ((tensorFlipIso U W).hom.toFun t) = t := fun t ↦
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (tensorFlipIso _ W).hom_inv_id) t
  have he_hom_inv : ∀ {U : Bimodule A (degreeZero R R)} (t : (tensorObj (flip W) (flipModule U)).M),
      (tensorFlipIso U W).hom.toFun ((tensorFlipIso U W).inv.toFun t) = t := fun t ↦
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (tensorFlipIso _ W).inv_hom_id) t
  refine ⟨fun x ↦ ?_, fun {x x'} h ↦ ?_, fun m z hz ↦ ?_, fun m x hx hpx ↦ ?_⟩
  · have := hn2 ((tensorHomOfBimoduleHom ι W).toFun x)
    rw [hn1 x, h1] at this
    have := congrArg (tensorFlipIso V₃ W).inv.toFun this; rwa [he_inv_hom, map_zero] at this
  · have hc : (tensorFlipIso V₂ W).hom.toFun ((tensorHomOfBimoduleHom ι W).toFun x) =
        (tensorFlipIso V₂ W).hom.toFun ((tensorHomOfBimoduleHom ι W).toFun x') :=
      congrArg (tensorFlipIso V₂ W).hom.toFun h
    rw [hn1 x, hn1 x'] at hc
    have := congrArg (tensorFlipIso V₁ W).inv.toFun (h2 hc); rwa [he_inv_hom, he_inv_hom] at this
  · obtain ⟨y, hy, hpy⟩ := h3 m ((tensorFlipIso V₃ W).hom.toFun z) ((tensorFlipIso V₃ W).hom.map_grading m z hz)
    refine ⟨(tensorFlipIso V₂ W).inv.toFun y, (tensorFlipIso V₂ W).inv.map_grading m y hy, ?_⟩
    have := hn2 ((tensorFlipIso V₂ W).inv.toFun y)
    rw [he_hom_inv, hpy] at this
    have := congrArg (tensorFlipIso V₃ W).inv.toFun this; rwa [he_inv_hom, he_inv_hom] at this
  · have h0 : ((tensorCompFunctor (flip W)).map (flipModuleHom π)).toFun ((tensorFlipIso V₂ W).hom.toFun x) = 0 := by
      have := hn2 x
      rw [hpx, map_zero] at this; exact this.symm
    obtain ⟨b, hb, hib⟩ := h4 m ((tensorFlipIso V₂ W).hom.toFun x) ((tensorFlipIso V₂ W).hom.map_grading m x hx) h0
    refine ⟨(tensorFlipIso V₁ W).inv.toFun b, (tensorFlipIso V₁ W).inv.map_grading m b hb, ?_⟩
    have := hn1 ((tensorFlipIso V₁ W).inv.toFun b)
    rw [he_hom_inv, hib] at this
    have := congrArg (tensorFlipIso V₂ W).inv.toFun this; rwa [he_inv_hom, he_inv_hom] at this

private lemma twistRowSliceEval_qi_singleton {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data B α) (ρ₀ : A.Hom (TwistEnd.dga T)) (i₀ : α)
    {W : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    (μ : tensorObj (TwistEnd.bimodule T ρ₀) W ⟶ N)
    (hμ : QuasiIso ((forgetToCochainComplex B).map μ)) :
    QuasiIso ((forgetToCochainComplex (groundDGA R)).map (twistRowSliceEval T ρ₀ {i₀} μ)) := by
  let P := TwistEnd.bimodule T ρ₀
  let d := T.deg i₀
  let e := T.f i₀
  have he0 := T.f_mem i₀; have hei := T.f_idem i₀; have hed := T.f_d i₀
  let Y := leftIdemCut P e he0 hei hed
  let J := twistRowSliceBim T ρ₀ {i₀}
  let mkS : ∀ {M : DifferentialGradedModule.{0, 0, 0} B}, idemCornerSub M e →ₗ[R] twistRowSubP T M (· ∈ ({i₀} : Finset α)) :=
    fun {M} ↦
      { toFun := fun x ↦ ⟨⟨fun i ↦ if i = i₀ then x.1 else 0, fun i ↦ by
          dsimp only; split_ifs with h; subst h; exact x.2; exact smul_zero _⟩,
          fun i hi ↦ by have : i ≠ i₀ := fun h ↦ hi (Finset.mem_singleton.mpr h); simp [this]⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          change (if i = i₀ then x₁.1 + x₂.1 else 0) = (if i = i₀ then x₁.1 else 0) + (if i = i₀ then x₂.1 else 0)
          split_ifs <;> simp))
        map_smul' := fun c x₁ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          change (if i = i₀ then c • x₁.1 else 0) = c • (if i = i₀ then x₁.1 else 0)
          split_ifs <;> simp)) }
  let evS : ∀ {M : DifferentialGradedModule.{0, 0, 0} B}, twistRowSubP T M (· ∈ ({i₀} : Finset α)) →ₗ[R] idemCornerSub M e :=
    fun {M} ↦ { toFun := fun f ↦ ⟨f.1.1 i₀, f.1.2 i₀⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev_mk : ∀ {M : DifferentialGradedModule.{0, 0, 0} B} (x : idemCornerSub M e), evS (mkS x) = x := fun x ↦
    Subtype.ext (by simp [evS, mkS])
  have hmk_ev : ∀ {M : DifferentialGradedModule.{0, 0, 0} B} (f : twistRowSubP T M (· ∈ ({i₀} : Finset α))), mkS (evS f) = f := fun f ↦
    Subtype.ext (Subtype.ext (funext fun i ↦ by
      by_cases h : i = i₀; subst h; simp [evS, mkS]
      simp [evS, mkS, h, f.2 i (fun hm ↦ h (Finset.mem_singleton.mp hm))]))
  let φ_src : flipModule J ≅ Y.shift d :=
    let toF : (flipModule J).M →ₗ[R] (Y.shift d).M :=
      (degSignOp (Y.shift d) d).comp (evS.comp (flipUnderlying J).toLinearMap)
    let invF : (Y.shift d).M →ₗ[R] (flipModule J).M :=
      (flipUnderlying J).symm.toLinearMap.comp (mkS.comp (degSignOp (Y.shift d) d))
    dgIsoOfInv
      { toFun := toF
        map_grading := fun m x hx ↦ degSignOp_mem (Y.shift d) d ((flipUnderlying_grading J m x).1 hx i₀)
        map_d := LinearMap.ext fun x ↦ by
          change degSignOp (Y.shift d) d (evS (flipUnderlying J ((flipModule J).d x))) =
            (d.negOnePow : ℤ) • Y.d (degSignOp (Y.shift d) d (evS (flipUnderlying J x)))
          rw [flipUnderlying_d J]
          have hd_ev : evS (J.rightModule.d (flipUnderlying J x)) = Y.d (evS (flipUnderlying J x)) := rfl
          rw [hd_ev]
          have hds := degSignOp_d (Y.shift d) d (evS (flipUnderlying J x))
          change degSignOp (Y.shift d) d ((d.negOnePow : ℤ) • Y.d (evS (flipUnderlying J x))) =
            (d.negOnePow : ℤ) • (d.negOnePow : ℤ) • Y.d (degSignOp (Y.shift d) d (evS (flipUnderlying J x))) at hds
          rw [map_zsmul] at hds
          have := congrArg ((d.negOnePow : ℤ) • ·) hds
          rwa [smul_smul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul, one_zsmul] at this
        map_smul := fun x a ↦ by
          induction a using DirectSum.Decomposition.inductionOn (oppAlgebra A).grading with
          | zero => simp [MulOpposite.op_zero, zero_smul, map_zero]
          | add a₁ a₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
          | @homogeneous n a =>
            induction x using DirectSum.Decomposition.inductionOn (flipModule J).grading with
            | zero => simp [smul_zero, map_zero]
            | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
            | @homogeneous m x =>
              apply Subtype.ext
              have hxJ := (flipUnderlying_grading J m x.1).1 x.2
              have haA : (opposite R A).equiv a.1 ∈ A.grading n := ((opposite R A).mem_grading_iff n a.1).1 a.2
              have ha_eq : a.1 = rev A ((opposite R A).equiv a.1) := ((rev A).apply_symm_apply a.1).symm
              change (degSignOp (Y.shift d) d (evS (flipUnderlying J (op a.1 • x.1)))).1 =
                (op a.1 • degSignOp (Y.shift d) d (evS (flipUnderlying J x.1))).1
              rw [degSignOp_of_mem (Y.shift d) d (show evS (flipUnderlying J (op a.1 • x.1)) ∈ (Y.shift d).grading (m + n) from
                    (flipUnderlying_grading J (m + n) _).1 ((flipModule J).smul_mem m n _ _ x.2 a.2) i₀),
                degSignOp_of_mem (Y.shift d) d (show evS (flipUnderlying J x.1) ∈ (Y.shift d).grading m from hxJ i₀),
                flipUnderlying_action J a.2 x.2]
              rw [Units.smul_def, map_zsmul, smul_comm (op a.1)]
              change ((d * (m + n)).negOnePow : ℤ) • (((n * m).negOnePow : ℤ) • (lact J ((opposite R A).equiv a.1) (flipUnderlying J x.1)).1.1 i₀) =
                ((d * m).negOnePow : ℤ) • (op a.1 • (show Y.M from evS (flipUnderlying J x.1))).1
              rw [lact_twistRowSliceBim, ha_eq, leftIdemCut_op_rev_smul P e he0 hei hed haA (hxJ i₀),
                smul_smul, smul_smul, ← fte_negOnePow_add, ← fte_negOnePow_add,
                show d * (m + n) + n * m = d * m + n * (m + d) by ring,
                show (opposite R A).equiv (rev A ((opposite R A).equiv a.1)) = (opposite R A).equiv a.1 from
                  LinearEquiv.apply_symm_apply _ _]; rfl }
      invF
      (fun x ↦ by
        apply (flipUnderlying J).injective
        change mkS (degSignOp (Y.shift d) d (degSignOp (Y.shift d) d (evS (flipUnderlying J x)))) = _
        rw [degSignOp_invol, hmk_ev])
      (fun y ↦ by
        change degSignOp (Y.shift d) d (evS (flipUnderlying J ((flipUnderlying J).symm (mkS (degSignOp (Y.shift d) d y))))) = y
        rw [LinearEquiv.apply_symm_apply, hev_mk, degSignOp_invol])
      (fun m y hy ↦ flipUnderlying_symm_grading J fun i ↦ by
        have hy' : degSignOp (Y.shift d) d y ∈ (Y.shift d).grading m := degSignOp_mem (Y.shift d) d hy
        change (mkS (degSignOp (Y.shift d) d y)).1.1 i ∈ P.rightModule.grading (m + T.deg i)
        by_cases h : i = i₀
        · subst h; simp only [mkS, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]; exact hy'
        · simp [mkS, h])
  let φ_tgt : twistRowSliceMod T N {i₀} ≅ (idemCorner N e he0 hed).shift d :=
    let Z := (idemCorner N e he0 hed).shift d
    dgIsoOfInv
      { toFun := (degSignOp Z d).comp evS
        map_grading := fun m f hf ↦ degSignOp_mem Z d (hf i₀)
        map_d := LinearMap.ext fun f ↦ by
          change degSignOp Z d (evS ((twistRowSliceMod T N {i₀}).d f)) = (d.negOnePow : ℤ) • (idemCorner N e he0 hed).d (degSignOp Z d (evS f))
          have hds := degSignOp_d Z d (evS f)
          change degSignOp Z d ((d.negOnePow : ℤ) • (idemCorner N e he0 hed).d (evS f)) =
            (d.negOnePow : ℤ) • (d.negOnePow : ℤ) • (idemCorner N e he0 hed).d (degSignOp Z d (evS f)) at hds
          rw [map_zsmul] at hds
          have := congrArg ((d.negOnePow : ℤ) • ·) hds
          rwa [smul_smul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul, one_zsmul] at this
        map_smul := fun f r' ↦ by
          have hr' : r' = (show R from r') • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
          rw [op_smul_eq_smul_of_smul_one (twistRowSliceMod T N {i₀}) hr', op_smul_eq_smul_of_smul_one Z hr', map_smul] }
      (mkS.comp (degSignOp Z d))
      (fun f ↦ by change mkS (degSignOp Z d (degSignOp Z d (evS f))) = f; rw [degSignOp_invol, hmk_ev])
      (fun z ↦ by change degSignOp Z d (evS (mkS (degSignOp Z d z))) = z; rw [hev_mk, degSignOp_invol])
      (fun m z hz i ↦ by
        have hz' := degSignOp_mem Z d hz
        change (mkS (degSignOp Z d z)).1.1 i ∈ N.grading (m + T.deg i)
        by_cases h : i = i₀
        · subst h; simp only [mkS, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]; exact hz'
        · simp [mkS, h])
  let rhs : tensorObj J W ⟶ (idemCorner N e he0 hed).shift d :=
    (tensorFlipIso J W).hom ≫
      (tensorCompFunctor (flip W)).map φ_src.hom ≫
      (tensorShiftIso (flip W) Y d).val.inv ≫
      DifferentialGradedModule.shiftMap ((tensorUnflipModIso W Y).hom ≫
        (unflipCornerIso W P e he0 hei hed).hom ≫ idemCornerMap μ e he0 hed) d
  have hsq : twistRowSliceEval T ρ₀ {i₀} μ ≫ φ_tgt.hom = rhs := by
    refine tensorObj_hom_ext' J W _ _ fun w f ↦ ?_
    induction w using DirectSum.Decomposition.inductionOn W.grading with
    | zero => simp [map_zero, LinearMap.zero_apply]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | @homogeneous p w =>
      induction f using DirectSum.Decomposition.inductionOn J.rightModule.grading with
      | zero => simp [map_zero]
      | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | @homogeneous q f =>
        apply Subtype.ext
        have hl : ((twistRowSliceEval T ρ₀ {i₀} μ ≫ φ_tgt.hom).toFun (pureT (J := J) W w.1 f.1)).1 =
            ((d * (p + q)).negOnePow : ℤ) • μ.toFun (pureT (J := P) W w.1 (f.1.1.1 i₀)) := by
          change (degSignOp ((idemCorner N e he0 hed).shift d) d (evS ((twistRowSliceEval T ρ₀ {i₀} μ).toFun (pureT (J := J) W w.1 f.1)))).1 = _
          dsimp only [twistRowSliceEval]; rw [descBalanced_pure]
          let e0 : ((idemCorner N e he0 hed).shift d).M :=
            ⟨μ.toFun (pureT (J := P) W w.1 (f.1.1.1 i₀)), by
              change op e • μ.toFun (pureT (J := P) W w.1 (f.1.1.1 i₀)) = _
              rw [← μ.map_smul, ← (tensorPure P W).map_right w.1 (f.1.1.1 i₀) e, f.1.1.2 i₀]⟩
          have hmem : e0 ∈ ((idemCorner N e he0 hed).shift d).grading (p + q) := by
            change μ.toFun (pureT (J := P) W w.1 (f.1.1.1 i₀)) ∈ N.grading (p + q + d)
            exact N.mem_grading_congr (by omega)
              (μ.map_grading _ _ ((tensorPure P W).map_grading p (q + d) w ⟨f.1.1.1 i₀, f.2 i₀⟩))
          change (degSignOp ((idemCorner N e he0 hed).shift d) d e0).1 = _
          rw [degSignOp_of_mem _ d hmem]; rfl
        rw [hl]
        have hsh_inv : ∀ (y : Y.M) (x : W.M), (tensorShiftIso (flip W) Y d).val.inv.toFun
            (pureT (J := flip W) (Y.shift d) y x) = pureT (J := flip W) Y y x := fun y x ↦ by
          have hinj := (tensorShiftIso (flip W) Y d).val.hom_inv_id
          have h1 : ∀ t, (tensorShiftIso (flip W) Y d).val.inv.toFun ((tensorShiftIso (flip W) Y d).val.hom.toFun t) = t :=
            fun t ↦ LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hinj) t
          have := (tensorShiftIso (flip W) Y d).property y x
          rw [← this, h1]
        change _ = ((((tensorUnflipModIso W Y).hom ≫ (unflipCornerIso W P e he0 hei hed).hom ≫ idemCornerMap μ e he0 hed).toFun
            ((tensorShiftIso (flip W) Y d).val.inv.toFun (((tensorCompFunctor (flip W)).map φ_src.hom).toFun
              ((psi J W).toFun (pureT (J := J) W w.1 f.1)))))).1
        rw [psi_pure, psiLinear_apply_mem J W w.2 f.2, flipTensorPure_apply, map_smul, map_smul, map_smul,
          SetLike.val_smul, tensorCompFunctor_map_pure' (flip W)]
        have hφ : φ_src.hom.toFun ((flipUnderlying J).symm f.1) = ((d * q).negOnePow : ℤ) • evS f.1 := by
          change degSignOp (Y.shift d) d (evS (flipUnderlying J ((flipUnderlying J).symm f.1))) = _
          rw [LinearEquiv.apply_symm_apply, degSignOp_of_mem (Y.shift d) d (show evS f.1 ∈ (Y.shift d).grading q from f.2 i₀)]
        rw [hφ, map_zsmul, LinearMap.smul_apply, map_zsmul, map_zsmul, show ∀ (k : ℤ) (z : (idemCorner N e he0 hed).M), (k • z).1 = k • z.1 from fun _ _ ↦ rfl, hsh_inv]
        change _ = (((p * q).negOnePow : ℤ) : R) • ((d * q).negOnePow : ℤ) •
          ((idemCornerMap μ e he0 hed).toFun ((unflipCornerIso W P e he0 hei hed).hom.toFun
            ((tensorUnflipModIso W Y).hom.toFun (pureT (J := flip W) Y (evS f.1) w.1)))).1
        rw [tensorUnflipModIso_hom_pure W Y (show evS f.1 ∈ Y.grading (q + d) from f.2 i₀) w.2,
          map_smul, map_smul, SetLike.val_smul]
        dsimp only [unflipCornerIso, dgIsoOfInv, idemCornerMap]; rw [descBalanced_pure]
        simp only [Int.cast_smul_eq_zsmul R, smul_smul, ← fte_negOnePow_add]
        congr 2; exact Units.ext (by
          rw [show p * q + (d * q + (q + d) * p) = d * (p + q) + 2 * (p * q) by ring,
            fte_negOnePow_add, fte_negOnePow_two_mul, mul_one])
  have hrhs_qi : QuasiIso ((forgetToCochainComplex (groundDGA R)).map rhs) := by
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (tensorUnflipModIso W Y).hom) := ((toDerivedCategory' (groundDGA R)).mapIso _).isIso_hom
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (unflipCornerIso W P e he0 hei hed).hom) := ((toDerivedCategory' (groundDGA R)).mapIso _).isIso_hom
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (idemCornerMap μ e he0 hed)) :=
      isIso_derived_of_qi _ (isQuasiIso_idemCornerMap μ e he0 hed hei hμ)
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map ((tensorUnflipModIso W Y).hom ≫
        (unflipCornerIso W P e he0 hei hed).hom ≫ idemCornerMap μ e he0 hed)) := by
      simp only [Functor.map_comp]; exact IsIso.comp_isIso
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (DifferentialGradedModule.shiftMap ((tensorUnflipModIso W Y).hom ≫
        (unflipCornerIso W P e he0 hei hed).hom ≫ idemCornerMap μ e he0 hed) d)) :=
      isIso_derived_of_qi _ (isQuasiIso_shiftMap _ d (qi_of_isIso_derived _ inferInstance))
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (tensorFlipIso J W).hom) := ((toDerivedCategory' (groundDGA R)).mapIso _).isIso_hom
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map ((tensorCompFunctor (flip W)).map φ_src.hom)) :=
      ((toDerivedCategory' (groundDGA R)).mapIso ((tensorCompFunctor (flip W)).mapIso φ_src)).isIso_hom
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (tensorShiftIso (flip W) Y d).val.inv) :=
      ((toDerivedCategory' (groundDGA R)).mapIso (tensorShiftIso (flip W) Y d).val.symm).isIso_hom
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map rhs) := by
      dsimp only [rhs]; simp only [Functor.map_comp]; exact IsIso.comp_isIso
    exact qi_of_isIso_derived rhs inferInstance
  haveI : IsIso ((toDerivedCategory' (groundDGA R)).map φ_tgt.hom) := ((toDerivedCategory' (groundDGA R)).mapIso φ_tgt).isIso_hom
  haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (twistRowSliceEval T ρ₀ {i₀} μ) ≫
      (toDerivedCategory' (groundDGA R)).map φ_tgt.hom) := by
    rw [← Functor.map_comp, hsq]; exact isIso_derived_of_qi rhs hrhs_qi
  haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (twistRowSliceEval T ρ₀ {i₀} μ)) :=
    IsIso.of_isIso_comp_right _ ((toDerivedCategory' (groundDGA R)).map φ_tgt.hom)
  exact qi_of_isIso_derived _ inferInstance

private lemma twistRowSliceEval_qi {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data B α) (ρ₀ : A.Hom (TwistEnd.dga T))
    {W : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    (μ : tensorObj (TwistEnd.bimodule T ρ₀) W ⟶ N)
    (hμ : QuasiIso ((forgetToCochainComplex B).map μ)) (s : Finset α) :
    QuasiIso ((forgetToCochainComplex (groundDGA R)).map (twistRowSliceEval T ρ₀ s μ)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0_src : ∀ x : (tensorObj (twistRowSliceBim T ρ₀ ∅) W).M, x = 0 := LinearMap.congr_fun
      (tensorObj_linearMap_ext (twistRowSliceBim T ρ₀ ∅) W LinearMap.id 0 fun _ f ↦ by
        have hf : f = 0 := Subtype.ext (Subtype.ext (funext fun i ↦ f.2 i (Finset.notMem_empty i)))
        rw [hf, map_zero]; rfl)
    have h0_tgt : ∀ y : (twistRowSliceMod T N ∅).M, y = 0 := fun y ↦
      Subtype.ext (Subtype.ext (funext fun i ↦ y.2 i (Finset.notMem_empty i)))
    exact DifferentialGradedModule.quasiIso_of_isQuasiIsomorphism _ fun m ↦
      ⟨fun y _ _ ↦ ⟨0, Submodule.zero_mem _, map_zero _, 0, Submodule.zero_mem _, by rw [h0_tgt y]; simp⟩,
       fun x _ _ _ ↦ ⟨0, Submodule.zero_mem _, by rw [h0_src x, map_zero]⟩⟩
  | @insert a t hat ih =>
    let ιB : twistRowSliceBim T ρ₀ {a} ⟶ twistRowSliceBim T ρ₀ (insert a t) :=
      { rightHom :=
          { toFun :=
              { toFun := fun f ↦ ⟨f.1, fun i hi ↦ f.2 i fun hm ↦ hi (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hm)))⟩
                map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
            map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hf ↦ hf, map_d := rfl }
        map_left := fun m p x f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          rw [← lact_eq_v (twistRowSliceBim T ρ₀ {a}) x f, ← lact_eq_v (twistRowSliceBim T ρ₀ (insert a t)) x _]
          change (lact (twistRowSliceBim T ρ₀ {a}) x.1 f.1).1.1 i =
            (lact (twistRowSliceBim T ρ₀ (insert a t)) x.1 ⟨f.1.1, fun i' hi' ↦ f.1.2 i' fun hm ↦ hi' (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hm)))⟩).1.1 i
          rw [lact_twistRowSliceBim, lact_twistRowSliceBim])) }
    let πB : twistRowSliceBim T ρ₀ (insert a t) ⟶ twistRowSliceBim T ρ₀ t :=
      { rightHom :=
          { toFun :=
              { toFun := fun f ↦ ⟨⟨fun i ↦ if i ∈ t then f.1.1 i else 0, fun i ↦ by dsimp only; split_ifs; exact f.1.2 i; exact smul_zero _⟩,
                  fun i hi ↦ by simp [hi]⟩
                map_add' := fun f₁ f₂ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
                  change (if i ∈ t then f₁.1.1 i + f₂.1.1 i else 0) = (if i ∈ t then f₁.1.1 i else 0) + (if i ∈ t then f₂.1.1 i else 0)
                  split_ifs <;> simp))
                map_smul' := fun c f₁ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
                  change (if i ∈ t then c • f₁.1.1 i else 0) = c • (if i ∈ t then f₁.1.1 i else 0)
                  split_ifs <;> simp)) }
            map_smul := fun f r' ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
              have hr' : r' = (show R from r') • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
              dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
              rw [op_smul_eq_smul_of_smul_one (twistRowSliceMod T _ (insert a t)) hr' f,
                op_smul_eq_smul_of_smul_one (twistRowSliceMod T _ t) hr']
              change (if i ∈ t then (show R from r') • f.1.1 i else 0) = (show R from r') • (if i ∈ t then f.1.1 i else 0)
              split_ifs <;> simp))
            map_grading := fun m f hf i ↦ by change (if i ∈ t then f.1.1 i else 0) ∈ _; split_ifs; exact hf i; exact Submodule.zero_mem _
            map_d := LinearMap.ext fun f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
              change (if i ∈ t then (TwistCol.module T).d (f.1.1 i) else 0) = (TwistCol.module T).d (if i ∈ t then f.1.1 i else 0)
              split_ifs <;> simp)) }
        map_left := fun m p x f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          rw [← lact_eq_v (twistRowSliceBim T ρ₀ (insert a t)) x f, ← lact_eq_v (twistRowSliceBim T ρ₀ t) x _]
          change (if i ∈ t then (lact (twistRowSliceBim T ρ₀ (insert a t)) x.1 f.1).1.1 i else 0) =
            (lact (twistRowSliceBim T ρ₀ t) x.1 _).1.1 i
          rw [lact_twistRowSliceBim, lact_twistRowSliceBim]
          change (if i ∈ t then lact (TwistEnd.bimodule T ρ₀) x.1 (f.1.1.1 i) else 0) =
            lact (TwistEnd.bimodule T ρ₀) x.1 (if i ∈ t then f.1.1.1 i else 0)
          split_ifs <;> simp)) }
    let ret : (twistRowSliceBim T ρ₀ (insert a t)).rightModule.M →ₗ[R] (twistRowSliceBim T ρ₀ {a}).rightModule.M :=
      { toFun := fun f ↦ ⟨⟨fun i ↦ if i = a then f.1.1 i else 0, fun i ↦ by dsimp only; split_ifs; exact f.1.2 i; exact smul_zero _⟩,
          fun i hi ↦ by simp [Finset.mem_singleton.not.mp hi]⟩
        map_add' := fun f₁ f₂ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          change (if i = a then f₁.1.1 i + f₂.1.1 i else 0) = (if i = a then f₁.1.1 i else 0) + (if i = a then f₂.1.1 i else 0)
          split_ifs <;> simp))
        map_smul' := fun c f₁ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          change (if i = a then c • f₁.1.1 i else 0) = c • (if i = a then f₁.1.1 i else 0)
          split_ifs <;> simp)) }
    let sec : (twistRowSliceBim T ρ₀ t).rightModule.M →ₗ[R] (twistRowSliceBim T ρ₀ (insert a t)).rightModule.M :=
      { toFun := fun f ↦ ⟨f.1, fun i hi ↦ f.2 i fun hm ↦ hi (Finset.mem_insert_of_mem hm)⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    obtain ⟨hpiX, hiX, hpX, hXex⟩ := bimoduleTensor_splitSes W ιB πB ret sec
      (fun m f hf i ↦ by change (if i = a then f.1.1 i else 0) ∈ _; split_ifs; exact hf i; exact Submodule.zero_mem _)
      (fun _ _ hf ↦ hf)
      (fun x f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        change (if i = a then (lact (twistRowSliceBim T ρ₀ (insert a t)) x f).1.1 i else 0) =
          (lact (twistRowSliceBim T ρ₀ {a}) x (ret f)).1.1 i
        rw [lact_twistRowSliceBim, lact_twistRowSliceBim]
        change (if i = a then lact (TwistEnd.bimodule T ρ₀) x (f.1.1 i) else 0) =
          lact (TwistEnd.bimodule T ρ₀) x (if i = a then f.1.1 i else 0)
        split_ifs <;> simp)))
      (fun x f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        change (lact (twistRowSliceBim T ρ₀ t) x f).1.1 i = (lact (twistRowSliceBim T ρ₀ (insert a t)) x (sec f)).1.1 i
        rw [lact_twistRowSliceBim, lact_twistRowSliceBim]; rfl)))
      (fun f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        change (if i = a then f.1.1 i else 0) = f.1.1 i
        by_cases h : i = a
        · rw [if_pos h]
        · rw [if_neg h, f.2 i (Finset.mem_singleton.not.mpr h)])))
      (fun f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        change (if i ∈ t then f.1.1 i else 0) = f.1.1 i
        by_cases h : i ∈ t
        · rw [if_pos h]
        · rw [if_neg h, f.2 i h])))
      (fun f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        change (if i ∈ t then f.1.1 i else 0) = 0
        by_cases h : i ∈ t
        · rw [if_pos h, f.2 i (fun hm ↦ hat (Finset.mem_singleton.mp hm ▸ h))]
        · rw [if_neg h])))
      (fun f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        change (if i = a then f.1.1 i else 0) + (if i ∈ t then f.1.1 i else 0) = f.1.1 i
        by_cases h : i = a
        · subst h; rw [if_pos rfl, if_neg hat, add_zero]
        · by_cases ht : i ∈ t
          · rw [if_neg h, if_pos ht, zero_add]
          · rw [if_neg h, if_neg ht, add_zero, f.2 i (by simp [h, ht])])))
    let iY : twistRowSliceMod T N {a} ⟶ twistRowSliceMod T N (insert a t) :=
      { toFun := { toFun := fun f ↦ ⟨f.1, fun i hi ↦ f.2 i fun hm ↦ hi (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hm)))⟩
                   map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hf ↦ hf, map_d := rfl }
    let pY : twistRowSliceMod T N (insert a t) ⟶ twistRowSliceMod T N t :=
      { toFun := { toFun := fun f ↦ ⟨⟨fun i ↦ if i ∈ t then f.1.1 i else 0, fun i ↦ by dsimp only; split_ifs; exact f.1.2 i; exact smul_zero _⟩,
                     fun i hi ↦ by simp [hi]⟩
                   map_add' := fun f₁ f₂ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
                     change (if i ∈ t then f₁.1.1 i + f₂.1.1 i else 0) = (if i ∈ t then f₁.1.1 i else 0) + (if i ∈ t then f₂.1.1 i else 0)
                     split_ifs <;> simp))
                   map_smul' := fun c f₁ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
                     change (if i ∈ t then c • f₁.1.1 i else 0) = c • (if i ∈ t then f₁.1.1 i else 0)
                     split_ifs <;> simp)) }
        map_smul := fun f r' ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          have hr' : r' = (show R from r') • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [op_smul_eq_smul_of_smul_one (twistRowSliceMod T N (insert a t)) hr' f,
            op_smul_eq_smul_of_smul_one (twistRowSliceMod T N t) hr']
          change (if i ∈ t then (show R from r') • f.1.1 i else 0) = (show R from r') • (if i ∈ t then f.1.1 i else 0)
          split_ifs <;> simp))
        map_grading := fun m f hf i ↦ by change (if i ∈ t then f.1.1 i else 0) ∈ _; split_ifs; exact hf i; exact Submodule.zero_mem _
        map_d := LinearMap.ext fun f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          change (if i ∈ t then N.d (f.1.1 i) else 0) = N.d (if i ∈ t then f.1.1 i else 0); split_ifs <;> simp)) }
    refine isQuasiIso_of_ses (tensorHomOfBimoduleHom ιB W) (tensorHomOfBimoduleHom πB W) iY pY
      (twistRowSliceEval T ρ₀ {a} μ) (twistRowSliceEval T ρ₀ (insert a t) μ) (twistRowSliceEval T ρ₀ t μ)
      (tensorObj_hom_ext' _ W _ _ fun w f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        have h1 : (tensorHomOfBimoduleHom ιB W).toFun (pureT (J := twistRowSliceBim T ρ₀ {a}) W w f) =
            pureT (J := twistRowSliceBim T ρ₀ (insert a t)) W w (ιB.rightHom.toFun f) :=
          tensorHomOfBimoduleHom_pure ιB W w f
        change ((twistRowSliceEval T ρ₀ (insert a t) μ).toFun ((tensorHomOfBimoduleHom ιB W).toFun (pureT (J := twistRowSliceBim T ρ₀ {a}) W w f))).1.1 i =
          ((twistRowSliceEval T ρ₀ {a} μ).toFun (pureT (J := twistRowSliceBim T ρ₀ {a}) W w f)).1.1 i
        rw [h1]; dsimp only [twistRowSliceEval]; rw [descBalanced_pure, descBalanced_pure]; rfl)))
      (tensorObj_hom_ext' _ W _ _ fun w f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        have h1 : (tensorHomOfBimoduleHom πB W).toFun (pureT (J := twistRowSliceBim T ρ₀ (insert a t)) W w f) =
            pureT (J := twistRowSliceBim T ρ₀ t) W w (πB.rightHom.toFun f) :=
          tensorHomOfBimoduleHom_pure πB W w f
        change ((twistRowSliceEval T ρ₀ t μ).toFun ((tensorHomOfBimoduleHom πB W).toFun (pureT (J := twistRowSliceBim T ρ₀ (insert a t)) W w f))).1.1 i =
          (pY.toFun ((twistRowSliceEval T ρ₀ (insert a t) μ).toFun (pureT (J := twistRowSliceBim T ρ₀ (insert a t)) W w f))).1.1 i
        rw [h1]; dsimp only [twistRowSliceEval]; rw [descBalanced_pure, descBalanced_pure]
        change μ.toFun (pureT (J := TwistEnd.bimodule T ρ₀) W w (if i ∈ t then f.1.1 i else 0)) =
          if i ∈ t then μ.toFun (pureT (J := TwistEnd.bimodule T ρ₀) W w (f.1.1 i)) else 0
        split_ifs <;> simp [map_zero])))
      hpiX
      (fun y ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        by_cases h : i ∈ t
        · simp [iY, pY, h, y.2 i (fun hm ↦ hat (Finset.mem_singleton.mp hm ▸ h))]
        · simp [iY, pY, h])))
      hiX (fun {y₁ y₂} h ↦ Subtype.ext (congrArg (fun u : (twistRowSliceMod T N (insert a t)).M ↦ u.1) h)) hpX
      (fun m z hz ↦ ⟨⟨z.1, fun i hi ↦ z.2 i fun hm ↦ hi (Finset.mem_insert_of_mem hm)⟩, hz,
        Subtype.ext (Subtype.ext (funext fun i ↦ by by_cases h : i ∈ t; simp [pY, h]; simp [pY, h, z.2 i h]))⟩)
      hXex
      (fun m y hy hpy ↦ ⟨⟨y.1, fun i hi ↦ by
        by_cases ht : i ∈ t
        · have := congrArg (fun u ↦ u.1.1 i) hpy; simpa [pY, ht] using this
        · exact y.2 i (by simp [Finset.mem_singleton.not.mp hi, ht])⟩, hy, rfl⟩)
      (twistRowSliceEval_qi_singleton T ρ₀ a μ hμ) ih

private lemma twistRowFiltEval_qi {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data B α) (ρ₀ : A.Hom (TwistEnd.dga T))
    (w_T : α → ℕ) (hw_T : ∀ j i, T.δ j i ≠ 0 → w_T j < w_T i)
    {W : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    (μ : tensorObj (TwistEnd.bimodule T ρ₀) W ⟶ N)
    (hμ : QuasiIso ((forgetToCochainComplex B).map μ)) (k : ℕ) :
    QuasiIso ((forgetToCochainComplex (groundDGA R)).map (twistRowFiltEval T ρ₀ w_T hw_T k μ)) := by
  let M := Finset.univ.sup w_T + 1
  have hge : ∀ k', M ≤ k' → QuasiIso ((forgetToCochainComplex (groundDGA R)).map (twistRowFiltEval T ρ₀ w_T hw_T k' μ)) := by
    intro k' hk'
    have hnone : ∀ i : α, ¬ k' ≤ w_T i := fun i h ↦ by have := Finset.le_sup (f := w_T) (Finset.mem_univ i); omega
    have h0_src : ∀ x : (tensorObj (twistRowFiltBim T ρ₀ w_T hw_T k') W).M, x = 0 := LinearMap.congr_fun
      (tensorObj_linearMap_ext _ W LinearMap.id 0 fun _ f ↦ by
        have hf : f = 0 := Subtype.ext (Subtype.ext (funext fun i ↦ f.2 i (hnone i)))
        rw [hf, map_zero]; rfl)
    have h0_tgt : ∀ y : (twistRowFiltMod T N w_T hw_T k').M, y = 0 := fun y ↦
      Subtype.ext (Subtype.ext (funext fun i ↦ y.2 i (hnone i)))
    exact DifferentialGradedModule.quasiIso_of_isQuasiIsomorphism _ fun m ↦
      ⟨fun y _ _ ↦ ⟨0, Submodule.zero_mem _, map_zero _, 0, Submodule.zero_mem _, by rw [h0_tgt y]; simp⟩,
       fun x _ _ _ ↦ ⟨0, Submodule.zero_mem _, by rw [h0_src x, map_zero]⟩⟩
  have hstep : ∀ d : ℕ, d ≤ M → QuasiIso ((forgetToCochainComplex (groundDGA R)).map (twistRowFiltEval T ρ₀ w_T hw_T (M - d) μ)) := by
    intro d hd
    induction d with
    | zero => exact hge M (le_refl M)
    | succ d ih =>
      let k' := M - (d + 1)
      have hk_eq : k' + 1 = M - d := by omega
      have ih' : QuasiIso ((forgetToCochainComplex (groundDGA R)).map (twistRowFiltEval T ρ₀ w_T hw_T (k' + 1) μ)) :=
        hk_eq ▸ ih (by omega)
      let sk := Finset.univ.filter fun i : α ↦ w_T i = k'
      let ιB : twistRowFiltBim T ρ₀ w_T hw_T (k' + 1) ⟶ twistRowFiltBim T ρ₀ w_T hw_T k' :=
        { rightHom :=
            { toFun := { toFun := fun f ↦ ⟨f.1, fun i hi ↦ f.2 i (by omega)⟩
                         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
              map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hf ↦ hf, map_d := rfl }
          map_left := fun m p x f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
            rw [← lact_eq_v (twistRowFiltBim T ρ₀ w_T hw_T (k' + 1)) x f, ← lact_eq_v (twistRowFiltBim T ρ₀ w_T hw_T k') x _]
            change (lact (twistRowFiltBim T ρ₀ w_T hw_T (k' + 1)) x.1 f.1).1.1 i =
              (lact (twistRowFiltBim T ρ₀ w_T hw_T k') x.1 ⟨f.1.1, fun i' hi' ↦ f.1.2 i' (by omega)⟩).1.1 i
            rw [lact_twistRowFiltBim, lact_twistRowFiltBim])) }
      let mkProj : ∀ {N' : DifferentialGradedModule.{0, 0, 0} B},
          twistRowFiltMod T N' w_T hw_T k' ⟶ twistRowSliceMod T N' sk := fun {N'} ↦
        { toFun :=
            { toFun := fun f ↦ ⟨⟨fun i ↦ if i ∈ sk then f.1.1 i else 0, fun i ↦ by dsimp only; split_ifs; exact f.1.2 i; exact smul_zero _⟩,
                fun i hi ↦ by simp [hi]⟩
              map_add' := fun f₁ f₂ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
                change (if i ∈ sk then f₁.1.1 i + f₂.1.1 i else 0) = (if i ∈ sk then f₁.1.1 i else 0) + (if i ∈ sk then f₂.1.1 i else 0)
                split_ifs <;> simp))
              map_smul' := fun c f₁ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
                change (if i ∈ sk then c • f₁.1.1 i else 0) = c • (if i ∈ sk then f₁.1.1 i else 0)
                split_ifs <;> simp)) }
          map_smul := fun f r' ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
            have hr' : r' = (show R from r') • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            rw [op_smul_eq_smul_of_smul_one (twistRowFiltMod T N' w_T hw_T k') hr' f,
              op_smul_eq_smul_of_smul_one (twistRowSliceMod T N' sk) hr']
            change (if i ∈ sk then (show R from r') • f.1.1 i else 0) = (show R from r') • (if i ∈ sk then f.1.1 i else 0)
            split_ifs <;> simp))
          map_grading := fun m f hf i ↦ by change (if i ∈ sk then f.1.1 i else 0) ∈ _; split_ifs; exact hf i; exact Submodule.zero_mem _
          map_d := LinearMap.ext fun f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
            change (if i ∈ sk then N'.d (f.1.1 i) - ∑ j, ((T.deg j).negOnePow : ℤ) • (op (T.δ j i) • fdParity N' (f.1.1 j)) else 0) =
              N'.d (if i ∈ sk then f.1.1 i else 0)
            split_ifs with hi
            · rw [show ∑ j, ((T.deg j).negOnePow : ℤ) • (op (T.δ j i) • fdParity N' (f.1.1 j)) = 0 from Finset.sum_eq_zero fun j _ ↦ by
                by_cases hδ : T.δ j i = 0
                · rw [hδ, MulOpposite.op_zero, zero_smul, smul_zero]
                · have hwi : w_T i = k' := (Finset.mem_filter.mp hi).2
                  rw [f.2 j (by have := hw_T j i hδ; omega), map_zero, smul_zero, smul_zero], sub_zero]
            · exact (map_zero N'.d).symm)) }
      let πB : twistRowFiltBim T ρ₀ w_T hw_T k' ⟶ twistRowSliceBim T ρ₀ sk :=
        { rightHom := mkProj
          map_left := fun m p x f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
            rw [← lact_eq_v (twistRowFiltBim T ρ₀ w_T hw_T k') x f, ← lact_eq_v (twistRowSliceBim T ρ₀ sk) x _]
            change (if i ∈ sk then (lact (twistRowFiltBim T ρ₀ w_T hw_T k') x.1 f.1).1.1 i else 0) =
              (lact (twistRowSliceBim T ρ₀ sk) x.1 _).1.1 i
            rw [lact_twistRowFiltBim, lact_twistRowSliceBim]
            change (if i ∈ sk then lact (TwistEnd.bimodule T ρ₀) x.1 (f.1.1.1 i) else 0) =
              lact (TwistEnd.bimodule T ρ₀) x.1 (if i ∈ sk then f.1.1.1 i else 0)
            split_ifs <;> simp)) }
      let ret : (twistRowFiltBim T ρ₀ w_T hw_T k').rightModule.M →ₗ[R] (twistRowFiltBim T ρ₀ w_T hw_T (k' + 1)).rightModule.M :=
        { toFun := fun f ↦ ⟨⟨fun i ↦ if k' + 1 ≤ w_T i then f.1.1 i else 0, fun i ↦ by dsimp only; split_ifs; exact f.1.2 i; exact smul_zero _⟩,
            fun i hi ↦ by simp [hi]⟩
          map_add' := fun f₁ f₂ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
            change (if k' + 1 ≤ w_T i then f₁.1.1 i + f₂.1.1 i else 0) = (if k' + 1 ≤ w_T i then f₁.1.1 i else 0) + (if k' + 1 ≤ w_T i then f₂.1.1 i else 0)
            split_ifs <;> simp))
          map_smul' := fun c f₁ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
            change (if k' + 1 ≤ w_T i then c • f₁.1.1 i else 0) = c • (if k' + 1 ≤ w_T i then f₁.1.1 i else 0)
            split_ifs <;> simp)) }
      let sec : (twistRowSliceBim T ρ₀ sk).rightModule.M →ₗ[R] (twistRowFiltBim T ρ₀ w_T hw_T k').rightModule.M :=
        { toFun := fun f ↦ ⟨f.1, fun i hi ↦ f.2 i fun hm ↦ hi (Finset.mem_filter.mp hm).2.ge⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      obtain ⟨hpiX, hiX, hpX, hXex⟩ := bimoduleTensor_splitSes W ιB πB ret sec
        (fun m f hf i ↦ by change (if k' + 1 ≤ w_T i then f.1.1 i else 0) ∈ _; split_ifs; exact hf i; exact Submodule.zero_mem _)
        (fun _ _ hf ↦ hf)
        (fun x f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          change (if k' + 1 ≤ w_T i then (lact (twistRowFiltBim T ρ₀ w_T hw_T k') x f).1.1 i else 0) =
            (lact (twistRowFiltBim T ρ₀ w_T hw_T (k' + 1)) x (ret f)).1.1 i
          rw [lact_twistRowFiltBim, lact_twistRowFiltBim]
          change (if k' + 1 ≤ w_T i then lact (TwistEnd.bimodule T ρ₀) x (f.1.1 i) else 0) =
            lact (TwistEnd.bimodule T ρ₀) x (if k' + 1 ≤ w_T i then f.1.1 i else 0)
          split_ifs <;> simp)))
        (fun x f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          change (lact (twistRowSliceBim T ρ₀ sk) x f).1.1 i = (lact (twistRowFiltBim T ρ₀ w_T hw_T k') x (sec f)).1.1 i
          rw [lact_twistRowSliceBim, lact_twistRowFiltBim]; rfl)))
        (fun f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          change (if k' + 1 ≤ w_T i then f.1.1 i else 0) = f.1.1 i
          by_cases h : k' + 1 ≤ w_T i
          · rw [if_pos h]
          · rw [if_neg h, f.2 i h])))
        (fun f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          change (if i ∈ sk then f.1.1 i else 0) = f.1.1 i
          by_cases h : i ∈ sk
          · rw [if_pos h]
          · rw [if_neg h, f.2 i h])))
        (fun f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          change (if i ∈ sk then f.1.1 i else 0) = 0
          by_cases h : i ∈ sk
          · rw [if_pos h, f.2 i (by have := (Finset.mem_filter.mp h).2; omega)]
          · rw [if_neg h])))
        (fun f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          change (if k' + 1 ≤ w_T i then f.1.1 i else 0) + (if i ∈ sk then f.1.1 i else 0) = f.1.1 i
          by_cases h : k' + 1 ≤ w_T i
          · rw [if_pos h, if_neg (fun hm ↦ by have := (Finset.mem_filter.mp hm).2; omega), add_zero]
          · by_cases he : w_T i = k'
            · simp only [sk, Finset.mem_filter, Finset.mem_univ, true_and, he, Nat.not_succ_le_self, ↓reduceIte, zero_add]
            · simp only [sk, Finset.mem_filter, Finset.mem_univ, true_and, h, he, ↓reduceIte, zero_add]
              exact (f.2 i (by omega)).symm)))
      let iY : twistRowFiltMod T N w_T hw_T (k' + 1) ⟶ twistRowFiltMod T N w_T hw_T k' :=
        { toFun := { toFun := fun f ↦ ⟨f.1, fun i hi ↦ f.2 i (by omega)⟩
                     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hf ↦ hf, map_d := rfl }
      refine isQuasiIso_of_ses (tensorHomOfBimoduleHom ιB W) (tensorHomOfBimoduleHom πB W) iY mkProj
        (twistRowFiltEval T ρ₀ w_T hw_T (k' + 1) μ) (twistRowFiltEval T ρ₀ w_T hw_T k' μ) (twistRowSliceEval T ρ₀ sk μ)
        (tensorObj_hom_ext' _ W _ _ fun w f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          have h1 : (tensorHomOfBimoduleHom ιB W).toFun (pureT (J := twistRowFiltBim T ρ₀ w_T hw_T (k' + 1)) W w f) =
              pureT (J := twistRowFiltBim T ρ₀ w_T hw_T k') W w (ιB.rightHom.toFun f) :=
            tensorHomOfBimoduleHom_pure ιB W w f
          change ((twistRowFiltEval T ρ₀ w_T hw_T k' μ).toFun ((tensorHomOfBimoduleHom ιB W).toFun (pureT (J := twistRowFiltBim T ρ₀ w_T hw_T (k' + 1)) W w f))).1.1 i =
            ((twistRowFiltEval T ρ₀ w_T hw_T (k' + 1) μ).toFun (pureT (J := twistRowFiltBim T ρ₀ w_T hw_T (k' + 1)) W w f)).1.1 i
          rw [h1]; dsimp only [twistRowFiltEval]; rw [descBalanced_pure, descBalanced_pure]; rfl)))
        (tensorObj_hom_ext' _ W _ _ fun w f ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          have h1 : (tensorHomOfBimoduleHom πB W).toFun (pureT (J := twistRowFiltBim T ρ₀ w_T hw_T k') W w f) =
              pureT (J := twistRowSliceBim T ρ₀ sk) W w (πB.rightHom.toFun f) :=
            tensorHomOfBimoduleHom_pure πB W w f
          change ((twistRowSliceEval T ρ₀ sk μ).toFun ((tensorHomOfBimoduleHom πB W).toFun (pureT (J := twistRowFiltBim T ρ₀ w_T hw_T k') W w f))).1.1 i =
            (mkProj.toFun ((twistRowFiltEval T ρ₀ w_T hw_T k' μ).toFun (pureT (J := twistRowFiltBim T ρ₀ w_T hw_T k') W w f))).1.1 i
          rw [h1]; dsimp only [twistRowFiltEval, twistRowSliceEval]
          rw [descBalanced_pure, descBalanced_pure]
          change μ.toFun (pureT (J := TwistEnd.bimodule T ρ₀) W w (if i ∈ sk then f.1.1 i else 0)) =
            if i ∈ sk then μ.toFun (pureT (J := TwistEnd.bimodule T ρ₀) W w (f.1.1 i)) else 0
          split_ifs <;> simp [map_zero])))
        hpiX
        (fun y ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          by_cases h : i ∈ sk
          · simp [iY, mkProj, h, y.2 i (by have := (Finset.mem_filter.mp h).2; omega)]
          · simp [iY, mkProj, h])))
        hiX (fun {y₁ y₂} h ↦ Subtype.ext (congrArg (fun u : (twistRowFiltMod T N w_T hw_T k').M ↦ u.1) h)) hpX
        (fun m z hz ↦ ⟨⟨z.1, fun i hi ↦ z.2 i fun hm ↦ hi (Finset.mem_filter.mp hm).2.ge⟩, hz,
          Subtype.ext (Subtype.ext (funext fun i ↦ by by_cases h : i ∈ sk; simp [mkProj, h]; simp [mkProj, h, z.2 i h]))⟩)
        hXex
        (fun m y hy hpy ↦ ⟨⟨y.1, fun i hi ↦ by
          by_cases he : w_T i = k'
          · have := congrArg (fun u ↦ u.1.1 i) hpy; simpa [mkProj, sk, he] using this
          · exact y.2 i (by omega)⟩, hy, rfl⟩)
        ih' (twistRowSliceEval_qi T ρ₀ μ hμ sk)
  by_cases hk : k ≤ M
  · have h := hstep (M - k) (Nat.sub_le M k)
    rwa [Nat.sub_sub_self hk] at h
  · exact hge k (by omega)

/-- Functoriality of `twistRowMod` in the target right DG `B`-module. -/
private def twistRowModMap {A B : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data B α) (ρ : A.Hom (TwistEnd.dga T))
    {N₁ N₂ : DifferentialGradedModule.{0, 0, 0} B} (g : N₁ ⟶ N₂) :
    twistRowMod T ρ N₁ ⟶ twistRowMod T ρ N₂ where
  toFun :=
    { toFun := fun f ↦ ⟨fun i ↦ g.toFun (f.1 i), fun i ↦ by rw [← g.map_smul, f.2 i]⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add g.toFun _ _)
      map_smul' := fun c _ ↦ Subtype.ext (funext fun _ ↦ map_smul g.toFun c _) }
  map_smul f a := Subtype.ext (funext fun i ↦ by
    change g.toFun (∑ j, op (TwistEnd.val T (ρ.toAlgebraHom a) j i) • f.1 j) =
      ∑ j, op (TwistEnd.val T (ρ.toAlgebraHom a) j i) • g.toFun (f.1 j)
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ g.map_smul (f.1 j) _)
  map_grading d f hf i := g.map_grading _ _ (hf i)
  map_d := LinearMap.ext fun f ↦ by
    letI : DirectSum.Decomposition (twistRowGr T N₁) := (twistRowGr_isInternal T N₁).chooseDecomposition
    induction f using DirectSum.Decomposition.inductionOn (twistRowGr T N₁) with
    | zero => simp [map_zero]
    | add f₁ f₂ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | @homogeneous p f =>
      refine Subtype.ext (funext fun i ↦ ?_)
      let gfS : twistRowSub T N₂ := ⟨fun l ↦ g.toFun (f.1.1 l), fun l ↦ by rw [← g.map_smul, f.1.2 l]⟩
      have hg : gfS ∈ twistRowGr T N₂ p := fun l ↦ g.map_grading _ _ (f.2 l)
      change g.toFun (((twistRowMod T (TwistEnd.dga T).idHom N₁).d f.1).1 i) =
        ((twistRowMod T (TwistEnd.dga T).idHom N₂).d gfS).1 i
      rw [twistRowMod_d_homog T N₁ f.2 i, twistRowMod_d_homog T N₂ hg i,
        map_sub, map_zsmul, map_sum,
        show g.toFun (N₁.d (f.1.1 i)) = N₂.d (g.toFun (f.1.1 i)) from LinearMap.congr_fun g.map_d (f.1.1 i)]
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ g.map_smul (f.1.1 j) (T.δ j i)

set_option maxHeartbeats 800000 in
/-- Generic word-length cohomology bijection for `ρ : freeExtDGA BS_V F_V → TwistEnd.dga (TwistCol.push ι_U T)`. -/
private theorem freeExtTwist_bijective_cohomology
    {S_V S_U : DifferentialGradedAlgebra.{0, 0} R}
    {n_V n_U : ℕ} {β_V β_U ι_V ι_U : Type}
    [Fintype ι_V] [DecidableEq ι_V] [Fintype ι_U] [DecidableEq ι_U]
    (BS_V : GradedVertexBasis S_V n_V β_V) (F_V : FreeExtData S_V BS_V.idem ι_V)
    (BS_U : GradedVertexBasis S_U n_U β_U) (F_U : FreeExtData S_U BS_U.idem ι_U)
    {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data S_U α) (ρ₀ : S_V.Hom (TwistEnd.dga T))
    (ρ : (freeExtDGA BS_V F_V).Hom (TwistEnd.dga (TwistCol.push (freeExtIncl BS_U F_U) T)))
    (hρ_base : ∀ (s : S_V.A) (j i : α),
      TwistEnd.val (TwistCol.push (freeExtIncl BS_U F_U) T) (ρ.toAlgebraHom (freeExtOfS BS_V F_V s)) j i =
        freeExtOfS BS_U F_U (TwistEnd.val T (ρ₀.toAlgebraHom s) j i))
    (hρ_len : ∀ {r : ℕ} {x : (freeExtDGA BS_V F_V).A}, (∀ w ∈ x.support, extIdxLen w ≤ r) →
      ∀ j i, ∀ w ∈ (TwistEnd.val (TwistCol.push (freeExtIncl BS_U F_U) T) (ρ.toAlgebraHom x) j i).support,
        extIdxLen w ≤ r)
    (hS_V : kProj (groundDGA R) (restrictScalars (baseHom S_V) (regularModule S_V)))
    (hS_U : kProj (groundDGA R) (restrictScalars (baseHom S_U) (regularModule S_U)))
    (wt_V : ι_V → ℕ) (hwt_V : ∀ j i, F_V.K.δ j i ≠ 0 → wt_V j < wt_V i)
    (wt_U : ι_U → ℕ) (hwt_U : ∀ j i, F_U.K.δ j i ≠ 0 → wt_U j < wt_U i)
    (w_T : α → ℕ) (hw_T : ∀ j i, T.δ j i ≠ 0 → w_T j < w_T i)
    (hρ₀ : ∀ m : ℤ, Function.Bijective (ρ₀.cohomologyMap m))
    [IsIso (adjD (TwistEnd.bimodule T ρ₀)).counit]
    (hgr1 : QuasiIso ((forgetToCochainComplex S_V).map
      (freeExtTwistGrMap BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len 1)))
    (m : ℤ) :
    Function.Bijective (ρ.cohomologyMap m) := by
  let T_V := freeExtDGA BS_V F_V
  let T_U := freeExtDGA BS_U F_U
  let ι_U' := freeExtIncl BS_U F_U
  let Tp := TwistCol.push ι_U' T
  let P := TwistEnd.bimodule T ρ₀
  let eF0 : ∀ (N : DifferentialGradedModule.{0, 0, 0} S_U),
      restrictScalars (baseHom S_V) (twistRowMod T ρ₀ N) ≅ twistRowFiltMod T N w_T hw_T 0 := fun N ↦
    { hom :=
        { toFun := { toFun := fun f ↦ ⟨f, fun i hi ↦ absurd (Nat.zero_le _) hi⟩
                     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          map_smul := fun f r' ↦ Subtype.ext (by
            have hr' : r' = (show R from r') • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            rw [op_smul_eq_smul_of_smul_one (restrictScalars (baseHom S_V) (twistRowMod T ρ₀ N)) hr' f,
              op_smul_eq_smul_of_smul_one (twistRowFiltMod T N w_T hw_T 0) hr']; rfl)
          map_grading := fun _ _ hf ↦ hf, map_d := rfl }
      inv :=
        { toFun := { toFun := fun f ↦ f.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          map_smul := fun f r' ↦ by
            have hr' : r' = (show R from r') • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            rw [op_smul_eq_smul_of_smul_one (restrictScalars (baseHom S_V) (twistRowMod T ρ₀ N)) hr',
              op_smul_eq_smul_of_smul_one (twistRowFiltMod T N w_T hw_T 0) hr' f]; rfl
          map_grading := fun _ _ hf ↦ hf, map_d := rfl }
      hom_inv_id := rfl, inv_hom_id := rfl }
  let ρBim : regularRight (baseHom S_V) ⟶ twistRowFiltBim T ρ₀ w_T hw_T 0 :=
    { rightHom := restrictScalarsHom (baseHom S_V) (dgaHomToRegMod ρ₀ ≫ (twistEndToRowIso T ρ₀).hom) ≫ (eF0 P.rightModule).hom
      map_left := fun d p a s ↦ Subtype.ext (Subtype.ext (funext fun i ↦ TwistCol.ent_ext T (funext fun j ↦ by
        rw [← lact_eq_v (regularRight (baseHom S_V)) a s, ← lact_eq_v (twistRowFiltBim T ρ₀ w_T hw_T 0) a _,
          lact_twistRowFiltBim, lact_twistEnd_eq_mulVec, TwistEnd.ent_mulVec]
        let s' : S_V.A := s.1
        have hl_reg : (lact (regularRight (baseHom S_V)) a.1 s.1 : S_V.A) = a.1 * s' := by
          let sv : S_V.A := lact (regularRight (baseHom S_V)) a.1 s.1
          have hb := pureT_balance_any (regularRight (baseHom S_V)) (regularModule S_V) (1 : S_V.A) a.1 s.1
          have hc := congrArg (tensorRegularRightIso (baseHom S_V) (regularModule S_V)).hom.toFun hb.symm
          rw [tensorRegularRightIso_hom_pure, tensorRegularRightIso_hom_pure] at hc
          change (1 : S_V.A) * sv = ((1 : S_V.A) * a.1) * s' at hc
          simpa only [one_mul] using hc
        change TwistEnd.val T (ρ₀.toAlgebraHom (lact (regularRight (baseHom S_V)) a.1 s.1)) j i =
          ∑ l, TwistEnd.val T (ρ₀.toAlgebraHom a.1) j l * TwistEnd.val T (ρ₀.toAlgebraHom s') l i
        rw [hl_reg, map_mul]; rfl))) }
  have hρBim_qi : QuasiIso ((forgetToCochainComplex (groundDGA R)).map ρBim.rightHom) := by
    haveI : IsIso ((toDerivedCategory' S_V).map (dgaHomToRegMod ρ₀)) :=
      isIso_derived_of_qi _ (isIso_dgaHomToRegMod_of_bijective ρ₀ hρ₀)
    haveI : IsIso ((toDerivedCategory' S_V).map (twistEndToRowIso T ρ₀).hom) :=
      ((toDerivedCategory' S_V).mapIso (twistEndToRowIso T ρ₀)).isIso_hom
    haveI : IsIso ((toDerivedCategory' S_V).map (dgaHomToRegMod ρ₀ ≫ (twistEndToRowIso T ρ₀).hom)) := by
      rw [Functor.map_comp]; exact IsIso.comp_isIso
    have h1' : QuasiIso ((forgetToCochainComplex (groundDGA R)).map
        (restrictScalarsHom (baseHom S_V) (dgaHomToRegMod ρ₀ ≫ (twistEndToRowIso T ρ₀).hom))) := by
      exact qi_of_isIso_derived (dgaHomToRegMod ρ₀ ≫ (twistEndToRowIso T ρ₀).hom) inferInstance
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (restrictScalarsHom (baseHom S_V) (dgaHomToRegMod ρ₀ ≫ (twistEndToRowIso T ρ₀).hom))) :=
      isIso_derived_of_qi _ h1'
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (eF0 P.rightModule).hom) :=
      ((toDerivedCategory' (groundDGA R)).mapIso (eF0 P.rightModule)).isIso_hom
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map ρBim.rightHom) := by
      dsimp only [ρBim]; rw [Functor.map_comp]; exact IsIso.comp_isIso
    exact qi_of_isIso_derived _ inferInstance
  let grMap := freeExtTwistGrMap BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len
  have hgr_qi : ∀ r, QuasiIso ((forgetToCochainComplex (groundDGA R)).map (restrictScalarsHom (baseHom S_V) (grMap r))) := fun r ↦ by
    let V_r := extGrMod BS_V F_V r
    let N_r := extColMod BS_U F_U T r
    let μ_r := freeExtTwistColGrMap BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len r
    have hfac : (tensorRegularRightIso (baseHom S_V) V_r).hom ≫
        restrictScalarsHom (baseHom S_V) (grMap r) ≫ (eF0 N_r).hom =
        tensorHomOfBimoduleHom ρBim V_r ≫ twistRowFiltEval T ρ₀ w_T hw_T 0 μ_r := by
      refine tensorObj_hom_ext' (regularRight (baseHom S_V)) V_r _ _ fun v s ↦ Subtype.ext (Subtype.ext (funext fun i ↦ Subtype.ext (funext fun j ↦ by
        change (((grMap r).toFun ((tensorRegularRightIso (baseHom S_V) V_r).hom.toFun
            (pureT (J := regularRight (baseHom S_V)) V_r v s))).1 i).1 j =
          ((((twistRowFiltEval T ρ₀ w_T hw_T 0 μ_r).toFun ((tensorHomOfBimoduleHom ρBim V_r).toFun
            (pureT (J := regularRight (baseHom S_V)) V_r v s))).1.1 i).1 j)
        rw [tensorRegularRightIso_hom_pure, tensorHomOfBimoduleHom_pure]
        dsimp only [twistRowFiltEval]; rw [descBalanced_pure]
        change (lenProj BS_U F_U r (TwistEnd.val Tp (ρ.toAlgebraHom (freeExtMulLin BS_V F_V v.1 (freeExtOfS BS_V F_V s))) j i)) =
          (μ_r.toFun (pureT (J := P) V_r v ((ρBim.rightHom.toFun s).1.1 i))).1 j
        rw [freeExtTwistColGrMap_pure]
        congr 1
        let vv : T_V.A := v.1; let sv : T_V.A := freeExtOfS BS_V F_V s
        rw [show freeExtMulLin BS_V F_V v.1 (freeExtOfS BS_V F_V s) = vv * sv from rfl, map_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by
          change freeExtMulLin BS_U F_U (TwistEnd.val Tp (ρ.toAlgebraHom vv) j l)
              (TwistEnd.val Tp (ρ.toAlgebraHom sv) l i) = _
          rw [hρ_base s l i]; rfl)))
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (tensorHomOfBimoduleHom ρBim V_r)) :=
      isIso_derived_of_qi _ (quasiIso_tensorHomOfBimoduleHom_of_kProj V_r ρBim hρBim_qi (kProj_extGrMod BS_V F_V hS_V wt_V hwt_V r))
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (twistRowFiltEval T ρ₀ w_T hw_T 0 μ_r)) :=
      isIso_derived_of_qi _ (twistRowFiltEval_qi T ρ₀ w_T hw_T μ_r
        (freeExtTwistColGr_qi BS_V F_V BS_U F_U T ρ₀ ρ hρ_base hρ_len hS_V hS_U wt_V hwt_V wt_U hwt_U w_T hw_T hgr1 r) 0)
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (tensorRegularRightIso (baseHom S_V) V_r).hom) :=
      ((toDerivedCategory' (groundDGA R)).mapIso _).isIso_hom
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (eF0 N_r).hom) :=
      ((toDerivedCategory' (groundDGA R)).mapIso (eF0 N_r)).isIso_hom
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (tensorRegularRightIso (baseHom S_V) V_r).hom ≫
        (toDerivedCategory' (groundDGA R)).map (restrictScalarsHom (baseHom S_V) (grMap r) ≫ (eF0 N_r).hom)) := by
      rw [← Functor.map_comp, hfac, Functor.map_comp]; exact IsIso.comp_isIso
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (restrictScalarsHom (baseHom S_V) (grMap r)) ≫
        (toDerivedCategory' (groundDGA R)).map (eF0 N_r).hom) := by
      rw [← Functor.map_comp]
      exact IsIso.of_isIso_comp_left ((toDerivedCategory' (groundDGA R)).map (tensorRegularRightIso (baseHom S_V) V_r).hom) _
    haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (restrictScalarsHom (baseHom S_V) (grMap r))) :=
      IsIso.of_isIso_comp_right _ ((toDerivedCategory' (groundDGA R)).map (eF0 N_r).hom)
    exact qi_of_isIso_derived _ inferInstance
  let fullMap : restrictScalars (freeExtIncl BS_V F_V) (regularModule T_V) ⟶
      twistRowMod T ρ₀ (restrictScalars ι_U' (TwistCol.module Tp)) :=
    { toFun :=
        { toFun := fun x ↦ ⟨fun i ↦ ⟨fun j ↦ TwistEnd.val Tp (ρ.toAlgebraHom x) j i,
              fun j ↦ ((ρ.toAlgebraHom x).cut j i).1⟩,
            fun i ↦ TwistCol.ent_ext Tp (funext fun j ↦ ((ρ.toAlgebraHom x).cut j i).2)⟩
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ TwistCol.ent_ext Tp (funext fun _ ↦ by
            change TwistEnd.val Tp (ρ.toAlgebraHom ((show T_V.A from _) + _)) _ _ = _; rw [map_add]; rfl))
          map_smul' := fun c _ ↦ Subtype.ext (funext fun _ ↦ TwistCol.ent_ext Tp (funext fun _ ↦ by
            change TwistEnd.val Tp (ρ.toAlgebraHom (c • (show T_V.A from _))) _ _ = _; rw [map_smul]; rfl)) }
      map_smul := fun x s ↦ Subtype.ext (funext fun i ↦ TwistCol.ent_ext Tp (funext fun j ↦ by
        let x' : T_V.A := x
        let sv : T_V.A := freeExtOfS BS_V F_V s
        let colM (l : α) : (TwistCol.module Tp).M :=
          ⟨fun j' ↦ TwistEnd.val Tp (ρ.toAlgebraHom x') j' l, fun j' ↦ ((ρ.toAlgebraHom x').cut j' l).1⟩
        change TwistEnd.val Tp (ρ.toAlgebraHom (x' * sv)) j i =
          TwistCol.ent Tp (∑ l, op (ι_U'.toAlgebraHom (TwistEnd.val T (ρ₀.toAlgebraHom s) l i)) • colM l) j
        rw [map_mul, TwistCol.ent_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun l _ ↦ by
          change TwistEnd.val Tp (ρ.toAlgebraHom x') j l * TwistEnd.val Tp (ρ.toAlgebraHom sv) l i =
            TwistEnd.val Tp (ρ.toAlgebraHom x') j l * ι_U'.toAlgebraHom (TwistEnd.val T (ρ₀.toAlgebraHom s) l i)
          rw [show TwistEnd.val Tp (ρ.toAlgebraHom sv) l i = ι_U'.toAlgebraHom (TwistEnd.val T (ρ₀.toAlgebraHom s) l i) from hρ_base s l i]))
      map_grading := fun d x hx i j ↦ dga_mem_congr (by dsimp only [Tp, TwistCol.push]) (ρ.map_grading d x hx j i)
      map_d := LinearMap.ext fun x ↦ by
        have h := LinearMap.congr_fun (dgaHomToRegMod ρ ≫ (twistEndToRowIso Tp ρ).hom).map_d x
        exact Subtype.ext (funext fun i ↦ congrArg (fun u : twistRowSub Tp (TwistCol.module Tp) ↦ u.1 i) h) }
  let filtMap (r : ℕ) : restrictScalars (baseHom S_V) (extFiltMod BS_V F_V r) ⟶
      restrictScalars (baseHom S_V) (twistRowMod T ρ₀ (extColFilt BS_U F_U T r)) :=
    { toFun :=
        { toFun := fun x ↦ ⟨fun i ↦ ⟨fun j ↦ TwistEnd.val Tp (ρ.toAlgebraHom x.1) j i,
              ⟨fun j ↦ hρ_len x.2 j i, fun j ↦ (freeExtMulLin_ofS _ _).symm.trans ((ρ.toAlgebraHom x.1).cut j i).1⟩⟩,
            fun i ↦ Subtype.ext (funext fun j ↦ ((ρ.toAlgebraHom x.1).cut j i).2)⟩
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext (funext fun _ ↦ by
            change TwistEnd.val Tp (ρ.toAlgebraHom ((show T_V.A from _) + _)) _ _ = _; rw [map_add]; rfl))
          map_smul' := fun c _ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext (funext fun _ ↦ by
            change TwistEnd.val Tp (ρ.toAlgebraHom (c • (show T_V.A from _))) _ _ = _; rw [map_smul]; rfl)) }
      map_smul := fun x r' ↦ Subtype.ext (funext fun i ↦ Subtype.ext (funext fun j ↦ by
        have hr' : r' = (show R from r') • (1 : (degreeZero R R).A) := ((smul_eq_mul _ _).trans (mul_one _)).symm
        rw [op_smul_eq_smul_of_smul_one (restrictScalars (baseHom S_V) (extFiltMod BS_V F_V r)) hr',
          op_smul_eq_smul_of_smul_one (restrictScalars (baseHom S_V) (twistRowMod T ρ₀ (extColFilt BS_U F_U T r))) hr']
        change TwistEnd.val Tp (ρ.toAlgebraHom ((show R from r') • (show T_V.A from x.1))) j i = _; rw [map_smul]; rfl))
      map_grading := fun d x hx i j ↦ dga_mem_congr (by dsimp only [Tp, TwistCol.push]) (ρ.map_grading d x.1 hx j i)
      map_d := LinearMap.ext fun x ↦ by
        induction x using DirectSum.Decomposition.inductionOn (extFiltMod BS_V F_V r).grading with
        | zero => simp [map_zero]
        | add x₁ x₂ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | @homogeneous p x =>
          have h := LinearMap.congr_fun fullMap.map_d x.1.1
          refine Subtype.ext (funext fun i ↦ Subtype.ext (funext fun j ↦ ?_))
          let yF : twistRowSub T (extColFilt BS_U F_U T r) :=
            ⟨fun i' ↦ ⟨fun j' ↦ TwistEnd.val Tp (ρ.toAlgebraHom x.1.1) j' i',
              ⟨fun j' ↦ hρ_len x.1.2 j' i', fun j' ↦ (freeExtMulLin_ofS _ _).symm.trans ((ρ.toAlgebraHom x.1.1).cut j' i').1⟩⟩,
             fun i' ↦ Subtype.ext (funext fun j' ↦ ((ρ.toAlgebraHom x.1.1).cut j' i').2)⟩
          have hyF : yF ∈ twistRowGr T (extColFilt BS_U F_U T r) p := fun i' j' ↦
            dga_mem_congr (by dsimp only [Tp, TwistCol.push]) (ρ.map_grading p x.1.1 x.2 j' i')
          have hyB : fullMap.toFun x.1.1 ∈ twistRowGr T (restrictScalars ι_U' (TwistCol.module Tp)) p := fun i' j' ↦
            dga_mem_congr (by dsimp only [Tp, TwistCol.push]) (ρ.map_grading p x.1.1 x.2 j' i')
          have hi := congrArg (fun u ↦ TwistCol.ent Tp (u.1 i) j) h
          change TwistEnd.val Tp (ρ.toAlgebraHom (freeExtD BS_V F_V x.1.1)) j i =
            (((twistRowMod T (TwistEnd.dga T).idHom (extColFilt BS_U F_U T r)).d yF).1 i).1 j
          rw [twistRowMod_d_homog T (extColFilt BS_U F_U T r) hyF i]
          have hi' : TwistEnd.val Tp (ρ.toAlgebraHom (freeExtD BS_V F_V x.1.1)) j i =
              TwistCol.ent Tp (((twistRowMod T (TwistEnd.dga T).idHom (restrictScalars ι_U' (TwistCol.module Tp))).d (fullMap.toFun x.1.1)).1 i) j := hi
          rw [hi', twistRowMod_d_homog T (restrictScalars ι_U' (TwistCol.module Tp)) hyB i]
          let colB (l : α) : (TwistCol.module Tp).M := (fullMap.toFun x.1.1).1 l
          change TwistCol.ent Tp _ j - (p.negOnePow : ℤ) • TwistCol.ent Tp (∑ l, op (ι_U'.toAlgebraHom (T.δ l i)) • colB l) j = _
          rw [TwistCol.ent_sum, Finset.sum_apply]
          congr 1; congr 1
          change ∑ l, freeExtMulLin BS_U F_U (TwistEnd.val Tp (ρ.toAlgebraHom x.1.1) j l) (freeExtOfS BS_U F_U (T.δ l i)) =
            (∑ l, op (T.δ l i) • yF.1 l).1 j
          have hsum : ∀ (s : Finset α) (g : α → (extColFilt BS_U F_U T r).M), (∑ l ∈ s, g l).1 j = ∑ l ∈ s, (g l).1 j := by
            intro s; induction s using Finset.induction_on with
            | empty => intro _; rfl
            | insert a s ha ih => intro g; rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) (ih g)
          rw [hsum]; rfl }
  let iCol (r : ℕ) : extColFilt BS_U F_U T r ⟶ restrictScalars ι_U' (TwistCol.module Tp) :=
    { toFun := { toFun := fun z ↦ ⟨z.1, fun j ↦ (freeExtMulLin_ofS _ _).trans (z.2.2 j)⟩
                 map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hz ↦ hz, map_d := rfl }
  let iRow (r : ℕ) := restrictScalarsHom (baseHom S_V) (twistRowModMap T ρ₀ (iCol r))
  have hfilt_qi : ∀ r, QuasiIso ((forgetToCochainComplex (groundDGA R)).map (filtMap r)) := fun r ↦ by
    induction r with
    | zero =>
      let eC0 : extColFilt BS_U F_U T 0 ≅ extColMod BS_U F_U T 0 :=
        { hom :=
            { toFun := { toFun := fun z ↦ ⟨z.1, ⟨fun j w hw ↦ Nat.eq_zero_of_le_zero (z.2.1 j w hw), z.2.2⟩⟩
                         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
              map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hz ↦ hz
              map_d := LinearMap.ext fun z ↦ Subtype.ext (funext fun j ↦ by
                have hd := TwistCol.ent_d Tp (⟨z.1, fun l ↦ (freeExtMulLin_ofS _ _).trans (z.2.2 l)⟩ : (TwistCol.module Tp).M) j
                change TwistCol.ent Tp ((TwistCol.module Tp).d _) j = _
                rw [hd, show ∀ l, TwistCol.ent Tp (⟨z.1, fun l' ↦ (freeExtMulLin_ofS _ _).trans (z.2.2 l')⟩ : (TwistCol.module Tp).M) l = z.1 l from fun _ ↦ rfl]
                change _ = ∑ i, freeExtMulLeftS BS_U F_U (T.δ j i) (z.1 i) + TwistCol.sgn Tp j • lenProj BS_U F_U 0 (freeExtD BS_U F_U (z.1 j))
                rw [wtProj_eq_self (wt := fun _ ↦ 0) (fun w hw ↦ Nat.eq_zero_of_le_zero
                  (support_freeExtD_len_le BS_U F_U (z.2.1 j) w hw))]
                congr 1; exact Finset.sum_congr rfl fun i _ ↦ freeExtMulLin_ofS _ _) }
          inv :=
            { toFun := { toFun := fun z ↦ ⟨z.1, ⟨fun j w hw ↦ (z.2.1 j w hw).le, z.2.2⟩⟩
                         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
              map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hz ↦ hz
              map_d := LinearMap.ext fun z ↦ Subtype.ext (funext fun j ↦ by
                have hd := TwistCol.ent_d Tp (⟨z.1, fun l ↦ (freeExtMulLin_ofS _ _).trans (z.2.2 l)⟩ : (TwistCol.module Tp).M) j
                change ∑ i, freeExtMulLeftS BS_U F_U (T.δ j i) (z.1 i) + TwistCol.sgn Tp j • lenProj BS_U F_U 0 (freeExtD BS_U F_U (z.1 j)) =
                  TwistCol.ent Tp ((TwistCol.module Tp).d ⟨z.1, fun l ↦ (freeExtMulLin_ofS _ _).trans (z.2.2 l)⟩) j
                rw [hd, show ∀ l, TwistCol.ent Tp (⟨z.1, fun l' ↦ (freeExtMulLin_ofS _ _).trans (z.2.2 l')⟩ : (TwistCol.module Tp).M) l = z.1 l from fun _ ↦ rfl,
                  wtProj_eq_self (wt := fun _ ↦ 0) (fun w hw ↦ Nat.eq_zero_of_le_zero
                  (support_freeExtD_len_le BS_U F_U (fun u hu ↦ (z.2.1 j u hu).le) w hw))]
                congr 1; exact Finset.sum_congr rfl fun i _ ↦ (freeExtMulLin_ofS _ _).symm) }
          hom_inv_id := rfl, inv_hom_id := rfl }
      let eR0 : restrictScalars (baseHom S_V) (twistRowMod T ρ₀ (extColFilt BS_U F_U T 0)) ≅
          restrictScalars (baseHom S_V) (twistRowMod T ρ₀ (extColMod BS_U F_U T 0)) :=
        { hom := restrictScalarsHom (baseHom S_V) (twistRowModMap T ρ₀ eC0.hom)
          inv := restrictScalarsHom (baseHom S_V) (twistRowModMap T ρ₀ eC0.inv)
          hom_inv_id := rfl, inv_hom_id := rfl }
      have hsq : filtMap 0 ≫ eR0.hom =
          restrictScalarsHom (baseHom S_V) (extFiltZeroIso BS_V F_V).hom ≫ restrictScalarsHom (baseHom S_V) (grMap 0) :=
        DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext (funext fun i ↦ Subtype.ext (funext fun j ↦
          (wtProj_eq_self (wt := fun _ ↦ 0) (fun w hw ↦ Nat.eq_zero_of_le_zero (hρ_len x.2 j i w hw))).symm)))
      haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (restrictScalarsHom (baseHom S_V) (extFiltZeroIso BS_V F_V).hom)) := by
        let e0 : restrictScalars (baseHom S_V) (extFiltMod BS_V F_V 0) ≅ restrictScalars (baseHom S_V) (extGrMod BS_V F_V 0) :=
          { hom := restrictScalarsHom (baseHom S_V) (extFiltZeroIso BS_V F_V).hom
            inv := restrictScalarsHom (baseHom S_V) (extFiltZeroIso BS_V F_V).inv
            hom_inv_id := rfl, inv_hom_id := rfl }
        exact ((toDerivedCategory' (groundDGA R)).mapIso e0).isIso_hom
      haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (restrictScalarsHom (baseHom S_V) (grMap 0))) :=
        isIso_derived_of_qi _ (hgr_qi 0)
      haveI : IsIso ((toDerivedCategory' (groundDGA R)).map eR0.hom) :=
        ((toDerivedCategory' (groundDGA R)).mapIso eR0).isIso_hom
      haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (filtMap 0) ≫ (toDerivedCategory' (groundDGA R)).map eR0.hom) := by
        rw [← Functor.map_comp, hsq, Functor.map_comp]; exact IsIso.comp_isIso
      haveI : IsIso ((toDerivedCategory' (groundDGA R)).map (filtMap 0)) :=
        IsIso.of_isIso_comp_right _ ((toDerivedCategory' (groundDGA R)).map eR0.hom)
      exact qi_of_isIso_derived _ inferInstance
    | succ r ih =>
      let iColStep : extColFilt BS_U F_U T r ⟶ extColFilt BS_U F_U T (r + 1) :=
        { toFun := { toFun := fun z ↦ ⟨z.1, ⟨fun j w hw ↦ Nat.le_succ_of_le (z.2.1 j w hw), z.2.2⟩⟩
                     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hz ↦ hz, map_d := rfl }
      let pColStep : extColFilt BS_U F_U T (r + 1) ⟶ extColMod BS_U F_U T (r + 1) :=
        { toFun := { toFun := fun z ↦ ⟨fun j ↦ lenProj BS_U F_U (r + 1) (z.1 j),
                       ⟨fun j ↦ support_wtProj (fun _ ↦ 0) (r + 1) _,
                        fun j ↦ by rw [← lenProj_mulLeftS, z.2.2 j]⟩⟩
                     map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _)
                     map_smul' := fun c _ ↦ Subtype.ext (funext fun _ ↦ map_smul _ c _) }
          map_smul := fun z s ↦ Subtype.ext (funext fun j ↦ wtProj_mul_ofS (fun _ ↦ 0) (r + 1) (z.1 j) s)
          map_grading := fun d z hz j ↦ wtProj_mem_grading (fun _ ↦ 0) (r + 1) (hz j)
          map_d := LinearMap.ext fun z ↦ Subtype.ext (funext fun j ↦ by
            have hd := TwistCol.ent_d Tp (⟨z.1, fun l ↦ (freeExtMulLin_ofS _ _).trans (z.2.2 l)⟩ : (TwistCol.module Tp).M) j
            change lenProj BS_U F_U (r + 1) (TwistCol.ent Tp ((TwistCol.module Tp).d _) j) = _
            rw [hd, map_add, map_sum, map_zsmul]
            refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by
              change lenProj BS_U F_U (r + 1) (freeExtMulLin BS_U F_U (freeExtOfS BS_U F_U (T.δ j i)) (z.1 i)) =
                freeExtMulLeftS BS_U F_U (T.δ j i) (lenProj BS_U F_U (r + 1) (z.1 i))
              rw [freeExtMulLin_ofS, lenProj_mulLeftS]) (congrArg _ ?_)
            have hrem : lenProj BS_U F_U (r + 1) (freeExtD BS_U F_U (z.1 j - lenProj BS_U F_U (r + 1) (z.1 j))) = 0 :=
              wtProj_eq_zero fun w hw ↦ Nat.ne_of_lt (support_freeExtD_len_lt BS_U F_U (support_sub_wtProj_lt (z.2.1 j)) w hw)
            rw [map_sub, map_sub, sub_eq_zero] at hrem; exact hrem) }
      let iY := restrictScalarsHom (baseHom S_V) (twistRowModMap T ρ₀ iColStep)
      let pY := restrictScalarsHom (baseHom S_V) (twistRowModMap T ρ₀ pColStep)
      refine isQuasiIso_of_ses (restrictScalarsHom (baseHom S_V) (extFiltIncl BS_V F_V r))
        (restrictScalarsHom (baseHom S_V) (extFiltProj BS_V F_V r)) iY pY
        (filtMap r) (filtMap (r + 1)) (restrictScalarsHom (baseHom S_V) (grMap (r + 1)))
        rfl
        (DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext (funext fun i ↦ Subtype.ext (funext fun j ↦ by
          change lenProj BS_U F_U (r + 1) (TwistEnd.val Tp (ρ.toAlgebraHom (lenProj BS_V F_V (r + 1) x.1)) j i) =
            lenProj BS_U F_U (r + 1) (TwistEnd.val Tp (ρ.toAlgebraHom x.1) j i)
          have hrem : lenProj BS_U F_U (r + 1) (TwistEnd.val Tp (ρ.toAlgebraHom (x.1 - lenProj BS_V F_V (r + 1) x.1)) j i) = 0 :=
            wtProj_eq_zero fun w hw ↦ Nat.ne_of_lt (Nat.lt_succ_of_le
              (hρ_len (fun z hz ↦ Nat.le_of_lt_succ (support_sub_wtProj_lt x.2 z hz)) j i w hw))
          rw [map_sub, show ∀ A B : TwistEnd.Mat Tp, TwistEnd.val Tp (A - B) j i = TwistEnd.val Tp A j i - TwistEnd.val Tp B j i from fun _ _ ↦ rfl,
            map_sub, sub_eq_zero] at hrem; exact hrem.symm))))
        (fun x ↦ Subtype.ext (wtProj_eq_zero fun w hw ↦ Nat.ne_of_lt (Nat.lt_succ_of_le (x.2 w hw))))
        (fun y ↦ Subtype.ext (funext fun i ↦ Subtype.ext (funext fun j ↦
          wtProj_eq_zero fun w hw ↦ Nat.ne_of_lt (Nat.lt_succ_of_le ((y.1 i).2.1 j w hw)))))
        (fun {x₁ x₂} h ↦ Subtype.ext (congrArg (fun u : (extFiltMod BS_V F_V (r + 1)).M ↦ u.1) h))
        (fun h ↦ Subtype.ext (funext fun i ↦ Subtype.ext (congrArg (fun u ↦ (u.1 i).1) h)))
        (fun d z hz ↦ ⟨⟨z.1, fun w hw ↦ (mem_wtSub_iff.mp z.2 w hw).le⟩, hz, Subtype.ext z.2⟩)
        (fun d z hz ↦ ⟨⟨fun i ↦ ⟨(z.1 i).1, ⟨fun j w hw ↦ ((z.1 i).2.1 j w hw).le, (z.1 i).2.2⟩⟩,
            fun i ↦ Subtype.ext (funext fun j ↦ congrArg (fun u ↦ u.1 j) (z.2 i))⟩, hz,
          Subtype.ext (funext fun i ↦ Subtype.ext (funext fun j ↦ wtProj_eq_self (wt := fun _ ↦ 0) ((z.1 i).2.1 j)))⟩)
        (fun d x hx hpx ↦ ⟨⟨x.1, fun w hw ↦ by
          have hle := x.2 w hw
          have hne : extIdxLen w ≠ r + 1 := fun heq ↦ by
            have h0 := congrArg (fun u ↦ u.1 w) hpx
            change (wtProj (fun _ ↦ 0) (r + 1) x.1) w = 0 at h0; rw [wtProj_apply_eq, if_pos heq] at h0
            exact Finsupp.mem_support_iff.mp hw h0
          omega⟩, hx, rfl⟩)
        (fun d y hy hpy ↦ ⟨⟨fun i ↦ ⟨(y.1 i).1, ⟨fun j w hw ↦ by
          have hle := (y.1 i).2.1 j w hw
          have hne : extIdxLen w ≠ r + 1 := fun heq ↦ by
            have h0 := congrArg (fun u ↦ ((u.1 i).1 j) w) hpy
            change (wtProj (fun _ ↦ 0) (r + 1) ((y.1 i).1 j)) w = 0 at h0; rw [wtProj_apply_eq, if_pos heq] at h0
            exact Finsupp.mem_support_iff.mp hw h0
          omega, (y.1 i).2.2⟩⟩, fun i ↦ Subtype.ext (funext fun j ↦ congrArg (fun u ↦ u.1 j) (y.2 i))⟩, hy, rfl⟩)
        ih (hgr_qi (r + 1))
  have hfull_qi : QuasiIso ((forgetToCochainComplex (groundDGA R)).map (restrictScalarsHom (baseHom S_V) fullMap)) :=
    isQuasiIso_of_exhaustion _ _ _
      (fun r ↦ restrictScalarsHom (baseHom S_V) (extFiltToReg BS_V F_V r)) iRow filtMap
      (fun _ ↦ rfl) hfilt_qi
      (fun _ {x₁ x₂} h ↦ Subtype.ext (show x₁.1 = x₂.1 from h))
      (fun r {y₁ y₂} h ↦ Subtype.ext (funext fun i ↦ Subtype.ext (funext fun j ↦ by
        have h' : ((iRow r).toFun y₁).1 i = ((iRow r).toFun y₂).1 i := congrArg (fun u ↦ u.1 i) h
        exact congrArg (fun u ↦ TwistCol.ent Tp u j) h')))
      (fun d x hx ↦ ⟨(show ExtCarrier BS_V F_V from x).support.sup extIdxLen, ⟨x, fun w hw ↦ Finset.le_sup hw⟩, hx, rfl⟩)
      (fun d y hy ↦ ⟨Finset.univ.sup fun i ↦ Finset.univ.sup fun j ↦ (show ExtCarrier BS_U F_U from TwistCol.ent Tp (y.1 i) j).support.sup extIdxLen,
        ⟨fun i ↦ ⟨fun j ↦ TwistCol.ent Tp (y.1 i) j,
          ⟨fun j w hw ↦ le_trans (Finset.le_sup (f := extIdxLen) hw) (le_trans (Finset.le_sup (f := fun j ↦ (TwistCol.ent Tp (y.1 i) j).support.sup extIdxLen) (Finset.mem_univ j))
              (Finset.le_sup (f := fun i ↦ Finset.univ.sup fun j ↦ (TwistCol.ent Tp (y.1 i) j).support.sup extIdxLen) (Finset.mem_univ i))),
           fun j ↦ (freeExtMulLin_ofS _ _).symm.trans (TwistCol.f_ent Tp (y.1 i) j)⟩⟩,
         fun i ↦ Subtype.ext (funext fun j ↦ congrArg (fun u ↦ TwistCol.ent Tp u j) (y.2 i))⟩, hy, rfl⟩)
      (fun hrs d x hx ↦ ⟨⟨x.1, fun w hw ↦ (x.2 w hw).trans hrs⟩, hx, rfl⟩)
      (fun hrs d y hy ↦ ⟨⟨fun i ↦ ⟨(y.1 i).1, ⟨fun j w hw ↦ ((y.1 i).2.1 j w hw).trans hrs, (y.1 i).2.2⟩⟩,
        fun i ↦ Subtype.ext (funext fun j ↦ congrArg (fun u ↦ u.1 j) (y.2 i))⟩, hy, rfl⟩)
  have hcomp_qi : QuasiIso ((forgetToCochainComplex T_V).map (dgaHomToRegMod ρ ≫ (twistEndToRowIso Tp ρ).hom)) := by
    have hfull' : QuasiIso fullMap.toCochainMap := by
      rwa [← restrictScalarsHom_toCochainMap (baseHom S_V) fullMap]
    exact hfull'
  haveI : IsIso ((toDerivedCategory' T_V).map (dgaHomToRegMod ρ) ≫
      (toDerivedCategory' T_V).map (twistEndToRowIso Tp ρ).hom) := by
    rw [← Functor.map_comp]; exact (isIso_q_map_toHomotopyCategory_map_iff T_V _).mpr hcomp_qi
  exact bijective_cohomologyMap_of_isIso_reg ρ
    (IsIso.of_isIso_comp_right _ ((toDerivedCategory' T_V).map (twistEndToRowIso Tp ρ).hom)) m

end BijectiveCohomology

/-! ## Section 2d: Crossing instantiations (`crossingSuccGrMap`, `crossingSuccGr1Map`, `IsWordLen1QI`) -/

section CrossingInst

lemma crossingSuccHomOf_base (L : CrossingKLift R) (s : (psShuffleV R).A)
    (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (TwistCol.push (freeExtIncl (psShuffleUBasis R) (crossingFreeExtDataU R)) (psSuccDataU R))
      ((crossingSuccHomOf L).toAlgebraHom (freeExtOfS (psShuffleVBasis R) (crossingFreeExtDataV R) s)) j i =
    freeExtOfS (psShuffleUBasis R) (crossingFreeExtDataU R)
      (TwistEnd.val (psSuccDataU R) ((psSuccHom R).toAlgebraHom s) j i) := by
  have hcomp := congrArg (fun g : (psShuffleV R).Hom (TwistEnd.dga (crossingSuccDataU R)) ↦ g.toAlgebraHom s)
    (crossingSuccHomOf_comp_inclC L)
  exact (congrArg (fun M ↦ TwistEnd.val (crossingSuccDataU R) M j i) hcomp).trans
    (crossingSuccBaseHom_val R s j i)

/-- Induced strict right DG `(psShuffleV R)`-module map on the `r`-th word-length associated graded
piece `extGrMod BS_V F_V r ⟶ twistRowMod (psSuccDataU R) (psSuccHom R) (extColMod BS_U F_U (psSuccDataU R) r)`. -/
def crossingSuccGrMap (L : CrossingKLift R) (hL1 : IsLen1Lift L) (r : ℕ) :
    extGrMod (psShuffleVBasis R) (crossingFreeExtDataV R) r ⟶
      twistRowMod (psSuccDataU R) (psSuccHom R)
        (extColMod (psShuffleUBasis R) (crossingFreeExtDataU R) (psSuccDataU R) r) :=
  freeExtTwistGrMap (psShuffleVBasis R) (crossingFreeExtDataV R)
    (psShuffleUBasis R) (crossingFreeExtDataU R)
    (psSuccDataU R) (psSuccHom R) (crossingSuccHomOf L)
    (crossingSuccHomOf_base L) (fun hx j i ↦ crossingSuccHomOf_len_le L hL1 hx j i) r

/-- Induced strict right DG `(psShuffleV R)`-module map on the word-length-`1` graded piece. -/
abbrev crossingSuccGr1Map (L : CrossingKLift R) (hL1 : IsLen1Lift L) :=
  crossingSuccGrMap L hL1 1

/-- `L : CrossingKLift R` is a word-length-`1` quasi-isomorphism if it satisfies `IsLen1Lift L`
and `crossingSuccGr1Map L hL1` is a quasi-isomorphism of right DG `(psShuffleV R)`-modules. -/
def IsWordLen1QI (L : CrossingKLift R) : Prop :=
  ∃ hL1 : IsLen1Lift L,
    QuasiIso ((forgetToCochainComplex (psShuffleV R)).map (crossingSuccGr1Map L hL1))


/-- **Cohomology bijection for `crossingSuccHomOf L`**: assuming `psSuccHom R` is a
quasi-isomorphism, `(adjD (psSuccBim R)).counit` is invertible, `IsLen1Lift L`, and the
word-length-`1` map `crossingSuccGr1Map L hL1` is a quasi-isomorphism, `crossingSuccHomOf L`
induces a bijection on cohomology in every degree. -/
theorem crossingSuccHomOf_bijective_cohomology (L : CrossingKLift R)
    (hL1 : IsLen1Lift L)
    (hLqi : QuasiIso ((forgetToCochainComplex (psShuffleV R)).map (crossingSuccGr1Map L hL1)))
    (hps : ∀ m : ℤ, Function.Bijective ((psSuccHom R).cohomologyMap m))
    [IsIso (adjD (psSuccBim R)).counit]
    (m : ℤ) :
    Function.Bijective ((crossingSuccHomOf L).cohomologyMap m) := by
  letI : IsIso (adjD (TwistEnd.bimodule (psSuccDataU R) (psSuccHom R))).counit := ‹_›
  exact freeExtTwist_bijective_cohomology
    (psShuffleVBasis R) (crossingFreeExtDataV R)
    (psShuffleUBasis R) (crossingFreeExtDataU R)
    (psSuccDataU R) (psSuccHom R) (crossingSuccHomOf L)
    (crossingSuccHomOf_base L) (fun hx j i ↦ crossingSuccHomOf_len_le L hL1 hx j i)
    (kProj_ground_psShuffleV R) (kProj_ground_psShuffleU R)
    crossingKRank crossingFreeExtDataV_hwt
    crossingKRank crossingFreeExtDataU_hwt
    psSuccWeight (psSuccDataU_weight_lt R) hps hLqi m

/-- **`leftIdemCut` transfer for `crossingSuccHomOf L`**: for every vertex `k : Fin 64`,
inducing the `crossingToPS k` left corner of `psSuccBim R` along
`oppHom (crossingShuffleVInclC R)` recovers the `k` left corner of
`TwistEnd.bimodule (crossingSuccDataU R) (crossingSuccHomOf L)`. -/
theorem crossingSucc_leftIdemCut_iso (L : CrossingKLift R)
    (hL1 : IsLen1Lift L)
    (hLqi : QuasiIso ((forgetToCochainComplex (psShuffleV R)).map (crossingSuccGr1Map L hL1)))
    [IsIso (adjD (psSuccBim R)).counit]
    (k : Fin 64) :
    let eC := (psShuffleUHom R).toAlgebraHom ((puncturedSquareFD R).idem (crossingToPS k))
    let eB := (crossingShuffleUHom R).toAlgebraHom ((crossingFD R).idem (k : Fin (crossingFD R).numVertices))
    Nonempty ((derivedTensorFunctor (regular (DifferentialGradedAlgebra.oppHom (crossingShuffleVInclC R)))).obj
        ((toDerivedCategory' (oppAlgebra (psShuffleV R))).obj
          (leftIdemCut (psSuccBim R) eC
            ((psShuffleUHom R).map_grading 0 _ ((puncturedSquareFD R).idem_deg0 _))
            (by rw [← map_mul, (puncturedSquareFD R).idem_self])
            (by rw [← (psShuffleUHom R).map_d, (puncturedSquareFD R).idem_d, map_zero]))) ≅
      (toDerivedCategory' (oppAlgebra (crossingShuffleV R))).obj
        (leftIdemCut (TwistEnd.bimodule (crossingSuccDataU R) (crossingSuccHomOf L)) eB
          ((crossingShuffleUHom R).map_grading 0 _ ((crossingFD R).idem_deg0 _))
          (by rw [← map_mul, (crossingFD R).idem_self])
          (by rw [← (crossingShuffleUHom R).map_d, (crossingFD R).idem_d, map_zero]))) := by
  letI : IsIso (adjD (TwistEnd.bimodule (psSuccDataU R) (psSuccHom R))).counit := ‹_›
  let eC := (psShuffleUHom R).toAlgebraHom ((puncturedSquareFD R).idem (crossingToPS k))
  have heC0 : eC ∈ (psShuffleU R).grading 0 :=
    (psShuffleUHom R).map_grading 0 _ ((puncturedSquareFD R).idem_deg0 _)
  have heCi : eC * eC = eC := by rw [← map_mul, (puncturedSquareFD R).idem_self]
  have heCd : (psShuffleU R).d eC = 0 := by rw [← (psShuffleUHom R).map_d, (puncturedSquareFD R).idem_d, map_zero]
  obtain ⟨iso0⟩ := freeExtTwist_leftIdemCut_iso
    (psShuffleVBasis R) (crossingFreeExtDataV R)
    (psShuffleUBasis R) (crossingFreeExtDataU R)
    (psSuccDataU R) (psSuccHom R) (crossingSuccHomOf L)
    (crossingSuccHomOf_base L) (fun hx j i ↦ crossingSuccHomOf_len_le L hL1 hx j i)
    (kProj_ground_psShuffleV R) (kProj_ground_psShuffleU R)
    crossingKRank crossingFreeExtDataV_hwt
    crossingKRank crossingFreeExtDataU_hwt
    psSuccWeight (psSuccDataU_weight_lt R) hLqi eC heC0 heCi heCd
  have heq : (freeExtIncl (psShuffleUBasis R) (crossingFreeExtDataU R)).toAlgebraHom eC =
      (crossingShuffleUHom R).toAlgebraHom ((crossingFD R).idem (k : Fin (crossingFD R).numVertices)) := by
    rw [crossingShuffleUHom_idem R k]
    exact congrArg (crossingShuffleUInclC R).toAlgebraHom (psShuffleUBasis_idem R (crossingToPS k)).symm
  exact ⟨iso0 ≪≫ (toDerivedCategory' (oppAlgebra (crossingShuffleV R))).mapIso
    (eqToIso (by congr 1))⟩

/-- **`hLeftCorner` lift from finite strictly weighted `TwistCol` presentations on `psSuccBim R`**:
if every vertex left corner of `psSuccBim R` is isomorphic in `D((psShuffleV R)ᵒᵖ)` to a finite
strictly weighted twisted complex cut by vertex idempotents of `(puncturedSquareFD R).oppFD`, then
`TwistEnd.bimodule (crossingSuccDataU R) (crossingSuccHomOf L)` satisfies the exact `hLeftCorner`
hypothesis of `pairKernel_of_twisted_equiv_fwd`. -/
theorem crossingSucc_hLeftCorner_of_twistCol (L : CrossingKLift R)
    (hL1 : IsLen1Lift L)
    (hLqi : QuasiIso ((forgetToCochainComplex (psShuffleV R)).map (crossingSuccGr1Map L hL1)))
    [IsIso (adjD (psSuccBim R)).counit]
    (hC_left : ∀ j : Fin 64,
      ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β)
        (P : TwistCol.Data (oppAlgebra (psShuffleV R)) β) (w : β → ℕ),
        (∀ a b, P.δ a b ≠ 0 → w a < w b) ∧
        (∀ a, ∃ i : Fin 64, P.f a =
          (DifferentialGradedAlgebra.oppHom (psShuffleVHom R)).toAlgebraHom
            ((puncturedSquareFD R).oppFD.idem (i : Fin (puncturedSquareFD R).oppFD.numVertices))) ∧
        Nonempty ((toDerivedCategory' (oppAlgebra (psShuffleV R))).obj (TwistCol.module P) ≅
          (toDerivedCategory' (oppAlgebra (psShuffleV R))).obj
            (leftIdemCut (psSuccBim R)
              ((psShuffleUHom R).toAlgebraHom ((puncturedSquareFD R).idem (j : Fin (puncturedSquareFD R).numVertices)))
              ((psShuffleUHom R).map_grading 0 _ ((puncturedSquareFD R).idem_deg0 _))
              (by rw [← map_mul, (puncturedSquareFD R).idem_self])
              (by rw [← (psShuffleUHom R).map_d, (puncturedSquareFD R).idem_d, map_zero])))) :
    ∀ (k : Fin (crossingFD R).numVertices) {ιL : Type}
      (Ls : ιL → DifferentialGradedModule.{0, 0, 0} (crossingFD R).oppFD.toDGA)
      (hL : ∀ i, (crossingFD R).oppFD.HasFiniteVertexCell (Ls i)),
      let _ : ∀ i, IsCompactObject.{0} ((toDerivedCategory' (crossingFD R).oppFD.toDGA).obj (Ls i)) :=
        fun i ↦ (hL i).isCompactObject
      (∀ Y, localObjects (fun i ↦ (toDerivedCategory' (crossingFD R).oppFD.toDGA).obj (Ls i)) Y →
        ∃ Z, Nonempty ((derivedRestriction (DifferentialGradedAlgebra.oppHom (crossingShuffleVHom R))).obj Z ≅ Y)) →
      localCompactImage (fun i ↦ (toDerivedCategory' (crossingFD R).oppFD.toDGA).obj (Ls i))
        ((derivedRestriction (DifferentialGradedAlgebra.oppHom (crossingShuffleVHom R))).obj
          ((toDerivedCategory' (oppAlgebra (crossingShuffleV R))).obj
            (leftIdemCut (TwistEnd.bimodule (crossingSuccDataU R) (crossingSuccHomOf L))
              ((crossingShuffleUHom R).toAlgebraHom ((crossingFD R).idem k))
              ((crossingShuffleUHom R).map_grading 0 _ ((crossingFD R).idem_deg0 k))
              (by rw [← map_mul, (crossingFD R).idem_self])
              (by rw [← (crossingShuffleUHom R).map_d, (crossingFD R).idem_d, map_zero])))) := by
  intro k ιL Ls hL _ hLoc
  letI : ∀ i, IsCompactObject.{0} ((toDerivedCategory' (crossingFD R).oppFD.toDGA).obj (Ls i)) :=
    fun i ↦ (hL i).isCompactObject
  obtain ⟨β, hβF, hβD, P, w, hw, hf, ⟨eP⟩⟩ := hC_left (crossingToPS k)
  letI := hβF; letI := hβD
  let ι_V' := DifferentialGradedAlgebra.oppHom (crossingShuffleVInclC R)
  let ψ_opp := DifferentialGradedAlgebra.oppHom (crossingShuffleVHom R)
  let P' := TwistCol.push ι_V' P
  obtain ⟨eCut⟩ := crossingSucc_leftIdemCut_iso L hL1 hLqi k
  have hTV_proj : kProj (psShuffleV R) (restrictScalars (crossingShuffleVInclC R) (regularModule (crossingShuffleV R))) :=
    leftOrthogonal_restrictScalars_freeExt (psShuffleVBasis R) (kProj_ground_psShuffleV R)
      (crossingFreeExtDataV R) crossingKRank crossingFreeExtDataV_hwt
  let eAll : (toDerivedCategory' (oppAlgebra (crossingShuffleV R))).obj (TwistCol.module P') ≅
      (toDerivedCategory' (oppAlgebra (crossingShuffleV R))).obj
        (leftIdemCut (TwistEnd.bimodule (crossingSuccDataU R) (crossingSuccHomOf L))
          ((crossingShuffleUHom R).toAlgebraHom ((crossingFD R).idem k))
          ((crossingShuffleUHom R).map_grading 0 _ ((crossingFD R).idem_deg0 k))
          (by rw [← map_mul, (crossingFD R).idem_self])
          (by rw [← (crossingShuffleUHom R).map_d, (crossingFD R).idem_d, map_zero])) :=
    (toDerivedCategory' (oppAlgebra (crossingShuffleV R))).mapIso (twistColPushTensorIso ι_V' P).symm ≪≫
      (derivedTensorRegularOppIso (crossingShuffleVInclC R) hTV_proj (TwistCol.module P)).symm ≪≫
      (derivedTensorFunctor (regular ι_V')).mapIso eP ≪≫ eCut
  let u : β → Fin (crossingFD R).oppFD.numVertices :=
    fun a ↦ (crossingToPS.symm (hf a).choose.rev).rev
  have hu : ∀ a, P'.f a = ψ_opp.toAlgebraHom ((crossingFD R).oppFD.idem (u a)) := by
    intro a
    change ι_V'.toAlgebraHom (P.f a) = _
    rw [(hf a).choose_spec]
    have h1 := crossingShuffleVHom_idem R (crossingToPS.symm (hf a).choose.rev)
    rw [Equiv.apply_symm_apply, psShuffleVBasis_idem R (hf a).choose.rev] at h1
    change (opposite R (crossingShuffleV R)).equiv.symm ((crossingShuffleVInclC R).toAlgebraHom
        ((opposite R (psShuffleV R)).equiv ((opposite R (psShuffleV R)).equiv.symm
          ((psShuffleVHom R).toAlgebraHom ((opposite R (puncturedSquareFD R).toDGA).equiv
            ((opposite R (puncturedSquareFD R).toDGA).equiv.symm ((puncturedSquareFD R).idem (hf a).choose.rev))))))) =
      (opposite R (crossingShuffleV R)).equiv.symm ((crossingShuffleVHom R).toAlgebraHom
        ((opposite R (crossingFD R).toDGA).equiv
          ((opposite R (crossingFD R).toDGA).equiv.symm ((crossingFD R).idem (u a).rev))))
    simp only [LinearEquiv.apply_symm_apply]
    rw [show (u a).rev = crossingToPS.symm (hf a).choose.rev from Fin.rev_rev _, h1]
  have hw' : ∀ a b, P'.δ a b ≠ 0 → w a < w b := fun a b hab ↦
    hw a b fun h0 ↦ hab (by change ι_V'.toAlgebraHom (P.δ a b) = 0; rw [h0, map_zero])
  exact localCompactImage_of_iso ((derivedRestriction ψ_opp).mapIso eAll)
    (localCompactImage_restrict_twistCol (crossingFD R).oppFD ψ_opp
      (crossingShuffleVHom_compactLocalization_opp R).epi
      (fun i ↦ (toDerivedCategory' (crossingFD R).oppFD.toDGA).obj (Ls i))
      hLoc P' w hw' u hu)

end CrossingInst

end WordLengthFiltration

end IntegralARC.Crossing
